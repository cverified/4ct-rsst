#!/usr/bin/env python3
"""Compile the C subset of the ports to a subset of CakeML's asm language
(64-bit words), and print it as AArch64 assembly.

Usage: cc.py [--stack N] [--hol out.hol] [--x86-registers] [--two-reg]
             [--asm hand.s] [--gcc out.c] in.c [out.s [out.asm]]

--asm hand.s: the functions in hand.s (each starting with a label f_NAME,
NAME a function of in.c) are written by hand and replace the compiled
ones; their C definitions stay the specification (and the version without
asm of the gcc export).  The hand code is checked (see read_hand): in the
subset, registers, local labels, no jumps out.  --gcc out.c: the program
as a self-contained C program for gcc or clang that runs the same (see
print_gcc), with the functions written by hand as asm on AArch64.

The C subset: one static array `a` of `unsigned` with an initializer,
functions with `unsigned` parameters and scalar `unsigned` locals,
statements =, op=, ++, --, if/else, while, for, break, continue,
return, blocks, and expressions with + - * / % & | ^ ~ << >>
comparisons && ||.  All values are 64-bit words.  The builtin
`mulhi(x, y)` is the upper half of the product x y (umulh; a gcc build
defines it with unsigned __int128), `carry(x, y, z)` the upper word of
the sum x + y + z (0, 1 or 2; gcc: unsigned __int128 again),
`__trace(k, e)` (test builds only) calls the wrapper routine __trace,
`halt(e)` halts at once with the value of e in register 0 (as main's
return does).
A statement s = x + y + z directly followed by one with carry(x, y, z)
(x, y, z variables or numbers, s not among them; a term 0 may be left
out of the sum) is compiled as one adds/adc chain.

The output instructions (labLang style: asm plus labels):
  const r, w
  add/sub/and/or/xor r, r, s|#i     (two-register form)
  mov r, s                          (Or r s s)
  lsl/lsr r, r, #n|SHC              (shift count in register 1)
  mul/mulh/div r, r, s              (lower and upper half of the product,
                                    unsigned division)
  adds r, r, s|#i  adc r, r, s|zero  carry r
                                    (add setting the carry flag C, add
                                    with C, r = C: adds, adc, adc r, xzr,
                                    xzr on AArch64, add, adc on x86)
  load r, [b, #off]  store r, [b, #off]
  jump L   jcmp c, r, s|#i, L   loc r, L   jumpreg r
with c in eq, ne, lo, hs, tst (jump if r & s = 0), ntst.  In the AArch64
output, mov t, s directly followed by op t, t, x becomes op t, s, x
(x != t; on x86 mov t, s; op t, x), unless --two-reg.
"""

import os
import re
import sys

# --- registers (AArch64 numbers; roles are fixed, see CLAUDE.md) ---

A = [0, 2, 3, 4]           # arguments, A[0] also the result
SHC = 1                    # shift count (RCX on x86)
T = [5, 6, 7, 8]           # temporaries for expressions
BASE = 9                   # address of a[0]
SP = 10                    # our stack pointer (into the array)
LINK = 30                  # return address
ZERO = 31                  # the zero register (only as operand of adc)
TLINK = 16                 # return address of __trace
ALLOC = [11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29]
FIXED = set(A) | {SHC} | set(T) | {LINK}

THREE = True               # three-register forms (off with --two-reg)
REGIDX = True              # [base, index, lsl #3] addressing (--no-regidx)
W = 8                      # bytes per word
MASK = (1 << 64) - 1

# --- tokenizer and parser ---

TOKEN = re.compile(r'\s*(?:(\d+)|([A-Za-z_]\w*)|(<<=|>>=|<=|>=|==|!=|&&|'
                   r'\|\||\+\+|--|\+=|-=|\|=|\^=|&=|<<|>>|[-+*/%&|^~<>=!(){}'
                   r'\[\];,]))')


def tokenize(text, spans=None):
    """The tokens of text; if spans is a list, the (start, end) offsets of
    the tokens in text are appended to it (comments are blanked out with
    the same length)."""
    text = re.sub(r'/\*.*?\*/', lambda m: re.sub(r'[^\n]', ' ', m.group()),
                  text, flags=re.S)
    toks = []
    pos = 0
    text = text.rstrip()
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m:
            raise SyntaxError('bad character at %r' % text[pos:pos + 20])
        if m.group(1):
            toks.append(('num', int(m.group(1))))
        elif m.group(2):
            toks.append(('id', m.group(2)))
        else:
            toks.append(('op', m.group(3)))
        if spans is not None:
            g = 1 if m.group(1) else 2 if m.group(2) else 3
            spans.append((m.start(g), m.end()))
        pos = m.end()
    return toks


class Parser:
    def __init__(self, toks, spans=None):
        self.toks = toks
        self.spans = spans
        self.i = 0

    def peek(self, k=0):
        if self.i + k < len(self.toks):
            return self.toks[self.i + k]
        return ('eof', None)

    def next(self):
        t = self.peek()
        self.i += 1
        return t

    def expect(self, v):
        t = self.next()
        if t[1] != v:
            raise SyntaxError('expected %r, got %r' % (v, t))

    def accept(self, v):
        if self.peek()[1] == v and self.peek()[0] != 'num':
            self.i += 1
            return True
        return False

    def program(self):
        data = None
        size = None
        funcs = []
        while self.peek()[0] != 'eof':
            if self.accept('static'):
                self.expect('unsigned')
                self.expect('a')
                self.expect('[')
                size = self.next()[1]
                self.expect(']')
                self.expect('=')
                self.expect('{')
                data = []
                while True:
                    data.append(self.next()[1])
                    if not self.accept(','):
                        break
                self.expect('}')
                self.expect(';')
            else:
                funcs.append(self.function())
        return size, data, funcs

    def function(self):
        t = self.next()[1]
        assert t in ('unsigned', 'int'), t
        k = self.i
        name = self.next()[1]
        self.expect('(')
        params = []
        if not self.accept(')'):
            while True:
                self.expect('unsigned')
                params.append(self.next()[1])
                if self.accept(')'):
                    break
                self.expect(',')
        body = self.block()
        return {'name': name, 'params': params, 'body': body, 'type': t,
                'span': self.spans[k] if self.spans else None}

    def block(self):
        self.expect('{')
        stmts = []
        while not self.accept('}'):
            stmts.append(self.statement())
        return ('block', stmts)

    def statement(self):
        t = self.peek()
        if t == ('op', '{'):
            return self.block()
        if t == ('id', 'unsigned'):
            self.next()
            names = []
            while True:
                name = self.next()[1]
                init = None
                if self.accept('='):
                    init = self.expr()
                names.append((name, init))
                if not self.accept(','):
                    break
            self.expect(';')
            return ('decl', names)
        if t == ('id', 'if'):
            self.next()
            self.expect('(')
            c = self.expr()
            self.expect(')')
            s1 = self.statement()
            s2 = None
            if self.accept('else'):
                s2 = self.statement()
            return ('if', c, s1, s2)
        if t == ('id', 'while'):
            self.next()
            self.expect('(')
            c = self.expr()
            self.expect(')')
            return ('while', c, self.statement())
        if t == ('id', 'for'):
            self.next()
            self.expect('(')
            init = None if self.peek()[1] == ';' else self.simple()
            self.expect(';')
            c = None if self.peek()[1] == ';' else self.expr()
            self.expect(';')
            step = None if self.peek()[1] == ')' else self.simple()
            self.expect(')')
            return ('for', init, c, step, self.statement())
        if t == ('id', 'break'):
            self.next()
            self.expect(';')
            return ('break',)
        if t == ('id', 'continue'):
            self.next()
            self.expect(';')
            return ('continue',)
        if t == ('id', 'return'):
            self.next()
            e = None if self.peek()[1] == ';' else self.expr()
            self.expect(';')
            return ('return', e)
        if t == ('op', ';'):
            self.next()
            return ('block', [])
        s = self.simple()
        self.expect(';')
        return s

    def simple(self):
        lhs = self.unary()
        t = self.peek()
        if t[1] in ('=', '+=', '-=', '|=', '^=', '&=', '<<=', '>>='):
            self.next()
            op = t[1][:-1] if t[1] != '=' else '='
            return ('assign', lhs, op, self.expr())
        if t[1] in ('++', '--'):
            self.next()
            return ('assign', lhs, '+' if t[1] == '++' else '-', ('num', 1))
        if lhs[0] == 'call':
            return ('call', lhs)
        raise SyntaxError('bad statement at %r' % (t,))

    LEVELS = [['||'], ['&&'], ['|'], ['^'], ['&'], ['==', '!='],
              ['<', '<=', '>', '>='], ['<<', '>>'], ['+', '-'],
              ['*', '/', '%']]

    def expr(self, level=0):
        if level == len(self.LEVELS):
            return self.unary()
        e = self.expr(level + 1)
        while self.peek()[0] == 'op' and self.peek()[1] in self.LEVELS[level]:
            op = self.next()[1]
            e = ('bin', op, e, self.expr(level + 1))
        return e

    def unary(self):
        t = self.next()
        if t == ('op', '~'):
            return ('bin', '^', self.unary(), ('num', MASK))
        if t == ('op', '('):
            e = self.expr()
            self.expect(')')
            return e
        if t[0] == 'num':
            return ('num', t[1])
        if t[0] == 'id':
            if t[1] == 'mulhi' and self.accept('('):
                x = self.expr()
                self.expect(',')
                y = self.expr()
                self.expect(')')
                return ('bin', 'H', x, y)
            if t[1] == 'carry' and self.accept('('):
                args = [self.expr()]
                for _ in range(2):
                    self.expect(',')
                    args.append(self.expr())
                self.expect(')')
                return ('carry', args)
            if self.accept('('):
                args = []
                if not self.accept(')'):
                    while True:
                        args.append(self.expr())
                        if self.accept(')'):
                            break
                        self.expect(',')
                return ('call', t[1], args)
            if t[1] == 'a' and self.accept('['):
                e = self.expr()
                self.expect(']')
                return ('idx', e)
            return ('var', t[1])
        raise SyntaxError('unexpected %r' % (t,))


def fold(e):
    """Constant folding (mod 2^64)."""
    if e[0] == 'bin':
        l, r = fold(e[2]), fold(e[3])
        if l[0] == 'num' and r[0] == 'num' and e[1] in ('+', '-', '*', '&',
                                                         '|', '^'):
            x, y = l[1], r[1]
            v = {'+': x + y, '-': x - y, '*': x * y, '&': x & y,
                 '|': x | y, '^': x ^ y}[e[1]]
            return ('num', v & MASK)
        if l[0] == 'num' and r[0] == 'num' and e[1] == 'H':
            return ('num', ((l[1] & MASK) * (r[1] & MASK)) >> 64)
        if l[0] == 'num' and r[0] == 'num' and e[1] in ('/', '%') and \
                r[1] & MASK:
            x, y = l[1] & MASK, r[1] & MASK
            return ('num', x // y if e[1] == '/' else x % y)
        return ('bin', e[1], l, r)
    if e[0] == 'idx':
        return ('idx', fold(e[1]))
    if e[0] == 'call':
        return ('call', e[1], [fold(x) for x in e[2]])
    if e[0] == 'carry':
        args = [fold(x) for x in e[1]]
        if all(x[0] == 'num' for x in args):
            return ('num', sum(x[1] & MASK for x in args) >> 64)
        return ('carry', args)
    return e


# --- immediates: arithmetic ones that both arm8 and x64 accept, logical ones
# as AArch64 bitmask immediates ---

def imm_arith(c):
    return 0 <= c <= 4095


def bitmask(c):
    if c == 0 or c == MASK:
        return False
    for size in (2, 4, 8, 16, 32, 64):
        p = c & ((1 << size) - 1)
        rep = 0
        for k in range(64 // size):
            rep |= p << (k * size)
        if rep != c:
            continue
        m = (1 << size) - 1
        for rot in range(size):
            q = ((p >> rot) | (p << (size - rot))) & m
            if q != 0 and q != m and q & (q + 1) == 0:
                return True
        return False
    return False


def imm_logic(c):
    """AArch64 bitmask immediates (on x86 those that are no sign-extended
    32-bit immediate go through a register: still a clean mapping)."""
    return bitmask(c)


def imm_ok(op, c):
    if op in ('add', 'sub', 'eq', 'ne', 'lo', 'hs'):
        return imm_arith(c)
    return imm_logic(c)


# --- analysis: variables, uses, constants, calls ---

def walk_expr(e, f):
    f(e)
    if e[0] == 'bin':
        walk_expr(e[2], f)
        walk_expr(e[3], f)
    elif e[0] == 'idx':
        walk_expr(e[1], f)
    elif e[0] == 'call':
        for x in e[2]:
            walk_expr(x, f)
    elif e[0] == 'carry':
        for x in e[1]:
            walk_expr(x, f)


def walk_stmt(s, fs, fe, depth=0):
    """fs(stmt, depth) for statements, fe(expr, depth) for expressions."""
    fs(s, depth)
    k = s[0]
    if k == 'block':
        for x in s[1]:
            walk_stmt(x, fs, fe, depth)
    elif k == 'decl':
        for _, init in s[1]:
            if init is not None:
                fe(init, depth)
    elif k == 'if':
        fe(s[1], depth)
        walk_stmt(s[2], fs, fe, depth)
        if s[3] is not None:
            walk_stmt(s[3], fs, fe, depth)
    elif k == 'while':
        fe(s[1], depth + 1)
        walk_stmt(s[2], fs, fe, depth + 1)
    elif k == 'for':
        if s[1] is not None:
            walk_stmt(s[1], fs, fe, depth)
        if s[2] is not None:
            fe(s[2], depth + 1)
        if s[3] is not None:
            walk_stmt(s[3], fs, fe, depth + 1)
        walk_stmt(s[4], fs, fe, depth + 1)
    elif k == 'assign':
        fe(s[1], depth)
        fe(s[3], depth)
    elif k == 'call':
        fe(s[1], depth)
    elif k == 'return':
        if s[1] is not None:
            fe(s[1], depth)


COMMUTATIVE = ('+', '&', '|', '^', '*', 'H')


def need(e):
    """Registers needed to evaluate e (Sethi-Ullman numbers, roughly)."""
    if e[0] in ('num', 'var', 'reg'):
        return 1
    if e[0] == 'bin':
        a, b = need(e[2]), need(e[3])
        if e[1] in COMMUTATIVE:
            a, b = max(a, b), min(a, b)
        return max(a, b + 1)
    if e[0] == 'idx':
        return max(need(e[1]), 1)
    if e[0] == 'carry':
        return max(need(x) for x in e[1]) + 2
    return 8


def has_call(e):
    found = []
    walk_expr(e, lambda x: found.append(x) if x[0] == 'call' else None)
    return bool(found)


def split_index(e):
    """Split an index expression into (constant, [(sign, expr)])."""
    c = 0
    terms = []

    def go(x, sign):
        nonlocal c
        if x[0] == 'num':
            c += sign * x[1]
        elif x[0] == 'bin' and x[1] == '+':
            go(x[2], sign)
            go(x[3], sign)
        elif x[0] == 'bin' and x[1] == '-':
            go(x[2], sign)
            go(x[3], -sign)
        else:
            terms.append((sign, x))
    go(e, 1)
    return c, terms


REGION = 4096              # words per region (offsets up to 32760 bytes)


def region_of(c):
    return (c // REGION) * REGION


# --- code generation ---

class CompileError(Exception):
    pass


class Func:
    def __init__(self, f, prog):
        self.name = f['name']
        self.params = f['params']
        self.body = f['body']
        self.prog = prog
        self.vars = list(self.params)
        self.weight = {}
        self.calls = []           # (callee, weight)
        self.varshift = False
        self.analyse()

    def analyse(self):
        weight = {}

        def wt(d):
            return 8 ** min(d, 6)

        def fe(e, d):
            def g(x):
                if x[0] == 'var':
                    key = ('var', x[1])
                    weight[key] = weight.get(key, 0) + wt(d)
                elif x[0] == 'idx':
                    c, terms = split_index(x[1])
                    if terms and c != 0 and region_of(c) != 0:
                        key = ('region', region_of(c))
                        weight[key] = weight.get(key, 0) + wt(d)
                elif x[0] == 'bin' and x[3][0] == 'num':
                    v = x[3][1]
                    op = {'+': 'add', '-': 'sub', '&': 'and', '|': 'or',
                          '^': 'xor', '==': 'eq', '!=': 'ne', '<': 'lo',
                          '>=': 'hs', '<=': 'lo', '>': 'hs'}.get(x[1])
                    if x[1] in ('<=', '>'):
                        v = v + 1
                    if op is not None and not imm_ok(op, v) and \
                            not (x[1] in ('==', '!=') and v == 0):
                        key = ('const', v & MASK)
                        weight[key] = weight.get(key, 0) + wt(d)
                elif x[0] == 'call' and x[1] not in ('__trace', 'halt'):
                    self.calls.append((x[1], wt(d)))
                if x[0] == 'bin' and x[1] in ('<<', '>>') and \
                        x[3][0] != 'num':
                    self.varshift = True
            walk_expr(e, g)

        def fs(s, d):
            if s[0] == 'assign' and s[2] in ('<<', '>>') and \
                    s[3][0] != 'num':
                self.varshift = True
            if s[0] == 'decl':
                for name, _ in s[1]:
                    if name not in self.vars:
                        self.vars.append(name)
        walk_stmt(self.body, fs, fe)
        for v in self.vars:
            weight.setdefault(('var', v), 0)
        self.weight = weight

    # register allocation, given clobber sets of the callees
    def allocate(self, clobber, across=None, extra=0):
        """Assign registers (or frame slots) to the variables and to the
        hoisted constants and region addresses.  Without information on
        what is live across calls, avoid the registers clobbered by the
        callees in general; with it (across: key -> callee -> weight),
        avoid them for the keys live across those calls.  Leaf functions
        can also use the A registers, SHC and `extra` temporaries."""
        self.temps = T[:len(T) - extra]
        pool = list(ALLOC)
        if not self.calls:
            pool = list(A) + ([] if self.varshift else [SHC]) + \
                T[len(T) - extra:] + pool
        conflict = {r: 0 for r in pool}
        for callee, w in self.calls:
            cl = clobber.get(callee)
            for r in pool:
                if cl is None or r in cl:
                    conflict[r] += w

        def cost(key, r):
            if across is None:
                return conflict[r]
            c = 0
            for callee, w in across.get(key, {}).items():
                cl = clobber.get(callee)
                if cl is None or r in cl:
                    c += w
            return c
        order = sorted(self.weight, key=lambda k: (-self.weight[k],
                                                   str(k)))
        free = list(pool)
        self.home = {}
        self.slots = 0 if not self.calls else 1
        if not self.calls:
            for k, p in enumerate(self.params):
                self.home[('var', p)] = ('reg', A[k])
                free.remove(A[k])
        for key in order:
            if key in self.home:
                continue
            if key[0] != 'var' and self.weight[key] < 16:
                continue
            if free:
                r = min(free, key=lambda r: (cost(key, r), pool.index(r)))
                free.remove(r)
                self.home[key] = ('reg', r)
            elif key[0] == 'var':
                self.home[key] = ('slot', self.slots)
                self.slots += 1
        self.regs = set(h[1] for h in self.home.values() if h[0] == 'reg')

    # --- emission helpers ---
    def emit(self, *ins):
        self.code.append(ins)

    def label(self):
        self.prog.nlabel += 1
        return '.L%d' % self.prog.nlabel

    def temp(self):
        for t in self.temps:
            if t not in self.busy:
                self.busy.add(t)
                return t
        raise CompileError('%s: out of temporaries' % self.name)

    def free(self, t):
        self.busy.discard(t)

    def const(self, r, v):
        v &= MASK
        h = self.home.get(('const', v))
        if h is not None and h[0] == 'reg':
            self.emit('mov', r, h[1])
        else:
            self.emit('const', r, v)

    def var_home(self, name):
        h = self.home.get(('var', name))
        if h is None:
            raise CompileError('%s: unknown variable %s' % (self.name, name))
        return h

    def operand(self, e, op):
        """Right operand for op: ('imm', v), ('reg', r) or None."""
        if e[0] == 'num':
            v = e[1] & MASK
            if imm_ok(op, v):
                return ('imm', v)
            h = self.home.get(('const', v))
            if h is not None and h[0] == 'reg':
                return ('reg', h[1])
            return None
        if e[0] == 'var':
            h = self.var_home(e[1])
            if h[0] == 'reg':
                return ('reg', h[1])
        if e[0] == 'reg':
            return e
        return None

    def uses_reg(self, e, r):
        found = [False]

        def g(x):
            if x[0] == 'var':
                h = self.var_home(x[1])
                if h == ('reg', r):
                    found[0] = True
            elif x[0] == 'reg' and x[1] == r:
                found[0] = True
            elif x[0] == 'call':
                found[0] = True
        walk_expr(e, g)
        return found[0]

    def apply(self, op, dst, e):
        """dst = dst op e, for op in + - & | ^."""
        name = {'+': 'add', '-': 'sub', '&': 'and', '|': 'or',
                '^': 'xor'}[op]
        o = self.operand(e, name)
        if op == '^' and e == ('num', MASK) and o is None:
            # ~x: two bitmask immediates instead of a register
            self.emit('xor', dst, ('imm', MASK ^ 0xffffffff))
            self.emit('xor', dst, ('imm', 0xffffffff))
            return
        if o is not None and not (o[0] == 'reg' and o[1] == dst):
            self.emit(name, dst, o)
            return
        t = self.temp()
        self.gen(e, t)
        self.emit(name, dst, ('reg', t))
        self.free(t)

    def late_left(self, op, l, r, dst):
        """dst = l op r with l a variable in a register and r a computed
        operand without calls: r first, then mov dst, l directly before
        the operation (merged by the three-register peephole)."""
        if not THREE or l[0] != 'var':
            return False
        h = self.var_home(l[1])
        if h[0] != 'reg' or h[1] == dst or r[0] in ('num', 'var', 'reg'):
            return False
        if op in ('*', 'H') and r[0] == 'num':
            return False
        calls = []
        walk_expr(r, lambda x: calls.append(x) if x[0] == 'call' else None)
        if calls or self.uses_reg(r, dst):
            return False
        name = {'+': 'add', '-': 'sub', '&': 'and', '|': 'or', '^': 'xor',
                '*': 'mul', '/': 'div', 'H': 'mulh'}[op]
        if op in COMMUTATIVE:
            self.gen(r, dst)
            self.emit(name, dst, ('reg', h[1]))
            return True
        t = self.temp()
        self.gen(r, t)
        self.emit('mov', dst, h[1])
        self.emit(name, dst, ('reg', t))
        self.free(t)
        return True

    def general(self, dst, name, e):
        """dst = dst name e for name in mul, mulh, div (register operand)."""
        o = self.operand(e, 'add') if e[0] != 'num' else None
        if o is not None and o[0] == 'reg' and o[1] != dst:
            self.emit(name, dst, o)
            return
        t = self.temp()
        self.gen(e, t)
        self.emit(name, dst, ('reg', t))
        self.free(t)

    def carry_seq(self, args, v, sreg, kreg):
        """sreg = x + y + z and kreg = v + carry(x, y, z) (v a variable,
        a number or None) for args = [x, y, z], as an adds/adc chain:
        adds s, x, y; adc k, v, xzr; adds s, s, z; adc k, k, xzr.  sreg
        and kreg differ, and sreg is not used by x, y, z, v."""
        temps = []

        def reg_of(e):
            o = self.operand(e, 'add') if e[0] != 'num' else None
            if o is not None and o[0] == 'reg':
                return o[1]
            t = self.temp()
            temps.append(t)
            self.gen(e, t)
            self.hold(t)
            return t

        def opnd(e):
            if e[0] == 'num' and imm_arith(e[1] & MASK):
                return ('imm', e[1] & MASK)
            return ('reg', reg_of(e))
        ops = [a for a in args if a != ('num', 0)]
        if ops and ops[0][0] == 'num':
            ops = ops[1:] + ops[:1]
        if v == ('num', 0):
            v = None
        if len(ops) < 2:
            if ops:
                self.gen(ops[0], sreg)
            else:
                self.emit('const', sreg, 0)
            if v is None:
                self.emit('const', kreg, 0)
            else:
                self.gen(v, kreg)
            return
        ra = reg_of(ops[0])
        ob = opnd(ops[1])
        oc = opnd(ops[2]) if len(ops) == 3 else None
        rv = reg_of(v) if v is not None else None
        tk = kreg
        if oc is not None and oc == ('reg', kreg):
            tk = self.temp()
        if sreg != ra:
            self.emit('mov', sreg, ra)
        self.emit('adds', sreg, ob)
        if rv is None:
            self.emit('carry', tk)
        else:
            if tk != rv:
                self.emit('mov', tk, rv)
            self.emit('adc', tk, ('reg', ZERO))
        if oc is not None:
            self.emit('adds', sreg, oc)
            if tk != kreg:
                self.emit('mov', kreg, tk)
            self.emit('adc', kreg, ('reg', ZERO))
        if tk != kreg:
            self.free(tk)
        for t in temps:
            self.unhold(t)
            self.free(t)

    def fused(self, s1, s2):
        """s1: s = x + y + z (or x + y), s2 a statement with carry(x, y,
        z): one adds/adc chain for both (see carry_seq).  False if the
        statements do not have this form."""
        if s1[0] != 'assign' or s1[1][0] != 'var' or s1[2] != '=' or \
                s2[0] != 'assign':
            return False
        terms = []

        def flat(e):
            if e[0] == 'bin' and e[1] == '+':
                flat(e[2])
                flat(e[3])
            else:
                terms.append(e)
        flat(fold(s1[3]))
        if not 2 <= len(terms) <= 3 or \
                any(t[0] not in ('var', 'num') for t in terms):
            return False
        rhs = fold(s2[3])
        found = []
        walk_expr(rhs, lambda x: found.append(x) if x[0] == 'carry' else None)
        if len(found) != 1:
            return False

        def key(l):
            return sorted(repr(t) for t in l if t != ('num', 0))
        args = found[0][1]
        name = s1[1][1]
        if key(args) != key(terms) or ('var', name) in terms:
            return False
        hs = self.var_home(name)
        sreg = hs[1] if hs[0] == 'reg' else self.temp()
        lhs, op = s2[1], s2[2]
        v = False
        if lhs[0] == 'var' and op == '=':
            if rhs[0] == 'carry':
                v = None
            elif rhs[0] == 'bin' and rhs[1] == '+' and \
                    'carry' in (rhs[2][0], rhs[3][0]):
                other = rhs[3] if rhs[2][0] == 'carry' else rhs[2]
                if other[0] in ('var', 'num') and other != ('var', name):
                    v = other
        if v is not False:
            hk = self.var_home(lhs[1])
            kreg = hk[1] if hk[0] == 'reg' and hk[1] != sreg \
                else self.temp()
            self.carry_seq(args, v, sreg, kreg)
            if hs[0] != 'reg':
                self.emit('store', sreg, SP, W * hs[1])
                self.free(sreg)
            if hk[0] != 'reg':
                self.emit('store', kreg, SP, W * hk[1])
            elif kreg != hk[1]:
                self.emit('mov', hk[1], kreg)
            if hk[0] != 'reg' or kreg != hk[1]:
                self.free(kreg)
            return True
        tk = self.temp()
        self.carry_seq(args, None, sreg, tk)
        if hs[0] != 'reg':
            self.emit('store', sreg, SP, W * hs[1])
            self.free(sreg)
        self.hold(tk)

        def subst(e):
            if e[0] == 'carry':
                return ('reg', tk)
            if e[0] == 'bin':
                return ('bin', e[1], subst(e[2]), subst(e[3]))
            if e[0] == 'idx':
                return ('idx', subst(e[1]))
            if e[0] == 'call':
                return ('call', e[1], [subst(x) for x in e[2]])
            return e
        self.assign(lhs, op, subst(rhs))
        self.unhold(tk)
        self.free(tk)
        return True

    def mul_const(self, dst, c):
        c &= MASK
        if c == 0:
            self.emit('const', dst, 0)
            return
        if c & (c - 1) == 0:
            n = c.bit_length() - 1
            if n:
                self.emit('lsl', dst, ('imm', n))
            return
        bits = [k for k in range(64) if c >> k & 1]
        t = self.temp()
        self.emit('mov', t, dst)
        if bits[0]:
            self.emit('lsl', dst, ('imm', bits[0]))
        prev = 0
        for k in bits[1:]:
            self.emit('lsl', t, ('imm', k - prev))
            prev = k
            self.emit('add', dst, ('reg', t))
        if bits[0]:
            pass
        self.free(t)

    def gen(self, e, dst):
        """Compute e into register dst."""
        k = e[0]
        if k == 'reg':
            if e[1] != dst:
                self.emit('mov', dst, e[1])
        elif k == 'num':
            self.const(dst, e[1])
        elif k == 'var':
            h = self.var_home(e[1])
            if h[0] == 'reg':
                if h[1] != dst:
                    self.emit('mov', dst, h[1])
            else:
                self.emit('load', dst, SP, W * h[1])
        elif k == 'idx':
            b, off = self.address(e[1], dst)
            self.emit('load', dst, b, off)
        elif k == 'call':
            self.call(e, dst)
        elif k == 'carry':
            s = self.temp()
            self.carry_seq(e[1], None, s, dst)
            self.free(s)
        elif k == 'bin':
            op, l, r = e[1], e[2], e[3]
            if op in COMMUTATIVE and need(r) > need(l) and \
                    not has_call(l) and not has_call(r):
                l, r = r, l
            if op in ('+', '-', '&', '|', '^', '*', '/', 'H') and \
                    self.late_left(op, l, r, dst):
                return
            if op in ('+', '-', '&', '|', '^'):
                if op != '-' and l[0] == 'num' and r[0] != 'num':
                    l, r = r, l
                self.gen(l, dst)
                self.hold(dst)
                self.apply(op, dst, r)
                self.unhold(dst)
            elif op == '*':
                if l[0] == 'num':
                    l, r = r, l
                if r[0] == 'num' and bin(r[1] & MASK).count('1') <= 2:
                    self.gen(l, dst)
                    self.mul_const(dst, r[1])
                else:
                    self.gen(l, dst)
                    self.hold(dst)
                    self.general(dst, 'mul', r)
                    self.unhold(dst)
            elif op == 'H':
                self.gen(l, dst)
                self.hold(dst)
                self.general(dst, 'mulh', r)
                self.unhold(dst)
            elif op == '/':
                self.gen(l, dst)
                if r[0] == 'num' and r[1] and r[1] & (r[1] - 1) == 0:
                    n = r[1].bit_length() - 1
                    if n:
                        self.emit('lsr', dst, ('imm', n))
                else:
                    self.hold(dst)
                    self.general(dst, 'div', r)
                    self.unhold(dst)
            elif op == '%':
                self.gen(l, dst)
                if r[0] == 'num' and r[1] and r[1] & (r[1] - 1) == 0 and \
                        imm_ok('and', r[1] - 1):
                    self.emit('and', dst, ('imm', r[1] - 1))
                else:
                    self.hold(dst)
                    t = self.temp()
                    self.gen(r, t)
                    self.hold(t)
                    q = self.temp()
                    self.emit('mov', q, dst)
                    self.emit('div', q, ('reg', t))
                    self.emit('mul', q, ('reg', t))
                    self.emit('sub', dst, ('reg', q))
                    self.free(q)
                    self.unhold(t)
                    self.free(t)
                    self.unhold(dst)
            elif op in ('<<', '>>'):
                name = 'lsl' if op == '<<' else 'lsr'
                self.gen(l, dst)
                if r[0] == 'num':
                    if r[1] & 63:
                        self.emit(name, dst, ('imm', r[1] & 63))
                else:
                    if SHC in self.busy:
                        raise CompileError('%s: nested variable shift'
                                           % self.name)
                    self.busy.add(SHC)
                    self.gen(r, SHC)
                    self.emit(name, dst, ('reg', SHC))
                    self.busy.discard(SHC)
            else:
                lfalse = self.label()
                lend = self.label()
                self.cond(e, lfalse, False)
                self.emit('const', dst, 1)
                self.emit('jump', lend)
                self.emit('label', lfalse)
                self.emit('const', dst, 0)
                self.emit('label', lend)
        else:
            raise CompileError('bad expression %r' % (e,))

    def address(self, idx, scratch):
        """Address of a[idx]: returns (base register, byte offset); may
        use the register scratch."""
        c, terms = split_index(idx)
        if not terms:
            key = ('region', region_of(c))
            h = self.home.get(key)
            if 0 <= c * W <= 32760:
                return BASE, c * W
            if h is not None and h[0] == 'reg':
                return h[1], W * (c - region_of(c))
            self.emit('const', scratch, (W * region_of(c)) & MASK)
            self.emit('add', scratch, ('reg', BASE))
            return scratch, W * (c - region_of(c))
        pos = [t for s, t in terms if s > 0]
        neg = [t for s, t in terms if s < 0]
        if REGIDX and len(terms) == 1 and pos and pos[0][0] == 'var' and \
                c >= 0:
            # a[v + c] with v in a register: [rb, v, lsl #3] directly
            hv = self.var_home(pos[0][1])
            rk = region_of(c)
            hr = self.home.get(('region', rk)) if rk else None
            if hv[0] == 'reg' and c == rk and \
                    (rk == 0 or (hr is not None and hr[0] == 'reg')):
                return (BASE if rk == 0 else hr[1]), ('reg', hv[1])
        if pos:
            self.gen(pos[0], scratch)
            self.hold(scratch)
            for t in pos[1:]:
                self.apply('+', scratch, t)
            for t in neg:
                self.apply('-', scratch, t)
            sign = 1
        else:
            self.gen(neg[0], scratch)
            self.hold(scratch)
            for t in neg[1:]:
                self.apply('+', scratch, t)
            sign = -1
        self.unhold(scratch)
        if sign > 0 and REGIDX:
            # the scaled register offset [rb, scratch, lsl #3]
            rk = region_of(c) if c >= 0 else 0
            h = self.home.get(('region', rk)) if rk else None
            if rk == 0 or (h is not None and h[0] == 'reg'):
                rb = BASE if rk == 0 else h[1]
                d = c - rk
                if d > 0:
                    self.emit('add', scratch, ('imm', d))
                elif d < 0 and -d <= 4095:
                    self.emit('sub', scratch, ('imm', -d))
                elif d < 0:
                    t = self.temp()
                    self.const(t, -d)
                    self.emit('sub', scratch, ('reg', t))
                    self.free(t)
                return rb, ('reg', scratch)
        self.emit('lsl', scratch, ('imm', 3))
        if -32 <= c < 0:
            rk = 0
            off = W * c
        else:
            rk = region_of(c)
            off = W * (c - rk)
        if rk == 0:
            rb = BASE
        else:
            h = self.home.get(('region', rk))
            rb = h[1] if h is not None and h[0] == 'reg' else None
        if sign > 0:
            if rb is None:
                t = self.temp()
                self.emit('const', t, (W * rk) & MASK)
                self.emit('add', t, ('reg', BASE))
                self.emit('add', scratch, ('reg', t))
                self.free(t)
            else:
                self.emit('add', scratch, ('reg', rb))
            return scratch, off
        t = self.temp()
        if rb is None:
            self.emit('const', t, (W * rk) & MASK)
            self.emit('add', t, ('reg', BASE))
        else:
            self.emit('mov', t, rb)
        self.emit('sub', t, ('reg', scratch))
        self.emit('mov', scratch, t)
        self.free(t)
        return scratch, off

    def cond(self, e, target, sense):
        """Jump to target if e is true (sense) or false (not sense)."""
        if e[0] == 'bin' and e[1] in ('&&', '||'):
            if (e[1] == '&&') == sense:
                skip = self.label()
                self.cond(e[2], skip, not sense)
                self.cond(e[3], target, sense)
                self.emit('label', skip)
            else:
                self.cond(e[2], target, sense)
                self.cond(e[3], target, sense)
            return
        if e[0] == 'num':
            if bool(e[1]) == sense:
                self.emit('jump', target)
            return
        if e[0] == 'bin' and e[1] in ('==', '!=', '<', '<=', '>', '>='):
            op, l, r = e[1], e[2], e[3]
        else:
            op, l, r = '!=', e, ('num', 0)
        if op in ('==', '!=') and r == ('num', 0) and l[0] == 'bin' and \
                l[1] == '>>' and l[3][0] == 'num' and 0 < l[3][1] < 64:
            # x >> k is 0 iff x & (bits k..63) is 0
            l = ('bin', '&', l[2], ('num', MASK ^ ((1 << l[3][1]) - 1)))
        if op in ('==', '!=') and r == ('num', 0) and l[0] == 'bin' and \
                l[1] == '&':
            c = 'ntst' if op == '!=' else 'tst'
            if not sense:
                c = {'tst': 'ntst', 'ntst': 'tst'}[c]
            self.compare(c, l[2], l[3], target, 'and')
            return
        if op in ('>', '<='):
            if r[0] == 'num' and r[1] < MASK:
                r = ('num', r[1] + 1)
                op = {'>': '>=', '<=': '<'}[op]
            else:
                l, r = r, l
                op = {'>': '<', '<=': '>='}[op]
        c = {'==': 'eq', '!=': 'ne', '<': 'lo', '>=': 'hs'}[op]
        if not sense:
            c = {'eq': 'ne', 'ne': 'eq', 'lo': 'hs', 'hs': 'lo'}[c]
        self.compare(c, l, r, target, c)

    def compare(self, c, l, r, target, immop):
        h = self.var_home(l[1]) if l[0] == 'var' else None
        if l[0] == 'call':
            self.call(l)
            h = ('reg', A[0])
        if h is not None and h[0] == 'reg':
            rl = h[1]
            tl = None
        else:
            tl = self.temp()
            self.gen(l, tl)
            rl = tl
        o = self.operand(r, immop)
        tr = None
        if o is None:
            self.hold(rl)
            tr = self.temp()
            self.gen(r, tr)
            o = ('reg', tr)
            self.unhold(rl)
        self.emit('jcmp', c, rl, o, target)
        if tl is not None:
            self.free(tl)
        if tr is not None:
            self.free(tr)

    def hold(self, r):
        if r not in self.regs and r not in (BASE, SP):
            self.live.add(r)

    def unhold(self, r):
        self.live.discard(r)

    def call(self, e, dst=None):
        """Call; the result ends up in dst (or stays in A[0])."""
        name, args = e[1], e[2]
        if name == 'halt':
            if len(args) != 1:
                raise CompileError('%s: bad call to halt' % self.name)
            self.gen(args[0], A[0])
            self.emit('jump', 'halt')
            return
        if name == '__trace':
            self.gen(args[1], T[0])
            self.emit('const', T[1], args[0][1])
            ret = self.label()
            self.emit('loc', TLINK, ret)
            self.emit('jump', '__trace')
            self.emit('label', ret)
            return
        callee = self.prog.funcs.get(name)
        if callee is None or len(callee.params) != len(args):
            raise CompileError('%s: bad call to %s' % (self.name, name))
        nested = []
        for x in args:
            def g(y):
                if y[0] == 'call':
                    nested.append(y)
            walk_expr(x, g)
        if len(args) > len(A):
            raise CompileError('%s: too many arguments' % self.name)
        # registers holding partial results are saved around the call
        extra = sorted((self.busy | self.live) - {dst})
        for k, r in enumerate(extra):
            self.emit('store', r, SP, W * (self.tempbase + k))
        held = (self.busy, self.live)
        self.busy, self.live = set(), set()
        if nested:
            # arguments containing calls: evaluate all into slots first
            for k, x in enumerate(args):
                self.gen(x, A[0])
                self.emit('store', A[0], SP, W * (self.argbase + k))
            for k in range(len(args)):
                self.emit('load', A[k], SP, W * (self.argbase + k))
        cl = self.prog.clobber.get(name)
        save = sorted(r for r in self.regs if cl is None or r in cl)
        self.saves = max(self.saves, len(save))
        if not nested:
            for k, x in enumerate(args):
                self.gen(x, A[k])
        clob = set(cl) if cl is not None else set(ALLOC) | FIXED
        self.emit('call', name, len(args), save, clob, dst,
                  8 ** min(len(self.loops), 6))
        self.busy, self.live = held
        for k, r in enumerate(extra):
            self.emit('load', r, SP, W * (self.tempbase + k))

    def assign(self, lhs, op, rhs):
        if rhs[0] == 'call':
            self.call(rhs)
            rhs = ('reg', A[0])
        if lhs[0] == 'var':
            h = self.var_home(lhs[1])
            if h[0] == 'reg':
                r = h[1]
                if op == '=' and rhs[0] == 'bin' and \
                        rhs[1] in ('+', '-', '&', '|', '^', '<<', '>>'):
                    # x = x op e (or e op x, op commutative): x op= e
                    l, e = rhs[2], rhs[3]
                    if l != lhs and e == lhs and rhs[1] in COMMUTATIVE:
                        l, e = e, l
                    if l == lhs and not self.uses_reg(e, r) and \
                            (rhs[1] not in ('<<', '>>') or
                             e[0] == 'num' or SHC not in self.busy):
                        self.update(r, rhs[1], e)
                        return
                if op == '=':
                    if not self.uses_reg(rhs, r):
                        self.gen(rhs, r)
                    else:
                        t = self.temp()
                        self.gen(rhs, t)
                        self.emit('mov', r, t)
                        self.free(t)
                else:
                    self.update(r, op, rhs)
                return
            t = self.temp()
            if op == '=':
                self.gen(rhs, t)
            else:
                self.emit('load', t, SP, W * h[1])
                self.update(t, op, rhs)
            self.emit('store', t, SP, W * h[1])
            self.free(t)
            return
        if lhs[0] != 'idx':
            raise CompileError('bad assignment')
        ta = self.temp()
        b, off = self.address(lhs[1], ta)
        self.hold(b)
        o = self.operand(rhs, 'add') if op == '=' else None
        if rhs == ('num', 0) and op == '=':
            o = ('reg', ZERO)
        if o is not None and o[0] == 'reg':
            self.emit('store', o[1], b, off)
            self.unhold(b)
            self.free(ta)
            return
        tv = self.temp()
        if op == '=':
            self.gen(rhs, tv)
        else:
            self.emit('load', tv, b, off)
            self.update(tv, op, rhs)
        self.emit('store', tv, b, off)
        self.unhold(b)
        self.free(tv)
        self.free(ta)

    def update(self, r, op, rhs):
        """r = r op rhs."""
        if op in ('+', '-', '&', '|', '^'):
            self.apply(op, r, rhs)
        elif op in ('<<', '>>'):
            name = 'lsl' if op == '<<' else 'lsr'
            if rhs[0] == 'num':
                if rhs[1] & 63:
                    self.emit(name, r, ('imm', rhs[1] & 63))
            else:
                self.busy.add(SHC)
                self.gen(rhs, SHC)
                self.emit(name, r, ('reg', SHC))
                self.busy.discard(SHC)
        else:
            raise CompileError('bad operator %s=' % op)

    def stmt(self, s):
        k = s[0]
        if k == 'block':
            i = 0
            while i < len(s[1]):
                if i + 1 < len(s[1]) and self.fused(s[1][i], s[1][i + 1]):
                    i += 2
                    continue
                self.stmt(s[1][i])
                i += 1
        elif k == 'decl':
            for name, init in s[1]:
                if init is not None:
                    self.assign(('var', name), '=', init)
        elif k == 'assign':
            self.assign(s[1], s[2], fold(s[3]))
        elif k == 'call':
            self.call(fold(s[1]))
        elif k == 'if':
            lelse = self.label()
            self.cond(fold(s[1]), lelse, False)
            self.stmt(s[2])
            if s[3] is not None:
                lend = self.label()
                self.emit('jump', lend)
                self.emit('label', lelse)
                self.stmt(s[3])
                self.emit('label', lend)
            else:
                self.emit('label', lelse)
        elif k in ('while', 'for'):
            if k == 'for' and s[1] is not None:
                self.stmt(s[1])
            c = fold(s[1] if k == 'while' else s[2]) \
                if (s[1] if k == 'while' else s[2]) is not None \
                else ('num', 1)
            body = s[2] if k == 'while' else s[4]
            step = s[3] if k == 'for' else None
            ltest = self.label()
            lbody = self.label()
            lstep = self.label()
            lend = self.label()
            infinite = c[0] == 'num' and c[1] != 0
            if not infinite:
                self.emit('jump', ltest)
            self.emit('label', lbody)
            self.loops.append((lend, lstep))
            self.stmt(body)
            self.loops.pop()
            self.emit('label', lstep)
            if step is not None:
                self.stmt(step)
            self.emit('label', ltest)
            if infinite:
                self.emit('jump', lbody)
            else:
                self.cond(c, lbody, True)
            self.emit('label', lend)
        elif k == 'break':
            self.emit('jump', self.loops[-1][0])
        elif k == 'continue':
            self.emit('jump', self.loops[-1][1])
        elif k == 'return':
            if s[1] is not None:
                e = fold(s[1])
                if e != ('reg', A[0]) and self.uses_reg(e, A[0]) and \
                        self.operand(e, 'add') != ('reg', A[0]):
                    t = self.temp()
                    self.gen(e, t)
                    self.emit('mov', A[0], t)
                    self.free(t)
                else:
                    self.gen(e, A[0])
            else:
                self.emit('const', A[0], 0)
            self.emit('jump', self.lexit)
        else:
            raise CompileError('bad statement %r' % (s,))

    def compile(self):
        self.code = []
        self.busy = set()
        self.loops = []
        self.saves = 0
        self.leaf = not self.calls
        self.live = set()
        self.tempbase = self.slots
        self.argbase = self.tempbase + (0 if self.leaf else 9)
        self.savebase = self.argbase + (0 if self.leaf else 4)
        self.lexit = self.label()
        body = []
        self.code = body
        # parameters arrive in A registers
        for k, p in enumerate(self.params):
            h = self.var_home(p)
            if h[0] == 'reg':
                if h[1] != A[k]:
                    self.emit('mov', h[1], A[k])
            else:
                self.emit('store', A[k], SP, W * h[1])
        for key, h in sorted(self.home.items(), key=str):
            if h[0] != 'reg':
                continue
            if key[0] == 'const':
                self.emit('const', h[1], key[1])
            elif key[0] == 'region':
                self.emit('const', h[1], (W * key[1]) & MASK)
                self.emit('add', h[1], ('reg', BASE))
        self.stmt(self.body)
        self.emit('const', A[0], 0)
        self.emit('label', self.lexit)
        lowered = self.lower(body)
        frame = self.savebase + self.saves
        self.frame = frame
        code = []
        self.code = code
        self.emit('label', 'f_' + self.name)
        if frame:
            self.emit('sub', SP, ('imm', W * frame))
            self.emit('const', T[0], W * (self.prog.size + 1))
            self.emit('add', T[0], ('reg', BASE))
            self.emit('jcmp', 'lo', SP, ('reg', T[0]), 'overflow')
            if not self.leaf:
                self.emit('store', LINK, SP, 0)
        code += lowered
        if self.name == 'main':
            self.emit('jump', 'halt')
        else:
            if not self.leaf:
                self.emit('load', LINK, SP, 0)
            if frame:
                self.emit('add', SP, ('imm', W * frame))
            self.emit('jumpreg', LINK)
        if W * frame > 4095:
            raise CompileError('%s: frame too large' % self.name)
        return code


    def lower(self, body):
        """Liveness analysis on body; expand the call pseudo instructions,
        saving only the registers that are live after the call."""
        n = len(body)
        where = {ins[1]: i for i, ins in enumerate(body) if ins[0] == 'label'}
        uses, defs, succ = [], [], []
        for i, ins in enumerate(body):
            op = ins[0]
            u, d, nxt = set(), set(), [i + 1]
            if op == 'const':
                d = {ins[1]}
            elif op in ('add', 'sub', 'and', 'or', 'xor', 'lsl', 'lsr',
                        'mul', 'mulh', 'div', 'adds', 'adc'):
                d = {ins[1]}
                u = {ins[1]}
                if ins[2][0] == 'reg':
                    u.add(ins[2][1])
            elif op == 'mov':
                d, u = {ins[1]}, {ins[2]}
            elif op == 'carry':
                d = {ins[1]}
            elif op == 'load':
                d, u = {ins[1]}, {ins[2]}
                if isinstance(ins[3], tuple):
                    u.add(ins[3][1])
            elif op == 'store':
                u = {ins[1], ins[2]}
                if isinstance(ins[3], tuple):
                    u.add(ins[3][1])
            elif op == 'jcmp':
                u = {ins[2]}
                if ins[3][0] == 'reg':
                    u.add(ins[3][1])
                if ins[4] in where:
                    nxt = [i + 1, where[ins[4]]]
            elif op == 'loc':
                d = {ins[1]}
            elif op == 'jumpreg':
                u, nxt = {ins[1], A[0]}, []
            elif op == 'jump':
                if ins[1] == '__trace':
                    u = {T[0], T[1], TLINK}
                elif ins[1] in where:
                    nxt = [where[ins[1]]]
                else:
                    u, nxt = {A[0]}, []
            elif op == 'call':
                name, nargs, cand, clob, dst, w = ins[1:]
                u = set(A[:nargs])
                d = (clob - set(cand)) | {A[0]}
                if dst is not None:
                    d.add(dst)
            uses.append(u)
            defs.append(d)
            succ.append([j for j in nxt if j <= n])
        livein = [set() for _ in range(n + 1)]
        livein[n] = {A[0]}
        changed = True
        while changed:
            changed = False
            for i in range(n - 1, -1, -1):
                out = set()
                for j in succ[i]:
                    out |= livein[j]
                new = uses[i] | (out - defs[i])
                if new != livein[i]:
                    livein[i] = new
                    changed = True
        self.saves = 0
        self.across = {}
        owner = {h[1]: key for key, h in self.home.items() if h[0] == 'reg'}
        code = []
        for i, ins in enumerate(body):
            if ins[0] != 'call':
                code.append(ins)
                continue
            name, nargs, cand, clob, dst, w = ins[1:]
            out = set()
            for j in succ[i]:
                out |= livein[j]
            for r in out:
                if r in owner and r != dst:
                    d = self.across.setdefault(owner[r], {})
                    d[name] = d.get(name, 0) + w
            save = [r for r in cand if r in out and r != dst]
            self.saves = max(self.saves, len(save))
            for k, r in enumerate(save):
                code.append(('store', r, SP, W * (self.savebase + k)))
            ret = self.label()
            code.append(('loc', LINK, ret))
            code.append(('jump', 'f_' + name))
            code.append(('label', ret))
            if dst is not None and dst != A[0]:
                code.append(('mov', dst, A[0]))
            for k, r in enumerate(save):
                code.append(('load', r, SP, W * (self.savebase + k)))
        return code


class Program:
    def __init__(self, size, data, funcs, hand=None):
        self.size = size
        self.data = data
        self.nlabel = 0
        self.funcs = {}
        for f in funcs:
            self.funcs[f['name']] = Func(f, self)
        self.clobber = {}
        self.hand = hand or {}     # name -> (lines, registers used)

    def order(self):
        """Functions callees first (DFS post-order from main)."""
        seen = []
        state = {}

        def dfs(n):
            state[n] = 1
            for c, _ in self.funcs[n].calls:
                if c not in state:
                    dfs(c)
            state[n] = 2
            seen.append(n)
        dfs('main')
        for n in self.funcs:
            if n not in state:
                dfs(n)
        return seen

    def compile(self):
        out = []
        for n in self.order():
            f = self.funcs[n]
            if n in self.hand:
                # written by hand: its code as it is; callers save what it
                # may clobber (the fixed roles and the registers it uses)
                lines, used = self.hand[n]
                self.clobber[n] = set(FIXED) | used
                out += [('label', 'f_' + n), ('raw', lines)]
                continue
            for extra in ([2, 1, 0] if not f.calls else [0]):
                try:
                    f.allocate(self.clobber, None, extra)
                    f.compile()
                    f.allocate(self.clobber, f.across, extra)
                    code = f.compile()
                    break
                except CompileError as e:
                    if 'temporaries' not in str(e) or extra == 0:
                        raise
            cl = set(FIXED) | f.regs
            for c, _ in f.calls:
                if c in self.clobber:
                    cl |= self.clobber[c]
                else:
                    cl |= set(ALLOC)
            self.clobber[n] = cl
            out += code
        # stack overflow: set the flag a[size] (below the stack) and halt
        out += [('label', 'overflow'), ('const', T[0], W * self.size),
                ('add', T[0], ('reg', BASE)), ('const', T[1], 1),
                ('store', T[1], T[0], 0), ('const', A[0], 98),
                ('jump', 'halt')]
        return branches(out)


NEGATE = {'eq': 'ne', 'ne': 'eq', 'lo': 'hs', 'hs': 'lo', 'tst': 'ntst',
          'ntst': 'tst'}


def branches(code):
    """jcmp c, r, s, L1; jump L2; L1: becomes jcmp (not c), r, s, L2; L1:
    (one branch less); code after an unconditional jump up to the next
    label is dropped, and so is a jump to a label that directly follows
    (possibly after other labels)."""
    code = reachable(code)
    out = []
    i = 0
    while i < len(code):
        ins = code[i]
        if ins[0] == 'jcmp' and i + 2 < len(code) and \
                code[i + 1][0] == 'jump' and code[i + 2] == ('label', ins[4]):
            out.append(('jcmp', NEGATE[ins[1]], ins[2], ins[3],
                        code[i + 1][1]))
            i += 2
            continue
        out.append(ins)
        i += 1
    return reachable(out)


def reachable(code):
    out = []
    dead = False
    for ins in code:
        if ins[0] == 'label':
            dead = False
        if not dead:
            out.append(ins)
        if ins[0] in ('jump', 'jumpreg'):
            dead = True
    res = []
    for i, ins in enumerate(out):
        if ins[0] == 'jump':
            k = i + 1
            while k < len(out) and out[k][0] == 'label':
                if out[k][1] == ins[1]:
                    break
                k += 1
            if k < len(out) and out[k] == ('label', ins[1]):
                continue
        res.append(ins)
    return res


# --- checker: every instruction in the subset ---

def check(code):
    regs = set(range(31)) - {18, 26}
    for ins in code:
        op = ins[0]
        if op in ('label', 'raw'):
            continue
        if op == 'const':
            assert ins[1] in regs and 0 <= ins[2] <= MASK, ins
        elif op in ('add', 'sub', 'and', 'or', 'xor'):
            assert ins[1] in regs, ins
            if ins[2][0] == 'imm':
                assert imm_ok(op, ins[2][1]), ins
            else:
                assert ins[2][1] in regs, ins
        elif op == 'mov':
            assert ins[1] in regs and ins[2] in regs, ins
        elif op in ('mul', 'mulh', 'div'):
            assert ins[1] in regs and ins[2][0] == 'reg' and \
                ins[2][1] in regs, ins
        elif op == 'adds':
            assert ins[1] in regs, ins
            if ins[2][0] == 'imm':
                assert imm_arith(ins[2][1]), ins
            else:
                assert ins[2][1] in regs, ins
        elif op == 'adc':
            assert ins[1] in regs and ins[2][0] == 'reg' and \
                (ins[2][1] in regs or ins[2][1] == ZERO), ins
        elif op == 'carry':
            assert ins[1] in regs, ins
        elif op in ('lsl', 'lsr'):
            if ins[2][0] == 'imm':
                assert 0 < ins[2][1] < 64, ins
            else:
                assert ins[2][1] == SHC, ins
        elif op in ('load', 'store'):
            off = ins[3]
            assert (ins[1] in regs or (op == 'store' and ins[1] == ZERO)) \
                and ins[2] in regs, ins
            if isinstance(off, tuple):
                assert off[0] == 'reg' and off[1] in regs, ins
            else:
                assert -256 <= off <= 255 or \
                    (0 <= off <= 32760 and off % 8 == 0), ins
        elif op == 'jcmp':
            assert ins[1] in ('eq', 'ne', 'lo', 'hs', 'tst', 'ntst'), ins
            if ins[3][0] == 'imm':
                assert imm_ok('and' if ins[1] in ('tst', 'ntst') else ins[1],
                              ins[3][1]), ins
        elif op in ('jump', 'loc', 'jumpreg'):
            pass
        else:
            raise AssertionError(ins)


# --- printers ---

def print_asm(code):
    def o(x):
        return ('#%d' % x[1]) if x[0] == 'imm' else 'r%d' % x[1]
    out = []
    for ins in code:
        op = ins[0]
        if op == 'label':
            out.append(ins[1] + ':')
        elif op == 'const':
            out.append('  const r%d, %d' % (ins[1], ins[2]))
        elif op in ('add', 'sub', 'and', 'or', 'xor', 'lsl', 'lsr', 'mul',
                    'mulh', 'div', 'adds'):
            out.append('  %s r%d, r%d, %s' % (op, ins[1], ins[1], o(ins[2])))
        elif op == 'adc':
            x = 'zero' if ins[2][1] == ZERO else 'r%d' % ins[2][1]
            out.append('  adc r%d, r%d, %s' % (ins[1], ins[1], x))
        elif op == 'carry':
            out.append('  carry r%d' % ins[1])
        elif op == 'mov':
            out.append('  mov r%d, r%d' % (ins[1], ins[2]))
        elif op in ('load', 'store'):
            t = 'zero' if ins[1] == ZERO else 'r%d' % ins[1]
            if isinstance(ins[3], tuple):
                out.append('  %s %s, [r%d, r%d, lsl 3]' % (op, t, ins[2],
                                                         ins[3][1]))
            else:
                out.append('  %s %s, [r%d, #%d]' % (op, t, ins[2], ins[3]))
        elif op == 'jcmp':
            out.append('  jcmp %s, r%d, %s, %s' % (ins[1], ins[2], o(ins[3]),
                                                  ins[4]))
        elif op == 'loc':
            out.append('  loc r%d, %s' % (ins[1], ins[2]))
        elif op == 'jumpreg':
            out.append('  jumpreg r%d' % ins[1])
        elif op == 'jump':
            out.append('  jump %s' % ins[1])
        elif op == 'raw':
            out += ['  hand ' + l.strip() for l in ins[1] if l.strip()]
    return '\n'.join(out) + '\n'


def arm_const(r, v):
    out = ['  movz x%d, #%d' % (r, v & 0xFFFF)]
    for k in (1, 2, 3):
        p = (v >> (16 * k)) & 0xFFFF
        if p:
            out.append('  movk x%d, #%d, lsl %d' % (r, p, 16 * k))
    return out


def three_reg(code):
    """AArch64 peephole (default, off with --two-reg): mov t, s directly
    followed by op t, t, x becomes op t, s, x (op3), with x != t, which
    maps to x86 as mov t, s; op t, x."""
    ops = ('add', 'sub', 'and', 'or', 'xor', 'lsl', 'lsr', 'mul', 'mulh',
           'div', 'adds', 'adc')
    out = []
    i = 0
    while i < len(code):
        ins = code[i]
        if ins[0] == 'mov' and i + 1 < len(code):
            nxt = code[i + 1]
            if nxt[0] in ops and nxt[1] == ins[1]:
                x = nxt[2]
                if x == ('reg', ins[1]):
                    x = ('reg', ins[2])
                out.append(('op3', nxt[0], ins[1], ins[2], x))
                i += 2
                continue
        out.append(ins)
        i += 1
    return out


def print_arm(code):
    out = []
    cc = {'eq': 'eq', 'ne': 'ne', 'lo': 'lo', 'hs': 'hs', 'tst': 'eq',
          'ntst': 'ne'}
    if THREE:
        code = three_reg(code)
    for ins in code:
        op = ins[0]
        if op == 'label':
            out.append(ins[1] + ':')
        elif op == 'op3':
            name = {'or': 'orr', 'xor': 'eor', 'div': 'udiv',
                    'mulh': 'umulh'}.get(ins[1], ins[1])
            x = ins[4]
            o = ('#%d' % x[1]) if x[0] == 'imm' else 'x%d' % x[1]
            if x == ('reg', ZERO):
                o = 'xzr'
            out.append('  %s x%d, x%d, %s' % (name, ins[2], ins[3], o))
        elif op == 'const':
            out += arm_const(ins[1], ins[2])
        elif op in ('add', 'sub', 'and', 'or', 'xor'):
            name = {'or': 'orr', 'xor': 'eor'}.get(op, op)
            s = ins[2]
            o = ('#%d' % s[1]) if s[0] == 'imm' else 'x%d' % s[1]
            out.append('  %s x%d, x%d, %s' % (name, ins[1], ins[1], o))
        elif op == 'mov':
            out.append('  mov x%d, x%d' % (ins[1], ins[2]))
        elif op == 'adds':
            s = ins[2]
            o = ('#%d' % s[1]) if s[0] == 'imm' else 'x%d' % s[1]
            out.append('  adds x%d, x%d, %s' % (ins[1], ins[1], o))
        elif op == 'adc':
            x = 'xzr' if ins[2][1] == ZERO else 'x%d' % ins[2][1]
            out.append('  adc x%d, x%d, %s' % (ins[1], ins[1], x))
        elif op == 'carry':
            out.append('  adc x%d, xzr, xzr' % ins[1])
        elif op in ('mul', 'mulh', 'div'):
            name = {'mul': 'mul', 'mulh': 'umulh', 'div': 'udiv'}[op]
            out.append('  %s x%d, x%d, x%d' % (name, ins[1], ins[1],
                                                ins[2][1]))
        elif op in ('lsl', 'lsr'):
            s = ins[2]
            o = ('#%d' % s[1]) if s[0] == 'imm' else 'x%d' % s[1]
            out.append('  %s x%d, x%d, %s' % (op, ins[1], ins[1], o))
        elif op in ('load', 'store'):
            t = 'xzr' if ins[1] == ZERO else 'x%d' % ins[1]
            name = 'ldr' if op == 'load' else 'str'
            if isinstance(ins[3], tuple):
                out.append('  %s %s, [x%d, x%d, lsl #3]' % (name, t, ins[2],
                                                          ins[3][1]))
            else:
                out.append('  %s %s, [x%d, #%d]' % (name, t, ins[2],
                                                   ins[3]))
        elif op == 'jump':
            out.append('  b %s' % ins[1])
        elif op == 'jcmp':
            s = ins[3]
            o = ('#%d' % s[1]) if s[0] == 'imm' else 'x%d' % s[1]
            name = 'tst' if ins[1] in ('tst', 'ntst') else 'cmp'
            out.append('  %s x%d, %s' % (name, ins[2], o))
            out.append('  b.%s %s' % (cc[ins[1]], ins[4]))
        elif op == 'loc':
            out.append('  adr x%d, %s' % (ins[1], ins[2]))
        elif op == 'jumpreg':
            out.append('  br x%d' % ins[1])
        elif op == 'raw':
            out += ins[1]
        else:
            raise AssertionError(ins)
    return out


def print_hol(code, size, flag, data):
    """The program for the HOL Light rule ARM_COMPUTE (hol/arm_rule.ml): the
    memory size in words, the index of the overflow flag, the number of
    instruction words and the words (the AArch64 code assembled by as,
    starting with a branch to main; halt is the address just after the
    code), the number of data words and the data, one per line."""
    import os
    import struct
    import subprocess
    import tempfile
    lines = ['  .text', '  b f_main'] + print_arm(code) + ['halt:']
    with tempfile.TemporaryDirectory() as d:
        src, obj, bin = (os.path.join(d, f) for f in ('h.s', 'h.o', 'h.bin'))
        open(src, 'w').write('\n'.join(lines) + '\n')
        subprocess.run(['as', '-o', obj, src], check=True)
        subprocess.run(['objcopy', '-O', 'binary', '-j', '.text', obj, bin],
                       check=True)
        raw = open(bin, 'rb').read()
    words = struct.unpack('<%dI' % (len(raw) // 4), raw)
    out = [str(size), str(flag), str(len(words))]
    out += [str(w) for w in words]
    out.append(str(len(data)))
    out += [str(x) for x in data]
    return '\n'.join(out) + '\n'



# --- functions written by hand (--asm) ---

NOWRITE = ('str', 'stur', 'cmp', 'cmn', 'tst', 'b', 'br')


def read_hand(path, funcs):
    """The functions of an assembly file of hand-written functions: each
    starts with a label f_NAME (NAME a function of the C program, which
    stays the specification and the version of the gcc export without
    asm) and ends before the next one.  Checked: only registers with a
    fixed role in cc.py (x0-x8, x30) or allocated by it, x9 (the base of
    a) and x30 only read, x10 (cc.py's stack) not used, no directives,
    labels only local numbers (1:, 2b, 3f) defined in the same function,
    branches inside the function or to halt, and every instruction in the
    subset (assembled by as, decoded by intro/insubset.py, the mirror of
    the HOL decoder).  Returns name -> (lines, registers used)."""
    import os
    import subprocess
    import tempfile
    text = open(path).read()
    names = {f['name']: f for f in funcs}
    hand = {}
    cur = None
    for line in text.split('\n'):
        code = line.split('//')[0].strip()
        m = re.match(r'f_(\w+):$', code)
        if m:
            cur = m.group(1)
            if cur not in names:
                raise CompileError('%s: f_%s is not a function of the '
                                   'program' % (path, cur))
            if cur == 'main' or len(names[cur]['params']) > len(A):
                raise CompileError('%s: %s cannot be written by hand'
                                   % (path, cur))
            if cur in hand:
                raise CompileError('%s: f_%s twice' % (path, cur))
            hand[cur] = []
            continue
        if cur is None:
            if code:
                raise CompileError('%s: code before the first f_NAME:'
                                   % path)
            continue
        hand[cur].append(line.rstrip())
    allowed = FIXED | set(ALLOC) | {BASE}
    out = {}
    for name, lines in hand.items():
        used = set()
        defined = []
        for i, line in enumerate(lines):
            code = line.split('//')[0].strip()
            m = re.match(r'(\w+):\s*(.*)$', code)
            if m:
                if not m.group(1).isdigit():
                    raise CompileError('%s: label %s in f_%s (only local '
                                       'numbers)' % (path, m.group(1), name))
                defined.append((m.group(1), i))
                code = m.group(2)
            if not code:
                continue
            if code.startswith('.'):
                raise CompileError('%s: directive in f_%s: %s'
                                   % (path, name, code))
            mn = code.split()[0]
            ops = [o.strip() for o in code[len(mn):].split(',')]
            regs = [int(r) for r in re.findall(r'\bx(\d+)\b', code)]
            bad = [r for r in regs if r not in allowed]
            if bad:
                raise CompileError('%s: f_%s uses x%d: %s'
                                   % (path, name, bad[0], code))
            used |= set(regs)
            if mn not in NOWRITE and not mn.startswith('b.') and ops and \
                    ops[0] in ('x%d' % BASE, 'x%d' % LINK):
                raise CompileError('%s: f_%s writes %s: %s'
                                   % (path, name, ops[0], code))
            if mn in ('b', 'adr') or mn.startswith('b.'):
                t = ops[-1]
                if not (re.match(r'\d+[bf]$', t) or
                        (t == 'halt' and mn != 'adr')):
                    raise CompileError('%s: f_%s jumps outside: %s'
                                       % (path, name, code))
        # local references: a definition in the right direction
        for i, line in enumerate(lines):
            code = line.split('//')[0]
            for n, d in re.findall(r'\b(\d+)([bf])\b', code):
                if d == 'b':
                    ok = any(m == n and j <= i for m, j in defined)
                else:
                    ok = any(m == n and j > i for m, j in defined)
                if not ok:
                    raise CompileError('%s: f_%s: %s%s not defined in the '
                                       'function' % (path, name, n, d))
        out[name] = (lines, used - {BASE})
    insubset = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                            '..', 'intro', 'insubset.py')
    with tempfile.TemporaryDirectory() as d:
        src, obj = os.path.join(d, 'hand.s'), os.path.join(d, 'hand.o')
        body = ['  .text']
        for name, (lines, _) in out.items():
            body += ['f_%s:' % name] + lines
        open(src, 'w').write('\n'.join(body) + '\n')
        subprocess.run(['as', '-o', obj, src], check=True)
        r = subprocess.run(['python3', '-I', insubset, obj],
                           capture_output=True, text=True)
        if r.returncode != 0:
            raise CompileError('%s: not in the subset:\n%s'
                               % (path, r.stdout + r.stderr))
    return out



# --- export as a gcc/clang program (--gcc) ---

def print_gcc(text, src, funcs, hand, hand_path):
    """A self-contained C program for gcc or clang that runs as the cc.py
    build: the source text (unsigned as unsigned long, main renamed), the
    builtins mulhi and carry (unsigned __int128) and halt, prototypes, and
    main, which exits with the result (as the wrapper of a cc.py build
    does).  Compiled with -DCC_DUMP=k it first prints the result and the
    words a[k + 1 .. k + n], n = a[k] (a block with a count, as
    ARM_COMPUTE reports it).  The functions written by hand are included
    as asm on AArch64 (unless -DCC_NO_ASM), each behind a trampoline from
    the C calling convention to cc.py's (arguments x0, x2, x3, x4, x9 the
    address of a, return by br x30; the callee-saved registers it uses are
    saved); otherwise their C definitions are used.  Differences: the
    stack is the C stack (cc.py's halts with 98 on overflow), and __trace
    is not supported."""
    called = set()
    for f in funcs:
        def g(x):
            if x[0] == 'call':
                called.add(x[1])
            elif x[0] == 'carry':
                called.add('carry')
            elif x[0] == 'bin' and x[1] == 'H':
                called.add('mulhi')
        walk_stmt(f['body'], lambda s, d: None, lambda e, d: walk_expr(e, g))
    if '__trace' in called:
        raise CompileError('--gcc: __trace is not supported')

    def proto(name, f):
        ps = ', '.join('unsigned' for _ in f['params']) or 'void'
        return '%s %s(%s);' % (f['type'], name, ps)

    def args(f):
        return ', '.join('x%d' % k for k in range(len(f['params'])))

    # the source with the hand-written functions' definitions renamed
    edits = sorted((f['span'], f['name']) for f in funcs if f['name'] in hand)
    body = []
    pos = 0
    for (i, j), name in edits:
        body.append(text[pos:i])
        body.append('cc_c_' + name)
        pos = j
    body.append(text[pos:])
    out = ['/* %s as a gcc/clang program, exported by tools/cc.py%s.'
           % (os.path.basename(src),
              ('\n   (functions written by hand: %s)' %
               os.path.basename(hand_path)) if hand else ''),
           '   Exit status: the result of main.  -DCC_DUMP=k: print the',
           '   result and the block a[k + 1 .. k + a[k]] first.  The',
           '   functions written by hand run as asm on AArch64, unless',
           '   -DCC_NO_ASM. */',
           '',
           '#include <stdio.h>',
           '#include <stdlib.h>',
           '',
           '#if defined(__aarch64__) && !defined(CC_NO_ASM)',
           '#define CC_ASM 1',
           '#else',
           '#define CC_ASM 0',
           '#endif',
           '']
    if 'mulhi' in called:
        out += ['static unsigned long mulhi(unsigned long x, unsigned long y)',
                '{',
                '  return (unsigned long)(((unsigned __int128)x * y) >> 64);',
                '}',
                '']
    if 'carry' in called:
        out += ['static unsigned long carry(unsigned long x, unsigned long y,',
                '                           unsigned long z)',
                '{',
                '  return (unsigned long)(((unsigned __int128)x + y + z) >>',
                '                         64);',
                '}',
                '']
    out += ['void cc_halt(unsigned long e);',
           '',
           '#define halt cc_halt',
           '#define unsigned unsigned long',
           '#define main cc_main',
           '']
    for f in funcs:
        out.append(proto(f['name'], f))
        if f['name'] in hand:
            out.append(proto('cc_c_' + f['name'], f))
    out += ['', ''.join(body).rstrip('\n'), '']
    if hand:
        out.append('#if CC_ASM')
        for name in hand:
            f = next(g for g in funcs if g['name'] == name)
            ps = ''.join('unsigned, ' for _ in f['params'])
            out.append('%s cc_asm_%s(%sunsigned *);' % (f['type'], name, ps))
        out += ['#endif', '']
        for name in hand:
            f = next(g for g in funcs if g['name'] == name)
            ps = ', '.join('unsigned x%d' % k
                           for k in range(len(f['params']))) or 'void'
            xs = args(f)
            out += ['%s %s(%s)' % (f['type'], name, ps), '{',
                    '#if CC_ASM',
                    '  return cc_asm_%s(%s%sa);' % (name, xs,
                                                    ', ' if xs else ''),
                    '#else',
                    '  return cc_c_%s(%s);' % (name, xs),
                    '#endif', '}', '']
    out += ['#undef main',
            '#undef unsigned',
            '',
            'void cc_halt(unsigned long e)',
            '{',
            '#ifdef CC_DUMP',
            '  unsigned long i;',
            '  printf("%lu\\n", e);',
            '  for (i = 0; i < a[CC_DUMP]; i++)',
            '    printf(i ? " %lu" : "%lu", a[CC_DUMP + 1 + i]);',
            '  printf("\\n");',
            '#endif',
            '  exit((int)e);',
            '}',
            '',
            'int main(void)',
            '{',
            '  cc_halt(cc_main());',
            '  return 0;',
            '}']
    if hand:
        asm = []
        for name, (lines, used) in hand.items():
            f = next(g for g in funcs if g['name'] == name)
            k = len(f['params'])
            saved = sorted(r for r in used if 19 <= r <= 28)
            pairs = [saved[i:i + 2] for i in range(0, len(saved), 2)]
            asm += ['  .text', '  .p2align 2',
                    '  .type cc_asm_%s, %%function' % name,
                    'cc_asm_%s:' % name,
                    '  stp x29, x30, [sp, #-16]!',
                    '  mov x29, sp']
            for p in pairs:
                if len(p) == 2:
                    asm.append('  stp x%d, x%d, [sp, #-16]!' % tuple(p))
                else:
                    asm.append('  str x%d, [sp, #-16]!' % p[0])
            asm.append('  mov x9, x%d' % k)
            for j in range(k - 1, 0, -1):
                asm.append('  mov x%d, x%d' % (A[j], j))
            asm.append('  bl cc_hand_%s' % name)
            for p in reversed(pairs):
                if len(p) == 2:
                    asm.append('  ldp x%d, x%d, [sp], #16' % tuple(p))
                else:
                    asm.append('  ldr x%d, [sp], #16' % p[0])
            asm += ['  ldp x29, x30, [sp], #16', '  ret',
                    '  .size cc_asm_%s, . - cc_asm_%s' % (name, name),
                    'cc_hand_%s:' % name]
            for l in lines:
                code = l.split('//')[0].rstrip()
                if code.strip():
                    asm.append(re.sub(r'\bhalt\b', 'cc_halt', code))
        out += ['', '#if CC_ASM', '__asm__(']
        out += ['  "%s\\n"' % l.replace('\\', '\\\\').replace('"', '\\"')
                for l in asm]
        out += [');', '#endif']
    return '\n'.join(out) + '\n'


def x86_registers():
    """Only the register numbers that exist on x86-64 too (0-15 without
    4 = rsp and 5 = rbp)."""
    global A, T, BASE, SP, LINK, TLINK, ALLOC, FIXED
    A = [0, 2, 3, 6]
    T = [7, 8, 9, 10]
    BASE = 11
    SP = 12
    LINK = 13
    TLINK = 15
    ALLOC = [14, 15]
    FIXED = set(A) | {SHC} | set(T) | {LINK}


def main():
    args = sys.argv[1:]
    stack = 65536
    hol = None
    gcc = None
    asm = None
    global THREE
    global REGIDX
    while args[0] in ('--stack', '--hol', '--x86-registers', '--two-reg',
                      '--no-regidx', '--asm', '--gcc'):
        if args[0] == '--no-regidx':
            REGIDX = False
            args = args[1:]
            continue
        if args[0] == '--x86-registers':
            x86_registers()
            args = args[1:]
            continue
        if args[0] == '--two-reg':
            THREE = False
            args = args[1:]
            continue
        if args[0] == '--stack':
            stack = int(args[1])
        elif args[0] == '--asm':
            asm = args[1]
        elif args[0] == '--gcc':
            gcc = args[1]
        else:
            hol = args[1]
        args = args[2:]
    src = args[0]
    text = open(src).read()
    spans = []
    size, data, funcs = Parser(tokenize(text, spans), spans).program()
    hand = {}
    if asm is not None:
        if ALLOC != [11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 27,
                     28, 29]:
            raise CompileError('--asm: only with the AArch64 registers')
        hand = read_hand(asm, funcs)
    if gcc is not None:
        open(gcc, 'w').write(print_gcc(text, src, funcs, hand, asm))
        if len(args) < 2:
            return
    out = args[1]
    prog = Program(size + stack, data, funcs, hand)
    prog.size = size
    code = prog.compile()
    check(code)
    if hol is not None:
        open(hol, 'w').write(print_hol(code, size + stack, size, data))
    if len(args) > 2:
        open(args[2], 'w').write(print_asm(code))
    lines = ['  .text', '  .global main_entry', 'main_entry:',
             '  b f_main']
    lines += print_arm(code)
    if len(data) % 2:
        data = data + [0]
    lines += ['', '  .data', '  .balign 16', '  .global a', 'a:']
    for k in range(0, len(data), 8):
        lines.append('  .quad ' + ', '.join(str(x) for x in data[k:k + 8]))
    lines += ['  .global a_datasize',
              '  .set a_datasize, %d' % (W * len(data)),
              '', '  .bss', '  .balign 16', '  .global a_rest', 'a_rest:',
              '  .zero %d' % (W * (size + stack - len(data))),
              '  .global a_end', 'a_end:']
    open(out, 'w').write('\n'.join(lines) + '\n')


main()

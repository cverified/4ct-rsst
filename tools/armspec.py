#!/usr/bin/env python3
"""Write doc/armspec.tex: the activation conditions of ARM_COMPUTE (the
signature and the theorems that arm_activate checks) in the HOL Light
syntax a user types, taken from the lists in hol/arm_rule.ml (so the
document shows exactly what is checked) and the datatype declarations
in hol/arm_machine.ml.

Usage: armspec.py hol/arm_rule.ml hol/arm_machine.ml doc/armspec.tex
"""

import re
import sys

STRING = re.compile(r'"((?:[^"\\]|\\.)*)"|\{\|(.*?)\|\}|(\d+)', re.S)

ORIGIN = {
    'bool': 'fusion.ml', 'fun': 'fusion.ml', '=': 'fusion.ml',
    'num': 'nums.ml', 'prod': 'pair.ml', 'list': 'ind_types.ml',
    'option': 'ind_types.ml',
    'T': 'bool.ml', 'F': 'bool.ml', '~': 'bool.ml', '/\\': 'bool.ml',
    '\\/': 'bool.ml', '==>': 'bool.ml', '!': 'bool.ml', '?': 'bool.ml',
    'COND': 'class.ml', 'LET': 'pair.ml', 'LET_END': 'pair.ml',
    'NUMERAL': 'nums.ml', 'BIT0': 'nums.ml',
    'BIT1': 'nums.ml', '_0': 'nums.ml', 'SUC': 'nums.ml',
    '+': 'arith.ml', '-': 'arith.ml', '*': 'arith.ml', '<': 'arith.ml',
    'ODD': 'arith.ml', '<=': 'arith.ml', 'DIV': 'arith.ml',
    'MOD': 'arith.ml', 'EXP': 'arith.ml', ',': 'pair.ml', 'FST': 'pair.ml',
    'SND': 'pair.ml', 'SOME': 'ind_types.ml',
    'NONE': 'ind_types.ml', 'CONS': 'ind_types.ml', 'NIL': 'ind_types.ml',
    'LENGTH': 'lists.ml', 'EL': 'lists.ml'}

GROUPS = [
    ('Logic', ['=', 'T', 'F', '~', '/\\', '\\/', '==>', '!', '?',
               'COND', 'LET', 'LET_END']),
    ('Numbers', ['NUMERAL', 'BIT0', 'BIT1', '_0', 'SUC', '+', '-', '*',
                 '<', '<=', 'DIV', 'MOD', 'EXP', 'ODD']),
    ('Pairs, options, lists', [',', 'FST', 'SND', 'SOME', 'NONE', 'CONS',
                               'NIL', 'LENGTH', 'EL']),
    ('Constructors of the instruction and state types', None),
    ('Machine constants', 'ARM_')]


def unescape(s):
    return re.sub(r'\\(.)', lambda m: '\n' if m.group(1) == 'n'
                  else m.group(1), s)


def ocaml_list(src, name, cols=False):
    """The literals (strings and integers) of the list `let name = ...`,
    up to the next blank line; with cols, strings come with the column
    where their text starts in the source."""
    i = src.index('let %s =' % name)
    j = src.index('\n\n', i)
    # join string literals concatenated with ^
    src = src[:i] + re.sub(r'"\s*\^\s*"', '', src[i:j]) + src[j:]
    j = src.index('\n\n', i)
    out = []
    for m in STRING.finditer(src, i + len('let %s =' % name), j):
        if m.group(3) is not None:
            out.append(int(m.group(3)))
            continue
        g = 1 if m.group(1) is not None else 2
        text = unescape(m.group(1)) if g == 1 else m.group(2)
        col = m.start(g) - (src.rfind('\n', 0, m.start(g)) + 1)
        out.append((text, col) if cols else text)
    return out


def conjuncts(s):
    """Number of top-level conjuncts of a statement (a statement that
    starts with a quantifier is one conjunct: its body extends to the
    end)."""
    if s.lstrip().startswith('!'):
        return 1
    depth, n = 0, 1
    for k, c in enumerate(s):
        if c == '(':
            depth += 1
        elif c == ')':
            depth -= 1
        elif depth == 0 and s.startswith('/\\', k):
            n += 1
    return n


def tex(s):
    rep = {'\\': r'\textbackslash{}', '_': r'\_', '#': r'\#',
           '~': r'\textasciitilde{}', '^': r'\textasciicircum{}',
           '&': r'\&', '%': r'\%', '$': r'\$', '{': r'\{', '}': r'\}'}
    return ''.join(rep.get(c, c) for c in s)


def theorem(label, s, col=0, width=0):
    """A statement as a theorem, keeping the layout of the source (where
    its text starts in column col; continuation lines in the source are
    one column to the left of the text they align with, because of the
    opening {|)."""
    lines = s.split('\n')
    width = max(width, len(label) + 1)
    out = [label.ljust(width) + '|- ' + lines[0].strip()]
    for line in lines[1:]:
        stripped = line.lstrip()
        ind = len(line) - len(stripped)
        out.append(' ' * (width + 3 + max(ind - col + 1, 0)) + stripped)
    return '\n'.join(out)


def verbatim(text):
    return ['\\begin{Verbatim}', text, '\\end{Verbatim}']


def main():
    rule_file, machine_file, out_file = sys.argv[1:4]
    rule = open(rule_file).read()
    machine = open(machine_file).read()
    types = ocaml_list(rule, 'arm_types')
    types = list(zip(types[0::2], types[1::2]))
    consts = ocaml_list(rule, 'arm_constants')
    consts = list(zip(consts[0::2], consts[1::2]))
    logic = ocaml_list(rule, 'arm_spec_logic')
    nums = ocaml_list(rule, 'arm_spec_num')
    defs = ocaml_list(rule, 'arm_spec_defs', True)
    steps = ocaml_list(rule, 'arm_spec_steps')
    datatypes = re.findall(r'define_type\s*"(.*?)";;', machine, re.S)
    ndefs = sum(conjuncts(d) for d, _ in defs)
    total = len(logic) + len(nums) + ndefs + len(steps)
    known = {c for _, cs in GROUPS if isinstance(cs, list) for c in cs}
    machine = [c for c, _ in consts
               if c.startswith('ARM_') and c != 'ARM_STATE']
    ctor = [c for c, _ in consts if c not in known and c not in machine]
    tydict = dict(consts)

    o = []
    o += [r'\documentclass[11pt]{article}',
          r'\usepackage[T1]{fontenc}',
          r'\usepackage{lmodern}',
          r'\usepackage[a4paper,margin=2.5cm]{geometry}',
          r'\usepackage{fancyvrb}',
          r'\usepackage{longtable}',
          r'\usepackage{booktabs}',
          r'\fvset{fontsize=\small}',
          r'\title{The activation conditions of \texttt{ARM\_COMPUTE}}',
          r'\author{Generated from \texttt{hol/arm\_rule.ml} by'
          r' \texttt{tools/armspec.py}}',
          r'\date{}',
          r'\begin{document}',
          r'\maketitle',
          '']
    o += [r'\section{The rule}',
          '',
          r'The rule \texttt{ARM\_COMPUTE} (in \texttt{hol/arm\_rule.ml},'
          r' loaded right after \texttt{parser.ml}) runs a machine-code'
          r' program natively and gives',
          '']
    o += verbatim('''   A |- !c b. ARM_PLACE code size c b ==>
              !s s'. ARM_INITIAL code c regs data b size s /\\
                     ARM_STEPS code c b size s s'
                     ==> ARM_HALTED code c s' \\/
                         ?s''. ARM_STEP code c b size s' s''
   ---------------------------------------------------- ARM_COMPUTE outs lo
   A, ARM_COMPUTATION |- ?s s'.
     ARM_INITIAL code c0 regs' data b0 size s /\\
     ARM_STEPS code c0 b0 size s s' /\\ ARM_HALTED code c0 s' /\\
     ARM_REGS s' [i1,v1; ...] /\\
     ARM_MEM s' lo' = LENGTH [w1; ...; wn] /\\
     ARM_WORDS s' (lo' + 8) [w1; ...; wn]''')
    o += ['',
          r'The program \verb|code| is a list of AArch64 instruction words'
          r' (instruction $k$ at address $c + 4k$), \verb|data| are the'
          r' initial words of the data memory at $b$ (the rest of its'
          r' \verb|size| words is 0), \verb|regs| gives initial registers.'
          r'  The safety theorem holds for every placement allowed by'
          r' \verb|ARM_PLACE|; the rule chooses $c_0$ and $b_0$ itself, and'
          r' \verb|regs| and \verb|lo| may be given in terms of $c$ and $b$'
          r" (\verb|regs'|, \verb|lo'| are their instances)."
          r'  The registers \verb|outs| are reported, and the memory after'
          r' \verb|lo|: the word at \verb|lo| is the number $n$ of words'
          r' $w_1, \ldots, w_n$ that follow it.'
          r'  \verb|ARM_COMPUTATION| is defined as \verb|F|, unfolded:',
          '']
    o += verbatim('   ARM_COMPUTATION = '
                  '((\\p. p) = (\\p. (\\x. x) = (\\x. x)))')
    o += ['',
          r'so the rule cannot make HOL Light inconsistent.  It is only'
          r' enabled by',
          '']
    o += verbatim('  arm_activate : thm list -> unit')
    o += ['',
          r'which checks, at the time it is called:',
          r'\begin{enumerate}',
          r'\item the types of Section~\ref{types} exist with the given'
          r' arities;',
          r'\item the constants of Section~\ref{constants} exist with the'
          r' given types (up to renaming of type variables);',
          r'\item the %d statements of Section~\ref{theorems} have no free'
          r' variables;' % total,
          r'\item the argument is a list of %d theorems without'
          r' hypotheses whose conclusions are, in this order, the'
          r' statements (up to renaming of bound variables).' % total,
          r'\end{enumerate}',
          r'From these theorems and the logic, the theorem the rule'
          r' returns can in principle be proved by unfolding the run.'
          r'  The theorems are proved, and the constants defined, much'
          r' later, by an ordinary file (\texttt{hol/arm\_machine.ml}).'
          r'  Below, the theorems are shown as a user of HOL Light'
          r' would see them after having proved them.  The column'
          r' ``usually from'' says where standard HOL Light defines a'
          r' type or constant; for the activation only the names, arities,'
          r' types and theorems matter.',
          '']
    o += [r'\section{Types}\label{types}',
          '',
          r'\begin{longtable}{lll}',
          r'\toprule',
          r'type & arity & usually from\\',
          r'\midrule']
    for name, n in types:
        o.append(r'\texttt{%s} & %d & \texttt{%s}\\'
                 % (tex(name), n, tex(ORIGIN.get(name, 'arm_machine.ml'))))
    o += [r'\bottomrule', r'\end{longtable}', '',
          r'The instruction types, as \texttt{hol/arm\_machine.ml}'
          r' defines them:', '']
    for d in datatypes:
        o += verbatim('  define_type "' + d.replace('\n', '\n  ') + '";;')
    o += ['', r'\section{Constants}\label{constants}', '']
    for title, cs in GROUPS:
        if cs is None:
            cs = ctor
        elif cs == 'ARM_':
            cs = machine
        o += [r'\subsection*{%s}' % title, '',
              r'\begin{longtable}{lp{8.5cm}l}',
              r'\toprule',
              r'constant & type & usually from\\',
              r'\midrule']
        for c in cs:
            ty = tex(tydict[c]).replace('->', r'->\allowbreak{}')
            o.append(r'\texttt{%s} & \raggedright\texttt{:%s} &'
                     r' \texttt{%s}\\'
                     % (tex(c), ty,
                        tex(ORIGIN.get(c, 'arm_machine.ml'))))
        o += [r'\bottomrule', r'\end{longtable}', '']
    o += [r'\section{Theorems}\label{theorems}', '',
          r'\subsection{Logic}', '',
          r'The definitions of the logical constants, as in'
          r' \texttt{bool.ml} (where they are the definitions themselves),'
          r' the two clauses of the conditional (\texttt{COND} is'
          r' defined later, in \texttt{class.ml}, with the choice'
          r' operator), and the equations of \texttt{let} and of pairs.', '']
    k = 1
    o += verbatim('\n'.join(theorem('(%d)' % (k + i), s, width=5)
                            for i, s in enumerate(logic)))
    k += len(logic)
    o += ['', r'\subsection{Numbers and lists}', '',
          r'Standard facts, stated with \verb|_0|, the constant behind'
          r' the numeral \verb|0| (\verb|0| is \verb|NUMERAL _0|), so that'
          r' they hold for the constants themselves; in HOL Light they'
          r' follow from \verb|NUMERAL|, \verb|BIT0_THM|, \verb|BIT1_THM|,'
          r' \verb|ADD_CLAUSES|, \verb|LENGTH|, \verb|EL|, \verb|ODD| and'
          r' arithmetic.', '']
    o += verbatim('\n'.join(theorem('(%d)' % (k + i), s, width=5)
                            for i, s in enumerate(nums)))
    k += len(nums)
    o += ['', r'\subsection{The machine}', '',
          r'The equations of the machine constants; each block is one'
          r' statement of \texttt{arm\_spec\_defs}, split into its'
          r' conjuncts by \texttt{arm\_activate}.'
          r'  \texttt{hol/arm\_machine.ml}'
          r' defines the constants by giving exactly these blocks to'
          r' \texttt{define}.', '']
    for s, col in defs:
        n = conjuncts(s)
        label = '(%d)' % k if n == 1 else '(%d-%d)' % (k, k + n - 1)
        o += verbatim(theorem(label, s, col, 8))
        k += n
    o += ['', r'\subsection{Steps}', '',
          r'Only the introduction rules of \texttt{ARM\_STEPS} (which'
          r' \texttt{hol/arm\_machine.ml} defines inductively, as the'
          r' reflexive transitive closure of \texttt{ARM\_STEP}).', '']
    o += verbatim('\n'.join(theorem('(%d)' % (k + i), st, width=8)
                            for i, st in enumerate(steps)))
    k += len(steps)
    assert k == total + 1
    o += ['', r'\end{document}', '']
    open(out_file, 'w').write('\n'.join(o))


main()

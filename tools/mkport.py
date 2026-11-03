#!/usr/bin/env python3
"""Write a port: the static array (of SIZE words) with the configurations
of unavoidable.conf as initializer, followed by the code files.

Usage: mkport.py unavoidable.conf SIZE out.c code.c ..."""

import sys

WIDTH = 79


def configurations(path):
    lines = open(path).read().split('\n')
    pos = 0
    confs = []
    while True:
        while pos < len(lines) and lines[pos].strip() == '':
            pos += 1
        if pos >= len(lines):
            return confs
        pos += 1
        head = [int(x) for x in lines[pos].split()]
        pos += 1
        assert len(head) == 4
        n = head[0]
        contract = [int(x) for x in lines[pos].split()]
        pos += 1
        assert len(contract) == 2 * contract[0] + 1
        data = head + contract
        for i in range(n):
            row = [int(x) for x in lines[pos].split()]
            pos += 1
            assert len(row) == row[1] + 2
            data += row
        coords = 0
        while coords < n:
            coords += len(lines[pos].split())
            pos += 1
        assert coords == n and lines[pos].strip() == ''
        confs.append(data)


def main():
    conf, size, out = sys.argv[1:4]
    codes = [open(c).read() for c in sys.argv[4:]]
    confs = configurations(conf)
    numbers = [x for c in confs for x in c] + [0]
    assert len(numbers) < 100000
    text = ['static unsigned a[%d] = {' % int(size)]
    line = ''
    for k, x in enumerate(numbers):
        item = str(x) + (',' if k < len(numbers) - 1 else '')
        if line and len(line) + 1 + len(item) > WIDTH:
            text.append(line)
            line = ''
        line = item if not line else line + ' ' + item
    text.append(line)
    text.append('};')
    with open(out, 'w') as f:
        f.write('\n\n'.join(['\n'.join(text)] + [c.strip('\n') for c in codes])
                + '\n')


main()

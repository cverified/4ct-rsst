#!/usr/bin/env python3
"""Write a mutated copy of unavoidable.conf.

Usage: mutate.py in.conf out.conf drop
       mutate.py in.conf out.conf CONF LINE TEXT

The first form drops the last configuration.  The second form replaces
line LINE (0 = name, 1 = counts, 2 = contract, 3.. = vertices) of
configuration CONF (counting from 1) by TEXT."""

import sys


def main():
    src, dst = sys.argv[1:3]
    blocks = []
    for block in open(src).read().split('\n\n'):
        if block.strip():
            blocks.append(block.strip('\n').split('\n'))
    if sys.argv[3] == 'drop':
        blocks.pop()
    else:
        conf, line, text = int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
        blocks[conf - 1][line] = text
    with open(dst, 'w') as f:
        for block in blocks:
            f.write('\n'.join(block) + '\n\n')


main()

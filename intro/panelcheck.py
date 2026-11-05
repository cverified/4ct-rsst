#!/usr/bin/env python3
"""Check that no panel of chart.pdf overflows (LaTeX does not warn): on
both pages, every panel has its number at the bottom, all other text is
above it and inside the panel.

Usage: panelcheck.py chart.pdf
"""

import re
import subprocess
import sys

PANEL = 8.9 / 2.54 * 72          # panel width in points


def main():
    out = subprocess.run(['pdftotext', '-bbox', sys.argv[1], '-'],
                         capture_output=True, text=True, check=True).stdout
    bad = 0
    pages = out.split('<page ')[1:]
    for p, page in enumerate(pages, 1):
        words = [(float(a), float(b), float(c), float(d), w)
                 for a, b, c, d, w in re.findall(
                     r'xMin="([\d.]+)" yMin="([\d.]+)" xMax="([\d.]+)" '
                     r'yMax="([\d.]+)">([^<]*)</word>', page)]
        for k in range(7):
            expect = str(7 * (p - 1) + k + 1)
            inpanel = [w for w in words if k * PANEL <= w[0] < (k + 1) * PANEL]
            nums = [w for w in inpanel if w[4] == expect and w[1] > 540]
            if not nums:
                print('page %d panel %s: no panel number' % (p, expect))
                bad += 1
                continue
            num = nums[0]
            rest = [w for w in inpanel if w is not num]
            low = max(w[3] for w in rest)
            right = max(w[2] for w in rest) - k * PANEL
            if low > num[1] - 2 or right > PANEL - 8:
                print('page %d panel %s: text down to %.0f (number at %.0f),'
                      ' right edge %.0f of %.0f'
                      % (p, expect, low, num[1], right, PANEL))
                bad += 1
    if len(pages) != 2:
        print('%d pages instead of 2' % len(pages))
        bad += 1
    print('panels: %s' % ('ok' if bad == 0 else '%d problems' % bad))
    sys.exit(1 if bad else 0)


main()

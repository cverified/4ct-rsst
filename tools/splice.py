import sys
src, rep, out = sys.argv[1:4]
s = open(src).read()
i = s.index('f_stillreal:\n')
j = s.index('f_checkreality:\n')
open(out, 'w').write(s[:i] + open(rep).read() + s[j:])

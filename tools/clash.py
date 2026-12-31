#!/usr/bin/env python3
# clash.py [FILE.ml ...]: names that hide a name of HOL Light, and names (of
# ML or of constants) that two of the files of the RSST proof define: these
# files work or fail depending on the order in which they are loaded.
import collections, glob, os, re, sys

HOL = os.path.expanduser('~/.opam/hol-light/lib/hol_light/')
FILES = '''arm_rule arm_machine arm_tools reduce decomp_thms decomp program
  wp check sweep rsst codes verify rsst_good tables tabledata rsst_32
  rsst_graph rsst_plane rsst_kempe rsst_surgery rsst_rigid rsst_project rsst_wrap
  rsst_short rsst_birkhoff rsst_wheel rsst_outlet rsst_place rsst_entry
  cartprog rsst_search rsst_flows rsst_bound rsst_charge rsst_symmetry
  rsst_cases rsst_data rsst_44 rsst_main plane_graph plane_map rsst_minor
         rsst_map'''
ML = r"^(?:let|and)\s+(?:rec\s+)?\(?\s*([A-Za-z_][\w']*)"
DEFINE = (r"(?:new_definition|define|new_recursive_definition\s+\w+|"
          r"new_inductive_definition|new_specification)\s*\n?\s*`([^`]*)`")
CONSTANT = r"[\s(!\w.]*?\b([A-Z][A-Z_0-9']+)\b"

def names(file):
  text = open(file, errors='replace').read()
  text = re.sub(r'\(\*.*?\*\)', '', text, flags=re.S)
  constants = [re.match(CONSTANT, m.group(1))
               for m in re.finditer(DEFINE, text)]
  lists = re.findall(r"^let\s*[\[(]([\w';,\s]*)[\])]\s*=", text, flags=re.M)
  return (set(re.findall(ML, text, flags=re.M)) |
          set(x for l in lists for x in re.findall(r"[\w']+", l)),
          [m.group(1) for m in constants if m])

base, base_constants = set(), set()
for f in glob.glob(HOL + '*.ml') + [HOL + 'Library/rstc.ml',
                                    HOL + 'Library/isum.ml']:
  if not os.path.basename(f).startswith(('hol_lib', 'pa_')):
    ml, constants = names(f)
    base |= ml
    base_constants |= set(constants)

ml_in = collections.defaultdict(list)
constant_in = collections.defaultdict(list)
for f in ['hol/%s.ml' % f for f in FILES.split()] + sys.argv[1:]:
  ml, constants = names(f)
  for x in sorted(ml):
    if x.upper() == x:
      ml_in[x].append(f)
      if x in base:
        print('hides a name of HOL Light:', f, x)
  for x in constants:
    constant_in[x].append(f)
    if x in base_constants:
      print('constant of HOL Light:', f, x)
for what, where in ('ML name', ml_in), ('constant', constant_in):
  for x, l in sorted(where.items()):
    if len(l) > 1:
      print(what, 'defined twice:', x, l)

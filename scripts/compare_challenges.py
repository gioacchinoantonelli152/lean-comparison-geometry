#!/usr/bin/env python3
"""Compare the dumps of scripts/DumpChallenge.lean and scripts/DumpSolution.lean.

Checks, for every theorem `Challenge.*`:
- it exists on both sides, as a theorem;
- the kernel types are identical as printed terms (fully elaborated `Expr`, universe levels and implicit
  arguments included), after normalizing only the module component of hygienic binder names
  (`inst._@.Challenge.L07...` vs `inst._@.Solution.L07...`); binder names do not affect the type;
- the solution uses only propext, Classical.choice and Quot.sound;
- the challenge uses only those and `sorryAx` (its intentional placeholder);
- every definition the challenge makes (dump lines `DEF`) is identical, type and value, in the solution.
Usage: compare_challenges.py Challenge.dump Solution.dump"""
import hashlib, re, sys
STD = {'propext', 'Classical.choice', 'Quot.sound'}
HYG = re.compile(r'_@\.(?:IndependentLectures\.)?(?:Challenge|Solution)\.')
def load(p):
    meta, types, defs = {}, {}, {}
    for line in open(p):
        m = re.match(r'DUMP (\S+) kind=(\S+) typehash=(\d+) axioms=\[(.*)\]', line)
        if m and re.search(r'\.(eq_\d+|eq_def)$', m.group(1)): continue  # equation lemmas generated on use
        if m: meta[m.group(1)] = (m.group(2), set(filter(None, m.group(4).split(','))))
        m = re.match(r'TYPE (\S+) (.*)', line.rstrip('\n'))
        if m: types[m.group(1)] = hashlib.sha256(HYG.sub('_@.X.', m.group(2)).encode()).hexdigest()
        m = re.match(r'DEF (\S+) (.*)', line.rstrip('\n'))
        if m: defs[m.group(1)] = hashlib.sha256(HYG.sub('_@.X.', m.group(2)).encode()).hexdigest()
    return meta, types, defs
(cm, ct, cd), (sm, st, sd) = load(sys.argv[1]), load(sys.argv[2])
bad = []
# definitions of the challenge (independent specification) must be identical in the solution: type and value
for n in sorted(cd):
    if sd.get(n) != cd[n]: bad.append(f'DEFINITION_MISMATCH {n}')
for n in sorted(set(cm) | set(sm)):
    if n not in sm: bad.append(f'MISSING_IN_SOLUTION {n}'); continue
    if n not in cm: bad.append(f'MISSING_IN_CHALLENGE {n}'); continue
    if cm[n][0] != 'thm' or sm[n][0] != 'thm': bad.append(f'NOT_A_THEOREM {n}')
    if ct.get(n) is None or ct.get(n) != st.get(n): bad.append(f'TYPE_MISMATCH {n}')
    if not sm[n][1] <= STD: bad.append(f'SOLUTION_AXIOMS {n} {sorted(sm[n][1])}')
    if not cm[n][1] <= STD | {'sorryAx'}: bad.append(f'CHALLENGE_AXIOMS {n} {sorted(cm[n][1])}')
print('\n'.join(bad))
print(f'COMPARE theorems={len(set(cm) & set(sm))} definitions={len(cd)} problems={len(bad)}')
sys.exit(1 if bad else 0)

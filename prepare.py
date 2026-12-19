"""Fetch the finite entropy modules of Sarvesh Kapre's Csirmaz formalization."""
from pathlib import Path
import re
import sys
import urllib.request

REV = 'cd1dabbb5110d5c01432aff04f0899aa4c658e0e'
URL = f'https://raw.githubusercontent.com/sarveshkapre/discoveries/{REV}/solves/csirmaz-duality/formal/src/'
out = Path('Kapre')
out.mkdir(exist_ok=True)
seen = set()

def prepare(name):
    if name in seen or name.startswith('Mathlib'):
        return
    seen.add(name)
    file = name + '.lean'
    src = ((Path(sys.argv[1]) / file).read_text() if len(sys.argv) > 1
           else urllib.request.urlopen(URL + file).read().decode())
    # Cut off the independent spanning-matroid construction and its geometry.
    cut = {'RankPrimal':'def RankApproximable', 'SchemeEntropy':'namespace Dealer',
           'EmpiricalApprox':'theorem rank_approximation_of_laws',
           'PerfectScheme':'set_option maxHeartbeats'}
    if name in cut:
        src = src.split(cut[name])[0].rstrip() + '\nend CsirmazAudit\n'
    src = src.replace('import EmpiricalPrimal\n', 'import TypeClassRate\n')
    src = re.sub('^#print axioms .*\n', '', src, flags=re.M)
    # Adapt theorem names and proof syntax from Lean 4.33.1 to 4.35.0.
    for old, new in [('if_pos','ite_eq_left'), ('if_neg','ite_eq_right'),
                     ('if_true','ite_true'), ('if_false','ite_false')]:
        src = re.sub(r'\b' + old + r'\b', new, src)
    if name == 'TypeClassCounts':
        src = src.replace('fun e s eq ↦ Equiv.ext', 'fun _ _ eq ↦ Equiv.ext')
        src = re.sub(r'^      change \(seed ∘ .*\n', '', src, flags=re.M)
    if name == 'TypeClassRate':
        src = src.replace('simpa using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))', 'simp')
    if name == 'HashExpectation':
        src = src.replace('Prod.mk.injEq, eq, matchCoord, and_self,', 'eq, matchCoord,')
    if name == 'EntropySupport':
        src = src.replace('Finset.sum_map, Function.comp_apply, atom', 'Finset.sum_map, atom')
    if name == 'ShannonFinite':
        src = src.replace('letI : Unique', 'let : Unique')
    if name == 'SchemeProfiles':
        src = src.replace('simpa [groupedSet,eq] using j.property', 'simp [groupedSet,eq]')
    (out / file).write_text(src)
    for dep in re.findall(r'^import (\S+)', src, re.M):
        prepare(dep)

prepare('SchemeProfiles')

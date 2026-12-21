"""Generate proofs identifying the four sets of real integrals for each witness."""
from local.make_polys import values,here
from pathlib import Path
import json,sys
def mode(s,i,data):
    key=s+str(i+1)
    side=('true' if s=='B' else 'false')
    _,entries,names=values(data)
    vs={n:n for n in ['p','a','b']}
    vs.update(x='(ds p)',y='(dt p)',asx='(ds a)',bsx='(ds b)',bty='(dt b)')
    out=[f'''import Integrals
import Coeff{key}
namespace Robin.Poly.{key}
open Robin.LocalPair Robin.LocalPair.Numeric Region
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000
theorem identity : integralRecord {side} {i} p a b = record {side} {i} := by
  have h := batch
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h''']
    tests=['g'+n for n in names]+['m'+str(k) for k in range(len(entries))]
    pat=tests[0]
    for t in tests[1:]:pat='⟨'+pat+','+t+'⟩'
    out.append('  obtain '+pat+' := h')
    for k,(r,a,b,z) in enumerate(entries):
        out.append(f'  have v{k} : moment .{r} {vs[a]} {vs[b]} = (({z}:ℤ):ℝ)/divisor := certified g{a} g{b} m{k}')
    out+=['  simp only [integralRecord,volume,trace,'+','.join('v'+str(i) for i in range(len(entries)))+']',
          f'  norm_num [assembleRecord,edgeTerms,cross,record,record{key},path,{s},triple,center,divisor_eq]',
          'end',f'end Robin.Poly.{key}',f'#print axioms Robin.Poly.{key}.identity']
    return '\n'.join(out)+'\n'
def run(dst):
    doc=json.loads((here/'data.json').read_text())
    for s in 'AB':
        for i,rec in enumerate(doc[s]):
            (dst/f'Identity{s}{i+1}.lean').write_text(mode(s,i,rec))
if __name__=='__main__':
    dest=Path(sys.argv[1]);dest.mkdir(parents=True,exist_ok=True)
    run(dest)

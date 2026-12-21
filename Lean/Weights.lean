import Packing
import Lean.Elab.Term
/-! Precompute the four reverse tables as integer literals. The untrusted
elaborator merely proposes each value. Every equation is kernel checked. -/
namespace Robin.Poly
open Lean Elab Term
elab "table% " i:num : term => do
  let r := match i.getNat with
    | 0 => Region.bulk
    | 1 => Region.bottom
    | 2 => Region.diagonal
    | _ => Region.left
  return mkRawNatLit (block base (weight r) 13 0)
set_option maxHeartbeats 30000000
set_option maxRecDepth 5000
def table : Region → Nat
| .bulk => table% 0
| .bottom => table% 1
| .diagonal => table% 2
| .left => table% 3
theorem eq0 : table .bulk = block base (weight .bulk) 13 0 := by decide +kernel
theorem eq1 : table .bottom = block base (weight .bottom) 13 0 := by decide +kernel
theorem eq2 : table .diagonal = block base (weight .diagonal) 13 0 := by decide +kernel
theorem eq3 : table .left = block base (weight .left) 13 0 := by decide +kernel
theorem table_eq (r : Region) : table r = block base (weight r) 13 0 := by
  cases r
  · exact eq0
  · exact eq1
  · exact eq2
  · exact eq3
def fast (r : Region) (a b : P) : Int :=
  pick (pack base a * pack base b * (table r : Nat))
theorem fast_eq (r : Region) (a b : P) : fast r a b = code r a b := by
  unfold fast code
  rw [table_eq]
end Robin.Poly
#print axioms Robin.Poly.table_eq

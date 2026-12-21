import Derivatives
import IdentityA1
import IdentityA2
import IdentityA3
import IdentityA4
import IdentityB1
import IdentityB2
import IdentityB3
import IdentityB4
/-! The entire coefficient-to-integral comparison. -/
namespace Robin.Poly
open Robin.LocalPair Robin.LocalPair.Numeric
noncomputable section
structure Triple where
  p : P
  a : P
  b : P
def dataA1 : Triple := ⟨A1.p, A1.a, A1.b⟩
def dataA2 : Triple := ⟨A2.p, A2.a, A2.b⟩
def dataA3 : Triple := ⟨A3.p, A3.a, A3.b⟩
def dataA4 : Triple := ⟨A4.p, A4.a, A4.b⟩
def dataB1 : Triple := ⟨B1.p, B1.a, B1.b⟩
def dataB2 : Triple := ⟨B2.p, B2.a, B2.b⟩
def dataB3 : Triple := ⟨B3.p, B3.a, B3.b⟩
def dataB4 : Triple := ⟨B4.p, B4.a, B4.b⟩
def raw (s : Bool) (i : Fin 4) : Triple :=
  if s then (if i=0 then dataB1 else if i=1 then dataB2 else if i=2 then dataB3 else dataB4)
  else (if i=0 then dataA1 else if i=1 then dataA2 else if i=2 then dataA3 else dataA4)

def computed (s : Bool) (i : Fin 4) :=
  integralRecord s i (raw s i).p (raw s i).a (raw s i).b

theorem all136 (s : Bool) (i : Fin 4) : computed s i = record s i := by
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  cases s <;> rcases this with rfl|rfl|rfl|rfl
  · exact A1.identity
  · exact A2.identity
  · exact A3.identity
  · exact A4.identity
  · exact B1.identity
  · exact B2.identity
  · exact B3.identity
  · exact B4.identity

theorem integral_bounds (s : Bool) (i : Fin 4) : ∃ u v, Robin.LocalPair.Numeric.Valid (computed s i) s i u v := by
  rw [all136]
  exact Robin.LocalPair.Numeric.valid s i
end
end Robin.Poly
#print axioms Robin.Poly.all136
#print axioms Robin.Poly.integral_bounds

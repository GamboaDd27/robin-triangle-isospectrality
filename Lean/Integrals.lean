import Products
import Link
/-!
Coordinates are X=us+wt and Y=vt. Edge integrals here are with respect to
the affine edge parameter in [0,1]. Unit normals and arclength enter later.
-/
namespace Robin.Poly
open Robin.LocalPair Robin.LocalPair.Numeric Region
noncomputable section
set_option maxHeartbeats 5000000
structure Trace where
  pp : ℝ
  pa : ℝ
  pb : ℝ
  aa : ℝ
  ab : ℝ
  bb : ℝ

def trace (r : Region) (p a b : P) : Trace :=
  ⟨moment r p p,moment r p a,moment r p b,moment r a a,moment r a b,moment r b b⟩

structure Volume where
  pp : ℝ
  ss : ℝ
  st : ℝ
  tt : ℝ
  aa : ℝ
  bb : ℝ
  sa : ℝ
  sb : ℝ
  tb : ℝ
  AsAs : ℝ
  AsBs : ℝ
  AsBt : ℝ
  BsBs : ℝ
  BsBt : ℝ
  BtBt : ℝ
  pAs : ℝ
  pBs : ℝ
  pBt : ℝ

def volume (p a b : P) : Volume :=
  ⟨moment bulk p p, moment bulk (ds p) (ds p), moment bulk (ds p) (dt p),
    moment bulk (dt p) (dt p), moment bulk a a, moment bulk b b,
    moment bulk (ds p) a, moment bulk (ds p) b, moment bulk (dt p) b,
    moment bulk (ds a) (ds a), moment bulk (ds a) (ds b), moment bulk (ds a) (dt b),
    moment bulk (ds b) (ds b), moment bulk (ds b) (dt b), moment bulk (dt b) (dt b),
    moment bulk p (ds a),moment bulk p (ds b),moment bulk p (dt b)⟩

def edgeTerms (u v w h k : ℝ) (z : Trace) : Edge :=
  ⟨z.pp,h^2*z.aa+2*h*k*z.ab+k^2*z.bb,z.pp*(h^2-w*h*k/v)/u,z.pp*k^2/v⟩
def cross (h k : ℝ) (z : Trace) := h*z.pa+k*z.pb

-- The divergence is l*a_s + m*b_s + n*b_t. The test field is (a,b).
def assembleRecord (u v w E : ℝ) (z : Volume) (e f g : Trace) : Record :=
  let D := u*v
  let l := 1/u
  let m := -w/D
  let n := 1/v
  let xx := D*l^2*z.ss
  let xy := D*l*(m*z.ss+n*z.st)
  let yy := D*(m^2*z.ss+2*m*n*z.st+n^2*z.tt)
  let grad := xx+yy-2*D*(l*z.sa+m*z.sb+n*z.tb)+D*(z.aa+z.bb)
  let div := D*(l^2*z.AsAs + m^2*z.BsBs + n^2*z.BtBt + E^2*z.pp +
    2*(l*m*z.AsBs+l*n*z.AsBt+m*n*z.BsBt+E*(l*z.pAs+m*z.pBs+n*z.pBt)))
  let mixed := cross 0 (-u) e+cross v (u-w) f+cross (-v) w g
  ⟨D*z.pp,⟨xx+yy,grad+div/4+2*mixed,2*(xx-w*xy/v)/u,2*yy/v⟩,
    edgeTerms u v w 0 (-u) e, edgeTerms u v w v (u-w) f, edgeTerms u v w (-v) w g⟩

def integralRecord (s : Bool) (i : Fin 4) (p a b : P) : Record :=
  let t := path s 0
  assembleRecord (t 0) (t 1) (t 2) (center s i) (volume p a b)
    (trace bottom p a b) (trace diagonal p a b) (trace left p a b)

theorem divisor_eq : divisor = (1485715964481761497309522733620825737885569961284688766942216863704985393094065876545992131370884059645617234469978112000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := by
  unfold divisor common denom
  rw [show fac 90 = 1485715964481761497309522733620825737885569961284688766942216863704985393094065876545992131370884059645617234469978112000000000000000000000 by decide +kernel]
  norm_num
end
end Robin.Poly

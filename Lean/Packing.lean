import Init
/-!
Integer computation used by the kernel. The coefficient at column x of
row y is the numerator of s^x t^y. The scaling denominator is global.
No polynomial multiplications are delegated to a native decision procedure.
-/
namespace Robin.Poly
abbrev P := List (List Int)
def denom : Nat := 10^30
def base : Nat := 2^1024
def fac : Nat → Nat
| 0 => 1
| n+1 => (n+1)*fac n
def common := fac 90

inductive Region where
  | bulk | bottom | diagonal | left
  deriving DecidableEq, Repr
open Region

def weight (r : Region) (k : Nat) : Nat :=
  let i := k % 89
  let j := k / 89
  if i+j ≤ 88 then
    match r with
    | bulk => common / fac (i+j+2) * fac i * fac j
    | diagonal => common / fac (i+j+1) * fac i * fac j
    | bottom => if j=0 then common / (i+1) else 0
    | left => if i=0 then common / (j+1) else 0
  else 0

def block (b : Nat) (f : Nat → Nat) : Nat → Nat → Nat
| 0, i => f i
| n+1, i => block b f n i * b^(2^n) + block b f n (i+2^n)

def row (b : Int) : List Int → Int
| [] => 0
| x::xs => x+b*row b xs

def pack (b : Int) : P → Int
| [] => 0
| x::xs => row b x + b^89*pack b xs

def size (p : P) := pack 1 (p.map fun r => r.map fun z => (z.natAbs : Int))
def shape : Nat → P → Bool
| _, [] => true
| 0, _::_ => false
| n+1, x::xs => decide (x.length ≤ n+1) && shape n xs

def ok (p : P) : Bool := shape 45 p && decide (size p ≤ (2: Int)^239)

def derivRow : Nat → List Int → List Int
| _, [] => []
| i, x::xs => (x*(i:Int)) :: derivRow (i+1) xs

def derivRows : Nat → P → P
| _, [] => []
| i, x::xs => (x.map fun z => z*(i:Int)) :: derivRows (i+1) xs

def ds (p : P) : P := p.map fun v => derivRow 1 v.tail
def dt (p : P) : P := derivRows 1 p.tail

def pick (x : Int) : Int :=
  ((x+(base:Int)^8190*((base/2:Nat):Int)+(base:Int)^8191*((base/2:Nat):Int))/(base:Int)^8191)%(base:Int)-((base/2:Nat):Int)
def code (r : Region) (a b : P) : Int :=
  pick (pack base a * pack base b * (block base (weight r) 13 0 : Nat))

end Robin.Poly

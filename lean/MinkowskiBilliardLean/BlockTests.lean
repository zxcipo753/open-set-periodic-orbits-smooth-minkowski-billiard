module

public import MinkowskiBilliardLean.RationalArithmetic

/-! Local coordinates on the common axis and a pair of successive switch axes. Arithmetic and incidence tests for the four rational blocks. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks


structure Triple (R : Type) where
  x : R
  y : R
  z : R

namespace Triple

variable {R : Type}

def dot [Mul R] [Add R] (a b : Triple R) := a.x*b.x + a.y*b.y + a.z*b.z
def diff [Sub R] (a b : Triple R) : Triple R := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def plus [Add R] (a b : Triple R) : Triple R := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def scale [Mul R] (t : R) (a : Triple R) : Triple R := ⟨t*a.x,t*a.y,t*a.z⟩
def cast (a : Triple Frac) : Triple ℝ := ⟨a.x.coe,a.y.coe,a.z.coe⟩

def eqb (a b : Triple Frac) :=
  a.x.eqb b.x && a.y.eqb b.y && a.z.eqb b.z

def parallel (a b : Triple Frac) :=
  !(a.x.eqb 0) && (b.y*a.x).eqb (b.x*a.y) && (b.z*a.x).eqb (b.x*a.z)

def area [Sub R] [Mul R] [Add R] (a b : Triple R) := a.x*(b.y+b.z)-(a.y+a.z)*b.x

end Triple

structure Row (R : Type) where
  q : Triple R
  v : Triple R
  X : Triple R
  Y : Triple R
  D : Triple R
  E : Triple R
  L : R

def Row.cast (a : Row Frac) : Row ℝ :=
  ⟨a.q.cast,a.v.cast,a.X.cast,a.Y.cast,a.D.cast,a.E.cast,a.L.coe⟩

def len (s : Bool) : ℕ := if s then 12 else 13
theorem len_pos (s : Bool) : 0 < len s := by cases s <;> decide

structure Key where
  s : Bool
  t : Bool
  k : ℕ
  valid : k < len s

def Key.last (a : Key) : Bool := decide (a.k+1 = len a.s)

abbrev Table3 := Bool → Bool → ℕ → Row Frac

def keyRow (r : Table3) (a : Key) := r a.s a.t a.k

def anchor (s : Bool) : Frac × Frac :=
  if s then (⟨3,999⟩,⟨7,999⟩) else (⟨1,999⟩,⟨2,999⟩)

def cosA (s : Bool) : Frac := if s then ⟨5,12⟩ else ⟨3,4⟩
def sinA (s : Bool) : Frac := if s then ⟨12,12⟩ else ⟨4,4⟩

def sameIndex (a b : Key) : Bool :=
  (a.last && b.last && a.t == b.t) ||
  (!a.last && !b.last && a.s == b.s && a.k == b.k)

def pairCheck (r : Table3) (a b : Key) : Bool :=
  let A := keyRow r a
  let B := keyRow r b
  (sameIndex a b || (!(A.q.x.eqb B.q.x) && !(A.v.x.eqb B.v.x) && !(A.v.x.eqb (-B.v.x)))) &&
  (!(Frac.eqb (Triple.area A.v (B.q.diff A.q)) 0) ||
    A.q.x.eqb B.q.x || (A.q.x+A.L*A.v.x).eqb B.q.x)

def siteCheck (r : Table3) (a : Key) : Bool :=
  let A := keyRow r a
  !(A.v.x.eqb 0) &&
  (if a.last then A.v.y.eqb 0 && A.q.y.eqb 0 && !(A.v.z.eqb 0) && !(A.q.z.eqb 0)
    else !(A.v.y.eqb 0) && !(A.q.y.eqb 0) && !(A.v.y.eqb A.v.z) && !(A.q.y.eqb A.q.z)) &&
  (A.v.dot A.v).eqb 1 && (A.X.dot A.X).eqb 1 && (A.Y.dot A.Y).eqb 1 &&
  (A.v.dot A.X).eqb 0 && (A.v.dot A.Y).eqb 0 && (A.X.dot A.Y).eqb 0 &&
  (A.D.dot A.v).ltb 0 && Frac.ltb 0 A.L

def turnCheck (A B : Row Frac) : Bool :=
  let n := B.v.diff A.v
  (A.q.plus (A.v.scale A.L)).eqb B.q &&
  n.parallel (B.X.diff A.X) && n.parallel (B.Y.diff A.Y) &&
  n.parallel (B.D.diff A.D) && n.parallel (B.E.diff A.E)

def outCheck (s : Bool) (A : Row Frac) : Bool :=
  let a : Triple Frac := ⟨cosA s,-sinA s,0⟩
  let b : Triple Frac := ⟨sinA s,cosA s,0⟩
  A.q.eqb ⟨(anchor s).1,(anchor s).2,0⟩ && A.v.eqb b &&
  A.X.eqb (if s then a.scale (-1) else a) && A.Y.eqb ⟨0,0,1⟩ &&
  A.D.eqb ((a.plus b).scale (-(1+1))) && A.E.eqb ⟨0,0,0⟩

def inCheck (t : Bool) (A : Row Frac) : Bool :=
  let a : Triple Frac := ⟨cosA t,0,-sinA t⟩
  let b : Triple Frac := ⟨sinA t,0,cosA t⟩
  (A.q.plus (A.v.scale A.L)).eqb ⟨(anchor t).1,0,(anchor t).2⟩ &&
  A.v.eqb a && A.X.eqb ⟨0,1,0⟩ && A.Y.eqb (b.scale (-1)) &&
  A.D.eqb ((a.plus b).scale (-(1+1))) && A.E.eqb ⟨0,0,0⟩

def accum (f : ℕ → Frac) : ℕ → Frac
  | 0 => 0
  | n+1 => accum f n + f n

def sumCheck (rows : ℕ → Row Frac) (n : ℕ) :=
  (accum (fun k => (rows k).L) n).eqb 1 &&
  (accum (fun k => (rows k).L * (rows k).D.dot (rows k).v) n).eqb (-(1+1)) &&
  (accum (fun k => (rows k).L * (rows k).E.dot (rows k).v) n).eqb 1

def eachKey (p : Key → Bool) : Bool :=
  [false,true].all fun s => [false,true].all fun t =>
    (List.finRange (len s)).all fun k => p ⟨s,t,k,k.isLt⟩

def localCheck (r : Table3) (a : Key) : Bool :=
  siteCheck r a &&
  (if a.k = 0 then outCheck a.s (keyRow r a) && sumCheck (r a.s a.t) (len a.s) else true) &&
  (if a.last then inCheck a.t (keyRow r a)
    else turnCheck (keyRow r a) (r a.s a.t (a.k+1)))

theorem eachKey_spec {p : Key → Bool} (h : eachKey p = true) (a : Key) : p a = true := by
  obtain ⟨s,t,k,hk⟩ := a
  unfold eachKey at h
  have h₁ := List.all_eq_true.mp h s (by cases s <;> simp)
  have h₂ := List.all_eq_true.mp h₁ t (by cases t <;> simp)
  exact List.all_eq_true.mp h₂ ⟨k,hk⟩ (by simp)

end Blocks
end MinkowskiBilliard

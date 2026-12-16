module

public import MinkowskiBilliardLean.BlockLaws

/-! Local coordinates on the common axis and a pair of successive switch axes. Exact support tests for the four convex blocks. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V3.Poly
open Blocks (Triple Row Frac Table3 accum turnCheck)


def len (s t : Bool) : ℕ := if s then (if t then 10 else 12) else 11
theorem len_pos (s t : Bool) : 0 < len s t := by cases s <;> cases t <;> decide

structure Key where
  s : Bool
  t : Bool
  k : ℕ
  valid : k < len s t

def Key.last (a : Key) : Bool := decide (a.k+1 = len a.s a.t)

def keyRow (r : Table3) (a : Key) := r a.s a.t a.k

def anchor (s : Bool) : Frac × Frac :=
  if s then (⟨2,999⟩,⟨11,99⟩) else (⟨-1,999⟩,⟨-11,99⟩)

def cosA (s : Bool) : Frac := if s then ⟨-119,168⟩ else ⟨21,28⟩
def sinA (s : Bool) : Frac := if s then ⟨-120,168⟩ else ⟨20,28⟩

def sameIndex (a b : Key) : Bool :=
  (a.last && b.last && a.t == b.t) ||
  (!a.last && !b.last && a.s == b.s && a.k == b.k)

def pairCheck (r : Table3) (a b : Key) : Bool :=
  let A := keyRow r a
  let B := keyRow r b
  (sameIndex a b || (!(A.v.x.eqb B.v.x) && !(A.v.x.eqb (-B.v.x)))) &&
  (!(A.v.x.eqb B.v.x) || A.v.y.eqb B.v.y) &&
  (!(A.v.x.eqb (-B.v.x)) || A.v.y.eqb (-B.v.y))

/-- In the local coordinates of an edge the entering direction is either
the last velocity before the switch, or the previous row of this block. -/
def preceding (r : Table3) (a : Key) : Triple Frac :=
  if a.k = 0 then ⟨cosA a.s,-sinA a.s,0⟩ else (r a.s a.t (a.k-1)).v

def outward (r : Table3) (a : Key) := (preceding r a).diff (keyRow r a).v

def heightTest (r : Table3) (a : Key) := Frac.ltb 0 ((outward r a).dot (keyRow r a).q)

/-- Possible overlaps of two ordered consecutive pairs of axes. There is
one wrap in each sweep. Exchanging the two axes can occur only for m=2,
in which case exactly one of the two edges wraps. -/
def supportTest (r : Table3) (a b : Key) :=
  let n := outward r a
  let h := n.dot (keyRow r a).q
  let q := (keyRow r b).q
  let same := (a.s == a.t) == (b.s == b.t)
  let both := (!(a.s == a.t)) && (!(b.s == b.t))
  let diag := (a.s == b.s) && (a.k == b.k)
  (n.x*q.x).ltb h &&
    (!same || diag || (n.dot q).ltb h) &&
    (both || (n.x*q.x + n.y*q.z).ltb h) &&
    (both || (n.x*q.x + n.z*q.y).ltb h) &&
    (same || (n.x*q.x + n.y*q.z + n.z*q.y).ltb h)

def siteCheck (r : Table3) (a : Key) : Bool :=
  let A := keyRow r a
  !(A.v.x.eqb 0) &&
  (if a.last then A.v.y.eqb 0 && A.q.y.eqb 0 && !(A.v.z.eqb 0) && !(A.q.z.eqb 0)
    else !(A.v.y.eqb 0) && !(A.q.y.eqb 0) && !(A.v.y.eqb A.v.z) && !(A.q.y.eqb A.q.z)) &&
  (A.v.dot A.v).eqb 1 && (A.X.dot A.X).eqb 1 && (A.Y.dot A.Y).eqb 1 &&
  (A.v.dot A.X).eqb 0 && (A.v.dot A.Y).eqb 0 && (A.X.dot A.Y).eqb 0 &&
  (A.D.dot A.v).ltb 0 && Frac.ltb 0 A.L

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

def sumCheck (rows : ℕ → Row Frac) (n : ℕ) :=
  (accum (fun k => (rows k).L * (rows k).D.dot (rows k).v) n).eqb (-(1+1)) &&
  (accum (fun k => (rows k).L * (rows k).E.dot (rows k).v) n).eqb 1

def eachKey (p : Key → Bool) : Bool :=
  [false,true].all fun s => [false,true].all fun t =>
    (List.finRange (len s t)).all fun k => p ⟨s,t,k,k.isLt⟩

def localCheck (r : Table3) (a : Key) : Bool :=
  siteCheck r a &&
  (if a.k = 0 then outCheck a.s (keyRow r a) && sumCheck (r a.s a.t) (len a.s a.t) else true) &&
  (if a.last then inCheck a.t (keyRow r a)
    else turnCheck (keyRow r a) (r a.s a.t (a.k+1)))

theorem eachKey_spec {p : Key → Bool} (h : eachKey p = true) (a : Key) : p a = true := by
  obtain ⟨s,t,k,hk⟩ := a
  unfold eachKey at h
  have h₁ := List.all_eq_true.mp h s (by cases s <;> simp)
  have h₂ := List.all_eq_true.mp h₁ t (by cases t <;> simp)
  exact List.all_eq_true.mp h₂ ⟨k,hk⟩ (by simp)

end V3.Poly
end MinkowskiBilliard

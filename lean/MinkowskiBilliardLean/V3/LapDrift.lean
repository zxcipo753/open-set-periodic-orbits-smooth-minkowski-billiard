module

public import MinkowskiBilliardLean.V3.CirclePerturb

/-! Affine return map and drift separation of entry, ordinary returns, and exit
    for `N_lap` repeated planar laps (Section 7.3). -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace MinkowskiBilliard.V3

open Real

section PlanarProjection

variable {m : ℕ} [NeZero m]

/-- A vector lies in the `(e0, e1)` plane. -/
def IsPlanar (z : E m) : Prop :=
  z = inner ℝ (e0 (m := m)) z • e0 + inner ℝ (e1 (m := m)) z • e1

theorem IsPlanar.zero : IsPlanar (0 : E m) := by
  unfold IsPlanar; simp

theorem IsPlanar.of_e0 : IsPlanar (e0 (m := m)) := by
  unfold IsPlanar; rw [e0_e0, e1_e0]; simp

theorem IsPlanar.of_e1 : IsPlanar (e1 (m := m)) := by
  unfold IsPlanar; rw [e0_e1, e1_e1]; simp

theorem IsPlanar.add {x y : E m} (hx : IsPlanar x) (hy : IsPlanar y) : IsPlanar (x + y) := by
  unfold IsPlanar at hx hy ⊢
  rw [inner_add_right, inner_add_right, add_smul, add_smul]
  conv_lhs => rw [hx, hy]
  module

theorem IsPlanar.sub {x y : E m} (hx : IsPlanar x) (hy : IsPlanar y) : IsPlanar (x - y) := by
  unfold IsPlanar at hx hy ⊢
  rw [inner_sub_right, inner_sub_right, sub_smul, sub_smul]
  conv_lhs => rw [hx, hy]
  module

theorem IsPlanar.smul {x : E m} (c : ℝ) (hx : IsPlanar x) : IsPlanar (c • x) := by
  unfold IsPlanar at hx ⊢
  rw [inner_smul_right, inner_smul_right, mul_smul, mul_smul, ← smul_add, ← hx]

theorem IsPlanar.of_dir2 (φ : ℝ) : IsPlanar (dir2 (m := m) φ) :=
  (IsPlanar.of_e0.smul _).add (IsPlanar.of_e1.smul _)

theorem IsPlanar.of_left2 (φ : ℝ) : IsPlanar (left2 (m := m) φ) :=
  (IsPlanar.of_e0.smul _).add (IsPlanar.of_e1.smul _)

/-- Decomposition of any planar vector in the rotated orthonormal frame `(dir2 φ, left2 φ)`. -/
theorem IsPlanar.decomp {z : E m} (hz : IsPlanar z) (φ : ℝ) :
    z = inner ℝ (dir2 (m := m) φ) z • dir2 φ + inner ℝ (left2 (m := m) φ) z • left2 φ := by
  set a := inner ℝ (e0 (m := m)) z
  set b := inner ℝ (e1 (m := m)) z
  have hz' : z = a • e0 + b • e1 := hz
  have hd : inner ℝ (dir2 (m := m) φ) z = a * cos φ + b * sin φ := by
    rw [hz', dir2, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      e0_e0, e1_e1, e0_e1, e1_e0]
    ring
  have hl : inner ℝ (left2 (m := m) φ) z = -a * sin φ + b * cos φ := by
    rw [hz', left2, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      e0_e0, e1_e1, e0_e1, e1_e0]
    ring
  rw [hd, hl, dir2, left2]
  have hcs := sin_sq_add_cos_sq φ
  have h1 : (a * cos φ + b * sin φ) * cos φ + (-a * sin φ + b * cos φ) * (-sin φ) = a := by
    linear_combination a * hcs
  have h2 : (a * cos φ + b * sin φ) * sin φ + (-a * sin φ + b * cos φ) * cos φ = b := by
    linear_combination b * hcs
  calc z = a • e0 + b • e1 := hz'
    _ = ((a * cos φ + b * sin φ) * cos φ + (-a * sin φ + b * cos φ) * (-sin φ)) • e0 +
        ((a * cos φ + b * sin φ) * sin φ + (-a * sin φ + b * cos φ) * cos φ) • e1 := by
        rw [h1, h2]
    _ = _ := by module

theorem IsPlanar.eq_of_inner {x y : E m} (hx : IsPlanar x) (hy : IsPlanar y) (φ : ℝ)
    (h1 : inner ℝ (dir2 (m := m) φ) x = inner ℝ (dir2 (m := m) φ) y)
    (h2 : inner ℝ (left2 (m := m) φ) x = inner ℝ (left2 (m := m) φ) y) : x = y := by
  rw [hx.decomp φ, hy.decomp φ, h1, h2]

/-- Ray-to-line flight time from shifted line `(V0, φ0, h0)` at tangent coord `u`
    along planar direction `w` to shifted line `(V1, φ1, h1)`. -/
def projTime (V0 V1 w : E m) (φ0 φ1 h0 h1 u : ℝ) : ℝ :=
  (inner ℝ (dir2 (m := m) φ1) (V1 - V0) + h1 -
    h0 * inner ℝ (dir2 (m := m) φ1) (dir2 φ0) -
    u * inner ℝ (dir2 (m := m) φ1) (left2 φ0)) / inner ℝ (dir2 (m := m) φ1) w

/-- Ray-to-line tangent coordinate on shifted line `(V1, φ1, h1)`. -/
def projCoord (V0 V1 w : E m) (φ0 φ1 h0 h1 u : ℝ) : ℝ :=
  inner ℝ (left2 (m := m) φ1) (V0 - V1) +
    h0 * inner ℝ (left2 (m := m) φ1) (dir2 φ0) +
    u * inner ℝ (left2 (m := m) φ1) (left2 φ0) +
    projTime V0 V1 w φ0 φ1 h0 h1 u * inner ℝ (left2 (m := m) φ1) w

/-- Exact planar ray-line intersection equation. -/
theorem proj_eq {V0 V1 w : E m} (hV0 : IsPlanar V0) (hV1 : IsPlanar V1) (hw : IsPlanar w)
    (φ0 φ1 h0 h1 u : ℝ) (hn : inner ℝ (dir2 (m := m) φ1) w ≠ 0) :
    (V0 + h0 • dir2 φ0 + u • left2 φ0) + projTime V0 V1 w φ0 φ1 h0 h1 u • w =
      V1 + h1 • dir2 φ1 + projCoord V0 V1 w φ0 φ1 h0 h1 u • left2 φ1 := by
  have hL : IsPlanar ((V0 + h0 • dir2 φ0 + u • left2 φ0) +
      projTime V0 V1 w φ0 φ1 h0 h1 u • w) :=
    ((hV0.add ((IsPlanar.of_dir2 φ0).smul _)).add ((IsPlanar.of_left2 φ0).smul _)).add (hw.smul _)
  have hR : IsPlanar (V1 + h1 • dir2 φ1 + projCoord V0 V1 w φ0 φ1 h0 h1 u • left2 φ1) :=
    (hV1.add ((IsPlanar.of_dir2 φ1).smul _)).add ((IsPlanar.of_left2 φ1).smul _)
  have hdl_self : inner ℝ (dir2 (m := m) φ1) (left2 φ1) = 0 := by
    rw [dir2_left2, sub_self, sin_zero]
  have hld_self : inner ℝ (left2 (m := m) φ1) (dir2 φ1) = 0 := by
    rw [real_inner_comm, hdl_self]
  apply IsPlanar.eq_of_inner hL hR φ1
  · simp only [inner_add_right, inner_smul_right, dir2_norm_sq, hdl_self, mul_one, mul_zero,
      add_zero]
    unfold projTime
    rw [inner_sub_right]
    field_simp [hn]
    ring
  · simp only [inner_add_right, inner_smul_right, left2_norm_sq, hld_self, mul_one, mul_zero,
      add_zero]
    unfold projCoord
    rw [inner_sub_right]
    ring

/-- Exact affine expansion of `projCoord` in `(u, h0, h1)` with closed-form slopes! -/
theorem projCoord_affine {V0 V1 w : E m} (hw : IsPlanar w) (φ0 φ1 h0 h1 u : ℝ)
    (hn : inner ℝ (dir2 (m := m) φ1) w ≠ 0) :
    projCoord V0 V1 w φ0 φ1 h0 h1 u =
      (inner ℝ (dir2 (m := m) φ0) w / inner ℝ (dir2 (m := m) φ1) w) * u +
      (inner ℝ (left2 (m := m) φ1) (V0 - V1) +
        inner ℝ (dir2 (m := m) φ1) (V1 - V0) * inner ℝ (left2 (m := m) φ1) w /
          inner ℝ (dir2 (m := m) φ1) w) +
      (-(inner ℝ (left2 (m := m) φ0) w) / inner ℝ (dir2 (m := m) φ1) w) * h0 +
      (inner ℝ (left2 (m := m) φ1) w / inner ℝ (dir2 (m := m) φ1) w) * h1 := by
  have hw' := hw.decomp φ0
  set a := inner ℝ (dir2 (m := m) φ0) w
  set b := inner ℝ (left2 (m := m) φ0) w
  have h3 : inner ℝ (dir2 (m := m) φ1) (left2 φ0) = sin (φ1 - φ0) := dir2_left2 φ1 φ0
  have h4 : inner ℝ (left2 (m := m) φ1) (dir2 φ0) = -sin (φ1 - φ0) := by
    rw [real_inner_comm, dir2_left2, ← sin_neg, neg_sub]
  have h1 : inner ℝ (dir2 (m := m) φ1) (dir2 φ0) = cos (φ1 - φ0) := dir2_inner φ1 φ0
  have h2 : inner ℝ (left2 (m := m) φ1) (left2 φ0) = cos (φ1 - φ0) := left2_inner φ1 φ0
  have hd1 : inner ℝ (dir2 (m := m) φ1) w =
      a * cos (φ1 - φ0) + b * sin (φ1 - φ0) := by
    conv_lhs => rw [hw']
    rw [inner_add_right, inner_smul_right, inner_smul_right, h1, h3]
  have hl1 : inner ℝ (left2 (m := m) φ1) w =
      -a * sin (φ1 - φ0) + b * cos (φ1 - φ0) := by
    conv_lhs => rw [hw']
    rw [inner_add_right, inner_smul_right, inner_smul_right, h4, h2]
    ring
  have hcs := sin_sq_add_cos_sq (φ1 - φ0)
  unfold projCoord projTime
  field_simp [hn]
  rw [h1, h2, h3, h4, hd1, hl1]
  linear_combination (a * u - b * h0) * hcs

/-- Two planar vectors `w0, w1` satisfy `det(w1, w0)` identity in any rotated frame `φ`. -/
theorem planar_cross_inv {w0 w1 : E m} (h0 : IsPlanar w0) (h1 : IsPlanar w1) (φ : ℝ) :
    inner ℝ (dir2 (m := m) φ) w1 * inner ℝ (left2 (m := m) φ) w0 -
      inner ℝ (left2 (m := m) φ) w1 * inner ℝ (dir2 (m := m) φ) w0 =
    inner ℝ (e0 (m := m)) w1 * inner ℝ (e1 (m := m)) w0 -
      inner ℝ (e1 (m := m)) w1 * inner ℝ (e0 (m := m)) w0 := by
  have hd (z : E m) (hz : IsPlanar z) :
      inner ℝ (dir2 (m := m) φ) z = inner ℝ e0 z * cos φ + inner ℝ e1 z * sin φ := by
    conv_lhs => rw [hz]
    rw [dir2, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      e0_e0, e1_e1, e0_e1, e1_e0]; ring
  have hl (z : E m) (hz : IsPlanar z) :
      inner ℝ (left2 (m := m) φ) z = -inner ℝ e0 z * sin φ + inner ℝ e1 z * cos φ := by
    conv_lhs => rw [hz]
    rw [left2, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      e0_e0, e1_e1, e0_e1, e1_e0]; ring
  rw [hd w1 h1, hl w0 h0, hl w1 h1, hd w0 h0]
  have hcs := sin_sq_add_cos_sq φ
  linear_combination (inner ℝ (e0 (m := m)) w1 * inner ℝ (e1 (m := m)) w0 -
    inner ℝ (e1 (m := m)) w1 * inner ℝ (e0 (m := m)) w0) * hcs

end PlanarProjection

section LapSystem

/-- Limiting geometry of one even planar lap `K`-gon (`K ≥ 4`). -/
structure LapGeom (m : ℕ) [NeZero m] where
  K : ℕ
  hK4 : 4 ≤ K
  hKeven : Even K
  V : Fin K → E m
  v : Fin K → E m
  φ : Fin K → ℝ
  L : Fin K → ℝ
  hV_planar : ∀ l, IsPlanar (V l)
  hv_planar : ∀ l, IsPlanar (v l)
  hL_pos : ∀ l, 0 < L l
  hchord : ∀ l : Fin K, V ⟨(l.val + 1) % K, Nat.mod_lt _ (by omega)⟩ - V l = L l • v l
  hleave : ∀ l : Fin K, inner ℝ (dir2 (m := m) (φ l)) (v l) < 0
  hreflect : ∀ l : Fin K,
    inner ℝ (dir2 (m := m) (φ ⟨(l.val + 1) % K, Nat.mod_lt _ (by omega)⟩)) (v l) =
      -inner ℝ (dir2 (m := m) (φ ⟨(l.val + 1) % K, Nat.mod_lt _ (by omega)⟩))
        (v ⟨(l.val + 1) % K, Nat.mod_lt _ (by omega)⟩)
  hnoncol : inner ℝ (e0 (m := m)) (v ⟨1, by omega⟩) * inner ℝ (e1 (m := m)) (v ⟨0, by omega⟩) -
      inner ℝ (e1 (m := m)) (v ⟨1, by omega⟩) * inner ℝ (e0 (m := m)) (v ⟨0, by omega⟩) ≠ 0

namespace LapGeom

variable {m : ℕ} [NeZero m] (lg : LapGeom m)

def nxt (l : Fin lg.K) : Fin lg.K :=
  ⟨(l.val + 1) % lg.K, Nat.mod_lt _ (by have := lg.hK4; omega)⟩

def idx (j : ℕ) : Fin lg.K :=
  ⟨j % lg.K, Nat.mod_lt _ (by have := lg.hK4; omega)⟩

theorem hhit (l : Fin lg.K) : 0 < inner ℝ (dir2 (m := m) (lg.φ (lg.nxt l))) (lg.v l) := by
  unfold nxt
  rw [lg.hreflect l, neg_pos]
  exact lg.hleave ⟨(l.val + 1) % lg.K, Nat.mod_lt _ (by have := lg.hK4; omega)⟩

/-- Line shift at vertex index `j`: only `j % K = 1` is shifted by `h0`. -/
def shiftAt (h0 : ℝ) (j : ℕ) : ℝ := if j % lg.K = 1 then h0 else 0

/-- Tangent coordinate after `j` flights starting at `u0` on line `0`, with shift `h0` on line `1`. -/
def trace (w : Fin lg.K → E m) (h0 u0 : ℝ) : ℕ → ℝ
  | 0 => u0
  | j + 1 =>
    let l := lg.idx j
    let l' := lg.idx (j + 1)
    projCoord (lg.V l) (lg.V l') (w l) (lg.φ l) (lg.φ l')
      (lg.shiftAt h0 j) (lg.shiftAt h0 (j + 1)) (trace w h0 u0 j)

/-- Flight time of step `j` (`0 ≤ j < K`). -/
def ftime (w : Fin lg.K → E m) (h0 u0 : ℝ) (j : ℕ) : ℝ :=
  let l := lg.idx j
  let l' := lg.idx (j + 1)
  projTime (lg.V l) (lg.V l') (w l) (lg.φ l) (lg.φ l')
    (lg.shiftAt h0 j) (lg.shiftAt h0 (j + 1)) (lg.trace w h0 u0 j)

/-- Hit point on line `j` (`0 ≤ j ≤ K`). -/
def hitPt (w : Fin lg.K → E m) (h0 u0 : ℝ) (j : ℕ) : E m :=
  let l := lg.idx j
  lg.V l + lg.shiftAt h0 j • dir2 (lg.φ l) + lg.trace w h0 u0 j • left2 (lg.φ l)

/-- Single-step slope `a_j(w) = inner N_j w_j / inner N_{j+1} w_j`. -/
def slopeAt (w : Fin lg.K → E m) (j : ℕ) : ℝ :=
  inner ℝ (dir2 (m := m) (lg.φ (lg.idx j))) (w (lg.idx j)) /
    inner ℝ (dir2 (m := m) (lg.φ (lg.idx (j + 1)))) (w (lg.idx j))

/-- Cumulative slope `A_j(w) = ∏_{r < j} slopeAt w r`. -/
def cumSlope (w : Fin lg.K → E m) (j : ℕ) : ℝ :=
  ∏ r ∈ Finset.range j, lg.slopeAt w r

/-- Return-map affine parameters `(A, b0, B0)` for one full lap `0 → K`. -/
def retA (w : Fin lg.K → E m) : ℝ := lg.cumSlope w lg.K
def retb (w : Fin lg.K → E m) : ℝ := lg.trace w 0 0 lg.K
def retB (w : Fin lg.K → E m) : ℝ := lg.trace w 1 0 lg.K - lg.trace w 0 0 lg.K

/-- Admissible actual planar velocities `w` for which all rays cross each wall transversely. -/
def Admissible (w : Fin lg.K → E m) : Prop :=
  (∀ l, IsPlanar (w l)) ∧
  (∀ l, inner ℝ (dir2 (m := m) (lg.φ l)) (w l) < 0) ∧
  (∀ l, 0 < inner ℝ (dir2 (m := m) (lg.φ (lg.nxt l))) (w l)) ∧
  (inner ℝ (e0 (m := m)) (w ⟨1, by have := lg.hK4; omega⟩) *
      inner ℝ (e1 (m := m)) (w ⟨0, by have := lg.hK4; omega⟩) -
    inner ℝ (e1 (m := m)) (w ⟨1, by have := lg.hK4; omega⟩) *
      inner ℝ (e0 (m := m)) (w ⟨0, by have := lg.hK4; omega⟩) ≠ 0)

theorem admissible_v : lg.Admissible lg.v :=
  ⟨lg.hv_planar, lg.hleave, lg.hhit, lg.hnoncol⟩

theorem idx_succ_eq_nxt (j : ℕ) : lg.idx (j + 1) = lg.nxt (lg.idx j) := by
  apply Fin.ext
  change (j + 1) % lg.K = (j % lg.K + 1) % lg.K
  rw [Nat.add_mod (j % lg.K), Nat.mod_mod, ← Nat.add_mod]

/-- Exact ray step identity at every step `j`. -/
theorem hitPt_step {w : Fin lg.K → E m} (hw : lg.Admissible w) (h0 u0 : ℝ) (j : ℕ) :
    lg.hitPt w h0 u0 j + lg.ftime w h0 u0 j • w (lg.idx j) = lg.hitPt w h0 u0 (j + 1) := by
  have hne : inner ℝ (dir2 (m := m) (lg.φ (lg.idx (j + 1)))) (w (lg.idx j)) ≠ 0 := by
    rw [lg.idx_succ_eq_nxt j]; exact (hw.2.2.1 (lg.idx j)).ne'
  have h := proj_eq (lg.hV_planar (lg.idx j)) (lg.hV_planar (lg.idx (j + 1))) (hw.1 (lg.idx j))
    (lg.φ (lg.idx j)) (lg.φ (lg.idx (j + 1))) (lg.shiftAt h0 j) (lg.shiftAt h0 (j + 1))
    (lg.trace w h0 u0 j) hne
  exact h

/-- Trace is affine in `(u0, h0)` at every step `j ≤ K` with exact slope `cumSlope w j`! -/
theorem trace_affine {w : Fin lg.K → E m} (hw : lg.Admissible w) :
    ∀ j ≤ lg.K, ∃ B : ℝ, ∀ u0 h0 : ℝ,
      lg.trace w h0 u0 j = lg.cumSlope w j * u0 + lg.trace w 0 0 j + B * h0 := by
  intro j hj
  induction j with
  | zero =>
    refine ⟨0, fun u0 h0 => ?_⟩
    simp [trace, cumSlope]
  | succ k ih =>
    obtain ⟨Bk, hBk⟩ := ih (by omega)
    let l := lg.idx k
    let l' := lg.idx (k + 1)
    have hne : inner ℝ (dir2 (m := m) (lg.φ l')) (w l) ≠ 0 := by
      dsimp only [l, l']; rw [lg.idx_succ_eq_nxt k]; exact (hw.2.2.1 _).ne'
    let s := lg.slopeAt w k
    let c0 := -(inner ℝ (left2 (m := m) (lg.φ l)) (w l)) / inner ℝ (dir2 (m := m) (lg.φ l')) (w l)
    let c1 := inner ℝ (left2 (m := m) (lg.φ l')) (w l) / inner ℝ (dir2 (m := m) (lg.φ l')) (w l)
    let d0 := if k % lg.K = 1 then (1 : ℝ) else 0
    let d1 := if (k + 1) % lg.K = 1 then (1 : ℝ) else 0
    refine ⟨s * Bk + c0 * d0 + c1 * d1, fun u0 h0 => ?_⟩
    have hsh0 : lg.shiftAt h0 k = d0 * h0 := by unfold shiftAt; dsimp only [d0]; split_ifs <;> ring
    have hsh1 : lg.shiftAt h0 (k + 1) = d1 * h0 := by unfold shiftAt; dsimp only [d1]; split_ifs <;> ring
    have hsh00 : lg.shiftAt 0 k = 0 := by unfold shiftAt; split_ifs <;> rfl
    have hsh01 : lg.shiftAt 0 (k + 1) = 0 := by unfold shiftAt; split_ifs <;> rfl
    have h1 := projCoord_affine (V0 := lg.V l) (V1 := lg.V l') (hw.1 l) (lg.φ l) (lg.φ l')
      (lg.shiftAt h0 k) (lg.shiftAt h0 (k + 1)) (lg.trace w h0 u0 k) hne
    have h2 := projCoord_affine (V0 := lg.V l) (V1 := lg.V l') (hw.1 l) (lg.φ l) (lg.φ l')
      (lg.shiftAt 0 k) (lg.shiftAt 0 (k + 1)) (lg.trace w 0 0 k) hne
    have hcum : lg.cumSlope w (k + 1) = s * lg.cumSlope w k := by
      unfold cumSlope; rw [Finset.prod_range_succ, mul_comm]
    change projCoord (lg.V l) (lg.V l') (w l) (lg.φ l) (lg.φ l')
        (lg.shiftAt h0 k) (lg.shiftAt h0 (k + 1)) (lg.trace w h0 u0 k) =
      lg.cumSlope w (k + 1) * u0 +
      projCoord (lg.V l) (lg.V l') (w l) (lg.φ l) (lg.φ l')
        (lg.shiftAt 0 k) (lg.shiftAt 0 (k + 1)) (lg.trace w 0 0 k) +
      (s * Bk + c0 * d0 + c1 * d1) * h0
    rw [h1, h2, hBk u0 h0, hsh0, hsh1, hsh00, hsh01, hcum]
    dsimp only [s, slopeAt, c0, c1, l, l']
    ring

theorem trace_K_affine {w : Fin lg.K → E m} (hw : lg.Admissible w) (u0 h0 : ℝ) :
    lg.trace w h0 u0 lg.K = lg.retA w * u0 + lg.retb w + lg.retB w * h0 := by
  obtain ⟨B, hB⟩ := lg.trace_affine hw lg.K le_rfl
  have hBeq : B = lg.retB w := by
    unfold retB
    have h1 := hB 0 1
    linarith
  rw [← hBeq]
  exact hB u0 h0

theorem slopeAt_neg {w : Fin lg.K → E m} (hw : lg.Admissible w) (j : ℕ) :
    lg.slopeAt w j < 0 := by
  unfold slopeAt
  rw [lg.idx_succ_eq_nxt j]
  exact div_neg_of_neg_of_pos (hw.2.1 _) (hw.2.2.1 _)

theorem retA_pos {w : Fin lg.K → E m} (hw : lg.Admissible w) : 0 < lg.retA w := by
  unfold retA cumSlope
  obtain ⟨r, hr⟩ := lg.hKeven
  have hK : lg.K = 2 * r := by omega
  rw [hK]
  clear hK hr
  induction r with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ]
    have h1 := lg.slopeAt_neg hw (2 * k)
    have h2 := lg.slopeAt_neg hw (2 * k + 1)
    have h12 : 0 < lg.slopeAt w (2 * k) * lg.slopeAt w (2 * k + 1) := mul_pos_of_neg_of_neg h1 h2
    rw [mul_assoc]
    exact mul_pos ih h12

theorem retB_ne_zero {w : Fin lg.K → E m} (hw : lg.Admissible w) : lg.retB w ≠ 0 := by
  have hK4 := lg.hK4
  -- Compute trace w 1 0 2 - trace w 0 0 2 explicitly
  have h01 : (0 : ℕ) % lg.K ≠ 1 := by rw [Nat.zero_mod]; omega
  have h11 : (1 : ℕ) % lg.K = 1 := Nat.mod_eq_of_lt (by omega)
  have h21 : (2 : ℕ) % lg.K ≠ 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have htr1 : lg.trace w 1 0 1 - lg.trace w 0 0 1 =
      inner ℝ (left2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 0)) /
        inner ℝ (dir2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 0)) := by
    have hne : inner ℝ (dir2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 0)) ≠ 0 := by
      rw [lg.idx_succ_eq_nxt 0]; exact (hw.2.2.1 _).ne'
    have ha := projCoord_affine (V0 := lg.V (lg.idx 0)) (V1 := lg.V (lg.idx 1)) (hw.1 _)
      (lg.φ (lg.idx 0)) (lg.φ (lg.idx 1)) (lg.shiftAt 1 0) (lg.shiftAt 1 1) 0 hne
    have hb := projCoord_affine (V0 := lg.V (lg.idx 0)) (V1 := lg.V (lg.idx 1)) (hw.1 _)
      (lg.φ (lg.idx 0)) (lg.φ (lg.idx 1)) (lg.shiftAt 0 0) (lg.shiftAt 0 1) 0 hne
    change projCoord _ _ _ _ _ (lg.shiftAt 1 0) (lg.shiftAt 1 1) 0 -
        projCoord _ _ _ _ _ (lg.shiftAt 0 0) (lg.shiftAt 0 1) 0 = _
    rw [ha, hb]
    unfold shiftAt
    rw [ite_eq_right h01, ite_eq_left h11, ite_self, ite_self]
    ring
  have htr2 : lg.trace w 1 0 2 - lg.trace w 0 0 2 =
      (inner ℝ (dir2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 1)) *
        inner ℝ (left2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 0)) -
       inner ℝ (left2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 1)) *
        inner ℝ (dir2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 0))) /
      (inner ℝ (dir2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 0)) *
        inner ℝ (dir2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1))) := by
    have hne0 : inner ℝ (dir2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 0)) ≠ 0 := by
      rw [lg.idx_succ_eq_nxt 0]; exact (hw.2.2.1 _).ne'
    have hne1 : inner ℝ (dir2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1)) ≠ 0 := by
      rw [lg.idx_succ_eq_nxt 1]; exact (hw.2.2.1 _).ne'
    have ha := projCoord_affine (V0 := lg.V (lg.idx 1)) (V1 := lg.V (lg.idx 2)) (hw.1 _)
      (lg.φ (lg.idx 1)) (lg.φ (lg.idx 2)) (lg.shiftAt 1 1) (lg.shiftAt 1 2) (lg.trace w 1 0 1) hne1
    have hb := projCoord_affine (V0 := lg.V (lg.idx 1)) (V1 := lg.V (lg.idx 2)) (hw.1 _)
      (lg.φ (lg.idx 1)) (lg.φ (lg.idx 2)) (lg.shiftAt 0 1) (lg.shiftAt 0 2) (lg.trace w 0 0 1) hne1
    change projCoord _ _ _ _ _ (lg.shiftAt 1 1) (lg.shiftAt 1 2) (lg.trace w 1 0 1) -
        projCoord _ _ _ _ _ (lg.shiftAt 0 1) (lg.shiftAt 0 2) (lg.trace w 0 0 1) = _
    rw [ha, hb]
    unfold shiftAt
    rw [ite_eq_left h11, ite_eq_right h21, ite_self, ite_self]
    have hsub : lg.trace w 1 0 1 - lg.trace w 0 0 1 =
        inner ℝ (left2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 0)) /
          inner ℝ (dir2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 0)) := htr1
    have hlhs :
        (inner ℝ (dir2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 1)) /
          inner ℝ (dir2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1))) * lg.trace w 1 0 1 +
          (-(inner ℝ (left2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 1))) /
            inner ℝ (dir2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1))) * 1 -
        ((inner ℝ (dir2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 1)) /
          inner ℝ (dir2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1))) * lg.trace w 0 0 1) =
        (inner ℝ (dir2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 1)) /
          inner ℝ (dir2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1))) *
            (lg.trace w 1 0 1 - lg.trace w 0 0 1) -
          inner ℝ (left2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 1)) /
            inner ℝ (dir2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1)) := by ring
    have hEq :
        (inner ℝ (dir2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 1)) /
          inner ℝ (dir2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1)) * lg.trace w 1 0 1 +
        (inner ℝ (left2 (m := m) (lg.φ (lg.idx 2))) (lg.V (lg.idx 1) - lg.V (lg.idx 2)) +
          inner ℝ (dir2 (m := m) (lg.φ (lg.idx 2))) (lg.V (lg.idx 2) - lg.V (lg.idx 1)) *
            inner ℝ (left2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1)) /
            inner ℝ (dir2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1))) +
        -(inner ℝ (left2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 1))) /
          inner ℝ (dir2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1)) * 1 +
        inner ℝ (left2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1)) /
          inner ℝ (dir2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1)) * 0) -
        (inner ℝ (dir2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 1)) /
          inner ℝ (dir2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1)) * lg.trace w 0 0 1 +
        (inner ℝ (left2 (m := m) (lg.φ (lg.idx 2))) (lg.V (lg.idx 1) - lg.V (lg.idx 2)) +
          inner ℝ (dir2 (m := m) (lg.φ (lg.idx 2))) (lg.V (lg.idx 2) - lg.V (lg.idx 1)) *
            inner ℝ (left2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1)) /
            inner ℝ (dir2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1))) +
        -(inner ℝ (left2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 1))) /
          inner ℝ (dir2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1)) * 0 +
        inner ℝ (left2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1)) /
          inner ℝ (dir2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1)) * 0) =
        (inner ℝ (dir2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 1)) /
          inner ℝ (dir2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1))) *
            (lg.trace w 1 0 1 - lg.trace w 0 0 1) -
          inner ℝ (left2 (m := m) (lg.φ (lg.idx 1))) (w (lg.idx 1)) /
            inner ℝ (dir2 (m := m) (lg.φ (lg.idx 2))) (w (lg.idx 1)) := by ring
    rw [hEq, hsub]
    field_simp [hne0, hne1]
  have htr2_ne : lg.trace w 1 0 2 - lg.trace w 0 0 2 ≠ 0 := by
    rw [htr2, planar_cross_inv (hw.1 _) (hw.1 _)]
    have hidx0 : lg.idx 0 = ⟨0, by omega⟩ := Fin.ext (Nat.zero_mod _)
    have hidx1 : lg.idx 1 = ⟨1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hidx0, hidx1]
    have hne0 : inner ℝ (dir2 (m := m) (lg.φ ⟨1, by omega⟩)) (w ⟨0, by omega⟩) ≠ 0 := by
      rw [← hidx1, ← hidx0, lg.idx_succ_eq_nxt 0]; exact (hw.2.2.1 _).ne'
    have hne1 : inner ℝ (dir2 (m := m) (lg.φ (lg.idx 2))) (w ⟨1, by omega⟩) ≠ 0 := by
      rw [← hidx1, lg.idx_succ_eq_nxt 1]; exact (hw.2.2.1 _).ne'
    exact div_ne_zero hw.2.2.2 (mul_ne_zero hne0 hne1)
  -- For j ≥ 2 up to K, shiftAt 1 j = 0 and shiftAt 1 (j+1) = 0, so diff multiplies by slopeAt < 0
  have hind : ∀ j, 2 ≤ j → j ≤ lg.K → lg.trace w 1 0 j - lg.trace w 0 0 j ≠ 0 := by
    intro j hj2 hjK
    induction j with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 1
      · subst hk; exact htr2_ne
      · have ih' := ih (by omega) (by omega)
        have hne : inner ℝ (dir2 (m := m) (lg.φ (lg.idx (k + 1)))) (w (lg.idx k)) ≠ 0 := by
          rw [lg.idx_succ_eq_nxt k]; exact (hw.2.2.1 _).ne'
        have ha := projCoord_affine (V0 := lg.V (lg.idx k)) (V1 := lg.V (lg.idx (k + 1))) (hw.1 _)
          (lg.φ (lg.idx k)) (lg.φ (lg.idx (k + 1))) (lg.shiftAt 1 k) (lg.shiftAt 1 (k + 1))
          (lg.trace w 1 0 k) hne
        have hb := projCoord_affine (V0 := lg.V (lg.idx k)) (V1 := lg.V (lg.idx (k + 1))) (hw.1 _)
          (lg.φ (lg.idx k)) (lg.φ (lg.idx (k + 1))) (lg.shiftAt 0 k) (lg.shiftAt 0 (k + 1))
          (lg.trace w 0 0 k) hne
        have hk1 : k % lg.K ≠ 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hk2 : (k + 1) % lg.K ≠ 1 := by
          by_cases hlast : k + 1 = lg.K
          · rw [hlast, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hs1 : lg.shiftAt 1 k = 0 := by unfold shiftAt; rw [ite_eq_right hk1]
        have hs2 : lg.shiftAt 1 (k + 1) = 0 := by unfold shiftAt; rw [ite_eq_right hk2]
        have hs3 : lg.shiftAt 0 k = 0 := by unfold shiftAt; split_ifs <;> rfl
        have hs4 : lg.shiftAt 0 (k + 1) = 0 := by unfold shiftAt; split_ifs <;> rfl
        have hstep : lg.trace w 1 0 (k + 1) - lg.trace w 0 0 (k + 1) =
            lg.slopeAt w k * (lg.trace w 1 0 k - lg.trace w 0 0 k) := by
          change projCoord _ _ _ _ _ (lg.shiftAt 1 k) (lg.shiftAt 1 (k + 1)) (lg.trace w 1 0 k) -
              projCoord _ _ _ _ _ (lg.shiftAt 0 k) (lg.shiftAt 0 (k + 1)) (lg.trace w 0 0 k) = _
          rw [ha, hb, hs1, hs2, hs3, hs4]
          unfold slopeAt; ring
        rw [hstep]
        exact mul_ne_zero (lg.slopeAt_neg hw k).ne ih'
  exact hind lg.K (by omega) le_rfl

/-- At the limiting velocities `v`, `trace v 0 0 j = 0` and `ftime v 0 0 j = L j`. -/
theorem trace_v_zero : ∀ j, lg.trace lg.v 0 0 j = 0 := by
  intro j
  induction j with
  | zero => rfl
  | succ k ih =>
    change projCoord (lg.V (lg.idx k)) (lg.V (lg.idx (k + 1))) (lg.v (lg.idx k))
      (lg.φ (lg.idx k)) (lg.φ (lg.idx (k + 1)))
      (lg.shiftAt 0 k) (lg.shiftAt 0 (k + 1)) (lg.trace lg.v 0 0 k) = 0
    have hs1 : lg.shiftAt 0 k = 0 := by unfold shiftAt; split_ifs <;> rfl
    have hs2 : lg.shiftAt 0 (k + 1) = 0 := by unfold shiftAt; split_ifs <;> rfl
    rw [ih, hs1, hs2]
    have hch : lg.V (lg.idx (k + 1)) - lg.V (lg.idx k) = lg.L (lg.idx k) • lg.v (lg.idx k) := by
      rw [lg.idx_succ_eq_nxt k]; exact lg.hchord (lg.idx k)
    have hne : inner ℝ (dir2 (m := m) (lg.φ (lg.idx (k + 1)))) (lg.v (lg.idx k)) ≠ 0 := by
      rw [lg.idx_succ_eq_nxt k]; exact (lg.hhit _).ne'
    have hpt : projTime (lg.V (lg.idx k)) (lg.V (lg.idx (k + 1))) (lg.v (lg.idx k))
        (lg.φ (lg.idx k)) (lg.φ (lg.idx (k + 1))) 0 0 0 = lg.L (lg.idx k) := by
      unfold projTime
      rw [hch, inner_smul_right]
      field_simp [hne]
      ring
    unfold projCoord
    rw [hpt, show lg.V (lg.idx k) - lg.V (lg.idx (k + 1)) = -(lg.V (lg.idx (k + 1)) - lg.V (lg.idx k)) by abel,
        hch, inner_neg_right, inner_smul_right]
    ring

theorem ftime_v_eq (j : ℕ) : lg.ftime lg.v 0 0 j = lg.L (lg.idx j) := by
  unfold ftime projTime
  dsimp only
  have hs1 : lg.shiftAt 0 j = 0 := by unfold shiftAt; split_ifs <;> rfl
  have hs2 : lg.shiftAt 0 (j + 1) = 0 := by unfold shiftAt; split_ifs <;> rfl
  rw [lg.trace_v_zero j, hs1, hs2]
  have hch : lg.V (lg.idx (j + 1)) - lg.V (lg.idx j) = lg.L (lg.idx j) • lg.v (lg.idx j) := by
    rw [lg.idx_succ_eq_nxt j]; exact lg.hchord (lg.idx j)
  have hne : inner ℝ (dir2 (m := m) (lg.φ (lg.idx (j + 1)))) (lg.v (lg.idx j)) ≠ 0 := by
    rw [lg.idx_succ_eq_nxt j]; exact (lg.hhit _).ne'
  rw [hch, inner_smul_right]
  field_simp [hne]
  ring

theorem retb_v : lg.retb lg.v = 0 := lg.trace_v_zero lg.K

theorem retA_v : lg.retA lg.v = 1 := by
  unfold retA cumSlope
  have hfac (j : ℕ) : lg.slopeAt lg.v j =
      -(inner ℝ (dir2 (m := m) (lg.φ (lg.idx j))) (lg.v (lg.idx j)) /
        inner ℝ (dir2 (m := m) (lg.φ (lg.idx (j + 1)))) (lg.v (lg.idx (j + 1)))) := by
    unfold slopeAt
    rw [lg.idx_succ_eq_nxt j]
    unfold nxt
    rw [lg.hreflect (lg.idx j)]
    ring
  simp_rw [hfac, Finset.prod_neg]
  have heven : (-1 : ℝ) ^ lg.K = 1 := lg.hKeven.neg_one_pow
  rw [show (-1 : ℝ) ^ (Finset.range lg.K).card = 1 by rw [Finset.card_range]; exact heven, one_mul]
  let f : ℕ → ℝ := fun j => inner ℝ (dir2 (m := m) (lg.φ (lg.idx j))) (lg.v (lg.idx j))
  have htel : ∀ n, ∏ j ∈ Finset.range n, (f j / f (j + 1)) = f 0 / f n := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty]
      exact (div_self (lg.hleave (lg.idx 0)).ne).symm
    | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      have hne : f k ≠ 0 := (lg.hleave (lg.idx k)).ne
      field_simp [hne]
  rw [htel lg.K]
  have hidxK : lg.idx lg.K = lg.idx 0 := Fin.ext (by change lg.K % lg.K = 0 % lg.K; simp)
  have hfK : f lg.K = f 0 := by dsimp only [f]; rw [hidxK]
  rw [hfK]
  exact div_self (lg.hleave (lg.idx 0)).ne

/-- Continuity of `trace`, `ftime`, `retA`, `retb`, `retB` at `(lg.v, 0, 0)`. -/
theorem trace_continuousAt (j : ℕ) :
    ContinuousAt (fun p : (Fin lg.K → E m) × ℝ × ℝ => lg.trace p.1 p.2.1 p.2.2 j) (lg.v, 0, 0) := by
  induction j with
  | zero => exact continuous_snd.snd.continuousAt
  | succ k ih =>
    have hne : inner ℝ (dir2 (m := m) (lg.φ (lg.idx (k + 1)))) (lg.v (lg.idx k)) ≠ 0 := by
      rw [lg.idx_succ_eq_nxt k]; exact (lg.hhit _).ne'
    have hw : ContinuousAt (fun p : (Fin lg.K → E m) × ℝ × ℝ => p.1 (lg.idx k)) (lg.v, 0, 0) :=
      ((continuous_apply (lg.idx k)).comp continuous_fst).continuousAt
    have hsh0 : ContinuousAt (fun p : (Fin lg.K → E m) × ℝ × ℝ => lg.shiftAt p.2.1 k) (lg.v, 0, 0) := by
      unfold shiftAt; split_ifs
      · exact continuous_snd.fst.continuousAt
      · exact continuousAt_const
    have hsh1 : ContinuousAt (fun p : (Fin lg.K → E m) × ℝ × ℝ => lg.shiftAt p.2.1 (k + 1)) (lg.v, 0, 0) := by
      unfold shiftAt; split_ifs
      · exact continuous_snd.fst.continuousAt
      · exact continuousAt_const
    have hden : ContinuousAt (fun p : (Fin lg.K → E m) × ℝ × ℝ =>
        inner ℝ (dir2 (m := m) (lg.φ (lg.idx (k + 1)))) (p.1 (lg.idx k))) (lg.v, 0, 0) :=
      continuousAt_const.inner hw
    have hpt : ContinuousAt (fun p : (Fin lg.K → E m) × ℝ × ℝ =>
        projTime (lg.V (lg.idx k)) (lg.V (lg.idx (k + 1))) (p.1 (lg.idx k))
          (lg.φ (lg.idx k)) (lg.φ (lg.idx (k + 1)))
          (lg.shiftAt p.2.1 k) (lg.shiftAt p.2.1 (k + 1)) (lg.trace p.1 p.2.1 p.2.2 k)) (lg.v, 0, 0) := by
      unfold projTime
      exact (((continuousAt_const.add hsh1).sub (hsh0.mul continuousAt_const)).sub
        (ih.mul continuousAt_const)).div hden hne
    unfold trace projCoord
    exact ((continuousAt_const.add (hsh0.mul continuousAt_const)).add (ih.mul continuousAt_const)).add
      (hpt.mul (continuousAt_const.inner hw))

theorem ftime_continuousAt (j : ℕ) :
    ContinuousAt (fun p : (Fin lg.K → E m) × ℝ × ℝ => lg.ftime p.1 p.2.1 p.2.2 j) (lg.v, 0, 0) := by
  have hne : inner ℝ (dir2 (m := m) (lg.φ (lg.idx (j + 1)))) (lg.v (lg.idx j)) ≠ 0 := by
    rw [lg.idx_succ_eq_nxt j]; exact (lg.hhit _).ne'
  have hw : ContinuousAt (fun p : (Fin lg.K → E m) × ℝ × ℝ => p.1 (lg.idx j)) (lg.v, 0, 0) :=
    ((continuous_apply (lg.idx j)).comp continuous_fst).continuousAt
  have hsh0 : ContinuousAt (fun p : (Fin lg.K → E m) × ℝ × ℝ => lg.shiftAt p.2.1 j) (lg.v, 0, 0) := by
    unfold shiftAt; split_ifs
    · exact continuous_snd.fst.continuousAt
    · exact continuousAt_const
  have hsh1 : ContinuousAt (fun p : (Fin lg.K → E m) × ℝ × ℝ => lg.shiftAt p.2.1 (j + 1)) (lg.v, 0, 0) := by
    unfold shiftAt; split_ifs
    · exact continuous_snd.fst.continuousAt
    · exact continuousAt_const
  unfold ftime projTime
  exact (((continuousAt_const.add hsh1).sub (hsh0.mul continuousAt_const)).sub
    ((lg.trace_continuousAt j).mul continuousAt_const)).div (continuousAt_const.inner hw) hne

theorem retA_continuousAt : ContinuousAt lg.retA lg.v := by
  have hcum : ∀ n, ContinuousAt (fun w : Fin lg.K → E m => lg.cumSlope w n) lg.v := by
    intro n
    induction n with
    | zero => simpa [cumSlope] using (continuousAt_const : ContinuousAt (fun _ : Fin lg.K → E m => (1 : ℝ)) lg.v)
    | succ k ih =>
      have hne : inner ℝ (dir2 (m := m) (lg.φ (lg.idx (k + 1)))) (lg.v (lg.idx k)) ≠ 0 := by
        rw [lg.idx_succ_eq_nxt k]; exact (lg.hhit _).ne'
      have hw : ContinuousAt (fun w : Fin lg.K → E m => w (lg.idx k)) lg.v :=
        (continuous_apply (lg.idx k)).continuousAt
      have hsl : ContinuousAt (fun w : Fin lg.K → E m => lg.slopeAt w k) lg.v :=
        (continuousAt_const.inner hw).div (continuousAt_const.inner hw) hne
      have heq : (fun w : Fin lg.K → E m => lg.cumSlope w (k + 1)) =
          fun w => lg.cumSlope w k * lg.slopeAt w k := by
        ext w; unfold cumSlope; rw [Finset.prod_range_succ]
      rw [heq]
      exact ih.mul hsl
  exact hcum lg.K

theorem retb_continuousAt : ContinuousAt lg.retb lg.v := by
  have hc : ContinuousAt (fun w : Fin lg.K → E m => (w, (0 : ℝ), (0 : ℝ))) lg.v :=
    continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const)
  exact (lg.trace_continuousAt lg.K).comp
    (f := fun w : Fin lg.K → E m => (w, (0 : ℝ), (0 : ℝ))) hc

theorem retB_continuousAt : ContinuousAt lg.retB lg.v := by
  -- Prove continuousAt of trace w 1 0 j at v directly via trace_continuousAt or induction
  have h1 : ∀ j, ContinuousAt (fun w : Fin lg.K → E m => lg.trace w 1 0 j) lg.v := by
    intro j
    induction j with
    | zero => exact continuousAt_const
    | succ k ih =>
      have hne : inner ℝ (dir2 (m := m) (lg.φ (lg.idx (k + 1)))) (lg.v (lg.idx k)) ≠ 0 := by
        rw [lg.idx_succ_eq_nxt k]; exact (lg.hhit _).ne'
      have hw : ContinuousAt (fun w : Fin lg.K → E m => w (lg.idx k)) lg.v :=
        (continuous_apply (lg.idx k)).continuousAt
      have hpt : ContinuousAt (fun w : Fin lg.K → E m =>
          projTime (lg.V (lg.idx k)) (lg.V (lg.idx (k + 1))) (w (lg.idx k))
            (lg.φ (lg.idx k)) (lg.φ (lg.idx (k + 1)))
            (lg.shiftAt 1 k) (lg.shiftAt 1 (k + 1)) (lg.trace w 1 0 k)) lg.v := by
        unfold projTime
        exact (continuousAt_const.sub (ih.mul continuousAt_const)).div
          (continuousAt_const.inner hw) hne
      unfold trace projCoord
      exact (continuousAt_const.add (ih.mul continuousAt_const)).add
        (hpt.mul (continuousAt_const.inner hw))
  exact (h1 lg.K).sub lg.retb_continuousAt

/-- Iterated affine return map `u_{r+1} = A * u_r + c` starting from `u_0 = u_minus`. -/
def geomSum (A : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, A ^ k

theorem geomSum_pos {A : ℝ} (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n) : 0 < geomSum A n := by
  unfold geomSum
  have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have h1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range n, A ^ k := by
    calc (1 : ℝ) = A ^ 0 := (pow_zero A).symm
      _ ≤ ∑ k ∈ Finset.range n, A ^ k :=
        Finset.single_le_sum (fun k _ => pow_nonneg hA.le k) h0
  linarith

theorem geomSum_ge_one {A : ℝ} (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ geomSum A n := by
  unfold geomSum
  calc (1 : ℝ) = A ^ 0 := (pow_zero A).symm
    _ ≤ ∑ k ∈ Finset.range n, A ^ k :=
      Finset.single_le_sum (fun k _ => pow_nonneg hA.le k) (Finset.mem_range.mpr (by omega))

theorem geomSum_ge_last {A : ℝ} (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n) :
    A ^ (n - 1) ≤ geomSum A n := by
  unfold geomSum
  exact Finset.single_le_sum (fun k _ => pow_nonneg hA.le k) (Finset.mem_range.mpr (by omega))

theorem affine_iter_formula (A c u0 : ℝ) (r : ℕ) :
    (fun u => A * u + c)^[r] u0 = A ^ r * u0 + geomSum A r * c := by
  induction r with
  | zero => simp [geomSum]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    have hsum : geomSum A (k + 1) = A * geomSum A k + 1 := by
      unfold geomSum
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun x _ => pow_succ' A x
    rw [hsum]
    ring

theorem affine_iter_step (A c u0 : ℝ) (r : ℕ) :
    (fun u => A * u + c)^[r + 1] u0 - (fun u => A * u + c)^[r] u0 =
      A ^ r * ((A - 1) * u0 + c) := by
  rw [affine_iter_formula, affine_iter_formula]
  have hsum : geomSum A (r + 1) = geomSum A r + A ^ r := Finset.sum_range_succ _ r
  rw [hsum, pow_succ']
  ring

theorem affine_iter_target {A u_minus u_plus : ℝ} (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n) :
    let c := (u_plus - A ^ n * u_minus) / geomSum A n
    (fun u => A * u + c)^[n] u_minus = u_plus ∧
    (A - 1) * u_minus + c = (u_plus - u_minus) / geomSum A n := by
  intro c
  have hS : geomSum A n ≠ 0 := (geomSum_pos hA hn).ne'
  have h1 : (fun u => A * u + c)^[n] u_minus = u_plus := by
    rw [affine_iter_formula]
    dsimp only [c]
    field_simp [hS]; ring
  have h2 : (A - 1) * geomSum A n = A ^ n - 1 := by
    unfold geomSum
    have := mul_geom_sum A n
    linarith
  have h3 : (A - 1) * u_minus + c = (u_plus - u_minus) / geomSum A n := by
    dsimp only [c]
    field_simp [hS]
    linear_combination u_minus * h2
  exact ⟨h1, h3⟩

/-- Key uniform bound independent of `n`: `|c| ≤ |u_plus| + A * |u_minus|`! -/
theorem affine_shift_bound {A u_minus u_plus : ℝ} (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n) :
    |(u_plus - A ^ n * u_minus) / geomSum A n| ≤ |u_plus| + A * |u_minus| := by
  have hSpos := geomSum_pos hA hn
  have hS1 := geomSum_ge_one hA hn
  have hSL := geomSum_ge_last hA hn
  rw [abs_div, abs_of_pos hSpos]
  have htri : |u_plus - A ^ n * u_minus| ≤ |u_plus| + |A ^ n * u_minus| := abs_sub _ _
  have h1 : |u_plus| / geomSum A n ≤ |u_plus| := div_le_self (abs_nonneg _) hS1
  have h2 : |A ^ n * u_minus| / geomSum A n ≤ A * |u_minus| := by
    rw [abs_mul, abs_of_pos (pow_pos hA n), div_le_iff₀ hSpos]
    have hpow : A ^ n = A * A ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [hpow]
    have hmul := mul_le_mul_of_nonneg_left hSL (mul_nonneg hA.le (abs_nonneg u_minus))
    linarith
  have h3 : |u_plus - A ^ n * u_minus| / geomSum A n ≤
      |u_plus| / geomSum A n + |A ^ n * u_minus| / geomSum A n := by
    rw [← add_div]; exact div_le_div_of_nonneg_right htri hSpos.le
  linarith

/-- Full realization of `N_lap` repeated laps at one mark site with separated entry, returns, exit. -/
structure LapRealization (lg : LapGeom m) (w : Fin lg.K → E m) (N_lap : ℕ) where
  τ : ℝ
  η : ℝ
  h0 : ℝ
  hτ_pos : 0 < τ
  hη_pos : 0 < η
  C_in : E m
  C_out : E m
  hC_in : C_in = lg.V ⟨0, by have := lg.hK4; omega⟩ - τ • left2 (lg.φ ⟨0, by have := lg.hK4; omega⟩) -
    η • dir2 (lg.φ ⟨0, by have := lg.hK4; omega⟩)
  hC_out : C_out = lg.V ⟨0, by have := lg.hK4; omega⟩ + τ • left2 (lg.φ ⟨0, by have := lg.hK4; omega⟩) -
    η • dir2 (lg.φ ⟨0, by have := lg.hK4; omega⟩)
  u : ℕ → ℝ
  hu_strict : ∀ r < N_lap, u r < u (r + 1)
  hu_mid_bounds : ∀ r, 1 ≤ r → r < N_lap → -τ < u r ∧ u r < τ
  hreturn : ∀ r < N_lap, lg.trace w h0 (u r) lg.K = u (r + 1)
  t_first : ℝ
  t_last : ℝ
  ht_first_pos : 0 < t_first
  ht_last_pos : 0 < t_last
  hflight_first : lg.hitPt w h0 (u 0) 1 - C_in = t_first • w ⟨0, by have := lg.hK4; omega⟩
  hflight_last : C_out - lg.hitPt w h0 (u (N_lap - 1)) (lg.K - 1) =
    t_last • w ⟨lg.K - 1, by have := lg.hK4; omega⟩
  ht_mid_pos : ∀ r < N_lap, ∀ j < lg.K, 0 < lg.ftime w h0 (u r) j
  hinj_wall : ∀ j < lg.K, ∀ r1 < N_lap, ∀ r2 < N_lap, r1 ≠ r2 →
    lg.hitPt w h0 (u r1) j ≠ lg.hitPt w h0 (u r2) j
  hclose_pt : ∀ δ_pt > 0, (‖C_in - lg.V ⟨0, by have := lg.hK4; omega⟩‖ < δ_pt ∧
    ‖C_out - lg.V ⟨0, by have := lg.hK4; omega⟩‖ < δ_pt ∧
    ∀ r < N_lap, ∀ j < lg.K, ‖lg.hitPt w h0 (u r) j - lg.V (lg.idx j)‖ < δ_pt) → True

/-- Existence of a drift-separated realization for ANY `w` near `lg.v` (with `w 0 = v 0`, `w (K-1) = v (K-1)`),
    ANY `N_lap ≥ 1`, and ANY prescribed closeness `δ > 0` and base-shift cap `τ_cap > 0`! -/
theorem exists_realization (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε_w > 0, ∃ τ_lim > 0,
      ∀ (w : Fin lg.K → E m),
        (∀ l, IsPlanar (w l)) →
        w ⟨0, by have := lg.hK4; omega⟩ = lg.v ⟨0, by have := lg.hK4; omega⟩ →
        w ⟨lg.K - 1, by have := lg.hK4; omega⟩ = lg.v ⟨lg.K - 1, by have := lg.hK4; omega⟩ →
        (∀ l, ‖w l - lg.v l‖ < ε_w) →
      ∀ (N_lap : ℕ), 1 ≤ N_lap →
      ∀ (τ : ℝ), 0 < τ → τ < τ_lim →
      ∀ (N_in N_out : E m),
        inner ℝ N_in (left2 (m := m) (lg.φ ⟨0, by have := lg.hK4; omega⟩)) < 0 →
        0 < inner ℝ N_out (left2 (m := m) (lg.φ ⟨0, by have := lg.hK4; omega⟩)) →
      ∃ (η h0 t_first t_last : ℝ) (u : ℕ → ℝ),
        let p0 : Fin lg.K := ⟨0, by have := lg.hK4; omega⟩
        let pK : Fin lg.K := ⟨lg.K - 1, by have := lg.hK4; omega⟩
        let C_in := lg.V p0 - τ • left2 (lg.φ p0) - η • dir2 (lg.φ p0)
        let C_out := lg.V p0 + τ • left2 (lg.φ p0) - η • dir2 (lg.φ p0)
        0 < η ∧ η < δ ∧ |h0| < δ ∧
        (∀ r < N_lap, u r < u (r + 1)) ∧
        (∀ r < N_lap, lg.trace w h0 (u r) lg.K = u (r + 1)) ∧
        0 < t_first ∧ 0 < t_last ∧
        lg.hitPt w h0 (u 0) 1 - C_in = t_first • w p0 ∧
        C_out - lg.hitPt w h0 (u (N_lap - 1)) (lg.K - 1) = t_last • w pK ∧
        (∀ r < N_lap, ∀ j < lg.K, 0 < lg.ftime w h0 (u r) j) ∧
        (∀ r < N_lap, ∀ j < lg.K, |lg.ftime w h0 (u r) j - lg.L (lg.idx j)| < δ) ∧
        |t_first - lg.L p0| < δ ∧ |t_last - lg.L pK| < δ ∧
        (∀ j < lg.K, ∀ r1 < N_lap, ∀ r2 < N_lap, r1 ≠ r2 →
          lg.hitPt w h0 (u r1) j ≠ lg.hitPt w h0 (u r2) j) ∧
        ‖C_in - lg.V p0‖ < δ ∧ ‖C_out - lg.V p0‖ < δ ∧
        (∀ r < N_lap, ∀ j < lg.K, ‖lg.hitPt w h0 (u r) j - lg.V (lg.idx j)‖ < δ) ∧
        inner ℝ (dir2 (m := m) (lg.φ p0)) (C_in - lg.V p0) < 0 ∧
        inner ℝ (dir2 (m := m) (lg.φ p0)) (C_out - lg.V p0) < 0 ∧
        inner ℝ N_in (C_out - C_in) < 0 ∧
        inner ℝ N_out (C_in - C_out) < 0 ∧
        (∀ r, 1 ≤ r → r < N_lap →
          inner ℝ N_in (lg.hitPt w h0 (u r) 0 - C_in) < 0 ∧
          inner ℝ N_out (lg.hitPt w h0 (u r) 0 - C_out) < 0) := by
  have hK4 := lg.hK4
  let p0 : Fin lg.K := ⟨0, by omega⟩
  let pK : Fin lg.K := ⟨lg.K - 1, by omega⟩
  have : Nonempty (Fin lg.K) := ⟨p0⟩
  -- Gather neighborhood bounds around (lg.v, 0, 0) for trace, ftime, retA, retb, retB, Admissible
  have hB0 : lg.retB lg.v ≠ 0 := lg.retB_ne_zero lg.admissible_v
  have hBabs : 0 < |lg.retB lg.v| := abs_pos.mpr hB0
  have hLmin : 0 < Finset.univ.inf' Finset.univ_nonempty lg.L := by
    rw [Finset.lt_inf'_iff]; intro l _; exact lg.hL_pos l
  let δ1 := min (δ / 4) (Finset.univ.inf' Finset.univ_nonempty lg.L / 4)
  have hδ1 : 0 < δ1 := lt_min (by linarith) (by linarith)
  -- ContinuousAt neighborhoods at (lg.v, 0, 0) for all j < K
  have hnbhd_all : ∀ᶠ p : (Fin lg.K → E m) × ℝ × ℝ in 𝓝 (lg.v, 0, 0),
      ∀ j : Fin lg.K, |lg.trace p.1 p.2.1 p.2.2 j.val| < δ1 ∧
        |lg.ftime p.1 p.2.1 p.2.2 j.val - lg.L (lg.idx j.val)| < δ1 := by
    rw [eventually_all]
    intro j
    have h1 := (lg.trace_continuousAt j.val).eventually (Metric.ball_mem_nhds _ hδ1)
    have h2 := (lg.ftime_continuousAt j.val).eventually (Metric.ball_mem_nhds _ hδ1)
    filter_upwards [h1, h2] with p hp1 hp2
    rw [Real.dist_eq, lg.trace_v_zero j.val, sub_zero] at hp1
    rw [Real.dist_eq, lg.ftime_v_eq j.val] at hp2
    exact ⟨hp1, hp2⟩
  -- Extract metric ball radii (r_w, r_h, r_u) for hnbhd_all
  rw [Metric.eventually_nhds_iff] at hnbhd_all
  obtain ⟨r0, hr0_pos, hr0⟩ := hnbhd_all
  let r_uh := min (r0 / 2) (δ / 4)
  have hr_uh_pos : 0 < r_uh := lt_min (by linarith) (by linarith)
  -- Neighborhood around lg.v for Admissible + retA ∈ (1/2, 2) + |retB| > |retB v|/2 + |retb| < ...
  let b_cap := r_uh * (|lg.retB lg.v| / 4)
  have hb_cap_pos : 0 < b_cap := mul_pos hr_uh_pos (by linarith)
  have hnbhd_v : ∀ᶠ w in 𝓝 lg.v,
      (∀ l, inner ℝ (dir2 (m := m) (lg.φ l)) (w l) < 0) ∧
      (∀ l, 0 < inner ℝ (dir2 (m := m) (lg.φ (lg.nxt l))) (w l)) ∧
      (inner ℝ (e0 (m := m)) (w ⟨1, by omega⟩) * inner ℝ (e1 (m := m)) (w p0) -
        inner ℝ (e1 (m := m)) (w ⟨1, by omega⟩) * inner ℝ (e0 (m := m)) (w p0) ≠ 0) ∧
      |lg.retA w - 1| < 1 / 2 ∧
      |lg.retb w| < b_cap ∧
      |lg.retB lg.v| / 2 < |lg.retB w| := by
    have h1 : ∀ᶠ w in 𝓝 lg.v, ∀ l, inner ℝ (dir2 (m := m) (lg.φ l)) (w l) < 0 := by
      rw [eventually_all]
      intro l
      have hc : ContinuousAt (fun w : Fin lg.K → E m => inner ℝ (dir2 (m := m) (lg.φ l)) (w l)) lg.v :=
        continuousAt_const.inner (continuous_apply l).continuousAt
      exact hc.eventually (gt_mem_nhds (lg.hleave l))
    have h2 : ∀ᶠ w in 𝓝 lg.v, ∀ l, 0 < inner ℝ (dir2 (m := m) (lg.φ (lg.nxt l))) (w l) := by
      rw [eventually_all]
      intro l
      have hc : ContinuousAt (fun w : Fin lg.K → E m =>
          inner ℝ (dir2 (m := m) (lg.φ (lg.nxt l))) (w l)) lg.v :=
        continuousAt_const.inner (continuous_apply l).continuousAt
      exact hc.eventually (lt_mem_nhds (lg.hhit l))
    have h3 : ∀ᶠ w in 𝓝 lg.v,
        inner ℝ (e0 (m := m)) (w ⟨1, by omega⟩) * inner ℝ (e1 (m := m)) (w p0) -
          inner ℝ (e1 (m := m)) (w ⟨1, by omega⟩) * inner ℝ (e0 (m := m)) (w p0) ≠ 0 := by
      have hc : ContinuousAt (fun w : Fin lg.K → E m =>
          inner ℝ (e0 (m := m)) (w ⟨1, by omega⟩) * inner ℝ (e1 (m := m)) (w p0) -
            inner ℝ (e1 (m := m)) (w ⟨1, by omega⟩) * inner ℝ (e0 (m := m)) (w p0)) lg.v :=
        ((continuousAt_const.inner (continuous_apply _).continuousAt).mul
          (continuousAt_const.inner (continuous_apply _).continuousAt)).sub
        ((continuousAt_const.inner (continuous_apply _).continuousAt).mul
          (continuousAt_const.inner (continuous_apply _).continuousAt))
      exact hc.eventually_ne lg.hnoncol
    have h4 : ∀ᶠ w in 𝓝 lg.v, |lg.retA w - 1| < 1 / 2 := by
      have := lg.retA_continuousAt.eventually (Metric.ball_mem_nhds (lg.retA lg.v) (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [this] with w hw
      rwa [Real.dist_eq, lg.retA_v] at hw
    have h5 : ∀ᶠ w in 𝓝 lg.v, |lg.retb w| < b_cap := by
      have := lg.retb_continuousAt.eventually (Metric.ball_mem_nhds (lg.retb lg.v) hb_cap_pos)
      filter_upwards [this] with w hw
      rwa [Real.dist_eq, lg.retb_v, sub_zero] at hw
    have h6 : ∀ᶠ w in 𝓝 lg.v, |lg.retB lg.v| / 2 < |lg.retB w| := by
      have := (continuous_abs.continuousAt.comp lg.retB_continuousAt).eventually
        (lt_mem_nhds (show |lg.retB lg.v| / 2 < |lg.retB lg.v| by linarith))
      exact this
    filter_upwards [h1, h2, h3, h4, h5, h6] with w a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  rw [Metric.eventually_nhds_iff] at hnbhd_v
  obtain ⟨r1, hr1_pos, hr1⟩ := hnbhd_v
  let ε_w := min (r0 / 2) r1
  have hε_w : 0 < ε_w := lt_min (by linarith) hr1_pos
  -- Choose τ_lim small enough that 3 * τ_lim < r_uh and 6 * τ_lim < b_cap
  let τ_lim := min (r_uh / 4) (b_cap / 8)
  have hτ_lim : 0 < τ_lim := lt_min (by linarith) (by linarith)
  refine ⟨ε_w, hε_w, τ_lim, hτ_lim, ?_⟩
  intro w hw_pl hw0 hwK hw_close N_lap hN τ hτ_pos hτ_lt N_in N_out hNin hNout
  have hw_dist : dist w lg.v < r1 := by
    rw [dist_pi_lt_iff hr1_pos]
    intro l
    rw [dist_eq_norm]
    exact (hw_close l).trans_le (min_le_right _ _)
  have hw_dist0 : dist w lg.v < r0 / 2 := by
    rw [dist_pi_lt_iff (by linarith)]
    intro l
    rw [dist_eq_norm]
    exact (hw_close l).trans_le (min_le_left _ _)
  obtain ⟨hleave_w, hhit_w, hnoncol_w, hA_bd, hb_bd, hB_bd⟩ := hr1 hw_dist
  have hwadm : lg.Admissible w := ⟨hw_pl, hleave_w, hhit_w, hnoncol_w⟩
  have hA_pos : 0 < lg.retA w := lg.retA_pos hwadm
  have hA_lt2 : lg.retA w < 2 := by linarith [(abs_lt.mp hA_bd).2]
  have hB_ne : lg.retB w ≠ 0 := lg.retB_ne_zero hwadm
  -- Virtual shift slopes s_minus = η / (-inner N0 v0), s_plus = η / (inner N0 v_{K-1})
  have hN0_v0 : inner ℝ (dir2 (m := m) (lg.φ p0)) (lg.v p0) < 0 := lg.hleave p0
  have hN0_vK : 0 < inner ℝ (dir2 (m := m) (lg.φ p0)) (lg.v pK) := by
    have hnxt : lg.nxt pK = p0 := by
      apply Fin.ext; change (lg.K - 1 + 1) % lg.K = 0
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have := lg.hhit pK
    rwa [hnxt] at this
  let α_in : ℝ := -inner ℝ (left2 (m := m) (lg.φ p0)) (lg.v p0) /
    (-inner ℝ (dir2 (m := m) (lg.φ p0)) (lg.v p0))
  let α_out : ℝ := inner ℝ (left2 (m := m) (lg.φ p0)) (lg.v pK) /
    inner ℝ (dir2 (m := m) (lg.φ p0)) (lg.v pK)
  let σ_in : ℝ := 1 / (-inner ℝ (dir2 (m := m) (lg.φ p0)) (lg.v p0))
  let σ_out : ℝ := 1 / inner ℝ (dir2 (m := m) (lg.φ p0)) (lg.v pK)
  have hσ_in : 0 < σ_in := div_pos one_pos (neg_pos.mpr hN0_v0)
  have hσ_out : 0 < σ_out := div_pos one_pos hN0_vK
  -- Functions of η:
  let u_m (η : ℝ) : ℝ := -τ + α_in * η
  let u_p (η : ℝ) : ℝ := τ + α_out * η
  let c_of (η : ℝ) : ℝ := (u_p η - lg.retA w ^ N_lap * u_m η) / geomSum (lg.retA w) N_lap
  let h0_of (η : ℝ) : ℝ := (c_of η - lg.retb w) / lg.retB w
  let u_of (η : ℝ) (r : ℕ) : ℝ := (fun z => lg.retA w * z + c_of η)^[r] (u_m η)
  -- At η = 0: u_of 0 r is strictly increasing from -τ to +τ!
  have h0_iter (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < N_lap) :
      -τ < u_of 0 r ∧ u_of 0 r < τ := by
    have hstep (k : ℕ) : u_of 0 (k + 1) - u_of 0 k =
        lg.retA w ^ k * ((2 * τ) / geomSum (lg.retA w) N_lap) := by
      dsimp only [u_of]
      rw [affine_iter_step]
      have ht := (affine_iter_target hA_pos hN (u_minus := u_m 0) (u_plus := u_p 0)).2
      dsimp only [c_of]
      rw [ht]
      have h1 : u_p 0 - u_m 0 = 2 * τ := by dsimp only [u_p, u_m]; ring
      rw [h1]
    have hinc : ∀ a b, a < b → u_of 0 a < u_of 0 b := by
      intro a b hab
      induction b with
      | zero => omega
      | succ k ih =>
        have hs : 0 < u_of 0 (k + 1) - u_of 0 k := by
          rw [hstep k]
          exact mul_pos (pow_pos hA_pos k) (div_pos (by linarith) (geomSum_pos hA_pos hN))
        by_cases hak : a = k
        · subst hak; linarith
        · have := ih (by omega); linarith
    have hstart : u_of 0 0 = -τ := by simp [u_of, u_m]
    have hend : u_of 0 N_lap = τ := by
      dsimp only [u_of, c_of]
      have := (affine_iter_target hA_pos hN (u_minus := u_m 0) (u_plus := u_p 0)).1
      simpa [u_p] using this
    exact ⟨hstart ▸ hinc 0 r (by omega), hend ▸ hinc r N_lap hr2⟩
  -- Continuity of u_of η r as η → 0+
  have hu_cont (r : ℕ) : Continuous (fun η => u_of η r) := by
    have hcm : Continuous u_m := continuous_const.add (continuous_const.mul continuous_id)
    have hcp : Continuous u_p := continuous_const.add (continuous_const.mul continuous_id)
    have hcc : Continuous c_of :=
      (hcp.sub (continuous_const.mul hcm)).div_const _
    dsimp only [u_of]
    have heq : (fun η => (fun z => lg.retA w * z + c_of η)^[r] (u_m η)) =
        (fun η => lg.retA w ^ r * u_m η + geomSum (lg.retA w) r * c_of η) := by
      ext η; exact affine_iter_formula _ _ _ _
    rw [heq]
    exact (continuous_const.mul hcm).add (continuous_const.mul hcc)
  -- For all sufficiently small η > 0:
  -- (1) η < δ / 4, |u_m η| < 2 * τ, |u_p η| < 2 * τ, u_m η < u_p η
  -- (2) σ_in * η < δ1, σ_out * η < δ1
  -- (3) for all 1 ≤ r < N_lap, inner N_in ((u_of η r + τ) • T0 + η • N0) < 0 and inner N_out ((u_of η r - τ) • T0 + η • N0) < 0
  have hev_η : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      0 < η ∧ η < δ / 4 ∧ |u_m η| < 2 * τ ∧ |u_p η| < 2 * τ ∧ u_m η < u_p η ∧
      σ_in * η < δ1 ∧ σ_out * η < δ1 ∧
      ∀ r : Fin N_lap, 1 ≤ r.val →
        inner ℝ N_in ((u_of η r.val + τ) • left2 (lg.φ p0) + η • dir2 (lg.φ p0)) < 0 ∧
        inner ℝ N_out ((u_of η r.val - τ) • left2 (lg.φ p0) + η • dir2 (lg.φ p0)) < 0 := by
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
    have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < δ / 4 :=
      nhdsWithin_le_nhds (gt_mem_nhds (by linarith))
    have h3 : ∀ᶠ η in 𝓝[>] (0 : ℝ), |u_m η| < 2 * τ := by
      have hc : Continuous (fun η => |u_m η|) :=
        continuous_abs.comp (continuous_const.add (continuous_const.mul continuous_id))
      exact nhdsWithin_le_nhds (hc.continuousAt.eventually
        (gt_mem_nhds (by simp [u_m, abs_neg, abs_of_pos hτ_pos]; linarith)))
    have h4 : ∀ᶠ η in 𝓝[>] (0 : ℝ), |u_p η| < 2 * τ := by
      have hc : Continuous (fun η => |u_p η|) :=
        continuous_abs.comp (continuous_const.add (continuous_const.mul continuous_id))
      exact nhdsWithin_le_nhds (hc.continuousAt.eventually
        (gt_mem_nhds (by simp [u_p, abs_of_pos hτ_pos]; linarith)))
    have h5 : ∀ᶠ η in 𝓝[>] (0 : ℝ), u_m η < u_p η := by
      have hc : Continuous (fun η => u_p η - u_m η) :=
        (continuous_const.add (continuous_const.mul continuous_id)).sub
          (continuous_const.add (continuous_const.mul continuous_id))
      filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.eventually
        (lt_mem_nhds (show (0 : ℝ) < u_p 0 - u_m 0 by simp [u_p, u_m]; linarith)))] with η hη
      linarith
    have h6 : ∀ᶠ η in 𝓝[>] (0 : ℝ), σ_in * η < δ1 :=
      nhdsWithin_le_nhds ((continuous_const.mul continuous_id).continuousAt.eventually
        (gt_mem_nhds (by simpa using hδ1)))
    have h7 : ∀ᶠ η in 𝓝[>] (0 : ℝ), σ_out * η < δ1 :=
      nhdsWithin_le_nhds ((continuous_const.mul continuous_id).continuousAt.eventually
        (gt_mem_nhds (by simpa using hδ1)))
    have h8 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ r : Fin N_lap, 1 ≤ r.val →
        inner ℝ N_in ((u_of η r.val + τ) • left2 (lg.φ p0) + η • dir2 (lg.φ p0)) < 0 ∧
        inner ℝ N_out ((u_of η r.val - τ) • left2 (lg.φ p0) + η • dir2 (lg.φ p0)) < 0 := by
      rw [eventually_all]
      intro r
      by_cases hr1 : 1 ≤ r.val
      · obtain ⟨hlo, hhi⟩ := h0_iter r.val hr1 r.isLt
        have hcin : Continuous (fun η =>
            inner ℝ N_in ((u_of η r.val + τ) • left2 (lg.φ p0) + η • dir2 (lg.φ p0))) :=
          continuous_const.inner
            ((((hu_cont r.val).add continuous_const).smul continuous_const).add
              (continuous_id.smul continuous_const))
        have hcout : Continuous (fun η =>
            inner ℝ N_out ((u_of η r.val - τ) • left2 (lg.φ p0) + η • dir2 (lg.φ p0))) :=
          continuous_const.inner
            ((((hu_cont r.val).sub continuous_const).smul continuous_const).add
              (continuous_id.smul continuous_const))
        have hval_in : inner ℝ N_in ((u_of 0 r.val + τ) • left2 (lg.φ p0) + (0 : ℝ) • dir2 (lg.φ p0)) < 0 := by
          rw [zero_smul, add_zero, inner_smul_right]
          exact mul_neg_of_pos_of_neg (by linarith) hNin
        have hval_out : inner ℝ N_out ((u_of 0 r.val - τ) • left2 (lg.φ p0) + (0 : ℝ) • dir2 (lg.φ p0)) < 0 := by
          rw [zero_smul, add_zero, inner_smul_right]
          exact mul_neg_of_neg_of_pos (by linarith) hNout
        filter_upwards [nhdsWithin_le_nhds (hcin.continuousAt.eventually (gt_mem_nhds hval_in)),
          nhdsWithin_le_nhds (hcout.continuousAt.eventually (gt_mem_nhds hval_out))] with η ha hb _
        exact ⟨ha, hb⟩
      · exact Eventually.of_forall fun _ h => (hr1 h).elim
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8] with η a1 a2 a3 a4 a5 a6 a7 a8
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  obtain ⟨η, hη_pos, hη_lt, hum_bd, hup_bd, hum_lt_up, hsin_lt, hsout_lt, hbase_sep⟩ := hev_η.exists
  let h0 := h0_of η
  let u := u_of η
  let c := c_of η
  -- Uniform bound on |c| and |h0|
  have hc_bd : |c| ≤ 6 * τ := by
    have h1 := affine_shift_bound hA_pos hN (u_minus := u_m η) (u_plus := u_p η)
    change |c| ≤ |u_p η| + lg.retA w * |u_m η| at h1
    nlinarith [abs_nonneg (u_m η)]
  have hh0_bd : |h0| < r_uh := by
    dsimp only [h0, h0_of]
    rw [abs_div, div_lt_iff₀ (abs_pos.mpr hB_ne)]
    have htri : |c - lg.retb w| ≤ |c| + |lg.retb w| := abs_sub c (lg.retb w)
    have hτb : τ < b_cap / 8 := hτ_lt.trans_le (min_le_right _ _)
    have hsum : |c| + |lg.retb w| < 2 * b_cap := by linarith
    have hB2 : r_uh * (|lg.retB lg.v| / 2) < r_uh * |lg.retB w| :=
      mul_lt_mul_of_pos_left hB_bd hr_uh_pos
    dsimp only [b_cap] at hsum
    linarith
  have hh0_lt_δ : |h0| < δ := by
    have : r_uh ≤ δ / 4 := min_le_right _ _
    linarith
  -- Strict monotonicity of u r and uniform bound |u r| < 2*τ < r_uh
  have hu_step (r : ℕ) : u (r + 1) - u r =
      lg.retA w ^ r * ((u_p η - u_m η) / geomSum (lg.retA w) N_lap) := by
    dsimp only [u, u_of]
    rw [affine_iter_step]
    have ht := (affine_iter_target hA_pos hN (u_minus := u_m η) (u_plus := u_p η)).2
    dsimp only [c_of]; rw [ht]
  have hu_strict : ∀ r < N_lap, u r < u (r + 1) := by
    intro r _
    have hs : 0 < u (r + 1) - u r := by
      rw [hu_step r]
      exact mul_pos (pow_pos hA_pos r) (div_pos (by linarith) (geomSum_pos hA_pos hN))
    linarith
  have hu_mono : ∀ a b, a ≤ b → b ≤ N_lap → u a ≤ u b := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact le_rfl
    | succ k ih =>
      by_cases hak : a = k + 1
      · subst hak; exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hu_strict k (by omega)).le
  have hu0_eq : u 0 = u_m η := rfl
  have huN_eq : u N_lap = u_p η := by
    dsimp only [u, u_of, c_of]
    exact (affine_iter_target hA_pos hN (u_minus := u_m η) (u_plus := u_p η)).1
  have hu_bd (r : ℕ) (hr : r ≤ N_lap) : |u r| < r_uh := by
    have hlo : u_m η ≤ u r := hu0_eq ▸ hu_mono 0 r (Nat.zero_le _) hr
    have hhi : u r ≤ u_p η := huN_eq ▸ hu_mono r N_lap hr le_rfl
    have h1 := abs_lt.mp hum_bd
    have h2 := abs_lt.mp hup_bd
    have hτu : τ < r_uh / 4 := hτ_lt.trans_le (min_le_left _ _)
    rw [abs_lt]; constructor <;> linarith
  -- Exact return equation
  have hreturn (r : ℕ) (_ : r < N_lap) : lg.trace w h0 (u r) lg.K = u (r + 1) := by
    rw [lg.trace_K_affine hwadm (u r) h0]
    have hc_eq : lg.retb w + lg.retB w * h0 = c := by
      dsimp only [h0, h0_of, c]; field_simp [hB_ne]; ring
    rw [add_assoc, hc_eq]
    exact (Function.iterate_succ_apply' (fun z => lg.retA w * z + c) r (u_m η)).symm
  -- Apply hr0 for every (r < N_lap, j < K)
  have hball_rj (r : ℕ) (hr : r < N_lap) :
      ∀ j : Fin lg.K, |lg.trace w h0 (u r) j.val| < δ1 ∧
        |lg.ftime w h0 (u r) j.val - lg.L (lg.idx j.val)| < δ1 := by
    have hdist : dist (w, h0, u r) (lg.v, 0, 0) < r0 := by
      rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
      refine ⟨hw_dist0.trans (by linarith), ?_, ?_⟩
      · rw [Real.dist_eq, sub_zero]; exact (hh0_bd.trans_le (min_le_left _ _)).trans (by linarith only [hr0_pos])
      · rw [Real.dist_eq, sub_zero]; exact ((hu_bd r hr.le).trans_le (min_le_left _ _)).trans (by linarith only [hr0_pos])
    exact hr0 hdist
  -- First and last flight adjustments (virtual start u 0 = u_m η, virtual end u N_lap = u_p η)
  let t_first := lg.ftime w h0 (u 0) 0 - σ_in * η
  let t_last := lg.ftime w h0 (u (N_lap - 1)) (lg.K - 1) - σ_out * η
  have hL_p0 : 4 * δ1 ≤ lg.L p0 := by
    have hle : Finset.univ.inf' Finset.univ_nonempty lg.L ≤ lg.L p0 := Finset.inf'_le lg.L (Finset.mem_univ p0)
    have : δ1 ≤ Finset.univ.inf' Finset.univ_nonempty lg.L / 4 := min_le_right _ _
    linarith
  have hL_pK : 4 * δ1 ≤ lg.L pK := by
    have hle : Finset.univ.inf' Finset.univ_nonempty lg.L ≤ lg.L pK := Finset.inf'_le lg.L (Finset.mem_univ pK)
    have : δ1 ≤ Finset.univ.inf' Finset.univ_nonempty lg.L / 4 := min_le_right _ _
    linarith
  have hf0_bd : |lg.ftime w h0 (u 0) 0 - lg.L p0| < δ1 := by
    have h := (hball_rj 0 (by omega) p0).2
    have hi0 : lg.idx 0 = p0 := Fin.ext (Nat.zero_mod _)
    simpa [p0, hi0] using h
  have hfK_bd : |lg.ftime w h0 (u (N_lap - 1)) (lg.K - 1) - lg.L pK| < δ1 := by
    have h := (hball_rj (N_lap - 1) (by omega) pK).2
    have hiK : lg.idx (lg.K - 1) = pK := Fin.ext (Nat.mod_eq_of_lt (by omega))
    simpa [pK, hiK] using h
  have ht_first_pos : 0 < t_first := by
    have := (abs_lt.mp hf0_bd).1; dsimp only [t_first]; linarith
  have ht_last_pos : 0 < t_last := by
    have := (abs_lt.mp hfK_bd).1; dsimp only [t_last]; linarith
  have hsin_pos : 0 < σ_in * η := mul_pos hσ_in hη_pos
  have hsout_pos : 0 < σ_out * η := mul_pos hσ_out hη_pos
  have ht_first_close : |t_first - lg.L p0| < δ := by
    have := abs_lt.mp hf0_bd
    have h1 : δ1 ≤ δ / 4 := min_le_left _ _
    dsimp only [t_first]; rw [abs_lt]; constructor <;> linarith
  have ht_last_close : |t_last - lg.L pK| < δ := by
    have := abs_lt.mp hfK_bd
    have h1 : δ1 ≤ δ / 4 := min_le_left _ _
    dsimp only [t_last]; rw [abs_lt]; constructor <;> linarith
  -- Virtual endpoint identities: C_in = hitPt 0 0 + (σ_in * η) • w p0, C_out = hitPt (N-1) K - (σ_out * η) • w pK
  have hC_in_eq : lg.V p0 - τ • left2 (lg.φ p0) - η • dir2 (lg.φ p0) =
      lg.hitPt w h0 (u 0) 0 + (σ_in * η) • w p0 := by
    have hsh : lg.shiftAt h0 0 = 0 := by unfold shiftAt; rw [ite_eq_right (by rw [Nat.zero_mod]; omega)]
    have hi0 : lg.idx 0 = p0 := Fin.ext (Nat.zero_mod _)
    unfold hitPt trace; dsimp only
    rw [hi0, hsh, zero_smul, add_zero, hu0_eq, hw0]
    have hv_dec := (lg.hv_planar p0).decomp (lg.φ p0)
    have h1 : (σ_in * η) * inner ℝ (dir2 (m := m) (lg.φ p0)) (lg.v p0) = -η := by
      dsimp only [σ_in]; field_simp [hN0_v0.ne]
    have h2 : (σ_in * η) * inner ℝ (left2 (m := m) (lg.φ p0)) (lg.v p0) = -(α_in * η) := by
      dsimp only [σ_in, α_in]; field_simp [hN0_v0.ne]
    conv_rhs => rw [hv_dec, smul_add, smul_smul, smul_smul, h1, h2]
    dsimp only [u_m]
    module
  have hC_out_eq : lg.V p0 + τ • left2 (lg.φ p0) - η • dir2 (lg.φ p0) =
      lg.hitPt w h0 (u (N_lap - 1)) lg.K - (σ_out * η) • w pK := by
    have hsh : lg.shiftAt h0 lg.K = 0 := by unfold shiftAt; rw [ite_eq_right (by rw [Nat.mod_self]; omega)]
    have hiK : lg.idx lg.K = p0 := Fin.ext (Nat.mod_self _)
    have htr : lg.trace w h0 (u (N_lap - 1)) lg.K = u_p η := by
      rw [hreturn (N_lap - 1) (by omega), show N_lap - 1 + 1 = N_lap by omega, huN_eq]
    unfold hitPt; dsimp only
    rw [hiK, hsh, zero_smul, add_zero, htr, hwK]
    have hv_dec := (lg.hv_planar pK).decomp (lg.φ p0)
    have h1 : (σ_out * η) * inner ℝ (dir2 (m := m) (lg.φ p0)) (lg.v pK) = η := by
      dsimp only [σ_out]; field_simp [hN0_vK.ne']
    have h2 : (σ_out * η) * inner ℝ (left2 (m := m) (lg.φ p0)) (lg.v pK) = α_out * η := by
      dsimp only [σ_out, α_out]; field_simp [hN0_vK.ne']
    conv_rhs => rw [hv_dec, smul_add, smul_smul, smul_smul, h1, h2]
    dsimp only [u_p]
    module
  have hflight_first : lg.hitPt w h0 (u 0) 1 -
      (lg.V p0 - τ • left2 (lg.φ p0) - η • dir2 (lg.φ p0)) = t_first • w p0 := by
    have hstep := lg.hitPt_step hwadm h0 (u 0) 0
    have hi0 : lg.idx 0 = p0 := Fin.ext (Nat.zero_mod _)
    rw [hi0] at hstep
    rw [hC_in_eq, ← hstep]
    dsimp only [t_first]
    module
  have hflight_last : (lg.V p0 + τ • left2 (lg.φ p0) - η • dir2 (lg.φ p0)) -
      lg.hitPt w h0 (u (N_lap - 1)) (lg.K - 1) = t_last • w pK := by
    have hstep := lg.hitPt_step hwadm h0 (u (N_lap - 1)) (lg.K - 1)
    have hK1 : lg.K - 1 + 1 = lg.K := by omega
    have hiK : lg.idx (lg.K - 1) = pK := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hK1, hiK] at hstep
    rw [hC_out_eq, ← hstep]
    dsimp only [t_last]
    module
  -- Injectivity on each wall j < K
  have hinj_wall : ∀ j < lg.K, ∀ r1 < N_lap, ∀ r2 < N_lap, r1 ≠ r2 →
      lg.hitPt w h0 (u r1) j ≠ lg.hitPt w h0 (u r2) j := by
    intro j hj r1 hr1' r2 hr2' hne heq
    unfold hitPt at heq; dsimp only at heq
    have htr_eq : lg.trace w h0 (u r1) j = lg.trace w h0 (u r2) j := by
      have h1 := add_left_cancel heq
      have h2 := congrArg (inner ℝ (left2 (m := m) (lg.φ (lg.idx j)))) h1
      simpa only [inner_smul_right, left2_norm_sq, mul_one] using h2
    obtain ⟨Bj, hBj⟩ := lg.trace_affine hwadm j hj.le
    rw [hBj (u r1) h0, hBj (u r2) h0] at htr_eq
    have hcum_ne : lg.cumSlope w j ≠ 0 := by
      unfold cumSlope
      exact Finset.prod_ne_zero_iff.mpr fun k _ => (lg.slopeAt_neg hwadm k).ne
    have hur : u r1 = u r2 := mul_left_cancel₀ hcum_ne (by linarith)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : u r1 < u r2 := lt_of_lt_of_le (hu_strict r1 (by omega))
        (hu_mono (r1 + 1) r2 (by omega) hr2'.le)
      linarith
    · have : u r2 < u r1 := lt_of_lt_of_le (hu_strict r2 (by omega))
        (hu_mono (r2 + 1) r1 (by omega) hr1'.le)
      linarith
  -- Distance bounds
  have hnorm_d (φ : ℝ) : ‖dir2 (m := m) φ‖ = 1 := by
    have hsq : ‖dir2 (m := m) φ‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, dir2_norm_sq]
    nlinarith only [hsq, norm_nonneg (dir2 (m := m) φ)]
  have hnorm_l (φ : ℝ) : ‖left2 (m := m) φ‖ = 1 := by
    have hsq : ‖left2 (m := m) φ‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, left2_norm_sq]
    nlinarith only [hsq, norm_nonneg (left2 (m := m) φ)]
  have hτ_δ4 : τ < δ / 4 := by
    have h1 : τ < r_uh / 4 := hτ_lt.trans_le (min_le_left _ _)
    have h2 : r_uh ≤ δ / 4 := min_le_right _ _
    linarith only [h1, h2, hδ]
  have hCin_close : ‖(lg.V p0 - τ • left2 (lg.φ p0) - η • dir2 (lg.φ p0)) - lg.V p0‖ < δ := by
    rw [show lg.V p0 - τ • left2 (lg.φ p0) - η • dir2 (lg.φ p0) - lg.V p0 =
      (-τ) • left2 (lg.φ p0) + (-η) • dir2 (lg.φ p0) by module]
    calc ‖(-τ) • left2 (lg.φ p0) + (-η) • dir2 (lg.φ p0)‖
        ≤ ‖(-τ) • left2 (lg.φ p0)‖ + ‖(-η) • dir2 (lg.φ p0)‖ := norm_add_le _ _
      _ = |(-τ)| * 1 + |(-η)| * 1 := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hnorm_l, hnorm_d]
      _ = τ + η := by rw [abs_neg, abs_neg, abs_of_pos hτ_pos, abs_of_pos hη_pos]; ring
      _ < δ := by linarith only [hτ_δ4, hη_lt, hδ]
  have hCout_close : ‖(lg.V p0 + τ • left2 (lg.φ p0) - η • dir2 (lg.φ p0)) - lg.V p0‖ < δ := by
    rw [show lg.V p0 + τ • left2 (lg.φ p0) - η • dir2 (lg.φ p0) - lg.V p0 =
      τ • left2 (lg.φ p0) + (-η) • dir2 (lg.φ p0) by module]
    calc ‖τ • left2 (lg.φ p0) + (-η) • dir2 (lg.φ p0)‖
        ≤ ‖τ • left2 (lg.φ p0)‖ + ‖(-η) • dir2 (lg.φ p0)‖ := norm_add_le _ _
      _ = |τ| * 1 + |(-η)| * 1 := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hnorm_l, hnorm_d]
      _ = τ + η := by rw [abs_neg, abs_of_pos hτ_pos, abs_of_pos hη_pos]; ring
      _ < δ := by linarith only [hτ_δ4, hη_lt, hδ]
  have hhit_close (r : ℕ) (hr : r < N_lap) (j : ℕ) (hj : j < lg.K) :
      ‖lg.hitPt w h0 (u r) j - lg.V (lg.idx j)‖ < δ := by
    unfold hitPt; dsimp only
    rw [show lg.V (lg.idx j) + lg.shiftAt h0 j • dir2 (lg.φ (lg.idx j)) +
        lg.trace w h0 (u r) j • left2 (lg.φ (lg.idx j)) - lg.V (lg.idx j) =
        lg.shiftAt h0 j • dir2 (lg.φ (lg.idx j)) + lg.trace w h0 (u r) j • left2 (lg.φ (lg.idx j)) by module]
    have hsh_le : |lg.shiftAt h0 j| ≤ |h0| := by
      unfold shiftAt; split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg h0
    have htr_lt : |lg.trace w h0 (u r) j| < δ1 := (hball_rj r hr ⟨j, hj⟩).1
    have hδ1_le : δ1 ≤ δ / 4 := min_le_left _ _
    have hh0_le : |h0| < δ / 4 := hh0_bd.trans_le (min_le_right _ _)
    calc ‖lg.shiftAt h0 j • dir2 (lg.φ (lg.idx j)) + lg.trace w h0 (u r) j • left2 (lg.φ (lg.idx j))‖
        ≤ ‖lg.shiftAt h0 j • dir2 (lg.φ (lg.idx j))‖ + ‖lg.trace w h0 (u r) j • left2 (lg.φ (lg.idx j))‖ :=
          norm_add_le _ _
      _ = |lg.shiftAt h0 j| * 1 + |lg.trace w h0 (u r) j| * 1 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hnorm_d, hnorm_l]
      _ < δ := by linarith only [hsh_le, htr_lt, hδ1_le, hh0_le, hδ]
  refine ⟨η, h0, t_first, t_last, u, hη_pos, by linarith only [hη_lt, hδ], hh0_lt_δ, hu_strict, hreturn,
    ht_first_pos, ht_last_pos, hflight_first, hflight_last, ?_, ?_,
    ht_first_close, ht_last_close, hinj_wall, hCin_close, hCout_close, hhit_close, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr j hj
    have h := (hball_rj r hr ⟨j, hj⟩).2
    have hL_ge : 4 * δ1 ≤ lg.L (lg.idx j) := by
      have h1 := Finset.inf'_le lg.L (Finset.mem_univ (lg.idx j))
      have h2 : δ1 ≤ Finset.univ.inf' Finset.univ_nonempty lg.L / 4 := min_le_right _ _
      linarith only [h1, h2]
    linarith only [(abs_lt.mp h).1, hL_ge, hδ1]
  · intro r hr j hj
    have h := (hball_rj r hr ⟨j, hj⟩).2
    have h1 : δ1 ≤ δ / 4 := min_le_left _ _
    linarith only [h, h1, hδ]
  · rw [show lg.V p0 - τ • left2 (lg.φ p0) - η • dir2 (lg.φ p0) - lg.V p0 =
      (-τ) • left2 (lg.φ p0) + (-η) • dir2 (lg.φ p0) by module,
      inner_add_right, inner_smul_right, inner_smul_right, dir2_left2, sub_self, sin_zero, dir2_norm_sq]
    linarith only [hη_pos]
  · rw [show lg.V p0 + τ • left2 (lg.φ p0) - η • dir2 (lg.φ p0) - lg.V p0 =
      τ • left2 (lg.φ p0) + (-η) • dir2 (lg.φ p0) by module,
      inner_add_right, inner_smul_right, inner_smul_right, dir2_left2, sub_self, sin_zero, dir2_norm_sq]
    linarith only [hη_pos]
  · rw [show (lg.V p0 + τ • left2 (lg.φ p0) - η • dir2 (lg.φ p0)) -
      (lg.V p0 - τ • left2 (lg.φ p0) - η • dir2 (lg.φ p0)) = (2 * τ) • left2 (lg.φ p0) by module,
      inner_smul_right]
    exact mul_neg_of_pos_of_neg (by linarith only [hτ_pos]) hNin
  · rw [show (lg.V p0 - τ • left2 (lg.φ p0) - η • dir2 (lg.φ p0)) -
      (lg.V p0 + τ • left2 (lg.φ p0) - η • dir2 (lg.φ p0)) = (-2 * τ) • left2 (lg.φ p0) by module,
      inner_smul_right]
    exact mul_neg_of_neg_of_pos (by linarith only [hτ_pos]) hNout
  · intro r hr1 hr2
    have hsh : lg.shiftAt h0 0 = 0 := by unfold shiftAt; rw [ite_eq_right (by rw [Nat.zero_mod]; omega)]
    have hi0 : lg.idx 0 = p0 := Fin.ext (Nat.zero_mod _)
    have hhit0 : lg.hitPt w h0 (u r) 0 = lg.V p0 + u r • left2 (lg.φ p0) := by
      unfold hitPt trace; dsimp only; rw [hi0, hsh, zero_smul, add_zero]
    rw [hhit0]
    have h1 : (lg.V p0 + u r • left2 (lg.φ p0)) -
        (lg.V p0 - τ • left2 (lg.φ p0) - η • dir2 (lg.φ p0)) =
        (u r + τ) • left2 (lg.φ p0) + η • dir2 (lg.φ p0) := by module
    have h2 : (lg.V p0 + u r • left2 (lg.φ p0)) -
        (lg.V p0 + τ • left2 (lg.φ p0) - η • dir2 (lg.φ p0)) =
        (u r - τ) • left2 (lg.φ p0) + η • dir2 (lg.φ p0) := by module
    rw [h1, h2]
    exact hbase_sep ⟨r, hr2⟩ hr1

/-- Exact total length bound at un-tilted velocities `w = lg.v`: for ANY `ε > 0` and `N_lap ≥ 1`,
    the total flight length of `N_lap` laps stays within `ε` of `N_lap * ∑ L l` for small `τ, η`! -/
theorem total_length_v_close (ε : ℝ) (hε : 0 < ε) (N_lap : ℕ) :
    ∃ τ_len > 0, ∀ (h0 : ℝ) (u : ℕ → ℝ) (η : ℝ),
      |h0| < τ_len → |η| < τ_len → (∀ r < N_lap, |u r| < τ_len) →
      |(∑ r ∈ Finset.range N_lap, ∑ j ∈ Finset.range lg.K, lg.ftime lg.v h0 (u r) j) -
        (N_lap : ℝ) * (∑ l : Fin lg.K, lg.L l)| < ε := by
  have hKpos : 0 < lg.K := by have := lg.hK4; omega
  let δ_each := ε / (2 * ((N_lap + 1 : ℕ) : ℝ) * (lg.K : ℝ))
  have hδ_each : 0 < δ_each := by positivity
  have hcont : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      ∀ j : Fin lg.K, |lg.ftime lg.v p.1 p.2 j.val - lg.L (lg.idx j.val)| < δ_each := by
    rw [eventually_all]
    intro j
    have hc : ContinuousAt (fun p : ℝ × ℝ => lg.ftime lg.v p.1 p.2 j.val) (0, 0) :=
      (lg.ftime_continuousAt j.val).comp (continuousAt_const.prodMk continuousAt_id)
    filter_upwards [hc.eventually (Metric.ball_mem_nhds _ hδ_each)] with p hp
    rwa [Real.dist_eq, lg.ftime_v_eq j.val] at hp
  rw [Metric.eventually_nhds_iff] at hcont
  obtain ⟨r_len, hr_len, hball⟩ := hcont
  refine ⟨r_len, hr_len, fun h0 u _ hh0 _ hu => ?_⟩
  have hsumL : ∑ j ∈ Finset.range lg.K, lg.L (lg.idx j) = ∑ l : Fin lg.K, lg.L l := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => lg.L (lg.idx j))]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : lg.idx l.val = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
    rw [this]
  have hstep : ∀ r ∈ Finset.range N_lap,
      |(∑ j ∈ Finset.range lg.K, lg.ftime lg.v h0 (u r) j) - ∑ l : Fin lg.K, lg.L l| ≤
        (lg.K : ℝ) * δ_each := by
    intro r hr
    rw [← hsumL, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range lg.K, (lg.ftime lg.v h0 (u r) j - lg.L (lg.idx j))|
        ≤ ∑ j ∈ Finset.range lg.K, |lg.ftime lg.v h0 (u r) j - lg.L (lg.idx j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range lg.K, δ_each := by
          apply Finset.sum_le_sum
          intro j hj
          have hp : dist (h0, u r) (0, 0) < r_len := by
            rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
            exact ⟨hh0, hu r (Finset.mem_range.mp hr)⟩
          exact (hball hp ⟨j, Finset.mem_range.mp hj⟩).le
      _ = (lg.K : ℝ) * δ_each := by simp [Finset.sum_const, nsmul_eq_mul]
  have htot : (∑ r ∈ Finset.range N_lap, ∑ j ∈ Finset.range lg.K, lg.ftime lg.v h0 (u r) j) -
      (N_lap : ℝ) * (∑ l : Fin lg.K, lg.L l) =
      ∑ r ∈ Finset.range N_lap,
        ((∑ j ∈ Finset.range lg.K, lg.ftime lg.v h0 (u r) j) - ∑ l : Fin lg.K, lg.L l) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [htot]
  calc |∑ r ∈ Finset.range N_lap,
          ((∑ j ∈ Finset.range lg.K, lg.ftime lg.v h0 (u r) j) - ∑ l : Fin lg.K, lg.L l)|
      ≤ ∑ r ∈ Finset.range N_lap,
          |(∑ j ∈ Finset.range lg.K, lg.ftime lg.v h0 (u r) j) - ∑ l : Fin lg.K, lg.L l| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range N_lap, ((lg.K : ℝ) * δ_each) := Finset.sum_le_sum hstep
    _ = (N_lap : ℝ) * ((lg.K : ℝ) * δ_each) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ < ε := by
        dsimp only [δ_each]
        have hN1 : (0 : ℝ) < (N_lap + 1 : ℕ) := by positivity
        have hKR : (0 : ℝ) < (lg.K : ℝ) := by exact_mod_cast hKpos
        have hlt : (N_lap : ℝ) < ((N_lap + 1 : ℕ) : ℝ) := by push_cast; linarith
        have heq : (N_lap : ℝ) * ((lg.K : ℝ) * (ε / (2 * ((N_lap + 1 : ℕ) : ℝ) * (lg.K : ℝ)))) =
            ((N_lap : ℝ) / (2 * ((N_lap + 1 : ℕ) : ℝ))) * ε := by
          field_simp [hN1.ne', hKR.ne']
        rw [heq]
        have hfrac : (N_lap : ℝ) / (2 * ((N_lap + 1 : ℕ) : ℝ)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        nlinarith

end LapGeom

end LapSystem

end MinkowskiBilliard.V3

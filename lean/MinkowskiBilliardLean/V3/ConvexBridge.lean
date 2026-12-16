module

public import MinkowskiBilliardLean.V3.BendBlock
public import MinkowskiBilliardLean.V3.SmoothGlue
public import MinkowskiBilliardLean.V3.MarkedMotion
public import MinkowskiBilliardLean.V3.ConvexSequence
public import MinkowskiBilliardLean.SmoothAssembly

/-! Bridge lemmas for Theorem 1:
    1. `build_convex_family`: passes from `Labels + IsCycleOn + Realized + glue_walls +
       supported_wall_contacts + constant action` directly to `Admits F` in all dimensions `d ≥ 2`.
    2. `rot90` and `refl_rot90`: exact planar 90-degree rotation transport under any flat planar reflection.
    3. `ker_innerSL_finrank` and `ker_switch_finrank`: exact subspace dimensions `m` and `m - 1`.
    4. `outside_isOpen`: openness of `Caps.Outside r u` (for small perturbations of guard axes).
    5. `cone_domination_in` / `cone_domination_out`: robust base-wall separation under perturbed entry/exit normals. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3

open Real Circular Caps Assembly

/-! ### 1. Universal Convex Assembly Bridge (`d = m + 1 ≥ 2`) -/

section Bridge

variable {m : ℕ}

theorem build_convex_family
    {I W : Type} [Fintype I] [Nonempty I] [Fintype W]
    {F : Gauge (m + 1)} (hF : SmoothNorm F)
    {σ : Equiv.Perm I} (hcyc : σ.IsCycleOn (↑(Finset.univ : Finset I)))
    {label : I × K m → Circular.J m} (hlab : Labels σ label)
    {w : I → U m → E m} {v : I → E m} (hw : ∀ i, Circular.Realized F (w i) (v i))
    {Q : I → Circular.Param m → E m} {B : I → Submodule ℝ (E m)}
    {wallOf : I → W} {G : W → E m → ℝ}
    (hW_sm : ∀ wall, ContDiff ℝ ∞ (G wall))
    (hW_conv : ∀ wall, ConvexOn ℝ univ (G wall))
    (hW_0 : ∀ wall, G wall 0 < 0)
    (hW_sep : ∀ wall i, wallOf i ≠ wall → G wall (Q i 0) < 0)
    (hQ_inj : Injective (fun i => Q i 0))
    (hwall_diff : ∀ i, wallOf (σ i) ≠ wallOf i)
    (hW_z : ∀ i, G (wallOf i) (Q i 0) = 0)
    (hW_le : ∀ i j, fderiv ℝ (G (wallOf i)) (Q i 0) (Q j 0 - Q i 0) ≤ 0)
    (hW_lt : ∀ i j, wallOf j ≠ wallOf i → fderiv ℝ (G (wallOf i)) (Q i 0) (Q j 0 - Q i 0) < 0)
    (hW_along : ∀ᶠ x in 𝓝 (0 : Circular.Param m), ∀ i,
      ContDiffAt ℝ ∞ (Q i) x ∧
      ∀ z : B i, G (wallOf i) (Q i x + z.val) = 0 ∧
        ∃ c : ℝ, pull label (form ∘ w) (σ.symm i) x - pull label (form ∘ w) i x =
          c • fderiv ℝ (G (wallOf i)) (Q i x + z.val))
    (hdim : (∑ i, Module.finrank ℝ (B i)) + Fintype.card (Circular.J m) = Fintype.card I * m)
    (hcenter : ∀ i, ∃ t : ℝ, 0 < t ∧ Q (σ i) 0 - Q i 0 = t • v i)
    (hconst : ∃ C, ∀ᶠ x in 𝓝 (0 : Circular.Param m),
      action σ (fun i => pull label (form ∘ w) i x) (fun i => Q i x) = C) :
    Admits F := by
  obtain ⟨Ω, hT, hConv, hnear⟩ :=
    glue_walls (fun i => Q i 0) wallOf G hW_sm hW_conv hW_0 hW_sep
  have hdef (i : I) : Defining Ω (Q i 0) (G (wallOf i)) := by
    refine ⟨hW_z i, ?_, ?_⟩
    · intro hzero
      have hneg := hW_lt i (σ i) (hwall_diff i)
      rw [hzero, zero_apply] at hneg
      exact lt_irrefl _ hneg
    · filter_upwards [hnear i] with x hx
      exact ⟨(hW_sm (wallOf i)).contDiffAt, hx⟩
  have hcontact : ContactData σ (fun i => Q i 0) (fun i => G (wallOf i)) :=
    supported_wall_contacts hQ_inj hwall_diff hW_sm hW_z hW_le hW_lt
  have hon : OnWalls σ (pull label (form ∘ w)) Q B (fun i => G (wallOf i)) :=
    ⟨hcontact, hW_along⟩
  choose n hn hi hr using hw
  have hconstr : Construction σ label (pull label (form ∘ w)) (columns label (form ∘ w))
      (directions label n) Q B (fun i => G (wallOf i)) := by
    refine ⟨hlab, hcyc, immersed_system label hi, hon, by simp [Circular.J, K, mul_comm],
      by simpa only [K, Fintype.card_fin] using hdim, ?_, hconst⟩
    intro i
    simpa only [directions, comp_apply, map_zero, hn] using hcenter i
  obtain ⟨X, Wvel, hm, hdet, hX0, _⟩ := hconstr.markedMotion hF (active_retains label hr)
  have hdefX (i : I) : Defining Ω (X i 0) (G (wallOf i)) := by rw [hX0 i]; exact hdef i
  have hstab := hm.contact.convex_stable hT.2.2.1 hConv hdefX
  have hcard : Module.finrank ℝ (Circular.Param m) = 2 * ((m + 1) - 1) := by
    rw [Module.finrank_pi ℝ]
    simp [Circular.J, K, mul_comm]
  have hfam := hm.family hF (by omega) hcard hcyc hdet hT.2.2.1 hdefX hstab
  exact ⟨Ω, ⟨hT, hConv⟩, Fintype.card I, hfam⟩

end Bridge

/-! ### 2. Planar 90-Degree Rotation and Flat Reflection Transport -/

section PlanarRot

variable {m : ℕ} [NeZero m]

/-- 90-degree counterclockwise rotation in the `(e0, e1)` plane (zero on `(e0, e1)⊥`). -/
def rot90 (v : E m) : E m :=
  (-inner ℝ (e1 (m := m)) v) • e0 + inner ℝ (e0 (m := m)) v • e1

theorem rot90_planar (v : E m) : IsPlanar (rot90 v) :=
  (IsPlanar.of_e0.smul _).add (IsPlanar.of_e1.smul _)

theorem rot90_dir2 (α : ℝ) : rot90 (dir2 (m := m) α) = left2 α := by
  unfold rot90 dir2 left2
  rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, e0_e0, e1_e1, e0_e1, e1_e0]
  simp

theorem rot90_left2 (α : ℝ) : rot90 (left2 (m := m) α) = -dir2 α := by
  unfold rot90 dir2 left2
  rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, e0_e0, e1_e1, e0_e1, e1_e0]
  simp; module

theorem inner_rot90_self (v : E m) :
    inner ℝ v (rot90 v) = 0 := by
  unfold rot90
  rw [inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_comm v e0, real_inner_comm v e1]
  ring

theorem rot90_norm_sq {v : E m} (hv : IsPlanar v) :
    inner ℝ (rot90 v) (rot90 v) = inner ℝ v v := by
  conv_rhs => rw [hv]
  unfold rot90
  rw [inner_add_left, inner_add_right, inner_add_right,
      inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      e0_e0, e1_e1, e0_e1, e1_e0]
  ring

theorem inner_rot90_eq {a b : E m} (ha : IsPlanar a) (hb : IsPlanar b) :
    inner ℝ (rot90 a) b = -inner ℝ a (rot90 b) := by
  conv_lhs => rw [hb]
  conv_rhs => rw [ha]
  unfold rot90
  rw [inner_add_left, inner_add_right, inner_add_right,
      inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      e0_e0, e1_e1, e0_e1, e1_e0]
  ring

/-- Universal planar reflection action: for ANY two distinct unit planar vectors `a ≠ b`,
    `refl a b (rot90 a) = -rot90 b`, and `refl a b` fixes every vector orthogonal to `(e0, e1)`. -/
theorem refl_rot90 {a b : E m} (ha : IsPlanar a) (hb : IsPlanar b)
    (ha1 : inner ℝ a a = 1) (hb1 : inner ℝ b b = 1) (hne : a ≠ b) :
    refl a b (rot90 a) = -rot90 b := by
  have h1 : IsPlanar (refl a b (rot90 a)) := by
    unfold refl
    exact (rot90_planar a).sub ((hb.sub ha).smul _)
  have h2 : IsPlanar (-rot90 b) := (rot90_planar b).smul (-1) |> fun h => by simpa using h
  have hnorm : ‖b - a‖ ^ 2 = 2 - 2 * inner ℝ a b := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        ha1, hb1, real_inner_comm b a]; ring
  have hnz : 2 - 2 * inner ℝ a b ≠ 0 := by
    rw [← hnorm]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))
  -- Expand coordinates of both sides in (e0, e1)
  have hca : inner ℝ e0 a ^ 2 + inner ℝ e1 a ^ 2 = 1 := by
    have := ha1; conv_lhs at this => rw [ha]
    rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        e0_e0, e1_e1, e0_e1, e1_e0] at this
    linarith
  have hcb : inner ℝ e0 b ^ 2 + inner ℝ e1 b ^ 2 = 1 := by
    have := hb1; conv_lhs at this => rw [hb]
    rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        e0_e0, e1_e1, e0_e1, e1_e0] at this
    linarith
  have hab : inner ℝ a b = inner ℝ e0 a * inner ℝ e0 b + inner ℝ e1 a * inner ℝ e1 b := by
    conv_lhs => rw [ha, hb]
    rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        e0_e0, e1_e1, e0_e1, e1_e0]; ring
  have hin : inner ℝ (b - a) (rot90 a) =
      inner ℝ e1 b * inner ℝ e0 a - inner ℝ e0 b * inner ℝ e1 a := by
    rw [inner_sub_left, inner_rot90_self a, sub_zero]
    conv_lhs => rw [hb]
    unfold rot90
    rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        e0_e0, e1_e1, e0_e1, e1_e0]; ring
  apply IsPlanar.eq_of_inner h1 h2 0
  · have hd0 : dir2 (m := m) 0 = e0 := by simp [dir2]
    rw [hd0]
    unfold refl
    rw [inner_sub_right, inner_smul_right, inner_sub_right, inner_neg_right, hnorm, hin]
    have hre0 (v : E m) : inner ℝ e0 (rot90 v) = -inner ℝ e1 v := by
      unfold rot90; rw [inner_add_right, inner_smul_right, inner_smul_right, e0_e0, e0_e1]; ring
    rw [hab] at hnz
    rw [hre0 a, hre0 b, hab]
    rw [sub_eq_iff_eq_add, neg_neg]
    have hEq : -(inner ℝ e1 a) - (inner ℝ e1 b) =
        2 * (inner ℝ e1 b * inner ℝ e0 a - inner ℝ e0 b * inner ℝ e1 a) /
          (2 - 2 * (inner ℝ e0 a * inner ℝ e0 b + inner ℝ e1 a * inner ℝ e1 b)) *
          (inner ℝ e0 b - inner ℝ e0 a) := by
      rw [div_mul_eq_mul_div, eq_div_iff hnz]
      linear_combination 2 * inner ℝ e1 b * hca + 2 * inner ℝ e1 a * hcb
    linarith
  · have hl0 : left2 (m := m) 0 = e1 := by simp [left2]
    rw [hl0]
    unfold refl
    rw [inner_sub_right, inner_smul_right, inner_sub_right, inner_neg_right, hnorm, hin]
    have hre1 (v : E m) : inner ℝ e1 (rot90 v) = inner ℝ e0 v := by
      unfold rot90; rw [inner_add_right, inner_smul_right, inner_smul_right, e1_e0, e1_e1]; ring
    rw [hab] at hnz
    rw [hre1 a, hre1 b, hab]
    rw [sub_eq_iff_eq_add]
    have hEq : inner ℝ e0 a + inner ℝ e0 b =
        2 * (inner ℝ e1 b * inner ℝ e0 a - inner ℝ e0 b * inner ℝ e1 a) /
          (2 - 2 * (inner ℝ e0 a * inner ℝ e0 b + inner ℝ e1 a * inner ℝ e1 b)) *
          (inner ℝ e1 b - inner ℝ e1 a) := by
      rw [div_mul_eq_mul_div, eq_div_iff hnz]
      linear_combination -2 * inner ℝ e0 b * hca - 2 * inner ℝ e0 a * hcb
    linarith

theorem refl_fix_orth_planar {a b w : E m} (ha : IsPlanar a) (hb : IsPlanar b)
    (hw0 : inner ℝ (e0 (m := m)) w = 0) (hw1 : inner ℝ (e1 (m := m)) w = 0) :
    refl a b w = w := by
  have hwa : inner ℝ a w = 0 := by
    conv_lhs => rw [ha]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hw0, hw1]; ring
  have hwb : inner ℝ b w = 0 := by
    conv_lhs => rw [hb]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hw0, hw1]; ring
  unfold refl
  rw [inner_sub_left, hwb, hwa, sub_self, mul_zero, zero_div, zero_smul, sub_zero]

end PlanarRot

/-! ### 3. Subspace Finranks for Flat Walls (`m`) and Switch Walls (`m - 1`) -/

section SubspaceDim

variable {m : ℕ}

theorem ker_innerSL_finrank {n : E m} (hn : n ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (innerSL ℝ n).toLinearMap) = m := by
  have hsurj : Function.Surjective (innerSL ℝ n).toLinearMap := by
    intro r
    have hnn : inner ℝ n n ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
    refine ⟨(r / inner ℝ n n) • n, ?_⟩
    simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_smul_right,
      div_mul_cancel₀ r hnn]
  have hrange : LinearMap.range (innerSL ℝ n).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrt := LinearMap.finrank_range_add_finrank_ker (innerSL ℝ n).toLinearMap
  rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrt
  omega

theorem ker_switch_finrank {e w : E m} (hee : inner ℝ e e = 1) (hww : inner ℝ w w = 1)
    (hew : inner ℝ e w = 0) :
    Module.finrank ℝ ((LinearMap.ker (innerSL ℝ e).toLinearMap ⊓
      LinearMap.ker (innerSL ℝ w).toLinearMap : Submodule ℝ (E m))) = m - 1 := by
  let L : E m →ₗ[ℝ] (ℝ × ℝ) := (innerSL ℝ e).toLinearMap.prod (innerSL ℝ w).toLinearMap
  have hker : LinearMap.ker L =
      LinearMap.ker (innerSL ℝ e).toLinearMap ⊓ LinearMap.ker (innerSL ℝ w).toLinearMap :=
    LinearMap.ker_prod _ _
  have hsurj : Function.Surjective L := by
    intro ⟨a, b⟩
    refine ⟨a • e + b • w, ?_⟩
    have hwe : inner ℝ w e = 0 := by rw [real_inner_comm, hew]
    apply Prod.ext
    · change inner ℝ e (a • e + b • w) = a
      rw [inner_add_right, inner_smul_right, inner_smul_right, hee, hew]; ring
    · change inner ℝ w (a • e + b • w) = b
      rw [inner_add_right, inner_smul_right, inner_smul_right, hww, hwe]; ring
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrt := LinearMap.finrank_range_add_finrank_ker L
  have hprod : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  rw [hrange, finrank_top, hprod, finrank_euclideanSpace_fin, hker] at hrt
  omega

end SubspaceDim

/-! ### 4. Openness of `Outside r axes` -/

section OutsideOpen

variable {m : ℕ} {I : Type} [Fintype I]

theorem outside_eventually {r : ℝ} {u : I → E m} {x : E m} (h : Outside r u x) :
    ∀ᶠ y in 𝓝 x, Outside r u y := by
  unfold Outside at h ⊢
  rw [eventually_all]
  intro i
  have hlt : r * |Shear.height (u i) x| < ‖Shear.base (u i) x‖ := lt_of_not_ge (h i)
  have hc1 : Continuous (fun y : E m => r * |Shear.height (u i) y|) :=
    continuous_const.mul ((Shear.height (u i)).continuous.abs)
  have hc2 : Continuous (fun y : E m => ‖Shear.base (u i) y‖) :=
    (Shear.base (u i)).continuous.norm
  have hsub : Continuous (fun y : E m => ‖Shear.base (u i) y‖ - r * |Shear.height (u i) y|) :=
    hc2.sub hc1
  filter_upwards [hsub.continuousAt.eventually (lt_mem_nhds (sub_pos.mpr hlt))] with y hy
  exact not_le.mpr (sub_pos.mp hy)

end OutsideOpen

/-! ### 5. Cone-Domination Helpers for Entry and Exit Base-Wall Separation -/

section ConeDomination

variable {m : ℕ} [NeZero m]

/-- Worst-case normal dominating every `N'` in a small ball around `N_in` on the half-plane
    `{(u + τ) • left2 φ + η • dir2 φ : η > 0}`. -/
def worstInNormal (φ : ℝ) (N_in : E m) : E m :=
  (inner ℝ N_in (left2 (m := m) φ) / 2) • left2 φ + (‖N_in‖ + 1) • dir2 φ

def worstOutNormal (φ : ℝ) (N_out : E m) : E m :=
  (inner ℝ N_out (left2 (m := m) φ) / 2) • left2 φ + (‖N_out‖ + 1) • dir2 φ

theorem worstInNormal_inner_left2 (φ : ℝ) (N_in : E m) :
    inner ℝ (worstInNormal φ N_in) (left2 (m := m) φ) = inner ℝ N_in (left2 (m := m) φ) / 2 := by
  unfold worstInNormal
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      left2_norm_sq, dir2_left2, sub_self, sin_zero]
  ring

theorem worstOutNormal_inner_left2 (φ : ℝ) (N_out : E m) :
    inner ℝ (worstOutNormal φ N_out) (left2 (m := m) φ) = inner ℝ N_out (left2 (m := m) φ) / 2 := by
  unfold worstOutNormal
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      left2_norm_sq, dir2_left2, sub_self, sin_zero]
  ring

theorem cone_domination_in {φ a η : ℝ} {N_in N' : E m}
    (hNin : inner ℝ N_in (left2 (m := m) φ) < 0)
    (hη : 0 < η)
    (hN' : ‖N' - N_in‖ < min (-inner ℝ N_in (left2 (m := m) φ) / 2) 1)
    (hworst : inner ℝ (worstInNormal φ N_in) (a • left2 φ + η • dir2 φ) < 0) :
    inner ℝ N' (a • left2 φ + η • dir2 φ) < 0 := by
  have hnorm_l : ‖left2 (m := m) φ‖ = 1 := by
    have hsq : ‖left2 (m := m) φ‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, left2_norm_sq]
    nlinarith [norm_nonneg (left2 (m := m) φ)]
  have hnorm_d : ‖dir2 (m := m) φ‖ = 1 := by
    have hsq : ‖dir2 (m := m) φ‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, dir2_norm_sq]
    nlinarith [norm_nonneg (dir2 (m := m) φ)]
  have hdl : inner ℝ (dir2 (m := m) φ) (left2 φ) = 0 := by rw [dir2_left2, sub_self, sin_zero]
  have hld : inner ℝ (left2 (m := m) φ) (dir2 φ) = 0 := by rw [real_inner_comm, hdl]
  have h1 : inner ℝ (worstInNormal φ N_in) (a • left2 φ + η • dir2 φ) =
      a * (inner ℝ N_in (left2 (m := m) φ) / 2) + η * (‖N_in‖ + 1) := by
    unfold worstInNormal
    rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        left2_norm_sq, dir2_norm_sq, hdl, hld]
    ring
  rw [h1] at hworst
  have ha_pos : 0 < a := by
    have hη_pos : 0 < η * (‖N_in‖ + 1) := mul_pos hη (by linarith [norm_nonneg N_in])
    nlinarith
  have hN'_l : inner ℝ N' (left2 (m := m) φ) ≤ inner ℝ N_in (left2 (m := m) φ) / 2 := by
    have hcs := real_inner_le_norm (N' - N_in) (left2 (m := m) φ)
    rw [inner_sub_left, hnorm_l, mul_one] at hcs
    have hbd : ‖N' - N_in‖ < -inner ℝ N_in (left2 (m := m) φ) / 2 := hN'.trans_le (min_le_left _ _)
    linarith
  have hN'_d : inner ℝ N' (dir2 (m := m) φ) ≤ ‖N_in‖ + 1 := by
    have hcs := real_inner_le_norm N' (dir2 (m := m) φ)
    rw [hnorm_d, mul_one] at hcs
    have htri : ‖N'‖ ≤ ‖N_in‖ + ‖N' - N_in‖ := by
      have : N' = N_in + (N' - N_in) := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    have hbd : ‖N' - N_in‖ < 1 := hN'.trans_le (min_le_right _ _)
    linarith
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have t1 : a * inner ℝ N' (left2 (m := m) φ) ≤ a * (inner ℝ N_in (left2 (m := m) φ) / 2) :=
    mul_le_mul_of_nonneg_left hN'_l ha_pos.le
  have t2 : η * inner ℝ N' (dir2 (m := m) φ) ≤ η * (‖N_in‖ + 1) :=
    mul_le_mul_of_nonneg_left hN'_d hη.le
  linarith

theorem cone_domination_out {φ a η : ℝ} {N_out N' : E m}
    (hNout : 0 < inner ℝ N_out (left2 (m := m) φ))
    (hη : 0 < η)
    (hN' : ‖N' - N_out‖ < min (inner ℝ N_out (left2 (m := m) φ) / 2) 1)
    (hworst : inner ℝ (worstOutNormal φ N_out) (a • left2 φ + η • dir2 φ) < 0) :
    inner ℝ N' (a • left2 φ + η • dir2 φ) < 0 := by
  have hnorm_l : ‖left2 (m := m) φ‖ = 1 := by
    have hsq : ‖left2 (m := m) φ‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, left2_norm_sq]
    nlinarith [norm_nonneg (left2 (m := m) φ)]
  have hnorm_d : ‖dir2 (m := m) φ‖ = 1 := by
    have hsq : ‖dir2 (m := m) φ‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, dir2_norm_sq]
    nlinarith [norm_nonneg (dir2 (m := m) φ)]
  have hdl : inner ℝ (dir2 (m := m) φ) (left2 φ) = 0 := by rw [dir2_left2, sub_self, sin_zero]
  have hld : inner ℝ (left2 (m := m) φ) (dir2 φ) = 0 := by rw [real_inner_comm, hdl]
  have h1 : inner ℝ (worstOutNormal φ N_out) (a • left2 φ + η • dir2 φ) =
      a * (inner ℝ N_out (left2 (m := m) φ) / 2) + η * (‖N_out‖ + 1) := by
    unfold worstOutNormal
    rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        left2_norm_sq, dir2_norm_sq, hdl, hld]
    ring
  rw [h1] at hworst
  have ha_neg : a < 0 := by
    have hη_pos : 0 < η * (‖N_out‖ + 1) := mul_pos hη (by linarith [norm_nonneg N_out])
    nlinarith
  have hN'_l : inner ℝ N_out (left2 (m := m) φ) / 2 ≤ inner ℝ N' (left2 (m := m) φ) := by
    have hcs := real_inner_le_norm (N_out - N') (left2 (m := m) φ)
    rw [inner_sub_left, norm_sub_rev, hnorm_l, mul_one] at hcs
    have hbd : ‖N' - N_out‖ < inner ℝ N_out (left2 (m := m) φ) / 2 := hN'.trans_le (min_le_left _ _)
    linarith
  have hN'_d : inner ℝ N' (dir2 (m := m) φ) ≤ ‖N_out‖ + 1 := by
    have hcs := real_inner_le_norm N' (dir2 (m := m) φ)
    rw [hnorm_d, mul_one] at hcs
    have htri : ‖N'‖ ≤ ‖N_out‖ + ‖N' - N_out‖ := by
      have : N' = N_out + (N' - N_out) := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    have hbd : ‖N' - N_out‖ < 1 := hN'.trans_le (min_le_right _ _)
    linarith
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have t1 : a * inner ℝ N' (left2 (m := m) φ) ≤ a * (inner ℝ N_out (left2 (m := m) φ) / 2) :=
    mul_le_mul_of_nonpos_left hN'_l ha_neg.le
  have t2 : η * inner ℝ N' (dir2 (m := m) φ) ≤ η * (‖N_out‖ + 1) :=
    mul_le_mul_of_nonneg_left hN'_d hη.le
  linarith

end ConeDomination

end MinkowskiBilliard.V3

module

public import MinkowskiBilliardLean.V3.RationalFlights
public import MinkowskiBilliardLean.V3.SectionCharts
public import MinkowskiBilliardLean.ActualTurns

/-! Exclusion of the first two periods without algebraic or curvature hypotheses. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace MinkowskiBilliard.V3

variable {d q : ℕ} {F : Gauge d} {Ω : Set (V d)} {x v : V d}

theorem no_fixed_orbit {s : State d} (hs : RegularOrbit F Ω 1 s) : False := by
  obtain ⟨t, ht, he, _⟩ := (regular_step hs (i := 0) (by decide)).2.1.2
  rw [hs.2.1, iterate_zero_apply] at he
  exact smul_ne_zero ht.ne' (unit_ne_zero (RegularOrbit.mem_outgoing hs).2.1)
    (by rw [← add_left_cancel_iff (a := s.1), add_zero]; exact he.symm)

theorem two_bounce_normal (hF : SmoothNorm F) (hs : RegularOrbit F Ω 2 (x, v))
    {g : V d → ℝ} (hg : Defining Ω x g) (hin : fderiv ℝ g x v < 0)
    {T : V d} (ht : fderiv ℝ g x T = 0) : momentum F v T = 0 := by
  let u := billiard F Ω (x, v)
  have h₁ : Step F Ω (x, v) u := regular_step hs (i := 0) (by decide)
  have h₂ : Step F Ω u (x, v) := by
    have h := regular_step hs (i := 1) (by decide)
    rw [hs.2.1] at h
    exact h
  obtain ⟨a, ha, he, _⟩ := h₁.2.1.2
  obtain ⟨b, hb, he', _⟩ := h₂.2.1.2
  have hvec : b • u.2 = a • (-v) := by
    change u.1 = x + a • v at he
    change x = u.1 + b • u.2 at he'
    rw [he, add_assoc] at he'
    rw [smul_neg, eq_neg_iff_add_eq_zero, add_comm]
    exact (add_left_cancel (a := x) (he'.symm.trans (add_zero x).symm))
  have hneg : momentum F u.2 = -momentum F v := by
    have hv : F v = 1 := h₁.1.2.1
    have hmv : momentum F (-v) = -momentum F v := by
      cases d with
      | zero =>
        exact (unit_ne_zero hv (Subsingleton.elim _ _)).elim
      | succ m => exact Circular.momentum_neg hF (unit_ne_zero hv)
    rw [← hF.homogeneous (unit_ne_zero h₁.2.2.1) hb, hvec,
      hF.homogeneous (neg_ne_zero.mpr (unit_ne_zero hv)) ha, hmv]
  obtain ⟨f, hf, _, _, htan⟩ := h₂.2.2.2
  have h := htan T (hg.tangent hf hin ht)
  change momentum F u.2 T = momentum F v T at h
  rw [hneg, neg_apply] at h
  linarith

/-- A small velocity variation tangent to the wall cannot also be normal. -/
theorem no_two_bounce_family (hd : 2 ≤ d) (hF : SmoothNorm F) :
    ¬ OpenFamily F Ω 2 := by
  rintro ⟨_, hne, ⟨W, hw, rfl⟩, h⟩
  obtain ⟨⟨x, v⟩, hwv, hx, hv, g, hg, hin⟩ := hne
  change F v = 1 at hv
  obtain ⟨n, hn, _, he, _⟩ := boundary_chart hd hg
  let T := tangEmb hd n hn 1
  have hT : fderiv ℝ g x T = 0 := by
    rw [he, smul_apply, innerSL_apply_apply, inner_n_tangEmb, smul_zero]
  have hneT : T ≠ 0 := by
    intro hz
    have h1 := tangProj_tangEmb hd n hn 1
    rw [show tangEmb hd n hn 1 = 0 from hz, map_zero] at h1
    exact zero_ne_one (congrFun h1 ⟨0, by omega⟩ : (0 : ℝ) = 1)
  have hm := two_bounce_normal hF (h (x, v) ⟨hwv, hx, hv, g, hg, hin⟩) hg hin hT
  let w := fun t : ℝ => normalized F (v + t • T)
  have hw0 : w 0 = v := by simp [w, normalized, hv]
  have hc : ContinuousAt w 0 := by
    apply ContinuousAt.comp (g := normalized F) (f := fun t : ℝ => v + t • T)
    · exact (hF.unit_smooth (by simpa using unit_ne_zero hv)).continuousAt
    · fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (x, w t) ∈ W :=
    (continuousAt_const.prodMk hc) (hw.mem_nhds (by simpa only [hw0] using hwv))
  obtain ⟨t, htw, ht⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (s := Ioi 0) hev).and self_mem_nhdsWithin).exists
  have ht' : 0 < t := ht
  have hneg : fderiv ℝ g x (v + t • T) < 0 := by
    rw [map_add, map_smul, hT, smul_zero, add_zero]; exact hin
  have hnz : v + t • T ≠ 0 := fun h0 => by simp [h0] at hneg
  have hu : F (w t) = 1 := hF.unit hnz
  have hwg : fderiv ℝ g x (w t) < 0 := by
    unfold w
    rw [normalized, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (hF.pos hnz)) hneg
  have hm' := two_bounce_normal hF (h (x, w t) ⟨htw, hx, hu, g, hg, hwg⟩) hg hwg hT
  have hs := hF.support (unit_ne_zero hv) (v + t • T)
  rw [map_add, map_smul, hm, smul_zero, add_zero, hF.euler (unit_ne_zero hv), hv] at hs
  have e : momentum F (w t) (v + t • T) = F (v + t • T) := by
    rw [show momentum F (w t) = _ from hF.momentum_unit hnz, hF.euler hnz]
  rw [map_add, map_smul, hm', smul_zero, add_zero] at e
  have hev' : v = w t := by
    by_contra hne
    exact (hF.strict_support hu hv (Ne.symm hne)).not_ge (e.symm ▸ hs)
  have hscale : v + t • T = F (v + t • T) • v := by
    exact ((congrArg (fun y => F (v + t • T) • y) hev').trans
      (smul_inv_smul₀ (hF.pos hnz).ne' _)).symm
  rw [← hev', hF.euler (unit_ne_zero hv), hv] at e
  rw [← e, one_smul] at hscale
  exact smul_ne_zero ht'.ne' hneT (add_left_cancel (hscale.trans (add_zero v).symm))

theorem family_period_ge_three (hd : 2 ≤ d) (hF : SmoothNorm F) (h : OpenFamily F Ω q) :
    3 ≤ q := by
  obtain ⟨U, hu⟩ := h
  obtain ⟨s, hs⟩ := hu.1
  have hreg := hu.2.2 s hs
  have := hreg.1
  by_contra! hlt
  rcases (by omega : q = 1 ∨ q = 2) with rfl | rfl
  · exact no_fixed_orbit hreg
  exact no_two_bounce_family hd hF ⟨U, hu⟩

end MinkowskiBilliard.V3

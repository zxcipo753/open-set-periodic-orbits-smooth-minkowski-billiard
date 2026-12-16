module

public import MinkowskiBilliardLean.V3.EdgeShape

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

open Tilt

theorem angles (o : ℕ → Orbit) {δ : ℕ → ℝ} (hδ : Tendsto δ along (𝓝 0))
    (hn : ∀ i, Narrow (o i).p (δ i)) :
    Tendsto (fun i => (o i).s) along (𝓝 0) ∧
    ∃ a : ℝ, Tendsto (fun i => (o i).t) along (𝓝 a) ∧ |a| < π ∧ 0 < 1+cos a := by
  obtain ⟨s,hs,ls⟩ := compact_limit (isCompact_Icc (a := -π) (b := π)) (fun i => (o i).s)
    (fun i => abs_le.mp (o i).as')
  obtain ⟨a,ha,la⟩ := compact_limit (isCompact_Icc (a := -π) (b := π)) (fun i => (o i).t)
    (fun i => abs_le.mp (o i).at')
  have hs' : 1-cos s ≤ 0 := le_of_tendsto_of_tendsto
    (tendsto_const_nhds.sub ((continuous_cos.tendsto _).comp ls)) hδ
    (Eventually.of_forall fun i => (o i).narrow (hn i))
  have he := arccos_cos (abs_nonneg s) (abs_le.mpr hs)
  rw [cos_abs,show cos s = 1 by linarith [cos_le_one s],arccos_one] at he
  rw [abs_eq_zero.mp he.symm] at ls
  have hl : -(1/2) ≤ cos a := le_of_tendsto_of_tendsto tendsto_const_nhds
    ((continuous_cos.tendsto _).comp la) (Eventually.of_forall fun i => (o i).lower)
  refine ⟨ls,a,la,lt_of_le_of_ne (abs_le.mpr ha) ?_,by linarith⟩
  intro h
  have hc := cos_abs a
  rw [h,cos_pi] at hc
  linarith

theorem fraction (o : ℕ → Orbit) {a : ℝ} (ls : Tendsto (fun i => (o i).s) along (𝓝 0))
    (lt : Tendsto (fun i => (o i).t) along (𝓝 a)) :
    ∃ r : ℝ, Tendsto (fun i => (o i).s/(o i).t) along (𝓝 r) ∧ r ≤ 1/2 := by
  by_cases ha : a = 0
  · rw [ha] at lt
    obtain ⟨r,-,lr⟩ := compact_limit (isCompact_Icc (a := 0) (b := 1)) (fun i => (o i).r0)
      (fun i => ⟨(o i).ratioBounds.1.le,(o i).ratioBounds.2.1.trans (o i).ratioBounds.2.2⟩)
    have h := (lr.mul ((continuous_sinc.tendsto _).comp lt)).div
      ((continuous_sinc.tendsto _).comp ls) (by rw [sinc_zero];exact one_ne_zero)
    rw [sinc_zero,mul_one,div_one] at h
    refine ⟨r,h.congr' ?_,?_⟩
    · filter_upwards with i
      have hn : (o i).s ≠ 0 := fun e => (o i).ns (by rw [e,sin_zero])
      have hq := (o i).ns
      simp only [Pi.div_apply,comp_apply,sinc_of_ne_zero (o i).nt,sinc_of_ne_zero hn]
      rw [← mul_div_assoc,← (o i).sinS.1]
      field_simp
    have hh : r + r*cos 0 ≤ cos 0 := le_of_tendsto_of_tendsto
      (lr.add (lr.mul ((continuous_cos.tendsto _).comp lt))) ((continuous_cos.tendsto _).comp ls)
      (Eventually.of_forall fun i => by
        simp only [comp_apply,(o i).shape.2]
        exact add_le_add_left (o i).ratioBounds.2.1 _)
    rw [cos_zero] at hh
    linarith
  exact ⟨0,by have hh := ls.div lt ha;rw [zero_div] at hh;exact hh,by norm_num⟩

theorem velocities (o : ℕ → Orbit) {ε : ℕ → ℝ} (leps : Tendsto ε along (𝓝 0))
    (hε : ∀ i, 0 < ε i) (hε' : ∀ i, ε i ≤ 1/32)
    (hw : ∀ i, |(o i).w+1| ≤ factor (ε i)-1)
    (hv : ∀ i, |(o i).v| ≤ (factor (ε i))^2) :
    Tendsto (fun i => (o i).w) along (𝓝 (-1)) ∧
    ∃ b : ℝ, Tendsto (fun i => (o i).v) along (𝓝 b) := by
  have hf : Tendsto (fun i => factor (ε i)) along (𝓝 1) := by
    have h : Continuous factor := by unfold factor;fun_prop
    simpa [factor,comp_def] using (h.tendsto _).comp leps
  constructor
  · have hl := ((tendsto_const_nhds (x := (1:ℝ))).sub hf).sub
      (tendsto_const_nhds (x := (1:ℝ)))
    have hu := (hf.sub (tendsto_const_nhds (x := (1:ℝ)))).sub
      (tendsto_const_nhds (x := (1:ℝ)))
    rw [show (1:ℝ)-1-1 = -1 by norm_num] at hl hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
      (fun i => by dsimp;linarith [(abs_le.mp (hw i)).1]) (fun i => by dsimp;linarith [(abs_le.mp (hw i)).2])
  obtain ⟨b,-,lb⟩ := compact_limit (isCompact_Icc (a := -16) (b := 16)) (fun i => (o i).v)
    (fun i => by
      apply abs_le.mp
      apply (hv i).trans
      have he := hε i
      have hp : 0 < factor (ε i) := by unfold factor;positivity
      have hu : factor (ε i) ≤ 4 := by
        unfold factor
        nlinarith [hε' i,mul_nonneg he.le (sub_nonneg.mpr (hε' i))]
      nlinarith)
  exact ⟨b,lb⟩

end MinkowskiBilliard.V3.Triangle.Regular.Edge

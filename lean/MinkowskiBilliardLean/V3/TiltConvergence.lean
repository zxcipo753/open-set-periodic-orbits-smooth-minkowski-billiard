module

public import MinkowskiBilliardLean.V3.TiltRound
public import MinkowskiBilliardLean.V3.TiltShape

/-! Simultaneous limits of compact data and of the first three derivatives of the norm. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Tilt

variable {d : ℕ}

def along : Filter ℕ := (Ultrafilter.of atTop : Ultrafilter ℕ)

instance : NeBot along := by unfold along; infer_instance

section
variable {E G : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem compact_limit {K : Set E} (hk : IsCompact K) (u : ℕ → E) (h : ∀ i, u i ∈ K) :
    ∃ x ∈ K, Tendsto u along (𝓝 x) := by
  apply hk.ultrafilter_le_nhds ((Ultrafilter.of atTop).map u)
  exact le_principal_iff.mpr (show ∀ᶠ i in along, u i ∈ K from Eventually.of_forall h)

theorem unit_limit [ProperSpace E] (u : ℕ → E) (h : ∀ i, ‖u i‖ = 1) :
    ∃ x, ‖x‖ = 1 ∧ Tendsto u along (𝓝 x) := by
  simpa using compact_limit (isCompact_sphere (0:E) 1) u (by simpa using h)

theorem app [NormedSpace ℝ E] {A : ℕ → E →L[ℝ] G} {a : E →L[ℝ] G} {u : ℕ → E} {x : E}
    (ha : Tendsto A along (𝓝 a)) (hu : Tendsto u along (𝓝 x)) :
    Tendsto (fun i => A i (u i)) along (𝓝 (a x)) := by
  have hc : Continuous (fun w : (E →L[ℝ] G) × E => w.1 w.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto (a,x)).comp (ha.prodMk_nhds hu)

theorem approx {u v : ℕ → E} {x : E} {ε : ℕ → ℝ}
    (hu : Tendsto u along (𝓝 x)) (he : Tendsto ε along (𝓝 0)) (k : ℝ)
    (h : ∀ i, ‖v i - u i‖ ≤ k * ε i) : Tendsto v along (𝓝 x) := by
  apply tendsto_of_tendsto_of_dist hu
  have hh := (tendsto_const_nhds (x := k)).mul he
  rw [mul_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => dist_nonneg)
  intro i
  dsimp only
  rw [dist_comm,dist_eq_norm]
  exact h i

theorem lim_eq {u v : ℕ → E} {x y : E} (hu : Tendsto u along (𝓝 x)) (hv : Tendsto v along (𝓝 y))
    (h : ∀ i, u i = v i) : x = y := tendsto_nhds_unique (hu.congr' (Eventually.of_forall h)) hv

end

structure Family (d : ℕ) where
  m : ℕ → Motion d
  ε : ℕ → ℝ
  small : Tendsto ε along (𝓝 0)
  valid : ∀ i, (m i).Valid (ε i)
  G : Gauge d
  smooth : SmoothNorm G
  round : (G : V d → ℝ) = norm
  x : V d
  y : V d
  z : V d
  v : V d
  r : ℝ
  s : ℝ
  hx : ‖x‖ = 1
  hy : ‖y‖ = 1
  hz : ‖z‖ = 1
  hv : ‖v‖ = 1
  hr : r ∈ Icc (0:ℝ) 1
  hs : s ∈ Icc (0:ℝ) 1
  lx : Tendsto (fun i => (m i).X) along (𝓝 x)
  ly : Tendsto (fun i => (m i).Y) along (𝓝 y)
  lz : Tendsto (fun i => (m i).Z) along (𝓝 z)
  lv : Tendsto (fun i => (m i).v) along (𝓝 v)
  lr : Tendsto (fun i => (m i).R) along (𝓝 r)
  ls : Tendsto (fun i => (m i).S) along (𝓝 s)

theorem derivative_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : V d → E} {x : V d} (hg : ContDiffAt ℝ ∞ g x)
    {u w : ℕ → V d} {v : V d} (hu : Tendsto u along (𝓝 x)) (hw : Tendsto w along (𝓝 v))
    {ε : ℕ → ℝ} (he : Tendsto ε along (𝓝 0))
    (g' : ℕ → V d → E) (h : ∀ i, dist (iteratedFDeriv ℝ 1 (g' i) (u i))
      (iteratedFDeriv ℝ 1 g (u i)) < ε i) :
    Tendsto (fun i => fderiv ℝ (g' i) (u i) (w i)) along (𝓝 (fderiv ℝ g x v)) := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) x := hg.fderiv_right (by simp)
  apply app _ hw
  apply approx (hd.continuousAt.tendsto.comp hu) he 1
  intro i
  have hi := h i
  rw [jet_distance,jet_zero,dist_eq_norm] at hi
  rw [one_mul]
  exact hi.le

namespace Family
variable (f : Family d)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 800000 in
theorem jets {u : ℕ → V d} {x : V d} (hu : ∀ i, ‖u i‖ = 1) (hx : ‖x‖ = 1)
    (h : Tendsto u along (𝓝 x)) :
    Tendsto (fun i => momentum (f.m i).F (u i)) along (𝓝 (momentum f.G x)) ∧
    Tendsto (fun i => H (f.m i).F (u i)) along (𝓝 (H f.G x)) ∧
    ∀ {w : ℕ → V d} {v : V d}, Tendsto w along (𝓝 v) →
      Tendsto (fun i => fderiv ℝ (H (f.m i).F) (u i) (w i)) along
        (𝓝 (fderiv ℝ (H f.G) x v)) := by
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx];norm_num)
  have hp := (f.smooth.momentum_diff hn).continuousAt.tendsto.comp h
  have hh := H_smooth f.smooth hn
  refine ⟨approx hp f.small 1 ?_,approx (hh.continuousAt.tendsto.comp h) f.small 1 ?_,
    ?_⟩
  · intro i; rw [one_mul]
    exact (unit_error f.round (by decide) (f.valid i).close (hu i)).1
  · intro i; rw [one_mul]
    exact (unit_error f.round (by decide) (f.valid i).close (hu i)).2
  intro w v hw
  apply derivative_limit hh h hw f.small (fun i => H (f.m i).F)
  intro i
  have ht := (f.valid i).close (u i) (by simpa using hu i) 3 le_rfl
  rw [← f.round,jet_distance,jet_distance] at ht
  exact ht

end Family

end MinkowskiBilliard.V3.Triangle.Tilt

module

public import MinkowskiBilliardLean.V3.PositionCoordinates

/-! Derivatives of successive impacts at flat triangular returns. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar.Projective

variable {Ω : Set P} {F : Gauge 2} {D : Set Coord} {φ : Coord → State 2} {x : Coord}

def path (F : Gauge 2) (Ω : Set P) (φ : Coord → State 2) (n : ℕ) :=
  (billiard F Ω)^[n] ∘ φ

def wall (F : Gauge 2) (Ω : Set P) (φ : Coord → State 2) (n : ℕ) :=
  Prod.fst ∘ path F Ω φ n

def pulse (F : Gauge 2) (Ω : Set P) (φ : Coord → State 2) (n : ℕ) :=
  momVector F ∘ Prod.snd ∘ path F Ω φ n

structure Lift (F : Gauge 2) (Ω : Set P) (D : Set Coord) (φ : Coord → State 2) (x : Coord) : Prop where
  norm : SmoothNorm F
  domain : Domain Ω
  chart : Chart F Ω D φ
  mem : x ∈ D
  tri : φ x ∈ triangles F Ω
  flat : FlatReturn F Ω (φ x)

namespace Lift

variable (h : Lift F Ω D φ x)
include h

theorem path_near (n : ℕ) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (path F Ω φ n) y ∧
    Step F Ω (path F Ω φ n y) (path F Ω φ (n+1) y) := by
  have hstep (j : ℕ) : Step F Ω (path F Ω φ j x) (path F Ω φ (j+1) x) := by
    have he (k : ℕ) : path F Ω φ k x = cycle F Ω (φ x) (Fin.ofNat 3 k) := by
      change (billiard F Ω)^[k] (φ x) = (billiard F Ω)^[(Fin.ofNat 3 k).val] (φ x)
      rw [Fin.val_ofNat]
      exact (IsPeriodicPt.iterate_mod_apply h.tri.2.1 k).symm
    rw [he,he,show Fin.ofNat 3 (j+1) = Fin.ofNat 3 j + 1 by
      apply Fin.ext
      simp [Fin.val_add]]
    exact cycle_step h.tri _
  induction n with
  | zero =>
    obtain ⟨B,-,-,he⟩ := step_smooth_near h.norm h.domain (hstep 0)
    filter_upwards [h.chart.1.mem_nhds h.mem,
      (h.chart.2.2 _ h.mem).1.continuousAt.eventually he] with y hy hh
    refine ⟨(h.chart.2.2 _ hy).1,?_⟩
    change Step F Ω (φ y) (billiard F Ω (φ y))
    rw [(hh (h.chart.2.1 hy)).2]
    exact (hh (h.chart.2.1 hy)).1
  | succ n ih =>
    obtain ⟨B,hs,-,he⟩ := step_smooth_near h.norm h.domain (hstep n)
    have hc := ih.self_of_nhds.1.continuousAt
    have he' : path F Ω φ (n+1) =ᶠ[𝓝 x] B ∘ path F Ω φ n := by
      filter_upwards [ih,hc.eventually he] with y hy hh
      rw [path,comp_apply,iterate_succ_apply']
      exact (hh hy.2.1).2
    have hs' : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (path F Ω φ (n+1)) y := by
      filter_upwards [ih,hc.eventually hs,eventually_eventually_nhds.mpr he'] with y hy hh heq
      exact (hh.comp y hy.1).congr_of_eventuallyEq heq
    obtain ⟨C,-,-,he''⟩ := step_smooth_near h.norm h.domain (hstep (n+1))
    filter_upwards [ih,hs',hs'.self_of_nhds.continuousAt.eventually he''] with y hy hh ht
    refine ⟨hh,?_⟩
    have hz : path F Ω φ (n+1+1) y = C (path F Ω φ (n+1) y) := by
      rw [path,comp_apply,iterate_succ_apply']; exact (ht hy.2.out).2
    rw [hz]; exact (ht hy.2.out).1

theorem observed (j : ℕ) : ∀ᶠ y in 𝓝 x, Observed F Ω (wall F Ω φ (j+1)) (wall F Ω φ (j+2))
    (pulse F Ω φ (j+1)) (pulse F Ω φ j) y := by
  filter_upwards [h.path_near j,h.path_near (j+1),h.path_near (j+2)] with y h₁ h₂ h₃
  exact ⟨h₂.1.fst,h₃.1.fst,(mom_smooth h.norm h₂.2.1.2.1).comp y h₂.1.snd,
    (mom_smooth h.norm h₁.2.1.2.1).comp y h₁.1.snd,_,_,_,h₁.2,h₂.2,rfl,rfl,rfl,rfl⟩

theorem first_return : fderiv ℝ (path F Ω φ 3) x = fderiv ℝ φ x := by
  have he : fderiv ℝ (defect F Ω φ) x = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [← iteratedFDeriv_one_apply (fun _ => v),h.flat D φ h.chart x h.mem rfl 1,zero_apply]
    rfl
  exact sub_eq_zero.mp ((((h.path_near 3).self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.fun_sub
    ((h.chart.2.2 _ h.mem).1.differentiableAt (by simp)).hasFDerivAt).fderiv.symm.trans he)

theorem chain (j : ℕ) : ∃ L : State 2 →L[ℝ] State 2,
    fderiv ℝ (path F Ω φ (j+1)) x = L.comp (fderiv ℝ (path F Ω φ j) x) := by
  have ha := h.path_near j
  obtain ⟨B,hs,-,he⟩ := step_smooth_near h.norm h.domain ha.self_of_nhds.2
  have he' : path F Ω φ (j+1) =ᶠ[𝓝 x] B ∘ path F Ω φ j := by
    filter_upwards [ha,ha.self_of_nhds.1.continuousAt.eventually he] with y hy hh
    rw [path,comp_apply,iterate_succ_apply']
    exact (hh hy.2.1).2
  exact ⟨_,he'.fderiv_eq.trans (fderiv_comp _ (hs.self_of_nhds.differentiableAt (by simp))
    (ha.self_of_nhds.1.differentiableAt (by simp)))⟩

theorem rank (j : ℕ) (hj : j ≤ 3) (v : Coord) (hv : fderiv ℝ (path F Ω φ j) x v = 0) : v = 0 := by
  have hh (n : ℕ) : fderiv ℝ (path F Ω φ (j+n)) x v = 0 := by
    induction n with
    | zero => exact hv
    | succ n ih =>
      obtain ⟨L,hL⟩ := h.chain (j+n)
      rw [← Nat.add_assoc,hL,ContinuousLinearMap.comp_apply,ih,map_zero]
  have he := hh (3-j)
  rw [Nat.add_sub_of_le hj,h.first_return] at he
  exact (h.chart.2.2 _ h.mem).2 (he.trans (map_zero _).symm)

theorem position_rank (j : ℕ) (hj : j ≤ 3) (v : Coord)
    (ha : fderiv ℝ (wall F Ω φ j) x v = 0)
    (hb : fderiv ℝ (wall F Ω φ (j+1)) x v = 0) : v = 0 := by
  let A := wall F Ω φ j
  let B := wall F Ω φ (j+1)
  have he : path F Ω φ j =ᶠ[𝓝 x] fun y => (A y,normalized F (B y - A y)) := by
    filter_upwards [h.path_near j] with y hy
    obtain ⟨r,hr,hr',-⟩ := hy.2.2.1.2
    have hz : B y - A y = r • (path F Ω φ j y).2 := by
      change (path F Ω φ (j+1) y).1 = A y + _ at hr'
      exact sub_eq_iff_eq_add'.mpr hr'
    rw [hz,normalized,map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos hr,hy.2.1.2.1,
      mul_one,inv_smul_smul₀ hr.ne']
    rfl
  have hA : DifferentiableAt ℝ A x :=
    (h.path_near j).self_of_nhds.1.fst.differentiableAt (by simp)
  have hB : DifferentiableAt ℝ B x :=
    (h.path_near (j+1)).self_of_nhds.1.fst.differentiableAt (by simp)
  have hn : B x - A x ≠ 0 := by
    obtain ⟨r,hr,hr',-⟩ := (h.path_near j).self_of_nhds.2.2.1.2
    change (path F Ω φ (j+1) x).1 - (path F Ω φ j x).1 ≠ 0
    rw [hr',add_sub_cancel_left]
    exact smul_ne_zero hr.ne' (unit_ne_zero (h.path_near j).self_of_nhds.2.1.2.1)
  have hd := hA.hasFDerivAt.prodMk (((h.norm.unit_smooth hn).differentiableAt
    (by simp)).hasFDerivAt.comp (f := fun y => B y - A y) x
      (hB.hasFDerivAt.fun_sub hA.hasFDerivAt))
  apply h.rank j hj v
  rw [(hd.congr_of_eventuallyEq he).fderiv]
  apply Prod.ext
  · exact ha
  change fderiv ℝ (normalized F) (B x - A x)
    (fderiv ℝ B x v - fderiv ℝ A x v) = 0
  change fderiv ℝ A x v = 0 at ha
  change fderiv ℝ B x v = 0 at hb
  rw [ha,hb,sub_self,map_zero]

theorem fourth : fderiv ℝ (path F Ω φ 4) x = fderiv ℝ (path F Ω φ 1) x := by
  have he : path F Ω φ 3 x = φ x := h.tri.2.1
  obtain ⟨B,hs,-,hb⟩ := step_smooth_near h.norm h.domain (cycle_step h.tri 0)
  have hd (n : ℕ) (hn : path F Ω φ n x = φ x) :
      fderiv ℝ (path F Ω φ (n+1)) x =
        (fderiv ℝ B (φ x)).comp (fderiv ℝ (path F Ω φ n) x) := by
    have hh := h.path_near n
    have hc : Tendsto (path F Ω φ n) (𝓝 x) (𝓝 (φ x)) :=
      hh.self_of_nhds.1.continuousAt.tendsto.mono_right (by rw [hn])
    have ht : path F Ω φ (n+1) =ᶠ[𝓝 x] B ∘ path F Ω φ n := by
      filter_upwards [hh,hc.eventually hb] with y hy hh'
      rw [path,comp_apply,iterate_succ_apply']
      exact (hh' hy.2.1).2
    have hs' : ContDiffAt ℝ ∞ B (path F Ω φ n x) := by rw [hn]; exact hs.self_of_nhds
    rw [ht.fderiv_eq,fderiv_comp _ (hs'.differentiableAt (by simp))
      (hh.self_of_nhds.1.differentiableAt (by simp)),hn]
  exact (hd 3 he).trans (by rw [h.first_return]; exact (hd 0 rfl).symm)

theorem wrapped (j : Fin 3) :
    fderiv ℝ (wall F Ω φ (j.val+2)) x =
      fderiv ℝ (fun y => atContact F Ω (φ y) (opposite (j,true))) x := by
  have hh (i k : ℕ) (he : fderiv ℝ (path F Ω φ i) x = fderiv ℝ (path F Ω φ k) x) :
      fderiv ℝ (wall F Ω φ i) x = fderiv ℝ (wall F Ω φ k) x := by
    have hd (n : ℕ) : fderiv ℝ (wall F Ω φ n) x =
        (ContinuousLinearMap.fst ℝ P P).comp (fderiv ℝ (path F Ω φ n) x) :=
      ((h.path_near n).self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.fst.fderiv
    rw [hd,hd,he]
  fin_cases j
  · rfl
  · exact hh 3 0 h.first_return
  exact hh 4 1 h.fourth

end Lift

theorem exceptional_null (hF : SmoothNorm F) (hΩ : Domain Ω) (hp : Positive Ω) (j : Fin 3)
    : volume {x | Lift F Ω D φ x ∧ ¬ Separated
      (wall F Ω φ (j.val+2)) (pulse F Ω φ j.val) x} = 0 := by
  apply measure_null_of_locally_null
  rintro x ⟨h,-⟩
  obtain ⟨N,hn,he⟩ := separated_local hF hΩ.1 hp (h.observed j.val)
    (h.position_rank _ j.isLt)
  refine ⟨N,?_,hn⟩
  apply eventually_nhdsWithin_iff.mpr
  exact he.mono fun _ hy hh => hy hh.2
end MinkowskiBilliard.V3.Planar.Projective

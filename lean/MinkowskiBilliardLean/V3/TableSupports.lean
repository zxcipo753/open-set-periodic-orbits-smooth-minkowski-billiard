module

public import MinkowskiBilliardLean.V3.GaugeBody
public import MinkowskiBilliardLean.V3.GenericSupports

/-! Realizing small support perturbations of arbitrary positively curved tables. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3

variable {d : ℕ} {Ω : Set (V d)} {o : V d}

def centered (Ω : Set (V d)) (o : V d) := Polar.height Ω o (ContinuousLinearEquiv.refl ℝ _)

namespace Polar

theorem support_translate (hΩ : Domain Ω) (o v : V d) :
    support Ω v = centered Ω o v + inner ℝ v o := by
  let A := ContinuousLinearEquiv.refl ℝ (V d)
  obtain ⟨x,hx,hm⟩ := max_exists hΩ (pull A v)
  have h : support Ω v = inner ℝ v x :=
    IsGreatest.csSup_eq ⟨⟨x,hx,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact hm y hy⟩
  rw [h,centered,height_eq hΩ hx hm,map_sub]
  exact (sub_add_cancel (inner ℝ v x) (inner ℝ v o)).symm

theorem centered_hom (hΩ : Domain Ω) (o : V d) : PosHom (centered Ω o) := by
  intro a ha v
  let A := ContinuousLinearEquiv.refl ℝ (V d)
  obtain ⟨x,hx,hm⟩ := max_exists hΩ (pull A v)
  unfold centered
  rw [height_eq hΩ hx hm,height_eq hΩ hx,map_smul,smul_apply,smul_eq_mul]
  intro y hy
  rw [map_smul,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hm y hy) ha

theorem strong_centered (hΩ : Domain Ω) (hp : Positive Ω) (ho : o ∈ Ω) :
    StrongGauge (centered Ω o) :=
  ⟨centered_hom hΩ _,fun _ h => (height_curved_of_mem hΩ hp ho h).1,
    fun _ h => height_pos_of_mem hΩ ho h,fun _ h => (height_curved_of_mem hΩ hp ho h).2⟩

end Polar

namespace StrongGauge

variable {f : V d → ℝ} (hf : StrongGauge f) (hd : 2 ≤ d)

def dual (f : V d → ℝ) := centered (body f 0) 0

include hf hd

theorem strong_dual : StrongGauge (dual f) :=
  Polar.strong_centered (hf.body_domain hd _) (hf.body_positive _) (hf.body_mem _)

theorem dual_ge {v x : V d} (hx : f x ≤ 1) : inner ℝ v x ≤ dual f v := by
  by_cases he : f x = 1
  · have h := hf.frontier_of_val (o := 0) (x := x) (by simpa using he)
    simpa only [sub_zero] using! (Polar.height_ge (v := v) (o := 0)
      (A := ContinuousLinearEquiv.refl ℝ _) (hf.body_domain hd 0) h.1)
  have h : x ∈ body f 0 := by simpa [body] using lt_of_le_of_ne hx he
  simpa only [sub_zero] using! (Polar.height_ge (v := v) (o := 0)
    (A := ContinuousLinearEquiv.refl ℝ _) (hf.body_domain hd 0) (subset_closure h))

theorem pairing_le {v x : V d} (hv : dual f v ≤ 1) : inner ℝ x v ≤ f x := by
  by_cases hx : x = 0
  · rw [hx,inner_zero_left,hf.zero]
  have hp := hf.pos _ hx
  have h := (hf.dual_ge hd (x := (f x)⁻¹ • x)
    (by rw [hf.hom _ (by positivity),inv_mul_cancel₀ hp.ne'])).trans hv
  rwa [inner_smul_right,inv_mul_le_iff₀ hp,mul_one,real_inner_comm] at h

theorem dual_gradient {x : V d} (hx : x ≠ 0) :
    dual f ((InnerProductSpace.toDual ℝ (V d)).symm (fderiv ℝ f x)) ≤ 1 := by
  let v := (InnerProductSpace.toDual ℝ (V d)).symm (fderiv ℝ f x)
  let A := ContinuousLinearEquiv.refl ℝ (V d)
  have he : Polar.pull A v = fderiv ℝ f x :=
    (InnerProductSpace.toDual ℝ (V d)).apply_symm_apply _
  have hΩ := hf.body_domain hd 0
  obtain ⟨y,hy,hm⟩ := Polar.max_exists hΩ (Polar.pull A v)
  have h := hf.closure_le hy
  rw [sub_zero] at h
  change Polar.height (body f 0) 0 A v ≤ 1
  rw [Polar.height_eq hΩ hy hm,sub_zero,he]
  exact (hf.derivative_le hx y).trans h

theorem realizes (o : V d) (x : V d) :
    support (body (dual f) o) x = f x + inner ℝ x o := by
  have hg := hf.strong_dual hd
  have hΩ := hg.body_domain hd o
  rw [Polar.support_translate hΩ o]
  congr 1
  let A := ContinuousLinearEquiv.refl ℝ (V d)
  obtain ⟨y,hy,hm⟩ := Polar.max_exists hΩ (Polar.pull A x)
  apply le_antisymm
  · rw [centered,Polar.height_eq hΩ hy hm]
    exact hf.pairing_le hd (hg.closure_le hy)
  by_cases hx : x = 0
  · rw [hx,hf.zero,(Polar.strong_centered hΩ (hg.body_positive o) (hg.body_mem o)).zero]
  let v := (InnerProductSpace.toDual ℝ (V d)).symm (fderiv ℝ f x)
  have hv : dual f v ≤ 1 := hf.dual_gradient hd hx
  have hv' : v+o ∈ closure (body (dual f) o) := by
    rcases hv.eq_or_lt with h|h
    · exact (hg.frontier_of_val (by rwa [add_sub_cancel_right])).1
    exact subset_closure (by simpa [body] using h)
  have hh := Polar.height_ge (A := A) (o := o) (v := x) hΩ hv'
  rw [add_sub_cancel_right,Polar.pull_apply,ContinuousLinearEquiv.refl_apply,real_inner_comm] at hh
  have he : inner ℝ v x = fderiv ℝ f x x :=
    DFunLike.congr_fun ((InnerProductSpace.toDual ℝ (V d)).apply_symm_apply _) x
  rw [he,hf.hom.euler hf.smooth hx] at hh
  exact hh

end StrongGauge

namespace Planar

theorem stable_tables : StableSupports (fun Ω : Set P => Domain Ω ∧ Positive Ω) support := by
  rintro Ω ⟨hΩ,hp⟩
  obtain ⟨o,ho⟩ := hΩ.1.2.1.nonempty
  have hf := Polar.strong_centered hΩ hp ho
  constructor
  · intro x hx
    rw [show support Ω = fun v => centered Ω o v + inner ℝ v o by
      funext v; exact Polar.support_translate hΩ o v]
    exact (hf.smooth _ hx).add (contDiffAt_id.inner ℝ contDiffAt_const)
  intro b
  let G := b.perturb (centered Ω o)
  have h0 : StrongGauge (G 0) := by simpa [G] using hf
  have hom (c) : PosHom (G c) := by
    intro a ha x
    simp only [G,BasisFamily.perturb,hf.hom a ha,
      fun p => (b.regular p).hom.posHom a ha x,mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    ring
  filter_upwards [stable_gauge h0 hom (b.perturb_smooth hf.smooth)] with c hc
  have hg := hc.strong_dual le_rfl
  refine ⟨_,⟨hg.body_domain le_rfl o,hg.body_positive o⟩,?_⟩
  funext x
  rw [hc.realizes le_rfl o x]
  simp only [G,BasisFamily.perturb,Polar.support_translate hΩ o x]
  ring

def TableLists : Prop :=
  Lists (fun Ω : Set P => Domain Ω ∧ Positive Ω) support
    (fun Ω => ∀ F, SmoothNorm F → CollisionNull F Ω (triangles F Ω))

theorem genericTables_of_lists (hl : TableLists) : GenericTables :=
  generic_of_lists stable_tables hl

end Planar
end MinkowskiBilliard.V3

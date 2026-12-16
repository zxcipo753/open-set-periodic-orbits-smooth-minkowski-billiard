module

public import MinkowskiBilliardLean.LinearizedReflection
public import MinkowskiBilliardLean.HighTable
public import MinkowskiBilliardLean.PositionSystem

/-! Simultaneous variation of the momenta detects every parameter at a single initial state. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Assembly

variable {d : ℕ} {F : Gauge d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem next_position (hF : SmoothNorm F) {X Y W : P → V d} {g : V d → ℝ} {a u : P}
    (hx : DifferentiableAt ℝ X a) (hy : DifferentiableAt ℝ Y a) (hw : DifferentiableAt ℝ W a)
    (hg : ContDiffAt ℝ ∞ g (Y a)) (ht : ∀ᶠ z in 𝓝 a, g (Y z) = 0)
    (hu : ∀ᶠ z in 𝓝 a, F (W z) = 1)
    (hc : ∀ᶠ z in 𝓝 a, ∃ t : ℝ, 0 < t ∧ Y z - X z = t • W z)
    (hcross : fderiv ℝ g (Y a) (X a - Y a) < 0)
    (hdx : fderiv ℝ X a u = 0) (hdp : fderiv ℝ (momentum F ∘ W) a u = 0) :
    fderiv ℝ Y a u = 0 := by
  have hdw := unit_kernel hF hw hu hdp
  let l := fun z => F (Y z - X z)
  have hn : Y a - X a ≠ 0 := by
    intro he
    rw [← neg_sub,he,neg_zero,map_zero] at hcross
    exact lt_irrefl _ hcross
  have hl : DifferentiableAt ℝ l a := (hF.diff hn).comp a (hy.sub hx)
  have he : Y - X =ᶠ[𝓝 a] l • W := by
    filter_upwards [hc,hu] with z hz hunit
    obtain ⟨t,hpos,heq⟩ := hz
    change Y z - X z = F (Y z - X z) • W z
    rw [heq,map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos hpos,hunit,mul_one]
  have hd := DFunLike.congr_fun
    ((hy.hasFDerivAt.sub hx.hasFDerivAt).unique
      ((hl.hasFDerivAt.smul hw.hasFDerivAt).congr_of_eventuallyEq he)) u
  rw [sub_apply,hdx,sub_zero,add_apply,smul_apply,hdw,smul_zero,zero_add,
    ContinuousLinearMap.smulRight_apply] at hd
  have hder : fderiv ℝ g (Y a) (fderiv ℝ Y a u) = 0 :=
    DFunLike.congr_fun (((hg.differentiableAt (by simp)).hasFDerivAt.comp a hy.hasFDerivAt).unique
      ((hasFDerivAt_const (0:ℝ) a).congr_of_eventuallyEq ht)) u
  rw [hd,map_smul,smul_eq_mul] at hder
  have hne : fderiv ℝ g (Y a) (W a) ≠ 0 := by
    obtain ⟨t,_,heq⟩ := hc.self_of_nhds
    intro h
    rw [← neg_sub,heq,map_neg,map_smul,h,smul_zero,neg_zero] at hcross
    exact lt_irrefl _ hcross
  rw [hd,(mul_eq_zero.mp hder).resolve_right hne,zero_smul]

structure Motion {I : Type} (F : Gauge d) (σ : Equiv.Perm I) (X W : I → P → V d)
    (g : I → V d → ℝ) : Prop where
  contact : ContactData σ (fun i => X i 0) g
  xpos : ∀ i, ContDiffAt ℝ 1 (X i) 0
  wvel : ∀ i, ContDiffAt ℝ 1 (W i) 0
  unit : ∀ i, ∀ᶠ a in 𝓝 (0:P), F (W i a) = 1
  chord : ∀ i, ∀ᶠ a in 𝓝 (0:P), ∃ t : ℝ, 0 < t ∧ X (σ i) a - X i a = t • W i a
  wall : ∀ i, ∀ᶠ a in 𝓝 (0:P), g i (X i a) = 0
  jump : ∀ i, ∀ᶠ a in 𝓝 (0:P), ∃ c : ℝ,
    momentum F (W i a) - momentum F (W (σ i) a) = c • fderiv ℝ (g (σ i)) (X (σ i) a)

variable {I : Type} {σ : Equiv.Perm I} {X W : I → P → V d} {g : I → V d → ℝ}

theorem Motion.cross (h : Motion F σ X W g) (i : I) :
    fderiv ℝ (g i) (X i 0) (W i 0) < 0 ∧
      0 < fderiv ℝ (g (σ i)) (X (σ i) 0) (W i 0) := by
  obtain ⟨t,ht,he⟩ := (h.chord i).self_of_nhds
  have h₁ := h.contact.out i
  have h₂ := h.contact.back i
  rw [he,map_smul,smul_eq_mul] at h₁
  rw [← neg_sub,he,map_neg,map_smul,smul_eq_mul,neg_lt_zero] at h₂
  exact ⟨neg_of_mul_neg_right h₁ ht.le,pos_of_mul_pos_right h₂ ht.le⟩

def Detects (F : Gauge d) (W : I → P → V d) : Prop :=
  ∀ u, (∀ i, fderiv ℝ (momentum F ∘ W i) 0 u = 0) → u = 0

theorem Motion.immersion [Fintype I] (h : Motion F σ X W g) (hf : SmoothNorm F)
    (hcy : σ.IsCycleOn (↑(Finset.univ : Finset I))) (hm : Detects F W) (i : I) :
    Injective (fderiv ℝ (fun a => (X i a,W i a)) 0) := by
  have dx (j : I) := (h.xpos j).differentiableAt one_ne_zero
  have dw (j : I) := (h.wvel j).differentiableAt one_ne_zero
  have hn (j : I) := unit_ne_zero (h.unit j).self_of_nhds
  have dg (j : I) := (h.contact.smooth j).self_of_nhds
  have dp (j : I) := (hf.momentum_diff (hn j)).comp 0 (dw j)
  apply (LinearMap.ker_eq_bot (f := (fderiv ℝ (fun a => (X i a,W i a)) 0).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  let Z := fun j => fderiv ℝ (X j) 0 u = 0 ∧ fderiv ℝ (momentum F ∘ W j) 0 u = 0
  have hz : Z i := by
    change fderiv ℝ (fun a => (X i a,W i a)) 0 u = 0 at hu
    rw [((dx i).hasFDerivAt.prodMk (dw i).hasFDerivAt).fderiv] at hu
    have hw : fderiv ℝ (W i) 0 u = 0 := congrArg Prod.snd hu
    refine ⟨congrArg Prod.fst hu,?_⟩
    rw [fderiv_comp 0 (hf.momentum_diff (hn i)) (dw i),ContinuousLinearMap.comp_apply,hw,map_zero]
  have hs (j : I) (hj : Z j) : Z (σ j) := by
    have hx := next_position hf (dx j) (dx (σ j)) (dw j) (dg (σ j)) (h.wall (σ j))
      (h.unit j) (h.chord j) (h.contact.back j) hj.1 hj.2
    exact ⟨hx,next_momentum hf (dx (σ j)) (dw (σ j)) (dp j) (dg (σ j)) (hn (σ j))
      (h.cross (σ j)).1.ne (h.jump j) hx hj.2⟩
  apply hm u
  intro j
  obtain ⟨m,-,rfl⟩ := hcy.exists_pow_eq (Finset.mem_univ i) (Finset.mem_univ j)
  have hall (k : ℕ) : Z ((σ^k) i) := by
    induction k with
    | zero => exact hz
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact hs _ ih
  exact (hall m).2

end Assembly
end MinkowskiBilliard

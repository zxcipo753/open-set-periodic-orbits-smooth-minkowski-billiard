module

public import MinkowskiBilliardLean.V3.OrderedRigidity

/-! Differentiated annihilator equations in a moving frame. The frame rates cancel. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Tilt

variable {d : ℕ}

def Flat (f : ℝ → ℝ) : Prop := f 0 = 0 ∧ HasDerivAt f 0 0

theorem Flat.congr {f g : ℝ → ℝ} (h : Flat f) (he : g =ᶠ[𝓝 0] f) : Flat g :=
  ⟨he.eq_of_nhds.trans h.1,h.2.congr_of_eventuallyEq he⟩

theorem Flat.mul {f g : ℝ → ℝ} (h : Flat f) (hg : DifferentiableAt ℝ g 0) :
    Flat (fun t => g t * f t) := by
  refine ⟨by simp [h.1],?_⟩
  simpa only [h.1,mul_zero,add_zero] using hg.hasDerivAt.fun_mul h.2

theorem flat_line {f : U d → ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (hv : VanishThrough f 0 1) {γ : ℝ → U d} (hg : ContDiffAt ℝ ∞ γ 0)
    (h0 : γ 0 = 0) : Flat (f ∘ γ) := by
  have hv' : VanishThrough f (γ 0) 1 := by rwa [h0]
  have hf' : ContDiffAt ℝ ∞ f (γ 0) := by rwa [h0]
  have h := hv'.comp hf' hg
  have he := ((hf'.comp 0 hg).differentiableAt (by simp)).hasDerivAt
  rw [show deriv (f ∘ γ) 0 = 0 from DFunLike.congr_fun h.to_fderiv.zero_apply 1] at he
  exact ⟨h.zero_apply,he⟩

theorem proportional {P Q : Cov d} {T : U d → V d} {v : V d}
    (hs : ∀ z, ∃ w, ∃ t : ℝ, z = T w + t • v)
    (hn : P v ≠ 0) (hp : ∀ w, P (T w) = 0) (hq : ∀ w, Q (T w) = 0) :
    ∃ a : ℝ, Q = a • P := by
  refine ⟨Q v / P v,?_⟩
  ext z
  obtain ⟨w,t,ht⟩ := hs z
  rw [ht,smul_apply,smul_eq_mul,map_add,map_add,hp,hq,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,zero_add,zero_add]
  field_simp

theorem flat_pair {P : ℝ → Cov d} {T : ℝ → V d} {p : Cov d} {t : V d}
    (hp : HasDerivAt P p 0) (ht : HasDerivAt T t 0)
    (h : Flat (fun s => P s (T s))) :
    P 0 (T 0) = 0 ∧ p (T 0) + P 0 t = 0 :=
  ⟨h.1,(hp.clm_apply ht).unique h.2⟩

theorem moving {P Q : ℝ → Cov d} {T : U d → ℝ → V d} {p q : Cov d} {v : V d}
    (hs : ∀ z, ∃ w, ∃ t : ℝ, z = T w 0 + t • v) (hn : P 0 v ≠ 0)
    (ht : ∀ w, DifferentiableAt ℝ (T w) 0)
    (hp : HasDerivAt P p 0) (hq : HasDerivAt Q q 0)
    (hP : ∀ w, Flat (fun s => P s (T w s))) (hQ : ∀ w, Flat (fun s => Q s (T w s))) :
    ∃ a b : ℝ, Q 0 = a • P 0 ∧ q = a • p + b • P 0 := by
  obtain ⟨a,ha⟩ := proportional (T := fun w => T w 0) hs hn (fun w => (hP w).1)
    (Q := Q 0) (fun w => (hQ w).1)
  have hh (w : U d) : (q - a • p) (T w 0) = 0 := by
    have h₁ := (flat_pair hp (ht w).hasDerivAt (hP w)).2
    have h₂ := (flat_pair hq (ht w).hasDerivAt (hQ w)).2
    rw [ha,smul_apply,smul_eq_mul] at h₂
    rw [sub_apply,smul_apply,smul_eq_mul]
    linear_combination h₂ - a * h₁
  obtain ⟨b,hb⟩ := proportional (T := fun w => T w 0) hs hn (fun w => (hP w).1) hh
  exact ⟨a,b,ha,by rw [← hb]; abel⟩

end MinkowskiBilliard.V3.Triangle.Tilt

module

public import MinkowskiBilliardLean.V3.LeadingJets

/-! Comparing the jets of graph points and their slopes on two parameter surfaces. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

variable {n : ℕ}

theorem graph_difference {f g : ℝ → ℝ} {u w : P → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hu : ContDiffAt ℝ ∞ u 0) (hw : ContDiffAt ℝ ∞ w 0)
    (hu0 : u 0 = 0) (hw0 : w 0 = 0)
    (he : ∀ m < n, iteratedDeriv m f 0 = iteratedDeriv m g 0)
    (h : ∀ m < n, iteratedFDeriv ℝ m u 0 = iteratedFDeriv ℝ m w 0) (v : Fin n → P) :
    iteratedFDeriv ℝ n (f ∘ u) 0 v - iteratedFDeriv ℝ n (g ∘ w) 0 v =
      deriv g 0 * (iteratedFDeriv ℝ n u 0 v - iteratedFDeriv ℝ n w 0 v) +
        (iteratedDeriv n f 0 - iteratedDeriv n g 0) * ∏ i, fderiv ℝ u 0 (v i) := by
  have hf' : ContDiffAt ℝ ∞ f (u 0) := by rwa [hu0]
  have hg' : ContDiffAt ℝ ∞ g (u 0) := by rwa [hu0]
  have hh := Jets.inner hg' hu hw (hu0.trans hw0.symm) h v
  have hz : ∀ m < n, iteratedFDeriv ℝ m (f-g) (u 0) = 0 := by
    intro m hm
    rw [iteratedFDeriv_sub_apply (hf'.of_le (by simp)) (hg'.of_le (by simp)),hu0]
    ext
    rw [sub_apply,iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,he m hm,sub_self,zero_apply]
  have hd := Jets.outer (T := f-g) (hf'.sub hg') hu hz v
  rw [show (f-g) ∘ u = (f ∘ u) - (g ∘ u) from rfl,
    iteratedFDeriv_sub_apply ((hf'.comp _ hu).of_le (by simp)) ((hg'.comp _ hu).of_le (by simp)),
    iteratedFDeriv_sub_apply (hf'.of_le (by simp)) (hg'.of_le (by simp)),
    sub_apply,sub_apply,hu0,iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,smul_eq_mul,smul_eq_mul] at hd
  rw [hu0,show ∀ a, fderiv ℝ g 0 a = deriv g 0 * a from fun a => by
    rw [show deriv g 0 = fderiv ℝ g 0 1 from rfl,mul_comm,← smul_eq_mul,← map_smul,
      smul_eq_mul,mul_one]] at hh
  linear_combination hh + hd

abbrev Six := Idx → ℝ
abbrev ContactData := Idx × Fin 3 → ℝ
abbrev Surface := Idx → P → ℝ

def contact (f : Arcs) (u : Surface) (x : P) : ContactData :=
  fun p => ![u p.1 x, f p.1 (u p.1 x),deriv (f p.1) (u p.1 x)] p.2

def tangent (f : Arcs) (a : Six) : ContactData :=
  fun p => ![a p.1, deriv (f p.1) 0 * a p.1,iteratedDeriv 2 (f p.1) 0 * a p.1] p.2

def slopes (a : Six) : ContactData := fun p => ![0,0,a p.1] p.2

def delta (u w : Surface) (v : Fin n → P) : Six := fun i =>
  iteratedFDeriv ℝ n (u i) 0 v - iteratedFDeriv ℝ n (w i) 0 v

def highest (f g : Arcs) (u : Surface) (v : Fin n → P) : Six := fun i =>
  (iteratedDeriv (n+1) (f i) 0 - iteratedDeriv (n+1) (g i) 0) *
    ∏ j, fderiv ℝ (u i) 0 (v j)

structure RegularSurface (f : Arcs) (u : Surface) : Prop where
  base : ∀ i, u i 0 = 0
  smooth : ∀ i, ContDiffAt ℝ ∞ (u i) 0
  graph : ∀ i, ContDiffAt ℝ ∞ (f i) 0

namespace RegularSurface

variable {f g : Arcs} {u w : Surface} (a : RegularSurface f u) (b : RegularSurface g w)

include a

theorem slope_smooth (i) : ContDiffAt ℝ ∞ (deriv (f i)) 0 :=
  ((a.graph i).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem regular : ContDiffAt ℝ ∞ (contact f u) 0 := by
  apply contDiffAt_pi.mpr
  rintro ⟨i,j⟩
  fin_cases j
  · exact a.smooth i
  · exact (show ContDiffAt ℝ ∞ (f i) (u i 0) by rw [a.base]; exact a.graph i).comp _ (a.smooth i)
  exact (show ContDiffAt ℝ ∞ (deriv (f i)) (u i 0) by
    rw [a.base]; exact a.slope_smooth i).comp _ (a.smooth i)

theorem entry (p : Idx × Fin 3) (v : Fin n → P) :
    iteratedFDeriv ℝ n (contact f u) 0 v p =
      iteratedFDeriv ℝ n (fun x => contact f u x p) 0 v := by
  let L := (ContinuousLinearMap.proj p : ContactData →L[ℝ] ℝ)
  rw [show (fun x => contact f u x p) = L ∘ contact f u from rfl,
    L.iteratedFDeriv_comp_left a.regular (by simp)]
  rfl

include b

theorem difference (he : SameJet f g n)
    (h : ∀ i, ∀ m < n, iteratedFDeriv ℝ m (u i) 0 = iteratedFDeriv ℝ m (w i) 0)
    (v : Fin n → P) :
    iteratedFDeriv ℝ n (contact f u) 0 v - iteratedFDeriv ℝ n (contact g w) 0 v =
      tangent g (delta u w v) + slopes (highest f g u v) := by
  funext p
  rw [Pi.sub_apply,a.entry,b.entry,Pi.add_apply]
  rcases p with ⟨i,j⟩
  fin_cases j
  · exact (add_zero _).symm
  · have hd := graph_difference (a.graph i) (b.graph i) (a.smooth i) (b.smooth i)
      (a.base i) (b.base i) (fun m hm => he i m hm.le) (h i) v
    rw [he i n le_rfl,sub_self,zero_mul] at hd
    exact hd
  have hd := graph_difference (a.slope_smooth i) (b.slope_smooth i) (a.smooth i) (b.smooth i)
    (a.base i) (b.base i) (fun m hm => by
      rw [← iteratedDeriv_succ',← iteratedDeriv_succ']; exact he i _ hm) (h i) v
  rw [← iteratedDeriv_succ',← iteratedDeriv_succ'] at hd
  rw [show deriv (deriv (g i)) = iteratedDeriv 2 (g i) by
    rw [show 2 = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]] at hd
  exact hd

end RegularSurface
end MinkowskiBilliard.V3.Planar

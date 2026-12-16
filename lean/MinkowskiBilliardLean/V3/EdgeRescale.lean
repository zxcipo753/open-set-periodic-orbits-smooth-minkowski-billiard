module

public import MinkowskiBilliardLean.V3.EdgeRemainder

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

namespace Face
variable (p : Face)
def size (i : ℕ) := |p.t i|+|p.η i|
theorem sp (i : ℕ) : 0 < p.size i := add_pos_of_pos_of_nonneg (abs_pos.mpr (p.nt i)) (abs_nonneg _)
end Face

structure Scale extends Face where
  d : ℝ
  j : ℝ
  td : Tendsto (fun i => t i / toFace.size i) along (𝓝 d)
  tj : Tendsto (fun i => toFace.η i / toFace.size i) along (𝓝 j)
  nonzero : |d|+|j| = 1

theorem normLimit {x y : ℕ → ℝ} (hy : ∀ i, 0 < y i) (h : ∀ i, |x i| ≤ y i) :
    ∃ a, Tendsto (fun i => x i / y i) along (𝓝 a) := by
  obtain ⟨a,-,ha⟩ := compact_limit (isCompact_Icc (a := (-1:ℝ)) (b := 1)) (fun i => x i/y i)
    (fun i => abs_le.mp (by rw [abs_div,abs_of_pos (hy i),div_le_one (hy i)];exact h i))
  exact ⟨a,ha⟩

theorem Face.rescale (p : Face) : ∃ r : Scale, r.toFace = p := by
  obtain ⟨d,hd⟩ := normLimit (x := p.t) p.sp (fun i => le_add_of_nonneg_right (abs_nonneg _))
  obtain ⟨j,hj⟩ := normLimit (x := p.η) p.sp (fun i => le_add_of_nonneg_left (abs_nonneg _))
  refine ⟨⟨p,d,j,hd,hj,lim_eq (hd.abs.add hj.abs) tendsto_const_nhds ?_⟩,rfl⟩
  intro i
  rw [abs_div,abs_div,abs_of_pos (p.sp i),← add_div]
  exact div_self (p.sp i).ne'

def D1 (f : Ang → ℝ) (q v : Ang) := fderiv ℝ f q v
def D2 (f : Ang → ℝ) (q v : Ang) := fderiv ℝ (fderiv ℝ f) q v v
def Bend (f : Ang → ℝ) (q v : Ang) (a : ℝ) := D2 f q v + a*D1 f q ez
namespace Scale
variable (p : Scale)
def k0 := p.j*(2-3*p.tau)
def k1 := p.j*(2*p.b-4)
def m1 := -24*p.tau*p.d

theorem valE : Tendsto (fun i => p.E i (p.q i) / p.t i / p.size i) along (𝓝 p.k0) := by
  have h := (p.valueR.mul p.td).add (p.tj.mul ((tendsto_const_nhds (x := (2:ℝ))).sub
    ((tendsto_const_nhds (x := (3:ℝ))).mul p.frac)))
  rw [zero_mul,zero_add] at h
  apply h.congr'
  filter_upwards with i
  have ht := p.nt i
  have hs := (p.sp i).ne'
  simp only [Face.rem,linEq,X,Y,Z,Face.q,pt]
  field_simp; ring

theorem de {u : ℕ → Ang} {v : Ang} (hv : Tendsto u along (𝓝 v)) :
    Tendsto (fun i => D1 (p.E i) (p.q i) (u i) / p.size i) along (𝓝 (p.j*lin v)) := by
  have h := ((app p.gradR hv).mul p.td).add (p.tj.mul ((lin.continuous.tendsto _).comp hv))
  rw [zero_apply,zero_mul,zero_add] at h
  apply h.congr'
  filter_upwards [(tendsto_id.prodMk p.qlim).eventually p.smoothE.smooth] with i hi
  change DifferentiableAt ℝ (p.E i) (p.q i) at hi
  have he : fderiv ℝ (p.rem i) (p.q i) = fderiv ℝ (p.E i) (p.q i) - p.η i • lin :=
    (hi.hasFDerivAt.sub (lin.hasFDerivAt.const_smul (p.η i))).fderiv
  have ht := p.nt i
  have hs := (p.sp i).ne'
  rw [he,smul_apply,sub_apply,smul_apply,smul_eq_mul,smul_eq_mul,comp_apply,D1]
  field_simp;ring

theorem deV : Tendsto (fun i => D1 (p.E i) (p.q i) (p.Vv i) / p.size i) along (𝓝 p.k1) := by
  have h := p.de p.vlim
  rwa [show p.j*lin p.V0 = p.k1 by rw [linEq];unfold k1 Face.V0 vel X Y Z;dsimp;ring] at h
theorem deY : Tendsto (fun i => D1 (p.E i) (p.q i) ey / p.size i) along (𝓝 (p.j*2)) := by
  have h := p.de (tendsto_const_nhds (x := ey))
  rwa [show lin ey = 2 by norm_num [linEq,ey,Y,Z,X]] at h
theorem dmV : Tendsto (fun i => D1 (p.M i) (p.q i) (p.Vv i) / p.size i) along (𝓝 p.m1) := by
  apply (p.firstM.mul p.td).congr'
  filter_upwards with i
  rw [D1,← mul_div_assoc,div_mul_cancel₀ _ (p.nt i)]

theorem bendM {a : ℕ → ℝ} (ha : Tendsto a along (𝓝 0)) :
    Tendsto (fun i => Bend (p.M i) (p.q i) (p.Vv i) (a i)) along (𝓝 (-48)) := by
  have h := (app (app (p.smoothM.next.slope.onSeq p.qlim) p.vlim) p.vlim).add
    (ha.mul (app p.dM (tendsto_const_nhds (x := ez))))
  rw [basicHess (show X p.q0 = 0 from rfl) (show Z p.q0 = 0 from rfl),zero_mul,add_zero] at h
  norm_num [Face.V0,vel,X,Z] at h
  exact h

theorem bendE {a : ℕ → ℝ} (ha : Tendsto a along (𝓝 0)) :
    Tendsto (fun i => Bend (p.E i) (p.q i) (p.Vv i) (a i)) along (𝓝 0) := by
  have h := (app (app (p.smoothE.next.slope.onSeq p.qlim) p.vlim) p.vlim).add
    (ha.mul (app (p.smoothE.slope.onSeq p.qlim) (tendsto_const_nhds (x := ez))))
  rw [p.zzE,zero_apply,zero_apply,zero_mul,zero_add] at h
  exact h
end Scale

end MinkowskiBilliard.V3.Triangle.Regular.Edge

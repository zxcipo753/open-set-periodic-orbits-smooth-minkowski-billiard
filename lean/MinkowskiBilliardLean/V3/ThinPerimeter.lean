module

public import MinkowskiBilliardLean.V3.ThinCancellation
public import MinkowskiBilliardLean.V3.ThinWallJet
public import MinkowskiBilliardLean.V3.ThinOrbit

/-! The perimeter along any straight line in the original three wall charts. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



theorem edge {F : Gauge 2} {x : ℝ → E} {u : E} {l L : ℝ}
    (hF : SmoothNorm F) (hs : ContDiffAt ℝ ∞ x 0) (hx : x 0 = u)
    (hu : F u = L) (hp : 0 < L) (hg : ∀ᶠ t in 𝓝 u, F t ^ 2 = quad l t) :
    ContDiffAt ℝ ∞ (F ∘ x) 0 ∧ F (x 0) = L ∧
    ∀ᶠ t in 𝓝 0, F (x t)^2 = quad l (x t) := by
  have hn : x 0 ≠ 0 := by intro e; rw [← hx,e,map_zero] at hu; exact hp.ne hu
  have ht := hs.continuousAt.tendsto
  rw [hx] at ht
  exact ⟨(hF.2.2 _ hn).1.comp 0 hs,by rw [hx,hu],ht.eventually hg⟩

structure Charts (S : Scene) where
  A : Wall S.Ω (a S.s)
  B : Wall S.Ω b
  C : Wall S.Ω (c S.s)

namespace Charts
variable {S : Scene} (P : Charts S)

def cost := length S.F P.A P.B P.C
def α (q : Three 2) := X (speed P.A q.1)
def β (q : Three 2) := Y (speed P.B q.2.1)
def γ (q : Three 2) := X (speed P.C q.2.2)
def test (q : Three 2) := linear S.s (P.α q) (P.β q) (P.γ q)

theorem smooth : ContDiffAt ℝ ∞ P.cost 0 :=
  length_smooth S.smooth S.abStep S.bcStep S.caStep P.A P.B P.C

theorem eval (q : Three 2) :
    ∃ l m n, J (fun t : ℝ => P.cost (t • q)) l m (factor S.s * P.test q ^ 2) n ∧
      (P.test q = 0 → n = 0) := by
  let f := path P.A q.1
  let g := path P.B q.2.1
  let h := path P.C q.2.2
  have hf := pathS P.A q.1
  have hg := pathS P.B q.2.1
  have hh := pathS P.C q.2.2
  obtain ⟨A,D,h₁,h₂⟩ := side_path S.small P.A q.1 S.ha (leftA _) (normalA _)
  obtain ⟨B,E',h₃,h₄⟩ := tip_path P.B q.2.1 S.hb
  obtain ⟨C,G,h₅,h₆⟩ := side_path S.small P.C q.2.2 S.hc (leftC _) (normalC _)
  obtain ⟨hs₁,hv₁,he₁⟩ := edge (x := fun t => g t - f t) S.smooth (hg.sub hf)
    (by simp only [g,f,start,ab]) S.fit.unitV one_pos S.fit.1
  obtain ⟨hs₂,hv₂,he₂⟩ := edge (x := fun t => h t - g t) S.smooth (hh.sub hg)
    (by simp only [h,g,start,bc]) S.fit.unitW one_pos S.fit.2.1
  have hv : S.F (a S.s-c S.s) = 2*S.s := by
    rw [ca,map_smul_eq_mul,Real.norm_of_nonneg (by linarith [S.small.1] : 0 ≤ 2*S.s),
      S.fit.unitZ,mul_one]
  obtain ⟨hs₃,hv₃,he₃⟩ := edge (x := fun t => f t - h t) S.smooth (hf.sub hh)
    (by simp only [f,h,start]) hv (by linarith [S.small.1]) (S.fit.vertical S.small)
  have j₁ := long_length (f := fun t => S.F (g t - f t)) hs₁ hv₁ h₁ h₂ h₄ h₃ (by
    filter_upwards [he₁] with t ht
    simp only [f,g,quad,map_sub,one_mul] at ht ⊢
    exact ht)
  have h₃' : J (fun t => -1*Y (g t)) 0 (-(P.β q)) (-B) (-E') := by
    simpa only [mul_zero,neg_one_mul] using! h₃.scale (-1)
  have h₄' : J (fun t => X (g t)) (1/2) 0 (-p S.s*(-P.β q)^2) (-2*p S.s*(-P.β q)*(-B)) := by
    unfold β
    exact h₄.replace rfl rfl (by ring) (by ring)
  have j₂ := long_length (f := fun t => S.F (h t - g t)) hs₂ hv₂ h₅ h₆ h₄' h₃' (by
    filter_upwards [he₂] with t ht
    simp only [g,h,quad,map_sub,neg_one_mul] at ht ⊢
    rw [ht];ring)
  have j₃ := short_length (f := fun t => S.F (f t - h t)) S.small hs₃ hv₃ h₁ h₂ h₅ h₆ (by
    filter_upwards [he₃] with t ht
    simp only [f,h,quad,map_sub,one_mul,neg_one_mul] at ht ⊢
    rw [ht];ring)
  have hj := (j₁.add j₂).add j₃
  unfold β at hj
  rw [square S.small] at hj
  exact ⟨_,_,_,hj,cube S.small _ _ _ _ _ _ _ _ _⟩

end Charts

end MinkowskiBilliard.V3.Triangle.Isosceles

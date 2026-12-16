module

public import MinkowskiBilliardLean.V3.ThinContacts
public import MinkowskiBilliardLean.V3.ThirdIdentities

/-! Cubic Taylor coefficients of arbitrary wall parametrizations at the three vertices. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



variable {Ω : Set E} {u : E} {s i : ℝ}

def path (W : Wall Ω u) (q : U 2) (t : ℝ) := W.pt (t • q)
def speed (W : Wall Ω u) (q : U 2) := fderiv ℝ W.pt 0 q

theorem start (W : Wall Ω u) (q : U 2) : path W q 0 = u := by rw [path,zero_smul,W.base]

theorem lineD {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] (q : D) :
    HasDerivAt (fun t : ℝ => t • q) q 0 := by
  simpa only [one_smul] using! (hasDerivAt_id' (0:ℝ)).smul_const q

theorem pathD (W : Wall Ω u) (q : U 2) : HasDerivAt (path W q) (speed W q) 0 := by
  have h := (W.smooth.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have ht : HasFDerivAt W.pt (fderiv ℝ W.pt 0) ((0:ℝ) • q) := by rwa [zero_smul]
  exact ht.comp_hasDerivAt (f := fun t : ℝ => t • q) 0 (lineD q)

theorem pathS (W : Wall Ω u) (q : U 2) : ContDiffAt ℝ ∞ (path W q) 0 :=
  (show ContDiffAt ℝ ∞ W.pt ((0:ℝ) • q) by rw [zero_smul]; exact W.smooth.self_of_nhds.1).comp
    (f := fun t : ℝ => t • q) 0 (contDiffAt_id.smul contDiffAt_const)

theorem path_zero {g : E → ℝ} (W : Wall Ω u) (q : U 2) (hg : Defining Ω u g) :
    ∀ᶠ t in 𝓝 0, g (path W q t) = 0 := by
  have ht : Tendsto (path W q) (𝓝 0) (𝓝 u) := by
    simpa only [start] using (pathD W q).continuousAt.tendsto
  have hl : Tendsto (fun t : ℝ => t • q) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using (lineD q).continuousAt.tendsto
  filter_upwards [ht.eventually (Defining.frontier_iff hg),hl.eventually W.smooth] with t h h'
  exact h.mp h'.2

theorem side_path (hs : Small s) (W : Wall Ω u) (q : U 2) (hg : Defining Ω u (side s i))
    (hl : left u = 0) (hn : normal s i u = 0) :
    let α := X (speed W q)
    ∃ A B, J (fun t => X (path W q t)) (-1/2) α A B ∧
      J (fun t => i * Y (path W q t)) (-s) (-(1-s)*α) ((1-s)*(α^2/2-A)) ((1-s)*(α*A-B)) := by
  let f := path W q
  have hX := jets (X.contDiff.contDiffAt.comp 0 (pathS W q))
  have hd := (X.hasFDerivAt.comp_hasDerivAt 0 (pathD W q)).deriv
  have he : X (path W q 0) = -1/2 := by rw [start];unfold left at hl;linarith
  rw [hd,comp_apply,he] at hX
  let A := deriv (deriv (X ∘ f)) 0 / 2
  let B := deriv (deriv (deriv (X ∘ f))) 0 / 6
  let α := X (speed W q)
  have hL : J (fun t => left (f t)) 0 α A B := by
    apply (hX.add (J.const (1/2))).replace <;> ring
  have hN := implicit_wall (l := -2) (m := 1) (by norm_num) hL
    ((smoothN s i).contDiffAt.comp 0 (pathS W q)) (by rw [comp_apply,start,hn]) (path_zero W q hg)
  refine ⟨A,B,hX,?_⟩
  have hx := (((hN.sub hL).scale (1-s)).sub (J.const s)).congr
    (g := fun t => i * Y (path W q t)) (by
      filter_upwards with t
      simp only [comp_apply,normal,f,add_sub_cancel_left,mul_div_cancel₀ _ hs.sp.ne',add_sub_cancel_right])
  apply hx.replace <;> ring

theorem tip_path (W : Wall Ω b) (q : U 2) (hg : Defining Ω b (tip s)) :
    let β := Y (speed W q)
    ∃ A B, J (fun t => Y (path W q t)) 0 β A B ∧
      J (fun t => X (path W q t)) (1/2) 0 (-p s*β^2) (-2*p s*β*A) := by
  have hY := jets (Y.contDiff.contDiffAt.comp 0 (pathS W q))
  have hd := (Y.hasFDerivAt.comp_hasDerivAt 0 (pathD W q)).deriv
  rw [hd,comp_apply,start,show Y b = 0 by rfl] at hY
  have hs : ContDiffAt ℝ ∞ (right ∘ path W q) 0 :=
    (X.contDiff.contDiffAt.sub contDiffAt_const).comp 0 (pathS W q)
  have hn := implicit_wall (l := 1) (m := p s) (by norm_num) hY hs
    (by rw [comp_apply,start,right,b,px,sub_self]) (path_zero W q hg)
  refine ⟨_,_,hY,?_⟩
  have hh := hn.add (J.const (1/2))
  simpa only [comp_apply,right,sub_add_cancel,zero_add,add_zero,div_one] using! hh

end MinkowskiBilliard.V3.Triangle.Isosceles

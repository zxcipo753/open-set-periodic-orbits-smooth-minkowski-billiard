module

public import MinkowskiBilliardLean.V3.PlanarElimination

/-! A planar curvature expression using only chord Hessians, tangent lines and the impulse. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {r : ℕ} {Ω : Set (V 2)} {F : Gauge 2} {a b c : State 2}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two 2 → U 2}

def geometricRatio (F : Gauge 2) {i j k : V 2} (A : Wall Ω i) (B : Wall Ω j) (C : Wall Ω k)
    (Z : Two 2 → U 2) (v : V 2) (y : U 2) : ℝ :=
  let X := H F (B.pt y - i)
  let Y := H F (C.pt (Z (0,y)) - B.pt y)
  let W := H F (i - C.pt (Z (0,y)))
  let T := tangentField A 1 0
  let S := tangentField B 1 y
  let D := tangentField C 1 (Z (0,y))
  (W T T + X T T + W D T * X T S / Y D S) / impulse F A B C (graph Z) (0,y) v

theorem geometric_jet (hF : SmoothNorm F) (hΩ : Domain Ω)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (h : Stationary F A B C (graph Z) 0 (r+1)) :
    let R := geometricRatio F A B C Z c.2
    ContDiffAt ℝ ∞ R 0 ∧ VanishThrough (fun y => R y - R 0) 0 r := by
  let X := fun y => H F (B.pt y - a.1)
  let Y := fun y => H F (C.pt (Z (0,y)) - B.pt y)
  let W := fun y => H F (a.1 - C.pt (Z (0,y)))
  let T := tangentField A 1 0
  let S := tangentField B 1
  let D := fun y => tangentField C 1 (Z (0,y))
  let J := impulse F B C A (rotate 2 ∘ graph Z)
  let G := fun y => fderiv ℝ J (0,y) (1,0) (S y)
  let N := fun y => impulse F A B C (graph Z) (0,y) c.2
  let Q := fun y => Y y (D y) (S y)
  have ht := h.fixed (by decide) hΩ hF ha hb hc
  have hz : Z (0,0) = 0 := congrArg (fun q : Three 2 => q.2.2) h.base
  have hτ : ContDiffAt ℝ ∞ (fun y : U 2 => ((0 : U 2),y)) 0 := contDiffAt_const.prodMk contDiffAt_id
  have hs : ContDiffAt ℝ ∞ (fun y => Z (0,y)) 0 :=
    (show ContDiffAt ℝ ∞ Z 0 from h.smooth.snd.snd).comp (f := fun y => (0,y)) 0 hτ
  have hC : ContDiffAt ℝ ∞ (fun y => C.pt (Z (0,y))) 0 :=
    (show ContDiffAt ℝ ∞ C.pt (Z (0,0)) by rw [hz]; exact C.smooth.self_of_nhds.1).comp
      (f := fun y => Z (0,y)) 0 hs
  have hD : ContDiffAt ℝ ∞ D 0 :=
    (show ContDiffAt ℝ ∞ (tangentField C 1) (Z (0,0)) by rw [hz]; exact tangentField_smooth C 1).comp
      (f := fun y => Z (0,y)) 0 hs
  have hS := tangentField_smooth B 1
  have hY : ContDiffAt ℝ ∞ Y 0 :=
    (H_smooth hF (show C.pt (Z (0,0)) - B.pt 0 ≠ 0 by rw [hz,C.base,B.base]; exact chord_ne hb)).comp
      (f := fun y => C.pt (Z (0,y)) - B.pt y) 0 (hC.sub B.smooth.self_of_nhds.1)
  have hW : ContDiffAt ℝ ∞ W 0 :=
    (H_smooth hF (show a.1 - C.pt (Z (0,0)) ≠ 0 by rw [hz,C.base]; exact chord_ne hc)).comp
      (f := fun y => a.1 - C.pt (Z (0,y))) 0 (contDiffAt_const.sub hC)
  have hJ : ContDiffAt ℝ ∞ J 0 := (h.cycle hF ha hb hc).impulse_smooth hF hb ha
  have hG : ContDiffAt ℝ ∞ G 0 :=
    (((show ContDiffAt ℝ ∞ (fderiv ℝ J) 0 from hJ.fderiv_right (by simp)).comp
      (f := fun y => (0,y)) 0 hτ).clm_apply contDiffAt_const).clm_apply hS
  have hN : ContDiffAt ℝ ∞ N 0 :=
    ((h.impulse_smooth hF ha hc).comp (f := fun y => (0,y)) 0 hτ).clm_apply contDiffAt_const
  have hQ : Q 0 ≠ 0 := by
    unfold Q Y D S
    rw [hz,C.base,B.base]
    exact mixed_scalar_ne hF hΩ hb B C
  apply scalar_jet (K := fixedK F A B C Z c.2 1 1) (G := G) (N := N) (Q := Q)
    (W := fun y => W y (D y) T) (P := fun y => X y T (S y))
    (M := fun y => W y T T + X y T T) (s := fun y => fderiv ℝ Z (0,y) (1,0) 0)
    (ht.smooth 1 1) hG hN ((hY.clm_apply hD).clm_apply hS)
    ((hW.clm_apply hD).clm_apply contDiffAt_const) ht.nonzero.ne' hQ (ht.constant 1 1) (ht.middle 1 1)
  filter_upwards [impulse_variation hF ha hb hc h 1] with y hy
  let t := fderiv ℝ Z (0,y) (1,0) 0
  have hd : thirdMove C Z 1 y = t • D y := by
    unfold thirdMove tangentField
    rw [plane_line (fderiv ℝ Z (0,y) (1,0)),map_smul]
    rfl
  change fderiv ℝ (impulse F A B C (graph Z)) (0,y) (1,0) = W y (T-thirdMove C Z 1 y) + X y T ∧
    fderiv ℝ J (0,y) (1,0) = -(X y T + Y y (thirdMove C Z 1 y)) at hy
  constructor
  · change fderiv ℝ (impulse F A B C (graph Z)) (0,y) (1,0) T / N y = _
    rw [hy.1,hd,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul,sub_add_eq_add_sub]
  change fderiv ℝ J (0,y) (1,0) (S y) = _
  rw [hy.2,hd,map_smul,neg_apply,add_apply,smul_apply,smul_eq_mul]

end MinkowskiBilliard.V3.Triangle

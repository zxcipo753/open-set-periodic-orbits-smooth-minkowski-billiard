module

public import MinkowskiBilliardLean.FamilyInverse

/-! Jointly smooth local support functions. At the round parameter the whole ambient profile is the Euclidean model. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {v : E m} {q : P → U m → E m}

open Shear

open Caps
variable {A : P → E m → U m}

def profile (v : E m) (q : P → U m → E m) (A : P → E m → U m)
    (p : P) (y : E m) :=
  form (q p) (A p y) (v + base v y) + (bowl 1 y - bowl 1 (base v y))

theorem Coordinates.limit (ha : Coordinates v q A) :
    Tendsto (fun z : P × E m => (z.1,A z.1 z.2)) (𝓝 0) (𝓝 0) :=
  continuousAt_fst.tendsto.prodMk_nhds (show Tendsto (uncurry A) (𝓝 0) (𝓝 0) by
    simpa only [uncurry,Prod.fst_zero,Prod.snd_zero,ha.zero] using
      ha.right.self_of_nhds.1.continuousAt.tendsto)

theorem Deform.profile_smooth (h : Deform v q) (ha : Coordinates v q A) :
    ∀ᶠ z in 𝓝 (0:P × E m), ContDiffAt ℝ ∞ (uncurry (profile v q A)) z := by
  filter_upwards [ha.right,ha.limit.eventually h.smooth] with z hz ht
  have hs : ContDiffAt ℝ ∞ (fun y : P × E m => q y.1 (A y.1 y.2)) z :=
    ContDiffAt.comp (g := uncurry q) (f := fun x => (x.1,uncurry A x)) z ht
      (contDiffAt_fst.prodMk hz.1)
  have hb : ContDiffAt ℝ ∞ (fun y : P × E m => base v y.2) z :=
    (base v).contDiff.contDiffAt.comp z contDiffAt_snd
  have hd : ContDiff ℝ ∞ (bowl 1 : E m → ℝ) := bowl_smooth one_pos
  exact (((innerSL ℝ (E := E m)).contDiff.contDiffAt.comp z hs).clm_apply
    (contDiffAt_const.add hb)).add ((hd.contDiffAt.comp z contDiffAt_snd).sub
      (hd.contDiffAt.comp z hb))

theorem unit_slice {y : E m} (hy : height v y = 1) :
    side v y = y-v := by simp [side,coord,base_apply,hy]

theorem Deform.profile_round (h : Deform v q) (ha : Coordinates v q A) :
    profile v q A 0 =ᶠ[𝓝 0] bowl 1 := by
  have ht : Tendsto (fun y : E m => ((0:P),y)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hs : Tendsto (A 0) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt.tendsto.comp (ha.limit.comp ht)
  filter_upwards [ht.eventually ha.right,hs.eventually h.round_support] with y hy he
  have hn : normal v (q 0) (A 0 y) = v + base v y := hy.2
  have hh : height v (v + base v y) = 1 := by rw [map_add,height_base h.unit,unit_height h.unit,add_zero]
  have hu := norm_from_side h.unit (hh.trans_ne one_ne_zero)
  rw [unit_slice hh,add_sub_cancel_left,hh,abs_one,one_mul] at hu
  rw [hn,hu] at he
  rw [profile,he,add_sub_cancel]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem profile_on_cone (hv : ‖v‖ = 1) (p : P) (x : E m) (hx : height v x ≠ 0) :
    height v x * profile v q A p (side v x) = form (q p) (A p (side v x)) x := by
  obtain ⟨h₁,h₂⟩ := scale_side hv hx
  have hh : base v (side v x) = side v x := by rw [base_apply,h₂,zero_smul,sub_zero]
  rw [profile,h₁,hh,sub_self,add_zero,map_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hx,one_mul]

theorem Deform.tendsto_normal (h : Deform v q) :
    Tendsto (fun z : P × U m => normal v (q z.1) z.2) (𝓝 0) (𝓝 v) := by
  simpa only [Prod.fst_zero,Prod.snd_zero,h.normal_zero] using
    h.near.self_of_nhds.2.2.continuousAt.tendsto

theorem Deform.center_limit (h : Deform v q) :
    Tendsto (fun p => normal v (q p) 0) (𝓝 0) (𝓝 v) :=
  h.tendsto_normal.comp (f := fun p => (p,0)) (show Tendsto (fun p : P => (p,(0:U m))) (𝓝 0) (𝓝 0)
    from tendsto_id.prodMk_nhds tendsto_const_nhds)

end Circular
end MinkowskiBilliard

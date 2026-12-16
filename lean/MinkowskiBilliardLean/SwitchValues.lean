module

public import MinkowskiBilliardLean.SwitchJump

/-! Summing the support values over all pairs cancels the transverse spherical transfer and restores the full action deficit. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ}


theorem common_limit : Tendsto (common (m := m)) (𝓝 0) (𝓝 0) :=
  (show Continuous (common (m := m)) by unfold common; fun_prop).tendsto 0

def value (j : J m) (x : Param m) := amplitude j x * f (rate j x)

theorem value_pair (i : K m) (x : Param m) :
    value (i,true) x + value (i,false) x =
      rho i (common x) * (loss false (2*theta i false x) + loss true (2*theta i true x)) := by
  rw [← separation]
  simp only [value,amplitude,rate,sgn,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,
    sub_neg_eq_add,← sub_eq_add_neg]
  ring

theorem deficit_pair (i : K m) : ∀ᶠ x in 𝓝 (0:Param m),
    deficit i true (tuple (i,true) x) + deficit i false (tuple (i,false) x) =
      (value (i,true) x + value (i,false) x) + 2*central m*(1-rho i (common x)) -
        (common x i)^2*transfer i (common x) := by
  filter_upwards [(tuple_limit (i,true)).eventually (deficit_eq i true),
    (tuple_limit (i,false)).eventually (deficit_eq i false)] with x hx hy
  rw [hx,hy,value_pair]
  simp only [theta,tuple_true,tuple_rho,Bool.false_eq_true,↓reduceIte]
  ring

theorem value_total : ∀ᶠ x in 𝓝 (0:Param m),
    ∑ j : J m, deficit j.1 j.2 (tuple j x) = ∑ j, value j x := by
  filter_upwards [eventually_all.mpr (fun i : K m => deficit_pair i),
    common_limit.eventually total_transfer] with x hx ht
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,hx,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [ht,Finset.sum_sub_distrib,add_sub_cancel_right]

namespace Paths

variable (D : Paths m) (Q : D.Edge → E m) (H : Repair m)

def place (a : D.Edge) (x : Param m) :=
  Q a + if a.2.val = 0 then shift a.1 (rate a.1 x) else 0

@[simp] theorem place_zero (a : D.Edge) : D.place Q a 0 = Q a := by simp [place]

theorem place_start (j : J m) (x : Param m) :
    D.place Q (D.start j) x = Q (D.start j) + shift j (rate j x) :=
  congrArg (Q (D.start j) + ·) (ite_eq_left (show (D.start j).2.val = 0 from rfl))

theorem place_flat (a : D.Edge) (ha : a.2.val ≠ 0) (x : Param m) : D.place Q a x = Q a := by
  rw [place,ite_eq_right ha,add_zero]

theorem place_smooth (a : D.Edge) :
    ∀ᶠ x in 𝓝 (0:Param m), ContDiffAt ℝ ∞ (D.place Q a) x := by
  filter_upwards [rate_smooth a.1] with x hx
  unfold place
  split
  · exact contDiffAt_const.add ((shift_smooth _).contDiffAt.comp _ hx)
  exact contDiffAt_const

def contribution (x : Param m) (a : D.Edge) := inner ℝ (D.jump H a x) (D.place Q a x - Q a)

theorem contribution_block (j : J m) : ∀ᶠ x in 𝓝 (0:Param m),
    ∑ k : Fin (D.count j), D.contribution Q H x ⟨j,k⟩ = value j x := by
  filter_upwards [D.jump_start H j] with x hx
  rw [Fintype.sum_eq_single (⟨0,D.pos j⟩ : Fin (D.count j))]
  · change D.contribution Q H x (D.start j) = _
    rw [contribution,place_start,add_sub_cancel_left,hx,real_inner_smul_left,(shift_support _ _).1]
    rfl
  intro k hk
  have h : (⟨j,k⟩ : D.Edge).2.val ≠ 0 := fun he => hk (Fin.ext he)
  rw [contribution,place_flat _ _ _ h,sub_self,inner_zero_right]

theorem contribution_total : ∀ᶠ x in 𝓝 (0:Param m),
    ∑ a, D.contribution Q H x a = ∑ j, value j x := by
  filter_upwards [eventually_all.mpr (D.contribution_block Q H)] with x hx
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun j _ => hx j

variable {D : Paths m} {Q : D.Edge → E m} {p : Control} {n : ℕ} {L : D.Edge → ℝ}

theorem Sound.constant (h : D.Sound p n) (hb : D.Balanced L Q) (hz : ZeroJet (D.corrected L)) :
    ∀ᶠ x in 𝓝 (0:Param m),
      action D.step (fun a => Assembly.pull D.label (form ∘ D.patch (D.corrected L)) a x)
        (fun a => D.place Q a x) = D.base (D.corrected L) 0 Q := by
  filter_upwards [h.base_cost hb hz,D.contribution_total Q (D.corrected L),value_total]
    with x hx he ht
  rw [action_shift _ _ Q]
  simp only [pull_jump,innerSL_apply_apply]
  change D.base (D.corrected L) x Q + (∑ a, D.contribution Q (D.corrected L) x a) = _
  rw [hx,he,ht,sub_add_cancel]

end Paths

end Circular
end MinkowskiBilliard

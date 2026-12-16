module

public import MinkowskiBilliardLean.SmallChanges

/-! An exact prescribed-length factorization. Expansion and contraction sandwich one conjugated nonlinear change. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ}


def half (n : ℕ) := (n-1)/2
def control (n : ℕ) : Control :=
  ((√(half n : ℝ))⁻¹,exp (-√(half n : ℝ)),(half n : ℝ)⁻¹)
def schedule (n : ℕ) : List Move :=
  List.replicate (half n) .grow ++ [.bend] ++ List.replicate (half n) .shrink ++
    List.replicate (n-(2*half n+1)) .idle

theorem length_schedule {n : ℕ} (h : 0 < n) : (schedule n).length = n := by
  simp [schedule,half]; omega

theorem control_limit : Tendsto control atTop (𝓝 0) := by
  have hh : Tendsto half atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2*b+1)] with n hn
    unfold half; omega
  have hc : Tendsto (fun n => (half n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hh
  have hs := tendsto_sqrt_atTop.comp hc
  exact (tendsto_inv_atTop_zero.comp hs).prodMk_nhds
    ((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hs)).prodMk_nhds
      (tendsto_inv_atTop_zero.comp hc))

def run (i : K m) (b : Bool) (p : Control) (ws : List Move) (u : U m) : U m :=
  ws.foldl (fun y w => changeSlot i b w p y) u

theorem run_append (i : K m) (b : Bool) (p : Control) (ws vs : List Move) (u : U m) :
    run i b p (ws ++ vs) u = run i b p vs (run i b p ws u) :=
  List.foldl_append

theorem run_regular (i : K m) (b : Bool) {p : Control}
    (h : ∀ w, Regular (changeSlot i b w p)) (ws : List Move) : Regular (run i b p ws) := by
  induction ws with
  | nil => exact reg_id
  | cons w ws ih => exact ih.comp (h w)

theorem run_dilations (i : K m) (b : Bool) (p : Control) (w : Move) (k : ℕ)
    (ha : ∀ a u, multiplier i b w p (dilate i a u) = multiplier i b w p u) (u : U m) :
    run i b p (List.replicate k w) u = dilate i (multiplier i b w p u ^ k) u := by
  induction k generalizing u with
  | zero => simp [run]
  | succ k ih =>
    rw [List.replicate_succ]
    change run i b p (List.replicate k w) (changeSlot i b w p u) = _
    rw [ih,changeSlot,adjust,ha,dilate_mul,pow_succ]

theorem run_grow (i : K m) (b : Bool) (p : Control) (k : ℕ) (u : U m) :
    run i b p (List.replicate k .grow) u = dilate i (exp (k*p.1)) u := by
  rw [run_dilations _ _ _ _ _ (by intros; rfl),multiplier,exp_nat_mul]

theorem run_shrink (i : K m) (b : Bool) (p : Control) (k : ℕ) (u : U m) :
    run i b p (List.replicate k .shrink) u =
      dilate i (exp (k*(-p.1 + p.2.2 * log (slope i b u)))) u := by
  rw [run_dilations _ _ _ _ _ (by intros; simp only [multiplier,slope_same]),multiplier,exp_nat_mul]

theorem run_idle (i : K m) (b : Bool) (p : Control) (k : ℕ) (u : U m) :
    run i b p (List.replicate k .idle) u = u := by
  rw [run_dilations _ _ _ _ _ (by intros; rfl),multiplier,one_pow,dilate_one]

theorem exact_run (i : K m) (b : Bool) {n : ℕ} (hn : 3 ≤ n) :
    run i b (control n) (schedule n) =ᶠ[𝓝 0] target i b := by
  have hk : 0 < half n := by unfold half; omega
  have hk' : 0 < (half n : ℝ) := by exact_mod_cast hk
  have he : (half n:ℝ) * (control n).1 = √(half n:ℝ) := by
    change (half n:ℝ) * (√(half n:ℝ))⁻¹ = _
    rw [← div_eq_mul_inv,div_eq_iff (sqrt_pos.mpr hk').ne',← sq,sq_sqrt hk'.le]
  have hc : (half n:ℝ) * (control n).2.2 = 1 := mul_inv_cancel₀ hk'.ne'
  filter_upwards [slope_near i b] with u hu
  rw [schedule,run_append,run_idle,run_append,run_shrink,run_append,run_grow,he]
  simp only [show ∀ v, run i b (control n) [.bend] v = changeSlot i b .bend (control n) v
    from fun _ => rfl,changeSlot,adjust,multiplier,slope_same,dilate_mul]
  rw [mul_add,mul_neg,he,← mul_assoc (half n:ℝ) (control n).2.2,hc,one_mul,exp_add,exp_log hu.2,
    show (control n).2.1 = exp (-√(half n:ℝ)) from rfl,exp_neg,inv_mul_cancel₀ (exp_pos _).ne',
    dilate_one,target,adjust]
  congr 1
  have h₁ := hu.2.ne'
  have h₂ := (exp_pos (√(half n:ℝ))).ne'
  field_simp

end Circular
end MinkowskiBilliard

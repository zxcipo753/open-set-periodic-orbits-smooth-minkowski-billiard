module

public import MinkowskiBilliardLean.SphericalSlot

/-! Transfer the transverse spherical losses to the common tuple. This leaves a positive coefficient on the distinguished slot alone. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ}


def central (m : ℕ) : ℝ := 1/(4*((m:ℝ)+1))
def transfer (i : K m) (u : U m) :=
  2*central m * ∑ j ∈ Finset.univ.erase i, 1/(1+rho j u)
def factor (i : K m) (b : Bool) (u : U m) :=
  coeff b (ratio i u) / rho i u - (if b then transfer i u else 0)
def deficit (i : K m) (b : Bool) (u : U m) :=
  central m * (1 - rho i u) + (u i)^2 * factor i b u

theorem central_pos (m : ℕ) : 0 < central m := by unfold central; positivity

theorem transfer_zero (i : K m) : transfer i 0 = central m * ((m-1:ℕ):ℝ) := by
  simp only [transfer,rho_zero,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem factor_pos (i : K m) (b : Bool) : 0 < factor i b 0 := by
  rw [factor,ratio_zero,coeff_zero,rho_zero,div_one,transfer_zero]
  cases b
  · norm_num
  have hle : ((m-1:ℕ):ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.sub_le _ _
  simp only [↓reduceIte,central]
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem transfer_smooth (i : K m) : ∀ᶠ u in 𝓝 (0:U m), ContDiffAt ℝ ∞ (transfer i) u := by
  filter_upwards [eventually_all.mpr (fun j : K m => rho_near j)] with u h
  apply contDiffAt_const.mul
  apply ContDiffAt.sum
  intro j _
  exact contDiffAt_const.div (contDiffAt_const.add (h j).1) (add_pos one_pos (h j).2.1).ne'

theorem factor_smooth (i : K m) (b : Bool) :
    ∀ᶠ u in 𝓝 (0:U m), ContDiffAt ℝ ∞ (factor i b) u := by
  filter_upwards [rho_near i,ratio_smooth i,(ratio_limit i).eventually (coeff_law b),
    transfer_smooth i] with u hr hs hc ht
  apply ((hc.1.comp _ hs).div hr.1 hr.2.1.ne').sub
  cases b
  · exact contDiffAt_const
  exact ht

theorem deficit_eq (i : K m) (b : Bool) :
    ∀ᶠ u in 𝓝 (0:U m), deficit i b u = central m * (1 - rho i u) +
      rho i u * loss b (2*angle i u) - (if b then (u i)^2 * transfer i u else 0) := by
  filter_upwards [rho_near i,(ratio_limit i).eventually (coeff_law b)] with u hr hc
  have hp := hr.2.1.ne'
  rw [deficit,factor,angle,mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0),hc.2,ratio]
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> field_simp <;> ring

theorem pair_correction (i j : K m) (u : U m) :
    (if j = i then (0:ℝ) else (u i)^2*(1/(1+rho j u))) =
    (if i = j then (0:ℝ) else (u i)^2)/(1+rho j u) := by
  by_cases h : i = j
  · simp [h]
  simp [h,Ne.symm h,div_eq_mul_inv]

theorem total_transfer :
    ∀ᶠ u in 𝓝 (0:U m), ∑ i, (u i)^2 * transfer i u =
      2*central m * ∑ j, (1 - rho j u) := by
  filter_upwards [eventually_all.mpr (fun j : K m => rho_near j)] with u h
  have hr (j : K m) : passive j u / (1+rho j u) = 1-rho j u := by
    rw [div_eq_iff (add_pos one_pos (h j).2.1).ne']
    nlinarith [(h j).2.2]
  simp only [transfer,← Finset.filter_ne',Finset.sum_filter,ite_not]
  simp only [mul_left_comm ((u _)^2) (2*central m),← Finset.mul_sum]
  congr 1
  simp only [Finset.mul_sum,mul_ite,mul_zero,pair_correction]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hr,passive,← Finset.sum_div]
  simp only [← Finset.filter_ne',Finset.sum_filter,ite_not]

end Circular
end MinkowskiBilliard

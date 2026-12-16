module

public import MinkowskiBilliardLean.CircularLoss
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Spherical coordinates with a single distinguished slot and a shared transverse radius. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real


abbrev K (m : ℕ) := Fin m
abbrev U (m : ℕ) := K m → ℝ
abbrev E (m : ℕ) := V (m+1)

variable {m : ℕ}

def norm2 (u : U m) := ∑ j, (u j)^2
def radial (u : U m) := √(1 - norm2 u)
def passive (i : K m) (u : U m) := ∑ j ∈ Finset.univ.erase i, (u j)^2
def rho (i : K m) (u : U m) := √(1 - passive i u)
def ratio (i : K m) (u : U m) := u i / rho i u
def angle (i : K m) (u : U m) := arcsin (ratio i u) / 2

@[simp] theorem norm2_zero : norm2 (0:U m) = 0 := by simp [norm2]
@[simp] theorem passive_zero (i : K m) : passive i 0 = 0 := by simp [passive]
@[simp] theorem radial_zero : radial (0:U m) = 1 := by simp [radial]
@[simp] theorem rho_zero (i : K m) : rho i 0 = 1 := by simp [rho]
@[simp] theorem ratio_zero (i : K m) : ratio i 0 = 0 := by simp [ratio]
@[simp] theorem angle_zero (i : K m) : angle i 0 = 0 := by simp [angle]

theorem split_norm (i : K m) (u : U m) : norm2 u = passive i u + (u i)^2 :=
  (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm

theorem rho_same (i : K m) {u w : U m} (h : ∀ j, j ≠ i → u j = w j) :
    rho i u = rho i w := by
  have he : passive i u = passive i w := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [h j (Finset.mem_erase.mp hj).1]
  rw [rho,rho,he]

theorem passive_smooth (i : K m) : ContDiff ℝ ∞ (passive i) := by unfold passive; fun_prop
theorem norm2_smooth : ContDiff ℝ ∞ (norm2 (m := m)) := by unfold norm2; fun_prop

theorem radial_near : ∀ᶠ u : U m in 𝓝 0, ContDiffAt ℝ ∞ radial u ∧ 0 < radial u ∧
    (radial u)^2 = 1 - norm2 u := by
  have hs := (contDiff_const (c := (1:ℝ))).sub (norm2_smooth (m := m))
  filter_upwards [hs.continuous.continuousAt.eventually (lt_mem_nhds
    (show 0 < 1 - norm2 (0:U m) by simp))] with u hu
  exact ⟨hs.contDiffAt.sqrt hu.ne',Real.sqrt_pos.mpr hu,sq_sqrt hu.le⟩

theorem rho_near (i : K m) :
    ∀ᶠ u in 𝓝 (0:U m), ContDiffAt ℝ ∞ (rho i) u ∧ 0 < rho i u ∧
      (rho i u)^2 = 1 - passive i u := by
  have hs := (contDiff_const (c := (1:ℝ))).sub (passive_smooth i)
  filter_upwards [hs.continuous.continuousAt.eventually (lt_mem_nhds
    (show 0 < 1 - passive i 0 by simp))] with u hu
  exact ⟨hs.contDiffAt.sqrt hu.ne',Real.sqrt_pos.mpr hu,sq_sqrt hu.le⟩

theorem ratio_smooth (i : K m) : ∀ᶠ u in 𝓝 (0:U m), ContDiffAt ℝ ∞ (ratio i) u := by
  filter_upwards [rho_near i] with u hu
  exact (show ContDiffAt ℝ ∞ (fun y : U m => y i) u by fun_prop).div hu.1 hu.2.1.ne'

theorem ratio_limit (i : K m) : Tendsto (ratio i) (𝓝 0) (𝓝 0) := by
  simpa only [ratio_zero] using (ratio_smooth i).self_of_nhds.continuousAt.tendsto

theorem angle_near (i : K m) :
    ∀ᶠ u in 𝓝 (0:U m), ContDiffAt ℝ ∞ (angle i) u ∧
      rho i u * sin (2*angle i u) = u i ∧ rho i u * cos (2*angle i u) = radial u := by
  filter_upwards [rho_near i,radial_near,ratio_smooth i,(ratio_limit i).eventually
    (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1))] with u hr hd hg h
  have ha : ContDiffAt ℝ ∞ arcsin (ratio i u) := contDiffAt_arcsin h.1.ne' h.2.ne
  have hx : 2*angle i u = arcsin (ratio i u) := by unfold angle; ring
  refine ⟨(ha.comp _ hg).div_const _,?_,?_⟩
  · rw [hx,sin_arcsin h.1.le h.2.le,ratio,mul_div_cancel₀ _ hr.2.1.ne']
  rw [hx,cos_arcsin]
  have hn : 0 ≤ 1 - (ratio i u)^2 := by nlinarith [h.1,h.2]
  rw [← sq_eq_sq₀ (mul_nonneg hr.2.1.le (sqrt_nonneg _)) hd.2.1.le,mul_pow,sq_sqrt hn,hd.2.2,
    split_norm i,ratio,div_pow,mul_sub,mul_one,mul_div_cancel₀ _ (pow_ne_zero _ hr.2.1.ne'),
    hr.2.2]
  ring

end Circular
end MinkowskiBilliard

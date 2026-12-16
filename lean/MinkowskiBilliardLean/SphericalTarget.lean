module

public import MinkowskiBilliardLean.CircularTransfer
public import MinkowskiBilliardLean.LocalInversion

/-! A change of just one coordinate realizes each full spherical deficit, in every finite dimension. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ}


def dilate (i : K m) (a : ℝ) (u : U m) : U m := fun j => if j = i then a*u i else u j
def adjust (i : K m) (a : U m → ℝ) (u : U m) := dilate i (a u) u

@[simp] theorem dilate_self (i : K m) (a : ℝ) (u : U m) : dilate i a u i = a*u i := ite_eq_left rfl
theorem dilate_other {i j : K m} (h : j ≠ i) (a : ℝ) (u : U m) : dilate i a u j = u j := ite_eq_right h
@[simp] theorem dilate_zero (i : K m) (a : ℝ) : dilate i a 0 = 0 := by
  ext j; simp [dilate]
@[simp] theorem dilate_one (i : K m) (u : U m) : dilate i 1 u = u := by
  ext j; by_cases h : j = i <;> simp [dilate,h]

@[simp] theorem adjust_zero (i : K m) (a : U m → ℝ) : adjust i a 0 = 0 := dilate_zero _ _

theorem dilate_mul (i : K m) (a c : ℝ) (u : U m) :
    dilate i a (dilate i c u) = dilate i (a*c) u := by
  ext j
  by_cases h : j = i <;> simp [dilate,h,mul_assoc]

theorem rho_dilate (i : K m) (a : ℝ) (u : U m) : rho i (dilate i a u) = rho i u :=
  rho_same i fun _ h => dilate_other h _ _

theorem smooth_dilate {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (i : K m) {g : P → ℝ} {v : P → U m} {x : P} (hg : ContDiffAt ℝ ∞ g x)
    (hv : ContDiffAt ℝ ∞ v x) : ContDiffAt ℝ ∞ (fun y => dilate i (g y) (v y)) x := by
  apply contDiffAt_pi.mpr
  intro j
  have he (k : K m) : ContDiffAt ℝ ∞ (fun y => v y k) x :=
    (ContinuousLinearMap.proj k : U m →L[ℝ] ℝ).contDiff.contDiffAt.comp x hv
  by_cases h : j = i
  · simp only [h,dilate_self]; exact hg.mul (he i)
  simp only [dilate_other h]; exact he j

def gain (i : K m) (b : Bool) (u : U m) := factor i b u / central m
def remaining (i : K m) (b : Bool) (u : U m) := rho i u - (u i)^2*gain i b u
def scaleSq (i : K m) (b : Bool) (u : U m) := gain i b u * (rho i u + remaining i b u)
def scale (i : K m) (b : Bool) (u : U m) := √(scaleSq i b u)
def target (i : K m) (b : Bool) := adjust i (scale i b)

@[simp] theorem remaining_zero (i : K m) (b : Bool) : remaining i b 0 = 1 := by simp [remaining]
theorem scaleSq_pos (i : K m) (b : Bool) : 0 < scaleSq i b 0 := by
  rw [scaleSq,remaining_zero,rho_zero,gain]
  exact mul_pos (div_pos (factor_pos i b) (central_pos m)) (by norm_num)

theorem scale_pos (i : K m) (b : Bool) : 0 < scale i b 0 := sqrt_pos.mpr (scaleSq_pos i b)
@[simp] theorem target_zero (i : K m) (b : Bool) : target i b 0 = 0 := adjust_zero _ _

theorem smooth_factors (i : K m) (b : Bool) : ∀ᶠ u in 𝓝 (0:U m),
    ContDiffAt ℝ ∞ (remaining i b) u ∧ ContDiffAt ℝ ∞ (scaleSq i b) u := by
  filter_upwards [rho_near i,factor_smooth i b] with u hr hf
  have hg : ContDiffAt ℝ ∞ (gain i b) u := hf.div_const _
  have he : ContDiffAt ℝ ∞ (remaining i b) u :=
    hr.1.sub (((show ContDiffAt ℝ ∞ (fun x : U m => x i) u by fun_prop).pow 2).mul hg)
  exact ⟨he,hg.mul (hr.1.add he)⟩

theorem scale_near (i : K m) (b : Bool) : ∀ᶠ u in 𝓝 (0:U m),
    ContDiffAt ℝ ∞ (scale i b) u ∧ scale i b u ^ 2 = scaleSq i b u ∧ 0 < remaining i b u := by
  obtain ⟨hr,hs⟩ := (smooth_factors i b).self_of_nhds
  filter_upwards [smooth_factors i b,hr.continuousAt.eventually (lt_mem_nhds
    (show 0 < remaining i b 0 by simp)),hs.continuousAt.eventually (lt_mem_nhds (scaleSq_pos i b))]
    with u hd hp hq
  exact ⟨hd.2.sqrt hq.ne',sq_sqrt hq.le,hp⟩

theorem target_near (i : K m) (b : Bool) :
    ∀ᶠ u in 𝓝 (0:U m), ContDiffAt ℝ ∞ (target i b) u :=
  (scale_near i b).mono fun _ h => smooth_dilate i h.1 contDiffAt_id

theorem target_cost (i : K m) (b : Bool) :
    ∀ᶠ u in 𝓝 (0:U m), central m * (1-radial (target i b u)) = deficit i b u := by
  have ht : Tendsto (target i b) (𝓝 0) (𝓝 0) := by
    simpa only [target_zero] using (target_near i b).self_of_nhds.continuousAt.tendsto
  filter_upwards [ht.eventually radial_near,scale_near i b,ht.eventually (rho_near i)] with u hr hs hq
  have he : radial (target i b u) = remaining i b u := by
    rw [← sq_eq_sq₀ hr.2.1.le hs.2.2.le,hr.2.2,split_norm i,← sub_sub,
      ← hq.2.2,target,adjust,dilate_self,rho_dilate,mul_pow,hs.2.1,scaleSq,remaining]
    ring
  rw [he,deficit,remaining,gain]
  have hh := (central_pos m).ne'
  field_simp
  ring

end Circular
end MinkowskiBilliard

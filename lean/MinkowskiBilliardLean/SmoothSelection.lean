module

public import MinkowskiBilliardLean.SmoothGluing

/-! Diagonal selection without taking a subsequence of the prescribed planar periods. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real


variable {d : ℕ}

def Approximable (R : ℕ → Gauge d → Prop) : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ F, SmoothNorm F ∧ Close k ε F ∧ R n F

theorem diagonal {R : ℕ → Gauge d → Prop} (h : Approximable R) :
    ∃ F : ℕ → Gauge d, (∀ n, SmoothNorm (F n)) ∧ SmoothLimit F ∧ ∀ᶠ n in atTop, R n (F n) := by
  let tol := fun k : ℕ => 1/((k:ℝ)+1)
  choose b hb using fun k => eventually_atTop.mp (h k (tol k) (by unfold tol; positivity))
  let rank := fun n : ℕ => Nat.findGreatest (fun k => b k ≤ n) n
  have ht : Tendsto rank atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (b k)] with n hn hn'
    exact Nat.le_findGreatest hn hn'
  obtain ⟨G,hG,-⟩ := hb 0 _ le_rfl
  have hall (n : ℕ) : ∃ F, SmoothNorm F ∧
      (b 0 ≤ n → Close (rank n) (tol (rank n)) F ∧ R n F) := by
    by_cases hn : b 0 ≤ n
    · have hle : b (rank n) ≤ n := Nat.findGreatest_spec (P := fun k => b k ≤ n) (Nat.zero_le _) hn
      obtain ⟨F,hF,hs⟩ := hb _ n hle
      exact ⟨F,hF,fun _ => hs⟩
    exact ⟨G,hG,fun h' => (hn h').elim⟩
  choose F hf hh using hall
  refine ⟨F,hf,?_,(eventually_ge_atTop (b 0)).mono fun n hn => (hh n hn).2⟩
  intro k
  have hl : Tendsto (fun n => tol (rank n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp ht
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (b 0),ht.eventually (eventually_ge_atTop k),
    hl.eventually (gt_mem_nhds hε)] with n hn hk ht'
  intro x hx
  rw [dist_comm]
  exact lt_trans ((hh n hn).1 x hx k hk) ht'

theorem all_indices {R : Gauge d → Prop} (h : Approximable (fun _ => R)) :
    ∃ F : ℕ → Gauge d, (∀ n, SmoothNorm (F n)) ∧ SmoothLimit F ∧ ∀ n, R (F n) := by
  obtain ⟨F,hF,hl,he⟩ := diagonal h
  obtain ⟨n,hn⟩ := eventually_atTop.mp he
  refine ⟨fun k => F (k+n),fun _ => hF _,?_,fun k => hn _ (Nat.le_add_left _ _)⟩
  intro k
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  exact (tendsto_add_atTop_nat n).eventually (Metric.tendstoUniformlyOn_iff.mp (hl k) ε hε)

def Planar (n : ℕ) (F : Gauge 2) : Prop :=
  ∃ Ω, Table Ω ∧ InteriorObstacles Ω ∧ OpenFamily F Ω (16*n+25)
def Higher (F : Gauge d) : Prop :=
  ∃ Ω, Table Ω ∧ IsConnected (frontier Ω) ∧ ∃ q, OpenFamily F Ω q

end Circular
end MinkowskiBilliard

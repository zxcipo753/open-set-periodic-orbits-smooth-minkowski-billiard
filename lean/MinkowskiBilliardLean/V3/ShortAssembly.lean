module

public import MinkowskiBilliardLean.V3.ShortTable
public import MinkowskiBilliardLean.V3.MarkedMotion
public import MinkowskiBilliardLean.V3.ExistenceSpec

/-! A convex example of least period 21m+2 for every m at least two. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Poly

open Blocks (Rank K J Node E next m_ge mpos active active_self active_next active_other
  different axis e embed Triple Row card_param)
open Blocks.Rank
variable [rk : Rank]

variable (δ : Radius)

theorem on_walls : Assembly.OnWalls step (Assembly.pull label patch) place free (wall δ) := by
  constructor
  · simp only [place_zero]
    exact contact δ
  apply eventually_all.mpr
  intro a
  suffices hh : ∀ᶠ x in 𝓝 (0:Param), ∀ z : free a,
      wall δ a (place a x + z.val) = 0 ∧
      ∃ c : ℝ, innerSL ℝ (jump a x) = c • fderiv ℝ (wall δ a) (place a x + z.val) by
    filter_upwards [hh] with x hx
    exact ⟨(place_smooth a).contDiffAt,fun z => by rw [jump_apply]; exact hx z⟩
  by_cases ha : a.2.val = 0
  · obtain ⟨b,rfl⟩ : ∃ b, a = start b := by
      rcases a with ⟨b,k⟩
      exact ⟨b,congrArg (fun j => (⟨b,j⟩ : Edge)) (Fin.ext ha)⟩
    have hr : Tendsto (rate b) (𝓝 0) (𝓝 0) := by
      simpa [rate] using ((rate_smooth b).continuous.tendsto 0)
    filter_upwards [hr.eventually (wall_start_locus δ b)] with x hx
    intro z
    rw [place_start]
    exact ⟨(hx z).1,amp b x,by rw [jump_start,(hx z).2,map_smul]⟩
  apply Eventually.of_forall
  intro x z
  obtain ⟨c,hc⟩ := flat_jump a ha x
  obtain ⟨hz,hd⟩ := wall_flat_locus δ a ha z
  rw [place_flat a ha]
  exact ⟨hz,c,by rw [hc,hd,map_smul]⟩

theorem assembly : Assembly.Data step label velocity patch place free (wall δ) := by
  refine ⟨labels,cycle,patch_dual,on_walls δ,card_param,dimension,?_,∑ b, baseLength b,
    Eventually.of_forall constant⟩
  intro a
  rw [place_zero,place_zero]
  exact ⟨_,(data (key a)).pos,chord a⟩


theorem realize :
    ∃ F : Gauge (m+1), SmoothNorm F ∧ ∃ Ω, Domain Ω ∧ OpenFamily F Ω (21*m+2) ∧
      ∃ (i : Edge) (S : Param → ℕ → State (m+1)),
        ContDiffAt ℝ 1 (fun x => S x 0) 0 ∧ Injective (fderiv ℝ (fun x => S x 0) 0) ∧
        (∀ᶠ x in 𝓝 0, RegularOrbit F Ω (21*m+2) (S x 0) ∧
          ∀ j < 21*m+2, S x j = (billiard F Ω)^[j] (S x 0)) ∧
        ∀ j : ℕ, (S 0 j).1 = point ((step^j) i) ∧
          ∀ᶠ x in 𝓝 0, momentum F (S x j).2 = innerSL ℝ (mom ((step^j) i) x) := by
  let i : Edge := start ⟨false,0⟩
  let : Nonempty Edge := ⟨i⟩
  obtain ⟨δ,Ω,ht,hc,hg⟩ := table
  obtain ⟨F,N,hF,hn⟩ := Caps.realize_dual axes patch patch_dual
  obtain ⟨X,W,hm,hd,hx,hp⟩ := ((assembly δ).build fun a => (hn a).1).markedMotion hF
    (Assembly.active_retains label fun a => (hn a).2)
  have hX (a : Edge) : X a 0 = point a := (hx a).trans (place_zero a)
  have hdf (a : Edge) : Defining Ω (X a 0) (wall δ a) := by rw [hX]; exact hg a
  have hs := hm.contact.convex_stable ht.2.2.1 hc hdf
  have hf := hm.family hF (by omega) ((Module.finrank_pi ℝ).trans card_param) cycle hd
    ht.2.2.1 hdf hs
  rw [← card_edge]
  refine ⟨F,hF,Ω,⟨ht,hc⟩,hf,i,Assembly.trace step X W i,
    (hm.xpos i).prodMk (hm.wvel i),hm.immersion hF cycle hd i,?_,?_⟩
  · filter_upwards [hm.polygons hdf hs cycle i] with x h
    exact ⟨h.regular hF ht.2.2.1,fun j hj => (h.iterate hF ht.2.2.1 _ hj.le).symm⟩
  intro j
  exact ⟨hX _,hp _⟩

end MinkowskiBilliard.V3.Poly

namespace MinkowskiBilliard.V3

theorem linear_convex_period (d : ℕ) (hd : 3 ≤ d) :
    ∃ F : Gauge d, SmoothNorm F ∧ ∃ Ω, Domain Ω ∧ OpenFamily F Ω (21*(d-1)+2) := by
  cases d with
  | zero => omega
  | succ k =>
    let : Blocks.Rank := ⟨k,by omega⟩
    obtain ⟨F,hF,Ω,hΩ,hp,-⟩ := Poly.realize
    exact ⟨F,hF,Ω,hΩ,hp⟩

theorem period_bound : PeriodBound := by
  intro d hd
  obtain ⟨F,hF,Ω,hΩ,hp⟩ := linear_convex_period d hd
  refine ⟨F,hF,Ω,hΩ,21*(d-1)+2,?_,hp⟩
  have hh := Nat.mul_le_mul_left (2*(d-1)) (show 15 ≤ 4*d+3 by omega)
  omega

end MinkowskiBilliard.V3

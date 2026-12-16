module

public import MinkowskiBilliardLean.SwitchWalls

/-! Assembly of the smooth approximating examples for every dimension, with the prescribed planar index. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ} {F : Gauge (m+1)} {p : Control} {H : Repair m}
  {i : K m} {b : Bool} {a c : Pair} {g : U m → U m}

namespace Paths

variable {n : ℕ} {D : Paths m} {L : D.Edge → ℝ} {Q : D.Edge → E m}

theorem Sound.on_walls (h : D.Sound p n) (hb : D.Balanced L Q) (hm : Model F p H) :
    Assembly.OnWalls D.step (Assembly.pull D.label (form ∘ D.patch H)) (D.place Q) D.free (D.wall Q) := by
  constructor
  · simp only [place_zero]
    exact h.contact hb hm
  apply eventually_all.mpr
  intro a
  suffices hh : ∀ᶠ x in 𝓝 (0:Param m), ∀ z : D.free a,
      D.wall Q a (D.place Q a x + z.val) = 0 ∧
      ∃ c : ℝ, innerSL ℝ (D.jump H a x) = c • fderiv ℝ (D.wall Q a) (D.place Q a x + z.val) by
    filter_upwards [D.place_smooth Q a,hh] with x hs hx
    exact ⟨hs,fun z => by rw [pull_jump]; exact hx z⟩
  by_cases ha : a.2.val = 0
  · obtain ⟨j,rfl⟩ : ∃ j, a = D.start j := ⟨a.1,D.start_of_zero a ha⟩
    filter_upwards [(rate_limit j).eventually (D.wall_start_locus Q j),D.jump_start H j] with x hx hj
    intro z
    rw [place_start]
    exact ⟨(hx z).1,amplitude j x,by rw [hj,(hx z).2,map_smul]⟩
  filter_upwards [h.flat hm.critical a ha] with x hx
  intro z
  obtain ⟨c,hc⟩ := hx
  obtain ⟨hz,hd⟩ := D.wall_flat_locus Q a ha z
  rw [place_flat _ _ _ ha]
  exact ⟨hz,c,by rw [hc,hd,map_smul]⟩

theorem Sound.built [NeZero m] (h : D.Sound p n) (hb : D.Balanced L Q)
    (hm : Model F p (D.corrected L)) : Built F (Fintype.card D.Edge) := by
  refine assembled (v := D.speed) (w := D.patch (D.corrected L)) D.labels D.cyclic
    (fun a => (h.valid a).realizes hm) (h.on_walls hb hm) (h.dimension hm) ?_
    ⟨_,h.constant hb hm.critical⟩
  intro a
  rw [place_zero,place_zero]
  exact ⟨L a,hb.ref.pos a,hb.ref.chord a⟩

end Paths

theorem examples [NeZero m] (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ (F : Gauge (m+1)) (D : Paths m), SmoothNorm F ∧ Close k ε F ∧
      D.Sound (control n) n ∧ Built F (Fintype.card D.Edge) := by
  obtain ⟨r,hr⟩ := radius m
  filter_upwards [eventually_inputs hr k hε,eventually_ge_atTop 3] with n hi hn
  obtain ⟨D,h⟩ := Paths.make hn hi.reg
  obtain ⟨L,Q,F,hb,hm,hc⟩ := h.realization hi
  exact ⟨F,D,hm.norm,hc,h,h.built hb hm⟩

theorem planar_approx : Approximable Planar := by
  intro k ε hε
  filter_upwards [examples (m := 1) k hε] with n hn
  obtain ⟨F,D,hF,hc,h,hb⟩ := hn
  rw [h.planar] at hb
  exact ⟨F,hF,hc,hb.planar hF⟩

theorem higher_approx (hm : 2 ≤ m) :
    Approximable (fun _ => (Higher (d := m+1))) := by
  let : NeZero m := ⟨by omega⟩
  intro k ε hε
  filter_upwards [examples (m := m) k hε] with n hn
  obtain ⟨F,D,hF,hc,-,hb⟩ := hn
  exact ⟨F,hF,hc,hb.higher hF hm⟩

end Circular
end MinkowskiBilliard

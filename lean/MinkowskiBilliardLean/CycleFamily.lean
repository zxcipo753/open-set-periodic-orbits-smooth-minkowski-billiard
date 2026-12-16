module

public import MinkowskiBilliardLean.CycleImmersion
public import MinkowskiBilliardLean.Immersion
public import MinkowskiBilliardLean.ObstacleTable

/-! A cyclic system of moving contacts gives a full relatively open family on the prescribed table. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Assembly

variable {d : ℕ} {F : Gauge d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable {I : Type} {σ : Equiv.Perm I} {X W : I → P → V d} {g : I → V d → ℝ}

variable {Ω : Set (V d)}

theorem flight_of_segment {x y w : V d} {t : ℝ} (hy : y ∈ frontier Ω) (ht : 0 < t)
    (he : y - x = t • w) (hs : openSegment ℝ x y ⊆ Ω) : FirstFlight Ω x w y := by
  refine ⟨hy,t,ht,by rw [← he,add_sub_cancel],?_⟩
  intro r hr
  apply hs
  rw [openSegment_eq_image']
  exact ⟨r/t,⟨div_pos hr.1 ht,(div_lt_one ht).mpr hr.2⟩,by simp only [he,smul_smul,div_mul_cancel₀ _ ht.ne']⟩

theorem Motion.regular (h : Motion F σ X W g) (hd : ∀ i, Defining Ω (X i 0) (g i))
    (i : I) : ∀ᶠ a in 𝓝 (0:P), Defining Ω (X i a) (g i) ∧
      fderiv ℝ (g i) (X i a) (W i a) < 0 ∧
      0 < fderiv ℝ (g (σ i)) (X (σ i) a) (W i a) := by
  have hc (j : I) : ContinuousAt (fun z => fderiv ℝ (g j) (X j z)) 0 :=
    (((h.contact.smooth j).self_of_nhds.fderiv_right
      (by simp : (1:ℕ∞ω)+1 ≤ ∞)).continuousAt.comp (h.xpos j).continuousAt)
  have hw := (h.wvel i).continuousAt
  filter_upwards [h.wall i,(hc i).eventually_ne (hd i).2.1,
    (h.xpos i).continuousAt.eventually (eventually_eventually_nhds.mpr (hd i).2.2),
    ((hc i).clm_apply hw).eventually (gt_mem_nhds (h.cross i).1),
    ((hc (σ i)).clm_apply hw).eventually (lt_mem_nhds (h.cross i).2)] with a hz hn hg ho hi
  exact ⟨⟨hz,hn,hg⟩,ho,hi⟩

def Stable (σ : Equiv.Perm I) (X : I → P → V d) (g : I → V d → ℝ) (Ω : Set (V d)) : Prop :=
  ∀ i, ∀ᶠ p in 𝓝 (X i 0,X (σ i) 0), g i p.1 = 0 → g (σ i) p.2 = 0 →
    openSegment ℝ p.1 p.2 ⊆ Ω

theorem Motion.steps (h : Motion F σ X W g) (hd : ∀ i, Defining Ω (X i 0) (g i))
    (hs : Stable σ X g Ω) (i : I) :
    ∀ᶠ a in 𝓝 (0:P), Step F Ω (X i a,W i a) (X (σ i) a,W (σ i) a) := by
  filter_upwards [h.regular hd i,h.regular hd (σ i),h.chord i,h.unit i,h.unit (σ i),
    h.jump i,((h.xpos i).continuousAt.prodMk_nhds (h.xpos (σ i)).continuousAt).eventually
      (hs i)] with a hi hj he hu hv hp hseg
  obtain ⟨t,ht,he⟩ := he
  obtain ⟨c,hc⟩ := hp
  refine ⟨⟨frontier_of_defining hi.1 hi.2.1,hu,g i,hi.1,hi.2.1⟩,
    flight_of_segment (frontier_of_defining hj.1 hj.2.1) ht he (hseg hi.1.1 hj.1.1),hv,
    g (σ i),hj.1,hi.2.2,hj.2.1,?_⟩
  intro T hT
  have hh := DFunLike.congr_fun hc T
  rw [sub_apply,smul_apply,hT,smul_zero] at hh
  exact sub_eq_zero.mp hh

variable [Fintype I]

theorem Motion.distinct (h : Motion F σ X W g) :
    ∀ᶠ a in 𝓝 (0:P), Injective (fun i => X i a) := by
  have he (i j : I) : ∀ᶠ a in 𝓝 (0:P), X i a = X j a → i = j := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    have hn := sub_ne_zero.mpr (h.contact.distinct.ne hij)
    filter_upwards [((h.xpos i).continuousAt.sub (h.xpos j).continuousAt).eventually_ne hn]
      with a ha
    exact fun heq => False.elim (ha (sub_eq_zero.mpr heq))
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (he i)] with a ha
  exact fun i j => ha i j

def trace (σ : Equiv.Perm I) (X W : I → P → V d) (i : I) (a : P) (k : ℕ) : State d :=
  (X ((σ^k) i) a,W ((σ^k) i) a)

theorem Motion.polygons (h : Motion F σ X W g) (hd : ∀ i, Defining Ω (X i 0) (g i))
    (hs : Stable σ X g Ω) (hcy : σ.IsCycleOn (↑(Finset.univ : Finset I))) (i : I) :
    ∀ᶠ a in 𝓝 (0:P), Polygon F Ω (Fintype.card I) (trace σ X W i a) := by
  filter_upwards [h.distinct,eventually_all.mpr (h.steps hd hs)] with a hi ha
  have hi' := Finset.mem_univ i
  refine ⟨Fintype.card_pos_iff.mpr ⟨i⟩,?_,?_,?_⟩
  · simp only [trace,← Finset.card_univ,hcy.pow_card_apply hi',pow_zero,Equiv.Perm.one_apply]
  · intro k hk hn he
    have hfix : (σ^k) i = i := hi he
    have hdvd := (hcy.pow_apply_eq hi').mp hfix
    rw [Finset.card_univ] at hdvd
    exact hn.not_ge (Nat.le_of_dvd hk hdvd)
  · intro k _
    simp only [trace,pow_succ',Equiv.Perm.mul_apply]
    exact ha _

variable [FiniteDimensional ℝ P] [Nonempty I]

theorem Motion.family (h : Motion F σ X W g) (hf : SmoothNorm F) (hdim : 1 ≤ d)
    (dim : Module.finrank ℝ P = 2*(d-1))
    (hcy : σ.IsCycleOn (↑(Finset.univ : Finset I))) (hm : Detects F W)
    (ho : IsOpen Ω) (hd : ∀ i, Defining Ω (X i 0) (g i)) (hs : Stable σ X g Ω) :
    OpenFamily F Ω (Fintype.card I) := by
  let i := Classical.arbitrary I
  obtain ⟨U,hU,-⟩ := family_of_polygons (S := trace σ X W i) (a := 0) hdim hf ho dim
    ((h.xpos i).prodMk (h.wvel i)) (h.immersion hf hcy hm i) (h.polygons hd hs hcy i)
    (p := fun _ => True) (Eventually.of_forall fun _ => trivial)
  exact ⟨U,hU⟩

theorem high_family (h : Motion F σ X W g) (hf : SmoothNorm F) (hd : 3 ≤ d)
    (dim : Module.finrank ℝ P = 2*(d-1))
    (hcy : σ.IsCycleOn (↑(Finset.univ : Finset I))) (hm : Detects F W) :
    ∃ Ω, Table Ω ∧ IsConnected (frontier Ω) ∧ OpenFamily F Ω (Fintype.card I) := by
  obtain ⟨Ω,ht,hb,hg,-,hs⟩ := realize_high hd h.contact
  exact ⟨Ω,ht,hb,h.family hf (by omega) dim hcy hm ht.2.2.1 hg hs⟩

theorem planar_family {G : Gauge 2} {Y Z : I → P → V 2} {f : I → V 2 → ℝ}
    (h : Motion G σ Y Z f) (hf : SmoothNorm G) (dim : Module.finrank ℝ P = 2)
    (hcy : σ.IsCycleOn (↑(Finset.univ : Finset I))) (hm : Detects G Z) :
    ∃ Ω, Table Ω ∧ InteriorObstacles Ω ∧ OpenFamily G Ω (Fintype.card I) := by
  obtain ⟨Ω,ht,hb,hg,-,hs⟩ := realize_planar h.contact
  exact ⟨Ω,ht,hb,h.family hf (by decide) dim hcy hm ht.2.2.1 hg hs⟩

end Assembly
end MinkowskiBilliard

module

public import MinkowskiBilliardLean.V3.FiberEquation

/-! For fixed normal direction, the other endpoint varies over a
relatively open piece of the wall. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace MinkowskiBilliard.V3.Chord

variable {d : ℕ} {Ω D : Set (V d)} {x y z v w : V d}
  {X W Y : State d → V d} {U : Set (State d)} {s : State d}

theorem Directed.parallel (hv : Directed D x v) (hw : Directed D x w) :
    ∃ a : ℝ, w = a • v := by
  obtain ⟨f,hf,t,ht,ev⟩ := hv
  obtain ⟨g,hg,u,_,ew⟩ := hw
  obtain ⟨r,hr⟩ : ∃ r, fderiv ℝ f x r < 0 := by
    by_contra! hn
    apply hf.2.1
    apply ContinuousLinearMap.ext
    intro z
    have h := hn (-z)
    rw [map_neg] at h
    exact le_antisymm (neg_nonneg.mp h) (hn z)
  let b := fderiv ℝ g x r / fderiv ℝ f x r
  have he : fderiv ℝ g x = b • fderiv ℝ f x := by
    apply ContinuousLinearMap.ext
    intro z
    let c := fderiv ℝ f x z / fderiv ℝ f x r
    have hz : fderiv ℝ f x (z - c • r) = 0 := by
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hr.ne,sub_self]
    have h := hf.tangent hg hr hz
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h
    rw [h,smul_apply,smul_eq_mul]
    unfold c b
    ring
  refine ⟨u*b/t,Quadric.inner_injective ?_⟩
  rw [ew,he,map_smul,ev,smul_smul,smul_smul,div_mul_cancel₀ _ ht]

theorem line_unique (hΩ : Domain Ω) (hc : Positive Ω) (hx : x ∈ frontier Ω)
    (hy : y ∈ frontier Ω) (hz : z ∈ frontier Ω) (hyx : x ≠ y) (hzx : x ≠ z)
    {t : ℝ} (he : x-z = t • (x-y)) : z = y := by
  obtain ⟨g,hg⟩ := hΩ.1.2.2.2 _ hx
  have h₁ := Quadric.strict_normal hΩ hc hx hy (Ne.symm hyx) hg
  have h₂ := Quadric.strict_normal hΩ hc hx hz (Ne.symm hzx) hg
  have h : z-x = t • (y-x) := by rw [← neg_sub x z,he,← neg_sub x y,smul_neg]
  rw [h,map_smul,smul_eq_mul] at h₂
  have ht : 0 < t := by nlinarith
  have he₁ : x+t • (y-x) = z := by rw [← h]; abel
  have he₂ : x+(1:ℝ) • (y-x) = y := by rw [one_smul]; abel
  have h₃ := convex_firstFlight hΩ.1.2.2.1 hΩ.2 hg h₁ ht (he₁.symm ▸ hz)
  have h₄ := convex_firstFlight hΩ.1.2.2.1 hΩ.2 hg h₁ one_pos (he₂.symm ▸ hy)
  exact he₁.symm.trans ((h₃.unique hΩ.1.2.2.1 h₄).trans he₂)

theorem Hit.open_slice (h : Hit Ω D U X W Y) (hΩ : Domain Ω) (hc : Positive Ω)
    (hs : s ∈ U) (hop : ∀ᶠ x in 𝓝 (X s), x ∈ frontier Ω → x ∈ X '' fiber U W (W s)) :
    ∀ᶠ y in 𝓝 (Y s), y ∈ frontier Ω → y ∈ Y '' fiber U W (W s) := by
  obtain ⟨g,hg⟩ := hΩ.1.2.2.2 _ (h.source s hs)
  have hv := Quadric.strict_normal hΩ hc (h.source s hs) (h.target s hs)
    (Ne.symm (h.distinct s hs)) hg
  obtain ⟨A,B,ha,hb,hx,hy',hd⟩ := t2_separation (h.distinct s hs)
  let R := {x | x ∈ A ∧ (g x = 0 → x ∈ X '' fiber U W (W s))}
  have hr : R ∈ 𝓝 (X s) := by
    filter_upwards [ha.mem_nhds hx,Defining.frontier_iff hg,hop] with x hx h₁ h₂
    exact ⟨hx,fun e => h₂ (h₁.mpr e)⟩
  let v := Y s - X s
  have ht : Tendsto (fun y => y-v) (𝓝 (Y s)) (𝓝 (X s)) :=
    (continuous_id.sub continuous_const |>.tendsto _).mono_right (by simp)
  filter_upwards [ht.eventually (project_near hg.2.2.self_of_nhds.1 hg.1 hv.ne hr),
    hb.mem_nhds hy'] with y hy hyB hyΩ
  obtain ⟨t,⟨ha',h₁⟩,h₂⟩ := hy
  obtain ⟨r,hr',he⟩ := h₁ h₂
  have hd' := h.direction r hr'.1
  rw [hr'.2] at hd'
  obtain ⟨a,ea⟩ := (h.direction s hs).parallel hd'
  have hn : X r ≠ y := by
    intro e
    exact Set.disjoint_left.mp hd ha' (he ▸ e.symm ▸ hyB)
  have hu : X r-y = (1-t) • (X s-Y s) := by
    rw [he,sub_smul,one_smul,← neg_sub (Y s) (X s),smul_neg]
    unfold v
    abel
  have heq : a ≠ 0 := by
    intro e
    rw [e,zero_smul,sub_eq_zero] at ea
    exact h.distinct r hr'.1 ea
  refine ⟨r,hr',Eq.symm (line_unique hΩ hc (h.source r hr'.1) (h.target r hr'.1) hyΩ
    (h.distinct r hr'.1) hn (t := (1-t)/a) ?_)⟩
  rw [ea,smul_smul,div_mul_cancel₀ _ heq,hu]

end MinkowskiBilliard.V3.Chord

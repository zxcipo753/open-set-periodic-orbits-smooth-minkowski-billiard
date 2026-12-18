module

public import MinkowskiBilliardLean.V4.Odd4n3.OddConstraints

/-! Disjoint neighborhoods with exact flat or curved boundary. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V4.Many4n3
open Real Size
variable [sz : Size]

open Smoothing

def chart (δ : ℝ) (i : Idx) (t : ℝ) : V 2 :=
  q i + (t • e i + (b*weight R*graph δ ((σ i/(c*weight R))*t)) • w i)

variable {δ : ℝ} {Ω : Set (V 2)}

theorem chart_coord (δ : ℝ) (i : Idx) (t : ℝ) : tangentCoord i (chart δ i t) = t := by
  rw [chart,map_add,tangent_q,zero_add,tangentCoord,innerSL_apply_apply,inner_add_right,
    inner_smul_right,inner_smul_right,ee,ew,mul_one,mul_zero,add_zero]

theorem chart_level (δ : ℝ) (i : Idx) (t : ℝ) : level δ i (chart δ i t) = 0 := by
  rw [level,arg,smul_apply,smul_eq_mul,chart_coord,chart,add_sub_cancel_left,wall,neg_apply,
    innerSL_apply_apply,inner_add_right,inner_smul_right,inner_smul_right,we,ww]
  ring

theorem chart_inverse (δ : ℝ) (i : Idx) (u : V 2) (h : level δ i u = 0) :
    chart δ i (tangentCoord i u) = u := by
  rw [level,arg,smul_apply,smul_eq_mul,wall,neg_apply,innerSL_apply_apply,← sub_eq_add_neg] at h
  have ht : tangentCoord i u = inner ℝ (e i) (u-q i) := by
    change _ = tangentCoord i _
    rw [map_sub,tangent_q,sub_zero]
  rw [chart,sub_eq_zero.mp h,ht,basis_ew,add_sub_cancel]

theorem chart_zero (δ : ℝ) (i : Idx) : chart δ i 0 = q i := by simp [chart]

theorem chart_cont (hδ : δ ∈ Ioo (0:ℝ) (1/2)) (i : Idx) : Continuous (chart δ i) := by
  have := (graph_smooth hδ).continuous
  unfold chart
  fun_prop

theorem chart_segment (δ : ℝ) {i : Idx} (hi : i ∉ switches) {r : ℝ} (hr : 0 < r) :
    Straight (chart δ i '' Ioo (-r) r) := by
  have he : σ i = 0 := by
    simp only [switches, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [σ,hi.1,hi.2]
  refine ⟨chart δ i (-r),chart δ i r,?_,?_⟩
  · intro h
    have h' := congrArg (tangentCoord i) h
    rw [chart_coord,chart_coord] at h'
    linarith
  · rw [← openSegment_eq_Ioo (𝕜 := ℝ) (show -r < r by linarith)]
    have h (t : ℝ) : chart δ i t = q i + t • e i := by simp [chart,he]
    rw [openSegment_eq_image, image_image, openSegment_eq_image]
    apply congrArg (fun f : ℝ → V 2 => f '' Ioo (0:ℝ) 1)
    funext t
    simp only [h,smul_eq_mul]
    module

theorem local_def (hδ : δ ∈ Ioo (0:ℝ) (1/2)) (i : Idx)
    (hl : ∀ᶠ y in 𝓝 (q i), y ∈ Ω ↔ level δ i y < 0) :
    ∀ᶠ y in 𝓝 (q i), level δ i y = 0 → Defining Ω y (level δ i) := by
  filter_upwards [eventually_eventually_nhds.mpr hl] with y hy
  intro he
  refine ⟨he,?_,hy.mono fun _ h => ⟨(level_smooth hδ i).contDiffAt,h⟩⟩
  rw [(level_deriv hδ i y).fderiv]
  intro hz
  have h := normal_w δ i y
  rw [hz,zero_apply] at h
  norm_num at h

theorem level_frontier (hδ : δ ∈ Ioo (0:ℝ) (1/2)) (i : Idx) (ho : IsOpen Ω)
    (hl : ∀ᶠ y in 𝓝 (q i), y ∈ Ω ↔ level δ i y < 0) :
    ∀ᶠ y in 𝓝 (q i), y ∈ frontier Ω ↔ level δ i y = 0 := by
  have h := local_def hδ i hl
  have hz : level δ i (q i) = 0 := by simpa only [chart_zero] using chart_level δ i 0
  filter_upwards [h,(h.self_of_nhds hz).frontier_zero ho] with y hy hf
  refine ⟨hf,fun he => frontier_of_defining (v := w i) (hy he) ?_⟩
  rw [(level_deriv hδ i y).fderiv,normal_w]
  norm_num

def nearest (i : Idx) (u : V 2) : Prop := ∀ j, i ≠ j → dist u (q i) < dist u (q j)

theorem nearest_local (i : Idx) : ∀ᶠ u in 𝓝 (q i), nearest i u := by
  apply eventually_all.mpr
  intro j
  by_cases h : i = j
  · exact Eventually.of_forall fun _ hi => (hi h).elim
  have he : dist (q i) (q i) < dist (q i) (q j) := by
    rw [dist_self]; exact dist_pos.mpr (q_injective.ne h)
  exact ((isOpen_lt (continuous_id.dist continuous_const)
    (continuous_id.dist continuous_const)).eventually_mem he).mono fun _ h' _ => h'

theorem patch (hδ : δ ∈ Ioo (0:ℝ) (1/2)) (i : Idx) (ho : IsOpen Ω)
    (hl : ∀ᶠ y in 𝓝 (q i), y ∈ Ω ↔ level δ i y < 0) :
    ∃ A : Set (V 2), IsConnected A ∧ (∃ W, IsOpen W ∧ A = W ∩ frontier Ω) ∧
      (if i ∈ switches then Curved Ω A else Straight A) ∧ (∀ u ∈ A, nearest i u) ∧
      ∀ᶠ y in 𝓝 (q i), level δ i y = 0 → y ∈ A ∧ Defining Ω y (level δ i) := by
  have hcur : ∀ᶠ y in 𝓝 (q i), i ∈ switches → ∀ u : V 2, u ≠ 0 →
      fderiv ℝ (level δ i) y u = 0 → 0 < hessianDiag (level δ i) y u := by
    by_cases hi : i ∈ switches
    · exact (level_curved hδ hi).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hi h).elim
  obtain ⟨W,hW,hop,hw⟩ := mem_nhds_iff.mp
    ((level_frontier hδ i ho hl).and ((local_def hδ i hl).and ((nearest_local i).and hcur)))
  have ht := (chart_cont hδ i).continuousAt (x := 0)
  rw [ContinuousAt,chart_zero] at ht
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (ht (hop.mem_nhds hw))
  let J := Ioo (-r) r
  have hj : (0:ℝ) ∈ J := ⟨neg_neg_of_pos hr,hr⟩
  let A := chart δ i '' J
  have near : A ⊆ W := by
    rintro _ ⟨t,ht,rfl⟩
    exact hsub (by rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]; exact abs_lt.mpr ht)
  have hz (y : V 2) (hy : y ∈ A) : level δ i y = 0 := by
    obtain ⟨t,-,rfl⟩ := hy
    exact chart_level δ i t
  have hmem : ∀ y, level δ i y = 0 → tangentCoord i y ∈ J → y ∈ A :=
    fun y he hy => ⟨_,hy,chart_inverse δ i y he⟩
  have hjc : IsConnected J := ⟨⟨0,hj⟩,isPreconnected_Ioo⟩
  refine ⟨A,hjc.image _ (chart_cont hδ i).continuousOn,?_,?_,
    fun u hu => (hW (near hu)).2.2.1,?_⟩
  · refine ⟨W ∩ (tangentCoord i ⁻¹' J), hop.inter
      (isOpen_Ioo.preimage (tangentCoord i).continuous),?_⟩
    ext y
    constructor
    · intro hy
      refine ⟨⟨near hy,?_⟩,(hW (near hy)).1.mpr (hz y hy)⟩
      obtain ⟨t,ht,rfl⟩ := hy
      change tangentCoord i (chart δ i t) ∈ J
      rwa [chart_coord]
    · exact fun h => hmem _ ((hW h.1.1).1.mp h.2) h.1.2
  · split
    · intro y hy
      have hn := hW (near hy)
      exact ⟨level δ i,hn.2.1 (hz y hy),hn.2.2.2 (by assumption)⟩
    · exact chart_segment δ (by assumption) hr
  · have htc := (tangentCoord i).continuous.continuousAt (x := q i)
    rw [ContinuousAt,tangent_q] at htc
    filter_upwards [htc (isOpen_Ioo.mem_nhds hj),local_def hδ i hl] with y hy hd
    exact fun he => ⟨hmem y he hy,hd he⟩

end V4.Many4n3
end MinkowskiBilliard

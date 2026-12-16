module

public import MinkowskiBilliardLean.V3.QuadricPatch
public import MinkowskiBilliardLean.V3.OvalGraphs

/-! Exclusion of common regular quadrics on the visited patches of a
periodic family. The quadrics can be translated and need no prescribed sign. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace MinkowskiBilliard.V3.Quadric

variable {d q : ℕ} {F H : Gauge d} {Ω : Set (V d)} {U : Set (State d)}
  {Q P : Quadric d} {a b : State d}

theorem inner_injective {x y : V d} (h : innerSL ℝ x = innerSL ℝ y) : x = y :=
  (InnerProductSpace.toDual ℝ (V d)).injective h

theorem Outward.direction (hH : SmoothNorm H) {p v : V d}
    (h : P.Outward (Polar.ball H) p) (he : momentum H p = innerSL ℝ v) :
    ∃ r : ℝ, 0 < r ∧ P.normal p = r • v := by
  have hu := (Polar.ball_frontier hH).mp h.1.1
  obtain ⟨r,hr,er⟩ := h.2 _ (Polar.level_defining hH hu)
  refine ⟨r,hr,inner_injective ?_⟩
  rwa [Polar.level_deriv hH (unit_ne_zero hu),he,← map_smul] at er

theorem Outward.jump (hF : SmoothNorm F) (h : Step F Ω a b)
    (ho : Q.Outward Ω b.1) :
    ∃ t : ℝ, 0 < t ∧ momVector F a.2 - momVector F b.2 = t • Q.normal b.1 := by
  let I := ContinuousLinearEquiv.refl ℝ (V d)
  obtain ⟨g,hg,t,ht,he⟩ := Polar.jump_normal I hF h
  obtain ⟨r,hr,er⟩ := ho.2 _ hg
  refine ⟨t/r,div_pos ht hr,inner_injective ?_⟩
  rw [map_smul,er,smul_smul,div_mul_cancel₀ _ hr.ne',← he]
  apply ContinuousLinearMap.ext
  intro w
  rw [innerSL_apply_apply,inner_sub_left,momVector,momVector,InnerProductSpace.toDual_symm_apply,
    InnerProductSpace.toDual_symm_apply,Polar.jump,map_sub,sub_apply,Polar.loc,Polar.loc,
    ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]

/-- It suffices that the two quadratic equations hold locally on the visited
parts of the boundaries. Other parts of the table and dual body are arbitrary. -/
theorem no_common_quadrics (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Domain Ω)
    (hp : Positive Ω) (hu : Family F Ω q U)
    (h : ∀ s ∈ U, ∀ i < q, let z := (billiard F Ω)^[i] s
      Q.Patch Ω z.1 ∧ P.Patch (dualBody F) (momVector F z.2)) : False := by
  obtain ⟨H,hH,hfr,hv⟩ := Polar.dual_frontier hd hF
  let S := {x | Q.Patch Ω x}
  let T := {y | P.Patch (Polar.ball H) y}
  have each (s : State d) (hs : s ∈ U) (i : ℕ) (hi : i ≤ q) :
      ((billiard F Ω)^[i] s).1 ∈ S ∧ momVector F ((billiard F Ω)^[i] s).2 ∈ T := by
    have hh : ∀ j < q, ((billiard F Ω)^[j] s).1 ∈ S ∧
        momVector F ((billiard F Ω)^[j] s).2 ∈ T := by
      intro j hj
      obtain ⟨h₁,h₂⟩ := h s hs j hj
      refine ⟨h₁,?_⟩
      unfold Patch at h₂
      rw [hfr] at h₂
      exact h₂
    rcases hi.eq_or_lt with rfl|hi
    · rw [(hu.2.2 s hs).2.1]
      exact hh 0 (hu.2.2 s hs).1
    exact hh _ hi
  obtain ⟨s,hs⟩ := hu.1
  have h0 := each s hs 0 (Nat.zero_le _)
  have hb := Polar.ball_domain hd hH
  have hc := Polar.ball_positive hH
  obtain ⟨Q',hQ⟩ := orient (S := S) (Q := Q) hd hΩ hp (fun _ hx => hx) ⟨_,h0.1⟩
  obtain ⟨P',hP⟩ := orient (S := T) (Q := P) hd hb hc (fun _ hx => hx) ⟨_,h0.2⟩
  apply no_family hd hF hu (on_of_outward hd hΩ hp hQ) (on_of_outward hd hb hc hP)
  intro z hz i hi
  have hstep := regular_step (hu.2.2 z hz) hi
  obtain ⟨hx,hy⟩ := each z hz i hi.le
  obtain ⟨hx',hy'⟩ := each z hz (i+1) hi
  exact ⟨hx,hx',hy,hy',(hP _ hy).direction hH (hv _ hstep.1.2.1).2,(hQ _ hx').jump hF hstep⟩

end MinkowskiBilliard.V3.Quadric

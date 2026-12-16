module

public import MinkowskiBilliardLean.V3.AlgebraicSpec
public import MinkowskiBilliardLean.Orbits

/-! Consequences of Cartesian rational propagation on a regular periodic family. -/

@[expose] public section
noncomputable section
open Set Function
namespace MinkowskiBilliard.V3

variable {d q : ℕ} {F : Gauge d} {Ω : Set (V d)} {U : Set (State d)}
  {f g : State d → ℝ}

namespace RationalOn

theorem congr (h : RationalOn F U f) (he : EqOn f g U) : RationalOn F U g := by
  obtain ⟨p, r, hpr⟩ := h
  exact ⟨p, r, fun s hs => ⟨(hpr s hs).1, (he hs).symm.trans (hpr s hs).2⟩⟩

theorem const (c : ℝ) : RationalOn F U (fun _ => c) :=
  ⟨MvPolynomial.C c, 1, fun _ _ => by simp⟩

theorem add (hf : RationalOn F U f) (hg : RationalOn F U g) :
    RationalOn F U (fun s => f s + g s) := by
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨c, e, hce⟩ := hg
  refine ⟨a*e+b*c, b*e, ?_⟩
  intro s hs
  obtain ⟨hb, he⟩ := hab s hs
  obtain ⟨hd, he'⟩ := hce s hs
  simp only [map_mul, map_add, he, he']
  exact ⟨mul_ne_zero hb hd, div_add_div _ _ hb hd⟩

theorem mul (hf : RationalOn F U f) (hg : RationalOn F U g) :
    RationalOn F U (fun s => f s * g s) := by
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨c, e, hce⟩ := hg
  refine ⟨a*c, b*e, ?_⟩
  intro s hs
  simp only [map_mul, (hab s hs).2, (hce s hs).2]
  exact ⟨mul_ne_zero (hab s hs).1 (hce s hs).1, div_mul_div_comm ..⟩

theorem sub (hf : RationalOn F U f) (hg : RationalOn F U g) :
    RationalOn F U (fun s => f s - g s) :=
  (hf.add ((const (-1)).mul hg)).congr fun _ _ => by simp [sub_eq_add_neg]

theorem inv (hf : RationalOn F U f) (hne : ∀ s ∈ U, f s ≠ 0) :
    RationalOn F U (fun s => (f s)⁻¹) := by
  obtain ⟨a, b, hab⟩ := hf
  refine ⟨b, a, ?_⟩
  intro s hs
  have hn := hne s hs
  dsimp only
  rw [(hab s hs).2] at hn ⊢
  exact ⟨fun h => hn (by rw [h, zero_div]), inv_div ..⟩

theorem sum {ι : Type} (S : Finset ι) (u : ι → State d → ℝ)
    (h : ∀ i ∈ S, RationalOn F U (u i)) :
    RationalOn F U (fun s => ∑ i ∈ S, u i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const (F := F) (U := U) 0
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end RationalOn

def chord (F : Gauge d) (Ω : Set (V d)) (i : ℕ) (s : State d) : V d :=
  ((billiard F Ω)^[i+1] s).1 - ((billiard F Ω)^[i] s).1

theorem regular_step {s : State d} (hs : RegularOrbit F Ω q s) {i : ℕ} (hi : i < q) :
    Step F Ω ((billiard F Ω)^[i] s) ((billiard F Ω)^[i+1] s) := by
  rw [iterate_succ_apply']
  obtain ⟨u, hu, _⟩ := hs.2.2.2 i hi
  have hex : ∃ t, Step F Ω ((billiard F Ω)^[i] s) t := ⟨u, hu⟩
  rw [billiard, dite_eq_left hex]
  exact hex.choose_spec

theorem chord_time {s : State d} (hs : RegularOrbit F Ω q s) {i : ℕ} (hi : i < q) :
    0 < F (chord F Ω i s) ∧ chord F Ω i s =
      F (chord F Ω i s) • ((billiard F Ω)^[i] s).2 := by
  have h := regular_step hs hi
  obtain ⟨t, ht, he, _⟩ := h.2.1.2
  rw [chord, he, add_sub_cancel_left, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht,
    h.1.2.1, mul_one]
  exact ⟨ht, rfl⟩

namespace Propagates

theorem chord_coord (hp : Propagates F Ω q U) (hu : Family F Ω q U) {i : ℕ}
    (hi : i < q) (k : Fin d) : RationalOn F U (fun s => chord F Ω i s k) := by
  have hnext : RationalOn F U (fun s => ((billiard F Ω)^[i+1] s).1 k) := by
    rcases lt_or_eq_of_le (show i+1 ≤ q from hi) with hl | he
    · exact hp _ hl (false, k)
    rw [he]
    refine (hp 0 (by omega) (false, k)).congr ?_
    intro s hs
    dsimp only
    rw [(hu.2.2 s hs).2.1]
    rfl
  exact hnext.sub (hp i hi (false, k))

/-- Euler's identity makes each flight length rational without evaluating the norm
    as a rational function on the ambient vector space. -/
theorem flight_time (hp : Propagates F Ω q U) (hu : Family F Ω q U) (hF : SmoothNorm F)
    {i : ℕ} (hi : i < q) : RationalOn F U (fun s => F (chord F Ω i s)) := by
  let v := fun s => ((billiard F Ω)^[i] s).2
  refine (RationalOn.sum Finset.univ
    (fun k s => chord F Ω i s k * momVector F (v s) k)
    (fun k _ => (hp.chord_coord hu hi k).mul (hp i hi (true, k)))).congr ?_
  intro s hs
  dsimp only
  rw [chord, (regular_step (hu.2.2 s hs) hi).cost hF, ← InnerProductSpace.toDual_symm_apply,
    PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rfl

theorem velocity (hp : Propagates F Ω q U) (hu : Family F Ω q U) (hF : SmoothNorm F)
    {i : ℕ} (hi : i < q) (k : Fin d) :
    RationalOn F U (fun s => ((billiard F Ω)^[i] s).2 k) := by
  refine (((hp.flight_time hu hF hi).inv
    (fun s hs => (chord_time (hu.2.2 s hs) hi).1.ne')).mul (hp.chord_coord hu hi k)).congr ?_
  intro s hs
  obtain ⟨ht, he⟩ := chord_time (hu.2.2 s hs) hi
  exact congrArg (fun x : V d => x k) (show (F (chord F Ω i s))⁻¹ • chord F Ω i s = _ from
    (congrArg (fun x : V d => (F (chord F Ω i s))⁻¹ • x) he).trans (inv_smul_smul₀ ht.ne' _))

theorem action (hp : Propagates F Ω q U) (hu : Family F Ω q U) (hF : SmoothNorm F) :
    RationalOn F U (perimeter F Ω q) :=
  RationalOn.sum (Finset.range q) (fun i s => F (chord F Ω i s))
    (fun _ hi => hp.flight_time hu hF (Finset.mem_range.mp hi))

end Propagates
end MinkowskiBilliard.V3

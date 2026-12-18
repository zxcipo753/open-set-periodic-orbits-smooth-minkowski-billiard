module

public import MinkowskiBilliardLean.V4.Odd4n3.OddWalls

/-! The full polygon return on any realization of the two independent sets of germs. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V4.Many4n3
open Real Size
variable [sz : Size]

variable {F : Gauge 2} {f : Param → Free} {Ω : Set (V 2)} {A : Idx → Set (V 2)}

def ix (n : ℕ) : Idx := ⟨n % count, Nat.mod_lt _ (by have := count_large; omega)⟩

@[simp] theorem ix_zero : ix 0 = 0 := Fin.ext (Nat.zero_mod _)

@[simp] theorem ix_val (i : Idx) : ix i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem ix_succ (i : ℕ) : ix (i+1) = step (ix i) := by
  apply Fin.ext
  rw [step_val]
  change (i+1)%count = (i%count+1)%count
  rw [Nat.mod_add_mod]

def flight (F : Gauge 2) (f : Param → Free) (a : Param) (n : ℕ) : State 2 :=
  (point f (ix n) a, normalized F (vel (ix n) a))

theorem initial (F : Gauge 2) (f : Param → Free) :
    (fun a => flight F f a 0) = fun a => (base 0 a, normalized F (vel 0 a)) := by
  ext a
  all_goals simp [flight,point]

theorem vel_ne (i : Idx) (a : Param) : vel i a ≠ 0 := ray_ne i _

theorem initial_smooth (hF : SmoothNorm F) (f : Param → Free) :
    ContDiffAt ℝ 1 (fun a => flight F f a 0) 0 := by
  rw [initial]
  exact ((base_smooth 0).contDiffAt.prodMk ((hF.unit_smooth (vel_ne 0 0)).comp 0
    (vel_smooth 0).self_of_nhds.1)).of_le (by simp)

theorem switch_speed : dShift 0 (-1) (x 0) ≠ 0 := by
  have hw : 0 < weight R := by unfold weight; linarith [ratio_small,n_real]
  have hc := c_pos
  simp only [dShift,x,Prod.fst_zero,Prod.snd_zero,add_zero,sub_self,zero_mul,mul_zero,
    zero_smul, mul_one,add_zero]
  have he : e 0 ≠ 0 := by
    intro h
    have h' := ee 0
    rw [h,inner_zero_left] at h'
    exact zero_ne_one h'
  exact smul_ne_zero (by simp [hc.ne',hw.ne']) he

theorem momentum_speed : M 0 0 ≠ 0 := by
  intro he
  exact M_Jv_ne 0 (by rw [he,zero_apply])

/-- The velocity component detects t through momentum. The first contact
then detects z through its nonvanishing speed in the variable 1+z+t. -/
theorem initial_injective (hF : SmoothNorm F) (he : DualExtension F) (f : Param → Free) :
    Injective (fderiv ℝ (fun a => flight F f a 0) 0) := by
  let s := fun a => flight F f a 0
  have hd := ((initial_smooth hF f).differentiableAt one_ne_zero).hasFDerivAt
  have hg : (momentum F ∘ (fun a => (s a).2)) =ᶠ[𝓝 (0:Param)] mom 0 := by
    filter_upwards [arcs_near he] with a ha
    exact (hF.momentum_unit (vel_ne 0 a)).trans (ha 0)
  have hunit : F (s 0).2 = 1 := hF.unit (vel_ne 0 0)
  have hdm := ((hF.momentum_diff (unit_ne_zero hunit)).hasFDerivAt.comp 0 hd.snd)
  have hp : (fun a => (s a).1) = base 0 := by
    funext a
    simp [s,flight,point]
  apply (LinearMap.ker_eq_bot (f := (fderiv ℝ s 0).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro d hz
  change fderiv ℝ (fun a => flight F f a 0) 0 d = 0 at hz
  have hv : fderiv ℝ (mom 0) 0 d = 0 := by
    rw [← hg.fderiv_eq,hdm.fderiv,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,hz,map_zero,map_zero]
  have hm : mom 0 = arc 0 ∘ (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    rw [mom_slot,slot,ite_eq_left (show (0:Idx).val < cut by rw [Fin.val_zero]; have := cut_large; omega)]
  have ha := ((arc_smooth 0).differentiable (by simp) 0).hasDerivAt.hasFDerivAt
  have heq : HasFDerivAt (mom 0)
      ((ContinuousLinearMap.toSpanSingleton ℝ (M 0 0)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) 0 := by
    rw [hm]
    exact ha.comp 0 (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  rw [heq.fderiv] at hv
  change d.1 • M 0 0 = 0 at hv
  have ht := (smul_eq_zero.mp hv).resolve_right momentum_speed
  have hx : fderiv ℝ (base 0) 0 d = 0 := by
    rw [← hp,hd.fst.fderiv,ContinuousLinearMap.comp_apply,hz,map_zero]
  rw [dbase₀,ht,add_zero] at hx
  exact Prod.ext ht ((smul_eq_zero.mp hx).resolve_right switch_speed)

theorem polygons (hF : SmoothNorm F) (he : DualExtension F) (ho : IsOpen Ω)
    (hc : Convex ℝ Ω) (ha : WallExtension Ω A)
    (hf : f 0 = 0) (hfc : ContinuousAt f 0)
    (hc' : ∀ᶠ a in 𝓝 (0:Param), Closes a (f a)) :
    ∀ᶠ a in 𝓝 (0:Param), Polygon F Ω count (flight F f a) ∧
      ∀ i, point f i a ∈ A i := by
  filter_upwards [walls_near ha hf hfc,arcs_near he,crossings,hc'] with a hw hp hcr hcl
  have hb (j : Idx) := ha.boundary (hw j).1
  have href (j : Idx) : Reflects F Ω (point f j a) (normalized F (vel (step.symm j) a))
      (normalized F (vel j a)) := by
    obtain ⟨g,hg,k,hk,heq⟩ := (hw j).2
    apply reflection_from_jump hF (vel_ne _ _) (vel_ne _ _) hg hk
    · rw [hp,hp]; exact heq
    · rw [hp,hp]; exact (hcr j).1
    · rw [hp,hp]; exact (hcr j).2
  have hz : ix count = 0 := Fin.ext (Nat.mod_self _)
  refine ⟨⟨by have := count_large; omega, by simp only [flight,hz,ix_zero], ?_, ?_⟩, fun i => (hw i).1⟩
  · intro i hi hi' h
    have hne : ix i ≠ 0 := by
      intro e
      have hval := congrArg Fin.val e
      change i % count = 0 at hval
      rw [Nat.mod_eq_of_lt hi'] at hval
      omega
    change point f (ix i) a = point f (ix 0) a at h
    rw [ix_zero] at h
    exact disjoint_left.mp (ha.separate hne) (hw (ix i)).1 (by rw [h]; exact (hw 0).1)
  · intro i _
    let j : Idx := ix i
    have hj : ix (i+1) = step j := ix_succ i
    obtain ⟨g,hg,-,hout,-⟩ := href j
    have r := href (step j)
    rw [Equiv.symm_apply_apply] at r
    obtain ⟨t,ht,ht'⟩ := hcl j
    obtain ⟨s,hs,hs'⟩ := hF.flight_time (vel_ne j a) ht
      (show point f (step j) a - point f j a = _ from ht')
    unfold flight
    rw [hj]
    refine ⟨⟨hb j,hF.unit (vel_ne j a),g,hg,hout⟩, ?_,hF.unit (vel_ne _ _),r⟩
    change FirstFlight Ω (point f j a) (normalized F (vel j a)) (point f (step j) a)
    rw [hs']
    exact convex_firstFlight ho hc hg hout hs (hs' ▸ hb (step j))

theorem exact_perimeter (hF : SmoothNorm F) (ho : IsOpen Ω) {a : Param}
    (hm : ∀ j, momentum F (vel j a) = mom j a)
    (hpoly : Polygon F Ω count (flight F f a)) :
    perimeter F Ω count (flight F f a 0) = count := by
  rw [hpoly.action hF ho,← Fin.sum_univ_eq_sum_range,← action_constant f a]
  apply Finset.sum_congr rfl
  intro i _
  have hs : ix (i.val + 1) = step i := by rw [ix_succ,ix_val]
  unfold flight
  rw [hs,ix_val]
  exact congrArg (fun l : Cov => l _) ((hF.momentum_unit (vel_ne i a)).trans (hm i))

theorem polygon_of_extensions (hF : SmoothNorm F) (he : DualExtension F)
    (ht : Table Ω) (hc : Convex ℝ Ω) (ha : WallExtension Ω A) :
    OpenFamily F Ω count := by
  obtain ⟨f,hf,hs⟩ := closure
  have h := polygons hF he ht.2.2.1 hc ha hf hs.self_of_nhds.1.continuousAt
    (hs.mono fun _ h => (h.2 _).mpr rfl)
  let prop := fun s => perimeter F Ω count s = count ∧
    ∀ i : Idx, ((billiard F Ω)^[i.val] s).1 ∈ A i
  have pp : ∀ᶠ a in 𝓝 (0:Param), prop (flight F f a 0) := by
    filter_upwards [h,arcs_near he] with a h' hm
    refine ⟨exact_perimeter hF ht.2.2.1 hm h'.1, fun i => ?_⟩
    rw [h'.1.iterate hF ht.2.2.1 _ i.isLt.le]
    change point f (ix i.val) a ∈ A i
    rw [ix_val]
    exact h'.2 i
  have dim : Module.finrank ℝ Param = 2*(2-1) := by simp [Param,Module.finrank_prod]
  obtain ⟨U,hu,-⟩ := family_of_polygons (by decide : 1 ≤ 2) hF ht.2.2.1 dim
    (initial_smooth hF f) (initial_injective hF he f) (h.mono fun _ hz => hz.1) pp
  exact ⟨U,hu⟩

end V4.Many4n3
end MinkowskiBilliard

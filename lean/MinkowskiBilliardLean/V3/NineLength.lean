module

public import MinkowskiBilliardLean.V3.NineRadial

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

open Smoothing Real

theorem periodic_rate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {p : ℝ} (hd : Differentiable ℝ f) (hp : Periodic f p) :
    Periodic (deriv f) p := by
  intro t
  have h := (hd (t+p)).hasDerivAt.scomp t ((hasDerivAt_id' t).add_const p)
  have he : f ∘ (fun x => x+p) = f := funext hp
  rw [he,one_smul] at h
  exact h.deriv.symm

theorem increment {f : ℝ → ℝ} {p : ℝ} (hd : Differentiable ℝ f)
    (hp : Periodic (deriv f) p) (t : ℝ) : f (t+p) = f t + (f p - f 0) := by
  let g := fun s => f (s+p)
  let h := fun s => f s + (f p - f 0)
  have dg (s : ℝ) : HasDerivAt g (deriv f s) s := by
    have hh := (hd (s+p)).hasDerivAt.comp s ((hasDerivAt_id' s).add_const p)
    rw [mul_one,hp s] at hh
    exact hh
  have dh (s : ℝ) : HasDerivAt h (deriv f s) s := (hd s).hasDerivAt.add_const _
  exact isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
    (f := g) (g := h) (fun s _ => (dg s).differentiableAt.differentiableWithinAt)
    (fun s _ => (dh s).differentiableAt.differentiableWithinAt)
    (fun s _ => (dg s).deriv.trans (dh s).deriv.symm) (mem_univ 0)
    (by simp [g,h]) (mem_univ t)

def speed (t : ℝ) := ‖deriv polar t‖
def lengthTo := primitive speed
def perimeterL := lengthTo (2*π)

theorem speed_pos (t : ℝ) : 0 < speed t := norm_pos_iff.mpr (polar_regular t)
theorem speed_smooth : ContDiff ℝ ∞ speed :=
  (contDiff_infty_iff_deriv.mp polar_smooth).2.norm ℝ polar_regular

theorem length_smooth : ContDiff ℝ ∞ lengthTo := smooth_primitive speed_smooth
theorem length_zero : lengthTo 0 = 0 := by simp [lengthTo,primitive]
theorem length_rate : deriv lengthTo = speed :=
  funext fun t => (primitive_deriv speed_smooth.continuous t).deriv
theorem length_mono : StrictMono lengthTo :=
  strictMono_of_deriv_pos (by rw [length_rate]; exact speed_pos)
theorem length_pos : 0 < perimeterL := length_zero ▸ length_mono two_pi_pos

theorem length_add (t : ℝ) : lengthTo (t+2*π) = lengthTo t + perimeterL := by
  have h : Periodic (deriv lengthTo) (2*π) := by
    rw [length_rate]
    intro s
    rw [speed,speed,periodic_rate (polar_smooth.differentiable (by simp)) polar_period s]
  simpa only [perimeterL,length_zero,sub_zero] using increment (length_smooth.differentiable (by simp)) h t

theorem length_signed (n : ℕ) :
    lengthTo (n*(2*π)) = n*perimeterL ∧ lengthTo (-(n*(2*π))) = -(n*perimeterL) := by
  induction n with
  | zero => simp [length_zero]
  | succ n ih =>
    push_cast
    rw [add_mul,one_mul,add_mul,one_mul,length_add,ih.1]
    have he := length_add (-(n*(2*π)+2*π))
    rw [show -(n*(2*π)+2*π)+2*π = -(n*(2*π)) by ring,ih.2] at he
    exact ⟨rfl,by linarith⟩

theorem length_surj : Surjective lengthTo := by
  apply length_smooth.continuous.surjective
  · apply length_mono.monotone.tendsto_atTop_atTop
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt (x/perimeterL)
    exact ⟨_,((div_lt_iff₀ length_pos).mp hn).le.trans (length_signed n).1.ge⟩
  · apply length_mono.monotone.tendsto_atBot_atBot
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt (-x/perimeterL)
    exact ⟨-(n*(2*π)),by rw [(length_signed n).2]; linarith [(div_lt_iff₀ length_pos).mp hn]⟩

def angle := invFun lengthTo
theorem angle_length (t : ℝ) : angle (lengthTo t) = t := leftInverse_invFun length_mono.injective _
theorem length_angle (s : ℝ) : lengthTo (angle s) = s := invFun_eq (length_surj s)
theorem angle_zero : angle 0 = 0 := by simpa [length_zero] using angle_length 0

theorem angle_smooth : ContDiff ℝ ∞ angle := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  obtain ⟨t,rfl⟩ := length_surj s
  have ht := length_smooth.contDiffAt (x := t)
  have hn : deriv lengthTo t ≠ 0 := by rw [length_rate]; exact (speed_pos t).ne'
  have he : ∀ᶠ y in 𝓝 t, angle (lengthTo y) = y := Eventually.of_forall angle_length
  have de := (ht.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hn
  have hc := ht.to_localInverse de (by simp)
  exact hc.congr_of_eventuallyEq (((ht.hasStrictDerivAt (by simp)).hasStrictFDerivAt_equiv hn).localInverse_unique he)

theorem angle_rate (t : ℝ) : deriv angle (lengthTo t) * speed t = 1 := by
  have hh := (angle_smooth.differentiable (by simp) (lengthTo t)).hasDerivAt.comp t
    (length_smooth.differentiable (by simp) t).hasDerivAt
  rw [show angle ∘ lengthTo = id by ext; exact angle_length _,length_rate] at hh
  exact hh.unique (hasDerivAt_id t)

def γ := polar ∘ angle

theorem γ_smooth : ContDiff ℝ ∞ γ := polar_smooth.comp angle_smooth

theorem γ_period : Periodic γ perimeterL := by
  intro s
  obtain ⟨t,rfl⟩ := length_surj s
  rw [← length_add,γ,comp_apply,comp_apply,angle_length,angle_length,polar_period t]

theorem γ_unit (s : ℝ) : ‖deriv γ s‖ = 1 := by
  obtain ⟨t,rfl⟩ := length_surj s
  have hh := (polar_smooth.differentiable (by simp) (angle (lengthTo t))).hasDerivAt.scomp
    (lengthTo t) (angle_smooth.differentiable (by simp) (lengthTo t)).hasDerivAt
  have hp : 0 < deriv angle (lengthTo t) :=
    pos_of_mul_pos_left (by rw [angle_rate]; norm_num) (speed_pos t).le
  rw [γ,hh.deriv,norm_smul,Real.norm_eq_abs,abs_of_pos hp,angle_length]
  exact angle_rate t

theorem γ_front (s : ℝ) : γ s ∈ frontier Ω := polar_front _

theorem γ_bij : BijOn γ (Ico 0 perimeterL) (frontier Ω) := by
  apply polar_bij.comp
  have hm (s : ℝ) (hs : s ∈ Ico 0 perimeterL) : angle s ∈ Ico 0 (2*π) := by
    constructor
    · rw [← length_mono.le_iff_le,length_zero,length_angle]
      exact hs.1
    · rw [← length_mono.lt_iff_lt,length_angle]
      exact hs.2
  refine ⟨hm,?_,?_⟩
  · intro s _ t _ he
    rw [← length_angle s,← length_angle t,he]
  · intro t ht
    have hn := length_mono.mapsTo_Ico ht
    rw [length_zero] at hn
    exact ⟨_,hn,angle_length t⟩

theorem arcLength : ConvexDraft.Arclength Ω γ perimeterL :=
  ⟨length_pos,γ_smooth,γ_period,γ_bij,γ_unit⟩

theorem γ_seam (i : Idx) : γ 0 ∉ patchSet i := by
  rw [γ,comp_apply,angle_zero]
  exact seam i

end MinkowskiBilliard.Nine.Wide

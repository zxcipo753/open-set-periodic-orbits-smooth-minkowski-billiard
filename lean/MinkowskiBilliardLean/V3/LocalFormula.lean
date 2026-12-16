module

public import MinkowskiBilliardLean.V3.ContactIndependence

/-! Local analytic formulas on a possibly singular set of admissible input data. -/

@[expose] public section
noncomputable section
open Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

variable {A : Type} {E H K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]

def Formula (z : A → Inputs) (a : A) (f : A → E) : Prop :=
  ∃ F : Inputs → E, ContDiffAt ℝ ω F (z a) ∧
    ∀ᶠ y in 𝓝 (z a), ∀ t, z t = y → F y = f t

namespace Formula

variable {z : A → Inputs} {a : A} {f g : A → E} {h : A → H}

theorem const (c : E) : Formula z a (fun _ => c) := ⟨_,contDiffAt_const,Eventually.of_forall
  fun _ _ _ => rfl⟩

theorem input : Formula z a z := ⟨id,contDiffAt_id,Eventually.of_forall fun _ _ ht => ht.symm⟩

theorem comp {T : E → H} (hf : Formula z a f) (ht : ContDiffAt ℝ ω T (f a)) :
    Formula z a (fun x => T (f x)) := by
  obtain ⟨F,hF,he⟩ := hf
  rw [← he.self_of_nhds a rfl] at ht
  exact ⟨_,ht.comp _ hF,he.mono fun _ h t ht => congrArg T (h t ht)⟩

theorem pair (hf : Formula z a f) (hh : Formula z a h) :
    Formula z a (fun x => (f x,h x)) := by
  obtain ⟨F,hF,he⟩ := hf
  obtain ⟨H,hH,he'⟩ := hh
  exact ⟨_,hF.prodMk hH,(he.and he').mono fun _ h t ht => Prod.ext (h.1 t ht) (h.2 t ht)⟩

theorem add (hf : Formula z a f) (hg : Formula z a g) :
    Formula z a (fun x => f x + g x) :=
  (hf.pair hg).comp (T := fun p => p.1+p.2) (contDiffAt_fst.add contDiffAt_snd)

theorem sub (hf : Formula z a f) (hg : Formula z a g) :
    Formula z a (fun x => f x - g x) :=
  (hf.pair hg).comp (T := fun p => p.1-p.2) (contDiffAt_fst.sub contDiffAt_snd)

theorem mul {f g : A → ℝ} (hf : Formula z a f) (hg : Formula z a g) :
    Formula z a (fun x => f x * g x) :=
  (hf.pair hg).comp (T := fun p => p.1*p.2) (contDiffAt_fst.mul contDiffAt_snd)

theorem smul {f : A → ℝ} (hf : Formula z a f) (hg : Formula z a g) :
    Formula z a (fun x => f x • g x) :=
  (hf.pair hg).comp (T := fun p => p.1 • p.2) (contDiffAt_fst.smul contDiffAt_snd)

theorem congr (hf : Formula z a f) (he : ∀ x, f x = g x) : Formula z a g :=
  funext he ▸ hf

theorem pi {ι : Type} [Fintype ι] {F : A → ι → E}
    (hF : ∀ i, Formula z a (fun x => F x i)) : Formula z a F := by
  choose G hG he using hF
  exact ⟨fun x i => G i x,contDiffAt_pi.mpr hG,(eventually_all.mpr he).mono
    fun _ h t ht => funext fun i => h i t ht⟩

theorem eval {ι : Type} [Fintype ι] {F : A → ι → E} (hf : Formula z a F) (i : ι) :
    Formula z a (fun x => F x i) :=
  hf.comp (T := fun p => p i) (by fun_prop)

theorem sum {ι : Type} [Fintype ι] {F : A → ι → E}
    (hF : ∀ i, Formula z a (fun x => F x i)) : Formula z a (fun x => ∑ i, F x i) :=
  (pi hF).comp (T := fun p => ∑ i, p i) (by fun_prop)

theorem prod {ι : Type} [Fintype ι] {F : A → ι → ℝ}
    (hF : ∀ i, Formula z a (fun x => F x i)) : Formula z a (fun x => ∏ i, F x i) :=
  (pi hF).comp (T := fun p => ∏ i, p i) (by fun_prop)

theorem solve [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {L : A → E →L[ℝ] H} (hL : Formula z a L)
    (hi : ∀ v, L a v = 0 → v = 0) (hv : Formula z a (fun t => L t (f t))) :
    Formula z a f := by
  obtain ⟨M,hM⟩ := (L a).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (injective_iff_map_eq_zero _ |>.mpr hi))
  let B := M.toContinuousLinearMap
  have he : (B.comp (L a)).IsInvertible := by
    apply Caps.invertible _ rfl
    intro v h
    exact (DFunLike.congr_fun hM v).symm.trans h
  obtain ⟨T,hT,ht⟩ := hL
  obtain ⟨U,hU,hu⟩ := hv
  have hh : (B.comp (T (z a))).IsInvertible := by rwa [ht.self_of_nhds a rfl]
  have hs : ContDiffAt ℝ ω (fun y => B.comp (T y)) (z a) := contDiffAt_const.clm_comp hT
  refine ⟨fun y => (B.comp (T y)).inverse (B (U y)),
    (hh.contDiffAt_map_inverse.comp (f := fun y => B.comp (T y)) (z a) hs).clm_apply (B.contDiff.contDiffAt.comp (z a) hU),?_⟩
  filter_upwards [ht,hu,hs.continuousAt.eventually hh.eventually_nhds] with y h1 h2 h3 t ht'
  apply h3.inverse_apply_eq.mpr
  rw [h2 t ht',h1 t ht']
  rfl

theorem clm [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] {L : A → E →L[ℝ] H}
    (hL : ∀ v, Formula z a (fun t => L t v)) : Formula z a L := by
  let B := Module.finBasis ℝ E
  let T : (E →L[ℝ] H) →ₗ[ℝ] (Fin (Module.finrank ℝ E) → H) :=
    { toFun := fun M i => M (B i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective T := by
    intro M N h
    have he : M.toLinearMap = N.toLinearMap := B.ext fun i => congrFun h i
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun he v
  obtain ⟨G,hG⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hf : Formula z a (fun t => T (L t)) := pi fun i => hL (B i)
  exact (hf.comp (T := G.toContinuousLinearMap) G.toContinuousLinearMap.contDiff.contDiffAt).congr
    (fun t => DFunLike.congr_fun hG (L t))

end Formula
end MinkowskiBilliard.V3.Planar

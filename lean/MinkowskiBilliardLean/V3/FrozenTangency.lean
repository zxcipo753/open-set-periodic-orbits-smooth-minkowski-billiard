module

public import MinkowskiBilliardLean.V3.SourceParameter

/-! Freezing the coefficients of a tangency equation along one coordinate. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar.Projective

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {a : Plane}

theorem Frozen.change {f : Plane → E} (h : Frozen f a)
    (hf : ∀ᶠ b in 𝓝 a, ContDiffAt ℝ ∞ f b)
    {τ : ℝ → ℝ} (ht : τ 0 = a.1) (hs : ContDiffAt ℝ ∞ τ 0) (r : ℕ) :
    VanishThrough (fun t => f (τ t,a.2) - f a) 0 r := by
  have hc : ContDiffAt ℝ ∞ (fun t => f (t,a.2)) a.1 :=
    hf.self_of_nhds.comp a.1 (contDiffAt_id.prodMk contDiffAt_const)
  exact VanishThrough.comp (f := fun t => f (t,a.2) - f a)
    (by rw [ht]; exact hc.sub contDiffAt_const) hs (by rw [ht]; exact h.vanish hf r)

theorem pair_vanish {f : ℝ → E} {g : ℝ → G} {r : ℕ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hv : VanishThrough f 0 r) (hw : VanishThrough g 0 r) :
    VanishThrough (fun t => (f t,g t)) 0 r := by
  let L := ContinuousLinearMap.inl ℝ E G
  let M := ContinuousLinearMap.inr ℝ E G
  exact (VanishThrough.add (L.contDiff.contDiffAt.comp 0 hf) (M.contDiff.contDiffAt.comp 0 hg)
    (hv.clm_comp L hf) (hw.clm_comp M hg)).congr (Eventually.of_forall fun t => by
      simp [L,M])

theorem freeze_identity {f : Plane → E} (hf : ∀ᶠ b in 𝓝 a, ContDiffAt ℝ ∞ f b)
    (h : Frozen f a) (h' : Frozen (dy f) a)
    {τ : ℝ → ℝ} (ht : τ 0 = a.1) (hs : ContDiffAt ℝ ∞ τ 0)
    {T : (ℝ × E × E) → ℝ} (hT : ContDiffAt ℝ ∞ T (0,f a,dy f a))
    (he : ∀ᶠ t in 𝓝 0, T (t,f (τ t,a.2),dy f (τ t,a.2)) = 0) (r : ℕ) :
    VanishThrough (fun t => T (t,f a,dy f a)) 0 r := by
  have h₁ : ContDiffAt ℝ ∞ (fun t => f (τ t,a.2)) 0 :=
    ContDiffAt.comp _ (by rw [ht]; exact hf.self_of_nhds) (hs.prodMk contDiffAt_const)
  have h₂ : ContDiffAt ℝ ∞ (fun t => dy f (τ t,a.2)) 0 :=
    (show ContDiffAt ℝ ∞ (dy f) (τ 0,a.2) by rw [ht]; exact dy_smooth hf.self_of_nhds).comp
      (f := fun t => (τ t,a.2)) 0 (hs.prodMk contDiffAt_const)
  have hv := pair_vanish (h₁.sub contDiffAt_const) (h₂.sub contDiffAt_const)
    (h.change hf ht hs r) (h'.change (hf.mono fun _ b => dy_smooth b) ht hs r)
  have hz : VanishThrough (fun _ : ℝ => (0:ℝ)) 0 r := by simp [VanishThrough]
  have hw := pair_vanish contDiffAt_const
    ((h₁.sub contDiffAt_const).prodMk (h₂.sub contDiffAt_const)) hz hv
  have hv' : VanishThrough (fun t => (t,f (τ t,a.2),dy f (τ t,a.2)) - (t,f a,dy f a)) 0 r := by
    apply hw.congr
    exact Eventually.of_forall fun t => Prod.ext (sub_self t).symm rfl
  have hh := VanishThrough.postcomp (f := fun t => (t,f (τ t,a.2),dy f (τ t,a.2)))
    (g := fun t => (t,f a,dy f a)) (contDiffAt_id.prodMk (h₁.prodMk h₂))
    (contDiffAt_id.prodMk contDiffAt_const) hT hv'
  apply hh.neg.congr
  filter_upwards [he] with t he'
  rw [he',zero_sub,neg_neg]

abbrev Record := ℝ × P

def vector (A U : P) (H K : Record) : P :=
  H.1 • U - (K.1 + inner ℝ K.2 A) • A

def residual (L M : P →L[ℝ] ℝ) (A U : P) (H K : Record) (s : ℝ) :=
  M (vector A U H K) - s * L (vector A U H K)

theorem residual_field {L M : P →L[ℝ] ℝ} {g : ℝ → ℝ} {A U V : P} {H K : Record}
    {t r u : ℝ} (hl : L V = t) (hm : M V = g t)
    (hq : inner ℝ K.2 V = r*t + u*g t) (h₀ : M (vector A U H K) = 0) :
    residual L M (A-V) U H K (deriv g t) =
      field g (L A) (M A) (L (vector A U H K)) (K.1 + inner ℝ K.2 A) r u t := by
  simp only [residual,vector,map_sub,map_smul,smul_eq_mul,inner_sub_right,hq,hl,hm,field] at h₀ ⊢
  linear_combination h₀

theorem field_of_frozen {L M : P →L[ℝ] ℝ} {g : ℝ → ℝ} {b c d : ℝ}
    (hi : ∀ v, L v = 0 → M v = 0 → v = 0) (hg : Normalized g b c d)
    {f : Plane → Record} (hf : ∀ᶠ w in 𝓝 a, ContDiffAt ℝ ∞ f w)
    (h : Frozen f a) (h' : Frozen (dy f) a)
    {X : ℝ → P} {A U : P}
    (hx : ∀ᶠ t in 𝓝 a.1, ContDiffAt ℝ ∞ X t ∧ deriv X t ≠ 0)
    (hg' : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ g t)
    (he : ∀ᶠ t in 𝓝 a.1, M (X t - X a.1) = g (L (X t - X a.1)))
    (hn : vector (A-X a.1) U (f a) (dy f a) ≠ 0)
    (hv : ∀ᶠ t in 𝓝 a.1, ∃ k : ℝ, k • deriv X t =
      vector (A-X t) U (f (t,a.2)) (dy f (t,a.2))) :
    ∃ z B r u : ℝ, z ≠ 0 ∧ ∀ m ≤ 5,
      iteratedDeriv m (field g (L (A-X a.1)) (M (A-X a.1)) z B r u) 0 = 0 := by
  obtain ⟨τ,hτ,hs,ht⟩ := normalize_parameter hi hg' hx he
  let T : (ℝ × Record × Record) → ℝ := fun p =>
    residual L M (A-X (τ p.1)) U p.2.1 p.2.2 (deriv g p.1)
  have hT : ContDiffAt ℝ ∞ T (0,f a,dy f a) := by
    have hd : ContDiffAt ℝ ∞ (deriv g) 0 :=
      (hg.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hX : ContDiffAt ℝ ∞ X (τ 0) := by rw [hτ]; exact hx.self_of_nhds.1
    have hv : ContDiffAt ℝ ∞ (fun p : ℝ × Record × Record => A-X (τ p.1)) (0,f a,dy f a) :=
      contDiffAt_const.sub (hX.comp (0,f a,dy f a) (hs.comp (0,f a,dy f a) contDiffAt_fst))
    have hw : ContDiffAt ℝ ∞ (fun p : ℝ × Record × Record =>
        vector (A-X (τ p.1)) U p.2.1 p.2.2) (0,f a,dy f a) :=
      (contDiffAt_snd.fst.fst.smul contDiffAt_const).sub
        ((contDiffAt_snd.snd.fst.add (contDiffAt_snd.snd.snd.inner ℝ hv)).smul hv)
    exact (M.contDiff.contDiffAt.comp _ hw).sub
      ((ContDiffAt.comp (g := deriv g) (f := Prod.fst) (0,f a,dy f a) hd contDiffAt_fst).mul (L.contDiff.contDiffAt.comp _ hw))
  have hτt : Tendsto τ (𝓝 0) (𝓝 a.1) := hs.continuousAt.tendsto.mono_right (by rw [hτ])
  have hz : ∀ᶠ t in 𝓝 0, T (t,f (τ t,a.2),dy f (τ t,a.2)) = 0 := by
    filter_upwards [ht,hτt.eventually hv] with t ht' hh
    obtain ⟨k,hk⟩ := hh
    dsimp only [T,residual]
    rw [← hk,map_smul,map_smul,ht'.2.2,smul_eq_mul,smul_eq_mul]
    ring
  have hh := freeze_identity hf h h' hτ hs hT hz 5
  have h0 : M (vector (A-X a.1) U (f a) (dy f a)) = 0 := by
    have hzero := hh.zero_apply
    have h1 := hg.tangent
    rw [iteratedDeriv_one] at h1
    simpa only [T,residual,hτ,h1,zero_mul,sub_zero] using hzero
  obtain ⟨r,u,hq⟩ := expand_form hi (dy f a).2
  refine ⟨L (vector (A-X a.1) U (f a) (dy f a)),
    (dy f a).1 + inner ℝ (dy f a).2 (A-X a.1),r,u,fun e => hn (hi _ e h0),?_⟩
  have hv' : VanishThrough (field g (L (A-X a.1)) (M (A-X a.1))
      (L (vector (A-X a.1) U (f a) (dy f a))) ((dy f a).1 + inner ℝ (dy f a).2 (A-X a.1)) r u)
      0 5 := by
    apply hh.congr
    filter_upwards [ht] with t ht'
    dsimp only [T]
    rw [show A-X (τ t) = A-X a.1 - (X (τ t) - X a.1) by abel]
    exact residual_field ht'.1 ht'.2.1 (by rw [hq,ht'.1,ht'.2.1]) h0
  intro m hm
  rw [iteratedDeriv_eq_iteratedFDeriv,hv' m hm,zero_apply]

end MinkowskiBilliard.V3.Planar.Projective

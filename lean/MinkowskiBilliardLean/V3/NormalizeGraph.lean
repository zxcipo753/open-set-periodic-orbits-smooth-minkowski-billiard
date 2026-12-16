module

public import MinkowskiBilliardLean.V3.CurvedTargets

/-! Affine normalization of a curved planar graph through cubic order. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar.Projective

theorem normalize_quadratic {f : ℝ → ℝ} (hf : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ f t)
    (h0 : f 0 = 0) (h2 : iteratedDeriv 2 f 0 ≠ 0) :
    ∃ a : ℝ, a ≠ 0 ∧ ∃ q : ℝ → ℝ, (∀ t, q t = a * (f t - deriv f 0 * t)) ∧
      (∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ q t) ∧ q 0 = 0 ∧ deriv q 0 = 0 ∧ iteratedDeriv 2 q 0 = 2 := by
  let a := 2 / iteratedDeriv 2 f 0
  let L := (deriv f 0) • ContinuousLinearMap.id ℝ ℝ
  let q := fun t => a * (f t - L t)
  have hL : deriv L 0 = deriv f 0 := by
    rw [show deriv L 0 = fderiv ℝ L 0 1 from rfl,L.hasFDerivAt.fderiv]
    simp [L]
  refine ⟨a,div_ne_zero two_ne_zero h2,q,fun _ => rfl,?_,?_,?_,?_⟩
  · exact hf.mono fun _ h => contDiffAt_const.mul (h.sub L.contDiff.contDiffAt)
  · simp [q,h0]
  · have h := (((hf.self_of_nhds.differentiableAt (by simp)).hasDerivAt.sub
      L.differentiableAt.hasDerivAt).const_mul a).deriv
    rw [hL,sub_self,mul_zero] at h
    exact h
  unfold q
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_sub (hf.self_of_nhds.of_le (by simp))
    L.contDiff.contDiffAt,show iteratedDeriv 2 L 0 = 0 by
      rw [iteratedDeriv_eq_iteratedFDeriv,Formula.linear_zero L (by decide),zero_apply],
    sub_zero]
  exact div_mul_cancel₀ _ h2

theorem normalize_cubic {q : ℝ → ℝ} (hq : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ q t)
    (h0 : q 0 = 0) (h1 : deriv q 0 = 0) (h2 : iteratedDeriv 2 q 0 = 2) :
    ∃ (m : ℝ) (g : ℝ → ℝ) (b c d : ℝ), Normalized g b c d ∧
      (∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ g t) ∧
      ∀ᶠ t in 𝓝 0, g (t+m*q t) = q t := by
  let m := iteratedDeriv 3 q 0 / 12
  let p := fun t : ℝ => t + m*q t
  have hp0 : p 0 = 0 := by simp [p,h0]
  have hp1 : HasDerivAt p 1 0 := by
    have hd := (hasDerivAt_id' (0:ℝ)).add
      ((hq.self_of_nhds.differentiableAt (by simp)).hasDerivAt.const_mul m)
    rwa [h1,mul_zero,add_zero] at hd
  have hp : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ p t :=
    hq.mono fun _ h => contDiffAt_id.add (contDiffAt_const.mul h)
  have hp2 : iteratedDeriv 2 p 0 = m*2 := by
    change iteratedDeriv 2 (fun t => id t + m*q t) 0 = _
    rw [iteratedDeriv_fun_add contDiffAt_id (contDiffAt_const.mul
      (hq.self_of_nhds.of_le (by simp))),iteratedDeriv_const_mul_field,h2,iteratedDeriv_id]
    norm_num
  obtain ⟨r,hr,hl,hs⟩ := Caps.inverse_germ hp0 hp rfl (by
    intro v hv
    have hh := DFunLike.congr_fun hp1.hasFDerivAt.fderiv v
    simpa [hv] using hh.symm)
  let g := q ∘ r
  have ht : Tendsto r (𝓝 0) (𝓝 0) := hs.self_of_nhds.1.continuousAt.tendsto.mono_right (by rw [hr])
  have hg : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ g t :=
    ((ht.eventually hq).and hs).mono fun t h => h.1.comp t h.2.1
  have he : g ∘ p =ᶠ[𝓝 0] q := hl.mono fun _ h => congrArg q h
  have hg' : ContDiffAt ℝ ∞ g (p 0) := by rw [hp0]; exact hg.self_of_nhds
  have hg1 : deriv g 0 = 0 := by
    have h := he.deriv_eq
    rw [deriv_comp 0 (hg'.differentiableAt (by simp)) hp1.differentiableAt,hp0,hp1.deriv,
      mul_one,h1] at h
    exact h
  have hg2 := he.iteratedDeriv_eq 2
  rw [iteratedDeriv_scomp_two (hg'.of_le (by simp)) (hp.self_of_nhds.of_le (by simp)),
    hp0,hp1.deriv,hg1,smul_zero,add_zero,one_pow,one_smul,h2] at hg2
  have hg3 := he.iteratedDeriv_eq 3
  rw [iteratedDeriv_scomp_three (hg'.of_le (by simp)) (hp.self_of_nhds.of_le (by simp)),
    hp0,hp1.deriv,hg1,hg2,hp2] at hg3
  refine ⟨m,g,iteratedDeriv 4 g 0 / 24,iteratedDeriv 5 g 0 / 120,iteratedDeriv 6 g 0 / 720,
    ⟨hg.self_of_nhds,by simp [g,hr,h0],by rwa [iteratedDeriv_one],hg2,?_,by ring,by ring,by ring⟩,
    hg,he⟩
  simp only [one_pow,smul_eq_mul,nsmul_eq_mul,m] at hg3
  linarith

def xy (L : P →L[ℝ] ℝ) (o : P) (u : ℝ → P) (t : ℝ) := L (u t - o)

theorem arc_xy (L : P →L[ℝ] ℝ) (o p : P) (k : Bool) (f : ℝ → ℝ) (t : ℝ) :
    xy L o (arc p k f) t = L (p-o) + t * L (basisVec k) + f t * L (basisVec (!k)) := by
  rw [xy,arc,show p + (t • basisVec k + f t • basisVec (!k)) - o =
    p-o + t • basisVec k + f t • basisVec (!k) by abel]
  simp

theorem arc_xy_jets (L : P →L[ℝ] ℝ) (o p : P) (k : Bool) {f : ℝ → ℝ}
    (hf : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ f t) :
    let x := xy L o (arc p k f)
    (∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ x t) ∧
    deriv x 0 = L (basisVec k) + deriv f 0 * L (basisVec (!k)) ∧
    deriv (deriv x) 0 = iteratedDeriv 2 f 0 * L (basisVec (!k)) := by
  let x := xy L o (arc p k f)
  have h : x = fun t => L (p-o) + t * L (basisVec k) + f t * L (basisVec (!k)) :=
    funext (arc_xy L o p k f)
  have hd : deriv x =ᶠ[𝓝 0] fun t => L (basisVec k) + deriv f t * L (basisVec (!k)) := by
    filter_upwards [hf] with t ht
    rw [h]
    simpa only [one_mul,Pi.add_def] using (((hasDerivAt_id' t).mul_const (L (basisVec k))).const_add
      (L (p-o)) |>.add ((ht.differentiableAt (by simp)).hasDerivAt.mul_const (L (basisVec (!k))))).deriv
  refine ⟨?_,hd.eq_of_nhds,?_⟩
  · change ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ x t
    rw [h]
    exact hf.mono fun _ ht => (contDiffAt_const.add
      (contDiffAt_id.mul contDiffAt_const)).add (ht.mul contDiffAt_const)
  have hh : ContDiffAt ℝ ∞ (deriv f) 0 :=
    (hf.self_of_nhds.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one]
  exact ((((hh.differentiableAt (by simp)).hasDerivAt.mul_const
    (L (basisVec (!k)))).const_add (L (basisVec k))).congr_of_eventuallyEq hd).deriv

theorem normalize_arc {Ω : Set P} (hp : Positive Ω) {p : P} {k : Bool} {f : ℝ → ℝ}
    (hf : GraphAt (frontier Ω) p k f) :
    ∃ (L M : P →L[ℝ] ℝ) (g : ℝ → ℝ) (b c d : ℝ),
      (∀ v, L v = 0 → M v = 0 → v = 0) ∧ Normalized g b c d ∧
      (∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ g t) ∧
      ∀ᶠ v in 𝓝 p, v ∈ frontier Ω → M (v-p) = g (L (v-p)) := by
  obtain ⟨a,ha,q,hq,hs,h0,h1,h2⟩ :=
    normalize_quadratic hf.2.2.1 hf.2.1 (graph_curved hp hf)
  obtain ⟨m,g,b,c,d,hg,hd,he⟩ := normalize_cubic hs h0 h1 h2
  let M := a • (axisMap (!k) - deriv f 0 • axisMap k)
  let L := axisMap k + m • M
  refine ⟨L,M,g,b,c,d,?_,hg,hd,?_⟩
  · intro v hl hm
    have hx : axisMap k v = 0 := by simpa [L,hm] using hl
    have hy : axisMap (!k) v = 0 := by simpa [M,hx,ha] using hm
    exact axes_ext k (hx.trans (map_zero _).symm) (hy.trans (map_zero _).symm)
  have ht : Tendsto (param p k) (𝓝 p) (𝓝 0) :=
    ((param_smooth p k).continuous.tendsto p).mono_right (by simp [param])
  filter_upwards [ht.eventually he,hf.2.2.2] with v hv hv' hm
  have h := hv'.mp hm
  rw [← axis_apply,← axis_apply] at h
  have eq : M (v-p) = q (param p k v) := by simp [M,h,hq,param]
  rw [show L (v-p) = param p k v + m * M (v-p) from rfl,eq,hv]

theorem axes_det {L M : P →L[ℝ] ℝ} (hi : ∀ v, L v = 0 → M v = 0 → v = 0)
    (k : Bool) :
    L (basisVec k) * M (basisVec (!k)) - M (basisVec k) * L (basisVec (!k)) ≠ 0 := by
  intro he
  let u := basisVec k
  let v := basisVec (!k)
  have h₁ : L v • u - L u • v = 0 := by
    apply hi <;> simp only [map_sub,map_smul,smul_eq_mul,u,v]
    · ring
    linear_combination -he
  have h₂ : M v • u - M u • v = 0 := by
    apply hi <;> simp only [map_sub,map_smul,smul_eq_mul,u,v]
    · linear_combination he
    ring
  have hu : axisMap k u = 1 := by cases k <;> simp [axisMap,u,basisVec]
  have hv : axisMap k v = 0 := by cases k <;> simp [axisMap,v,basisVec]
  have h : v = 0 := by
    apply hi
    · simpa [hu,hv] using (show axisMap k (L v • u - L u • v) = 0 by
        rw [h₁,map_zero])
    simpa [hu,hv] using (show axisMap k (M v • u - M u • v) = 0 by
      rw [h₂,map_zero])
  cases k <;> simp [v,basisVec] at h

theorem curved_target {L M : P →L[ℝ] ℝ} (hi : ∀ v, L v = 0 → M v = 0 → v = 0)
    {Ω : Set P} (hp : Positive Ω) {p : P} {k : Bool} {f : ℝ → ℝ}
    (hf : GraphAt (frontier Ω) p k f) (o : P) {g : ℝ → ℝ} {b c d : ℝ}
    (hg : Normalized g b c d) :
    ∀ᶠ t in 𝓝[≠] 0, ∀ z B r u : ℝ, z ≠ 0 →
      ∃ m ≤ 5, iteratedDeriv m (field g (xy L o (arc p k f) t)
        (xy M o (arc p k f) t) z B r u) 0 ≠ 0 := by
  obtain ⟨hx,hx',hx''⟩ := arc_xy_jets L o p k hf.2.2.1
  obtain ⟨hy,hy',hy''⟩ := arc_xy_jets M o p k hf.2.2.1
  apply no_accumulation hx hy _ hg
  rw [hx',hy',hx'',hy'']
  convert mul_ne_zero (graph_curved hp hf) (axes_det hi k) using 1
  ring

end MinkowskiBilliard.V3.Planar.Projective

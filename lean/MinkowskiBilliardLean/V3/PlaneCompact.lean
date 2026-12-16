module

public import MinkowskiBilliardLean.V3.PlaneTrack

/-! Compact exclusion with only a shortest-side ratio and a turning gap as cutoffs. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt
variable (p : Track 2)
def Ordered := p.z.len 0 ≤ p.x.len 0 ∧ p.x.len 0 ≤ p.y.len 0

theorem bounds (h : Ordered p) :
    0 < D p 0 ∧ D p 0 ≤ A p 0 ∧ A p 0 ≤ 1 :=
  ⟨div_pos p.z.pos p.y.pos,div_le_div_of_nonneg_right h.1 p.y.pos.le,
    (div_le_one p.y.pos).mpr h.2⟩

theorem balance : p.y.dir 0 = -(A p 0 • p.x.dir 0 + D p 0 • p.z.dir 0) := by
  apply Motion.normalize_sum p.y.pos
  rw [p.x.expand,p.y.expand,p.z.expand,p.closed]

theorem shape (h : Ordered p) :
    -(1/2) ≤ ⟪p.x.dir 0,p.z.dir 0⟫ ∧ ⟪p.x.dir 0,p.y.dir 0⟫ ≤ 0 ∧
      ⟪p.y.dir 0,p.z.dir 0⟫ ≤ 0 := by
  have hx : ⟪p.x.dir 0,p.x.dir 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq,p.x.unit,one_pow]
  have hz : ⟪p.z.dir 0,p.z.dir 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq,p.z.unit,one_pow]
  obtain ⟨hr',hrs,hs⟩ := bounds p h
  have hs' := hr'.trans_le hrs
  have hr := hrs.trans hs
  have hy := (balance_near p).self_of_nhds
  unfold gap at hy
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (mul_pos hr' hs')
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs)]
  · rw [balance p,inner_neg_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,hx]
    apply le_of_mul_le_mul_right _ hs'
    nlinarith [sq_nonneg (A p 0)]
  rw [balance p,inner_neg_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,hz]
  apply le_of_mul_le_mul_right _ hr'
  nlinarith [sq_nonneg (D p 0)]

theorem exclude {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : Track 2, Circular.Close 3 ε p.F → Ordered p →
      p.x.spin = R (p.x.dir 0) → D p 0 < δ ∨ gap p 0 < δ := by
  by_contra! h
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ)+1)
  have he : Tendsto ε along (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  choose w hc ho hs hd ht using fun n => h (ε n) (by unfold ε; positivity)
  obtain ⟨G,hG,hg⟩ := Equilateral.round_exists 2
  obtain ⟨x,hx,lx⟩ := unit_limit (fun i => (w i).x.dir 0) (fun i => (w i).x.unit)
  obtain ⟨y,hy,ly⟩ := unit_limit (fun i => (w i).y.dir 0) (fun i => (w i).y.unit)
  obtain ⟨z,hz,lz⟩ := unit_limit (fun i => (w i).z.dir 0) (fun i => (w i).z.unit)
  obtain ⟨a,ha,la⟩ := compact_limit (isCompact_Icc (a := δ) (b := 1)) (fun i => A (w i) 0)
    (fun i => ⟨(hd i).trans (bounds _ (ho i)).2.1,(bounds _ (ho i)).2.2⟩)
  obtain ⟨b,hb,lb⟩ := compact_limit (isCompact_Icc (a := δ) (b := 1)) (fun i => D (w i) 0)
    (fun i => ⟨hd i,(bounds _ (ho i)).2.1.trans (bounds _ (ho i)).2.2⟩)
  have hxy : ⟪x,y⟫ ≤ 0 := le_of_tendsto_of_tendsto (lx.inner ly) tendsto_const_nhds
    (Eventually.of_forall fun i => (shape _ (ho i)).2.1)
  have hyz : ⟪y,z⟫ ≤ 0 := le_of_tendsto_of_tendsto (ly.inner lz) tendsto_const_nhds
    (Eventually.of_forall fun i => (shape _ (ho i)).2.2)
  have hzx : -(1/2) ≤ ⟪x,z⟫ := le_of_tendsto_of_tendsto tendsto_const_nhds (lx.inner lz)
    (Eventually.of_forall fun i => (shape _ (ho i)).1)
  have hxz : δ ≤ 1-⟪x,z⟫ := le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_const_nhds.sub (lx.inner lz)) (Eventually.of_forall ht)
  exact Run.impossible ⟨w,ε,he,hc,hs,G,hG,hg,x,y,z,a,b,hx,hy,hz,hδ.trans_le ha.1,
    hδ.trans_le hb.1,lx,ly,lz,la,lb,hxy.trans_lt zero_lt_one,hyz.trans_lt zero_lt_one,
    by linarith,by linarith⟩

end MinkowskiBilliard.V3.Triangle.Regular

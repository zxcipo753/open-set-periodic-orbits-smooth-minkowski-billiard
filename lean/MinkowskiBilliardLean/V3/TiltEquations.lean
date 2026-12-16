module

public import MinkowskiBilliardLean.V3.TiltSystem

/-! Extract the two mixed equations and the common scale from moving frames. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Tilt

variable {d : ℕ}

theorem jump_base {F : Gauge d} (hF : SmoothNorm F) (x y : Side d) :
    jump F x y 0 = momentum F (x.dir 0) - momentum F (y.dir 0) :=
  congrArg₂ (· - ·) (x.momentum_eq hF).eq_of_nhds (y.momentum_eq hF).eq_of_nhds

theorem jumpD {F : Gauge d} (hF : SmoothNorm F) (x y : Side d) :
    HasDerivAt (jump F x y) (H F (x.dir 0) x.spin - H F (y.dir 0) y.spin) 0 :=
  (x.momentumD hF).sub (y.momentumD hF)

theorem side_tangent {F : Gauge d} (hF : SmoothNorm F) (x y z : Side d)
    (h : jump F x y 0 (deriv z.edge 0) = 0) :
    (momentum F (x.dir 0) - momentum F (y.dir 0)) (z.spin + z.rate • z.dir 0) = 0 := by
  rw [jump_base hF,z.edgeD.deriv,map_smul,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left z.pos.ne'

theorem realize (m : Motion d) {ε : ℝ} (hF : SmoothNorm m.F) (hcl : Circular.Close 3 ε m.F)
    (ho : m.z.len 0 ≤ m.x.len 0 ∧ m.x.len 0 ≤ m.y.len 0)
    (hc : ∀ s, m.x.edge s + m.y.edge s + m.z.edge s = 0)
    (hv : ‖m.v‖ = 1) (hp : ⟪m.X,m.v⟫ = 0 ∧ ⟪m.Z,m.v⟫ = 0)
    (ht : m.x.spin = m.v ∧ ‖m.z.spin - m.v‖ ≤ 11*ε)
    (hT : ‖m.T - m.v‖ ≤ 8*ε) (hW : ‖m.W - (m.X+m.Z)‖ ≤ 16*ε)
    (hx : jump m.F m.x m.y 0 (deriv m.x.edge 0) = 0)
    (hz : jump m.F m.y m.z 0 (deriv m.z.edge 0) = 0)
    (hd : DifferentiableAt ℝ m.D 0)
    (hq : Flat (fun s => jump m.F m.y m.z s (m.D s)))
    (L : U d → ℝ → V d) (hL : ∀ w, DifferentiableAt ℝ (L w) 0)
    (e : V d) (he : jump m.F m.x m.y 0 e ≠ 0)
    (hs : ∀ z, ∃ w, ∃ t : ℝ, z = L w 0 + t • e)
    (hJ : ∀ w, Flat (fun s => jump m.F m.x m.y s (L w s)))
    (hM : ∀ w, Flat (fun s => mixed m.F m.x m.y m.T m.D s (L w s)))
    (hK : ∀ w ∈ ({m.T,m.W} : Set (V d)),
      deriv (fun s => form m.F m.x m.y m.z m.T m.D s w) 0 = m.k * m.K w) :
    ∃ n : Motion d, n.Valid ε := by
  obtain ⟨a,b,ha,hb⟩ := moving hs he hL (jumpD hF m.x m.y) (m.mixedD hF hd) hJ hM
  have h := flat_pair (jumpD hF m.y m.z) hd.hasDerivAt hq
  rw [jump_base hF] at ha hb h
  have hk (w : V d) (hw : w ∈ ({m.T,m.W} : Set (V d))) : m.K' w = m.k * m.K w := by
    have hh := (m.formD hF hd).clm_apply (hasDerivAt_const (0:ℝ) w)
    rw [map_zero,add_zero] at hh
    exact hh.deriv.symm.trans (hK w hw)
  exact ⟨{m with a := a, b := b},hF,hcl,ho,hc,hv,hp,ht,hT,hW,
    side_tangent hF _ _ _ hx,side_tangent hF _ _ _ hz,h.1,h.2,ha,hb,
    hk _ (Or.inl rfl),hk _ (Or.inr rfl)⟩

theorem varying_tangent {J : ℝ → Cov d} {L : ℝ → U d →L[ℝ] V d}
    {u : ℝ → U d} (hj : DifferentiableAt ℝ J 0) (hl : DifferentiableAt ℝ L 0)
    (hu : DifferentiableAt ℝ u 0) (h : ∀ w, Flat (fun t => J t (L t w))) :
    Flat (fun t => J t (L t (u t))) := by
  have h₁ := (flat_pair hj.hasDerivAt (hl.hasDerivAt.clm_apply (hasDerivAt_const (0:ℝ) (u 0)))
    (h (u 0))).2
  have h₂ : J 0 (L 0 (deriv u 0)) = 0 := (h (deriv u 0)).1
  have h₃ := hj.hasDerivAt.clm_apply (hl.hasDerivAt.clm_apply hu.hasDerivAt)
  rw [map_zero,add_zero] at h₁
  rw [map_add,h₂,add_zero,h₁] at h₃
  exact ⟨(h (u 0)).1,h₃⟩

end MinkowskiBilliard.V3.Triangle.Tilt

module

public import MinkowskiBilliardLean.V3.EdgeWalls

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

variable (p : Track 2)
def per (t : ℝ) := p.F (p.x.edge t) + p.F (p.y.edge t) + p.F (p.z.edge t)
def scaleK (t : ℝ) := scaledRatio p.F p.A p.B p.C p.Z p.c.2 (p.γ t)
def formK (u v b c : ℝ → ℝ) (t : ℝ) :=
  per p t * nn p t * nn p t *
    (rad p.F p.z t / p.z.len t * v t * v t +
    rad p.F p.x t / p.x.len t * u t * u t +
    rad p.F p.z t / p.z.len t * v t * c t * (rad p.F p.x t / p.x.len t * u t * b t) *
      (p.y.len t / rad p.F p.y t))

def law (t : ℝ) := per p t *
  (rad p.F p.z t / p.z.len t * N p t (p.z.dir t) * N p t (p.z.dir t) +
    rad p.F p.x t / p.x.len t * N p t (p.x.dir t) * N p t (p.x.dir t) +
    rad p.F p.z t / p.z.len t * N p t (p.z.dir t) * (C p t (p.z.dir t)/C p t (p.y.dir t)) *
      (rad p.F p.x t / p.x.len t * N p t (p.x.dir t) * (B p t (p.x.dir t)/B p t (p.y.dir t))) *
        (p.y.len t / rad p.F p.y t))

theorem perS : ContDiffAt ℝ ∞ (per p) 0 := by
  have h (x : Side 2) := (p.norm.2.2 _ x.nz).1.comp 0 x.smooth
  exact ((h p.x).add (h p.y)).add (h p.z)
theorem nnS : ContDiffAt ℝ ∞ (nn p) 0 :=
  (jumpS p.norm p.z p.x).clm_apply contDiffAt_const

theorem formCongr (hr : rad p.F p.y 0 ≠ 0) {u v b c u' v' b' c' : ℝ → ℝ}
    (hu : Congr u u') (hv : Congr v v') (hb : Congr b b') (hc : Congr c c') :
    Congr (formK p u v b c) (formK p u' v' b' c') := by
  have hz := Congr.same ((radS p.norm p.z).div (lenS p.z) p.z.pos.ne')
  have hx := Congr.same ((radS p.norm p.x).div (lenS p.x) p.x.pos.ne')
  have hy := Congr.same ((lenS p.y).div (radS p.norm p.y) hr)
  exact (Congr.same (((perS p).mul (nnS p)).mul (nnS p))).mul
    ((((hz.mul hv).mul hv).add ((hx.mul hu).mul hu)).add
      ((((hz.mul hv).mul hc).mul ((hx.mul hu).mul hb)).mul hy))

theorem normFormula :
    formK p (fun t => N p t (p.x.dir t) / nn p t) (fun t => N p t (p.z.dir t) / nn p t)
      (fun t => B p t (p.x.dir t) / B p t (p.y.dir t))
      (fun t => C p t (p.z.dir t) / C p t (p.y.dir t)) =ᶠ[𝓝 0] law p := by
  filter_upwards [(nnS p).continuousAt.eventually_ne (nnN p)] with t ht
  unfold law formK
  simp only [div_eq_mul_inv]
  field_simp

theorem actualFormula {d : ℝ} (hd : d ≠ 0) (he : p.c.2 = d • p.z.dir 0)
    (hr : rad p.F p.y 0 ≠ 0) :
    formK p (fun t => cr p.x.dir (ta p) t / aa p) (fun t => cr p.z.dir (ta p) t / aa p)
      (fun t => cr p.x.dir (tb p) t / cr p.y.dir (tb p) t)
      (fun t => cr p.z.dir (tc p) t / cr p.y.dir (tc p) t) =ᶠ[𝓝 0]
    fun t => scaleK p t * (d / aa p ^ 2) * (nn p t)^3 := by
  filter_upwards [block p.norm p.x,block p.norm p.y,block p.norm p.z,
    (nnS p).continuousAt.eventually_ne (nnN p),(radS p.norm p.y).continuousAt.eventually_ne hr,
    (crS (direction_smooth p.y) (tbS p)).continuousAt.eventually_ne (transverse p).1,
    (crS (direction_smooth p.y) (tcS p)).continuousAt.eventually_ne (transverse p).2]
      with t hx hy hz hn hr' hb hc
  have hp : length p.F p.A p.B p.C (graph p.Z (0,p.γ t)) = per p t := by
    unfold length graph;dsimp only;rw [p.A.base];rfl
  have hv : impulse p.F p.A p.B p.C (graph p.Z) (0,p.γ t) p.c.2 = d * nn p t := by
    rw [← n_eq,he,map_smul,smul_eq_mul];rfl
  have hg : scaleK p t = per p t *
      ((H p.F (p.z.edge t) (ta p t) (ta p t) + H p.F (p.x.edge t) (ta p t) (ta p t) +
      H p.F (p.z.edge t) (tc p t) (ta p t) * H p.F (p.x.edge t) (ta p t) (tb p t) /
      H p.F (p.y.edge t) (tc p t) (tb p t)) / (d*nn p t)) := by
    rw [scaleK,scaledRatio,hp,geometricRatio];rw [hv];rfl
  rw [hg,hz,hx,hz,hx,hy]
  unfold formK cr
  unfold cr at hb hc
  have ha := aaN p
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

end MinkowskiBilliard.V3.Triangle.Regular.Edge

module

public import MinkowskiBilliardLean.V3.ThinModel
public import MinkowskiBilliardLean.V3.ThirdIdentities

/-! Third-order expansions of the unit and short chords, with the length obtained from its square. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



def L (s a b : ℝ) := s*b - (1-s)*a
def Q (s a b A B : ℝ) :=
  -(1-s)*A + s*B + (1-s)*a^2/2 + k s*a*b + k s*(1/2-p s)*b^2
def R (s a b A B D E : ℝ) :=
  k s * ((-2*p s*b*B-D)+a*(p s*b^2+A)) + s*(E+(1-s)*(D-a*A)) +
  (b+(1-s)*a)*(B+(1-s)*(A-a^2/2)) - L s a b * Q s a b A B

def T (s a c : ℝ) := (1-s)*(a+c)
def U2 (s a c A C : ℝ) :=
  (1-s)*(A+C-(a^2+c^2)/2) + Hs s/(4*s)*(a-c)^2
def U3 (s a c A C D G : ℝ) :=
  (1-s)*(D+G-a*A-c*C) + Hs s/(2*s)*(a-c)*(A-C) - T s a c * Hs s/(8*s^2)*(a-c)^2

variable {s a b c A B C D E G : ℝ} {f x y : ℝ → ℝ}

theorem long_root (hf : ContDiffAt ℝ ∞ f 0) (h0 : f 0 = 1)
    (hx : J x 1 (-a) (-p s*b^2-A) (-2*p s*b*B-D))
    (hy : J y s (b+(1-s)*a) (B+(1-s)*(A-a^2/2)) (E+(1-s)*(D-a*A)))
    (he : ∀ᶠ t in 𝓝 0, f t ^ 2 = k s * (x t)^2 + (y t)^2) :
    J f 1 (L s a b) (Q s a b A B) (R s a b A B D E) := by
  apply J.root hf h0 one_pos
  apply (((hx.sq.scale (k s)).add hy.sq).congr he).replace
  · unfold k;ring
  · unfold L k;ring
  · unfold Q L k;ring
  unfold R;ring

theorem short_root (hs : Small s) (hf : ContDiffAt ℝ ∞ f 0) (h0 : f 0 = 2*s)
    (hx : J x 0 (a-c) (A-C) (D-G))
    (hy : J y (2*s) (T s a c) ((1-s)*(A+C-(a^2+c^2)/2)) ((1-s)*(D+G-a*A-c*C)))
    (he : ∀ᶠ t in 𝓝 0, f t ^ 2 = Hs s * (x t)^2 + (y t)^2) :
    J f (2*s) (T s a c) (U2 s a c A C) (U3 s a c A C D G) := by
  have hp := hs.1
  apply J.root hf h0 (by positivity)
  apply (((hx.sq.scale (Hs s)).add hy.sq).congr he).replace
  · ring
  · ring
  · unfold U2; field_simp; ring
  unfold U2 U3
  field_simp
  ring

theorem long_length {u v w r : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (h0 : f 0 = 1)
    (hu : J u (-1/2) a A D) (hv : J v (-s) (-(1-s)*a) ((1-s)*(a^2/2-A)) ((1-s)*(a*A-D)))
    (hw : J w (1/2) 0 (-p s*b^2) (-2*p s*b*B)) (hr : J r 0 b B E)
    (he : ∀ᶠ t in 𝓝 0, f t ^ 2 = k s * (w t-u t)^2 + (r t-v t)^2) :
    J f 1 (L s a b) (Q s a b A B) (R s a b A B D E) := by
  exact long_root hf h0 ((hw.sub hu).replace (by ring) (by ring) rfl rfl)
    ((hr.sub hv).replace (by ring) (by ring) (by ring) (by ring)) he

theorem short_length {u v w r : ℝ → ℝ} (hs : Small s) (hf : ContDiffAt ℝ ∞ f 0)
    (h0 : f 0 = 2*s) (hu : J u (-1/2) a A D)
    (hv : J v (-s) (-(1-s)*a) ((1-s)*(a^2/2-A)) ((1-s)*(a*A-D)))
    (hw : J w (-1/2) c C G)
    (hr : J r (-s) (-(1-s)*c) ((1-s)*(c^2/2-C)) ((1-s)*(c*C-G)))
    (he : ∀ᶠ t in 𝓝 0, f t ^ 2 = Hs s * (u t-w t)^2 + (-1*v t-r t)^2) :
    J f (2*s) (T s a c) (U2 s a c A C) (U3 s a c A C D G) := by
  apply short_root hs hf h0 ((hu.sub hw).replace (by ring) rfl rfl rfl) _ he
  apply ((hv.scale (-1)).sub hr).replace
  · ring
  · unfold T;ring
  · ring
  · ring

end MinkowskiBilliard.V3.Triangle.Isosceles

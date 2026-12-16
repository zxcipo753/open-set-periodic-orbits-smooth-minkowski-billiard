module

public import MinkowskiBilliardLean.V3.EndpointOpen

/-! After restricting the normal parameter to a neighborhood, endpoint pairs are still Zariski dense in the full product. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {d : ℕ} {Ω D A : Set (V d)} {x y : Fin d → ℂ}
  {X W Y : State d → V d} {U : Set (State d)} {s : State d} {F : Gauge d}
  {p g : MvPolynomial (Fin d) ℂ}

def join (x y : Fin d → ℂ) (i : Vars d) := if i.1 then y i.2 else x i.2

def atRight (q : MvPolynomial (Vars d) ℂ) (y : Fin d → ℂ) :=
  aeval (fun i : Vars d => if i.1 then C (y i.2) else MvPolynomial.X i.2) q

def atLeft (q : MvPolynomial (Vars d) ℂ) (x : Fin d → ℂ) :=
  aeval (fun i : Vars d => if i.1 then MvPolynomial.X i.2 else C (x i.2)) q

theorem eval_right (q : MvPolynomial (Vars d) ℂ) (x y : Fin d → ℂ) :
    eval x (atRight q y) = eval (join x y) q := by
  rw [atRight,substitute_eval]
  congr 2
  funext i
  rcases i with ⟨_|_,i⟩ <;> simp [join]

theorem eval_left (q : MvPolynomial (Vars d) ℂ) (x y : Fin d → ℂ) :
    eval y (atLeft q x) = eval (join x y) q := by
  rw [atLeft,substitute_eval]
  congr 2
  funext i
  rcases i with ⟨_|_,i⟩ <;> simp [join]

theorem Equation.vanish (h : Equation A p) {u : V d} (hu : u ∈ A) :
    eval (complexPoint u) p = 0 := (h.2 p).mpr (dvd_refl _) u hu

theorem Equation.continue (h : Equation A p) (hΩ : Domain Ω)
    {u : V d} (hu : u ∈ frontier Ω) {q : MvPolynomial (Fin d) ℂ}
    (he : ∀ᶠ z in 𝓝 u, z ∈ frontier Ω → z ∈ A ∧ eval (complexPoint z) q = 0)
    (hx : eval x p = 0) : eval x q = 0 := by
  let B := {z ∈ A | eval (complexPoint z) q = 0}
  obtain ⟨i,hi⟩ := rich_projection (A := B) hΩ.1 hu he
  obtain ⟨r,rfl⟩ := (hi.ideal h.1 (fun _ hz => h.vanish hz.1) q).mp (fun _ hz => hz.2)
  rw [map_mul,hx,zero_mul]

def ends (X Y : State d → V d) (s : State d) :=
  join (complexPoint (X s)) (complexPoint (Y s))

theorem Incidence.dense_ends (h : Incidence F U Ω D X W Y)
    (hs : s ∈ U) (ha : A ∈ 𝓝 (W s)) (hp : Equation (X '' U) p) (hg : Equation (Y '' U) g)
    (hx : eval x p = 0) (hy : eval y g = 0) :
    Specializes {t ∈ U | W t ∈ A} (ends X Y) (join x y) := by
  intro q hq
  rw [← eval_right]
  refine hp.continue h.base (h.hit.source s hs) ?_ hx
  filter_upwards [(h.covers s hs).1] with z hz hf
  obtain ⟨t,⟨ht,hw⟩,rfl⟩ := hz hf
  refine ⟨mem_image_of_mem _ ht,?_⟩
  rw [eval_right,← eval_left]
  refine hg.continue h.base (h.hit.target t ht) ?_ hy
  filter_upwards [h.open_target ht (A := A) (by rwa [hw])] with u hu hm
  obtain ⟨a,ha',hb,he,rfl⟩ := hu hm
  exact ⟨mem_image_of_mem _ ha',by rw [eval_left,← he]; exact hq a ⟨ha',hb⟩⟩

end MinkowskiBilliard.V3.Chord

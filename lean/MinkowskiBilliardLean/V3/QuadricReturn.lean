module

public import MinkowskiBilliardLean.V3.QuadricShape
public import MinkowskiBilliardLean.V3.DualStep

/-! Transfer of an actual family on two common quadrics to the explicit
ellipsoid map. No assumption of closure for the explicit map is needed. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace MinkowskiBilliard.V3.Quadric

variable {d q : ℕ} {F : Gauge d} {Ω : Set (V d)} {U : Set (State d)}
  {S T : Set (V d)} {Q P : Quadric d} {a b : State d}

/-- The normal of the momentum surface gives the velocity up to speed.
The conormal of the position surface gives the momentum jump up to scale. -/
structure Match (Q P : Quadric d) (F : Gauge d) (S T : Set (V d)) (a b : State d) : Prop where
  start : a.1 ∈ S
  stop : b.1 ∈ S
  entry : momVector F a.2 ∈ T
  exit : momVector F b.2 ∈ T
  dir : ∃ r : ℝ, 0 < r ∧ P.normal (momVector F a.2) = r • a.2
  jump : ∃ t : ℝ, 0 < t ∧ momVector F a.2 - momVector F b.2 = t • Q.normal b.1

def Carries (Q P : Quadric d) (F : Gauge d) (Ω : Set (V d)) (q : ℕ)
    (U : Set (State d)) (S T : Set (V d)) :=
  ∀ s ∈ U, ∀ i < q, Match Q P F S T ((billiard F Ω)^[i] s) ((billiard F Ω)^[i+1] s)

theorem Carries.balance (h : Carries Q P F Ω q U S T) (hu : Family F Ω q U) :
    (∀ v, ¬ ∀ x ∈ S, 0 < inner ℝ (Q.normal x) v) ∧
    (∀ v, ¬ ∀ x ∈ T, 0 < inner ℝ (P.normal x) v) := by
  obtain ⟨s,hs⟩ := hu.1
  constructor
  · intro v hp
    apply jumps_not_hemispherical (hu.2.2 _ hs) v
    intro i hi
    have hm := h s hs i hi
    obtain ⟨t,ht,he⟩ := hm.jump
    have hv := congrArg (fun w => inner ℝ w v) he
    rw [inner_sub_left,real_inner_smul_left,momVector,momVector,
      InnerProductSpace.toDual_symm_apply,InnerProductSpace.toDual_symm_apply] at hv
    rw [sub_apply,hv]
    exact mul_pos ht (hp _ hm.stop)
  intro v hp
  apply velocities_not_hemispherical (hu.2.2 _ hs) v
  intro i hi
  have hm := h s hs i hi
  obtain ⟨r,hr,he⟩ := hm.dir
  have hv := hp _ hm.entry
  rw [he,real_inner_smul_left,real_inner_comm] at hv
  exact pos_of_mul_pos_right hv hr.le

theorem reflection {x y n : V d} (hP : ∀ v, v ≠ 0 → 0 < inner ℝ v (P.A v))
    (he : P.value y = P.value x) {t : ℝ} (ht : 0 < t) (hj : x-y = t • n) (hn : n ≠ 0) :
    P.normal y = P.normal x -
      (2 * inner ℝ n (P.normal x) / inner ℝ n (P.A n)) • P.A n := by
  have hy : y-x = (-t) • n := by rw [neg_smul,← hj,neg_sub]
  have eq := P.secant he
  rw [hy,map_smul,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm n (P.A n),real_inner_comm n (P.normal x)] at eq
  have et : 2 * inner ℝ n (P.normal x) / inner ℝ n (P.A n) = t := by
    apply (div_eq_iff (hP n hn).ne').mpr
    apply mul_left_cancel₀ ht.ne'
    linarith
  have hs := P.normal_sub x y
  rw [hy,map_smul,neg_smul] at hs
  rw [et,sub_eq_iff_eq_add.mp hs]
  abel

variable {A : V d →L[ℝ] V d} {o : V d}

theorem hit_eq {x y v : V d} {r : ℝ} (hr : 0 < r) (hv : v ≠ 0)
    (hp : ∀ w, w ≠ 0 → 0 < inner ℝ (A w) w)
    (hs : ∀ u w, inner ℝ (A u) w = inner ℝ (A w) u)
    (hx : inner ℝ (A x) x = 1) (hy : inner ℝ (A y) y = 1) (he : y = x+r • v) :
    Ellipsoid.inward A (x,v) ∧ Ellipsoid.hit A x v = y := by
  have h := hp _ hv
  rw [he,map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_right,
    real_inner_smul_left,inner_add_right,real_inner_smul_right,hx,hs v x] at hy
  have eq : -2 * inner ℝ (A x) v = r * inner ℝ (A v) v := by
    apply mul_left_cancel₀ hr.ne'
    linarith
  refine ⟨⟨hx,show inner ℝ (A x) v < 0 by linarith [mul_pos hr h]⟩,?_⟩
  rw [Ellipsoid.hit,Ellipsoid.time,eq,mul_div_cancel_right₀ _ h.ne',he]

def lift (o : V d) (P : Quadric d) (F : Gauge d) (s : State d) : State d :=
  (s.1-o,P.normal (momVector F s.2))

theorem advance (hP : P.On T) (hp : ∀ v, v ≠ 0 → 0 < inner ℝ (A v) v)
    (hs : ∀ x y, inner ℝ (A x) y = inner ℝ (A y) x)
    (hb : ∀ v, v ≠ 0 → 0 < inner ℝ v (P.A v))
    (hc : ∀ x ∈ S, inner ℝ (A (x-o)) (x-o) = 1)
    (hn : ∀ x ∈ S, ∃ R : ℝ, 0 < R ∧ Q.normal x = R • A (x-o))
    (hm : Match Q P F S T a b) (h : Step F Ω a b) :
    Ellipsoid.inward A (a.1-o,a.2) ∧
    Ellipsoid.WithMetric.step A P.A (lift o P F a) = lift o P F b := by
  have hx := hc _ hm.start
  have hy := hc _ hm.stop
  obtain ⟨r,hr,he⟩ := hm.dir
  obtain ⟨l,hl,el,-⟩ := h.2.1.2
  have hd : b.1-o = (a.1-o) + l • a.2 := by rw [el]; abel
  have hi := (hit_eq hl (unit_ne_zero h.1.2.1) hp hs hx hy hd).1
  have hf : b.1-o = (a.1-o) + (l/r) • P.normal (momVector F a.2) := by
    rw [he,smul_smul,div_mul_cancel₀ _ hr.ne',← hd]
  have hh := (hit_eq (div_pos hl hr) (hP.regular _ hm.entry) hp hs hx hy hf).2
  obtain ⟨t,ht,et⟩ := hm.jump
  obtain ⟨R,hR,eR⟩ := hn _ hm.stop
  rw [eR,smul_smul] at et
  have hn' : A (b.1-o) ≠ 0 := fun h => by simp [h] at hy
  have hm' := reflection hb ((hP.eq _ hm.exit).trans (hP.eq _ hm.entry).symm)
    (mul_pos ht hR) et hn'
  refine ⟨hi,?_⟩
  simp only [Ellipsoid.WithMetric.step,lift,hh,hm']


theorem no_family (hd : 2 ≤ d) (hF : SmoothNorm F) (hu : Family F Ω q U)
    (hQ : Q.On S) (hP : P.On T) (h : Carries Q P F Ω q U S T) : False := by
  obtain ⟨h1,h2⟩ := h.balance hu
  obtain ⟨o,R,hR,hpos,ho,hc⟩ := hQ.ellipsoid h1
  let A := R⁻¹ • Q.A
  have hp (v : V d) (hv : v ≠ 0) : 0 < inner ℝ (A v) v := by
    rw [show A v = R⁻¹ • Q.A v from rfl,real_inner_smul_left]
    exact mul_pos (inv_pos.mpr hR) (hpos v hv)
  have hs (x y : V d) : inner ℝ (A x) y = inner ℝ (A y) x := by
    simp only [A,smul_apply,real_inner_smul_left,Q.symm x y]
  have hb (v : V d) (hv : v ≠ 0) : 0 < inner ℝ v (P.A v) := by
    rw [real_inner_comm]; exact hP.positive h2 v hv
  have hc' (x : V d) (hx : x ∈ S) : inner ℝ (A (x-o)) (x-o) = 1 := by
    rw [show A (x-o) = R⁻¹ • Q.A (x-o) from rfl,real_inner_smul_left,hc x hx,
      inv_mul_cancel₀ hR.ne']
  have hn (x : V d) (_ : x ∈ S) : ∃ r : ℝ, 0 < r ∧ Q.normal x = r • A (x-o) :=
    ⟨R,hR,by rw [ho,show A (x-o) = R⁻¹ • Q.A (x-o) from rfl,smul_inv_smul₀ hR.ne']⟩
  apply Ellipsoid.WithMetric.no_family hp hs hb o hd hF hu
  · intro s hs'
    exact (advance hP hp hs hb hc' hn (h _ hs' 0 (hu.2.2 _ hs').1)
      (regular_step (hu.2.2 _ hs') (hu.2.2 _ hs').1)).1
  intro s hs'
  have hr := hu.2.2 _ hs'
  have iter (i : ℕ) (hi : i ≤ q) :
      (Ellipsoid.WithMetric.step A P.A)^[i] (lift o P F s) =
        lift o P F ((billiard F Ω)^[i] s) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply',ih (by omega)]
      exact (advance hP hp hs hb hc' hn (h _ hs' i hi) (regular_step hr hi)).2
  have ret := iter q le_rfl
  rw [hr.2.1] at ret
  obtain ⟨r,hpr,he⟩ := (h s hs' 0 hr.1).dir
  change P.normal (momVector F s.2) = _ at he
  have he' : lift o P F s = (s.1-o,r • s.2) := Prod.ext rfl he
  have eq := Ellipsoid.WithMetric.position_scale (A := A) (B := P.A) (s.1-o,s.2) hpr.ne' q
  rw [← show ((s.1-o,s.2).1,r • (s.1-o,s.2).2) = lift o P F s from he'.symm] at ret
  exact eq.symm.trans (congrArg Prod.fst ret)

end MinkowskiBilliard.V3.Quadric

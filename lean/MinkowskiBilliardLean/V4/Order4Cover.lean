module

public import MinkowskiBilliardLean.V4.Order4CaseH3

/-! Explicit 8-parameter reconstruction for the `h = 3` regime and the complete
countable open `Inputs17` cover `order4_countable_cover` of all `Order4Config`
fifth-order support jets. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V4

open V3 V3.Planar

/-! ### Part 1: Explicit 8-parameter algebraic reduction in Case `h = 3` -/

/-! ### Part 2: Countable smooth 17-parameter cover of ALL `Order4Config` support 5-jets -/

inductive Chart5Idx where
  | case5 (b : Axis) (σ : Fin 3 → Bool)
      (S3 S4 S5 : Finset Idx) (r3 : S3 → Fin 4) (r4 : S4 → Fin 5) (r5 : S5 → Fin 6)
      (e3 : Fin 2 ≃ {i : Idx // i ∉ S3}) (e4 : Fin 1 ≃ {i : Idx // i ∉ S4}) (e5 : Fin 1 ≃ {i : Idx // i ∉ S5})
  | case4 (b : Axis) (σ : Fin 3 → Bool) (j0 : Fin 3)
      (S3 S4 S5 : Finset Idx) (r3 : S3 → Fin 4) (r4 : S4 → Fin 5) (r5 : S5 → Fin 6)
      (e3 : Fin 2 ≃ {i : Idx // i ∉ S3}) (e4 : Fin 2 ≃ {i : Idx // i ∉ S4}) (e5 : Fin 2 ≃ {i : Idx // i ∉ S5})
  | case3 (b : Axis) (σ : Fin 3 → Bool) (j0 : Fin 3)
      (S3 S4 S5 : Finset Idx) (r3 : S3 → Fin 4) (r4 : S4 → Fin 5) (r5 : S5 → Fin 6)
      (e3 : Fin 3 ≃ {i : Idx // i ∉ S3}) (e4 : Fin 3 ≃ {i : Idx // i ∉ S4}) (e5 : Fin 3 ≃ {i : Idx // i ∉ S5})

def unpackFree {S : Finset Idx} {m : ℕ} (e : Fin m ≃ {i : Idx // i ∉ S}) (off : ℕ)
    (hoff : off + m ≤ 17) (x : Inputs17) : Idx → ℝ :=
  fun i => if hi : i ∈ S then 0 else x ⟨off + (e.symm ⟨i, hi⟩).val, by omega⟩

def base5_X (x : Inputs17) : Idx → P
  | (j, false) => if j = 0 then 0 else if j = 1 then direction (x 0) else !₂[x 1, x 2]
  | (j, true) => if j = 0 then !₂[x 3, x 4] else if j = 1 then !₂[x 5, x 6] else !₂[x 7, x 8]

def base5_d1 (b : Axis) (x : Inputs17) : Idx → ℝ :=
  let X := base5_X x
  let d0 := baseH3_d0 b X
  let ev : Six := eEdge b (fun i k => if k = 0 then d0 i else 0)
  let dt : Fin 3 → ℝ := fun j =>
    normalCoeff X b (j, true) * (if j = 0 then x 9 else if j = 1 then x 10 else x 11)
  let dvTmp : Six := fun i => if i.2 then dt i.1 else 0
  fun i => match i with
    | (j, true) => if j = 0 then x 9 else if j = 1 then x 10 else x 11
    | (j, false) =>
      (ev (j, false) ^ 2 / dt j + ev (j - 1, true) ^ 2 / dt (j - 1) +
        Moff dvTmp ev j * Moff dvTmp ev (j - 1) / Moff dvTmp ev (j + 1)) /
      normalCoeff X b (j, false)

def base4_d1 (b : Axis) (j0 : Fin 3) (x : Inputs17) : Idx → ℝ :=
  let X := base5_X x
  let d0 := baseH3_d0 b X
  let ev : Six := eEdge b (fun i k => if k = 0 then d0 i else 0)
  let d_j0 : ℝ := normalCoeff X b (j0, true) * x 9
  let d_j1 : ℝ := normalCoeff X b (j0 + 1, true) * x 10
  let d_j2 : ℝ := (ev (j0, true) * ev (j0 + 2, false) * ev (j0 + 2, true)) /
    (ev (j0, false) * ev (j0 + 1, false) * ev (j0 + 1, true)) * d_j1
  let dt : Fin 3 → ℝ := fun j => if j = j0 then d_j0 else if j = j0 + 1 then d_j1 else d_j2
  let dvTmp : Six := fun i => if i.2 then dt i.1 else 0
  fun i => match i with
    | (j, true) => dt j / normalCoeff X b (j, true)
    | (j, false) =>
      (ev (j, false) ^ 2 / dt j + ev (j - 1, true) ^ 2 / dt (j - 1) +
        Moff dvTmp ev j * Moff dvTmp ev (j - 1) / Moff dvTmp ev (j + 1)) /
      normalCoeff X b (j, false)

def chart5Data (c : Chart5Idx) (x : Inputs17) : (Idx → P) × Jet5 :=
  match c with
  | .case5 b _ S3 S4 S5 r3 r4 r5 e3 e4 e5 =>
    let X := base5_X x
    (X, reconstructJet5 b S3 S4 S5 r3 r4 r5 X (baseH3_d0 b X) (base5_d1 b x)
      (unpackFree e3 12 (by decide) x) (unpackFree e4 14 (by decide) x) (unpackFree e5 15 (by decide) x))
  | .case4 b _ j0 S3 S4 S5 r3 r4 r5 e3 e4 e5 =>
    let X := base5_X x
    (X, reconstructJet5 b S3 S4 S5 r3 r4 r5 X (baseH3_d0 b X) (base4_d1 b j0 x)
      (unpackFree e3 11 (by decide) x) (unpackFree e4 13 (by decide) x) (unpackFree e5 15 (by decide) x))
  | .case3 b _ j0 S3 S4 S5 r3 r4 r5 e3 e4 e5 =>
    let X := baseH3_X (x 0) !₂[x 1, x 2] j0 (x 3) (x 4) !₂[x 5, x 6] (x 7)
    (X, reconstructJet5 b S3 S4 S5 r3 r4 r5 X (baseH3_d0 b X)
      (baseH3_d1 b (x 0) !₂[x 1, x 2] j0 (x 3) (x 4) !₂[x 5, x 6] (x 7))
      (unpackFree e3 8 (by decide) x) (unpackFree e4 11 (by decide) x) (unpackFree e5 14 (by decide) x))

def chart5Axis : Chart5Idx → Axis
  | .case5 b .. => b
  | .case4 b .. => b
  | .case3 b .. => b

def chart5Orient : Chart5Idx → (Fin 3 → Bool)
  | .case5 _ σ .. => σ
  | .case4 _ σ .. => σ
  | .case3 _ σ .. => σ

def chart5Theta (c : Chart5Idx) (x : Inputs17) : Fin 3 → ℝ :=
  let (_, d) := chart5Data c x
  fun j => graphToAngle (chart5Axis c (j, true)) (chart5Orient c j) (d (j, true))

def chart5Jet (c : Chart5Idx) (x : Inputs17) : JetList5 :=
  let (X, d) := chart5Data c x
  fun j => graphToSupportJet5 (chart5Axis c (j, true)) (chart5Orient c j) (X (j, true)) (d (j, true))

def chart5Domain (c : Chart5Idx) : Set Inputs17 :=
  {x |
    let (X, d) := chart5Data c x
    let b := chart5Axis c
    let dv := dDiag X b d
    let ev := eEdge b d
    (∀ i : Idx, normalCoeff X b i ≠ 0) ∧
    (∀ i : Idx, ev i ≠ 0) ∧
    (∀ j : Fin 3, dv (j, true) ≠ 0) ∧
    (∀ j : Fin 3, Moff dv ev j ≠ 0) ∧
    schurDiag dv ev 2 ≠ 0 ∧
    (∀ j : Fin 3, d (j, true) 1 ≠ 0) ∧
    Pairwise (fun j₁ j₂ : Fin 3 =>
      direction (chart5Theta c x j₁) ≠ direction (chart5Theta c x j₂) ∧
      direction (chart5Theta c x j₁) ≠ -direction (chart5Theta c x j₂)) ∧
    match c with
    | .case5 _ _ S3 S4 S5 r3 r4 r5 _ _ _ =>
      (vanderMat 3 S3 r3 dv ev).det ≠ 0 ∧ (vanderMat 4 S4 r4 dv ev).det ≠ 0 ∧ (vanderMat 5 S5 r5 dv ev).det ≠ 0
    | .case4 _ _ _ S3 S4 S5 r3 r4 r5 _ _ _ =>
      (vanderMat 3 S3 r3 dv ev).det ≠ 0 ∧ (vanderMat 4 S4 r4 dv ev).det ≠ 0 ∧ (vanderMat 5 S5 r5 dv ev).det ≠ 0
    | .case3 _ _ j0 S3 S4 S5 r3 r4 r5 _ _ _ =>
      let dj : Fin 3 → P := fun j => X (j + 1, false) - X (j, false)
      let lam : Fin 3 → ℝ := fun j => if j = j0 then 1 else if j = j0 + 1 then x 3 else x 4
      let U : Fin 3 → P := fun j => (1 / 2 : ℝ) • (lam j • dj j - lam (j + 1) • dj (j + 1) + lam (j + 2) • dj (j + 2))
      let V1 : Fin 3 → P := fun j => (1 / inner ℝ (U j) (rotJ (dj j))) • rotJ (dj j)
      let Q1 : Fin 3 → P := fun j => (-1 / normalCoeff X b (j, false)) • basisVec (!(b (j, false)))
      let CQ : ℝ := ∑ j : Fin 3, inner ℝ (Q1 j) (V1 (j - 1) + V1 j)
      let k := baseH3_k b (x 0) !₂[x 1, x 2] j0 (x 3) (x 4) !₂[x 5, x 6] (x 7)
      det2 (U 1) (U 2) ≠ 0 ∧ (∀ j : Fin 3, inner ℝ (U j) (rotJ (dj j)) ≠ 0) ∧
      CQ ≠ 0 ∧ k ≠ 0 ∧
      (∀ j : Fin 3, axisMap (b (j, false)) (U j) ≠ 0) ∧
      (∀ j : Fin 3, axisMap (b (j, true)) (k • V1 j) ≠ 0) ∧
      (vanderMat 3 S3 r3 dv ev).det ≠ 0 ∧ (vanderMat 4 S4 r4 dv ev).det ≠ 0 ∧ (vanderMat 5 S5 r5 dv ev).det ≠ 0}

theorem chart5Idx_countable : Countable Chart5Idx := by
  let ind (S : Finset Idx) : Idx → Bool := fun i => decide (i ∈ S)
  have hind : Function.Injective ind := by
    intro S1 S2 h
    ext i
    have := congrFun h i
    simpa [ind] using this
  let f : Chart5Idx →
      (Axis × (Fin 3 → Bool) × ((Idx → Bool) × (Idx → Bool) × (Idx → Bool)) ×
        ((Idx → Fin 4) × (Idx → Fin 5) × (Idx → Fin 6)) ×
        ((Fin 2 → Idx) × (Fin 1 → Idx) × (Fin 1 → Idx))) ⊕
      (Axis × (Fin 3 → Bool) × Fin 3 × ((Idx → Bool) × (Idx → Bool) × (Idx → Bool)) ×
        ((Idx → Fin 4) × (Idx → Fin 5) × (Idx → Fin 6)) ×
        ((Fin 2 → Idx) × (Fin 2 → Idx) × (Fin 2 → Idx))) ⊕
      (Axis × (Fin 3 → Bool) × Fin 3 × ((Idx → Bool) × (Idx → Bool) × (Idx → Bool)) ×
        ((Idx → Fin 4) × (Idx → Fin 5) × (Idx → Fin 6)) ×
        ((Fin 3 → Idx) × (Fin 3 → Idx) × (Fin 3 → Idx))) := fun c =>
    match c with
    | .case5 b σ S3 S4 S5 r3 r4 r5 e3 e4 e5 =>
      Sum.inl (b, σ, (ind S3, ind S4, ind S5),
        (fun i => if h : i ∈ S3 then r3 ⟨i, h⟩ else 0,
         fun i => if h : i ∈ S4 then r4 ⟨i, h⟩ else 0,
         fun i => if h : i ∈ S5 then r5 ⟨i, h⟩ else 0),
        (fun k => (e3 k).1, fun k => (e4 k).1, fun k => (e5 k).1))
    | .case4 b σ j0 S3 S4 S5 r3 r4 r5 e3 e4 e5 =>
      Sum.inr (Sum.inl (b, σ, j0, (ind S3, ind S4, ind S5),
        (fun i => if h : i ∈ S3 then r3 ⟨i, h⟩ else 0,
         fun i => if h : i ∈ S4 then r4 ⟨i, h⟩ else 0,
         fun i => if h : i ∈ S5 then r5 ⟨i, h⟩ else 0),
        (fun k => (e3 k).1, fun k => (e4 k).1, fun k => (e5 k).1)))
    | .case3 b σ j0 S3 S4 S5 r3 r4 r5 e3 e4 e5 =>
      Sum.inr (Sum.inr (b, σ, j0, (ind S3, ind S4, ind S5),
        (fun i => if h : i ∈ S3 then r3 ⟨i, h⟩ else 0,
         fun i => if h : i ∈ S4 then r4 ⟨i, h⟩ else 0,
         fun i => if h : i ∈ S5 then r5 ⟨i, h⟩ else 0),
        (fun k => (e3 k).1, fun k => (e4 k).1, fun k => (e5 k).1)))
  have hinj : Function.Injective f := by
    intro c1 c2 h
    cases c1 <;> cases c2 <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq] at h
    · rcases h with ⟨rfl, rfl, ⟨hS3, hS4, hS5⟩, ⟨hr3, hr4, hr5⟩, ⟨he3, he4, he5⟩⟩
      rcases hind hS3 with rfl; rcases hind hS4 with rfl; rcases hind hS5 with rfl
      congr 1
      · funext ⟨i, hi⟩; simpa [hi] using congrFun hr3 i
      · funext ⟨i, hi⟩; simpa [hi] using congrFun hr4 i
      · funext ⟨i, hi⟩; simpa [hi] using congrFun hr5 i
      · exact Equiv.ext fun k => Subtype.ext (congrFun he3 k)
      · exact Equiv.ext fun k => Subtype.ext (congrFun he4 k)
      · exact Equiv.ext fun k => Subtype.ext (congrFun he5 k)
    · rcases h with ⟨rfl, rfl, rfl, ⟨hS3, hS4, hS5⟩, ⟨hr3, hr4, hr5⟩, ⟨he3, he4, he5⟩⟩
      rcases hind hS3 with rfl; rcases hind hS4 with rfl; rcases hind hS5 with rfl
      congr 1
      · funext ⟨i, hi⟩; simpa [hi] using congrFun hr3 i
      · funext ⟨i, hi⟩; simpa [hi] using congrFun hr4 i
      · funext ⟨i, hi⟩; simpa [hi] using congrFun hr5 i
      · exact Equiv.ext fun k => Subtype.ext (congrFun he3 k)
      · exact Equiv.ext fun k => Subtype.ext (congrFun he4 k)
      · exact Equiv.ext fun k => Subtype.ext (congrFun he5 k)
    · rcases h with ⟨rfl, rfl, rfl, ⟨hS3, hS4, hS5⟩, ⟨hr3, hr4, hr5⟩, ⟨he3, he4, he5⟩⟩
      rcases hind hS3 with rfl; rcases hind hS4 with rfl; rcases hind hS5 with rfl
      congr 1
      · funext ⟨i, hi⟩; simpa [hi] using congrFun hr3 i
      · funext ⟨i, hi⟩; simpa [hi] using congrFun hr4 i
      · funext ⟨i, hi⟩; simpa [hi] using congrFun hr5 i
      · exact Equiv.ext fun k => Subtype.ext (congrFun he3 k)
      · exact Equiv.ext fun k => Subtype.ext (congrFun he4 k)
      · exact Equiv.ext fun k => Subtype.ext (congrFun he5 k)
  have : Finite Axis := inferInstance
  have : Finite (Fin 3 → Bool) := inferInstance
  have : Finite (Idx → Bool) := inferInstance
  have : Finite ((Idx → Bool) × (Idx → Bool) × (Idx → Bool)) := inferInstance
  have : Finite ((Idx → Fin 4) × (Idx → Fin 5) × (Idx → Fin 6)) := inferInstance
  have : Finite ((Fin 2 → Idx) × (Fin 1 → Idx) × (Fin 1 → Idx)) := inferInstance
  have : Finite ((Fin 2 → Idx) × (Fin 2 → Idx) × (Fin 2 → Idx)) := inferInstance
  have : Finite ((Fin 3 → Idx) × (Fin 3 → Idx) × (Fin 3 → Idx)) := inferInstance
  have : Finite (Axis × (Fin 3 → Bool) × ((Idx → Bool) × (Idx → Bool) × (Idx → Bool)) ×
      ((Idx → Fin 4) × (Idx → Fin 5) × (Idx → Fin 6)) ×
      ((Fin 2 → Idx) × (Fin 1 → Idx) × (Fin 1 → Idx))) := inferInstance
  have : Finite (Axis × (Fin 3 → Bool) × Fin 3 × ((Idx → Bool) × (Idx → Bool) × (Idx → Bool)) ×
      ((Idx → Fin 4) × (Idx → Fin 5) × (Idx → Fin 6)) ×
      ((Fin 2 → Idx) × (Fin 2 → Idx) × (Fin 2 → Idx))) := inferInstance
  have : Finite (Axis × (Fin 3 → Bool) × Fin 3 × ((Idx → Bool) × (Idx → Bool) × (Idx → Bool)) ×
      ((Idx → Fin 4) × (Idx → Fin 5) × (Idx → Fin 6)) ×
      ((Fin 3 → Idx) × (Fin 3 → Idx) × (Fin 3 → Idx))) := inferInstance
  have : Finite Chart5Idx := Finite.of_injective f hinj
  exact Finite.to_countable

theorem exists_chart5_of_config {b : Axis} {σ : Fin 3 → Bool} (C : Order4Config b σ) :
    ∃ (c : Chart5Idx) (x : Inputs17), x ∈ chart5Domain c ∧
      chart5Axis c = b ∧ chart5Orient c = σ ∧
      chart5Data c x = (C.X, C.d) := by
  let dv := dDiag C.X b C.d; let ev := eEdge b C.d
  let φ : ℝ := Complex.arg ⟨C.X (1, false) 0, C.X (1, false) 1⟩
  have hdir_φ : direction φ = C.X (1, false) := unit_eq_direction C.pos1
  have h10 : ((1 : Fin 3) = 0) = False := by decide
  have h20 : ((2 : Fin 3) = 0) = False := by decide
  have h21 : ((2 : Fin 3) = 1) = False := by decide
  have hunpack {S : Finset Idx} {m : ℕ} (e : Fin m ≃ {i : Idx // i ∉ S}) (off : ℕ) (hoff : off + m ≤ 17)
      (x : Inputs17) (v : Idx → ℝ) (hx : ∀ k : Fin m, x ⟨off + k.val, by omega⟩ = v (e k).1) :
      ∀ i, i ∉ S → v i = unpackFree e off hoff x i := by
    intro i hi
    simp only [unpackFree, hi, ↓reduceDIte, hx, Equiv.apply_symm_apply]
  have hcard_compl (S : Finset Idx) : Fintype.card {i : Idx // i ∉ S} = 6 - S.card := by
    have h1 : Fintype.card {i : Idx // i ∉ S} = (Finset.univ \ S).card := by
      rw [← Fintype.card_coe]; apply Fintype.card_congr
      exact { toFun := fun a => ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, a.2⟩⟩
              invFun := fun a => ⟨a.1, (Finset.mem_sdiff.mp a.2).2⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    rfl
  rcases C.line_trichotomy with ⟨S5, hS5_card, hS5_sep⟩ | ⟨⟨S4, hS4_card, hS4_sep⟩, j0, hopp⟩ | hh3
  · obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < S5.card)
    let S3 := S5.erase a0
    have hS3_card : S3.card = 4 := by rw [Finset.card_erase_of_mem ha0, hS5_card]
    have hS3_sep : ∀ i ∈ S3, ∀ j ∈ S3, i ≠ j → lineDet dv ev i j ≠ 0 :=
      fun i hi j hj => hS5_sep i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
    obtain ⟨r3, hr3⟩ := vandermonde_exists_minor (n := 3) (S := S3) (by omega)
      (fun i _ => C.linForm_ne_zero i) hS3_sep
    obtain ⟨r4, hr4⟩ := vandermonde_exists_minor (n := 4) (S := S5) (by omega)
      (fun i _ => C.linForm_ne_zero i) hS5_sep
    obtain ⟨r5, hr5⟩ := vandermonde_exists_minor (n := 5) (S := S5) (by omega)
      (fun i _ => C.linForm_ne_zero i) hS5_sep
    let e3 : Fin 2 ≃ {i : Idx // i ∉ S3} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_compl, hS3_card])
    let e4 : Fin 1 ≃ {i : Idx // i ∉ S5} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_compl, hS5_card])
    let e5 : Fin 1 ≃ {i : Idx // i ∉ S5} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_compl, hS5_card])
    let x : Inputs17 := fun k =>
      match k.val with
      | 0 => φ | 1 => C.X (2, false) 0 | 2 => C.X (2, false) 1
      | 3 => C.X (0, true) 0 | 4 => C.X (0, true) 1
      | 5 => C.X (1, true) 0 | 6 => C.X (1, true) 1
      | 7 => C.X (2, true) 0 | 8 => C.X (2, true) 1
      | 9 => C.d (0, true) 1 | 10 => C.d (1, true) 1 | 11 => C.d (2, true) 1
      | 12 => C.d (e3 0).1 2 | 13 => C.d (e3 1).1 2
      | 14 => C.d (e4 0).1 3 | 15 => C.d (e5 0).1 4
      | _ => 0
    have hX_eq : base5_X x = C.X := by
      funext ⟨j, m⟩
      cases m with
      | false =>
        rcases fin3_cases' j with rfl | rfl | rfl
        · simpa [base5_X] using C.pos0.symm
        · simpa [base5_X, x, h10] using hdir_φ
        · ext k; rcases fin2_cases' k with rfl | rfl <;> simp [base5_X, x, h20, h21]
      | true =>
        rcases fin3_cases' j with rfl | rfl | rfl <;>
          (ext k; rcases fin2_cases' k with rfl | rfl <;> simp [base5_X, x, h10, h20, h21])
    have hd0_eq : baseH3_d0 b (base5_X x) = fun i => C.d i 0 := by
      rw [hX_eq]; funext i; exact (C.slope_eq i).symm
    have hd1_eq : base5_d1 b x = fun i => C.d i 1 := by
      funext ⟨j, m⟩
      unfold base5_d1; dsimp only
      rw [hX_eq, show baseH3_d0 b C.X = fun i => C.d i 0 from by funext i; exact (C.slope_eq i).symm]
      cases m with
      | true => rcases fin3_cases' j with rfl | rfl | rfl <;> simp [x, h10, h20, h21]
      | false =>
        have hdt_eq (r : Fin 3) : normalCoeff C.X b (r, true) *
            (if r = 0 then x 9 else if r = 1 then x 10 else x 11) = dv (r, true) := by
          rcases fin3_cases' r with rfl | rfl | rfl <;> simp [x, dv, dDiag, h10, h20, h21]
        have hev_eq : eEdge b (fun i k => if k = 0 then C.d i 0 else 0) = ev := by
          funext i; simp [ev, eEdge, Tvec]
        have hM_eq (r : Fin 3) : Moff (fun i => if i.2 then normalCoeff C.X b (i.1, true) *
            (if i.1 = 0 then x 9 else if i.1 = 1 then x 10 else x 11) else 0)
            (eEdge b (fun i k => if k = 0 then C.d i 0 else 0)) r = Moff dv ev r := by
          unfold Moff; simp only [↓reduceIte, hdt_eq, hev_eq]
        simp only [hdt_eq]
        exact (C.d_false1_eq j).symm
    have hd_eq : reconstructJet5 b S3 S5 S5 r3 r4 r5 (base5_X x) (baseH3_d0 b (base5_X x)) (base5_d1 b x)
        (unpackFree e3 12 (by decide) x) (unpackFree e4 14 (by decide) x) (unpackFree e5 15 (by decide) x) = C.d := by
      rw [hd0_eq, hX_eq, hd1_eq]
      exact reconstructJet5_eq C hr3 hr4 hr5
        (hunpack e3 12 (by decide) x (fun i => C.d i 2) (fun k => by rcases fin2_cases' k with rfl | rfl <;> rfl))
        (hunpack e4 14 (by decide) x (fun i => C.d i 3) (fun k => by fin_cases k; rfl))
        (hunpack e5 15 (by decide) x (fun i => C.d i 4) (fun k => by fin_cases k; rfl))
    let c := Chart5Idx.case5 b σ S3 S5 S5 r3 r4 r5 e3 e4 e5
    have hdata : chart5Data c x = (C.X, C.d) := Prod.ext hX_eq hd_eq
    refine ⟨c, x, ?_, rfl, rfl, hdata⟩
    show x ∈ chart5Domain c
    simp only [chart5Domain, Set.mem_ofPred_eq]
    rw [hdata]
    have hth : (fun j => chart5Theta c x j) = fun j => graphToAngle (b (j, true)) (σ j) (C.d (j, true)) := by
      funext j; unfold chart5Theta; rw [hdata]; rfl
    simp only [hth]
    exact ⟨C.normal_ne, C.edge_ne, C.dDiag_true_ne, C.Moff_ne, C.schurDiag2_ne, C.d_true_ne,
      C.sep, hr3, hr4, hr5⟩
  · obtain ⟨r3, hr3⟩ := vandermonde_exists_minor (n := 3) (S := S4) (by omega)
      (fun i _ => C.linForm_ne_zero i) hS4_sep
    obtain ⟨r4, hr4⟩ := vandermonde_exists_minor (n := 4) (S := S4) (by omega)
      (fun i _ => C.linForm_ne_zero i) hS4_sep
    obtain ⟨r5, hr5⟩ := vandermonde_exists_minor (n := 5) (S := S4) (by omega)
      (fun i _ => C.linForm_ne_zero i) hS4_sep
    let e3 : Fin 2 ≃ {i : Idx // i ∉ S4} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_compl, hS4_card])
    let x : Inputs17 := fun k =>
      match k.val with
      | 0 => φ | 1 => C.X (2, false) 0 | 2 => C.X (2, false) 1
      | 3 => C.X (0, true) 0 | 4 => C.X (0, true) 1
      | 5 => C.X (1, true) 0 | 6 => C.X (1, true) 1
      | 7 => C.X (2, true) 0 | 8 => C.X (2, true) 1
      | 9 => C.d (j0, true) 1 | 10 => C.d (j0 + 1, true) 1
      | 11 => C.d (e3 0).1 2 | 12 => C.d (e3 1).1 2
      | 13 => C.d (e3 0).1 3 | 14 => C.d (e3 1).1 3
      | 15 => C.d (e3 0).1 4 | 16 => C.d (e3 1).1 4
      | _ => 0
    have hX_eq : base5_X x = C.X := by
      funext ⟨j, m⟩
      cases m with
      | false =>
        rcases fin3_cases' j with rfl | rfl | rfl
        · simpa [base5_X] using C.pos0.symm
        · simpa [base5_X, x, h10] using hdir_φ
        · ext k; rcases fin2_cases' k with rfl | rfl <;> simp [base5_X, x, h20, h21]
      | true =>
        rcases fin3_cases' j with rfl | rfl | rfl <;>
          (ext k; rcases fin2_cases' k with rfl | rfl <;> simp [base5_X, x, h10, h20, h21])
    have hd0_eq : baseH3_d0 b (base5_X x) = fun i => C.d i 0 := by
      rw [hX_eq]; funext i; exact (C.slope_eq i).symm
    have hd1_eq : base4_d1 b j0 x = fun i => C.d i 1 := by
      have hop := (C.opposite_coincide_iff j0).mp hopp
      have hev_eq : eEdge b (fun i k => if k = 0 then C.d i 0 else 0) = ev := by
        funext i; simp [ev, eEdge, Tvec]
      have hdt_eq (r : Fin 3) :
          (if r = j0 then normalCoeff C.X b (j0, true) * x 9
           else if r = j0 + 1 then normalCoeff C.X b (j0 + 1, true) * x 10
           else (ev (j0, true) * ev (j0 + 2, false) * ev (j0 + 2, true)) /
             (ev (j0, false) * ev (j0 + 1, false) * ev (j0 + 1, true)) *
             (normalCoeff C.X b (j0 + 1, true) * x 10)) = dv (r, true) := by
        have h9 : normalCoeff C.X b (j0, true) * x 9 = dv (j0, true) := rfl
        have h10' : normalCoeff C.X b (j0 + 1, true) * x 10 = dv (j0 + 1, true) := rfl
        rw [h9, h10', ← hop]
        rcases fin3_cases' j0 with rfl | rfl | rfl <;> rcases fin3_cases' r with rfl | rfl | rfl <;>
          simp [Fin.ext_iff, dv]
      funext ⟨j, m⟩
      unfold base4_d1; dsimp only
      rw [hX_eq, show baseH3_d0 b C.X = fun i => C.d i 0 from by funext i; exact (C.slope_eq i).symm,
        hev_eq]
      simp only [hdt_eq]
      cases m with
      | true => exact mul_div_cancel_left₀ _ (C.normal_ne (j, true))
      | false =>
        have hM_eq (r : Fin 3) : Moff (fun i => if i.2 then dv (i.1, true) else 0) ev r = Moff dv ev r := by
          unfold Moff; simp
        simp only [hM_eq]
        exact (C.d_false1_eq j).symm
    have hd_eq : reconstructJet5 b S4 S4 S4 r3 r4 r5 (base5_X x) (baseH3_d0 b (base5_X x)) (base4_d1 b j0 x)
        (unpackFree e3 11 (by decide) x) (unpackFree e3 13 (by decide) x) (unpackFree e3 15 (by decide) x) = C.d := by
      rw [hd0_eq, hX_eq, hd1_eq]
      exact reconstructJet5_eq C hr3 hr4 hr5
        (hunpack e3 11 (by decide) x (fun i => C.d i 2) (fun k => by rcases fin2_cases' k with rfl | rfl <;> rfl))
        (hunpack e3 13 (by decide) x (fun i => C.d i 3) (fun k => by rcases fin2_cases' k with rfl | rfl <;> rfl))
        (hunpack e3 15 (by decide) x (fun i => C.d i 4) (fun k => by rcases fin2_cases' k with rfl | rfl <;> rfl))
    let c := Chart5Idx.case4 b σ j0 S4 S4 S4 r3 r4 r5 e3 e3 e3
    have hdata : chart5Data c x = (C.X, C.d) := Prod.ext hX_eq hd_eq
    refine ⟨c, x, ?_, rfl, rfl, hdata⟩
    show x ∈ chart5Domain c
    simp only [chart5Domain, Set.mem_ofPred_eq]
    rw [hdata]
    have hth : (fun j => chart5Theta c x j) = fun j => graphToAngle (b (j, true)) (σ j) (C.d (j, true)) := by
      funext j; unfold chart5Theta; rw [hdata]; rfl
    simp only [hth]
    exact ⟨C.normal_ne, C.edge_ne, C.dDiag_true_ne, C.Moff_ne, C.schurDiag2_ne, C.d_true_ne,
      C.sep, hr3, hr4, hr5⟩
  · obtain ⟨φ', X2', j0, la, lb, p0, s0, hX_rec, hd0_rec, hd1_rec, haux⟩ := case_h3_reconstruct C hh3
    let S3 : Finset Idx := {(0, false), (1, false), (2, false)}
    have hS3_card : S3.card = 3 := by
      dsimp only [S3]; rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton]
    have hS3_sep : ∀ i ∈ S3, ∀ j ∈ S3, i ≠ j → lineDet dv ev i j ≠ 0 := by
      intro i hi j hj hij
      simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
      · exact (hij rfl).elim
      · exact C.lineDet_pos_ne (by decide)
      · exact C.lineDet_pos_ne (by decide)
      · exact C.lineDet_pos_ne (by decide)
      · exact (hij rfl).elim
      · exact C.lineDet_pos_ne (by decide)
      · exact C.lineDet_pos_ne (by decide)
      · exact C.lineDet_pos_ne (by decide)
      · exact (hij rfl).elim
    obtain ⟨r3, hr3⟩ := vandermonde_exists_minor (n := 3) (S := S3) (by omega)
      (fun i _ => C.linForm_ne_zero i) hS3_sep
    obtain ⟨r4, hr4⟩ := vandermonde_exists_minor (n := 4) (S := S3) (by omega)
      (fun i _ => C.linForm_ne_zero i) hS3_sep
    obtain ⟨r5, hr5⟩ := vandermonde_exists_minor (n := 5) (S := S3) (by omega)
      (fun i _ => C.linForm_ne_zero i) hS3_sep
    let e3 : Fin 3 ≃ {i : Idx // i ∉ S3} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_compl, hS3_card])
    let x : Inputs17 := fun k =>
      match k.val with
      | 0 => φ' | 1 => X2' 0 | 2 => X2' 1 | 3 => la | 4 => lb | 5 => p0 0 | 6 => p0 1 | 7 => s0
      | 8 => C.d (e3 0).1 2 | 9 => C.d (e3 1).1 2 | 10 => C.d (e3 2).1 2
      | 11 => C.d (e3 0).1 3 | 12 => C.d (e3 1).1 3 | 13 => C.d (e3 2).1 3
      | 14 => C.d (e3 0).1 4 | 15 => C.d (e3 1).1 4 | 16 => C.d (e3 2).1 4
      | _ => 0
    have hX2_eq : (!₂[x 1, x 2] : P) = X2' := by ext k; rcases fin2_cases' k with rfl | rfl <;> simp [x]
    have hp0_eq : (!₂[x 5, x 6] : P) = p0 := by ext k; rcases fin2_cases' k with rfl | rfl <;> simp [x]
    have hX_eq : baseH3_X (x 0) !₂[x 1, x 2] j0 (x 3) (x 4) !₂[x 5, x 6] (x 7) = C.X := by
      rw [hX2_eq, hp0_eq]; exact hX_rec
    have hd1_eq : baseH3_d1 b (x 0) !₂[x 1, x 2] j0 (x 3) (x 4) !₂[x 5, x 6] (x 7) = fun i => C.d i 1 := by
      rw [hX2_eq, hp0_eq]; exact hd1_rec
    have hd_eq : reconstructJet5 b S3 S3 S3 r3 r4 r5
        (baseH3_X (x 0) !₂[x 1, x 2] j0 (x 3) (x 4) !₂[x 5, x 6] (x 7))
        (baseH3_d0 b (baseH3_X (x 0) !₂[x 1, x 2] j0 (x 3) (x 4) !₂[x 5, x 6] (x 7)))
        (baseH3_d1 b (x 0) !₂[x 1, x 2] j0 (x 3) (x 4) !₂[x 5, x 6] (x 7))
        (unpackFree e3 8 (by decide) x) (unpackFree e3 11 (by decide) x) (unpackFree e3 14 (by decide) x) = C.d := by
      rw [hX_eq, hd0_rec, hd1_eq]
      exact reconstructJet5_eq C hr3 hr4 hr5
        (hunpack e3 8 (by decide) x (fun i => C.d i 2) (fun k => by rcases fin3_cases' k with rfl | rfl | rfl <;> rfl))
        (hunpack e3 11 (by decide) x (fun i => C.d i 3) (fun k => by rcases fin3_cases' k with rfl | rfl | rfl <;> rfl))
        (hunpack e3 14 (by decide) x (fun i => C.d i 4) (fun k => by rcases fin3_cases' k with rfl | rfl | rfl <;> rfl))
    let c := Chart5Idx.case3 b σ j0 S3 S3 S3 r3 r4 r5 e3 e3 e3
    have hdata : chart5Data c x = (C.X, C.d) := Prod.ext hX_eq hd_eq
    refine ⟨c, x, ?_, rfl, rfl, hdata⟩
    show x ∈ chart5Domain c
    simp only [chart5Domain, Set.mem_ofPred_eq]
    rw [hdata]
    have hth : (fun j => chart5Theta c x j) = fun j => graphToAngle (b (j, true)) (σ j) (C.d (j, true)) := by
      funext j; unfold chart5Theta; rw [hdata]; rfl
    have haux' := haux
    dsimp only at haux'
    rw [hX_rec] at haux'
    simp only [hth, c, chart5Axis, hX2_eq, hp0_eq]
    exact ⟨C.normal_ne, C.edge_ne, C.dDiag_true_ne, C.Moff_ne, C.schurDiag2_ne, C.d_true_ne,
      C.sep, haux'.1, haux'.2.1, haux'.2.2.1, haux'.2.2.2.1, haux'.2.2.2.2.1, haux'.2.2.2.2.2,
      hr3, hr4, hr5⟩

private theorem chart5Data_contDiffAt (c : Chart5Idx) (x : Inputs17) (hx : x ∈ chart5Domain c) :
    (∀ i, ContDiffAt ℝ ∞ (fun y => (chart5Data c y).1 i) x) ∧
    (∀ i k, ContDiffAt ℝ ∞ (fun y => (chart5Data c y).2 i k) x) := by
    have hproj (m : Fin 17) : ContDiffAt ℝ ∞ (fun y : Inputs17 => y m) x :=
      (ContinuousLinearMap.proj m : Inputs17 →L[ℝ] ℝ).contDiff.contDiffAt
    have hdir_sm : ContDiff ℝ ∞ direction := by
      apply contDiff_euclidean.mpr; intro i; fin_cases i
      · exact Real.contDiff_cos
      · exact Real.contDiff_sin
    have hpair_sm (a b' : Fin 17) : ContDiffAt ℝ ∞ (fun y : Inputs17 => (!₂[y a, y b'] : P)) x := by
      apply contDiffAt_euclidean.mpr; intro i; fin_cases i
      · exact hproj a
      · exact hproj b'
    have hbase5_X_sm (i : Idx) : ContDiffAt ℝ ∞ (fun y => base5_X y i) x := by
      rcases i with ⟨j, m⟩
      cases m with
      | false =>
        rcases fin3_cases' j with rfl | rfl | rfl
        · exact contDiffAt_const
        · exact hdir_sm.contDiffAt.comp x (hproj 0)
        · exact hpair_sm 1 2
      | true =>
        rcases fin3_cases' j with rfl | rfl | rfl
        · exact hpair_sm 3 4
        · exact hpair_sm 5 6
        · exact hpair_sm 7 8
    have hd0_sm {X : Inputs17 → Idx → P} (b : Axis)
        (hX : ∀ i, ContDiffAt ℝ ∞ (fun y => X y i) x)
        (hnc : ∀ i, normalCoeff (X x) b i ≠ 0) (i : Idx) :
        ContDiffAt ℝ ∞ (fun y => baseH3_d0 b (X y) i) x := by
      have hden : inner ℝ (basisVec (!(b i))) (X x (forward i) - X x (back i)) ≠ 0 :=
        right_ne_zero_of_mul (hnc i)
      exact (contDiffAt_const.inner ℝ ((hX (forward i)).sub (hX (back i)))).neg.div
        (contDiffAt_const.inner ℝ ((hX (forward i)).sub (hX (back i)))) hden
    have hunpack_sm {S : Finset Idx} {m : ℕ} (e : Fin m ≃ {i : Idx // i ∉ S}) (off : ℕ) (hoff : off + m ≤ 17) (i : Idx) :
        ContDiffAt ℝ ∞ (fun y => unpackFree e off hoff y i) x := by
      by_cases hi : i ∈ S
      · simp only [unpackFree, hi, ↓reduceDIte]; exact contDiffAt_const
      · simp only [unpackFree, hi, ↓reduceDIte]; exact hproj _
    have h10 : ((1 : Fin 3) = 0) = False := by decide
    have h20 : ((2 : Fin 3) = 0) = False := by decide
    have h21 : ((2 : Fin 3) = 1) = False := by decide
    unfold chart5Domain at hx
    cases c with
    | case5 b σ S3 S4 S5 r3 r4 r5 e3 e4 e5 =>
      simp only [chart5Data, chart5Axis] at hx ⊢
      rcases hx with ⟨hnc, hev, hdt, hM, hS2, _, _, hd3, hd4, hd5⟩
      have hd0s := hd0_sm b hbase5_X_sm hnc
      have hnc_sm (i : Idx) : ContDiffAt ℝ ∞ (fun y => normalCoeff (base5_X y) b i) x :=
        contDiffAt_const.mul (contDiffAt_const.inner ℝ ((hbase5_X_sm (forward i)).sub (hbase5_X_sm (back i))))
      have hev_sm (i : Idx) : ContDiffAt ℝ ∞ (fun y =>
          eEdge b (fun j k => if k = 0 then baseH3_d0 b (base5_X y) j else 0) i) x :=
        contDiffAt_const.mul ((contDiffAt_const.add ((hd0s i).smul contDiffAt_const)).inner ℝ
          (contDiffAt_const.add ((hd0s (forward i)).smul contDiffAt_const)))
      have hdv_eq : dDiag (base5_X x) b
          (fun i k => if k = 0 then baseH3_d0 b (base5_X x) i else if k = 1 then base5_d1 b x i else 0) =
          dDiag (base5_X x) b (reconstructJet5 b S3 S4 S5 r3 r4 r5 (base5_X x) (baseH3_d0 b (base5_X x)) (base5_d1 b x)
            (unpackFree e3 12 (by decide) x) (unpackFree e4 14 (by decide) x) (unpackFree e5 15 (by decide) x)) := by
        funext i; simp [dDiag, reconstructJet5]
      have hev_eq : eEdge b
          (fun i k => if k = 0 then baseH3_d0 b (base5_X x) i else if k = 1 then base5_d1 b x i else 0) =
          eEdge b (reconstructJet5 b S3 S4 S5 r3 r4 r5 (base5_X x) (baseH3_d0 b (base5_X x)) (base5_d1 b x)
            (unpackFree e3 12 (by decide) x) (unpackFree e4 14 (by decide) x) (unpackFree e5 15 (by decide) x)) := by
        funext i; simp [eEdge, Tvec, reconstructJet5]
      have hdt' (j : Fin 3) : normalCoeff (base5_X x) b (j, true) *
          (if j = 0 then x 9 else if j = 1 then x 10 else x 11) ≠ 0 := by
        have := hdt j; rw [← hdv_eq] at this; unfold dDiag at this
        simpa [base5_d1] using this
      have hMt' (j : Fin 3) : Moff (fun i => if i.2 then normalCoeff (base5_X x) b (i.1, true) *
            (if i.1 = 0 then x 9 else if i.1 = 1 then x 10 else x 11) else 0)
          (eEdge b (fun i k => if k = 0 then baseH3_d0 b (base5_X x) i else 0)) j ≠ 0 := by
        have := hM j; rw [← hdv_eq, ← hev_eq] at this
        have h1 : eEdge b (fun i k => if k = 0 then baseH3_d0 b (base5_X x) i else 0) =
            eEdge b (fun i k => if k = 0 then baseH3_d0 b (base5_X x) i else if k = 1 then base5_d1 b x i else 0) := by
          funext i; simp [eEdge, Tvec]
        have h2 : normalCoeff (base5_X x) b (j, true) * (if j = 0 then x 9 else if j = 1 then x 10 else x 11) =
            dDiag (base5_X x) b (fun i k => if k = 0 then baseH3_d0 b (base5_X x) i else if k = 1 then base5_d1 b x i else 0) (j, true) := by
          simp [dDiag, base5_d1]
        unfold Moff at this ⊢; simp only [↓reduceIte]; rwa [h1, h2]
      have hd1s (i : Idx) : ContDiffAt ℝ ∞ (fun y => base5_d1 b y i) x := by
        rcases i with ⟨j, m⟩
        cases m with
        | true =>
          rcases fin3_cases' j with rfl | rfl | rfl <;> simp only [base5_d1, h10, h20, h21, ↓reduceIte]
          · exact hproj 9
          · exact hproj 10
          · exact hproj 11
        | false =>
          have hdt_sm (r : Fin 3) : ContDiffAt ℝ ∞ (fun y => normalCoeff (base5_X y) b (r, true) *
              (if r = 0 then y 9 else if r = 1 then y 10 else y 11)) x := by
            refine (hnc_sm (r, true)).mul ?_
            rcases fin3_cases' r with rfl | rfl | rfl <;> simp only [h10, h20, h21, ↓reduceIte]
            · exact hproj 9
            · exact hproj 10
            · exact hproj 11
          have hM_sm (r : Fin 3) : ContDiffAt ℝ ∞ (fun y =>
              Moff (fun i => if i.2 then normalCoeff (base5_X y) b (i.1, true) *
                (if i.1 = 0 then y 9 else if i.1 = 1 then y 10 else y 11) else 0)
                (eEdge b (fun i k => if k = 0 then baseH3_d0 b (base5_X y) i else 0)) r) x :=
            ((hev_sm (r, false)).neg.mul (hev_sm (r, true))).div (hdt_sm r) (hdt' r)
          exact (((((hev_sm (j, false)).pow 2).div (hdt_sm j) (hdt' j)).add
            (((hev_sm (j - 1, true)).pow 2).div (hdt_sm (j - 1)) (hdt' (j - 1)))).add
            (((hM_sm j).mul (hM_sm (j - 1))).div (hM_sm (j + 1)) (hMt' (j + 1)))).div
            (hnc_sm (j, false)) (hnc (j, false))
      refine ⟨hbase5_X_sm, fun i k => ?_⟩
      exact reconstructJet5_contDiffAt b S3 S4 S5 r3 r4 r5 hbase5_X_sm hd0s hd1s
        (hunpack_sm e3 12 (by decide)) (hunpack_sm e4 14 (by decide)) (hunpack_sm e5 15 (by decide))
        hnc (by rwa [hdv_eq]) (by rwa [hdv_eq, hev_eq]) (by rwa [hdv_eq, hev_eq])
        (by rwa [hdv_eq, hev_eq]) (by rwa [hdv_eq, hev_eq]) (by rwa [hdv_eq, hev_eq]) i k
    | case4 b σ j0 S3 S4 S5 r3 r4 r5 e3 e4 e5 =>
      simp only [chart5Data, chart5Axis] at hx ⊢
      rcases hx with ⟨hnc, hev, hdt, hM, hS2, _, _, hd3, hd4, hd5⟩
      have hd0s := hd0_sm b hbase5_X_sm hnc
      have hnc_sm (i : Idx) : ContDiffAt ℝ ∞ (fun y => normalCoeff (base5_X y) b i) x :=
        contDiffAt_const.mul (contDiffAt_const.inner ℝ ((hbase5_X_sm (forward i)).sub (hbase5_X_sm (back i))))
      have hev_sm (i : Idx) : ContDiffAt ℝ ∞ (fun y =>
          eEdge b (fun j k => if k = 0 then baseH3_d0 b (base5_X y) j else 0) i) x :=
        contDiffAt_const.mul ((contDiffAt_const.add ((hd0s i).smul contDiffAt_const)).inner ℝ
          (contDiffAt_const.add ((hd0s (forward i)).smul contDiffAt_const)))
      have hdv_eq : dDiag (base5_X x) b
          (fun i k => if k = 0 then baseH3_d0 b (base5_X x) i else if k = 1 then base4_d1 b j0 x i else 0) =
          dDiag (base5_X x) b (reconstructJet5 b S3 S4 S5 r3 r4 r5 (base5_X x) (baseH3_d0 b (base5_X x)) (base4_d1 b j0 x)
            (unpackFree e3 11 (by decide) x) (unpackFree e4 13 (by decide) x) (unpackFree e5 15 (by decide) x)) := by
        funext i; simp [dDiag, reconstructJet5]
      have hev_eq : eEdge b
          (fun i k => if k = 0 then baseH3_d0 b (base5_X x) i else if k = 1 then base4_d1 b j0 x i else 0) =
          eEdge b (reconstructJet5 b S3 S4 S5 r3 r4 r5 (base5_X x) (baseH3_d0 b (base5_X x)) (base4_d1 b j0 x)
            (unpackFree e3 11 (by decide) x) (unpackFree e4 13 (by decide) x) (unpackFree e5 15 (by decide) x)) := by
        funext i; simp [eEdge, Tvec, reconstructJet5]
      have hev_base_ne (i : Idx) : eEdge b (fun j k => if k = 0 then baseH3_d0 b (base5_X x) j else 0) i ≠ 0 := by
        have := hev i; rw [← hev_eq] at this; convert this using 1; unfold eEdge Tvec; simp
      let dtF : Inputs17 → Fin 3 → ℝ := fun y r =>
        let evy := eEdge b (fun j k => if k = 0 then baseH3_d0 b (base5_X y) j else 0)
        if r = j0 then normalCoeff (base5_X y) b (j0, true) * y 9
        else if r = j0 + 1 then normalCoeff (base5_X y) b (j0 + 1, true) * y 10
        else (evy (j0, true) * evy (j0 + 2, false) * evy (j0 + 2, true)) /
          (evy (j0, false) * evy (j0 + 1, false) * evy (j0 + 1, true)) *
          (normalCoeff (base5_X y) b (j0 + 1, true) * y 10)
      have hdt_sm (r : Fin 3) : ContDiffAt ℝ ∞ (fun y => dtF y r) x := by
        dsimp only [dtF]
        split_ifs
        · exact (hnc_sm (j0, true)).mul (hproj 9)
        · exact (hnc_sm (j0 + 1, true)).mul (hproj 10)
        · refine ((((hev_sm (j0, true)).mul (hev_sm (j0 + 2, false))).mul (hev_sm (j0 + 2, true))).div
            (((hev_sm (j0, false)).mul (hev_sm (j0 + 1, false))).mul (hev_sm (j0 + 1, true)))
            (mul_ne_zero (mul_ne_zero (hev_base_ne _) (hev_base_ne _)) (hev_base_ne _))).mul
            ((hnc_sm (j0 + 1, true)).mul (hproj 10))
      have hdt' (r : Fin 3) : dtF x r ≠ 0 := by
        have := hdt r; rw [← hdv_eq] at this; unfold dDiag at this
        have heq : normalCoeff (base5_X x) b (r, true) * base4_d1 b j0 x (r, true) = dtF x r := by
          unfold base4_d1; exact mul_div_cancel₀ _ (hnc (r, true))
        rwa [← heq]
      have hMt' (r : Fin 3) : Moff (fun i => if i.2 then dtF x i.1 else 0)
          (eEdge b (fun j k => if k = 0 then baseH3_d0 b (base5_X x) j else 0)) r ≠ 0 := by
        have := hM r; rw [← hdv_eq, ← hev_eq] at this
        have h1 : eEdge b (fun j k => if k = 0 then baseH3_d0 b (base5_X x) j else 0) =
            eEdge b (fun i k => if k = 0 then baseH3_d0 b (base5_X x) i else if k = 1 then base4_d1 b j0 x i else 0) := by
          funext i; simp [eEdge, Tvec]
        have h2 : dtF x r = dDiag (base5_X x) b
            (fun i k => if k = 0 then baseH3_d0 b (base5_X x) i else if k = 1 then base4_d1 b j0 x i else 0) (r, true) := by
          unfold dDiag base4_d1; exact (mul_div_cancel₀ _ (hnc (r, true))).symm
        unfold Moff at this ⊢; simp only [↓reduceIte]; rwa [h1, h2]
      have hd1s (i : Idx) : ContDiffAt ℝ ∞ (fun y => base4_d1 b j0 y i) x := by
        rcases i with ⟨j, m⟩
        cases m with
        | true => exact (hdt_sm j).div (hnc_sm (j, true)) (hnc (j, true))
        | false =>
          have hM_sm (r : Fin 3) : ContDiffAt ℝ ∞ (fun y =>
              Moff (fun i => if i.2 then dtF y i.1 else 0)
                (eEdge b (fun j k => if k = 0 then baseH3_d0 b (base5_X y) j else 0)) r) x :=
            ((hev_sm (r, false)).neg.mul (hev_sm (r, true))).div (hdt_sm r) (hdt' r)
          exact (((((hev_sm (j, false)).pow 2).div (hdt_sm j) (hdt' j)).add
            (((hev_sm (j - 1, true)).pow 2).div (hdt_sm (j - 1)) (hdt' (j - 1)))).add
            (((hM_sm j).mul (hM_sm (j - 1))).div (hM_sm (j + 1)) (hMt' (j + 1)))).div
            (hnc_sm (j, false)) (hnc (j, false))
      refine ⟨hbase5_X_sm, fun i k => ?_⟩
      exact reconstructJet5_contDiffAt b S3 S4 S5 r3 r4 r5 hbase5_X_sm hd0s hd1s
        (hunpack_sm e3 11 (by decide)) (hunpack_sm e4 13 (by decide)) (hunpack_sm e5 15 (by decide))
        hnc (by rwa [hdv_eq]) (by rwa [hdv_eq, hev_eq]) (by rwa [hdv_eq, hev_eq])
        (by rwa [hdv_eq, hev_eq]) (by rwa [hdv_eq, hev_eq]) (by rwa [hdv_eq, hev_eq]) i k
    | case3 b σ j0 S3 S4 S5 r3 r4 r5 e3 e4 e5 =>
      simp only [chart5Data, chart5Axis] at hx ⊢
      rcases hx with ⟨hnc, hev, hdt, hM, hS2, _, _, hdetU, hUdot, hCQ, hk_ne, haxU, haxV, hd3, hd4, hd5⟩
      let Xpos : Inputs17 → Fin 3 → P := fun y j =>
        if j = 0 then 0 else if j = 1 then direction (y 0) else !₂[y 1, y 2]
      have hXpos_sm (j : Fin 3) : ContDiffAt ℝ ∞ (fun y => Xpos y j) x := by
        rcases fin3_cases' j with rfl | rfl | rfl
        · exact contDiffAt_const
        · exact hdir_sm.contDiffAt.comp x (hproj 0)
        · exact hpair_sm 1 2
      let djF : Inputs17 → Fin 3 → P := fun y j => Xpos y (j + 1) - Xpos y j
      have hdj_sm (j : Fin 3) : ContDiffAt ℝ ∞ (fun y => djF y j) x :=
        (hXpos_sm (j + 1)).sub (hXpos_sm j)
      let lamF : Inputs17 → Fin 3 → ℝ := fun y j =>
        if j = j0 then 1 else if j = j0 + 1 then y 3 else y 4
      have hlam_sm (j : Fin 3) : ContDiffAt ℝ ∞ (fun y => lamF y j) x := by
        dsimp only [lamF]; split_ifs
        · exact contDiffAt_const
        · exact hproj 3
        · exact hproj 4
      let UF : Inputs17 → Fin 3 → P := fun y j =>
        (1 / 2 : ℝ) • (lamF y j • djF y j - lamF y (j + 1) • djF y (j + 1) + lamF y (j + 2) • djF y (j + 2))
      have hU_sm (j : Fin 3) : ContDiffAt ℝ ∞ (fun y => UF y j) x :=
        (contDiffAt_const (c := (1 / 2 : ℝ))).smul ((((hlam_sm j).smul (hdj_sm j)).sub
          ((hlam_sm (j + 1)).smul (hdj_sm (j + 1)))).add
          ((hlam_sm (j + 2)).smul (hdj_sm (j + 2))))
      have hdet_sm {u v : Inputs17 → P} (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
          ContDiffAt ℝ ∞ (fun y => det2 (u y) (v y)) x :=
        (((EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ).contDiff.contDiffAt.comp x hu).mul
          ((EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ).contDiff.contDiffAt.comp x hv)).sub
        (((EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ).contDiff.contDiffAt.comp x hu).mul
          ((EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ).contDiff.contDiffAt.comp x hv))
      have hX_sm (i : Idx) : ContDiffAt ℝ ∞ (fun y =>
          baseH3_X (y 0) !₂[y 1, y 2] j0 (y 3) (y 4) !₂[y 5, y 6] (y 7) i) x := by
        rcases i with ⟨j, m⟩
        cases m with
        | false => exact hXpos_sm j
        | true =>
          have hs2_sm : ContDiffAt ℝ ∞ (fun y => -y 7 * det2 (UF y 1) (UF y 0) / det2 (UF y 1) (UF y 2)) x :=
            ((hproj 7).neg.mul (hdet_sm (hU_sm 1) (hU_sm 0))).div (hdet_sm (hU_sm 1) (hU_sm 2)) hdetU
          have hb0_sm : ContDiffAt ℝ ∞ (fun y => y 7 • rotJ (UF y 0)) x :=
            (hproj 7).smul (rotJ_smooth.contDiffAt.comp x (hU_sm 0))
          have hb2_sm : ContDiffAt ℝ ∞ (fun y => (-y 7 * det2 (UF y 1) (UF y 0) / det2 (UF y 1) (UF y 2)) • rotJ (UF y 2)) x :=
            hs2_sm.smul (rotJ_smooth.contDiffAt.comp x (hU_sm 2))
          rcases fin3_cases' j with rfl | rfl | rfl
          · exact hpair_sm 5 6
          · exact ((hpair_sm 5 6).add hb0_sm).add hb2_sm
          · exact (hpair_sm 5 6).add hb0_sm
      have hnc_sm (i : Idx) : ContDiffAt ℝ ∞ (fun y =>
          normalCoeff (baseH3_X (y 0) !₂[y 1, y 2] j0 (y 3) (y 4) !₂[y 5, y 6] (y 7)) b i) x :=
        contDiffAt_const.mul (contDiffAt_const.inner ℝ ((hX_sm (forward i)).sub (hX_sm (back i))))
      have hd0s := hd0_sm b hX_sm hnc
      let V1F : Inputs17 → Fin 3 → P := fun y j =>
        (1 / inner ℝ (UF y j) (rotJ (djF y j))) • rotJ (djF y j)
      have hV1_sm (j : Fin 3) : ContDiffAt ℝ ∞ (fun y => V1F y j) x :=
        (contDiffAt_const.div ((hU_sm j).inner ℝ (rotJ_smooth.contDiffAt.comp x (hdj_sm j))) (hUdot j)).smul
          (rotJ_smooth.contDiffAt.comp x (hdj_sm j))
      let Q1F : Inputs17 → Fin 3 → P := fun y j =>
        (-1 / normalCoeff (baseH3_X (y 0) !₂[y 1, y 2] j0 (y 3) (y 4) !₂[y 5, y 6] (y 7)) b (j, false)) •
          basisVec (!(b (j, false)))
      have hQ1_sm (j : Fin 3) : ContDiffAt ℝ ∞ (fun y => Q1F y j) x :=
        (contDiffAt_const.div (hnc_sm (j, false)) (hnc (j, false))).smul contDiffAt_const
      have hk_sm : ContDiffAt ℝ ∞ (fun y =>
          baseH3_k b (y 0) !₂[y 1, y 2] j0 (y 3) (y 4) !₂[y 5, y 6] (y 7)) x :=
        (((hlam_sm 0).add (hlam_sm 1)).add (hlam_sm 2)).neg.div
          (ContDiffAt.sum fun j _ => (hQ1_sm j).inner ℝ ((hV1_sm (j - 1)).add (hV1_sm j))) hCQ
      have hd1s (i : Idx) : ContDiffAt ℝ ∞ (fun y =>
          baseH3_d1 b (y 0) !₂[y 1, y 2] j0 (y 3) (y 4) !₂[y 5, y 6] (y 7) i) x := by
        rcases i with ⟨j, m⟩
        cases m with
        | false =>
          exact hk_sm.neg.div ((hnc_sm (j, false)).mul
            (((axisMap (b (j, false))).contDiff.contDiffAt.comp x (hU_sm j)).pow 2))
            (mul_ne_zero (hnc (j, false)) (pow_ne_zero 2 (haxU j)))
        | true =>
          exact hk_sm.neg.div ((hnc_sm (j, true)).mul
            (((axisMap (b (j, true))).contDiff.contDiffAt.comp x (hk_sm.smul (hV1_sm j))).pow 2))
            (mul_ne_zero (hnc (j, true)) (pow_ne_zero 2 (haxV j)))
      have hdv_eq : dDiag (baseH3_X (x 0) !₂[x 1, x 2] j0 (x 3) (x 4) !₂[x 5, x 6] (x 7)) b
          (fun i k => if k = 0 then baseH3_d0 b (baseH3_X (x 0) !₂[x 1, x 2] j0 (x 3) (x 4) !₂[x 5, x 6] (x 7)) i
            else if k = 1 then baseH3_d1 b (x 0) !₂[x 1, x 2] j0 (x 3) (x 4) !₂[x 5, x 6] (x 7) i else 0) =
          dDiag (baseH3_X (x 0) !₂[x 1, x 2] j0 (x 3) (x 4) !₂[x 5, x 6] (x 7)) b
            (reconstructJet5 b S3 S4 S5 r3 r4 r5
              (baseH3_X (x 0) !₂[x 1, x 2] j0 (x 3) (x 4) !₂[x 5, x 6] (x 7))
              (baseH3_d0 b (baseH3_X (x 0) !₂[x 1, x 2] j0 (x 3) (x 4) !₂[x 5, x 6] (x 7)))
              (baseH3_d1 b (x 0) !₂[x 1, x 2] j0 (x 3) (x 4) !₂[x 5, x 6] (x 7))
              (unpackFree e3 8 (by decide) x) (unpackFree e4 11 (by decide) x) (unpackFree e5 14 (by decide) x)) := by
        funext i; simp [dDiag, reconstructJet5]
      have hev_eq : eEdge b
          (fun i k => if k = 0 then baseH3_d0 b (baseH3_X (x 0) !₂[x 1, x 2] j0 (x 3) (x 4) !₂[x 5, x 6] (x 7)) i
            else if k = 1 then baseH3_d1 b (x 0) !₂[x 1, x 2] j0 (x 3) (x 4) !₂[x 5, x 6] (x 7) i else 0) =
          eEdge b
            (reconstructJet5 b S3 S4 S5 r3 r4 r5
              (baseH3_X (x 0) !₂[x 1, x 2] j0 (x 3) (x 4) !₂[x 5, x 6] (x 7))
              (baseH3_d0 b (baseH3_X (x 0) !₂[x 1, x 2] j0 (x 3) (x 4) !₂[x 5, x 6] (x 7)))
              (baseH3_d1 b (x 0) !₂[x 1, x 2] j0 (x 3) (x 4) !₂[x 5, x 6] (x 7))
              (unpackFree e3 8 (by decide) x) (unpackFree e4 11 (by decide) x) (unpackFree e5 14 (by decide) x)) := by
        funext i; simp [eEdge, Tvec, reconstructJet5]
      refine ⟨hX_sm, fun i k => ?_⟩
      exact reconstructJet5_contDiffAt b S3 S4 S5 r3 r4 r5 hX_sm hd0s hd1s
        (hunpack_sm e3 8 (by decide)) (hunpack_sm e4 11 (by decide)) (hunpack_sm e5 14 (by decide))
        hnc (by rwa [hdv_eq]) (by rwa [hdv_eq, hev_eq]) (by rwa [hdv_eq, hev_eq])
        (by rwa [hdv_eq, hev_eq]) (by rwa [hdv_eq, hev_eq]) (by rwa [hdv_eq, hev_eq]) i k
private theorem vanderMat_det_contDiffAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {dv ev : E → Idx → ℝ} {x : E}
    (hdv : ∀ i, ContDiffAt ℝ ∞ (fun y => dv y i) x)
    (hev : ∀ i, ContDiffAt ℝ ∞ (fun y => ev y i) x)
    (hdt : ∀ j : Fin 3, dv x (j, true) ≠ 0)
    (hM : ∀ j : Fin 3, Moff (dv x) (ev x) j ≠ 0)
    (n : ℕ) (S : Finset Idx) (r : S → Fin (n + 1)) :
    ContDiffAt ℝ ∞ (fun y => (vanderMat n S r (dv y) (ev y)).det) x := by
  have hlf := linForm_contDiffAt hdv hev hdt hM
  exact matrix_det_contDiffAt fun i j =>
    ((hlf j.1).1.add (contDiffAt_const.mul (hlf j.1).2)).pow n

theorem chart5_open_smooth (c : Chart5Idx) :
    IsOpen (chart5Domain c) ∧
    ContDiffOn ℝ ∞ (chart5Theta c) (chart5Domain c) ∧
    ContDiffOn ℝ ∞ (chart5Jet c) (chart5Domain c) ∧
    ∀ x ∈ chart5Domain c, Pairwise fun j₁ j₂ =>
      direction (chart5Theta c x j₁) ≠ direction (chart5Theta c x j₂) ∧
      direction (chart5Theta c x j₁) ≠ -direction (chart5Theta c x j₂) := by
  have hdata_sm := chart5Data_contDiffAt c
  have hopen : IsOpen (chart5Domain c) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨hX_sm, hd_sm⟩ := hdata_sm x hx
    have hX_cont (i : Idx) : ContinuousAt (fun y => (chart5Data c y).1 i) x := (hX_sm i).continuousAt
    have hd_cont (i : Idx) (k : Fin 5) : ContinuousAt (fun y => (chart5Data c y).2 i k) x := (hd_sm i k).continuousAt
    let b := chart5Axis c
    have hnc_cont (i : Idx) : ContinuousAt (fun y => normalCoeff (chart5Data c y).1 b i) x :=
      continuousAt_const.mul (continuousAt_const.inner ((hX_cont (forward i)).sub (hX_cont (back i))))
    have hT_cont (i : Idx) : ContinuousAt (fun y => Tvec b (chart5Data c y).2 i) x :=
      continuousAt_const.add ((hd_cont i 0).smul continuousAt_const)
    have hdv_cont (i : Idx) : ContinuousAt (fun y => dDiag (chart5Data c y).1 b (chart5Data c y).2 i) x :=
      (hnc_cont i).mul (hd_cont i 1)
    have hev_cont (i : Idx) : ContinuousAt (fun y => eEdge b (chart5Data c y).2 i) x :=
      continuousAt_const.mul ((hT_cont i).inner (hT_cont (forward i)))
    have hth_cont (j : Fin 3) : ContinuousAt (fun y => chart5Theta c y j) x :=
      ((graphToAngle_smooth (b (j, true)) (chart5Orient c j)).continuous.continuousAt).comp
        (continuousAt_pi.mpr fun k => hd_cont (j, true) k)
    have hdir_cont (j : Fin 3) : ContinuousAt (fun y => direction (chart5Theta c y j)) x :=
      direction_smooth.continuous.continuousAt.comp (hth_cont j)
    have hx0 := hx; unfold chart5Domain at hx0
    rcases hx0 with ⟨hnc0, hev0, hdt0, hM0, hS20, hd10, hsep0, hrest0⟩
    have hM_cont (j : Fin 3) : ContinuousAt (fun y => Moff (dDiag (chart5Data c y).1 b (chart5Data c y).2)
        (eEdge b (chart5Data c y).2) j) x :=
      ((hev_cont (j, false)).neg.mul (hev_cont (j, true))).div (hdv_cont (j, true)) (hdt0 j)
    have hS2_cont : ContinuousAt (fun y => schurDiag (dDiag (chart5Data c y).1 b (chart5Data c y).2)
        (eEdge b (chart5Data c y).2) 2) x :=
      ((hdv_cont (2, false)).sub (((hev_cont (2, false)).pow 2).div (hdv_cont (2, true)) (hdt0 2))).sub
        (((hev_cont (2 - 1, true)).pow 2).div (hdv_cont (2 - 1, true)) (hdt0 (2 - 1)))
    have hdv_sm (j : Idx) : ContDiffAt ℝ ∞ (fun y => dDiag (chart5Data c y).1 b (chart5Data c y).2 j) x :=
      ((contDiffAt_const.mul (contDiffAt_const.inner ℝ ((hX_sm (forward j)).sub (hX_sm (back j))))).mul (hd_sm j 1))
    have hev_sm (j : Idx) : ContDiffAt ℝ ∞ (fun y => eEdge b (chart5Data c y).2 j) x :=
      contDiffAt_const.mul ((contDiffAt_const.add ((hd_sm j 0).smul contDiffAt_const)).inner ℝ
        (contDiffAt_const.add ((hd_sm (forward j) 0).smul contDiffAt_const)))
    have hdet_vander_cont {n : ℕ} (S : Finset Idx) (r : S → Fin (n + 1)) :
        ContinuousAt (fun y => (vanderMat n S r (dDiag (chart5Data c y).1 b (chart5Data c y).2)
          (eEdge b (chart5Data c y).2)).det) x :=
      (vanderMat_det_contDiffAt hdv_sm hev_sm hdt0 hM0 n S r).continuousAt
    have h_ev_common : ∀ᶠ y in 𝓝 x,
        (∀ i : Idx, normalCoeff (chart5Data c y).1 b i ≠ 0) ∧
        (∀ i : Idx, eEdge b (chart5Data c y).2 i ≠ 0) ∧
        (∀ j : Fin 3, dDiag (chart5Data c y).1 b (chart5Data c y).2 (j, true) ≠ 0) ∧
        (∀ j : Fin 3, Moff (dDiag (chart5Data c y).1 b (chart5Data c y).2) (eEdge b (chart5Data c y).2) j ≠ 0) ∧
        schurDiag (dDiag (chart5Data c y).1 b (chart5Data c y).2) (eEdge b (chart5Data c y).2) 2 ≠ 0 ∧
        (∀ j : Fin 3, (chart5Data c y).2 (j, true) 1 ≠ 0) ∧
        Pairwise (fun j₁ j₂ : Fin 3 =>
          direction (chart5Theta c y j₁) ≠ direction (chart5Theta c y j₂) ∧
          direction (chart5Theta c y j₁) ≠ -direction (chart5Theta c y j₂)) := by
      have e1 := eventually_all.mpr fun i => (hnc_cont i).eventually_ne (hnc0 i)
      have e2 := eventually_all.mpr fun i => (hev_cont i).eventually_ne (hev0 i)
      have e3 := eventually_all.mpr fun j => (hdv_cont (j, true)).eventually_ne (hdt0 j)
      have e4 := eventually_all.mpr fun j => (hM_cont j).eventually_ne (hM0 j)
      have e5 := hS2_cont.eventually_ne hS20
      have e6 := eventually_all.mpr fun j => (hd_cont (j, true) 1).eventually_ne (hd10 j)
      have e7 : ∀ᶠ y in 𝓝 x, Pairwise (fun j₁ j₂ : Fin 3 =>
          direction (chart5Theta c y j₁) ≠ direction (chart5Theta c y j₂) ∧
          direction (chart5Theta c y j₁) ≠ -direction (chart5Theta c y j₂)) := by
        have hp (j₁ j₂ : Fin 3) : ∀ᶠ y in 𝓝 x, j₁ ≠ j₂ →
            direction (chart5Theta c y j₁) ≠ direction (chart5Theta c y j₂) ∧
            direction (chart5Theta c y j₁) ≠ -direction (chart5Theta c y j₂) := by
          by_cases hne : j₁ = j₂
          · exact Eventually.of_forall fun _ h => (h hne).elim
          · filter_upwards [((hdir_cont j₁).sub (hdir_cont j₂)).eventually_ne (sub_ne_zero.mpr (hsep0 hne).1),
              ((hdir_cont j₁).add (hdir_cont j₂)).eventually_ne (by
                intro h0; exact (hsep0 hne).2 (eq_neg_of_add_eq_zero_left h0))] with y h1 h2 _
            exact ⟨sub_ne_zero.mp h1, fun h => h2 (by change direction (chart5Theta c y j₁) + direction (chart5Theta c y j₂) = 0; rw [h, neg_add_cancel])⟩
        exact eventually_all.mpr fun j₁ => eventually_all.mpr fun j₂ => hp j₁ j₂
      filter_upwards [e1, e2, e3, e4, e5, e6, e7] with y a1 a2 a3 a4 a5 a6 a7
      exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
    cases c with
    | case5 b' σ' S3 S4 S5 r3 r4 r5 e3 e4 e5 =>
      filter_upwards [h_ev_common,
        (hdet_vander_cont S3 r3).eventually_ne hrest0.1,
        (hdet_vander_cont S4 r4).eventually_ne hrest0.2.1,
        (hdet_vander_cont S5 r5).eventually_ne hrest0.2.2] with y hc hd3 hd4 hd5
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2, hd3, hd4, hd5⟩
    | case4 b' σ' j0 S3 S4 S5 r3 r4 r5 e3 e4 e5 =>
      filter_upwards [h_ev_common,
        (hdet_vander_cont S3 r3).eventually_ne hrest0.1,
        (hdet_vander_cont S4 r4).eventually_ne hrest0.2.1,
        (hdet_vander_cont S5 r5).eventually_ne hrest0.2.2] with y hc hd3 hd4 hd5
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2, hd3, hd4, hd5⟩
    | case3 b' σ' j0 S3 S4 S5 r3 r4 r5 e3 e4 e5 =>
      let c3 := Chart5Idx.case3 b' σ' j0 S3 S4 S5 r3 r4 r5 e3 e4 e5
      rcases hrest0 with ⟨hdetU, hUdot, hCQ, hk_ne, haxU, haxV, hd30, hd40, hd50⟩
      let djC : Inputs17 → Fin 3 → P := fun y j => (chart5Data c3 y).1 (j + 1, false) - (chart5Data c3 y).1 (j, false)
      have hdj_c (j : Fin 3) : ContinuousAt (fun y => djC y j) x := (hX_cont (j + 1, false)).sub (hX_cont (j, false))
      let lamC : Inputs17 → Fin 3 → ℝ := fun y j => if j = j0 then 1 else if j = j0 + 1 then y 3 else y 4
      have hlam_c (j : Fin 3) : ContinuousAt (fun y => lamC y j) x := by
        dsimp only [lamC]; split_ifs
        · exact continuousAt_const
        · exact (continuous_apply 3).continuousAt
        · exact (continuous_apply 4).continuousAt
      let UC : Inputs17 → Fin 3 → P := fun y j =>
        (1 / 2 : ℝ) • (lamC y j • djC y j - lamC y (j + 1) • djC y (j + 1) + lamC y (j + 2) • djC y (j + 2))
      have hU_c (j : Fin 3) : ContinuousAt (fun y => UC y j) x :=
        (continuousAt_const (y := (1 / 2 : ℝ))).smul ((((hlam_c j).smul (hdj_c j)).sub
          ((hlam_c (j + 1)).smul (hdj_c (j + 1)))).add
          ((hlam_c (j + 2)).smul (hdj_c (j + 2))))
      let V1C : Inputs17 → Fin 3 → P := fun y j => (1 / inner ℝ (UC y j) (rotJ (djC y j))) • rotJ (djC y j)
      have hV1_c (j : Fin 3) : ContinuousAt (fun y => V1C y j) x :=
        (continuousAt_const.div ((hU_c j).inner (rotJ_smooth.continuous.continuousAt.comp (hdj_c j))) (hUdot j)).smul
          (rotJ_smooth.continuous.continuousAt.comp (hdj_c j))
      let Q1C : Inputs17 → Fin 3 → P := fun y j => (-1 / normalCoeff (chart5Data c3 y).1 b' (j, false)) • basisVec (!(b' (j, false)))
      have hQ1_c (j : Fin 3) : ContinuousAt (fun y => Q1C y j) x :=
        (continuousAt_const.div (hnc_cont (j, false)) (hnc0 (j, false))).smul continuousAt_const
      have hCQ_c : ContinuousAt (fun y => ∑ j : Fin 3, inner ℝ (Q1C y j) (V1C y (j - 1) + V1C y j)) x := by
        have hterm (j : Fin 3) : ContinuousAt (fun y => inner ℝ (Q1C y j) (V1C y (j - 1) + V1C y j)) x :=
          (hQ1_c j).inner ((hV1_c (j - 1)).add (hV1_c j))
        have heq : (fun y => ∑ j : Fin 3, inner ℝ (Q1C y j) (V1C y (j - 1) + V1C y j)) = fun y =>
            inner ℝ (Q1C y 0) (V1C y (0 - 1) + V1C y 0) +
            inner ℝ (Q1C y 1) (V1C y (1 - 1) + V1C y 1) +
            inner ℝ (Q1C y 2) (V1C y (2 - 1) + V1C y 2) := by
          funext y; simp [Fin.sum_univ_three]
        rw [heq]; exact ((hterm 0).add (hterm 1)).add (hterm 2)
      have hk_c : ContinuousAt (fun y => baseH3_k b' (y 0) !₂[y 1, y 2] j0 (y 3) (y 4) !₂[y 5, y 6] (y 7)) x :=
        (((hlam_c 0).add (hlam_c 1)).add (hlam_c 2)).neg.div hCQ_c hCQ
      have hdetU_c : ContinuousAt (fun y => det2 (UC y 1) (UC y 2)) x :=
        (det2_smooth contDiff_fst contDiff_snd).continuous.continuousAt.comp ((hU_c 1).prodMk (hU_c 2))
      filter_upwards [h_ev_common,
        hdetU_c.eventually_ne hdetU,
        eventually_all.mpr (fun j => ((hU_c j).inner (rotJ_smooth.continuous.continuousAt.comp (hdj_c j))).eventually_ne (hUdot j)),
        hCQ_c.eventually_ne hCQ,
        hk_c.eventually_ne hk_ne,
        eventually_all.mpr (fun j => ((axisMap (b' (j, false))).continuous.continuousAt.comp (hU_c j)).eventually_ne (haxU j)),
        eventually_all.mpr (fun j => ((axisMap (b' (j, true))).continuous.continuousAt.comp (hk_c.smul (hV1_c j))).eventually_ne (haxV j)),
        (hdet_vander_cont S3 r3).eventually_ne hd30,
        (hdet_vander_cont S4 r4).eventually_ne hd40,
        (hdet_vander_cont S5 r5).eventually_ne hd50] with y hc h1 h2 h3 h4 h5 h6 hd3 hd4 hd5
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2,
        h1, h2, h3, h4, h5, h6, hd3, hd4, hd5⟩
  refine ⟨hopen, ?_, ?_, fun x hx => hx.2.2.2.2.2.2.1⟩
  · intro x hx
    obtain ⟨_, hd_sm⟩ := hdata_sm x hx
    refine (contDiffAt_pi.mpr fun j => ?_).contDiffWithinAt
    exact ((graphToAngle_smooth _ _).of_le (by simp)).contDiffAt.comp x
      (contDiffAt_pi.mpr fun k => hd_sm (j, true) k)
  · intro x hx
    obtain ⟨hX_sm, hd_sm⟩ := hdata_sm x hx
    have hd1 := hx.2.2.2.2.2.1
    refine (contDiffAt_pi.mpr fun j => ?_).contDiffWithinAt
    exact ((graphToSupportJet5_smooth (chart5Axis c (j, true)) (chart5Orient c j) (hd1 j)).of_le (by simp)).comp x
      ((hX_sm (j, true)).prodMk (contDiffAt_pi.mpr fun k => hd_sm (j, true) k))

/-- Final algebraic packaging: a single countable family `(D, θ, J)` on `Inputs17` that covers
the 5th-order support jets of EVERY `Order4Config`! -/
theorem order4_countable_cover :
    ∃ (D : ℕ → Set Inputs17) (θ : ℕ → Inputs17 → Fin 3 → ℝ) (J : ℕ → Inputs17 → JetList5),
      (∀ n, IsOpen (D n) ∧ ContDiffOn ℝ ∞ (θ n) (D n) ∧ ContDiffOn ℝ ∞ (J n) (D n) ∧
        ∀ x ∈ D n, Pairwise fun i j => direction (θ n x i) ≠ direction (θ n x j) ∧
          direction (θ n x i) ≠ -direction (θ n x j)) ∧
      ∀ {b : Axis} {σ : Fin 3 → Bool} (C : Order4Config b σ),
        ∃ n x, x ∈ D n ∧
          (∀ j : Fin 3, θ n x j = graphToAngle (b (j, true)) (σ j) (C.d (j, true))) ∧
          (∀ j : Fin 3, J n x j = graphToSupportJet5 (b (j, true)) (σ j) (C.X (j, true)) (C.d (j, true))) := by
  have hne : Nonempty Chart5Idx := by
    let S3 : Finset Idx := {(0, false), (1, false), (2, false)}
    have hcard : Fintype.card {i : Idx // i ∉ S3} = 3 := by
      have : S3.card = 3 := by
        dsimp only [S3]; rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
      have h1 : Fintype.card {i : Idx // i ∉ S3} = (Finset.univ \ S3).card := by
        rw [← Fintype.card_coe]; apply Fintype.card_congr
        exact { toFun := fun a => ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, a.2⟩⟩
                invFun := fun a => ⟨a.1, (Finset.mem_sdiff.mp a.2).2⟩
                left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, this]; rfl
    let e3 : Fin 3 ≃ {i : Idx // i ∉ S3} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
    exact ⟨Chart5Idx.case3 (fun _ => false) (fun _ => false) 0 S3 S3 S3 (fun _ => 0) (fun _ => 0) (fun _ => 0) e3 e3 e3⟩
  have : Countable Chart5Idx := chart5Idx_countable
  obtain ⟨enum, henum⟩ := exists_surjective_nat Chart5Idx
  refine ⟨fun n => chart5Domain (enum n), fun n => chart5Theta (enum n), fun n => chart5Jet (enum n),
    fun n => chart5_open_smooth (enum n), fun {b σ} C => ?_⟩
  obtain ⟨c, x, hx, hb, hσ, hdata⟩ := exists_chart5_of_config C
  obtain ⟨n, rfl⟩ := henum c
  refine ⟨n, x, hx, fun j => ?_, fun j => ?_⟩
  · unfold chart5Theta; dsimp only; rw [hdata, hb, hσ]
  · unfold chart5Jet; dsimp only; rw [hdata, hb, hσ]

end MinkowskiBilliard.V4

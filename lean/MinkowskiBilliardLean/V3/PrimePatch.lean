module

public import MinkowskiBilliardLean.V3.PatchDensity
public import MinkowskiBilliardLean.V3.PhaseFractions

/-! Irreducibility of the initial phase image and its rational images,
expressed by simultaneous nonvanishing on the actual real family. -/

@[expose] public section
noncomputable section
open Set Function
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial
variable {d : ℕ} {α σ τ : Type} {U : Set α} {A B : Set (V d)}

def complexPoint (x : V d) : Fin d → ℂ := fun i => x i

def PrimeImage (U : Set α) (z : α → σ → ℂ) :=
  ∀ p q : MvPolynomial σ ℂ, (∃ s ∈ U, eval (z s) p ≠ 0) → (∃ s ∈ U, eval (z s) q ≠ 0) →
    ∃ s ∈ U, eval (z s) p ≠ 0 ∧ eval (z s) q ≠ 0

theorem patch_prime (h : algebraicPatch A) : PrimeImage A complexPoint := by
  obtain ⟨g,hg,he⟩ := algebraic_patch_ideal h
  rintro p q ⟨x,hx,hp⟩ ⟨y,hy,hq⟩
  by_contra! hn
  have hd : g ∣ p*q := by
    apply (he _).mp
    intro z hz
    rw [map_mul]
    by_cases e : eval (complexPoint z) p = 0
    · exact mul_eq_zero_of_left e _
    exact mul_eq_zero_of_right _ (hn z hz e)
  rcases (Irreducible.prime hg).dvd_or_dvd hd with h|h
  · exact hp ((he p).mpr h _ hx)
  exact hq ((he q).mpr h _ hy)

theorem substitute_eval (z : σ → ℂ) (t : τ → MvPolynomial σ ℂ)
    (p : MvPolynomial τ ℂ) :
    eval z (aeval t p) = eval (fun i => eval z (t i)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add _ _ h k => rw [map_add,map_add,map_add,h,k]
  | mul_X _ i h => rw [map_mul,map_mul,map_mul,h,aeval_X,eval_X]

def twoPoints (x y : V d) : Vars d → ℂ := fun i => coord (x,y) i

theorem specialize_left (p : MvPolynomial (Vars d) ℂ) (y : V d) :
    ∃ r : MvPolynomial (Fin d) ℂ, ∀ x, eval (complexPoint x) r = eval (twoPoints x y) p := by
  refine ⟨aeval (fun i => if i.1 then C (y i.2 : ℂ) else X i.2) p,fun x => ?_⟩
  rw [substitute_eval]
  congr 2
  funext i
  rcases i with ⟨_|_,i⟩ <;> simp [complexPoint,twoPoints,coord]

theorem specialize_right (p : MvPolynomial (Vars d) ℂ) (x : V d) :
    ∃ r : MvPolynomial (Fin d) ℂ, ∀ y, eval (complexPoint y) r = eval (twoPoints x y) p := by
  refine ⟨aeval (fun i => if i.1 then X i.2 else C (x i.2 : ℂ)) p,fun y => ?_⟩
  rw [substitute_eval]
  congr 2
  funext i
  rcases i with ⟨_|_,i⟩ <;> simp [complexPoint,twoPoints,coord]

theorem phase_prime {F : Gauge d} {T : Set (State d)} (ha : algebraicPatch A)
    (hb : algebraicPatch B) (h : phase F '' T = A ×ˢ B) :
    PrimeImage T (fun s i => (coord (phase F s) i : ℂ)) := by
  have hm (s) (hs : s ∈ T) : phase F s ∈ A ×ˢ B := h ▸ mem_image_of_mem _ hs
  rintro p q ⟨s,hs,hp⟩ ⟨t,ht,hq⟩
  obtain ⟨r,hr⟩ := specialize_left p (phase F s).2
  obtain ⟨u,hu⟩ := specialize_left q (phase F t).2
  obtain ⟨x,hx,h₁,h₂⟩ := patch_prime ha r u
    ⟨_,(hm s hs).1,by rw [hr]; exact hp⟩ ⟨_,(hm t ht).1,by rw [hu]; exact hq⟩
  obtain ⟨l,hl⟩ := specialize_right p x
  obtain ⟨m,hmm⟩ := specialize_right q x
  obtain ⟨y,hy,h₃,h₄⟩ := patch_prime hb l m
    ⟨_,(hm s hs).2,by rw [hl,← hr]; exact h₁⟩ ⟨_,(hm t ht).2,by rw [hmm,← hu]; exact h₂⟩
  obtain ⟨z,hz,he⟩ := show (x,y) ∈ phase F '' T by rw [h]; exact ⟨hx,hy⟩
  rw [hl] at h₃
  rw [hmm] at h₄
  exact ⟨z,hz,by dsimp only; rw [he]; exact h₃,by dsimp only; rw [he]; exact h₄⟩


def QuotientOn (U : Set α) (z : α → σ → ℂ) (f : α → ℂ) :=
  ∃ p q : MvPolynomial σ ℂ, ∀ s ∈ U, eval (z s) q ≠ 0 ∧
    f s = eval (z s) p / eval (z s) q

variable {z : α → σ → ℂ} {w : α → τ → ℂ} {f g : α → ℂ}

theorem QuotientOn.add (hf : QuotientOn U z f) (hg : QuotientOn U z g) :
    QuotientOn U z (fun s => f s + g s) := by
  obtain ⟨p,q,h⟩ := hf
  obtain ⟨r,t,k⟩ := hg
  refine ⟨p*t+q*r,q*t,fun s hs => ?_⟩
  obtain ⟨hq,he⟩ := h s hs
  obtain ⟨ht,he'⟩ := k s hs
  simp only [map_add,map_mul,he,he']
  exact ⟨mul_ne_zero hq ht,div_add_div _ _ hq ht⟩

theorem QuotientOn.mul (hf : QuotientOn U z f) (hg : QuotientOn U z g) :
    QuotientOn U z (fun s => f s * g s) := by
  obtain ⟨p,q,h⟩ := hf
  obtain ⟨r,t,k⟩ := hg
  refine ⟨p*r,q*t,fun s hs => ?_⟩
  simp only [map_mul,(h s hs).2,(k s hs).2]
  exact ⟨mul_ne_zero (h s hs).1 (k s hs).1,div_mul_div_comm ..⟩

theorem quotient_eval (hw : ∀ i, QuotientOn U z (fun s => w s i))
    (p : MvPolynomial τ ℂ) : QuotientOn U z (fun s => eval (w s) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c,1,fun _ _ => by simp⟩
  | add _ _ h k => simpa only [map_add] using h.add k
  | mul_X _ i h => simpa only [map_mul,eval_X] using h.mul (hw i)

theorem PrimeImage.transfer (hz : PrimeImage U z)
    (hw : ∀ i, QuotientOn U z (fun s => w s i)) : PrimeImage U w := by
  rintro p q ⟨s,hs,hp⟩ ⟨t,ht,hq⟩
  obtain ⟨a,b,h⟩ := quotient_eval hw p
  obtain ⟨c,d,k⟩ := quotient_eval hw q
  dsimp only at h k
  rw [(h s hs).2] at hp
  rw [(k t ht).2] at hq
  obtain ⟨x,hx,ha,hc⟩ := hz a c ⟨s,hs,fun e => hp (by rw [e,zero_div])⟩
    ⟨t,ht,fun e => hq (by rw [e,zero_div])⟩
  refine ⟨x,hx,?_,?_⟩
  · rw [(h x hx).2]
    exact div_ne_zero ha (h x hx).1
  rw [(k x hx).2]
  exact div_ne_zero hc (k x hx).1

theorem Scalar.complexify {T : Set (State d)} {S : State d → State d} {u : State d → ℝ}
    (h : Scalar T S u) : QuotientOn T (fun s i => (coord (S s) i : ℂ)) (fun s => u s) := by
  obtain ⟨a,b,he⟩ := h
  let j := algebraMap ℝ ℂ
  refine ⟨MvPolynomial.map j a,MvPolynomial.map j b,fun s hs => ?_⟩
  change MvPolynomial.eval (j ∘ coord (S s)) _ ≠ 0 ∧ j (u s) = MvPolynomial.eval (j ∘ coord (S s)) _ /
    MvPolynomial.eval (j ∘ coord (S s)) _
  rw [eval_map,eval_map,← eval₂_comp,← eval₂_comp,(he s hs).2,map_div₀]
  exact ⟨fun e => (he s hs).1 (j.injective (e.trans (map_zero j).symm)),rfl⟩

theorem vector_prime {F : Gauge d} {T : Set (State d)} {Y : State d → V d}
    (ha : algebraicPatch A) (hb : algebraicPatch B) (h : phase F '' T = A ×ˢ B)
    (hy : Vector T (phase F) Y) : PrimeImage T (complexPoint ∘ Y) :=
  (phase_prime ha hb h).transfer (fun i => (hy i).complexify)


theorem PrimeImage.irreducible_factor (hz : PrimeImage U z) (hne : U.Nonempty)
    {p : MvPolynomial σ ℂ} (hp : p ≠ 0) (he : ∀ s ∈ U, eval (z s) p = 0) :
    ∃ g : MvPolynomial σ ℂ, Irreducible g ∧ g ∣ p ∧ ∀ s ∈ U, eval (z s) g = 0 := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hp rfl).elim
  | unit u hu =>
    obtain ⟨x,hx⟩ := hne
    exact ((hu.map (MvPolynomial.eval (z x))).ne_zero (he x hx)).elim
  | mul a i ha hi ih =>
    by_cases h : ∀ s ∈ U, eval (z s) i = 0
    · exact ⟨i,hi,dvd_mul_right _ _,h⟩
    push Not at h
    have h' : ∀ s ∈ U, eval (z s) a = 0 := by
      by_contra! hn
      obtain ⟨x,hx,h₁,h₂⟩ := hz i a h hn
      exact mul_ne_zero h₁ h₂ (by rw [← map_mul,he x hx])
    obtain ⟨g,hg,hd,hg'⟩ := ih ha h'
    exact ⟨g,hg,dvd_mul_of_dvd_right hd _,hg'⟩

end MinkowskiBilliard.V3.Chord

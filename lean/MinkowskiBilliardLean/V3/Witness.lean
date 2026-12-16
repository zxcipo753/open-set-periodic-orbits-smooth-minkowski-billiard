module

public import MinkowskiBilliardLean.V3.RationalJets
public import MinkowskiBilliardLean.V3.ShortAssembly

/-! Exact Cartesian coefficients on the same 44 flights that carry the
open family. All coefficients in this construction are already rational. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace MinkowskiBilliard.V3

namespace Poly
open Blocks (Rank K J Node E next active embed Triple Frac)
open Blocks.Rank

section
variable [rk : Rank]

theorem axis_field (i k : Fin (m+1)) : InField ((EuclideanSpace.single i (1:ℝ)) k) := by
  rw [EuclideanSpace.single,PiLp.single_apply]
  split
  · exact InField.one
  exact InField.zero

theorem embed_field (b : Node) (a : Triple Frac) (k : Fin (m+1)) :
    InField (embed b a.cast k) := by
  simp only [embed,Triple.cast,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  exact (((InField.frac _).mul (axis_field _ _)).add
    ((InField.frac _).mul (axis_field _ _))).add ((InField.frac _).mul (axis_field _ _))

theorem col_field (a : Edge) (i : K) (k : Fin (m+1)) : InField (col a i k) := by
  unfold col
  split
  · exact embed_field _ (witness (key a).s (key a).t (key a).k).X _
  split
  · exact embed_field _ (witness (key a).s (key a).t (key a).k).Y _
  exact axis_field _ _

theorem point_field (a : Edge) (k : Fin (m+1)) : InField (point a k) :=
  embed_field a.1 (witness (key a).s (key a).t (key a).k).q k

end

local instance twoSlots : Rank := ⟨2,le_rfl⟩

theorem square_term (b : Node) : Quartic (fun x => norm2 (tuple b x)) := by
  unfold norm2
  apply Quartic.sum
  intro i
  exact Quartic.monomial (i,active b i) 1

theorem weight_term (b : Node) : Quartic (fun x => weight b (tuple b x)) := by
  unfold weight cubic fourth
  apply Quartic.add
  · apply Quartic.sum
    intro i
    apply Quartic.scale _ (Quartic.monomial (i,active b i) 2)
    split
    · exact ⟨-4/3,0,by norm_num⟩
    exact InField.zero
  apply Quartic.sum
  intro i
  apply Quartic.scale _ (Quartic.monomial (i,active b i) 3)
  unfold sign
  split
  · exact ⟨-1/3,0,by norm_num⟩
  exact ⟨1/3,0,by norm_num⟩

theorem momentum_quartic (a : Edge) (k : Fin 3) :
    Quartic (fun x => innerSL ℝ (mom a x) (EuclideanSpace.single k 1)) := by
  let r := witness (key a).s (key a).t (key a).k
  have hv : InField (velocity a k) := embed_field a.1 r.v k
  have hd : InField (acc a k) := embed_field a.1 r.D k
  have he : InField (corr a k) := embed_field a.1 r.E k
  simp only [innerSL_apply_apply,mom,vector,transverse_apply,inner_add_left,
    real_inner_smul_left,sum_inner]
  simp only [EuclideanSpace.inner_single_right,conj_trivial,one_mul,div_eq_mul_inv]
  refine Quartic.add (Quartic.add (Quartic.add (Quartic.const hv) ?_) ?_)
    ((weight_term a.1).mul he)
  · apply Quartic.scale (c := 2) (by exact ⟨2,0,by norm_num⟩)
    apply Quartic.sum
    intro i
    exact (Quartic.coord (i,active a.1 i)).mul (col_field a i k)
  exact ((square_term a.1).mul (by exact ⟨1/2,0,by norm_num⟩)).mul hd

theorem exact_witness : Witness44 := by
  obtain ⟨F,hF,Ω,hΩ,hp,i,S,hs,hi,ho,h⟩ := realize
  refine ⟨F,hF,Ω,hΩ,hp,S,hs,hi,ho,?_⟩
  intro j _ k
  refine ⟨?_,_,momentum_quartic ((step^j) i) k,?_⟩
  · rw [(h j).1]
    exact point_field _ _
  filter_upwards [(h j).2] with x hx
  rw [hx]

end Poly

theorem theorem_2iii : Theorem2iii := ⟨period_bound,Poly.exact_witness⟩

theorem draft_bound : ConvexDraft.BoundedPeriod := by
  obtain ⟨F,hF,Ω,hΩ,hp,-⟩ := Poly.exact_witness
  refine ⟨?_,F,hF,Ω,hΩ.1,hΩ.2,hp⟩
  intro d hd
  obtain ⟨G,hG,T,hT,q,hq,h⟩ := period_bound d hd
  exact ⟨G,hG,T,hT.1,hT.2,q,by rw [show 4*(d-1)+7=4*d+3 by omega]; exact hq,h⟩

end MinkowskiBilliard.V3

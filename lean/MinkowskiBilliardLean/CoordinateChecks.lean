module

public import MinkowskiBilliardLean.BlockData

/-! If a common-axis coordinate agrees at two sites, then so does the source-axis coefficient. The test for parallel directions includes the negative sign. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks


def equalCoeff (a b : Key) :=
  let A := keyRow witness a
  let B := keyRow witness b
  (!(A.q.x.eqb B.q.x) || A.q.y.eqb B.q.y) &&
  (!(A.v.x.eqb B.v.x) || A.v.y.eqb B.v.y) &&
  (!(A.v.x.eqb (-B.v.x)) || A.v.y.eqb (-B.v.y))

set_option maxHeartbeats 4000000 in
theorem coeff_ok : eachKey (fun a => eachKey (equalCoeff a)) = true := by decide +kernel

theorem coefficient (a b : Key) :
    ((rowK a).q.x = (rowK b).q.x → (rowK a).q.y = (rowK b).q.y) ∧
    ((rowK a).v.x = (rowK b).v.x → (rowK a).v.y = (rowK b).v.y) ∧
    ((rowK a).v.x = -(rowK b).v.x → (rowK a).v.y = -(rowK b).v.y) := by
  have hh : equalCoeff a b = true := eachKey_spec (eachKey_spec coeff_ok a) b
  simp only [equalCoeff,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Frac.eqb_false,
    Frac.eqb_true,Frac.neg] at hh
  exact ⟨fun e => hh.1.1.resolve_left (not_not.mpr e),fun e => hh.1.2.resolve_left (not_not.mpr e),
    fun e => hh.2.resolve_left (not_not.mpr e)⟩

end Blocks
end MinkowskiBilliard

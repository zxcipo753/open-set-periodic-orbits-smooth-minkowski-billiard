module

public import MinkowskiBilliardLean.RationalBlocks

/-! Exhaustive rational checks by reduction in the Lean kernel. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks


set_option maxHeartbeats 3000000 in
theorem local_ok : eachKey (localCheck witness) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem pair_ok : eachKey (fun a => eachKey (pairCheck witness a)) = true := by decide +kernel

theorem local_checked (a : Key) : localCheck witness a = true := eachKey_spec local_ok a

theorem pair_checked (a b : Key) : pairCheck witness a b = true :=
  eachKey_spec (eachKey_spec pair_ok a) b

end Blocks
end MinkowskiBilliard

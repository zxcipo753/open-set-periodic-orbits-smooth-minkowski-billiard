module

public import MinkowskiBilliardLean.V3.ShortRows

/-! All arithmetic on the four templates reduces in the kernel. -/

@[expose] public section
namespace MinkowskiBilliard.V3.Poly

set_option maxHeartbeats 8000000 in
theorem local_ok : eachKey (localCheck witness) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem pair_ok : eachKey (fun a => eachKey (pairCheck witness a)) = true := by decide +kernel

set_option maxHeartbeats 500000 in
theorem height_ok : eachKey (heightTest witness) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
theorem support_ok : eachKey (fun a => eachKey (supportTest witness a)) = true := by decide +kernel

theorem local_checked (a : Key) : localCheck witness a = true := eachKey_spec local_ok a

theorem pair_checked (a b : Key) : pairCheck witness a b = true :=
  eachKey_spec (eachKey_spec pair_ok a) b

theorem support_checked (a b : Key) : supportTest witness a b = true :=
  eachKey_spec (eachKey_spec support_ok a) b

end MinkowskiBilliard.V3.Poly

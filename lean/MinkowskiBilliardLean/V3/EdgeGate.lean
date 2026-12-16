import MinkowskiBilliardLean.SpecGate
import MinkowskiBilliardLean.Main
import MinkowskiBilliardLean.V3.Existence
import MinkowskiBilliardLean.V3.EdgeClosure
import MinkowskiBilliardLean.V3.Theorem4
import MinkowskiBilliardLean.V3.Theorem5

open MinkowskiBilliard

example : V3.Triangle.Regular.BoundaryTest := V3.Triangle.Regular.Edge.boundary
example : Thm1a ∧ Thm1b ∧ Thm1c ∧ Thm1d := main_theorems
example : V3.Theorem1 := V3.theorem_1
example : V3.Theorem2 := V3.theorem_2
example : V3.Theorem3 := V3.theorem_3
example : V3.Corollary1 := V3.corollary_1
example : V3.Theorem4 := V3.theorem_4
example : V3.Theorem5 := V3.theorem_5

#print axioms V3.Triangle.Regular.Edge.boundary
#print axioms main_theorems
#print axioms V3.theorem_1
#print axioms V3.theorem_2
#print axioms V3.theorem_3
#print axioms V3.corollary_1
#print axioms V3.theorem_4
#print axioms V3.theorem_5

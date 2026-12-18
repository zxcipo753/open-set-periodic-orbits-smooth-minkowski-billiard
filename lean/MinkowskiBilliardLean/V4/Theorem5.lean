module

public import MinkowskiBilliardLean.V4.GermRigidity
public import MinkowskiBilliardLean.V4.Order4Generic
public import MinkowskiBilliardLean.V4.SharpOrder4
public import MinkowskiBilliardLean.V3.Theorem5

/-!
# Theorem 5 (`v4.0.0`): Complete Planar Rigidity, Uniform Generic Order-4 Obstruction & Sharpness

Assembles all seven conjuncts of `V4.Theorem5`:
1. `V4.germ_rigidity` (`GermRigidityV4`, including density-point convergent Taylor series)
2. `V3.Planar.no_arc` (`Planar.NoArc`)
3. `V4.generic_norms_order_4` (`GenericNormsOrder4`, uniform order `≤ 4` on ALL convex tables)
4. `V4.finite_obstruction_5` (`FiniteObstruction5`, `≤ 17` parameters vs 18 5-jet entries)
5. `V4.generic_tables_order_4` (`GenericTablesOrder4`, uniform order `≤ 4` for ALL smooth norms)
6. `V4.sharp_generic_norms` (`SharpGenericNorms`, `C⁵`-open family of norms with exact order-4 orbits)
7. `V4.sharp_generic_tables` (`SharpGenericTables`, `C⁵`-open family of tables with exact order-4 orbits)
-/

@[expose] public section

namespace MinkowskiBilliard.V4

/-- **Theorem 5 (`v4.0.0`)**: Complete planar triangular rigidity, uniform generic order-4
obstruction for norms and positively curved tables, fifth-order finite obstruction, and sharpness
of the generic order-4 bound on nonempty `C⁵`-open sets of both norms and tables. -/
theorem theorem_5 : Theorem5 :=
  ⟨germ_rigidity, V3.Planar.no_arc, generic_norms_order_4, finite_obstruction_5,
    generic_tables_order_4, sharp_generic_norms, sharp_generic_tables⟩

end MinkowskiBilliard.V4

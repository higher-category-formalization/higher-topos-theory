module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.CylinderPointwiseUnit
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion

/-!
# The contravariant exponential under interchange

The quasicategorical limit step of HTT Proposition A.3.6.15, for the diagram
obtained from the chosen paired family. Interchange gives right adjoints in the
other slot. The exponent mate turns their counits into pointwise units for
`b ↦ x^b`, so we need not identify a particular left adjoint with the opposite
exponential.
-/

public section

open CategoryTheory MonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit.ProductAdjointFamily

variable {C : SSet.{u}} [C.Quasicategory] {mul : C ⊗ C ⟶ C}
  (F : ProductAdjointFamily mul) (c : CartesianProductInterchange mul) (x : C _⦋0⦌)

local instance : C.op.Quasicategory := quasicategory_op

include c

/-- The actual exponential of the paired family is a right adjoint. -/
theorem exists_leftAdjoint_exponential_of_interchange :
    ∃ l : C ⟶ C.op, IsQuasicategoryLeftAdjoint l (F.exponential x) :=
  exists_leftAdjoint_of_forall_exists_isPointwiseUnit (F.exponential x)
    (F.exists_isPointwiseUnit_of_exponentMate x (F.exponentMate x)
      (F.exists_rightAdjoint_leftMultiplication c))

/-- A global unit for the contravariant exponential, with equivalences on
mapping spaces at all objects. The left functor is constructed, not prescribed. -/
theorem exists_exponential_unit_of_interchange :
    ∃ (l : C ⟶ C.op) (η : AdjunctionUnitTransformation l (F.exponential x)), η.IsUnit := by
  obtain ⟨l, hl⟩ := F.exists_leftAdjoint_exponential_of_interchange c x
  exact ⟨l, (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hl⟩

/-- Apply the chosen exponential to the literal opposite of a colimit cocone. -/
theorem isLimitDiagram_oppositeCocone_of_interchange {K : SSet.{u}}
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (hq : IsColimitDiagram q) :
    IsLimitDiagram (oppositeCoconeDiagram q ≫ F.exponential x) :=
  F.isLimitDiagram_oppositeCocone_of_exponentMate_of_interchange c x (F.exponentMate x) q hq

end HigherToposTheory.WeakExponentialLimit.ProductAdjointFamily

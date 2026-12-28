module

import all HigherToposTheory.Chapter7.ClassicalEtaleCoefficientEvaluationBase
import all HigherToposTheory.Chapter7.BoundedHypercoverVaryingCospan

/-! The actual coefficient comparison in the simplicial set of bounded diagrams. -/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality SliceClassification

universe u

noncomputable section
attribute [local instance] kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

private abbrev coefficientProductMap :=
  Functor.LaxMonoidal.μ UL (BoundedMappingIndex J X) spaces.{u}

private abbrev literalBoundedMappingClassifier :=
  curry (coefficientProductMap J (X := X) ≫ literalBoundedMappingFamily J hX)

private abbrev evaluationBaseClassifier := liftedEvaluationFamily J X ≫
  (MonoidalClosed.pre (simplicialRightConeDiagram.app (UL.obj (BoundedMappingIndex J X)))).app spaces.{u + 1}

variable
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (dI : letI := I; MorphismProperty.FunctorialFactorizationData
      (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))

set_option maxHeartbeats 850000 in
private def coefficientClassifierComparison :
    SSet.Homotopy (evaluationBaseClassifier J (X := X)) (literalBoundedMappingClassifier J hX) :=
  let H := homotopyPrecomp (coefficientProductMap J (X := X)) (coefficientBaseComparison J hX I hIcof hIw dI)
  let R := curryHomotopy H
  simplicialHomotopyOfCylinder R.h
    (R.h₀.trans ((congrArg curry (liftedEvaluationFamily_base J X).symm).trans (curry_uncurry _)))
    R.h₁

set_option maxHeartbeats 850000 in
private theorem coefficientClassifierComparison_isIso :
    IsIso (natTransHom (coefficientClassifierComparison J hX I hIcof hIw dI)) := by
  let E := coefficientBaseComparison J hX I hIcof hIw dI
  let H := homotopyPrecomp (coefficientProductMap J (X := X)) E
  let R := coefficientClassifierComparison J hX I hIcof hIw dI
  have hE : IsIso (natTransHom E) := by
    change IsIso (natTransHom (coefficientBaseComparison J hX I hIcof hIw dI))
    rw [coefficientBaseComparison_class]
    infer_instance
  apply (natTransHom_isIso_iff R).2
  intro k
  let i := lift (𝟙 (UL.obj (BoundedMappingIndex J X))) (SSet.const k)
  let S := homotopyPrecomp i H
  have hi : IsIso (natTransHom S) := by
    apply (natTransHom_isIso_iff S).2
    intro r
    rw [homEdge_homotopyPrecomp, homEdge_homotopyPrecomp]
    exact (natTransHom_isIso_iff E).1 hE _
  have hR : (homEdge R k).edge = (homEdge (curryHomotopy H) k).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [homEdge_yoneda, homEdge_yoneda]
    rfl
  exact isIso_homMk_of_edge_eq (natTransEdge S) (homEdge R k)
    (hR.trans (curryHomotopy_vertex_edge H (curryHomotopy H) rfl k)).symm hi

end

end HigherToposTheory.HoyoisTestSpaceNaturality

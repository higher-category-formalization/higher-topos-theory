module

import all HigherToposTheory.Chapter7.ClassicalEtalePairedCompletedIso
import all HigherToposTheory.Chapter7.ClassicalEtalePairedKanEndpoint

/-! One equivalence from the original evaluated base to the literal
mapping-spaces family on all coefficients. -/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality SliceClassification

universe u

noncomputable section
attribute [local instance] kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

private abbrev evaluatedBoundedMappingFamily :=
  UL.map (uncurry (boundedMappingDiagram J X)) ≫ spacesValueUniverseLift.{u}

variable
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (dI : letI := I; MorphismProperty.FunctorialFactorizationData
      (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))

set_option maxHeartbeats 650000 in
/-- Compose the existing comparisons in the homotopy category of diagrams
on the original product of bounded stages and coefficients. -/
private def coefficientBaseIso :
    functorHomotopyObj (evaluatedBoundedMappingFamily J (X := X)) ≅
      functorHomotopyObj (literalBoundedMappingFamily J hX) :=
  let E := boundedSourceTransportViaPrintedPairing J X
  let N := chartSourceChange J hX
  let P := pairedCompletedComparison J hX
  let L := pairedKanEndpointComparison J hX
  letI := (natTransHom_isIso_iff E).2 (boundedSourceTransportViaPrintedPairing_isIso_actual J X)
  letI := (natTransHom_isIso_iff N).2 (chartSourceChange_isIso J hX)
  letI := liftMappingHomotopy_isIso E
  letI := liftMappingHomotopy_isIso N
  letI := pairedCompletedComparison_isIso J hX I hIcof hIw dI
  letI := pairedKanEndpointComparison_isIso J hX
  asIso (natTransHom (liftMappingHomotopy E)) ≪≫
    asIso (natTransHom (liftMappingHomotopy N)) ≪≫
    (asIso (natTransHom P)).symm ≪≫ asIso (natTransHom L)

/-- A single coherent edge with those same endpoint diagrams. -/
private def coefficientBaseComparison :
    SSet.Homotopy (evaluatedBoundedMappingFamily J (X := X)) (literalBoundedMappingFamily J hX) :=
  (exists_natTransHom_eq (coefficientBaseIso J hX I hIcof hIw dI).hom).choose

private theorem coefficientBaseComparison_class :
    natTransHom (coefficientBaseComparison J hX I hIcof hIw dI) =
      (coefficientBaseIso J hX I hIcof hIw dI).hom :=
  (exists_natTransHom_eq _).choose_spec

end

end HigherToposTheory.HoyoisTestSpaceNaturality

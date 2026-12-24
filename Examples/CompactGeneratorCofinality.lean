module

import all Examples.CompactGeneratorSlices
import HigherToposTheory.Chapter5.CompactGeneratorCofinality
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter2.StrongInitiality

/-!
The original nonidentity arrow of the walking arrow gives a concrete comma
over a generator arrow. Its strict factorization comparison retains the
actual stage and the original source of the arrow.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.FunctorAccessibility
open LeanFormalizations.Quasicategories
  (isFinal_stdSimplexOne_one)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace CompactGeneratorSlicesExamples

noncomputable section

private theorem walkingArrow_source :
    generatorArrowSource sourceObjects lastVertex.{u} slicePoint =
      (SSet.const left : P.{u} ⟶ I) := by
  change (slicePoint.{u} ≫ pullback.fst _ _) ≫ simplicialOvercategoryProjection lastVertex = _
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  change (_ ≫ pullback.snd _ _) ≫ inclusion.{u} = _
  rw [show slicePoint.{u} ≫ pullback.snd _ _ = generatorPoint.{u} from
    joinCommaOfCone_source _ _ _ _ _ _]
  exact SSet.const_comp _ _

private theorem walkingArrow_initial :
    LeanFormalizations.Quasicategories.IsInitial I.{u} left := by
  let e := SSet.stdSimplex.opIso.{u} ⦋1⦌
  have h := LeanFormalizations.Quasicategories.IsFinal.map_iso
    isFinal_stdSimplexOne_one e.symm
  change LeanFormalizations.Quasicategories.IsFinal I.{u}.op (SSet.opObjEquiv.symm left)
  convert h using 1
  apply SSet.opObjEquiv.injective
  apply SSet.stdSimplex.ext
  intro j
  rfl

private abbrev actualComma :=
  presentationArrowComma sourceObjects lastVertex.{u} generatorPoint walkingArrow
    walkingArrow_base walkingArrow_tip slicePoint

/-- The comma of the original nonidentity arrow over its presentation
is weakly contractible. The proof uses the actual initial source and the
geometric comparison on the two original total spaces. -/
theorem walkingArrow_comma_weaklyContractible : IsWeaklyContractible actualComma.{u} := by
  let : P.{u}.KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  apply isWeaklyContractible_presentationArrowComma_of_geometric
  let p := simplicialUndercategoryProjection (generatorArrowSource sourceObjects lastVertex.{u} slicePoint)
  let q := pullback.snd p walkingArrow
  let k : P.{u} ⟶ simplicialRightCone P.{u} := simplicialRightConeDiagram.app P.{u}
  have hp : trivialKanFibrations p := by
    change trivialKanFibrations (simplicialUndercategoryProjection
      (generatorArrowSource sourceObjects lastVertex.{u} slicePoint))
    rw [walkingArrow_source]
    exact (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection _).1 walkingArrow_initial
  have hq : trivialKanFibrations q := trivialKanFibrations.pullback_snd p walkingArrow hp
  have hqk : trivialKanFibrations (pullback.snd q k) := trivialKanFibrations.pullback_snd q k hq
  have h₀ : IsWeaklyContractible (pullback q k) :=
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hqk)).2
        (isWeaklyContractible_stdSimplex ⦋0⦌)
  have h₁ : IsWeaklyContractible (pullback p walkingArrow) :=
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hq)).2
        (isWeaklyContractible_simplicialRightCone _)
  exact simplicialGeometricWeakEquivalences_of_isWeaklyContractible (pullback.fst q k) h₀ h₁

/-- The concrete comparison lands over the original stage of the walking-arrow cone. -/
theorem walkingArrow_comma_stage :
    (presentationArrowCommaIsoStageFactors sourceObjects lastVertex.{u} generatorPoint walkingArrow
      walkingArrow_base walkingArrow_tip slicePoint).hom ≫ pullback.snd _ _ =
      (pullback.fst _ _ : actualComma.{u} ⟶ P) :=
  presentationArrowCommaIsoStageFactors_stage _ _ _ _ _ _ _

end

end CompactGeneratorSlicesExamples

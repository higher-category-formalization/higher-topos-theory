module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.PointwiseKanExtensionProduct
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.UndercategoryRelativeTrivialFibration

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms)
open scoped Simplicial

namespace HigherToposTheory.PointwiseKanExtension.ProductExamples

noncomputable section

private abbrev Edge := (Δ[1] : SSet.{2})
private abbrev Total := Edge ⊗ SSet.coherentIso
private abbrev left : Edge _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev right : Edge _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private def initialOnly : ObjectProperty Edge.HomotopyCategory :=
  fun x ↦ x = SSet.HomotopyCategory.mk left

private theorem left_mem : left ∈ (fullSubcategory Edge initialOnly).obj (op ⦋0⦌) :=
  (mem_fullSubcategory_obj_zero initialOnly _).2 rfl

private theorem right_notMem : right ∉ (fullSubcategory Edge initialOnly).obj (op ⦋0⦌) := by
  intro h
  have he : SSet.HomotopyCategory.mk right = SSet.HomotopyCategory.mk left :=
    (mem_fullSubcategory_obj_zero initialOnly _).1 h
  have hne : (1 : Fin 2) ≠ 0 := by decide
  exact hne (stdSimplex.obj₀Equiv.symm.injective
    (SSet.HomotopyCategory.objEquiv.symm.injective he))

private abbrev projection : Total ⟶ Edge := fst _ _
private abbrev label : Edge ⟶ SSet.coherentIso := SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge

private def diagram : Edge ⊗ Edge ⟶ Total := lift (snd _ _) (fst _ _ ≫ label)

private theorem projection_lifts : (monomorphisms SSet.{2}).rlp projection :=
  SSet.coherentIso.rlp_cylinder_fst Edge

private instance : InnerFibration projection :=
  ⟨fun _ _ k hk ↦ projection_lifts k (innerHornInclusions_le_monomorphisms k hk)⟩

private instance : Total.Quasicategory := SSet.quasicategory_of_innerFibration projection

private theorem projection_colimit {K : SSet.{2}} (c : simplicialJoin K Δ[0] ⟶ Total) :
    IsRelativeColimitDiagram projection c := by
  let : Mono (simplicialJoinInl K (Δ[0] : SSet.{2})) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion _
  exact (isRelativeColimitDiagram_iff_rlp _ _).2
    (rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms _ _ _ projection_lifts)

private abbrev globalProperty := productFullProperty initialOnly Edge

private abbrev globalKan : Prop :=
  IsPointwiseRelativeLeftKanExtension globalProperty ((fullSubcategory _ globalProperty).ι ≫ diagram)
    projection (diagram ≫ projection) diagram

private abbrev fiberKan (t : Edge _⦋0⦌) : Prop :=
  IsPointwiseRelativeLeftKanExtension initialOnly
    ((fullSubcategory Edge initialOnly).ι ≫ (parameterFiber t Edge ≫ diagram)) projection
    ((parameterFiber t Edge ≫ diagram) ≫ projection) (parameterFiber t Edge ≫ diagram)

-- A proper full subcategory of the first walking arrow, with the second
-- walking arrow as the independent parameter. The base is the full parameter
-- arrow and each specialized apex lies over its actual parameter vertex.
example :
    globalKan ∧ (∀ t, fiberKan t) ∧ diagram ≫ projection = snd Edge Edge ∧
      left ∈ (fullSubcategory Edge initialOnly).obj (op ⦋0⦌) ∧
      right ∉ (fullSubcategory Edge initialOnly).obj (op ⦋0⦌) ∧
      (∀ t : Edge _⦋0⦌, simplicialJoinInr (commaLink initialOnly right) Δ[0] ≫
        inducedCommaCone initialOnly (parameterFiber t Edge ≫ diagram) right ≫ projection =
          SSet.const t) := by
  have hiff := isPointwiseRelativeLeftKanExtension_product_iff initialOnly projection diagram
  have hfiber : ∀ t, fiberKan t := fun _ ↦ ⟨rfl, rfl, fun _ ↦ projection_colimit _⟩
  have hglobal : globalKan := hiff.2 hfiber
  refine ⟨hglobal, hiff.1 hglobal, lift_fst _ _, left_mem, right_notMem, fun t ↦ ?_⟩
  change simplicialJoinInr _ _ ≫
    (linkEvaluation (fullSubcategory Edge initialOnly).ι (SSet.yonedaEquiv.symm right) ≫
      parameterFiber t Edge ≫ diagram) ≫ projection = SSet.const t
  have hbase : parameterFiber t Edge ≫ diagram ≫ projection = SSet.const t := by
    simp only [diagram, projection, lift_fst, parameterFiber, lift_snd]
  simp only [Category.assoc, hbase, SSet.comp_const]

end

end HigherToposTheory.PointwiseKanExtension.ProductExamples

module

public import HigherToposTheory.Chapter7.BoundedHypercoverAugmentation
public import HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
import all HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
public import HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction

/-!
# Fixed-test readback of the hypercover mapping cospan

The fixed-test squares compare the intrinsic localization unit and named augmentation
with the strict coefficient and augmentation on the original bounded split index.
See Hoyois, *Higher Galois Theory*, Proposition 5.1 and (5.2).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HypercoverIndex LocalModelStructure
open HoyoisLocalizedComparison SliceClassification StrictHypercoverMapping

universe u
local notation "Sheaves" J => SSet.Subcomplex.toSSet (SiteSheaves.sheavesOnSite (nerveTopology J))
local notation "Hypersheaves" J => SSet.Subcomplex.toSSet (hypercompletion (Sheaves J))

noncomputable section

attribute [local instance] kanQuillenModelCategory

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

/-- Insert a single Kan test in the product carrying the intrinsic comparison. -/
abbrev testSlice (K : KanCat.{u}) : BoundedMappingIndex J X ⟶ BoundedMappingIndex J X ⊗ spaces.{u} :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (spaces.ofKan K))

/-- The opposite of the original bounded split inclusion used in the strict mapping diagram. -/
abbrev boundedInclusionOp : BoundedMappingIndex J X ⟶ comparisonIndex J X :=
  SSet.opFunctor.map (smallInclusion (ObjectClass.split J X))

variable (a : presheaves (nerve C) ⟶ (Sheaves J)) (L : (Sheaves J) ⟶ (Hypersheaves J))
  (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
  (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)

/-- The named localization unit at the fixed test, on the entire bounded split index. -/
@[expose] def intrinsicCoefficientAt (K : KanCat.{u}) :
    SSet.Homotopy (testSlice J X K ≫ smallIntrinsicSource J X)
      (testSlice J X K ≫ smallIntrinsicLocalized J X a L) :=
  homotopyPrecomp (testSlice J X K)
    (simplicialHomotopyOfCylinder (smallIntrinsicCoefficientCylinder J X a L ha hL)
      (smallIntrinsicCoefficientCylinder_source J X a L ha hL)
      (smallIntrinsicCoefficientCylinder_target J X a L ha hL))

variable (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (dM : letI := M; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))

/-- The original strict coefficient homotopy restricted to the bounded split index. -/
abbrev originalCoefficientAt (K : KanCat.{u}) :=
  homotopyPrecomp (boundedInclusionOp J X) (coefficientHomotopy M dM K)

/-- The original strict augmentation homotopy on that same bounded index and coefficient. -/
abbrev originalAugmentationAt (K : KanCat.{u}) :=
  homotopyPrecomp (boundedInclusionOp J X) (augmentationHomotopy M dM K)

/-- The intrinsic localization unit and the strict replacement unit agree as arrows of the
whole bounded diagram through these fixed endpoint isomorphisms. -/
structure FixedCoefficientReadback (K : KanCat.{u}) where
  sourceIso :
    functorHomotopyObj (testSlice J X K ≫ smallIntrinsicSource J X) ≅
      functorHomotopyObj (boundedInclusionOp J X ≫ strictDiagram K)
  targetIso :
    functorHomotopyObj (testSlice J X K ≫ smallIntrinsicLocalized J X a L) ≅
      functorHomotopyObj (boundedInclusionOp J X ≫ localDiagram M dM K)
  unit_comm :
    natTransHom (intrinsicCoefficientAt J X a L ha hL K) ≫ targetIso.hom =
      sourceIso.hom ≫ natTransHom (originalCoefficientAt J X M dM K)

variable (hX : IsTerminal X) (haLex : IsLeftExact a) (hLLex : IsLeftExact L)

/-- The actual strict augmentation and the named augmentation agree at the same fixed
target as the coefficient square. -/
structure FixedCospanReadback
    (H : BoundedAugmentationTransport J hX a L ha hL haLex hLLex) (K : KanCat.{u})
    extends FixedCoefficientReadback J X a L ha hL M dM K where
  augmentationSourceIso :
    functorHomotopyObj (testSlice J X K ≫ boundedAugmentationSource J hX a L ha hL haLex hLLex) ≅
      functorHomotopyObj (boundedInclusionOp J X ≫ SSet.const (value M dM (X := X) K))
  augmentation_comm :
    natTransHom (homotopyPrecomp (testSlice J X K) H) ≫ targetIso.hom =
      augmentationSourceIso.hom ≫ natTransHom (originalAugmentationAt J X M dM K)

variable
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)

/-- The two augmentation equivalences determine the source isomorphism for the given
coefficient readback. The comparison keeps its entire coefficient package. -/
@[expose] def fixedCospanReadbackOfAugmentation
    (H : BoundedAugmentationTransport J hX a L ha hL haLex hLLex)
    (hH : ∀ k, IsIso (homMk (homEdge H k)))
    (K : KanCat.{u}) (B : FixedCoefficientReadback J X a L ha hL M dM K) :
    FixedCospanReadback J X a L ha hL M dM hX haLex hLLex H K := by
  let A := homotopyPrecomp (testSlice J X K) H
  let S := augmentationHomotopy (J := J) (X := X) M dM K
  let T := originalAugmentationAt J X M dM K
  let : IsIso (natTransHom A) := by
    apply isIso_homMk_of_homEdge A
    intro v
    rw [homEdge_homotopyPrecomp]
    exact hH _
  let : IsIso (natTransHom T) := by
    apply isIso_homMk_of_homEdge T
    intro v
    change IsIso (homMk (homEdge (homotopyPrecomp (boundedInclusionOp J X) S) v))
    rw [homEdge_homotopyPrecomp]
    let i := (boundedInclusionOp J X).app (op ⦋0⦌) v
    have hi := (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff S.h).1
      (localAugmentationComparison_isEquivalence M dM hMcof hMw K) i
    apply isIso_homMk_of_edge_eq (Edge.mk' (cylinderEdge S.h i))
    · apply SSet.yonedaEquiv.symm.injective
      rw [homEdge_yoneda, Edge.mk'_edge, cylinderEdge, Equiv.symm_apply_apply]
    · exact hi
  refine ⟨B, asIso (natTransHom A) ≪≫ B.targetIso ≪≫ (asIso (natTransHom T)).symm, ?_⟩
  change natTransHom A ≫ B.targetIso.hom =
    (natTransHom A ≫ B.targetIso.hom ≫ inv (natTransHom T)) ≫ natTransHom T
  simp

/-- The Book's named augmentation extends any fixed coefficient readback on the same
bounded index and with the same target isomorphism. -/
@[expose] def boundedAugmentationFixedCospanReadback
    (K : KanCat.{u}) (B : FixedCoefficientReadback J X a L ha hL M dM K) :
    FixedCospanReadback J X a L ha hL M dM hX haLex hLLex
      (boundedAugmentationTransport J hX a L ha hL haLex hLLex) K :=
  fixedCospanReadbackOfAugmentation J X a L ha hL M dM hX haLex hLLex hMcof hMw
    (boundedAugmentationTransport J hX a L ha hL haLex hLLex)
    (boundedAugmentationTransport_isIso J hX a L ha hL haLex hLLex) K B

end
end HigherToposTheory.HoyoisTestSpaceNaturality

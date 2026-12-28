module

import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismStage
import all HigherToposTheory.Chapter7.HypercoverSplitMateRawStage
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint

/-! Choose the raw comparison cylinders from one common original
tetrahedron and identify the exact path at a raw coefficient map. -/

open CategoryTheory Opposite SSet MonoidalCategory
open SSet.HomotopyCategory (homMk)
open HomotopicalAlgebra MorphismProperty LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison LocalModelStructure HypercoverIndex HoyoisDegreeZero

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

private abbrev L := SSet.uliftFunctor.{u + 1, u}

private theorem homEdge_simplex_of_precomposed_cylinder {U V W : SSet.{u}}
    {f g : V ⟶ W} {f' g' : U ⟶ W} (c : U ⟶ V)
    (H : SSet.Homotopy f g) (H' : SSet.Homotopy f' g')
    (h : H'.h = (c ▷ Δ[1]) ≫ H.h) (x : U _⦋0⦌) :
    (SliceClassification.homEdge H' x).edge =
      (SliceClassification.homEdge H (c.app (op ⦋0⦌) x)).edge := by
  rw [← SliceClassification.homEdge_homotopyPrecomp c H x]
  apply SSet.yonedaEquiv.symm.injective
  rw [SliceClassification.homEdge_yoneda, SliceClassification.homEdge_yoneda, h]
  rfl

private structure PrismRawCylinder {U V W : SSet.{u}} (c : U ⟶ V)
    (f g : V ⟶ W) (f' g' : U ⟶ W) where
  raw : SSet.Homotopy f' g'
  completed : SSet.Homotopy f g
  cylinder : raw.h = (c ▷ Δ[1]) ≫ completed.h

private abbrev OriginalPrismStageInverseClass
    {w x y z : spaces.{u + 1} _⦋0⦌}
    {l : Edge w x} {m : Edge x y} {A : Edge y z} {d : Edge x z} {C : Edge w z}
    (mate : Edge.CompStruct m A d) (unit : Edge.CompStruct l d C)
    (H : SSet.Homotopy ((spacesHom l).hom ≫ (spacesHom m).hom ≫ (spacesHom A).hom) (spacesHom C).hom) :
    Prop :=
  ∀ p : (spaces.vertexEquiv w).obj _⦋0⦌,
    homMk (SliceClassification.homEdge H p) ≫
      homMk (SliceClassification.homEdge (specifiedTriangleHomotopy unit) p) ≫
      homMk (SliceClassification.homEdge (specifiedTriangleHomotopy mate)
        ((spacesHom l).hom.app (op ⦋0⦌) p)) = 𝟙 _

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {M : ModelCategory (Cᵒᵖ ⥤ SSet.{u})}
  {dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _)}
  {K : KanCat.{u}}
  {hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u}}
  {hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J}
  (a : Index (ObjectClass.split J X))

private abbrev m := splitMate (J := J) (X := X) M hMcof hMw dM K
private abbrev stage := splitMateVerdierStage M hMcof hMw dM K a
private abbrev faces := (splitMatePrism (J := J) (X := X) M hMcof hMw dM K).stage a

private abbrev OriginalPrismRawComparison :=
  let R := stage (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) a
  PrismRawCylinder (rawToStage (largeStrictDiagram_stage K a))
    ((spacesHom (originalComponentLeg K a)).hom ≫ (spacesHom (m (J := J) (X := X) (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw))).hom ≫
      (spacesHom (originalStageAugmentation M dM K a)).hom)
    (spacesHom (originalStageCoefficient M dM K a)).hom
    (R.sourceLeg ≫ (spacesHom (m (J := J) (X := X) (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw))).hom ≫ R.augmentation)
    (L.map (simplicialPresheafMappingPostcomp a.obj.left (coefficientUnit M dM K.obj)) ≫ R.localChart)

private theorem exists_originalPrismRawComparison :
    ∃ F : OriginalPrismRawComparison (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) a,
      OriginalPrismStageInverseClass (faces (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) a).mateAugmentation
        (faces (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) a).unitDiagonal F.completed := by
  let f := faces (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) a
  obtain ⟨H, H', hc, hi⟩ := exists_splitMateRawStageHomotopy M hMcof hMw dM K a
    f.mateAugmentation f.unitDiagonal
  exact ⟨⟨H, H', hc⟩, hi⟩

private theorem originalPrismRawComparison_point (F : OriginalPrismRawComparison (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) a)
    (v : a.obj.left ⟶ constantCoefficient K.obj) :
    (SliceClassification.homEdge F.raw
      (ULift.up (simplicialPresheafMappingVertexEquiv _ _ v))).edge =
      (SliceClassification.homEdge F.completed (originalComparisonStagePoint K a v)).edge :=
  homEdge_simplex_of_precomposed_cylinder (rawToStage (largeStrictDiagram_stage K a))
    F.completed F.raw F.cylinder _

end

end HigherToposTheory.HoyoisEquivalenceRecognition

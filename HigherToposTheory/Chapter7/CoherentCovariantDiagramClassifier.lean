module

public import HigherToposTheory.Chapter5.CompactLeftFibrationLimits
public import HigherToposTheory.Chapter2.CovariantModelCategory
public import HigherToposTheory.Chapter7.CompactArrowCommaDegrees
public import HigherToposTheory.Chapter7.ParameterizedPresheafDiagonalRelativeCores
import HigherToposTheory.Chapter2.ContravariantModelStructure
import HigherToposTheory.Chapter1.HomotopyLimitRestriction
import all HigherToposTheory.Chapter5.CompactLeftFibrationLimits

/-! # Coherent classification of diagrams of left fibrations

The covariant injective replacement and its relative nerve give one classifying family
over the base and index nerve. This applies to the actual relative cores of the pointed
presheaf diagonal over the complete site and parameter.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CategoryTheory.MorphismProperty Opposite SSet
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

universe v u

namespace HigherToposTheory

noncomputable section

/-- A strict diagram of left fibrations has one coherent classifying map over the product
of its base and its index nerve. The classifier restricts along each index vertex to the
original diagram value up to covariant equivalence. -/
theorem exists_coherentCovariantDiagramClassifier {C : SSet.{v}}
    {D : Type v} [SmallCategory D] (F : D ⥤ Over C) (hF : ∀ d, leftFibrations (F.obj d).hom) :
    let U := SSet.uliftFunctor.{v + 1, v}
    ∃ (G : D ⥤ Over C) (η : F ⟶ G),
      (∀ d, covariantHEquivalences C (η.app d)) ∧
      let p := relativeNerveOverProjection G
      let Q := smallLeftFibrationDiagram p
      leftFibrations p ∧
      LeftFibrationCovariantZigzag (Over.mk (U.map p))
        (Over.mk (pullback.snd pointedSpacesProjection Q)) ∧
      ∀ d, LeftFibrationCovariantZigzag (Over.mk (U.map (F.obj d).hom))
        (Over.mk (pullback.snd pointedSpacesProjection
          (U.map (lift (𝟙 C) (SSet.const (nerveEquiv.symm d))) ≫ Q))) := by
  intro U
  obtain ⟨M, _, hLP, hCof, hW, _, hGen, L, hL, hTriv⟩ := exists_covariantModelCategory C
  let : ModelCategory (Over C) := M
  let : IsLocallyPresentable.{v} (Over C) := hLP
  let : IsSmall.{v} L := hL
  have hBoundary : (covariantBoundaryGenerators C).rlp = trivialFibrations (Over C) := by
    rw [← rlp_weakSaturation, ← hGen, cofibrations_rlp]
  have hAcyclic : L.rlp = fibrations (Over C) := by
    rw [← rlp_weakSaturation, ← hTriv, trivialCofibrations_rlp]
  obtain ⟨G⟩ := exists_injectiveFibrantReplacement hBoundary hAcyclic F
  have hG := (isCovariantInjectivelyFibrant_iff hCof hW G.diagram).2 G.fibrant
  let α := G.diagram.leftUnitor.hom
  have hRepl : ∀ d, covariantHEquivalences C (G.hom.app d) := fun d ↦ hW ▸ G.weakEquivalence d
  have hp := leftFibrations_relativeNerveOverProjection α hG
  refine ⟨G.diagram, G.hom, hRepl, hp, smallLeftFibration_classification _ hp, ?_⟩
  intro d
  exact Relation.EqvGen.trans _ _ _
    (uliftZigzag_of_covariantComparison (G.hom.app d) (hF d)
      (leftFibrations_of_isCovariantInjectivelyFibrant hG d) (hRepl d))
    (relativeNerveClassifiedCone_classifies_value α hG d)

/-- The actual relative cores, taken in standard simplex degrees and viewed as left
fibrations over the opposite base. -/
@[expose]
def relativeDiagramDegreeCoresOverOpposite {Q B : SSet.{v}} {q : Q ⟶ B}
    (hq : IsCartesianFibration q) : (AsSmall.{v} SimplexCategory)ᵒᵖ ⥤ Over B.op :=
  (AsSmall.down (C := SimplexCategory)).op ⋙ stdSimplex.op ⋙ relativeDiagramCores hq ⋙ overOpFunctor B

/-- One coherent spaces diagram classifies the actual relative degree cores over the
opposite base. Its restrictions compare to each original relative core, over that same base. -/
theorem exists_coherentCovariantClassifier_relativeDiagramDegreeCores
    {Q B : SSet.{v}} {q : Q ⟶ B} (hq : IsCartesianFibration q) :
    let D := (AsSmall.{v} SimplexCategory)ᵒᵖ
    let F := relativeDiagramDegreeCoresOverOpposite hq
    let U := SSet.uliftFunctor.{v + 1, v}
    ∃ Q' : U.obj (B.op ⊗ nerve D) ⟶ spaces.{v},
      ∀ d : D, LeftFibrationCovariantZigzag (Over.mk (U.map (F.obj d).hom))
        (Over.mk (pullback.snd pointedSpacesProjection
          (U.map (lift (𝟙 B.op) (SSet.const (nerveEquiv.symm d))) ≫ Q'))) := by
  intro D F U
  have hF (d : D) : leftFibrations (F.obj d).hom := by
    change leftFibrations (opFunctor.map
      (relativeDiagramCoreBase q (stdSimplex.obj (AsSmall.down.obj d.unop))))
    exact (rightFibrations_iff_op_leftFibrations _).1 ((isRightFibration_iff_rightFibrations _).1
      (isRightFibration_relativeDiagramCoreBase hq _))
  obtain ⟨G, η, _, _, _, h⟩ := exists_coherentCovariantDiagramClassifier F hF
  exact ⟨smallLeftFibrationDiagram (relativeNerveOverProjection G), h⟩

/-- The actual pointed total of presheaf restriction has one ambient classifying diagram
over the full site, presheaf parameter and simplex shape. Its degree restrictions are
the literal relative cores of that same pointed total. -/
theorem exists_coherentCovariantClassifier_parameterizedPresheafDiagonal
    {S J X : SSet.{u + 1}} (q : J ⟶ S) (hq : IsCocartesianFibration q)
    (R : X ⟶ functorSimplicialSet S spaces.{u}) :
    let D := (AsSmall.{u + 1} SimplexCategory)ᵒᵖ
    let b := uncurry R
    let Q := q ▷ X
    let hQ := isCocartesianFibration_parameterizedPresheafIndex q hq X
    let hp := isCartesianFibration_pointedPresheafDiagonalRelativeProjection Q b hQ
    let F := relativeDiagramDegreeCoresOverOpposite hp
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    ∃ g : U.obj ((S ⊗ X).op.op ⊗ nerve D) ⟶ spaces.{u + 1},
      ∀ d : D, LeftFibrationCovariantZigzag (Over.mk (U.map (F.obj d).hom))
        (Over.mk (pullback.snd pointedSpacesProjection
          (U.map (lift (𝟙 ((S ⊗ X).op.op)) (SSet.const (nerveEquiv.symm d))) ≫ g))) :=
  exists_coherentCovariantClassifier_relativeDiagramDegreeCores
    (isCartesianFibration_pointedPresheafDiagonalRelativeProjection (q ▷ X) (uncurry R)
      (isCocartesianFibration_parameterizedPresheafIndex q hq X))

end
end HigherToposTheory

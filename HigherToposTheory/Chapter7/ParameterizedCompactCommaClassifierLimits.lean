module

public import HigherToposTheory.Chapter7.ParameterizedCompactCommaArrowClassifier
public import HigherToposTheory.Chapter7.RelativeDiagramCoreFinalVertexCone
public import HigherToposTheory.Chapter5.ChosenSmallRelativeNerveClassifyingLimits

/-! The small coherent classifier of the actual pointed compact-comma arrow
takes every original final-vertex square to a limit cone. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- One original-universe coherent classifier simultaneously represents all original
parameterized degree-core values and sends each actual final-vertex square to a
limit cone over the whole product site. -/
theorem exists_smallCoherentCovariantClassifier_parameterizedPresheafDiagonalArrow_limits
    {S J X : SSet.{u + 1}} [S.Quasicategory] [X.Quasicategory]
    {χ : S ⟶ catInfinity.{u}} {q : J ⟶ S}
    (hq : ClassifiesLargeCocartesianFibration q χ) (R : X ⟶ functorSimplicialSet S spaces.{u}) :
    let B := (S ⊗ X).op
    let D := (AsSmall.{u + 1} SimplexCategory)ᵒᵖ × Fin 2
    let Q := q ▷ X
    let b := uncurry R
    let p := pullback.snd pointedSpacesProjection (Q ≫ b)
    let g := opFunctor.map p
    let hQ := isCocartesianFibration_parameterizedPresheafIndex q hq.1 X
    let hT := isCartesianFibration_pointedPresheafDiagonalRelativeProjection Q b hQ
    ∃ hg : IsRightFibration g,
      let F := relativeDiagramDegreeCoresRightFibrationArrow
        ((isRightFibration_iff_rightFibrations _).1 hg) hQ hT
      let U := SSet.uliftFunctor.{u + 2, u + 1}
      ∃ c : B.op ⊗ nerve D ⟶ spaces.{u},
        (∃ (G : D ⥤ Over B.op) (η : F ⟶ G), (∀ d, covariantHEquivalences B.op (η.app d)) ∧
          leftFibrations (relativeNerveOverProjection G) ∧
          LeftFibrationCovariantZigzag (Over.mk (U.map (relativeNerveOverProjection G)))
            (Over.mk (pullback.snd pointedSpacesProjection (U.map c ≫ spacesValueUniverseLift.{u})))) ∧
        (∀ d, let c' := lift (𝟙 B.op) (SSet.const (nerveEquiv.symm d)) ≫ c
              LeftFibrationCovariantZigzag (F.obj d) (Over.mk (pullback.snd pointedSpacesProjection c'))) ∧
        ∀ n, IsLimitDiagram (chosenSmallRelativeNerveClassifyingCone
          ((B.op ◁ nerveMap (finalVertexSquareIndex n)) ≫ c)) := by
  intro B D Q b p g hQ hT
  obtain ⟨hg, c, ⟨G, η, hη, hG, hc⟩, hd⟩ :=
    exists_smallCoherentCovariantClassifier_parameterizedPresheafDiagonalArrow hq R
  refine ⟨hg, c, ⟨G, η, hη, hG, hc⟩, hd, fun n ↦ ?_⟩
  let hg' := (isRightFibration_iff_rightFibrations _).1 hg
  exact isLimitDiagram_chosenSmallRelativeNerveClassifyingCone_of_reindex η hη
    (finalVertexSquareIndex n) (isCovariantHomotopyLimit_finalVertexSquareIndex hg' hQ hT n).1 hG c hc

end HigherToposTheory

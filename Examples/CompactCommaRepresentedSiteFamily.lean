module

import HigherToposTheory.Chapter7.CompactCommaRepresentedSiteFamily
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import HigherToposTheory.Chapter2.HomotopicMorphisms

/-! The moving compact comma on the canonical walking-arrow site supplies
the same coefficient and actual right-adjoint family when fed its original
degree representatives and their site comparisons. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let A := (Δ[1] : SSet.{0})
    let Y := printedPresheaves A
    let S := ((SSet.uliftFunctor.{1, 0}).obj A).op
    let K := (simplexCategoryNerve.{1}).op
    let D := (AsSmall.{1} SimplexCategory)ᵒᵖ
    let f := printedYonedaVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : A _⦋0⦌)
    let i := printedYonedaEmbedding A ≫ 𝟙 Y
    ∀ hY : IsInfinityTopos.{0, 1} Y,
    let P (d : D) := (relativeDiagramDegreeCoresOverOpposite
      (isCartesianFibration_compactArrowPointCommaBase hY f)).obj d
    ∃ (χ : S ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S)
      (hq : ClassifiesLargeCocartesianFibration q χ),
      (∀ d, HasPrintedYonedaRepresentative (P d)) →
      (∀ d, LeftFibrationCovariantZigzag ((relativeDiagramDegreeCoresOverOpposite hq.2.1).obj d)
        ((Over.pullback ((opFunctorCompOpFunctorIso.app S).hom ≫ opFunctor.map i)).obj (P d))) →
      ∃ (c₀ : S.op.op ⊗ nerve D ⟶ spaces.{0}) (I : K ⟶ Y),
        AreHomotopic (I ≫ 𝟙 Y) (compactCommaPresheafClassifierDiagram c₀) ∧
        let I' := InternalLeftFibration.imageDiagram (𝟙 Y) ((functorSimplicialSetVertexEquiv K Y).symm I)
        ∃ (c : (S ⊗ Y).op.op ⊗ nerve (D × Fin 2) ⟶ spaces.{0})
          (d : Y ⟶ (InternalLeftFibration.overSimplicialObject I' : SSet.{1})),
          AreHomotopic (d ≫ (InternalLeftFibration.overSimplicialObject I').ι ≫ overcategoryArrow (SSet.const I'))
            (curry (parameterizedCompactCommaPresheafDiagramArrow c)) := by
  intro A Y S K D f i hY P
  let : A.Quasicategory := quasicategory_stdSimplex 1
  let : Y.Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨χ, J, q, -, hq, -⟩ := exists_compactArrowPointComma_oppositeSiteIndex hY f i
  refine ⟨χ, J, q, hq, fun hRep hSite ↦ ?_⟩
  have hId : AreHomotopic (𝟙 Y ≫ 𝟙 Y) (𝟙 Y) := by
    rw [Category.comp_id]
    exact AreHomotopic.refl _
  have hAdj : IsQuasicategoryLeftAdjoint (𝟙 Y) (𝟙 Y) :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id hId hId
  have hR : SimplicialMap.IsFullyFaithful (𝟙 Y) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences.of_isIso _))).1
  have hP (d : D) : leftFibrations (P d).hom :=
    (rightFibrations_iff_op_leftFibrations _).1 ((isRightFibration_iff_rightFibrations _).1
      (isRightFibration_relativeDiagramCoreBase (isCartesianFibration_compactArrowPointCommaBase hY f) _))
  obtain ⟨c₀, I, hI, hg, c, hC, d, hd⟩ := exists_compactCommaRepresentedSiteFamily A hAdj hR hq P hP hRep hSite
  exact ⟨c₀, I, hI, c, d, hd⟩

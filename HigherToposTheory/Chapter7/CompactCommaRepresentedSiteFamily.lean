module

public import HigherToposTheory.Chapter7.CompactCommaSiteCoefficients
public import HigherToposTheory.Chapter7.ParameterizedCompactCommaUnpointedClassifier

/-! The represented original degree cores give a native coefficient object
and the original right-adjoint family in its literal presheaf image. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in
/-- The original degree representatives on the large base, together with their
comparison to the actual site degree cores, supply a single native coefficient
diagram and the actual right-adjoint family over its literal presheaf image. -/
theorem exists_compactCommaRepresentedSiteFamily
    (A : SSet.{u}) [A.Quasicategory] {Y : SSet.{u + 1}} [Y.Quasicategory]
    {L : printedPresheaves A ⟶ Y} {R : Y ⟶ printedPresheaves A}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    {J : SSet.{u + 1}} {q : J ⟶ ((SSet.uliftFunctor.{u + 1, u}).obj A).op}
    {χ : ((SSet.uliftFunctor.{u + 1, u}).obj A).op ⟶ catInfinity.{u}}
    (hq : ClassifiesLargeCocartesianFibration q χ)
    (P : (AsSmall.{u + 1} SimplexCategory)ᵒᵖ → Over Y.op)
    (hP : ∀ d, leftFibrations (P d).hom) (hRep : ∀ d, HasPrintedYonedaRepresentative (P d))
    (hSite : ∀ d,
      let S := ((SSet.uliftFunctor.{u + 1, u}).obj A).op
      let a := (opFunctorCompOpFunctorIso.app S).hom ≫ opFunctor.map (printedYonedaEmbedding A ≫ L)
      LeftFibrationCovariantZigzag ((relativeDiagramDegreeCoresOverOpposite hq.2.1).obj d)
        ((Over.pullback a).obj (P d))) :
    let S := ((SSet.uliftFunctor.{u + 1, u}).obj A).op
    let K := (simplexCategoryNerve.{u + 1}).op
    let D := (AsSmall.{u + 1} SimplexCategory)ᵒᵖ × Fin 2
    let Q := q ▷ Y
    let hQ := isCocartesianFibration_parameterizedPresheafIndex q hq.1 Y
    let hT := isCartesianFibration_pointedPresheafDiagonalRelativeProjection Q (uncurry R) hQ
    let g := opFunctor.map (pullback.snd pointedSpacesProjection (Q ≫ uncurry R))
    ∃ (c₀ : S.op.op ⊗ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ) ⟶ spaces.{u}) (I : K ⟶ Y),
      AreHomotopic (I ≫ R) (compactCommaPresheafClassifierDiagram c₀) ∧
      ∃ hg : IsRightFibration g,
        let G := relativeDiagramDegreeCoresRightFibrationArrow
          ((isRightFibration_iff_rightFibrations _).1 hg) hQ hT
        ∃ c : (S ⊗ Y).op.op ⊗ nerve D ⟶ spaces.{u},
          LeftFibrationCovariantZigzag (Over.mk (relativeNerveOverProjection G))
            (Over.mk (pullback.snd pointedSpacesProjection c)) ∧
          let I' := InternalLeftFibration.imageDiagram R ((functorSimplicialSetVertexEquiv K Y).symm I)
          ∃ d : Y ⟶ (InternalLeftFibration.overSimplicialObject I' : SSet.{u + 1}),
            AreHomotopic (d ≫ (InternalLeftFibration.overSimplicialObject I').ι ≫ overcategoryArrow (SSet.const I'))
              (curry (parameterizedCompactCommaPresheafDiagramArrow c)) := by
  intro S K D Q hQ hT g
  let : ((SSet.uliftFunctor.{u + 1, u}).obj A).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : S.Quasicategory := quasicategory_op
  obtain ⟨c₀, hc₀, hFixed⟩ := exists_fixedUnpointedClassifier_parameterizedPresheafDiagonalArrow hq
  have hx d := exists_canonicalPresheafSiteCoefficient_of_printedYonedaRepresentative
    A hAdj (P d) (hP d) (hRep d) ((relativeDiagramDegreeCoresOverOpposite hq.2.1).obj d) (hSite d)
  choose x hx using hx
  obtain ⟨I, hI⟩ := exists_compactCommaFixedCoefficientDiagram hq.1 R hR hc₀ x hx
  obtain ⟨hg, c, hC, -, hLim, hEnd⟩ := hFixed R
  obtain ⟨d, hd⟩ := exists_parameterizedCompactCommaInternalLeftFibrationFamily_at_image R I hI hEnd hLim
  exact ⟨c₀, I, hI, hg, c, hC, d, hd⟩

end HigherToposTheory

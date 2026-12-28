module

import HigherToposTheory.Chapter7.CompactCommaSiteCoefficients
import HigherToposTheory.Chapter2.HomotopicMorphisms

/-! The actual degree-zero core over the walking-arrow presheaf topos
has a small literal coefficient after pullback along its canonical site. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let A := (Δ[1] : SSet.{0})
    let Y := printedPresheaves A
    let S := ((SSet.uliftFunctor.{1, 0}).obj A).op
    let ε := opFunctorCompOpFunctorIso.app S
    let f := printedYonedaVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : A _⦋0⦌)
    ∀ hY : IsInfinityTopos.{0, 1} Y,
    let P := (compactArrowCommaDegrees hY f ⋙ overOpFunctor Y).obj (op ⦋0⦌)
    let a := ε.hom ≫ opFunctor.map (printedYonedaEmbedding A ≫ 𝟙 Y)
    HasPrintedYonedaRepresentative P →
    ∃ x : Y _⦋0⦌,
      LeftFibrationCovariantZigzag ((Over.pullback a).obj P)
        (Over.mk (pullback.snd pointedSpacesProjection
          (ε.hom ≫ functorSimplicialSetVertexEquiv S spaces.{0} x))) := by
  intro A Y S ε f hY P a hRep
  let : A.Quasicategory := quasicategory_stdSimplex 1
  let : Y.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hId : AreHomotopic (𝟙 Y ≫ 𝟙 Y) (𝟙 Y) := by
    rw [Category.comp_id]
    exact AreHomotopic.refl _
  have hAdj : IsQuasicategoryLeftAdjoint (𝟙 Y) (𝟙 Y) :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id hId hId
  let hq := isCartesianFibration_compactArrowPointCommaBase hY f
  have hP : leftFibrations P.hom :=
    (rightFibrations_iff_op_leftFibrations _).1 ((isRightFibration_iff_rightFibrations _).1
      (isRightFibration_relativeDiagramCoreBase hq Δ[0]))
  have h := exists_canonicalPresheafSiteCoefficient_of_printedYonedaRepresentative A hAdj P hP hRep
    ((Over.pullback a).obj P) (Relation.EqvGen.refl _)
  exact h

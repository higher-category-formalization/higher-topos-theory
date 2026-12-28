module

import all HigherToposTheory.Chapter7.ClassicalEtaleOriginalSourceCoefficientStage
import all HigherToposTheory.Chapter7.ClassicalEtaleLiftedConeHomotopy
import all HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone

/-! Evaluate the literal strict coefficient transformation on the original source cone. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open CartesianMonoidalCategory (fst snd)
open BraidedCategory
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisLocalizedComparison HoyoisDegreeZero HoyoisEquivalenceRecognition
open SliceClassification

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem spaceColimitConeHomotopy_base_h {T : SSet.{v+1}} [FunctorToTypes.Small.{v} T]
    {a b : T ⟶ spaces.{v}} (H : SSet.Homotopy a b) :
    (homotopyPrecomp (simplicialRightConeDiagram.app T)
      (homotopyPrecomp (spaceColimitCone T) (evaluationHomotopy (natTransEdge H)))).h = H.h := by
  let V := spaces.{v}
  let e := SSet.yonedaEquiv.symm (natTransEdge H).edge
  change (simplicialRightConeDiagram.app T ▷ _) ≫
    (spaceColimitCone T ▷ _) ≫ (β_ _ _).hom ≫ (e ▷ _) ≫ (ihom.ev _).app V = H.h
  rw [← Category.assoc (simplicialRightConeDiagram.app T ▷ _), ← comp_whiskerRight,
    spaceColimitCone_base, braiding_naturality_left_assoc, whisker_exchange_assoc,
    ← braiding_naturality_right_assoc]
  let B := transposeFamily (𝟙 ((ihom T).obj V))
  change T ◁ e ≫ (β_ T ((ihom T).obj V)).hom ≫
    (((ihom T).obj V) ◁ B) ≫ (ihom.ev ((ihom T).obj V)).app V = _
  rw [← uncurry_eq, show uncurry B = (β_ ((ihom T).obj V) T).hom ≫ (ihom.ev T).app V by
    exact (uncurry_curry _).trans (congrArg ((β_ ((ihom T).obj V) T).hom ≫ ·) (uncurry_id_eq_ev T V))]
  simp only [SymmetricCategory.symmetry_assoc]
  rw [← uncurry_eq]
  change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H.h))) = _
  rw [Equiv.symm_apply_apply, uncurry_curry]

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

private abbrev fullSourceCoefficientHomotopy {Y Z : KanCat.{u}} (f : Y ⟶ Z) :=
  liftMappingHomotopy (originalCoefficientHomotopy (J := J) (X := X) (constantCoefficientDiagram C f))

private abbrev sourceConeCoefficientHomotopy {Y Z : KanCat.{u}} (f : Y ⟶ Z) :=
  homotopyPrecomp (spaceColimitCone (largeComparisonIndex J X))
    (evaluationHomotopy (natTransEdge (fullSourceCoefficientHomotopy J X f)))

private abbrev boundedSourceConeCoefficientHomotopy {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    SSet.Homotopy (boundedSourceCone J X Y) (boundedSourceCone J X Z) :=
  homotopyPrecomp (simplicialRightConeFunctor.map (boundedSourceInclusion J X))
    (sourceConeCoefficientHomotopy J X f)

private theorem boundedSourceConeCoefficientHomotopy_base_h {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    (homotopyPrecomp (simplicialRightConeDiagram.app _)
      (boundedSourceConeCoefficientHomotopy J X f)).h =
      (liftMappingHomotopy (boundedOriginalCoefficient C J X (constantCoefficientDiagram C f))).h := by
  let i := boundedSourceInclusion J X
  let T := largeComparisonIndex J X
  let H := sourceConeCoefficientHomotopy J X f
  have h : simplicialRightConeDiagram.app _ ≫ simplicialRightConeFunctor.map i =
      i ≫ simplicialRightConeDiagram.app T := (simplicialRightConeDiagram.naturality i).symm
  change (simplicialRightConeDiagram.app _ ▷ _) ≫
      (simplicialRightConeFunctor.map i ▷ _) ≫ H.h = _
  rw [← Category.assoc, ← comp_whiskerRight, h, comp_whiskerRight, Category.assoc]
  change (i ▷ _) ≫ (homotopyPrecomp (simplicialRightConeDiagram.app T) H).h = _
  rw [spaceColimitConeHomotopy_base_h]
  exact liftMappingHomotopy_pre_h (boundedInclusionOp J X)
    (originalCoefficientHomotopy (constantCoefficientDiagram C f))

private theorem boundedSourceConeCoefficientHomotopy_base_class {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    let H : SSet.Homotopy (colimitConeDiagram (boundedSourceCone J X Y))
        (colimitConeDiagram (boundedSourceCone J X Z)) :=
      homotopyPrecomp (simplicialRightConeDiagram.app ((𝟭 SSet).obj
        (UL.obj (BoundedMappingIndex J X)))) (boundedSourceConeCoefficientHomotopy J X f)
    natTransHom H = chartedSourceCoefficient J (X := X) f := by
  dsimp only
  have h := natTransHom_transport (boundedSourceBase_slice J X Y) (boundedSourceBase_slice J X Z)
    (liftMappingHomotopy (boundedOriginalCoefficient C J X (constantCoefficientDiagram C f)))
    (homotopyPrecomp (simplicialRightConeDiagram.app ((𝟭 SSet).obj
      (UL.obj (BoundedMappingIndex J X)))) (boundedSourceConeCoefficientHomotopy J X f))
    (boundedSourceConeCoefficientHomotopy_base_h J X f).symm
  unfold chartedSourceCoefficient originalSourceBaseHom
  have h' := congrArg (fun m ↦ eqToHom (congrArg functorHomotopyObj
    (boundedSourceBase_slice J X Y).symm) ≫ m) h
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using h'.symm

end

end HigherToposTheory.HoyoisTestSpaceNaturality

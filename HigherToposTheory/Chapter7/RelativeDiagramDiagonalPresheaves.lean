module

public import HigherToposTheory.Chapter7.ParameterizedRelativeDiagramDiagonalReadback
public import HigherToposTheory.Chapter7.RelativeDiagramDiagonalRecognition
public import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
public import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter7.ToposSpaceTensoring
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-! The literal presheaf categories on the original index and on its fixed
relative-core diagonal are equivalent by restriction along diagonal evaluation. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.BisimplicialDiagonal LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Evaluation from the opposite relative-core diagonal to the original
cocartesian index. -/
abbrev relativeDiagramCoreDiagonalOpEvaluation {J S : SSet.{u}} {q : J ⟶ S}
    (hq : IsCocartesianFibration q) :
    (diagonal.obj (relativeDiagramCoreSimplicialDiagram hq)).op ⟶ J :=
  opFunctor.map (relativeDiagramCoreDiagonalEvaluation hq) ≫
    (opFunctorCompOpFunctorIso.app J).hom

/-- The actual opposite diagonal evaluation is a Joyal equivalence. -/
theorem categoricalEquivalences_relativeDiagramCoreDiagonalOpEvaluation
    {J S : SSet.{u}} {q : J ⟶ S} (hq : IsCocartesianFibration q) :
    categoricalEquivalences (relativeDiagramCoreDiagonalOpEvaluation hq) :=
  categoricalEquivalences.comp_mem _ _
    ((categoricalEquivalences_op_iff _).2
      (categoricalEquivalences_relativeDiagramCoreDiagonalEvaluation hq))
    (categoricalEquivalences.of_isIso _)

/-- Restriction sends a presheaf on the original index to its pullback along the
actual opposite diagonal evaluation. -/
abbrev relativeDiagramCoreDiagonalPresheafRestriction {J S : SSet.{u + 1}} {q : J ⟶ S}
    (hq : IsCocartesianFibration q) :
    functorSimplicialSet J spaces.{u} ⟶
      functorSimplicialSet (diagonal.obj (relativeDiagramCoreSimplicialDiagram hq)).op spaces.{u} :=
  (pre (relativeDiagramCoreDiagonalOpEvaluation hq)).app spaces.{u}

/-- Restriction is a categorical equivalence between the two literal presheaf
categories. -/
theorem categoricalEquivalences_relativeDiagramCoreDiagonalPresheafRestriction
    {J S : SSet.{u + 1}} {q : J ⟶ S} (hq : IsCocartesianFibration q) :
    categoricalEquivalences (relativeDiagramCoreDiagonalPresheafRestriction hq) :=
  ((SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_relativeDiagramCoreDiagonalOpEvaluation hq)).functorSimplicialSet_precomp
      spaces.{u}).categoricalEquivalences

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed pointed family over the fixed diagonal is classified by
restricting the original family on the cocartesian index along this equivalence. -/
theorem exists_parameterizedRelativeCoreDiagonal_pointedRestriction
    {J S X : SSet.{u + 1}} (q : J ⟶ S) (hq : IsCocartesianFibration q)
    (R : X ⟶ functorSimplicialSet S spaces.{u}) :
    let hQ := isCocartesianFibration_parameterizedPresheafIndex q hq X
    let P := diagonal.obj (relativeDiagramCoreSimplicialProducts
      (opFunctor.map (pullback.snd pointedSpacesProjection (uncurry R))) hQ)
    let D := diagonal.obj (relativeDiagramCoreSimplicialDiagram hq)
    ∃ (w : P.op ⟶ simplicialUndercategory (onePointSpaceVertex.{u})) (l : P.op ⟶ D.op ⊗ X),
      IsPullback w l pointedSpacesProjection
        (uncurry (R ≫ (pre q).app spaces.{u} ≫ relativeDiagramCoreDiagonalPresheafRestriction hq)) := by
  intro hQ P D
  obtain ⟨w, l, h⟩ := exists_parameterizedRelativeCoreDiagonal_pointedReadback q hq R
  refine ⟨w, l, ?_⟩
  change IsPullback w l pointedSpacesProjection
    (uncurry (R ≫ (pre q).app spaces.{u} ≫ (pre (relativeDiagramCoreDiagonalOpEvaluation hq)).app spaces.{u}))
  rw [← NatTrans.comp_app, ← pre_map]
  exact h

/-- Restriction to the fixed diagonal preserves and reflects the colimit property
of the specified cocone in the original presheaf category. -/
theorem isColimitDiagram_relativeDiagramCoreDiagonalPresheafRestriction_iff
    {J S K : SSet.{u + 1}} {q : J ⟶ S} (hq : IsCocartesianFibration q)
    (c : simplicialRightCone K ⟶ functorSimplicialSet J spaces.{u}) :
    IsColimitDiagram (c ≫ relativeDiagramCoreDiagonalPresheafRestriction hq) ↔
      IsColimitDiagram c := by
  let : (functorSimplicialSet J spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet (diagonal.obj (relativeDiagramCoreSimplicialDiagram hq)).op
      spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences_relativeDiagramCoreDiagonalPresheafRestriction hq) c

/-- Restriction to the fixed diagonal preserves and reflects the limit property
of the specified cone in the original presheaf category. -/
theorem isLimitDiagram_relativeDiagramCoreDiagonalPresheafRestriction_iff
    {J S K : SSet.{u + 1}} {q : J ⟶ S} (hq : IsCocartesianFibration q)
    (c : simplicialLeftCone K ⟶ functorSimplicialSet J spaces.{u}) :
    IsLimitDiagram (c ≫ relativeDiagramCoreDiagonalPresheafRestriction hq) ↔
      IsLimitDiagram c := by
  let : (functorSimplicialSet J spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet (diagonal.obj (relativeDiagramCoreSimplicialDiagram hq)).op
      spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact isLimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences_relativeDiagramCoreDiagonalPresheafRestriction hq) c

private theorem surjective_relativeDiagramCoreDiagonalOpEvaluation_vertices
    {J S : SSet.{u}} {q : J ⟶ S} (hq : IsCocartesianFibration q) :
    Function.Surjective ((relativeDiagramCoreDiagonalOpEvaluation hq).app (op ⦋0⦌)) :=
  (bijective_relativeDiagramCoreDiagonalEvaluation_vertices hq).2

set_option backward.isDefEq.respectTransparency false in
/-- The pointwise colimit tests on the fixed diagonal are precisely the tests on
all original vertices. This compares the tests for any shape. -/
theorem pointwise_isColimitDiagram_relativeDiagramCoreDiagonalPresheafRestriction_iff
    {J S K : SSet.{u + 1}} {q : J ⟶ S} (hq : IsCocartesianFibration q)
    (c : simplicialRightCone K ⟶ functorSimplicialSet J spaces.{u}) :
    (∀ z : (diagonal.obj (relativeDiagramCoreSimplicialDiagram hq)).op _⦋0⦌,
      IsColimitDiagram ((c ≫ relativeDiagramCoreDiagonalPresheafRestriction hq) ≫
        evalAtVertex z spaces.{u})) ↔
      ∀ j : J _⦋0⦌, IsColimitDiagram (c ≫ evalAtVertex j spaces.{u}) := by
  have hs := (surjective_relativeDiagramCoreDiagonalOpEvaluation_vertices hq).forall
    (p := fun j ↦ IsColimitDiagram (c ≫ evalAtVertex j spaces.{u}))
  rw [hs]
  refine forall_congr' fun z ↦ ?_
  change IsColimitDiagram ((c ≫ (pre (relativeDiagramCoreDiagonalOpEvaluation hq)).app
    spaces.{u}) ≫ evalAtVertex z spaces.{u}) ↔ _
  rw [Category.assoc, ToposSpaceTensoring.pre_comp_evalAtVertex]

set_option backward.isDefEq.respectTransparency false in
/-- The pointwise limit tests on the fixed diagonal are precisely the tests on
all original vertices. This compares the tests for any shape. -/
theorem pointwise_isLimitDiagram_relativeDiagramCoreDiagonalPresheafRestriction_iff
    {J S K : SSet.{u + 1}} {q : J ⟶ S} (hq : IsCocartesianFibration q)
    (c : simplicialLeftCone K ⟶ functorSimplicialSet J spaces.{u}) :
    (∀ z : (diagonal.obj (relativeDiagramCoreSimplicialDiagram hq)).op _⦋0⦌,
      IsLimitDiagram ((c ≫ relativeDiagramCoreDiagonalPresheafRestriction hq) ≫
        evalAtVertex z spaces.{u})) ↔
      ∀ j : J _⦋0⦌, IsLimitDiagram (c ≫ evalAtVertex j spaces.{u}) := by
  have hs := (surjective_relativeDiagramCoreDiagonalOpEvaluation_vertices hq).forall
    (p := fun j ↦ IsLimitDiagram (c ≫ evalAtVertex j spaces.{u}))
  rw [hs]
  refine forall_congr' fun z ↦ ?_
  change IsLimitDiagram ((c ≫ (pre (relativeDiagramCoreDiagonalOpEvaluation hq)).app
    spaces.{u}) ≫ evalAtVertex z spaces.{u}) ↔ _
  rw [Category.assoc, ToposSpaceTensoring.pre_comp_evalAtVertex]

end
end HigherToposTheory

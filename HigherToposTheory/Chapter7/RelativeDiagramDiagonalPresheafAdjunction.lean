module

public import HigherToposTheory.Chapter7.RelativeDiagramDiagonalPresheaves
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.LeftExactInfinityCategories

/-! Restricting presheaves along the actual relative-core diagonal evaluation
preserves the colimit adjunction over the original index. -/

public section

open CategoryTheory MonoidalCategory MonoidalClosed SSet
open HigherToposTheory.BisimplicialDiagonal
open HigherToposTheory.LeftExactInfinityCategories (isLeftExact_comp isLeftExact_of_categoricalEquivalences)

universe u

namespace HigherToposTheory

noncomputable section

private theorem pre_diagonal_comp {J S : SSet.{u + 1}} {q : J ⟶ S}
    (hq : IsCocartesianFibration q) :
    (pre q).app spaces.{u} ≫ relativeDiagramCoreDiagonalPresheafRestriction hq =
      (pre (relativeDiagramCoreDiagonalOpEvaluation hq ≫ q)).app spaces.{u} := by
  change (pre q).app spaces.{u} ≫ (pre (relativeDiagramCoreDiagonalOpEvaluation hq)).app spaces.{u} = _
  rw [← NatTrans.comp_app, ← pre_map]

set_option backward.isDefEq.respectTransparency false in
/-- Transport a chosen diagonal colimit left adjoint back to the original site
using literal precomposition along the actual evaluation. -/
theorem isQuasicategoryLeftAdjoint_pre_relativeDiagramCoreDiagonalEvaluation
    {J S : SSet.{u + 1}} {q : J ⟶ S} (hq : IsCocartesianFibration q) :
    let D := diagonal.obj (relativeDiagramCoreSimplicialDiagram hq)
    let e := relativeDiagramCoreDiagonalOpEvaluation hq
    let r := relativeDiagramCoreDiagonalPresheafRestriction hq
    ∀ {f : functorSimplicialSet D.op spaces.{u} ⟶ functorSimplicialSet S spaces.{u}},
      IsQuasicategoryLeftAdjoint f ((pre (e ≫ q)).app spaces.{u}) →
      IsQuasicategoryLeftAdjoint (r ≫ f) ((pre q).app spaces.{u}) := by
  intro D e r f h
  let : (functorSimplicialSet J spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet D.op spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet S spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine h.of_categoricalEquivalences (a := r) (b := 𝟙 _)
    (categoricalEquivalences_relativeDiagramCoreDiagonalPresheafRestriction hq)
    (categoricalEquivalences.of_isIso _) ?_ ?_
  · simpa only [Category.comp_id] using AreHomotopic.refl (r ≫ f)
  · have hr : (pre q).app spaces.{u} ≫ r = (pre (e ≫ q)).app spaces.{u} :=
      pre_diagonal_comp hq
    rw [Category.id_comp, hr]
    exact AreHomotopic.refl _

set_option backward.isDefEq.respectTransparency false in
/-- A fully faithful left exact realization into presheaves on the fixed diagonal
gives one into presheaves on the original index. Its comparison with the prescribed
family is the original literal precomposition. -/
theorem exists_relativeDiagramCoreDiagonal_realization_toOriginal
    {J S A X : SSet.{u + 1}} {q : J ⟶ S} (hq : IsCocartesianFibration q) :
    let D := diagonal.obj (relativeDiagramCoreSimplicialDiagram hq)
    let r := relativeDiagramCoreDiagonalPresheafRestriction hq
    ∀ (realize : A ⟶ functorSimplicialSet D.op spaces.{u}) (d : X ⟶ A)
      (R : X ⟶ functorSimplicialSet S spaces.{u}),
      SimplicialMap.IsFullyFaithful realize → IsLeftExact realize →
      AreHomotopic (d ≫ realize) (R ≫ (pre q).app spaces.{u} ≫ r) →
      ∃ i : A ⟶ functorSimplicialSet J spaces.{u},
        SimplicialMap.IsFullyFaithful i ∧ IsLeftExact i ∧
        AreHomotopic (i ≫ r) realize ∧
        AreHomotopic (d ≫ i) (R ≫ (pre q).app spaces.{u}) := by
  intro D r realize d R hrealize hlex hd
  let : (functorSimplicialSet J spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet D.op spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hr : categoricalEquivalences r :=
    categoricalEquivalences_relativeDiagramCoreDiagonalPresheafRestriction hq
  obtain ⟨t, hrt, htr⟩ := (categoricalEquivalences_iff_exists_inverse r).1 hr
  have ht : categoricalEquivalences t :=
    (categoricalEquivalences_iff_exists_inverse t).2 ⟨r, htr, hrt⟩
  have h₁ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 htr
  have h₂ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hrt
  refine ⟨realize ≫ t, hrealize.comp (categoricalEquivalences.fullyFaithful ht),
    isLeftExact_comp hlex (isLeftExact_of_categoricalEquivalences ht), ?_, ?_⟩
  · have hComp := h₁.comp_left realize
    rw [Category.comp_id] at hComp
    simpa only [Category.assoc] using hComp
  · let b : X ⟶ functorSimplicialSet J spaces.{u} := R ≫ (pre q).app spaces.{u}
    have hComp := h₂.comp_left b
    rw [Category.comp_id] at hComp
    have hComparison := (hd.comp_right t).trans (by simpa only [b, Category.assoc] using hComp)
    simpa only [Category.assoc] using hComparison

end
end HigherToposTheory

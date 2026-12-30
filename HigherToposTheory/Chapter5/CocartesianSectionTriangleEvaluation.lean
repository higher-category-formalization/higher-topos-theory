module

public import HigherToposTheory.Chapter5.CocartesianSectionPullback
import all HigherToposTheory.Chapter5.CocartesianSectionPullback
import all HigherToposTheory.Chapter3.MarkedTriangleRestrictions

/-!
# Endpoint evaluations of the marked triangle in HTT Lemma 5.4.7.15

[HTT Lemma 5.4.7.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=471) compares all
sections of a coCartesian fibration `p : M ⟶ Δ¹` with the homotopy pullback of the associated
functor and the source evaluation on arrows of the terminal fiber, through triangles whose first
edge is coCartesian. The long edge of such a triangle is the section. Its source is the source of
the first edge, and its target is the target of the second edge. These strict identities let the
comparison of `exists_cocartesianSectionTriangleComparison` be tracked through the two endpoint
evaluations of the sections.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section MarkedTriangles

set_option backward.isDefEq.respectTransparency false

variable {M : SSet.{u}} (p : M ⟶ Δ[1])

open MarkedSSet

private theorem sectionSpaceHomEquiv_eqToHom {X Y B K : SSet.{u}} (q : X ⟶ Y) {b b' : B ⟶ Y}
    (h : b = b') (f : K ⟶ sectionSpace q b) :
    (sectionSpaceHomEquiv q b' K (f ≫ eqToHom (congrArg (sectionSpace q) h))).val =
      (sectionSpaceHomEquiv q b K f).val := by
  subst h
  simp



/-- The long edge of a marked triangle starts where its coCartesian first edge starts. -/
theorem cocartesianSectionTriangleToSections_correspondenceEvaluation_zero
    (hp : IsCocartesianFibration p) :
    cocartesianSectionTriangleToSections p hp ≫ correspondenceEvaluation p 0 =
      cocartesianSectionTriangleToHorn p hp ≫ cocartesianSectionHornFirstEdge p hp ≫
        markedCocartesianSectionEvaluation p 0 := by
  apply fiber_arrow_eq_of_fst p
  have hL := normalizedFamily_restrict p hp longEdgeShape (Iso.refl _)
    (markedTriangleLongEdgeOver reverseTriangleBase) _ (Category.comp_id _).symm (𝟙 _)
  have hH := normalizedFamily_restrict p hp (Iso.refl _) (Iso.refl _)
    (markedTriangleInnerHornOver reverseTriangleBase) _ (Category.comp_id _).symm (𝟙 _)
  have hR := normalizedFamily_restrict p hp markedEdgeShape (Iso.refl _)
    hornRightOver _ (Category.comp_id _).symm
    (triangleRestrict p hp (markedTriangleInnerHornOver reverseTriangleBase))
  rw [Category.id_comp] at hL hH
  rw [Category.assoc, comp_correspondenceEvaluation_fst]
  rw [cocartesianSectionTriangleToHorn, cocartesianSectionHornFirstEdge, markedCocartesianSectionEvaluation]
  simp only [Category.assoc]
  rw [← Category.assoc (triangleRestrict p hp _) (triangleRestrict p hp hornRightOver),
    ← Category.assoc _ (normalizeCocartesianSections p hp).hom, normalizeCocartesianSections_probe,
    ← Category.assoc _ (cocartesianEdgeSections p (𝟙 _)).ι, comp_correspondenceEvaluation_fst,
    normalizedCocartesianProbe_cylinder]
  erw [hR, hH]
  rw [sectionsCylinder, cocartesianSectionTriangleToSections, normalizeAllSections, Iso.trans_hom,
    eqToIso.hom, ← Category.assoc (triangleRestrict p hp (markedTriangleLongEdgeOver reverseTriangleBase)),
    sectionSpaceHomEquiv_eqToHom p longEdgeShape_base, normalizedFlatSectionIso_probe, normalizedSectionProbe_family, SymmetricCategory.symmetry_assoc, hL]
  simp only [MarkedSSet.comp_hom, MarkedSSet.whiskerLeft_hom]
  dsimp only [cocartesianSectionTriangle]
  simp only [← Category.assoc, lift_whiskerLeft, Iso.refl_hom, MarkedSSet.id_hom, Category.id_comp]
  have hv : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      (longEdgeShape.hom.hom ≫
        (Over.Hom.left (opposeOver.map (markedTriangleLongEdgeOver reverseTriangleBase))).hom) =
      stdSimplex.δ (1 : Fin 2) ≫
        (markedEdgeShape.hom.hom ≫ (Over.Hom.left (opposeOver.map hornRightOver)).hom) ≫
        (Over.Hom.left (opposeOver.map (markedTriangleInnerHornOver reverseTriangleBase))).hom := by
    apply (cancel_mono (stdSimplex.opIso ⦋2⦌).hom).1
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i
    with_unfolding_all rfl
  have hc (K : SSet.{u}) : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from K ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
    (SSet.comp_const _ _).symm
  rw [← stdSimplex_δ_rev] at hc
  rw [hc, show Fin.rev (0 : Fin 2) = 1 from rfl]
  simp only [Category.assoc]
  erw [hv]
  simp only [Category.assoc]

/-- Evaluating an arrow family at the terminal endpoint restricts its actual cylinder. -/
private theorem targetFiberArrowTarget_probe {K : SSet.{u}}
    (f : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (correspondenceFiber p 1)) :
    f ≫ ((pre (stdSimplex.δ (0 : Fin 2))).app _ ≫ pointCotensorNatIso.hom.app _) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 K) ≫ uncurry f := by
  rw [← Category.assoc, pointCotensor_probe, uncurry_pre_app, ← Category.assoc]
  congr 1

/-- The long edge of a marked triangle ends where its second edge, an arrow in the terminal
fiber, ends. -/
theorem cocartesianSectionTriangleToSections_correspondenceEvaluation_one
    (hp : IsCocartesianFibration p) :
    cocartesianSectionTriangleToSections p hp ≫ correspondenceEvaluation p 1 =
      cocartesianSectionTriangleToHorn p hp ≫ cocartesianSectionHornSecondEdge p hp ≫
        ((pre (stdSimplex.δ (0 : Fin 2))).app _ ≫ pointCotensorNatIso.hom.app _) := by
  apply fiber_arrow_eq_of_fst p
  have hL := normalizedFamily_restrict p hp longEdgeShape (Iso.refl _)
    (markedTriangleLongEdgeOver reverseTriangleBase) _ (Category.comp_id _).symm (𝟙 _)
  have hH := normalizedFamily_restrict p hp (Iso.refl _) (Iso.refl _)
    (markedTriangleInnerHornOver reverseTriangleBase) _ (Category.comp_id _).symm (𝟙 _)
  have hS := normalizedFamily_restrict p hp shortEdgeShape (Iso.refl _)
    hornLeftOver _ (Category.comp_id _).symm
    (triangleRestrict p hp (markedTriangleInnerHornOver reverseTriangleBase))
  rw [Category.id_comp] at hL hH
  rw [Category.assoc, comp_correspondenceEvaluation_fst]
  rw [cocartesianSectionTriangleToHorn, cocartesianSectionHornSecondEdge]
  have key := congrArg (· ≫ pullback.fst _ _) (targetFiberArrowTarget_probe p
    ((triangleRestrict p hp (markedTriangleInnerHornOver reverseTriangleBase) ≫
      triangleRestrict p hp hornLeftOver) ≫ (normalizedFiberArrow p hp).hom))
  simp only [Category.assoc] at key ⊢
  dsimp only [cocartesianSectionTriangle] at key ⊢
  have hf := normalizedFiberArrow_probe p hp
    (triangleRestrict p hp (markedTriangleInnerHornOver reverseTriangleBase) ≫
      triangleRestrict p hp hornLeftOver)
  simp only [Category.assoc] at hf
  rw [key, hf]
  erw [hS, hH]
  rw [sectionsCylinder, cocartesianSectionTriangleToSections, normalizeAllSections, Iso.trans_hom,
    eqToIso.hom, ← Category.assoc (triangleRestrict p hp (markedTriangleLongEdgeOver reverseTriangleBase)),
    sectionSpaceHomEquiv_eqToHom p longEdgeShape_base, normalizedFlatSectionIso_probe,
    normalizedSectionProbe_family, SymmetricCategory.symmetry_assoc, hL]
  simp only [MarkedSSet.comp_hom, MarkedSSet.whiskerLeft_hom]
  simp only [← Category.assoc, lift_whiskerLeft, Iso.refl_hom, MarkedSSet.id_hom, Category.id_comp]
  simp only [lift_braiding_hom, lift_whiskerLeft, Category.assoc]
  have hv : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      (longEdgeShape.hom.hom ≫
        (Over.Hom.left (opposeOver.map (markedTriangleLongEdgeOver reverseTriangleBase))).hom) =
      stdSimplex.δ (0 : Fin 2) ≫
        (shortEdgeShape.hom.hom ≫ (Over.Hom.left (opposeOver.map hornLeftOver)).hom) ≫
        (Over.Hom.left (opposeOver.map (markedTriangleInnerHornOver reverseTriangleBase))).hom := by
    apply (cancel_mono (stdSimplex.opIso ⦋2⦌).hom).1
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i
    rfl
  have hc (K : SSet.{u}) : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : K ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from K ≫ stdSimplex.δ (0 : Fin 2) := by
    rw [show (0 : Fin 2) = Fin.rev 1 from rfl, stdSimplex_δ_rev]
    exact (SSet.comp_const _ _).symm
  rw [hc]
  simp only [Category.assoc]
  erw [hv]
  simp only [Category.assoc]

end MarkedTriangles

end

end HigherToposTheory

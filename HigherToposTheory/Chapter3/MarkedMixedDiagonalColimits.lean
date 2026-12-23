module

public import HigherToposTheory.Chapter3.MarkedMixedDiagonalFunctor
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import all HigherToposTheory.Chapter3.MarkedMixedDiagonalFunctor
import all HigherToposTheory.Chapter3.MarkedMixedDiagonalPushout
import all HigherToposTheory.Chapter3.MarkedMixedRealizationDiagonalNaturality

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

open MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev S := SimplicialObject SSet.{u}
private abbrev M := MarkedSSet.{u}
private abbrev sharpDiagonal : S.{u} ⥤ M.{u} := markedBarDiagonalFunctor ⋙ sharp

private def mixedDiagonalSpan : Arrow S.{u} ⥤ WalkingSpan ⥤ M.{u} where
  obj X := span (flatWeightedDiagonalToSharp X.left) (flatWeightedDiagonalMap X.hom)
  map {X Y} f := spanHomMk (flatWeightedDiagonalMap f.left) (sharpDiagonal.map f.left)
    (flatWeightedDiagonalMap f.right) (by
      apply MarkedSSet.hom_ext
      change 𝟙 _ ≫ markedBarDiagonalFunctor.map f.left = markedBarDiagonalFunctor.map f.left ≫ 𝟙 _
      simp only [Category.comp_id, Category.id_comp]) (by
      change flatWeightedDiagonalFunctor.map X.hom ≫ flatWeightedDiagonalFunctor.map f.right =
        flatWeightedDiagonalFunctor.map f.left ≫ flatWeightedDiagonalFunctor.map Y.hom
      rw [← flatWeightedDiagonalFunctor.map_comp, ← flatWeightedDiagonalFunctor.map_comp, f.w])
  map_id X := by
    apply NatTrans.ext
    funext j
    cases j with
    | none => exact flatWeightedDiagonalFunctor.map_id X.left
    | some j =>
      cases j with
      | left => exact sharpDiagonal.map_id X.left
      | right => exact flatWeightedDiagonalFunctor.map_id X.right
  map_comp f g := by
    apply NatTrans.ext
    funext j
    cases j with
    | none => exact flatWeightedDiagonalFunctor.map_comp f.left g.left
    | some j =>
      cases j with
      | left => exact sharpDiagonal.map_comp f.left g.left
      | right => exact flatWeightedDiagonalFunctor.map_comp f.right g.right

private def mixedDiagonalSpanColimitIso :
    mixedDiagonalSpan.{u} ⋙ colim ≅ mixedDiagonalMarkingFunctor :=
  NatIso.ofComponents (fun X ↦ (isPushout_mixedDiagonalMarking X.hom).isoPushout.symm) (by
    intro X Y f
    apply pushout.hom_ext
    · change pushout.inl _ _ ≫ colim.map (mixedDiagonalSpan.map f) ≫
          (isPushout_mixedDiagonalMarking Y.hom).isoPushout.inv =
        pushout.inl _ _ ≫ (isPushout_mixedDiagonalMarking X.hom).isoPushout.inv ≫
          mixedDiagonalMarkingFunctor.map f
      rw [← Category.assoc, colimit.ι_map, Category.assoc]
      change sharpDiagonal.map f.left ≫ pushout.inl _ _ ≫ (isPushout_mixedDiagonalMarking Y.hom).isoPushout.inv =
        pushout.inl _ _ ≫ (isPushout_mixedDiagonalMarking X.hom).isoPushout.inv ≫ mixedDiagonalMarkingFunctor.map f
      rw [
        (isPushout_mixedDiagonalMarking Y.hom).inl_isoPushout_inv,
        ← Category.assoc, (isPushout_mixedDiagonalMarking X.hom).inl_isoPushout_inv]
      apply MarkedSSet.hom_ext
      exact (markedBarDiagonalFunctor.map_comp _ _).symm.trans
        ((congrArg markedBarDiagonalFunctor.map f.w).trans (markedBarDiagonalFunctor.map_comp _ _))
    · change pushout.inr _ _ ≫ colim.map (mixedDiagonalSpan.map f) ≫
          (isPushout_mixedDiagonalMarking Y.hom).isoPushout.inv =
        pushout.inr _ _ ≫ (isPushout_mixedDiagonalMarking X.hom).isoPushout.inv ≫
          mixedDiagonalMarkingFunctor.map f
      rw [← Category.assoc, colimit.ι_map, Category.assoc]
      change flatWeightedDiagonalFunctor.map f.right ≫ pushout.inr _ _ ≫
          (isPushout_mixedDiagonalMarking Y.hom).isoPushout.inv =
        pushout.inr _ _ ≫ (isPushout_mixedDiagonalMarking X.hom).isoPushout.inv ≫ mixedDiagonalMarkingFunctor.map f
      rw [
        (isPushout_mixedDiagonalMarking Y.hom).inr_isoPushout_inv,
        ← Category.assoc, (isPushout_mixedDiagonalMarking X.hom).inr_isoPushout_inv]
      apply MarkedSSet.hom_ext
      change markedBarDiagonalFunctor.map f.right ≫ 𝟙 _ = 𝟙 _ ≫ markedBarDiagonalFunctor.map f.right
      simp only [Category.comp_id, Category.id_comp])

private def flatMixedDiagonalNatIso :
    mixedMarkedRealization (stdSimplex ⋙ flat) ≅ flatWeightedDiagonalFunctor :=
  NatIso.ofComponents mixedFlatRealizationDiagonalIso mixedFlatRealizationDiagonalIso_naturality

private def sharpMixedDiagonalNatIso :
    mixedMarkedRealization (stdSimplex ⋙ sharp) ≅ sharpDiagonal :=
  NatIso.ofComponents mixedSharpRealizationDiagonalIso mixedSharpRealizationDiagonalIso_naturality

/-- The exact pushout of the flat and core realization blocks preserves
ordinary pushouts of diagrams of core inclusions. -/
instance mixedDiagonalMarkingFunctor_preservesPushouts :
    PreservesColimitsOfShape WalkingSpan mixedDiagonalMarkingFunctor.{u} := by
  let : (mixedMarkedRealization (stdSimplex ⋙ flat)).IsLeftAdjoint :=
    (mixedMarkedRealizationAdjunction _).isLeftAdjoint
  let : (mixedMarkedRealization (stdSimplex ⋙ sharp)).IsLeftAdjoint :=
    (mixedMarkedRealizationAdjunction _).isLeftAdjoint
  let : PreservesColimitsOfShape WalkingSpan flatWeightedDiagonalFunctor.{u} :=
    preservesColimitsOfShape_of_natIso flatMixedDiagonalNatIso
  let : PreservesColimitsOfShape WalkingSpan sharpDiagonal.{u} :=
    preservesColimitsOfShape_of_natIso sharpMixedDiagonalNatIso
  let : PreservesColimitsOfShape WalkingSpan mixedDiagonalSpan.{u} := by
    apply preservesColimitsOfShape_of_evaluation
    intro j
    cases j with
    | none => exact inferInstanceAs (PreservesColimitsOfShape WalkingSpan (Arrow.leftFunc ⋙ flatWeightedDiagonalFunctor))
    | some j =>
      cases j with
      | left => exact inferInstanceAs (PreservesColimitsOfShape WalkingSpan (Arrow.leftFunc ⋙ sharpDiagonal))
      | right => exact inferInstanceAs (PreservesColimitsOfShape WalkingSpan (Arrow.rightFunc ⋙ flatWeightedDiagonalFunctor))
  exact preservesColimitsOfShape_of_natIso mixedDiagonalSpanColimitIso

end

end HigherToposTheory.MarkedSSet

module

import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrow

/-!
For `Z = (0 → 1)` and `E = (1 → 2)` in `N(Fin 3)`, the two edges of the twisted
index admit the lifts `0012` and `0122`. Gluing them gives a section of the
actual end. Its restrictions match at `0 → 2`, not at either identity tip.
-/

open CategoryTheory Limits SSet
open HigherToposTheory.WeakExponentialLimit LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev C : SSet.{0} := nerve (Fin 3)

private def f : (0 : Fin 3) ⟶ 1 := homOfLE (by decide)
private def g : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)

private def Z : (Δ[1] : SSet.{0}) ⟶ C := SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)
private def E : (Δ[1] : SSet.{0}) ⟶ C := SSet.yonedaEquiv.symm (ComposableArrows.mk₁ g)

private def leftEdge : (Δ[1] : SSet.{0}) ⟶ twistedArrow C :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₃ (𝟙 _) f g)

private def rightEdge : (Δ[1] : SSet.{0}) ⟶ twistedArrow C :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₃ f g (𝟙 _))

private def glued : twistedArrow (Δ[1] : SSet.{0}) ⟶ twistedArrow C :=
  isPushout_walkingArrowTw.desc leftEdge rightEdge (by
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl)

private theorem glued_source : glued ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z := by
  apply isPushout_walkingArrowTw.hom_ext
  · rw [← Category.assoc, glued, IsPushout.inl_desc, walkingArrowTwLeft_source_assoc]
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl
  · rw [← Category.assoc, glued, IsPushout.inr_desc, walkingArrowTwRight_source_assoc]
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl

private theorem glued_target :
    glued ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E := by
  apply isPushout_walkingArrowTw.hom_ext
  · rw [← Category.assoc, glued, IsPushout.inl_desc, walkingArrowTwLeft_target_assoc]
    apply SSet.yonedaEquiv.injective
    apply opObjEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl
  · rw [← Category.assoc, glued, IsPushout.inr_desc, walkingArrowTwRight_target_assoc]
    apply SSet.yonedaEquiv.injective
    apply opObjEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl

private def s : (Δ[0] : SSet.{0}) ⟶ comparisonEnd Z E :=
  mappingEndPoint glued glued_source glued_target

example : (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ Z)).obj 0 = 0 ∧
    (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ Z)).obj 0 = 1 ∧
    (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E)).obj 0 = 1 ∧
    (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ E)).obj 0 = 2 := ⟨rfl, rfl, rfl, rfl⟩

example : (s ≫ walkingArrowEndLeft Z E) ≫ walkingArrowLeftMiddle Z E =
    (s ≫ walkingArrowEndRight Z E) ≫ walkingArrowRightMiddle Z E := by
  rw [Category.assoc, Category.assoc, (isPullback_comparisonEnd_walkingArrow Z E).w]

example : ∀ t : (Δ[0] : SSet.{0}) ⟶ comparisonEnd Z E,
    t ≫ walkingArrowEndLeft Z E = s ≫ walkingArrowEndLeft Z E →
    t ≫ walkingArrowEndRight Z E = s ≫ walkingArrowEndRight Z E → t = s :=
  fun _ ↦ (isPullback_comparisonEnd_walkingArrow Z E).hom_ext

end

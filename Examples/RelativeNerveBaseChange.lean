module

import HigherToposTheory.Chapter3.RelativeNerveBaseChange

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open scoped Simplicial

namespace RelativeNerveBaseChangeExamples

noncomputable section

private abbrev Two := (SimplicialObject.const Type).obj Bool

private def family : Fin 3 ⥤ SSet.{0} := (Functor.const _).obj Two

private def flip : family ⟶ family :=
  (Functor.const _).map ((SimplicialObject.const Type).map (↾Bool.not : Bool ⟶ Bool))

private def skipMiddle : Fin 2 ⥤ Fin 3 :=
  ComposableArrows.mk₁ (homOfLE (show (0 : Fin 3) ≤ 2 from by decide))

private def edge : RelativeNerve.Simplex (skipMiddle ⋙ family) 1 where
  base := ComposableArrows.mk₁ (homOfLE (show (0 : Fin 2) ≤ 1 from by decide))
  value _ := SSet.const false
  compatible h := by
    change _ ≫ SSet.const false = SSet.const false ≫ 𝟙 Two
    rw [SSet.comp_const, Category.comp_id]

private def comparison := relativeNerveBaseChangeIso skipMiddle

private def fst := pullback.fst (relativeNerveProjection family) (nerveMap skipMiddle)

private def snd := pullback.snd (relativeNerveProjection family) (nerveMap skipMiddle)

example : SSet.yonedaEquiv (edge.value 1) = false := rfl

-- The pullback projection to the new base recovers the original edge 0 ⟶ 1.
example : (((comparison.hom.app family).left ≫ snd).app (op ⦋1⦌) edge).obj 1 = 1 := by
  unfold comparison snd
  rw [relativeNerveBaseChangeIso_hom_snd]
  rfl

-- Applying the Boolean flip in the pullback functor retains the reindexed edge
-- 0 ⟶ 2 and takes its last value from false to true.
private def transformedEdge : RelativeNerve.Simplex family 1 :=
  let pullbackMap := (relativeNerveFunctor ⋙ Over.pullback (nerveMap skipMiddle)).map flip
  (((comparison.hom.app family ≫ pullbackMap).left ≫ fst).app (op ⦋1⦌)) edge

example : transformedEdge.base.obj 1 = 2 ∧
    SSet.yonedaEquiv (transformedEdge.value 1) = true := by
  unfold transformedEdge
  dsimp only
  rw [← comparison.hom.naturality flip]
  change let f := (comparison.hom.app family).left
    let g := relativeNerveMap (Functor.whiskerLeft skipMiddle flip)
    (((g ≫ f) ≫ fst).app (op ⦋1⦌) edge).base.obj 1 = 2 ∧
      SSet.yonedaEquiv ((((g ≫ f) ≫ fst).app (op ⦋1⦌) edge).value 1) = true
  dsimp only
  unfold comparison fst
  erw [Category.assoc, relativeNerveBaseChangeIso_hom_fst]
  exact ⟨rfl, rfl⟩

end

end RelativeNerveBaseChangeExamples

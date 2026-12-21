module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

variable {C D K L A B : SSet.{u}}

set_option backward.isDefEq.respectTransparency false

/-- Evaluate the original functors over two independently specified legs of
a simplicial parameter. This only needs the left and right families on the
image of their respective legs. -/
def evaluationAlong (l : L ⟶ (FunLeft C D : SSet)) (r : K ⟶ (FunRight D C : SSet).op)
    (s : A ⟶ K.op) (t : A ⟶ L) : C ⊗ A ⟶ C :=
  lift ((C ◁ t) ≫ leftFamily l) (snd C A ≫ s) ≫ rightFamily r

theorem evaluationAlong_precomp (l : L ⟶ (FunLeft C D : SSet))
    (r : K ⟶ (FunRight D C : SSet).op) (s : A ⟶ K.op) (t : A ⟶ L) (j : B ⟶ A) :
    (C ◁ j) ≫ evaluationAlong l r s t = evaluationAlong l r (j ≫ s) (j ≫ t) := by
  unfold evaluationAlong
  rw [← Category.assoc, comp_lift, whiskerLeft_comp, Category.assoc, whiskerLeft_snd_assoc]

theorem evaluationAlong_restrict {K' L' : SSet.{u}} (l : L ⟶ (FunLeft C D : SSet))
    (r : K ⟶ (FunRight D C : SSet).op) (s : A ⟶ K'.op) (t : A ⟶ L')
    (i : L' ⟶ L) (j : K' ⟶ K) :
    evaluationAlong (i ≫ l) (j ≫ r) s t =
      evaluationAlong l r (s ≫ opFunctor.map j) (t ≫ i) := by
  unfold evaluationAlong
  rw [leftFamily_naturality, rightFamily_naturality, ← Category.assoc, lift_whiskerLeft,
    ← whiskerLeft_comp_assoc, Category.assoc]

theorem evaluationAlong_twisted (l : K ⟶ (FunLeft C D : SSet))
    (r : K ⟶ (FunRight D C : SSet).op) :
    evaluationAlong l r (src K) (tgt K) = composite l r := rfl

end HigherToposTheory.AdjointFunctorCategories

module

public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndColimits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Pullbacks

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {D : SmallSimplicialCategory.{u}}

local notation "C" => MarkedSimplicialPresheafDiagram D

/-- Sharp mapping out of a pushout of original marked diagrams yields
a pullback of the actual sharp mapping spaces. -/
theorem isPullback_markedSharpEndPrecomp {A B C' P : C} {f : A ⟶ B} {g : A ⟶ C'}
    {l : B ⟶ P} {r : C' ⟶ P} (sq : IsPushout f g l r) (Z : C) :
    IsPullback (markedSharpEndPrecomp l Z) (markedSharpEndPrecomp r Z)
      (markedSharpEndPrecomp f Z) (markedSharpEndPrecomp g Z) := by
  let T := markedSharpEndSourceFunctor Z
  let c := sq.cocone
  let w := walkingSpanOpEquiv.inverse
  let m := Cone.whisker w (T.mapCone (Cocone.op c))
  let α := (Functor.associator w (span f g).op T).symm ≪≫
    Functor.isoWhiskerRight (cospanOp f g).symm T ≪≫ cospanCompIso T f.op g.op
  let n : PullbackCone (T.map f.op) (T.map g.op) := (Cone.postcompose α.hom).obj m
  have h : IsLimit (T.mapCone (Cocone.op c)) := isLimit_markedSharpEndSourceFunctor_of_isColimit Z sq.isColimit
  have hm : IsLimit m := h.whiskerEquivalence walkingSpanOpEquiv.symm
  have hn : IsLimit n := (IsLimit.postcomposeHomEquiv α m).symm hm
  have hn₁ : n.fst = T.map l.op ≫ 𝟙 _ := by
    change T.map l.op ≫ ((𝟙 _ ≫ T.map (𝟙 (op B))) ≫ 𝟙 _) = _
    simp only [T.map_id, Category.id_comp]
  have hn₂ : n.snd = T.map r.op ≫ 𝟙 _ := by
    change T.map r.op ≫ ((𝟙 _ ≫ T.map (𝟙 (op C'))) ≫ 𝟙 _) = _
    simp only [T.map_id, Category.id_comp]
  have hs : T.map l.op ≫ T.map f.op = T.map r.op ≫ T.map g.op := by
    rw [← T.map_comp, ← T.map_comp, ← op_comp, ← op_comp, sq.w]
  let t := PullbackCone.mk (T.map l.op) (T.map r.op) hs
  have e : n ≅ t := PullbackCone.ext (Iso.refl _)
    (hn₁.trans ((Category.comp_id _).trans (Category.id_comp _).symm))
    (hn₂.trans ((Category.comp_id _).trans (Category.id_comp _).symm))
  exact IsPullback.of_isLimit (hn.ofIsoLimit e)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram

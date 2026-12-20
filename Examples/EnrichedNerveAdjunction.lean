module

import HigherToposTheory.Chapter1.DiscreteSimplicialCategory
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter5.EnrichedNerveAdjunction

/-! The constant bottom and constant top endofunctors of the walking arrow
give a nonidentity enriched adjunction and two nonidentity coherent nerve maps. -/

open CategoryTheory HigherToposTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

noncomputable section

private abbrev WalkingArrow := discreteSimplicialCategory (Cat.of (Fin 2))

private def constantArrow (i : Fin 2) : WalkingArrow ⟶ WalkingArrow :=
  discreteSimplicialMap (Cat.Hom.ofFunctor (@Monotone.functor (Fin 2) (Fin 2) _ _ (fun _ ↦ i) (fun _ _ _ ↦ le_rfl)))

private abbrev L := constantArrow 0
private abbrev R := constantArrow 1

private theorem locallyKan (x y : WalkingArrow) : (x ⟶[SSet.{0}] y).KanComplex :=
  kanComplex_const ((show Fin 2 from x) ⟶ (show Fin 2 from y))

private local instance homSubsingleton (x y : WalkingArrow) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((x ⟶[SSet.{0}] y).obj n) :=
  inferInstanceAs (Subsingleton ((show Fin 2 from x) ⟶ (show Fin 2 from y)))

set_option backward.isDefEq.respectTransparency false in
private def homTerminal (x y : WalkingArrow) (h : (show Fin 2 from x) ≤ (show Fin 2 from y)) :
    IsTerminal (x ⟶[SSet.{0}] y) :=
  IsTerminal.ofUniqueHom (fun _ ↦
    { app := fun _ ↦ ↾fun _ ↦ @homOfLE (Fin 2) _ _ _ h
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext
        exact fun _ ↦ Subsingleton.elim _ _ })
    (fun _ _ ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      exact fun _ ↦ Subsingleton.elim _ _)

set_option backward.isDefEq.respectTransparency false in
private def adj : SimplicialEnrichedAdjunction L R :=
  SimplicialEnrichedAdjunction.ofHomIso
    (fun c d ↦ (homTerminal c (R.obj d) (by exact Fin.le_last (show Fin 2 from c))).uniqueUpToIso
      (homTerminal (L.obj c) d (by exact Fin.zero_le (show Fin 2 from d))))
    (fun c c' d ↦ (homTerminal (L.obj c) d (by exact Fin.zero_le (show Fin 2 from d))).hom_ext _ _)
    (fun c d d' ↦ (homTerminal (L.obj c) d' (by exact Fin.zero_le (show Fin 2 from d'))).hom_ext _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem nerve_constant_moves (i j : Fin 2) (hij : i ≠ j) :
    simplicialNerveFunctor.map (constantArrow i) ≠ 𝟙 _ := by
  intro h
  let x := (coherentNerveVertexEquiv WalkingArrow).symm j
  have hv := congrArg (fun f ↦ coherentNerveVertexEquiv WalkingArrow (f.app (op ⦋0⦌) x)) h
  rw [coherentNerveVertexEquiv_naturality] at hv
  change i = coherentNerveVertexEquiv WalkingArrow x at hv
  exact hij (hv.trans ((coherentNerveVertexEquiv WalkingArrow).apply_symm_apply j))

example :
    IsQuasicategoryLeftAdjoint (simplicialNerveFunctor.map L) (simplicialNerveFunctor.map R) ∧
      simplicialNerveFunctor.map L ≠ 𝟙 _ ∧ simplicialNerveFunctor.map R ≠ 𝟙 _ :=
  ⟨isQuasicategoryLeftAdjoint_coherentNerve adj locallyKan locallyKan,
    nerve_constant_moves 0 1 Fin.zero_ne_one, nerve_constant_moves 1 0 (Ne.symm Fin.zero_ne_one)⟩

example :
    let M := (coherentNerveAdjunction adj locallyKan locallyKan).toIntervalCorrespondence
    IsIso M.source ∧ IsIso M.target ∧
      M.IsAssociatedLeft (simplicialNerveFunctor.map L) ∧
      M.IsAssociatedRight (simplicialNerveFunctor.map R) :=
  ⟨(inferInstance : IsIso (coherentCollageCorrespondence L).source),
    (inferInstance : IsIso (coherentCollageCorrespondence L).target),
    coherentCollage_isAssociatedLeft locallyKan locallyKan L,
    coherentCollage_isAssociatedRight adj locallyKan locallyKan⟩

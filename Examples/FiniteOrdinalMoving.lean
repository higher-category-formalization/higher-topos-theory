module

import HigherToposTheory.Chapter1.FiniteOrderedSimplicialDiagrams

/-! The sole-root client uses a moving ordinal operator and a moving target
map through the original representable comparison in carrier universe one. -/

open CategoryTheory HigherToposTheory Opposite
open scoped Simplicial

namespace HigherToposTheory.Examples.FiniteOrdinalMoving

private abbrev two : NonemptyFinLinOrd.{1} := finiteOrdinalFunctor.obj ⦋1⦌
private abbrev three : NonemptyFinLinOrd.{1} := finiteOrdinalFunctor.obj ⦋2⦌

private def shift : two ⟶ three :=
  NonemptyFinLinOrd.ofHom ⟨fun x ↦ ULift.up x.down.succ, fun _ _ h ↦ Nat.succ_le_succ h⟩

private noncomputable abbrev diagram :=
  yoneda ⋙ (finiteOrderedSimplicialDiagramEquivalence (Type 1)).functor

-- Actual inverse, map-bijectivity and direction controls.
private def shiftedVertices : Fin 2 →o three :=
  shift.hom.hom.comp ULift.orderIso.symm.toOrderEmbedding.toOrderHom

theorem moving_inverse (i : Fin 2) :
    let f : two ⟶ three :=
      (finiteOrderedSimplexYonedaIso.inv.app three).app (op ⦋1⦌)
        ((orderedSimplexEquiv (J := three) ⦋1⦌).symm shiftedVertices)
    (f (ULift.up i)).down.val = i.val + 1 := by
  rfl

theorem moving_full :
    ∃ f : ⦋1⦌ ⟶ ⦋2⦌, finiteOrdinalFunctor.{1}.map f = shift :=
  finiteOrdinalFunctor.{1}.map_surjective shift

theorem moving_faithful :
    finiteOrdinalFunctor.{1}.map (SimplexCategory.δ (0 : Fin 3)) ≠
      finiteOrdinalFunctor.{1}.map (SimplexCategory.δ (2 : Fin 3)) := by
  intro h
  have he := finiteOrdinalFunctor.{1}.map_injective h
  have hv := congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ ↦ f.toOrderHom (0 : Fin 2)) he
  exact (by decide : (1 : Fin 3) ≠ 0) hv

-- Naturality at the same actual map, in the separately raised universe.
theorem moving_hom_value (i : Fin 2) :
    (orderedSimplexEquiv (J := three) ⦋1⦌
      ((finiteOrderedSimplexYonedaIso.hom.app three).app (op ⦋1⦌)
        ((diagram.map shift).app (op ⦋1⦌) (𝟙 two))) i).down.val = i.val + 1 := by
  rfl

theorem moving_face_value :
    (orderedSimplexEquiv (J := three) ⦋0⦌
      ((finiteOrderedSimplexYonedaIso.hom.app three).app (op ⦋0⦌)
        ((diagram.obj three).map (SimplexCategory.δ (0 : Fin 2)).op
          ((diagram.map shift).app (op ⦋1⦌) (𝟙 two)))) 0).down.val = 2 := by
  rfl

end HigherToposTheory.Examples.FiniteOrdinalMoving

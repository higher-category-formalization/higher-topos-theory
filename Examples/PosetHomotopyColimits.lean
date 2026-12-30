module

import HigherToposTheory.Appendix.PosetHomotopyColimits
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.ComposableArrows.Basic

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory
open HigherToposTheory.PosetHomotopyColimits
open scoped Simplicial CategoryTheory.Prod

namespace PosetHomotopyColimitsExamples

private def walkingInclusion : Fin 2 ⥤ Fin 3 := Fin.castSuccFunctor 2
private theorem included_le_one (i : Fin 2) : walkingInclusion.obj i ≤ 1 := by
  fin_cases i <;> decide
private def atVertex (k : Fin 3) (hk : 1 ≤ k) : Cocone walkingInclusion where
  pt := k
  ι := { app := fun i ↦ homOfLE ((included_le_one i).trans hk)
         naturality := by intros; apply Subsingleton.elim }
private abbrev atOne : Cocone walkingInclusion := atVertex 1 (by decide)
private abbrev atTwo : Cocone walkingInclusion := atVertex 2 (by decide)
private def atOne_isColimit : IsColimit atOne where
  desc s := s.ι.app (1 : Fin 2)
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

-- The exact functor has moving base vertices; only the very same reindexed
-- cone with apex 1 is colimiting, not the one with apex 2.
example : walkingInclusion.obj (0 : Fin 2) ≠ walkingInclusion.obj (1 : Fin 2) := by
  decide
example : IsColimitDiagram (posetCone (nerveCoconeDiagram atOne)) ∧
    ¬ IsColimitDiagram (posetCone (nerveCoconeDiagram atTwo)) := by
  refine ⟨(posetCone_colimit_iff _).1
      ((isColimitDiagram_nerveCoconeDiagram_iff _).2 ⟨atOne_isColimit⟩), ?_⟩
  intro h
  obtain ⟨hc⟩ := (isColimitDiagram_nerveCoconeDiagram_iff _).1
    ((posetCone_colimit_iff _).2 h)
  have hle : (2 : Fin 3) ≤ 1 := leOfHom (hc.desc atOne)
  exact (by decide : ¬ (2 : Fin 3) ≤ 1) hle

example : simplicialJoinInl (nerve (cofinalPoset (nerve (Fin 2)))) Δ[0] ≫
    posetCone (nerveCoconeDiagram atOne) =
      nerveMap (index (Fin 2) ⋙ walkingInclusion) := by
  rw [posetCone_base, nerveCoconeDiagram_inl]
  change cofinalPosetToSSet (nerve (Fin 2)) ≫ nerveMap walkingInclusion =
    nerveMap (index (Fin 2)) ≫ nerveMap walkingInclusion
  rw [index_nerve]

example : simplicialJoinInr (nerve (cofinalPoset (nerve (Fin 2)))) Δ[0] ≫
    posetCone (nerveCoconeDiagram atOne) =
      SSet.yonedaEquiv.symm (nerveEquiv.symm (1 : Fin 3)) := by
  rw [posetCone_apex, nerveCoconeDiagram_inr]
  rfl
example : simplicialJoinInr (nerve (cofinalPoset (nerve (Fin 2)))) Δ[0] ≫
    posetCone (nerveCoconeDiagram atTwo) =
      SSet.yonedaEquiv.symm (nerveEquiv.symm (2 : Fin 3)) := by
  rw [posetCone_apex, nerveCoconeDiagram_inr]
  rfl

-- Original parallel-arrow control. Picking one arrow in the thin reflection
-- does not preserve the original colimit cocone.
namespace ParallelGuard
private def f : PUnit ⟶ Bool := TypeCat.ofHom (fun _ ↦ false)
private def g : PUnit ⟶ Bool := TypeCat.ofHom (fun _ ↦ true)
private def kill : Bool ⟶ PUnit := TypeCat.ofHom (fun _ ↦ PUnit.unit)
private def c : Cofork f g := Cofork.ofπ kill rfl
private def good : IsColimit c := Cofork.IsColimit.mk c
  (fun s => TypeCat.ofHom (fun _ => s.π false))
  (by intro s; ext b; cases b
      · rfl
      · exact ConcreteCategory.congr_hom s.condition PUnit.unit)
  (by intro s m hm; ext x; cases x; exact ConcreteCategory.congr_hom hm false)
private def incl : Fin 2 ⥤ WalkingParallelPair :=
  ComposableArrows.mk₁ WalkingParallelPairHom.left
example : Nonempty (IsColimit c) ∧ ¬ Nonempty (IsColimit (c.whisker incl)) := by
  refine ⟨⟨good⟩, ?_⟩
  rintro ⟨h⟩
  have ht : IsTerminal (⊤ : Fin 2) := isTerminalTop
  have e := h.isIso_ι_app_of_isTerminal (⊤ : Fin 2) ht
  change IsIso kill at e
  have eq : f = g := (cancel_mono kill).mp rfl
  have bad : false = true := ConcreteCategory.congr_hom eq PUnit.unit
  contradiction
end ParallelGuard
end PosetHomotopyColimitsExamples

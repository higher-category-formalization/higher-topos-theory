module

import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

open CategoryTheory Limits HigherToposTheory Opposite
open scoped Simplicial

noncomputable section

namespace OrdinaryCoherentBaseExamples

private abbrev a := WalkingParallelPair.zero
private abbrev b := WalkingParallelPair.one
private abbrev f : a ⟶ b := WalkingParallelPairHom.left
private abbrev g : a ⟶ b := WalkingParallelPairHom.right

-- The coherent nerve comparison preserves distinct arrows with the same endpoints.
example :
    (nerveToDiscreteSimplicialNerve WalkingParallelPair).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ≠
      (nerveToDiscreteSimplicialNerve WalkingParallelPair).app (op ⦋1⦌) (ComposableArrows.mk₁ g) := by
  let e := (discreteSimplicialNerveIso WalkingParallelPair).app (op ⦋1⦌)
  intro h
  rw [← discreteSimplicialNerveIso_hom] at h
  have hh := e.toEquiv.injective h
  have hm := Functor.congr_hom hh (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  change f = 𝟙 a ≫ g ≫ 𝟙 b at hm
  have hf : WalkingParallelPairHom.left = WalkingParallelPairHom.right :=
    hm.trans ((Category.id_comp _).trans (Category.comp_id _))
  cases hf

private abbrev Point := (SimplicialObject.const Type).obj PUnit
private abbrev Two := (SimplicialObject.const Type).obj Bool

private def pairs : WalkingParallelPair ⥤ SSet.{0} :=
  parallelPair (SSet.const false : Point ⟶ Two) (SSet.const true : Point ⟶ Two)

private theorem pairs_kan (x : WalkingParallelPair) : (pairs.obj x).KanComplex := by
  cases x
  · exact kanComplex_const _
  · exact kanComplex_const _

example : (strictKanDiagramNerve pairs pairs_kan).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm b)) =
    spaces.ofKan (KanCat.of Two) :=
  strictKanDiagramNerve_vertex pairs pairs_kan b

example :
    ((strictKanDiagram pairs pairs_kan).map f).hom.app (op ⦋0⦌) PUnit.unit = false ∧
      ((strictKanDiagram pairs pairs_kan).map g).hom.app (op ⦋0⦌) PUnit.unit = true :=
  ⟨rfl, rfl⟩

-- Restriction, including pullback to an indexing vertex, is given by reindexing
-- the original strict diagram.
example (x : WalkingParallelPair) :
    SSet.uliftFunctor.{1, 0}.map (nerveMap ((Functor.const (Fin 1)).obj x)) ≫
      strictKanDiagramNerve pairs pairs_kan =
        strictKanDiagramNerve ((Functor.const (Fin 1)).obj x ⋙ pairs) (fun _ ↦ pairs_kan x) :=
  strictKanDiagramNerve_restrict _ _ _

end OrdinaryCoherentBaseExamples

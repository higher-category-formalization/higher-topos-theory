module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.OppositeAbsolutePointKan
import all HigherToposTheory.Chapter7.LeftAdjointableSquares

/-!
# Uniqueness of left adjoints

Any two left adjoints of a functor of ∞-categories are homotopic, that is, equivalent as objects of
the functor ∞-category. This is dual to the statement for right adjoints in
`Chapter5/RightAdjointUniqueness.lean`, [HTT Remark
5.2.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=358).

* `areHomotopic_of_opFunctor_map`: functors with homotopic opposites are homotopic.
* `IsQuasicategoryLeftAdjoint.areHomotopic_leftAdjoint`: uniqueness of left adjoints.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem nonempty_iso_of_op {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    (i : HomotopyCategory.mk (opObjEquiv.symm x) ≅ HomotopyCategory.mk (opObjEquiv.symm y)) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨e, he⟩ : ∃ e : X.op.Edge (opObjEquiv.symm x) (opObjEquiv.symm y), homMk e = i.hom :=
    exists_edge_of_homotopyCategory_hom i.hom
  let e' : X.Edge y x := Edge.mk (opObjEquiv e.edge)
    (by simp [SSet.δ_opObjEquiv, e.tgt_eq]) (by simp [SSet.δ_opObjEquiv, e.src_eq])
  have h : opEdge e' = e := Edge.ext (Equiv.symm_apply_apply _ _)
  have h' : IsIso (homMk e') := (isIso_homMk_opEdge_iff e').1 (by
    rw [h, he]
    infer_instance)
  exact ⟨(@asIso _ _ _ _ (homMk e') h').symm⟩

/-- Functors of ∞-categories with homotopic opposites are homotopic. -/
theorem areHomotopic_of_opFunctor_map {C D : SSet.{u + 1}} [D.Quasicategory] {f f' : C ⟶ D}
    (h : AreHomotopic (opFunctor.map f) (opFunctor.map f')) : AreHomotopic f f' := by
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨i⟩ := (areHomotopic_iff_nonempty_iso _ _).1 h
  refine (areHomotopic_iff_nonempty_iso _ _).2 (nonempty_iso_of_op ?_)
  let k := (mapHomotopyCategory (functionSpaceOpIso C D).inv).mapIso i
  have hk (g : C ⟶ D) : (functionSpaceOpIso C D).inv.app (op ⦋0⦌)
      (functionSpaceVertexEquiv C.op D.op (opFunctor.map g)) =
        opObjEquiv.symm (functionSpaceVertexEquiv C D g) := by
    rw [← functionSpaceOpIso_vertex]
    exact ConcreteCategory.congr_hom ((functionSpaceOpIso C D).hom_inv_id_app (op ⦋0⦌)) _
  exact eqToIso (congrArg HomotopyCategory.mk (hk f).symm) ≪≫ k ≪≫
    eqToIso (congrArg HomotopyCategory.mk (hk f'))

/-- **Uniqueness of left adjoints.** Any two left adjoints of the same functor are homotopic, that
is, equivalent as objects of `Fun(C, D)`. -/
theorem IsQuasicategoryLeftAdjoint.areHomotopic_leftAdjoint {C D : SSet.{u + 1}} [C.Quasicategory]
    [D.Quasicategory] {f f' : C ⟶ D} {g : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g)
    (h' : IsQuasicategoryLeftAdjoint f' g) : AreHomotopic f f' := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : D.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  exact areHomotopic_of_opFunctor_map (h.op.areHomotopic_rightAdjoint h'.op)

end HigherToposTheory

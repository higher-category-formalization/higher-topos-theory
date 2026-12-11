module

public import HigherToposTheory.Chapter2.LeftFibrationEquivalences
public import HigherToposTheory.Chapter2.OneSidedFibrationDuality

/-!
# Equivalences and right fibrations

The duals of HTT Propositions 2.1.1.5 and 2.1.1.6
(April 9, 2017, printed p. 59, PDF p. 77) follow from the established
left-fibration results by reversing actual edges and both inverse triangles.
The prescribed target in the opposite is the prescribed source in the
original simplicial set.

Keima Akasaka's [companion right-fibration proof](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/RightFibrationEdgeInverses.lean)
gives a direct argument with right horns.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private def reverseEdge {X : SSet.{u}} {x y : X _⦋0⦌} (e : X.Edge x y) :
    X.op.Edge (opObjEquiv.symm y) (opObjEquiv.symm x) :=
  Edge.mk (opObjEquiv.symm e.edge)
    (by simp only [op_δ, Equiv.apply_symm_apply, show (1 : Fin 2).rev = 0 from rfl, e.tgt_eq])
    (by simp only [op_δ, Equiv.apply_symm_apply, show (0 : Fin 2).rev = 1 from rfl, e.src_eq])

private def restoreEdge {X : SSet.{u}} {x y : X.op _⦋0⦌} (e : X.op.Edge x y) :
    X.Edge (opObjEquiv y) (opObjEquiv x) :=
  Edge.mk (opObjEquiv e.edge)
    (by simp only [δ_opObjEquiv, show (1 : Fin 2).rev = 0 from rfl, e.tgt_eq])
    (by simp only [δ_opObjEquiv, show (0 : Fin 2).rev = 1 from rfl, e.src_eq])

private theorem reverseEdge_id {X : SSet.{u}} (x : X _⦋0⦌) :
    reverseEdge (Edge.id x) = Edge.id (opObjEquiv.symm x : X.op _⦋0⦌) := by
  apply Edge.ext
  simp only [reverseEdge, Edge.mk_edge, Edge.id_edge, op_σ, Equiv.apply_symm_apply,
    show (0 : Fin 1).rev = 0 from rfl]

private theorem restoreEdge_id {X : SSet.{u}} (x : X.op _⦋0⦌) :
    restoreEdge (Edge.id x) = Edge.id (opObjEquiv x : X _⦋0⦌) := by
  apply Edge.ext
  simp only [restoreEdge, Edge.mk_edge, Edge.id_edge, σ_opObjEquiv,
    show (0 : Fin 1).rev = 0 from rfl]

private def reverseTriangle {X : SSet.{u}} {x y z : X _⦋0⦌}
    {a : X.Edge x y} {b : X.Edge y z} {c : X.Edge x z} (s : Edge.CompStruct a b c) :
    Edge.CompStruct (reverseEdge b) (reverseEdge a) (reverseEdge c) :=
  Edge.CompStruct.mk (opObjEquiv.symm s.simplex)
    (by simp only [reverseEdge, Edge.mk_edge, op_δ, Equiv.apply_symm_apply,
      show (2 : Fin 3).rev = 0 from rfl, s.d₀])
    (by simp only [reverseEdge, Edge.mk_edge, op_δ, Equiv.apply_symm_apply,
      show (0 : Fin 3).rev = 2 from rfl, s.d₂])
    (by simp only [reverseEdge, Edge.mk_edge, op_δ, Equiv.apply_symm_apply,
      show (1 : Fin 3).rev = 1 from rfl, s.d₁])

private def restoreTriangle {X : SSet.{u}} {x y z : X.op _⦋0⦌}
    {a : X.op.Edge x y} {b : X.op.Edge y z} {c : X.op.Edge x z} (s : Edge.CompStruct a b c) :
    Edge.CompStruct (restoreEdge b) (restoreEdge a) (restoreEdge c) :=
  Edge.CompStruct.mk (opObjEquiv s.simplex)
    (by simp only [restoreEdge, Edge.mk_edge, δ_opObjEquiv, show (2 : Fin 3).rev = 0 from rfl, s.d₀])
    (by simp only [restoreEdge, Edge.mk_edge, δ_opObjEquiv, show (0 : Fin 3).rev = 2 from rfl, s.d₂])
    (by simp only [restoreEdge, Edge.mk_edge, δ_opObjEquiv, show (1 : Fin 3).rev = 1 from rfl, s.d₁])

private def reverseInverse {X : SSet.{u}} {x y : X _⦋0⦌} {e : X.Edge x y} (i : e.InvStruct) :
    (reverseEdge e).InvStruct :=
  ⟨reverseEdge i.inv, reverseEdge_id y ▸ reverseTriangle i.invHomId,
    reverseEdge_id x ▸ reverseTriangle i.homInvId⟩

private def restoreInverse {X : SSet.{u}} {x y : X.op _⦋0⦌} {e : X.op.Edge x y} (i : e.InvStruct) :
    (restoreEdge e).InvStruct :=
  ⟨restoreEdge i.inv, restoreEdge_id y ▸ restoreTriangle i.invHomId,
    restoreEdge_id x ▸ restoreTriangle i.homInvId⟩

open SSet.HomotopyCategory (homMk) in
/-- If the homotopy category is a groupoid, every edge of the simplicial opposite is an equivalence. -/
theorem isIso_homMk_of_opposite_of_homotopyGroupoid {X : SSet.{u}} [X.Quasicategory]
    [IsGroupoid X.HomotopyCategory] {x y : X.op _⦋0⦌} (e : X.op.Edge x y) : IsIso (homMk e) := by
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨i⟩ := (isIso_homMk_iff_nonempty_invStruct (restoreEdge e)).1 inferInstance
  exact (isIso_homMk_iff_nonempty_invStruct e).2
    ⟨(reverseInverse i).ofEq (Equiv.symm_apply_apply opObjEquiv e.edge)⟩

private theorem restore_reverseEdge {X : SSet.{u}} {x y : X _⦋0⦌} (e : X.Edge x y) :
    restoreEdge (reverseEdge e) = e := by
  apply Edge.ext
  exact Equiv.apply_symm_apply opObjEquiv e.edge

private theorem reverseEdge_map {X Y : SSet.{u}} {x y : X _⦋0⦌} (e : X.Edge x y) (p : X ⟶ Y) :
    (reverseEdge e).map (opFunctor.map p) = reverseEdge (e.map p) := by
  apply Edge.ext
  change (opFunctor.map p).app _ (opObjEquiv.symm e.edge) =
    opObjEquiv.symm (p.app _ e.edge)
  rw [opFunctor_map, Equiv.apply_symm_apply]

open SSet.HomotopyCategory (homMk) in
/-- Right fibrations of quasicategories reflect equivalences of edges. -/
theorem isIso_homMk_of_isRightFibration {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) (hp : IsRightFibration p) {x y : X _⦋0⦌} (e : X.Edge x y)
    (he : IsIso (homMk (e.map p))) : IsIso (homMk e) := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  have hi := (isIso_homMk_iff_nonempty_invStruct (e.map p)).1 he
  have heOp : IsIso (homMk ((reverseEdge e).map (opFunctor.map p))) := by
    rw [reverseEdge_map]
    exact (isIso_homMk_iff_nonempty_invStruct _).2 (hi.map reverseInverse)
  have he' := isIso_homMk_of_isLeftFibration (opFunctor.map p) (isLeftFibration_op_of_isRightFibration hp)
    (reverseEdge e) heOp
  obtain ⟨i⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 he'
  have h : Nonempty (restoreEdge (reverseEdge e)).InvStruct := ⟨restoreInverse i⟩
  rw [restore_reverseEdge] at h
  exact (isIso_homMk_iff_nonempty_invStruct e).2 h

open SSet.HomotopyCategory (homMk) in
/-- A base equivalence lifts through a right fibration to a prescribed source vertex.
The lift is an equivalence with the specified base edge after endpoint transport. -/
theorem exists_equivalence_lift_at_source_of_isRightFibration
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ Y) (hp : IsRightFibration p)
    {b : Y _⦋0⦌} {x : X _⦋0⦌} (f : Y.Edge (p.app (op ⦋0⦌) x) b)
    (hf : IsIso (homMk f)) :
    ∃ (x' : X _⦋0⦌) (g : X.Edge x x') (hb : p.app (op ⦋0⦌) x' = b),
      (g.map p).ofEq rfl hb = f ∧ IsIso (homMk g) := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  let fop : Y.op.Edge (opObjEquiv.symm b) ((opFunctor.map p).app _ (opObjEquiv.symm x)) := reverseEdge f
  have hOp : IsIso (homMk fop) := (isIso_homMk_iff_nonempty_invStruct _).2
    (((isIso_homMk_iff_nonempty_invStruct _).1 hf).map reverseInverse)
  obtain ⟨y', g, hy', hg, hIso⟩ :=
    exists_equivalence_lift_at_target_of_isLeftFibration (opFunctor.map p)
      (isLeftFibration_op_of_isRightFibration hp) fop hOp
  have hy : p.app (op ⦋0⦌) (opObjEquiv y') = b := by
    have he := congrArg opObjEquiv hy'
    simpa only [opFunctor_map, Equiv.apply_symm_apply] using he
  refine ⟨opObjEquiv y', restoreEdge g, hy, ?_, ?_⟩
  · apply Edge.ext
    change p.app _ (opObjEquiv g.edge) = f.edge
    have he := congrArg (fun e ↦ opObjEquiv (Edge.edge e)) hg
    change opObjEquiv ((opFunctor.map p).app _ g.edge) = opObjEquiv (opObjEquiv.symm f.edge) at he
    simpa only [opFunctor_map, Equiv.apply_symm_apply] using he
  · exact (isIso_homMk_iff_nonempty_invStruct _).2
      (((isIso_homMk_iff_nonempty_invStruct _).1 hIso).map restoreInverse)

end

end HigherToposTheory

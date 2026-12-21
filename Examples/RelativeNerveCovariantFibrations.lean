module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter3.RelativeNerveCovariantFibrations

/-!
A diagram on the walking arrow takes the point to one of two points.
Projection from its product with a discrete two-point space identifies
two distinct lifts of the same moving relative-nerve edge.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory HigherToposTheory.RelativeNerve
open CartesianMonoidalCategory MonoidalCategory HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private abbrev Point : SSet.{0} := (discreteKan PUnit).obj
private abbrev Two : SSet.{0} := (discreteKan Bool).obj
private abbrev G : Fin 2 ⥤ SSet.{0} :=
  ComposableArrows.mk₁ (SSet.const false : Point ⟶ Two)
private abbrev F : Fin 2 ⥤ SSet.{0} := G ⋙ (tensoringRight SSet.{0}).obj Two

private def forgettingSheet : F ⟶ G where
  app c := fst (G.obj c) Two
  naturality _ _ f := whiskerRight_fst (G.map f) Two

private theorem forgettingSheet_fibration (c : Fin 2) :
    Fibration (forgettingSheet.app c) := by
  let : ModelCategory SSet.{0} := kanQuillenModelCategory
  exact (fibration_iff _).2 (MorphismProperty.of_isPullback
    (IsPullback.of_is_product' (tensorProductIsBinaryProduct (G.obj c) Two) terminalIsTerminal).flip
    (mem_fibrations (terminal.from Two)))

private theorem G_kan (c : Fin 2) : (G.obj c).KanComplex := by
  fin_cases c
  · exact (discreteKan PUnit).property
  · exact (discreteKan Bool).property

private def baseArrow : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
private def baseEdge : ComposableArrows (Fin 2) 1 := ComposableArrows.mk₁ baseArrow

private def startVertex : (G.obj (baseEdge.obj 0)) _⦋0⦌ := PUnit.unit

private def targetEdge : Simplex G 1 where
  base := baseEdge
  value j :=
    SSet.const ((G.map (baseEdge.map (homOfLE (Fin.zero_le j)))).app (op ⦋0⦌) startVertex)
  compatible {i j} h := by
    rw [SSet.comp_const, SSet.const_comp, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      ← Functor.map_comp, ← Functor.map_comp]
    congr 2

private def withSheet (edge : Simplex G 1) (sheet : Bool) : Simplex F 1 where
  base := edge.base
  value j := lift (edge.value j) (SSet.const sheet)
  compatible {i j} h := by
    change _ ≫ lift (edge.value j) (SSet.const sheet) =
      lift (edge.value i) (SSet.const sheet) ≫
        (G.map (edge.base.map (homOfLE h)) ▷ Two)
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, lift_fst, whiskerRight_fst, lift_fst_assoc] using
        edge.compatible h
    · simp

private abbrev sourceEdge := withSheet targetEdge

private theorem sameEdge {e f : Simplex G 1} (h : e.base = f.base)
    (hv : ∀ j, HEq (e.value j) (f.value j)) : e = f := by
  cases e
  cases f
  cases h
  congr
  exact funext fun j ↦ eq_of_heq (hv j)

private theorem withSheet_maps_to_edge (edge : Simplex G 1) (sheet : Bool) :
    (relativeNerveMap forgettingSheet).app (op ⦋1⦌) (withSheet edge sheet) = edge := by
  apply sameEdge rfl
  intro j
  change HEq (lift (edge.value j) (SSet.const (Y := Two) sheet) ≫
    fst (G.obj (edge.base.obj j)) Two) (edge.value j)
  exact heq_of_eq (lift_fst _ _)

private theorem sourceEdges_distinct : sourceEdge false ≠ sourceEdge true := by
  intro h
  have hsheet := congrArg (fun e : Simplex F 1 ↦
    e.value (1 : Fin 2) ≫ snd (G.obj (e.base.obj 1)) Two) h
  have hs : (SSet.const false : Δ[1] ⟶ Two) = SSet.const true := by
    change lift (targetEdge.value 1) (SSet.const (Y := Two) false) ≫ snd _ Two =
      lift (targetEdge.value 1) (SSet.const (Y := Two) true) ≫ snd _ Two at hsheet
    simpa only [lift_snd] using hsheet
  have hv := congrArg (fun f : (Δ[1] : SSet.{0}) ⟶ Two ↦
    f.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))) hs
  change false = true at hv
  cases hv

/-- Two original edges over the nonidentity arrow have the same image under
the covariant fibration. The target projects to that same original arrow. -/
example :
    covariantHFibrations (nerve (Fin 2)) (relativeNerveFunctor.map forgettingSheet) ∧
    IsLeftFibration (relativeNerveProjection G) ∧
    sourceEdge false ≠ sourceEdge true ∧
    (relativeNerveMap forgettingSheet).app (op ⦋1⦌) (sourceEdge false) = targetEdge ∧
    (relativeNerveMap forgettingSheet).app (op ⦋1⦌) (sourceEdge true) = targetEdge ∧
    (relativeNerveProjection F).app (op ⦋1⦌) (sourceEdge false) = baseEdge ∧
    (relativeNerveProjection G).app (op ⦋1⦌) targetEdge = baseEdge ∧
    baseEdge.obj 0 ≠ baseEdge.obj 1 :=
  ⟨covariantHFibrations_relativeNerveMap forgettingSheet forgettingSheet_fibration,
    isLeftFibration_relativeNerveProjection G G_kan, sourceEdges_distinct,
    withSheet_maps_to_edge targetEdge false, withSheet_maps_to_edge targetEdge true, rfl, rfl, by decide⟩

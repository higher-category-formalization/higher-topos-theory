module

import all Examples.LocalHornLifting
import all Examples.VerdierRelativeLifting
import HigherToposTheory.Chapter7.HypercoverLocalHornRefinement

/-!
# A common strict refinement of a moving horn and its covering stage

The original source is the upper representable of the two-object site. The given edge moves
to the second vertex of the coherent interval. The bounded refinement maps both to the
original augmented source and to the lower representable, with the prescribed first vertex
and the whole target edge preserved.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.LocalHornLiftingExample

open StrictLocalLifting HypercoverFiniteRefinement BoundedSplitHypercover
open VerdierRelativeLifting.MovingExample (point interval walk firstVertex forward chosenVertex)

noncomputable section

private abbrev U := representableSSet (1 : Site)
private abbrev V := representableSSet (0 : Site)

private abbrev cover : V ⟶ U :=
  Functor.whiskerRight (yoneda.map (homOfLE (Fin.zero_le (1 : Site))))
    (Functor.const SimplexCategoryᵒᵖ)

private theorem coverAcyclic : StrictLocalAcyclic topology cover := by
  intro n
  rw [locallyLift_iff]
  intro T a b _
  change (LocalModelStructure.generalStrictLiftSieve cover _ a b) (homOfLE (Fin.zero_le T))
  refine ⟨SSet.const (𝟙 (0 : Site)), ?_, ?_⟩
  · ext d x
    apply Subsingleton.elim (α := (0 : Site) ⟶ 0)
  · ext d x
    apply Subsingleton.elim (α := (0 : Site) ⟶ 1)

private def start : (Functor.const Siteᵒᵖ).obj point ⟶ F :=
  Functor.whiskerLeft reverse
    (ComposableArrows.homMk₁ (F := (Functor.const (Fin 2)).obj point)
      (G := ComposableArrows.mk₁ (chosenVertex : point ⟶ walk)) (𝟙 point) chosenVertex
      (by change 𝟙 point ≫ chosenVertex = 𝟙 point ≫ chosenVertex; rfl))

private theorem start_comp :
    start ≫ f = (Functor.const Siteᵒᵖ).map chosenVertex := by
  apply NatTrans.ext
  funext T
  obtain ⟨T⟩ := T
  fin_cases T
  · exact Category.comp_id _
  · exact Category.id_comp _

private def topFamily : presheafTensor U point ⟶ F :=
  VerdierRelativeLifting.MovingExample.topFamily (1 : Site) ≫ start

private abbrev bottomFamily : presheafTensor U interval ⟶ G :=
  VerdierRelativeLifting.MovingExample.bottomFamily (1 : Site)

private theorem familySquare :
    topFamily ≫ f = presheafTensorMapRight U firstVertex ≫ bottomFamily := by
  rw [topFamily, Category.assoc, start_comp]
  exact VerdierRelativeLifting.MovingExample.inputSquare (1 : Site)

/-- The same bounded stage solves the moving square and factors through the covering stage.
Its source has no section from the original representable. -/
theorem moving_common_refinement :
    ∃ (j : Index topology (1 : Site)) (r : family topology 1 j ⟶ U)
      (v : family topology 1 j ⟶ V) (ℓ : presheafTensor (family topology 1 j) interval ⟶ F),
      r = j.val.aug ∧ v ≫ cover = j.val.aug ∧
      presheafTensorMapRight (family topology 1 j) firstVertex ≫ ℓ =
        presheafTensorMapLeft r point ≫ topFamily ∧
      ℓ ≫ f = presheafTensorMapLeft r interval ≫ bottomFamily ∧
      IsEmpty (U ⟶ family topology 1 j) := by
  let : Mono firstVertex.{0} := inferInstanceAs (Mono (stdSimplex.δ (1 : Fin 2)))
  obtain ⟨j, r, l, hr, ht, hb, hs⟩ :=
    exists_common_representative_anodyne_lift topology (𝟙 U) StrictLocalAcyclic.id
      firstVertex_anodyne localHorns topFamily bottomFamily familySquare
      (n := 1) (fun _ ↦ V) (fun _ ↦ cover) (fun _ ↦ coverAcyclic)
  obtain ⟨v, hv⟩ := hs 0
  refine ⟨j, r, v, l, by simpa using hr, hv, ht, hb, ⟨fun s ↦ ?_⟩⟩
  have g : (1 : Site) ⟶ 0 := ((s ≫ v).app (op (1 : Site))).app (op ⦋0⦌) (𝟙 (1 : Site))
  exact (by decide : ¬ (1 : Site) ≤ 0) (leOfHom g)

end

end HigherToposTheory.LocalHornLiftingExample

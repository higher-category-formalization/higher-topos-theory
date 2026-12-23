module

import HigherToposTheory.Chapter5.IndAmbientUniversalProperty
import Examples.CompactYonedaInInd
import HigherToposTheory.Chapter4.FiniteColimits
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# The walking arrow in the original Ind-category with a large-space target

Here the original smallness universe is 0, the target is the actual large
spaces in simplicial universe 2, and the regular cardinal is in universe 3.
The supplied colimit cone uses the standard edge in universe 2.
-/

open CategoryTheory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.IndAmbient
open LeanFormalizations.Quasicategories (uliftStdIso)
open scoped Simplicial

namespace HigherToposTheory.Examples.IndAmbientUniversalProperty

noncomputable section

private abbrev A : SSet.{0} := Δ[1]
private abbrev κ := Cardinal.aleph0.{3}
private abbrev hκ : κ.IsRegular := Cardinal.isRegular_aleph0

private local instance : A.Quasicategory :=
  (LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne.{0,3} hκ).quasicategory

private abbrev B := ambientInd.{0,3,2} A κ
private abbrev R := ambientRepresentables.{0,3,2} (A := A) hκ
private abbrev D := largeSpaces.{0}

private def diagram : (Δ[1] : SSet.{2}) ⟶ B :=
  (uliftStdIso.{1,2} ⦋1⦌).inv ≫
    IndAmbient.lift.{1,2}.map (uliftStdIso.{0,1} ⦋1⦌).inv ≫ ambientYoneda.{0,3,2} (A := A) hκ


set_option backward.isDefEq.respectTransparency false in
/-- The actual Yoneda walking arrow has distinct endpoints after the lift. -/
theorem diagram_distinct_endpoints :
    diagram.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ≠
      diagram.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
  let F := IndAmbient.lift.{1,2}
  let e := uliftStdIso.{1,2} ⦋1⦌
  let i := (indObjects A κ).ι
  let i₀ := (indObjects A CompactYonedaInInd.κ).ι
  let d := CompactYonedaInInd.diagram
  have he : diagram ≫ F.map i = e.inv ≫ F.map (d ≫ i₀) := by
    unfold diagram d
    rw [CompactYonedaInInd.compactYonedaWalkingArrow.1]
    change (e.inv ≫ F.map (uliftStdIso.{0,1} ⦋1⦌).inv ≫ F.map (printedIndYoneda A hκ)) ≫
      F.map i = e.inv ≫ F.map (_ ≫ printedYonedaEmbedding A)
    rw [Category.assoc, Category.assoc, ← F.map_comp, printedIndYoneda_ι, ← F.map_comp]
  intro h
  have hh := congrArg (fun x ↦ (F.map i).app (op ⦋0⦌) x) h
  change (diagram ≫ F.map i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
    (diagram ≫ F.map i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) at hh
  rw [he] at hh
  have h₀ : (d ≫ i₀).app (op ⦋0⦌) (CompactYonedaInInd.largeEndpoint 0) =
      (d ≫ i₀).app (op ⦋0⦌) (CompactYonedaInInd.largeEndpoint 1) := ULift.up.inj hh
  let v := evalAtVertex (printedYonedaEvaluationVertex (CompactYonedaInInd.endpoint 1)) spaces.{0}
  have hv := congrArg (fun x ↦ (spaces.vertexEquiv (v.app (op ⦋0⦌) x)).obj) h₀
  change CompactYonedaInInd.evaluated 0 = CompactYonedaInInd.evaluated 1 at hv
  obtain ⟨x⟩ := CompactYonedaInInd.compactYonedaWalkingArrow.2.2.1
  exact CompactYonedaInInd.compactYonedaWalkingArrow.2.1.false (hv.symm ▸ x : (CompactYonedaInInd.evaluated 0) _⦋0⦌)

private def evaluated : B ⟶ D :=
  printedIndCorepresentable hκ (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : A _⦋0⦌)

private local instance : FunctorToTypes.Small.{0} (Δ[1] : SSet.{2}) :=
  fun _ ↦ small_of_injective stdSimplex.objEquiv.injective

private theorem filteredEdge : HigherToposTheory.IsKappaFiltered (Δ[1] : SSet.{2}) κ :=
  (isKappaFiltered_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne.{2,3} hκ)

private local instance : B.Quasicategory :=
  (LeanFormalizations.Quasicategories.quasicategory_ulift_iff
    (indObjects A κ : SSet.{1})).2 inferInstance

/-- A strict pointwise extension into the actual large spaces carries every
supplied walking-arrow colimit cone to a colimit of the prescribed diagram. -/
theorem strictExtension_on_suppliedCone :
    ∃ f : B ⟶ D, R.ι ≫ f = R.ι ≫ evaluated ∧
      ∀ c : simplicialRightCone (Δ[1] : SSet.{2}) ⟶ B,
        simplicialRightConeDiagram.app _ ≫ c = diagram → IsColimitDiagram c →
        simplicialRightConeDiagram.app _ ≫ (c ≫ f) = diagram ≫ evaluated ∧
          IsColimitDiagram (c ≫ f) := by
  obtain ⟨f, hf, hKan⟩ := IndAmbient.exists_isPointwiseLeftKan hκ
    (admitsColimits_largeSpaces κ) (R.ι ≫ evaluated)
  have hd : diagram ≫ f = diagram ≫ evaluated := by
    unfold diagram
    have hi := ambientToRepresentables_inclusion.{0,3,2} (A := A) hκ
    simp only [← hi, Category.assoc, ← hf, Category.assoc]
  refine ⟨f, hf, fun c hc hcol ↦ ⟨?_, ?_⟩⟩
  · rw [← Category.assoc, hc, hd]
  · exact preservesColimits_of_isPointwiseLeftKan hκ hKan filteredEdge c hcol

/-- The allowed target really receives the actual supplied cone, over the
restricted diagram from the original Yoneda map. -/
theorem suppliedLargeSpaceColimit :
    ∃ (c : simplicialRightCone (Δ[1] : SSet.{2}) ⟶ B) (f : B ⟶ D),
      simplicialRightConeDiagram.app _ ≫ c = diagram ∧ IsColimitDiagram c ∧
      simplicialRightConeDiagram.app _ ≫ (c ≫ f) = diagram ≫ evaluated ∧
      IsColimitDiagram (c ≫ f) := by
  obtain ⟨c, hc, hcol⟩ := exists_isColimitDiagram_stdSimplex 1 diagram
  obtain ⟨f, _, hf⟩ := strictExtension_on_suppliedCone
  exact ⟨c, f, hc, hcol, hf c hc hcol⟩

/-- The restriction equivalence at this target uses the literal Yoneda map. -/
example : SSet.categoricalEquivalences
    ((IndAmbient.continuousFunctors A κ D).ι ≫ (pre (ambientYoneda.{0,3,2} (A := A) hκ)).app D) := by
  rw [← IndAmbient.yonedaRestriction_eq]
  exact IndAmbient.categoricalEquivalences_yonedaRestriction hκ (admitsColimits_largeSpaces κ)

end

end HigherToposTheory.Examples.IndAmbientUniversalProperty

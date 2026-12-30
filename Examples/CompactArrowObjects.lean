module

import HigherToposTheory.Chapter5.CompactArrowObjects
import all Examples.RelativelyCompactFilteredApex

/-!
The nondegenerate edge of the walking isomorphism between its two distinct
vertices is a `ℵ₀`-compact object of `Fun(Δ¹, coherentIso)`. Its compactness
test preserves the colimit of a moving `ℵ₀`-filtered diagram in
`Fun(Δ¹, coherentIso)` whose endpoint projections are both the nondegenerate
edge between distinct vertices.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactArrowObjects

noncomputable section

private abbrev X := coherentIso.{0}
private abbrev I : SSet.{0} := Δ[1]
private abbrev κ := Cardinal.aleph0.{0}

private abbrev nondegenerateArrow : I ⟶ X :=
  SSet.yonedaEquiv.symm coherentIso.hom.edge

private abbrev nondegenerateArrowObj : (functorSimplicialSet I X) _⦋0⦌ :=
  (functorSimplicialSetVertexEquiv I X).symm nondegenerateArrow

private def movingArrowDiagram : I ⟶ functorSimplicialSet I X :=
  curry (snd I I ≫ nondegenerateArrow)

private theorem movingArrowDiagram_endpoint (i : Fin 2) :
    movingArrowDiagram ≫ arrowEndpoint X i = nondegenerateArrow := by
  change curry (snd I I ≫ nondegenerateArrow) ≫ arrowEndpoint X i = nondegenerateArrow
  rw [curry_arrowEndpoint, ← Category.assoc]
  change (CartesianMonoidalCategory.lift _ (𝟙 I) ≫ snd I I) ≫ nondegenerateArrow =
    nondegenerateArrow
  rw [CartesianMonoidalCategory.lift_snd, Category.id_comp]

/-- The non-identity arrow `x₀ → x₁` (with `x₀ ≠ x₁`) is `ℵ₀`-compact in
`Fun(Δ¹, coherentIso)` by HTT Lemma 5.3.4.9, and its compactness test preserves
the actual colimit cone of a moving `ℵ₀`-filtered arrow diagram whose endpoint
projections are both the nondegenerate edge `x₀ → x₁`. -/
theorem compactArrow_on_moving_colimit :
    coherentIso.x₀.{0} ≠ coherentIso.x₁.{0} ∧
      IsKappaCompactObject.{0, 0, 0} κ nondegenerateArrowObj ∧
      ∃ c : simplicialRightCone I ⟶ functorSimplicialSet I X,
        simplicialRightConeDiagram.app I ≫ c = movingArrowDiagram ∧
        (∀ i : Fin 2,
          simplicialRightConeDiagram.app I ≫ c ≫ arrowEndpoint X i = nondegenerateArrow) ∧
        IsColimitDiagram c ∧
        (∀ i : Fin 2, IsColimitDiagram (c ≫ arrowEndpoint X i)) ∧
        IsColimitDiagram (compactTestCone nondegenerateArrowObj c) := by
  have hne : coherentIso.x₀.{0} ≠ coherentIso.x₁.{0} := by
    intro he
    exact Bool.false_ne_true (congrArg (fun x : X _⦋0⦌ ↦ WalkingIso.equivBool (x.obj 0)) he)
  have hcompact : IsKappaCompactObject.{0, 0, 0} κ nondegenerateArrowObj :=
    isKappaCompactObject_functorSimplicialSet_stdSimplexOne nondegenerateArrow
      (RelativelyCompactFilteredApex.allVerticesCompact _)
      (RelativelyCompactFilteredApex.allVerticesCompact _)
  let : FunctorToTypes.Small.{0} I := fun _ ↦ inferInstance
  have hI : HigherToposTheory.IsKappaFiltered I κ :=
    HigherToposTheory.isKappaFiltered_of_isFinal Cardinal.isRegular_aleph0 _
      isFinal_stdSimplexOne_one
  have hFunColim : HasSmallKappaFilteredColimits.{0, 0, 0} (functorSimplicialSet I X) κ :=
    hasSmallKappaFilteredColimits_functorSimplicialSet I
      RelativelyCompactFilteredApex.hasFilteredColimits
  obtain ⟨c, hc, hcol⟩ := hFunColim.exists_colimit hI movingArrowDiagram
  refine ⟨hne, hcompact, c, hc, fun i ↦ ?_, hcol, fun i ↦ ?_, hcompact.2 hI c hcol⟩
  · exact (Category.assoc (simplicialRightConeDiagram.app I) c (arrowEndpoint X i)).symm.trans
      ((congrArg (· ≫ arrowEndpoint X i) hc).trans (movingArrowDiagram_endpoint i))
  · exact (isSmallKappaContinuous_arrowEndpoint X i
      RelativelyCompactFilteredApex.hasFilteredColimits).preserves_colimit hI c hcol

end

end HigherToposTheory.Examples.CompactArrowObjects

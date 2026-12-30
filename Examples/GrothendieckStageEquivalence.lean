module

import HigherToposTheory.Chapter3.EnrichedModel.GrothendieckHomotopyColimit
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# The localized stages of the Grothendieck construction of `∗ ⟶ [1]`

The diagram `p : Fin 2 ⥤ Cat_S` sends `0` to the point, `1` to the simplicial walking arrow
`[1]`, and `0 ≤ 1` to the inclusion of the source `s`. In `Groth(p)≤1` the mapping object from
`(1, s)` to `(0, ∗)` is empty. The member of `W(p)` from `(0, ∗)` to `(1, s)` is inverted in the
localized stage, and by HTT Lemma A.3.5.12 the map `π̄_1` to `[1]` is a weak equivalence. So the
localized mapping object from `(1, s)` to `(0, ∗)` is weakly equivalent to `Map_{[1]}(s, s)`.

The mapping-cylinder comparison of the proof sends the source block, which here is the object
`(0, ∗)` of rank `0 < 1`, to itself and the target block `[1]` to the objects `(1, s)` and
`(1, t)`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace GrothendieckStageEquivalenceExamples

noncomputable section

attribute [local instance] enrichedCategory kanQuillenModelCategory
  isMonoidal_weakEquivalences_kan preservesColimits_tensorLeft_sset
  preservesColimits_tensorRight_sset

private abbrev V := SSet.{0}

private abbrev interval : EnrichedCat.{0,1,0} V := walkingArrow (𝟙_ V)

/-- The diagram `0 ↦ ∗`, `1 ↦ [1]`, with the inclusion of the source. -/
private def p : Fin 2 ⥤ EnrichedCat.{0,1,0} V :=
  ComposableArrows.mk₁ (selectObject V (WalkingArrow.Obj.source : WalkingArrow.Obj (𝟙_ V)) :
    point.{0} V ⟶ interval)

/-- The object `(0, ∗)`. -/
private def star : GrothObj p := ⟨0, (PUnit.unit : PUnit.{1})⟩

/-- The object `(1, s)`. -/
private def src : GrothObj p := ⟨1, (WalkingArrow.Obj.source : WalkingArrow.Obj (𝟙_ V))⟩

/-- `(0, ∗)` as an object of `Groth(p)≤1` of rank `0 < 1`. -/
private def lowStar : grothLow p 1 :=
  (⟨⟨star, by decide⟩, by decide⟩ : GrothLowObj p 1)

/-- The comparison functor fixes `(0, ∗)` and sends `t ∈ [1]` to `(1, t)`. -/
example : (grothCylinderComparison p 1).obj (EnrichedMappingCylinder.source (grothLowProj p 1) lowStar) =
      (grothFiltration p).stageMk (show groth p from star) (by decide) ∧
    (grothCylinderComparison p 1).obj (EnrichedMappingCylinder.target (grothLowProj p 1)
      (WalkingArrow.Obj.target : WalkingArrow.Obj (𝟙_ V))) =
      (grothFiltration p).stageMk
        (show groth p from (⟨1, WalkingArrow.Obj.target⟩ : GrothObj p)) le_rfl :=
  ⟨rfl, rfl⟩

/-- The edge `(0, ∗) ⟶ F(0, ∗)` of the mapping cylinder goes to the member of `W(p)` from
`(0, ∗)` to `(1, s)`. -/
example : cylinderEdge (grothLowProj p 1) lowStar ≫ grothCylinderComparison p 1 =
    (grothFiltration p).stageFamily (grothW p) 1
      ⟨⟨(star, 1), by decide⟩, fun x ↦ by cases x <;> decide⟩ :=
  cylinderEdge_grothCylinderComparison p 1 lowStar

/-- In `Groth(p)≤1` the mapping object from `(1, s)` to `(0, ∗)` is initial. -/
example : IsInitial (grothHom p src star) := grothHomIsInitial (by decide)

/-- HTT Lemma A.3.5.12 for `p`: after inverting `(0, ∗) ⟶ (1, s)`, the map `π̄_1` on the mapping
object from `(1, s)` to `(0, ∗)` is a weak equivalence onto `Map_{[1]}(s, s)`. -/
example : letI := isExcellentModelCategory_kan.{0}.enrichedModel
    ∀ {E : EnrichedCat.{0, 1, 0} V} (i : walkingArrow (𝟙_ V) ⟶ E)
      (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
      [Cofibration i] [WeakEquivalence e],
      WeakEquivalence ((grothProjLocalized p e he 1).map
        ((toEnrichedLocalization i _).obj
          ((grothFiltration p).stageMk (show groth p from src) le_rfl))
        ((toEnrichedLocalization i _).obj
          ((grothFiltration p).stageMk (show groth p from star) (by decide)))) := by
  let := isExcellentModelCategory_kan.{0}.enrichedModel
  intro E i e he _ _
  have h := isExcellentModelCategory_kan.{0}.weakEquivalence_grothProjLocalized p i e he 1
  rw [weakEquivalence_iff, isExcellentModelCategory_kan.{0}.enrichedModel_weakEquivalences] at h
  exact h.1 _ _

/-- HTT Lemma A.3.5.13 for `p`: the localized Grothendieck construction is weakly equivalent to
the colimit of a projectively cofibrant replacement of `p`. -/
example : letI := isExcellentModelCategory_kan.{0}.enrichedModel
    haveI := isExcellentModelCategory_kan.{0}.hasColimitsOfSize_enrichedCat
    ∀ {E : EnrichedCat.{0, 1, 0} V} (j : walkingArrow (𝟙_ V) ⟶ E)
      (e : E ⟶ walkingIsomorphism V) (_ : j ≫ e = walkingArrowToIsomorphism V)
      [Cofibration j] [WeakEquivalence e],
      ∃ Q : ProjectiveCofibrantReplacement p,
        ∃ hQ : ProjectiveCofibrantReplacement
            ((grothFiltration p).localizedStageFunctor j (grothW p)),
          Q.diagram = hQ.diagram ∧
            WeakEquivalence (hQ.comparison ((grothFiltration p).localizedCocone j (grothW p))) := by
  let := isExcellentModelCategory_kan.{0}.enrichedModel
  have := isExcellentModelCategory_kan.{0}.hasColimitsOfSize_enrichedCat
  intro E j e he _ _
  obtain ⟨Q, hQ, hp⟩ :=
    isExcellentModelCategory_kan.{0}.grothLocalization_homotopyColimit p j e he
  exact ⟨⟨Q.diagram, Q.hom ≫ grothProjTrans p j e he, hp, Q.cofibrant⟩, Q, rfl, hQ⟩

end

end GrothendieckStageEquivalenceExamples

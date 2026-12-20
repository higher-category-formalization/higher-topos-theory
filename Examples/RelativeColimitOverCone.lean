module

import HigherToposTheory.Chapter4.RelativeColimitOverCone
import LeanFormalizations.Quasicategories.CocartesianComposition

/-!
# A relative colimit of the original edge over a nonconstant cone

For the identity coCartesian fibration of the walking arrow, the specified
base cone is the map \(\Delta^2\to\Delta^1\) repeating the last vertex.
Its restriction is the original nonconstant edge, and the apex is its
target vertex.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

universe u

namespace RelativeColimitOverConeExample

noncomputable section

private abbrev Interval := (Δ[1] : SSet.{u})
private abbrev intervalId : Interval.{u} ⟶ Interval.{u} := 𝟙 _
private abbrev intervalCone := simplicialJoin Interval.{u} (Δ[0] : SSet.{u})
private abbrev intervalInclusion : Interval.{u} ⟶ intervalCone.{u} :=
  simplicialJoinInl _ _

private def baseCone : intervalCone.{u} ⟶ Interval.{u} :=
  (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2)

private theorem baseCone_inclusion : intervalInclusion.{u} ≫ baseCone = intervalId := by
  rw [baseCone, ← Category.assoc, simplicialJoinStdIso_inl]
  change stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫
    stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = intervalId
  rw [← stdSimplex.map_comp]
  rw [show AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ by decide]
  exact stdSimplex.map_id _

private theorem baseCone_apex :
    simplicialJoinInr Interval.{u} (Δ[0] : SSet.{u}) ≫ baseCone =
      stdSimplex.δ (0 : Fin 2) := by
  rw [baseCone, ← Category.assoc, simplicialJoinStdIso_inr]
  change stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫
    stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
  rw [← stdSimplex.map_comp]
  exact congrArg stdSimplex.map (by decide :
    AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.δ 0)

private theorem intervalIdColimitInFiber (s : (Δ[0] : SSet.{u}) ⟶ Interval.{u})
    (c : intervalCone.{u} ⟶ pullback intervalId s) :
    IsColimitDiagram c :=
  (isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀
    (pullback.snd intervalId s) c).1 <|
    isRelativeColimitDiagram_of_trivialKanFibrations
      (trivialKanFibrations.of_isIso _) c

/-- The relative colimit lift retains the original edge and has the final
vertex as its apex over the specified nonconstant base cone. -/
example :
    ∃ c : intervalCone.{u} ⟶ Interval.{u},
      intervalInclusion ≫ c = intervalId ∧ c ≫ intervalId = baseCone ∧
      simplicialJoinInr Interval.{u} (Δ[0] : SSet.{u}) ≫ c = stdSimplex.δ (0 : Fin 2) ∧
      IsRelativeColimitDiagram intervalId c := by
  let : Interval.{u}.Quasicategory := quasicategory_stdSimplex 1
  have hp : IsCocartesianFibration intervalId.{u} :=
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isIso _)
  have hfiber (s : (Δ[0] : SSet.{u}) ⟶ Interval.{u})
      (a : Interval.{u} ⟶ pullback intervalId s) :
      ∃ c : intervalCone.{u} ⟶ pullback intervalId s,
        intervalInclusion ≫ c = a ∧ IsColimitDiagram c := by
    let t := stdSimplex.isTerminalObj₀.from intervalCone.{u}
    let c := pullback.lift (t ≫ s) t (Category.comp_id _)
    refine ⟨c, ?_, intervalIdColimitInFiber s c⟩
    apply (cancel_mono (pullback.snd intervalId s)).1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hlocal : IsLocallyCocartesianFibration intervalId.{u} := by
    refine ⟨(innerFibration_iff _).2 (MorphismProperty.of_isIso _ _), fun e ↦ ?_⟩
    exact (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isIso (pullback.snd intervalId e))
  have hpreserves (e : Interval.{u} ⟶ Interval.{u}) :
      ∃ t : RelativeColimitEdgeTransport.Transport intervalId e
          (𝟙 (RelativeColimitEdgeTransport.endpointFiber intervalId e 1)),
        ∀ c : intervalCone.{u} ⟶ RelativeColimitEdgeTransport.endpointFiber intervalId e 1,
          IsColimitDiagram c → IsColimitDiagram (c ≫ t.diagram) := by
    obtain ⟨t⟩ := RelativeColimitEdgeTransport.nonempty_transport hlocal e (𝟙 _)
    exact ⟨t, fun c _ ↦ intervalIdColimitInFiber (stdSimplex.δ (0 : Fin 2) ≫ e) (c ≫ t.diagram)⟩
  obtain ⟨c, hc, hbase, hcol⟩ := exists_relativeColimitDiagram_over_cone hp hfiber hpreserves
    intervalId baseCone (by rw [Category.comp_id, baseCone_inclusion])
  have eq : c = baseCone := by simpa only [Category.comp_id] using hbase
  exact ⟨c, hc, hbase, by rw [eq, baseCone_apex], hcol⟩

end

end RelativeColimitOverConeExample

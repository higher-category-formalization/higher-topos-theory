import HigherToposTheory.Chapter1.KanJoyalLocalization
import HigherToposTheory.Chapter4.SingularGroupoidCompletion

/-!
# The interval in the homotopy theories of `∞`-categories and of spaces

The localization of HTT Remark 1.2.5.6 is not an equivalence. The map `Δ[1] ⟶ Δ[0]` is not an
isomorphism in the homotopy category of `∞`-categories, and its image in the homotopy category of
spaces is one. The interval is an `∞`-category which is not isomorphic to a Kan complex, even in the
homotopy category of `∞`-categories.
-/

open CategoryTheory Limits HomotopicalAlgebra SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace KanJoyalLocalizationExample

private abbrev collapse : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

/-- The localization inverts the collapse of the interval, which was not invertible before. -/
example : ¬ IsIso (toJoyalHoCat.map collapse.{u}) ∧
    IsIso (joyalToKanHoCat.map (toJoyalHoCat.map collapse.{u})) :=
  ⟨fun h ↦ SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint
      ((isIso_toJoyalHoCat_map_iff _).1 h),
    Localization.inverts joyalToKanHoCat _ _ (MorphismProperty.map_mem_map _ _ _
      (simplicialGeometricWeakEquivalences_stdSimplex collapse))⟩

/-- The interval is not in the essential image of the homotopy category of spaces. -/
example : ¬ kanToJoyalHoCat.essImage (toJoyalHoCat.obj (Δ[1] : SSet.{u})) := by
  intro h
  -- The unit at the interval would be an isomorphism, and it is the map to `Sing |Δ[1]|`.
  obtain ⟨e, he⟩ := exists_joyalKanHoCat_unit_iso (Δ[1] : SSet.{u})
  have := kanToJoyalHoCatFullyFaithful.{u}.full
  have := kanToJoyalHoCatFullyFaithful.{u}.faithful
  have hu : IsIso (joyalKanHoCatAdjunction.unit.app (toJoyalHoCat.obj (Δ[1] : SSet.{u}))) :=
    (joyalKanHoCatAdjunction.isIso_unit_app_iff_mem_essImage).2 h
  have hi : IsIso (toJoyalHoCat.map (sSetTopAdj.unit.app (Δ[1] : SSet.{u}))) :=
    he ▸ inferInstance
  exact not_kanComplex_stdSimplex_one ((isCategoricalEquivalence_singularRealizationUnit_iff _).1
    ((isIso_toJoyalHoCat_map_iff _).1 hi))

end KanJoyalLocalizationExample

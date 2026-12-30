module

import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerLocalizedPresentation
import HigherToposTheory.Chapter1.AllCofibrantLeftProper
import HigherToposTheory.Chapter4.CatInfinityMarkedSimplicialModel
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne

/-! The terminal endpoint of the fully marked interval in the absolute marked
model of Cat∞ is not an isomorphism. Its bifibrant realization is an equivalence. -/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.CatInfinityMarkedModel HigherToposTheory.MarkedSSet
open HigherToposTheory.WeakExponentialLimit LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev lastVertex : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ 0

private abbrev endpoint : sharp.obj (Δ[0] : SSet.{0}) ⟶ sharp.obj Δ[1] := sharp.map lastVertex

private theorem endpoint_not_iso : ¬ IsIso endpoint := by
  intro h
  let other := sharp.map (stdSimplex.δ.{0} (1 : Fin 2))
  have he : other ≫ inv endpoint = 𝟙 _ := by
    ext
  have h' : other = endpoint := by
    simpa using congrArg (· ≫ endpoint) he
  have hv := congrArg (fun f : sharp.obj (Δ[0] : SSet.{0}) ⟶ sharp.obj Δ[1] ↦
    SSet.yonedaEquiv f.hom (0 : Fin 1)) h'
  exact (by decide : (0 : Fin 2) ≠ 1) hv

private theorem endpoint_weakEquivalence (m : ModelCategory MarkedSSet.{0}) :
    letI := m
    weakEquivalences MarkedSSet.{0} = absoluteCartesianEquivalences → WeakEquivalence endpoint := by
  intro hW
  have hEnd : rightAnodyneExtensions lastVertex := by
    rw [lastVertex, stdSimplex.δ_zero_eq_const]
    exact (isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_const_stdSimplex_last 1)
  rw [weakEquivalence_iff, hW]
  exact absoluteCartesianEquivalences_of_markedAnodyne _
    (markedAnodyne_sharp_map_of_rightAnodyne hEnd)

local instance : EnrichedOrdinaryCategory SSet.{0} SharpEnrichment.{0} :=
  sharpEnrichedOrdinaryCategory

example : ¬ IsIso endpoint ∧
    ∃ (M : ModelCategory SharpEnrichment.{0}) (I G : MorphismProperty SharpEnrichment.{0}),
      letI := M
      ∃ (_hp : IsLocallyPresentable.{0} SharpEnrichment.{0}) (_hi : IsSmall.{0} I) (_hg : IsSmall.{0} G)
        (hI : I.rlp = trivialFibrations SharpEnrichment.{0}) (hG : G.rlp = fibrations SharpEnrichment.{0}),
        IsIso (HomotopyCategory.homMk (Edge.mk' ((bifibrantRealization hI hG).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (AsSmall.up.map endpoint))))) := by
  obtain ⟨M, G, _, hW, _, _, hM, hP, hIs, hGs, hI, hG, _⟩ :=
    exists_absoluteSimplicialModelNerveIso.{0}
  let model : ModelCategory SharpEnrichment.{0} := M
  have hw := endpoint_weakEquivalence M hW
  have test := @bifibrantRealization_inverts SharpEnrichment.{0} _ model _ hP
    cofibrationGenerators G hIs hGs hI hG hM _ _ endpoint hw
  exact ⟨endpoint_not_iso, M, cofibrationGenerators, G, hP, hIs, hGs, hI, hG,
    test⟩

/-! Run localization and realization with an actual compatible tensor,
without assuming a simplicial model structure or either recognition test. -/

example : ¬ IsIso endpoint ∧
    ∃ (m : ModelCategory SharpEnrichment.{0}), letI := m
      IsSimplicialModelCategory.{0} SharpEnrichment.{0} ∧
      (modelBifibrantNerve.{0,1,0} SharpEnrichment.{0}).Quasicategory ∧
      ∃ r : ModelNerve.{1,0,0} SharpEnrichment.{0} ⟶ modelBifibrantNerve.{0,1,0} SharpEnrichment.{0},
        IsIso (HomotopyCategory.homMk (Edge.mk' (r.app (op ⦋1⦌)
          (ComposableArrows.mk₁ (AsSmall.up.map endpoint))))) := by
  obtain ⟨M, G, hC, hW, _, _, ⟨T, hT⟩, hP, hIs, hGs, hI, hG, _⟩ :=
    exists_absoluteSimplicialModelNerveIso.{0}
  let model : ModelCategory SharpEnrichment.{0} := M
  have hp : IsLeftProper MarkedSSet.{0} := by
    apply isLeftProper_of_all_cofibrant
    intro X
    rw [isCofibrant_iff, cofibration_iff, hC, MarkedSSet.cofibrations_iff]
    exact (initialIsInitial.isInitialObj MarkedSSet.forget _).mono_from _
  have hw := endpoint_weakEquivalence M hW
  let adj : 𝟭 SharpEnrichment.{0} ⊣ 𝟭 SharpEnrichment.{0} := Adjunction.id
  have q : IsQuillenAdjunction adj := ⟨fun _ _ _ h ↦ h, fun _ _ _ h ↦ h⟩
  have hs : HomotopicallySurjective hI adj := fun Y _ ↦ (cofProjection_trivial hI Y).2
  obtain ⟨m, _, ht, _, _, hI', R, s, hR, hc, detect, _⟩ :=
    @exists_localizedModelPresentation SharpEnrichment.{0} SharpEnrichment.{0} _ model hP _ model hP
      _ _ _ _ q cofibrationGenerators hIs hI cofibrationGenerators G hIs hGs hI hG T hT hp hs
  exact ⟨endpoint_not_iso, m, ⟨T, ht⟩, hc, _, (detect endpoint).2 hw⟩

end

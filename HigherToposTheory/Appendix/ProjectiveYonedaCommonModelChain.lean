module

public import HigherToposTheory.Appendix.ProjectiveYonedaAmbientCommonModel
public import HigherToposTheory.Appendix.ProjectiveYonedaQuillenChain
import HigherToposTheory.Chapter4.GeometricUniverseLift

/-!
# Simplicial Quillen chains from common weighted models

The exact localized weighted span gives the converse in HTT Remark A.3.7.7
on the original carriers in the projective presheaf object universe.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra SSet
open HigherToposTheory.CombinatorialModelPresentability
open scoped SimplicialSelfEnrichment

namespace HigherToposTheory

noncomputable section

universe u v a b

set_option hygiene false in
local notation "V" => SSet.{u}
set_option hygiene false in
local notation "U" => ForgetEnrichment SSet.{u}

/-- Bundle the original carrier and simplicial enrichment of a model category, using its
model structure transported to the category underlying the enrichment. -/
@[expose] def SimplicialModelCat.ofEnrichedOrdinaryModel (C : Type v) [Category.{a} C]
    [EnrichedOrdinaryCategory V C] [ModelCategory C] (hC : IsSimplicialModelCategory.{u} C) :
    SimplicialModelCat.{u, v} where
  carrier := C
  model := ForgetEnrichmentModelTransport.transportModelToForgetEnrichment C
  isSimplicial := by
    obtain ⟨T, hT⟩ := hC
    exact ⟨ForgetEnrichmentModelTransport.transportTensorCotensorToForgetEnrichment C T,
      ForgetEnrichmentModelTransport.transportTensorCotensorToForgetEnrichment_isModelCompatible
        C T hT⟩

namespace ProjectiveYoneda

variable {M N : Type (u + 1)}
  [Category.{a} M] [EnrichedOrdinaryCategory V M] [ModelCategory M]
  [Category.{b} N] [EnrichedOrdinaryCategory V N] [ModelCategory N]

local instance firstForgetModel : ModelCategory (U M) :=
  ForgetEnrichmentModelTransport.transportModelToForgetEnrichment M
local instance secondForgetModel : ModelCategory (U N) :=
  ForgetEnrichmentModelTransport.transportModelToForgetEnrichment N

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- In the projective presheaf object universe, equivalence of the original bifibrant
nerves is equivalent to a simplicial Quillen chain on the original carriers. The
ordinary Hom universes of the two input models can be different. -/
theorem exists_categoricalEquivalence_iff_isJoinedTo_of_combinatorial
    (hM : IsSimplicialModelCategory.{u} M) (hN : IsSimplicialModelCategory.{u} N)
    (hCombM : IsCombinatorialModelCategory.{u} M) (hCombN : IsCombinatorialModelCategory.{u} N) :
    let A := SimplicialModelCat.ofEnrichedOrdinaryModel M hM
    let B := SimplicialModelCat.ofEnrichedOrdinaryModel N hN
    (∃ e : A.bifibrantNerve ⟶ B.bifibrantNerve, categoricalEquivalences e) ↔ A.IsJoinedTo B := by
  dsimp only
  refine ⟨?_, SimplicialModelCat.IsJoinedTo.exists_categoricalEquivalence⟩
  rintro ⟨e, he⟩
  have hAmbient : categoricalEquivalences ((SSet.uliftFunctor.{u + 1, u + 1}).map e) :=
    categoricalEquivalences_uliftFunctor_map he
  let : IsLocallyPresentable.{u} M := hCombM.isLocallyPresentable
  let : IsLocallyPresentable.{u} N := hCombN.isLocallyPresentable
  obtain ⟨K, _, TM, SM, TN, SN, gM, gN, _, _, _, _, loc, _, _, _, _, hLoc, _, qM, qN, hqM, hqN, _⟩ :=
    exists_ambientCommonWeightedLocalization_of_equivalence (M := M) (N := N)
      hM hN hCombM hCombN hAmbient
  exact isJoinedTo_of_localizedWeightedRealizations K TM SM gM TN SN gN
    (SimplicialModelCat.ofEnrichedOrdinaryModel M hM).isSimplicial
    (SimplicialModelCat.ofEnrichedOrdinaryModel N hN).isSimplicial loc hLoc ⟨qM, qN, hqM, hqN⟩

end ProjectiveYoneda

end

end HigherToposTheory

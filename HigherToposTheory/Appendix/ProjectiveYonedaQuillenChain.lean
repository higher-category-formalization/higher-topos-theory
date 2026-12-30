module

public import HigherToposTheory.Appendix.ProjectiveYonedaCommonLocalization
public import HigherToposTheory.Chapter5.SimplicialModelObjectLift

/-!
# The simplicial Quillen chain of a localized weighted span

The common localization and the two derived equivalences provide the two edges of the
chain in [HTT Remark A.3.7.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=930).
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits
open HigherToposTheory.EnrichedPresheafWeightedRealization
open HigherToposTheory.PresheafModels
open scoped SimplicialSelfEnrichment

noncomputable section

universe u v w a b

namespace HigherToposTheory.ProjectiveYoneda

set_option hygiene false in
local notation "V" => SSet.{u}
set_option hygiene false in
local notation "U" => ForgetEnrichment V
set_option hygiene false in
local notation "Index" => realizationSingularCategory
set_option hygiene false in
local notation "Pr" => EnrichedPresheaf V

attribute [local instance] kanQuillenModelCategory

variable (K : V)

local instance chainProjectiveModel : ModelCategory (Pr (Index K)) :=
  (strictPresheafModel (Index K)).model
local instance chainForgetProjectiveModel : ModelCategory (U (Pr (Index K))) :=
  CombinatorialModelPresentability.ForgetEnrichmentModelTransport.transportModelToForgetEnrichment
    (Pr (Index K))

section SameUniverse

variable {M N : Type (u + 1)}
  [Category.{a} M] [EnrichedOrdinaryCategory V M] [ModelCategory (U M)]
  [Category.{b} N] [EnrichedOrdinaryCategory V N] [ModelCategory (U N)]
  [HasColimitsOfShape (Discrete (Index K)) M]
  [HasColimitsOfShape (Discrete (Index K × Index K)) M] [HasCoequalizers M]
  [HasColimitsOfShape (Discrete (Index K)) N]
  [HasColimitsOfShape (Discrete (Index K × Index K)) N] [HasCoequalizers N]

set_option backward.isDefEq.respectTransparency false in
/-- In the projective presheaf object universe, the localized weighted span gives a chain
with the original carriers and the original enrichment. -/
theorem isJoinedTo_of_localizedWeightedRealizations
    (TM : EnrichedTensors V M) (SM : EnrichedCotensors V M) (gM : EnrichedFunctor V (Index K) M)
    (TN : EnrichedTensors V N) (SN : EnrichedCotensors V N) (gN : EnrichedFunctor V (Index K) N)
    (hM : IsSimplicialModelCategory.{u} (U M)) (hN : IsSimplicialModelCategory.{u} (U N))
    (loc : LeftBousfieldLocalization (U (Pr (Index K))))
    (hLoc : letI := loc.model; IsSimplicialModelCategory.{u} (U (Pr (Index K))))
    (hQuillen : letI := loc.model
      ∃ (qM : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K TM SM gM))
        (qN : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K TN SN gN)),
        qM.leftDerived.IsEquivalence ∧ qN.leftDerived.IsEquivalence) :
    (show SimplicialModelCat.{u, u + 1} from ⟨M, hM⟩).IsJoinedTo ⟨N, hN⟩ := by
  let source : SimplicialModelCat.{u, u + 1} :=
    { carrier := Pr (Index K), model := loc.model, isSimplicial := hLoc }
  obtain ⟨qM, qN, eM, eN⟩ := hQuillen
  have first : source.IsQuillenEquivalentTo ⟨M, hM⟩ :=
    ⟨realizationEnriched TM gM SM, coefficientEnriched gM, _, qM,
      ⟨realizationObjectAdjunction TM gM SM⟩, eM⟩
  have second : source.IsQuillenEquivalentTo ⟨N, hN⟩ :=
    ⟨realizationEnriched TN gN SN, coefficientEnriched gN, _, qN,
      ⟨realizationObjectAdjunction TN gN SN⟩, eN⟩
  exact .trans _ source _ (.symm _ _ first.isJoinedTo) second.isJoinedTo

end SameUniverse

open SimplicialModelCat

variable {M : Type v} {N : Type w}
  [Category.{a} M] [EnrichedOrdinaryCategory V M] [ModelCategory (U M)]
  [Category.{b} N] [EnrichedOrdinaryCategory V N] [ModelCategory (U N)]
  [HasColimitsOfShape (Discrete (Index K)) M]
  [HasColimitsOfShape (Discrete (Index K × Index K)) M] [HasCoequalizers M]
  [HasColimitsOfShape (Discrete (Index K)) N]
  [HasColimitsOfShape (Discrete (Index K × Index K)) N] [HasCoequalizers N]

set_option backward.isDefEq.respectTransparency false in
/-- With independent object universes the same localized weighted span gives a chain after
placing its three carriers in one object universe. The maps on simplicial Homs are the original
weighted adjunctions' maps. -/
theorem isJoinedTo_liftObjects_of_localizedWeightedRealizations
    (TM : EnrichedTensors V M) (SM : EnrichedCotensors V M) (gM : EnrichedFunctor V (Index K) M)
    (TN : EnrichedTensors V N) (SN : EnrichedCotensors V N) (gN : EnrichedFunctor V (Index K) N)
    (hM : IsSimplicialModelCategory.{u} (U M)) (hN : IsSimplicialModelCategory.{u} (U N))
    (loc : LeftBousfieldLocalization (U (Pr (Index K))))
    (hLoc : letI := loc.model; IsSimplicialModelCategory.{u} (U (Pr (Index K))))
    (hQuillen : letI := loc.model
      ∃ (qM : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K TM SM gM))
        (qN : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K TN SN gN)),
        qM.leftDerived.IsEquivalence ∧ qN.leftDerived.IsEquivalence) :
    (liftObjects.{u, v, max (u + 1) v w} ⟨M, hM⟩).IsJoinedTo
      (liftObjects.{u, w, max (u + 1) v w} ⟨N, hN⟩) := by
  let source : SimplicialModelCat.{u, u + 1} :=
    { carrier := Pr (Index K), model := loc.model, isSimplicial := hLoc }
  let sourceLift := liftObjects.{u, u + 1, max (u + 1) v w} source
  obtain ⟨qM, qN, eM, eN⟩ := hQuillen
  have first : sourceLift.IsQuillenEquivalentTo (liftObjects.{u, v, max (u + 1) v w} ⟨M, hM⟩) :=
    isQuillenEquivalentTo_liftObjects.{u, u + 1, v, w} (X := source) (Y := ⟨M, hM⟩) qM
      (realizationObjectAdjunction TM gM SM) eM
  have second : sourceLift.IsQuillenEquivalentTo (liftObjects.{u, w, max (u + 1) v w} ⟨N, hN⟩) :=
    isQuillenEquivalentTo_liftObjects.{u, u + 1, w, v} (X := source) (Y := ⟨N, hN⟩) qN
      (realizationObjectAdjunction TN gN SN) eN
  exact .trans _ sourceLift _ (.symm _ _ first.isJoinedTo) second.isJoinedTo

end HigherToposTheory.ProjectiveYoneda

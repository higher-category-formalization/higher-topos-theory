module

public import HigherToposTheory.Appendix.ProjectiveYonedaAmbientQuillenChain
import HigherToposTheory.Appendix.ProjectiveYonedaUniverseTransport
import HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
import HigherToposTheory.Chapter4.GeometricUniverseLift

/-!
# The weighted Quillen span on the original models

HTT §1.2.15 permits enlarging the ambient universe. The zigzag in
Remark A.3.7.7 can have a middle model in the projective presheaf universe
while both endpoint carriers and their simplicial enrichments stay fixed.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits SSet
open HigherToposTheory.CombinatorialModelPresentability
open HigherToposTheory.EnrichedPresheafWeightedRealization HigherToposTheory.PresheafModels
open HigherToposTheory.SplitUniverseQuillen
open LeanFormalizations.Quasicategories
open scoped SimplicialSelfEnrichment

namespace HigherToposTheory

noncomputable section

universe u v w s a b

namespace SimplicialModelCat

/-- A simplicial Quillen equivalence with separately sized source and target
object types. Both functors act on the simplicial Homs in the original universe. -/
structure QuillenEquivalence (P : SimplicialModelCat.{u, s}) (A : SimplicialModelCat.{u, v}) where
  /-- The enriched left adjoint. -/
  left : EnrichedFunctor SSet.{u} P.carrier A.carrier
  /-- The enriched right adjoint. -/
  right : EnrichedFunctor SSet.{u} A.carrier P.carrier
  /-- The adjunction on the underlying ordinary categories. -/
  adjunction : left.forget ⊣ right.forget
  /-- The enriched counit and its invertible Hom mate. -/
  enrichedAdjunction : ObjectPresentation.Adjunction left right
  /-- Preservation of cofibrations and trivial cofibrations. -/
  quillen : IsQuillenAdjunction adjunction
  /-- The derived left adjoint is an equivalence. -/
  derivedEquivalence : quillen.leftDerived.IsEquivalence

set_option backward.isDefEq.respectTransparency false in
/-- A span of simplicial Quillen equivalences gives a categorical equivalence
between the lifted original bifibrant nerves. All three object levels may differ. -/
theorem exists_liftedCategoricalEquivalence_of_quillenSpan {P : SimplicialModelCat.{u, s}}
    {A : SimplicialModelCat.{u, v}} {B : SimplicialModelCat.{u, w}}
    (qA : QuillenEquivalence P A) (qB : QuillenEquivalence P B) :
    ∃ e : (SSet.uliftFunctor.{max u v w s, max u v}).obj A.bifibrantNerve ⟶
        (SSet.uliftFunctor.{max u v w s, max u w}).obj B.bifibrantNerve,
      categoricalEquivalences e := by
  let P' := P.liftObjects.{u, s, max s v w}
  let A' := A.liftObjects.{u, v, max s v w}
  let B' := B.liftObjects.{u, w, max s v w}
  have hA : P'.IsQuillenEquivalentTo A' :=
    isQuillenEquivalentTo_liftObjects.{u, s, v, w} qA.quillen qA.enrichedAdjunction qA.derivedEquivalence
  have hB : P'.IsQuillenEquivalentTo B' :=
    isQuillenEquivalentTo_liftObjects.{u, s, w, v} qB.quillen qB.enrichedAdjunction qB.derivedEquivalence
  exact exists_categoricalEquivalence_of_liftObjects_isJoinedTo.{u, v, w, s}
    (.trans A' P' B' (.symm P' A' hA.isJoinedTo) hB.isJoinedTo)

/-- A mixed-size span into two endpoints at one object level recovers an
equivalence of the original bifibrant nerves at their own simplicial level. -/
theorem exists_categoricalEquivalence_of_quillenSpan {P : SimplicialModelCat.{u, s}}
    {A B : SimplicialModelCat.{u, v}} (qA : QuillenEquivalence P A) (qB : QuillenEquivalence P B) :
    ∃ e : A.bifibrantNerve ⟶ B.bifibrantNerve, categoricalEquivalences e := by
  obtain ⟨e, he⟩ := exists_liftedCategoricalEquivalence_of_quillenSpan qA qB
  let ff := fullyFaithfulSSetULift.{max u v, max u v s}
  let f := ff.preimage e
  refine ⟨f, (categoricalEquivalences_uliftFunctor_map_iff f).1 ?_⟩
  rwa [ff.map_preimage]

end SimplicialModelCat

namespace ProjectiveYoneda

attribute [local instance] kanQuillenModelCategory

set_option backward.isDefEq.respectTransparency false in
/-- At independent object levels, an equivalence between the lifted original
bifibrant nerves is equivalent to a span into the original models. The common
middle model has the strict projective presheaf carrier at level `u + 1`. -/
theorem exists_liftedCategoricalEquivalence_iff_exists_originalQuillenSpan
    {M : Type v} [Category.{a} M] [EnrichedOrdinaryCategory SSet.{u} M] [ModelCategory M]
    {N : Type w} [Category.{b} N] [EnrichedOrdinaryCategory SSet.{u} N] [ModelCategory N]
    (hM : IsSimplicialModelCategory.{u} M) (hN : IsSimplicialModelCategory.{u} N)
    (hCombM : IsCombinatorialModelCategory.{u} M) (hCombN : IsCombinatorialModelCategory.{u} N) :
    let A := SimplicialModelCat.ofEnrichedOrdinaryModel M hM
    let B := SimplicialModelCat.ofEnrichedOrdinaryModel N hN
    (∃ e : (SSet.uliftFunctor.{max (u + 1) v w, max u v}).obj A.bifibrantNerve ⟶
        (SSet.uliftFunctor.{max (u + 1) v w, max u w}).obj B.bifibrantNerve,
      categoricalEquivalences e) ↔
      ∃ (K : SSet.{u}) (P : SimplicialModelCat.{u, u + 1}),
        P.carrier = EnrichedPresheaf SSet.{u} (realizationSingularCategory K) ∧
        Nonempty (P.QuillenEquivalence A) ∧ Nonempty (P.QuillenEquivalence B) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rintro ⟨e, he⟩
    let : ModelCategory (ForgetEnrichment SSet.{u} M) :=
      ForgetEnrichmentModelTransport.transportModelToForgetEnrichment M
    let : ModelCategory (ForgetEnrichment SSet.{u} N) :=
      ForgetEnrichmentModelTransport.transportModelToForgetEnrichment N
    let : IsLocallyPresentable.{u} M := hCombM.isLocallyPresentable
    let : IsLocallyPresentable.{u} N := hCombN.isLocallyPresentable
    obtain ⟨K, _, TM, SM, TN, SN, gM, gN, _, _, _, _, loc, _, _, _, _, hLoc, _, qM, qN, hqM, hqN, _⟩ :=
      exists_ambientCommonWeightedLocalization_of_equivalence (M := M) (N := N)
        hM hN hCombM hCombN he
    let Pr := EnrichedPresheaf SSet.{u} (realizationSingularCategory K)
    let : ModelCategory Pr := (strictPresheafModel (realizationSingularCategory K)).model
    let : ModelCategory (ForgetEnrichment SSet.{u} Pr) := transportModelToForgetEnrichment Pr
    let P : SimplicialModelCat.{u, u + 1} :=
      { carrier := Pr
        model := loc.model
        isSimplicial := hLoc }
    let FM : EnrichedFunctor SSet.{u} P.carrier M := realizationEnriched TM gM SM
    let GM : EnrichedFunctor SSet.{u} M P.carrier := coefficientEnriched gM
    let FN : EnrichedFunctor SSet.{u} P.carrier N := realizationEnriched TN gN SN
    let GN : EnrichedFunctor SSet.{u} N P.carrier := coefficientEnriched gN
    exact ⟨K, P, rfl,
      ⟨⟨FM, GM, realizationAdjunctionOnForgetEnrichment K TM SM gM,
        realizationObjectAdjunction TM gM SM, qM, hqM⟩⟩,
      ⟨⟨FN, GN, realizationAdjunctionOnForgetEnrichment K TN SN gN,
        realizationObjectAdjunction TN gN SN, qN, hqN⟩⟩⟩
  · rintro ⟨_, _, _, ⟨qA⟩, ⟨qB⟩⟩
    exact SimplicialModelCat.exists_liftedCategoricalEquivalence_of_quillenSpan qA qB

set_option backward.isDefEq.respectTransparency false in
/-- The common weighted localization yields an actual span with the original
models as endpoints, even when their shared object universe is arbitrary.
The middle carrier is a category of strict presheaves at level `u + 1`. -/
theorem exists_originalQuillenSpan_of_categoricalEquivalence
    {M N : Type v} [Category.{a} M] [EnrichedOrdinaryCategory SSet.{u} M] [ModelCategory M]
    [Category.{b} N] [EnrichedOrdinaryCategory SSet.{u} N] [ModelCategory N]
    (hM : IsSimplicialModelCategory.{u} M) (hN : IsSimplicialModelCategory.{u} N)
    (hCombM : IsCombinatorialModelCategory.{u} M) (hCombN : IsCombinatorialModelCategory.{u} N)
    {e : (SimplicialModelCat.ofEnrichedOrdinaryModel M hM).bifibrantNerve ⟶
      (SimplicialModelCat.ofEnrichedOrdinaryModel N hN).bifibrantNerve} (he : categoricalEquivalences e) :
    ∃ (K : SSet.{u}) (P : SimplicialModelCat.{u, u + 1}),
      P.carrier = EnrichedPresheaf SSet.{u} (realizationSingularCategory K) ∧
      Nonempty (P.QuillenEquivalence (SimplicialModelCat.ofEnrichedOrdinaryModel M hM)) ∧
      Nonempty (P.QuillenEquivalence (SimplicialModelCat.ofEnrichedOrdinaryModel N hN)) := by
  exact (exists_liftedCategoricalEquivalence_iff_exists_originalQuillenSpan hM hN hCombM hCombN).1
    ⟨_, categoricalEquivalences_uliftFunctor_map.{max u v, max (u + 1) v} he⟩

set_option backward.isDefEq.respectTransparency false in
/-- A categorical equivalence of the lifted bifibrant nerves
gives two weighted Quillen equivalences to the original models. Their presentations
form a chain in any common object universe containing the endpoints and the
strict enriched presheaves, as allowed by §1.2.15. Conversely any such ambient
chain yields a categorical equivalence at the indicated nerve level. The reverse
implication only uses the simplicial model structures and the Quillen links.

The final sentence of HTT Remark A.3.7.7 interchanges the direction labels.
Corollary A.3.1.12 goes from a simplicial Quillen equivalence to equivalence of the
nerves under its cofibrancy hypothesis. The method of [19] constructs Quillen
links from an equivalence of the nerves. Here the reverse implication uses the
simplicial Quillen chain comparison, which also applies without that cofibrancy
hypothesis. -/
theorem exists_liftedCategoricalEquivalence_iff_isJoinedTo_in_larger_universe
    {M : Type v} [Category.{a} M] [EnrichedOrdinaryCategory SSet.{u} M] [ModelCategory M]
    {N : Type w} [Category.{b} N] [EnrichedOrdinaryCategory SSet.{u} N] [ModelCategory N]
    (hM : IsSimplicialModelCategory.{u} M) (hN : IsSimplicialModelCategory.{u} N)
    (hCombM : IsCombinatorialModelCategory.{u} M) (hCombN : IsCombinatorialModelCategory.{u} N) :
    let A := SimplicialModelCat.ofEnrichedOrdinaryModel M hM
    let B := SimplicialModelCat.ofEnrichedOrdinaryModel N hN
    (∃ e : (SSet.uliftFunctor.{max (u + 1) v w, max u v}).obj A.bifibrantNerve ⟶
        (SSet.uliftFunctor.{max (u + 1) v w, max u w}).obj B.bifibrantNerve,
      categoricalEquivalences e) ↔
    (A.liftObjects.{u, v, max (u + 1) v w s}).IsJoinedTo
      (B.liftObjects.{u, w, max (u + 1) v w s}) := by
  dsimp only
  constructor
  · intro he
    obtain ⟨_, P, _, ⟨qA⟩, ⟨qB⟩⟩ :=
      (exists_liftedCategoricalEquivalence_iff_exists_originalQuillenSpan hM hN hCombM hCombN).1 he
    have hA := SimplicialModelCat.isQuillenEquivalentTo_liftObjects.{u, u + 1, v, max w s}
      qA.quillen qA.enrichedAdjunction qA.derivedEquivalence
    have hB := SimplicialModelCat.isQuillenEquivalentTo_liftObjects.{u, u + 1, w, max v s}
      qB.quillen qB.enrichedAdjunction qB.derivedEquivalence
    exact .trans _ (P.liftObjects.{u, u + 1, max (u + 1) v w s}) _
      (.symm _ _ hA.isJoinedTo) hB.isJoinedTo
  · intro chain
    obtain ⟨e, he⟩ :=
      SimplicialModelCat.exists_categoricalEquivalence_of_liftObjects_isJoinedTo.{u, v, w, max (u + 1) s}
        chain
    let i := weightedLiftIso.{max u v, max (u + 1) v w, s}
      (SimplicialModelCat.ofEnrichedOrdinaryModel M hM).bifibrantNerve
    let j := weightedLiftIso.{max u w, max (u + 1) v w, s}
      (SimplicialModelCat.ofEnrichedOrdinaryModel N hN).bifibrantNerve
    let E := (i.inv ≫ e) ≫ j.hom
    have hE : categoricalEquivalences E :=
      categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) he)
        (categoricalEquivalences.of_isIso _)
    let ff := fullyFaithfulSSetULift.{max (u + 1) v w, s}
    let e₀ := ff.preimage E
    refine ⟨e₀, (categoricalEquivalences_uliftFunctor_map_iff e₀).1 ?_⟩
    rwa [ff.map_preimage]

set_option backward.isDefEq.respectTransparency false in
/-- At a shared original object level, the iff can be tested on the original
nerves themselves, independently of how large a universe the chain requires. -/
theorem exists_categoricalEquivalence_iff_isJoinedTo_in_larger_universe
    {M N : Type v} [Category.{a} M] [EnrichedOrdinaryCategory SSet.{u} M] [ModelCategory M]
    [Category.{b} N] [EnrichedOrdinaryCategory SSet.{u} N] [ModelCategory N]
    (hM : IsSimplicialModelCategory.{u} M) (hN : IsSimplicialModelCategory.{u} N)
    (hCombM : IsCombinatorialModelCategory.{u} M) (hCombN : IsCombinatorialModelCategory.{u} N) :
    let A := SimplicialModelCat.ofEnrichedOrdinaryModel M hM
    let B := SimplicialModelCat.ofEnrichedOrdinaryModel N hN
    (∃ e : A.bifibrantNerve ⟶ B.bifibrantNerve, categoricalEquivalences e) ↔
    (A.liftObjects.{u, v, max (u + 1) v s}).IsJoinedTo
      (B.liftObjects.{u, v, max (u + 1) v s}) := by
  dsimp only
  refine Iff.trans ?_
    (exists_liftedCategoricalEquivalence_iff_isJoinedTo_in_larger_universe.{u, v, v, s}
      hM hN hCombM hCombN)
  constructor
  · rintro ⟨e, he⟩
    exact ⟨_, categoricalEquivalences_uliftFunctor_map he⟩
  · rintro ⟨e, he⟩
    let ff := fullyFaithfulSSetULift.{max u v, max (u + 1) v}
    let e₀ := ff.preimage e
    refine ⟨e₀, (categoricalEquivalences_uliftFunctor_map_iff e₀).1 ?_⟩
    rwa [ff.map_preimage]

end ProjectiveYoneda

end

end HigherToposTheory

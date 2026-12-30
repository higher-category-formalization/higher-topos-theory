module

public import HigherToposTheory.Appendix.ProjectiveYonedaCommonModelChain
import HigherToposTheory.Chapter4.GeometricUniverseLift

/-!
# Simplicial Quillen chains across object universes

In the bundled chain of [HTT Remark A.3.7.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=930),
all vertices have the same object universe. Taking object presentations of the original models
allows the two endpoint object universes to be chosen independently.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra SSet
open HigherToposTheory.CombinatorialModelPresentability
open scoped SimplicialSelfEnrichment

universe u v w a b

namespace HigherToposTheory.ProjectiveYoneda

noncomputable section

set_option hygiene false in
local notation "V" => SSet.{u}
set_option hygiene false in
local notation "U" => ForgetEnrichment V

variable {M : Type v} {N : Type w}
  [Category.{a} M] [EnrichedOrdinaryCategory V M] [ModelCategory M]
  [Category.{b} N] [EnrichedOrdinaryCategory V N] [ModelCategory N]

local instance ambientChainFirstModel : ModelCategory (U M) :=
  ForgetEnrichmentModelTransport.transportModelToForgetEnrichment M
local instance ambientChainSecondModel : ModelCategory (U N) :=
  ForgetEnrichmentModelTransport.transportModelToForgetEnrichment N

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Remark A.3.7.7 with independent object universes.** The original bifibrant nerves,
lifted degreewise to one universe, are equivalent if and only if the object presentations of
the original combinatorial simplicial model categories are joined by a simplicial Quillen chain.
The common model is the object presentation of the small weighted projective localization. -/
theorem exists_categoricalEquivalence_iff_isJoinedTo_liftObjects_of_combinatorial
    (hM : IsSimplicialModelCategory.{u} M) (hN : IsSimplicialModelCategory.{u} N)
    (hCombM : IsCombinatorialModelCategory.{u} M) (hCombN : IsCombinatorialModelCategory.{u} N) :
    let A := SimplicialModelCat.ofEnrichedOrdinaryModel M hM
    let B := SimplicialModelCat.ofEnrichedOrdinaryModel N hN
    (∃ e : (SSet.uliftFunctor.{max (u + 1) v w, max u v}).obj A.bifibrantNerve ⟶
        (SSet.uliftFunctor.{max (u + 1) v w, max u w}).obj B.bifibrantNerve,
      categoricalEquivalences e) ↔
        (SimplicialModelCat.liftObjects.{u, v, max (u + 1) v w} A).IsJoinedTo
          (SimplicialModelCat.liftObjects.{u, w, max (u + 1) v w} B) := by
  dsimp only
  refine ⟨?_, SimplicialModelCat.exists_categoricalEquivalence_of_liftObjects_isJoinedTo.{u, v, w, u + 1}⟩
  rintro ⟨e, he⟩
  let : IsLocallyPresentable.{u} M := hCombM.isLocallyPresentable
  let : IsLocallyPresentable.{u} N := hCombN.isLocallyPresentable
  obtain ⟨K, _, TM, SM, TN, SN, gM, gN, _, _, _, _, loc, _, _, _, _, hLoc, _, qM, qN, hqM, hqN, _⟩ :=
    exists_ambientCommonWeightedLocalization_of_equivalence (M := M) (N := N)
      hM hN hCombM hCombN he
  exact isJoinedTo_liftObjects_of_localizedWeightedRealizations K TM SM gM TN SN gN
    (SimplicialModelCat.ofEnrichedOrdinaryModel M hM).isSimplicial
    (SimplicialModelCat.ofEnrichedOrdinaryModel N hN).isSimplicial loc hLoc ⟨qM, qN, hqM, hqN⟩

end

section SameAmbientUniverse

variable {M N : Type (max (u + 1) v)}
  [Category.{a} M] [EnrichedOrdinaryCategory SSet.{u} M] [ModelCategory M]
  [Category.{b} N] [EnrichedOrdinaryCategory SSet.{u} N] [ModelCategory N]

set_option backward.isDefEq.respectTransparency false in
/-- In a common object universe containing the projective presheaves, the chain of HTT Remark
A.3.7.7 joins the original carriers. The two weighted adjunctions give the middle span, and the
enriched inclusions into the object presentations connect it to the original models. -/
theorem exists_categoricalEquivalence_iff_isJoinedTo_of_combinatorial_in_ambient
    (hM : IsSimplicialModelCategory.{u} M) (hN : IsSimplicialModelCategory.{u} N)
    (hCombM : IsCombinatorialModelCategory.{u} M) (hCombN : IsCombinatorialModelCategory.{u} N) :
    let A := SimplicialModelCat.ofEnrichedOrdinaryModel M hM
    let B := SimplicialModelCat.ofEnrichedOrdinaryModel N hN
    (∃ e : A.bifibrantNerve ⟶ B.bifibrantNerve, categoricalEquivalences e) ↔ A.IsJoinedTo B := by
  dsimp only
  refine ⟨?_, SimplicialModelCat.IsJoinedTo.exists_categoricalEquivalence⟩
  rintro ⟨e, he⟩
  let A := SimplicialModelCat.ofEnrichedOrdinaryModel M hM
  let B := SimplicialModelCat.ofEnrichedOrdinaryModel N hN
  have hSpan := (exists_categoricalEquivalence_iff_isJoinedTo_liftObjects_of_combinatorial
    hM hN hCombM hCombN).1 ⟨(SSet.uliftFunctor.{max (u + 1) v, max (u + 1) v}).map e,
      categoricalEquivalences_uliftFunctor_map he⟩
  have hA := A.isQuillenEquivalentTo_sameUniverseLift.isJoinedTo
  have hB := B.isQuillenEquivalentTo_sameUniverseLift.isJoinedTo
  exact .trans _ _ _ hA (.trans _ _ _ hSpan (.symm _ _ hB))

end SameAmbientUniverse

end HigherToposTheory.ProjectiveYoneda

module

import HigherToposTheory.Chapter6.OrdinaryToposCharacterization

/-!
Narrow public import test for HTT Proposition 6.1.0.1 and Definition 6.1.0.2.
-/

open CategoryTheory HigherToposTheory

universe w v u

example (C : Type u) [Category.{v} C] :
    List.TFAE
      [IsEquivSheafCategory.{w} C,
       IsLeftExactPresheafLocalization.{w} C,
       SatisfiesGiraudAxioms.{w} C] :=
  ordinaryTopos_tfae.{w} C

example : List Lean.Name :=
  [ ``IsEquivSheafCategory,
    ``IsLeftExactPresheafLocalization,
    ``HasUniversalOrdinarySmallColimits,
    ``HasDisjointBinaryCoproducts,
    ``HasEffectiveEquivalenceRelations,
    ``SatisfiesGiraudAxioms,
    ``isLeftExactPresheafLocalization_of_isEquivSheafCategory,
    ``isEquivSheafCategory_of_isLeftExactPresheafLocalization,
    ``isEquivSheafCategory_iff_isLeftExactPresheafLocalization,
    ``isLocallyPresentable_sheaf,
    ``hasUniversalOrdinarySmallColimits_sheaf,
    ``hasDisjointBinaryCoproducts_sheaf,
    ``hasEffectiveEquivalenceRelations_sheaf,
    ``satisfiesGiraudAxioms_sheaf,
    ``satisfiesGiraudAxioms_of_equivalence,
    ``satisfiesGiraudAxioms_of_isEquivSheafCategory,
    ``isLocallyPresentable_of_isLeftExactPresheafLocalization,
    ``hasStrictInitialObjects_of_universalColimits,
    ``coproductDisjoint_of_giraud,
    ``exists_pushout_isPullback_of_mono,
    ``balanced_of_giraud,
    ``effectiveEpi_of_epi_of_giraud,
    ``exists_epi_mono_factorization_of_giraud,
    ``epi_pullback_snd_of_giraud,
    ``isEquivSheafCategory_of_satisfiesGiraudAxioms,
    ``ordinaryTopos_tfae,
    ``isEquivSheafCategory_iff_satisfiesGiraudAxioms,
    ``isLeftExactPresheafLocalization_iff_satisfiesGiraudAxioms,
    ``IsOrdinaryTopos,
    ``isOrdinaryTopos_iff_isEquivSheafCategory,
    ``isOrdinaryTopos_iff_isLeftExactPresheafLocalization,
    ``isOrdinaryTopos_iff_satisfiesGiraudAxioms,
    ``isOrdinaryTopos_of_equivalence ]

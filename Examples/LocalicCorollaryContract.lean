module

import HigherToposTheory.Chapter6.LocalicCorollaryContract
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Examples for HTT Corollary 6.3.6.7 in localic degree at most `2`

The identity of the ∞-topos of spaces `𝒮`, with identity pushforward and inverse image, has a fully
faithful inverse image that is essentially surjective on `1`-truncated objects. If `𝒮` is
`n`-localic for some `n ≤ 2`, Corollary 6.3.6.7 applies to it without Proposition 6.3.6.6 or the
gerbe-delooping boundary. The second example checks that an `n`-localic ∞-topos with `n ≤ 2`
satisfies the Corollary 6.3.6.7 contract used for HTT Remark 6.3.6.9, so that the algebraicity
statement of that remark applies to every geometric morphism out of it that is essentially
surjective on `1`-truncated objects.
-/

open CategoryTheory Opposite SSet HigherToposTheory HigherToposTheory.LocalicAlgebraicComparison
open scoped Simplicial

noncomputable section

namespace HigherToposTheoryExamples.LocalicCorollaryContract

private def idSpaces : GeometricMorphism.{0, 1} spaces.{0} spaces.{0} where
  sourceTopos := isInfinityTopos_spaces
  targetTopos := isInfinityTopos_spaces
  pushforward := 𝟙 _
  inverseImage := 𝟙 _
  adjunction := isQuasicategoryLeftAdjoint_of_iso (Iso.refl spaces.{0})
  leftExact := isLeftExact_of_isIso (Iso.refl spaces.{0}).inv

private theorem geometricEquivalence_idSpaces :
    SimplicialMap.IsFullyFaithful idSpaces.inverseImage ∧
      SimplicialMap.IsEssentiallySurjective idSpaces.inverseImage :=
  (SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso (Iso.refl spaces.{0}).inv)

-- Corollary 6.3.6.7 in degree `2` for a concrete geometric morphism: the hypotheses on `f^*` are
-- discharged, and neither Proposition 6.3.6.6 nor `HasGerbeDelooping` is assumed.
example (hS : IsLocalic.{0, 1} 2 spaces.{0}) :
    categoricalEquivalences idSpaces.inverseImage ∧ categoricalEquivalences idSpaces.pushforward :=
  idSpaces.categoricalEquivalences_of_isLocalic_of_le_two le_rfl geometricEquivalence_idSpaces.1
    (fun _ _ ↦ geometricEquivalence_idSpaces.2.mem_essImage _) hS

-- An `n`-localic ∞-topos with `n ≤ 2` feeds Remark 6.3.6.9: every geometric morphism out of it whose
-- inverse image is essentially surjective on `1`-truncated objects is algebraic.
example {X Y : SSet.{1}} (hX : IsLocalic.{0, 1} 1 X) (f : GeometricMorphism.{0, 1} X Y)
    (hf : IsEssSurjOnTruncated 1 f.inverseImage) : f.IsAlgebraic :=
  isAlgebraic_of_satisfiesCorollary6367 (satisfiesCorollary6367_of_isLocalic_of_le_two
    (by norm_num) hX) f hf

end HigherToposTheoryExamples.LocalicCorollaryContract

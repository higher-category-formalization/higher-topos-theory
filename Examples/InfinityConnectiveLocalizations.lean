module

public import HigherToposTheory.Chapter7.NonHypercompleteNoetherianSpace
import HigherToposTheory.Chapter7.PresheavesHypercomplete

/-!
# `∞`-connective morphisms do not lift along left exact localizations

[HTT Remark 6.5.1.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=680) says that every
`n`-connective morphism of a left exact localization `Y` of an ∞-topos `X` is equivalent to the
image of an `n`-connective morphism of `X`. It does not exclude `n = ∞`. We give an ∞-topos `Y` for
which the remark fails for `n = ∞`: the sheaves of spaces on the infinite pseudosphere, a noetherian
space of Krull dimension `ω`. This `Y` is not hypercomplete, but it is a left exact localization of
an ∞-topos of presheaves, and there every `∞`-connective morphism is an equivalence.
-/

public section

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheoryExamples.InfinityConnectiveLocalizations

/-- The ∞-topos of sheaves of spaces on the infinite pseudosphere. -/
abbrev pseudoSphereSheaves : SSet.{u + 1} :=
  (sheavesOfSpace (ULift.{u + 1} (ULift.{u} PseudoSphere)) spaces.{u}).toSSet

/-- **HTT Remark 6.5.1.15 is false for `n = ∞`.** Let `Y` be the ∞-topos of sheaves of spaces on the
infinite pseudosphere. It is not true that for all left exact localizations `L : X ⟶ Y` of ∞-topoi,
every `∞`-connective morphism `f` of `Y` is equivalent in `Fun(Δ¹, Y)` to `L f₀` for an
`∞`-connective morphism `f₀` of `X`. For integers in place of `∞` this is true, by
`IsInfinityTopos.exists_isNConnective_map_areHomotopic`. -/
theorem not_forall_exists_isNConnective_top_map_areHomotopic_pseudoSphere :
    ¬ ∀ ⦃X : SSet.{u + 1}⦄ [X.Quasicategory], IsInfinityTopos.{u, u + 1} X →
      ∀ ⦃L : X ⟶ pseudoSphereSheaves.{u}⦄ ⦃R : pseudoSphereSheaves.{u} ⟶ X⦄,
        IsQuasicategoryLeftAdjoint L R → SimplicialMap.IsFullyFaithful R → IsLeftExact L →
        ∀ ⦃x y : pseudoSphereSheaves.{u} _⦋0⦌⦄ ⦃f : Edge x y⦄, IsNConnective ⊤ f →
          ∃ (x₀ y₀ : X _⦋0⦌) (f₀ : Edge x₀ y₀), IsNConnective ⊤ f₀ ∧
            AreHomotopic (SSet.yonedaEquiv.symm (f₀.map L).edge : Δ[1] ⟶ pseudoSphereSheaves.{u})
              (SSet.yonedaEquiv.symm f.edge) :=
  let hY := isInfinityTopos_sheavesOfSpace (ULift.{u + 1} (ULift.{u} PseudoSphere))
  let := hY.connectivityAmbient.quasicategory
  hY.not_forall_exists_isNConnective_top_map_areHomotopic
    hypercompletion_sheavesOfSpace_pseudoSphere_ne_top

end HigherToposTheoryExamples.InfinityConnectiveLocalizations

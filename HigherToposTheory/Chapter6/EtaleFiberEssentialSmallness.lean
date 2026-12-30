module

public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
public import HigherToposTheory.Chapter6.SliceClassifyingTopos

import HigherToposTheory.Chapter2.PathSpaceTruncation
import HigherToposTheory.Chapter3.SharpCategoricalEquivalences
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter7.InfinityToposConnectivity

/-!
# Essential smallness of homotopy fibers for étale geometric morphisms (HTT Remark 6.3.5.26)

[HTT Remark 6.3.5.26](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=648) (April 9, 2017,
printed p. 630) asserts that the converse to HTT Lemma 6.3.5.25 holds: if `α : F ⟶ G` is a
morphism in `Shv̂(LTop^op)` where `G ≃ e_X` is representable by an ∞-topos `X` and `F ≃ e_{X/U}` is
representable by an ∞-topos étale over `X`, then:
1. `α` is universal (HTT Definition 6.3.5.22), and
2. for every ∞-topos `Z`, the homotopy fibers of `F(Z) ⟶ G(Z)` are essentially small.

Because `LTop` and `Shv̂(LTop^op)` are not yet mounted globally on `main`, we prove condition (2)
unconditionally at the level of inverse-image functor categories `Fun*(X_{/U}, Z) ⟶ Fun*(X, Z)`
(`exists_leftFibration_essentiallySmallFibers_inverseImageRestriction_slice`), combining:
- HTT Corollary 6.3.5.6 (`exists_leftFibration_inverseImageRestriction_slice`), which factors
  `Fun*(X_{/U}, Z) ⟶ Fun*(X, Z)` as a categorical equivalence followed by a left fibration whose
  fiber over `φ` is equivalent to the mapping space `cylinderMappingFiber t (φ(U))`, and
- local `u`-smallness of every ∞-topos `Z` (`isLocallySmallQuasicategory_of_isInfinityTopos`).
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (cylinderMappingFiber)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Every strict cylinder mapping space `cylinderMappingFiber x y` in an ∞-topos `Z` in
`SSet.{u + 1}` is essentially `u`-small. -/
theorem isEssentiallySmallSpace_cylinderMappingFiber_of_isInfinityTopos {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) (x y : Z _⦋0⦌) :
    IsEssentiallySmallSpace.{u} (cylinderMappingFiber x y) := by
  have : Z.Quasicategory := hZ.connectivityAmbient.quasicategory
  obtain ⟨K, hKs, hKk, f, hf⟩ :=
    InfinityToposIsSemitopos.isLocallySmallQuasicategory_of_isInfinityTopos hZ x y
  exact ⟨K, hKs, hKk, f ≫ rightMappingSpaceToCylinderMappingFiber x y,
    simplicialGeometricWeakEquivalences.comp_mem _ _ hf
      (rightMappingSpaceToCylinderMappingFiber_geometricWeakEquivalence x y)⟩

/-- **Condition (2) of HTT Remark 6.3.5.26 (converse to Lemma 6.3.5.25).**
Let `X` be an ∞-topos in `SSet.{u + 1}`, `U : X _⦋0⦌`, and `π : X_{/U} ⟶ X` an étale geometric
morphism (so `π_! ⊣ π^*`). Then for every ∞-topos `Z` in `SSet.{u + 1}`, the induced restriction
map `Fun*(X_{/U}, Z) ⟶ Fun*(X, Z)` factors as a categorical equivalence `c` followed by a left
fibration `q : E ⟶ Fun*(X, Z)` whose fiber over every `φ : Fun*(X, Z)` is an essentially
`u`-small space (`IsEssentiallySmallSpace.{u}`). -/
theorem exists_leftFibration_essentiallySmallFibers_inverseImageRestriction_slice
    {X Z : SSet.{u + 1}} {U : X _⦋0⦌}
    [(simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (hπ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage)
    (hZ : IsInfinityTopos.{u, u + 1} Z) :
    ∃ (E : SSet.{u + 1}) (c : (inverseImageFunctors
        (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) Z : SSet.{u + 1}) ⟶ E)
      (q : E ⟶ (inverseImageFunctors X Z : SSet.{u + 1})),
      categoricalEquivalences c ∧ IsLeftFibration q ∧
      c ≫ q = inverseImageRestriction (IsInverseImageFunctor.of_geometricMorphism π) Z ∧
      ∀ φ : (inverseImageFunctors X Z : SSet.{u + 1}) _⦋0⦌,
        IsEssentiallySmallSpace.{u}
          (pullback q (SSet.const φ : (Δ[0] : SSet.{u + 1}) ⟶ _)) := by
  obtain ⟨E, c, q, hc, hq, hfac, hfib⟩ :=
    exists_leftFibration_inverseImageRestriction_slice hX π hπ hZ
  obtain ⟨t, ht⟩ := hZ.connectivityAmbient.exists_isFinal
  refine ⟨E, c, q, hc, hq, hfac, fun φ ↦ ?_⟩
  obtain ⟨d, hd⟩ := hfib φ t ht
  obtain ⟨K, hKs, hKk, f, hf⟩ :=
    isEssentiallySmallSpace_cylinderMappingFiber_of_isInfinityTopos hZ t
      ((inverseImageEvaluation U Z).app (op ⦋0⦌) φ)
  exact ⟨K, hKs, hKk, f ≫ d,
    simplicialGeometricWeakEquivalences.comp_mem _ _ hf
      (simplicialGeometricWeakEquivalences_of_categoricalEquivalences hd)⟩

end

end HigherToposTheory

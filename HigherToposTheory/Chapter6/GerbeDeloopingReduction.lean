module

public import HigherToposTheory.Chapter6.InfinityToposTruncations
public import HigherToposTheory.Chapter6.SliceEssentialImageReduction
public import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity

import HigherToposTheory.Chapter6.LocalizationPrecomposition

/-!
# HTT Proposition 6.3.6.6 relative to gerbe delooping

The printed proof of
[HTT Proposition 6.3.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=655)
(April 9, 2017, printed pp. 637–638) uses two inputs from the source ∞-topos `X`:

1. truncations `X → τ≤(n - 1) X` with `n`-connective units, and
2. the delooping of an `n`-gerbe over a point slice `X_{/U}` (Proposition 7.2.1.13 and
   Theorem 7.2.2.26): an `n`-truncated object `X` of `X_{/U}` that is `n`-connective over
   the final object is the fiber of a pullback square `X → 1, 1 → K` with `K`
   `(n + 1)`-truncated and `2`-connective over `1`.

This module discharges the first input for every ∞-topos
(`IsInfinityTopos.exists_truncation_edge_pred`, from
`IsInfinityTopos.exists_isLocalizationMorphism_truncated`)
and packages the second as the property `HasGerbeDelooping X`, the gerbe-delooping boundary.
The theorem `GeometricMorphism.essSurj_truncated_of_hasGerbeDelooping` is HTT Proposition 6.3.6.6
relative to the gerbe-delooping boundary: it applies to every geometric morphism whose source
satisfies `HasGerbeDelooping`. That property is not proved here for any ∞-topos, so the
full proposition is not claimed.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The gerbe-delooping boundary: gerbe delooping in point slices, the consequence of HTT
Proposition 7.2.1.13 and Theorem 7.2.2.26 used in the proof of HTT Proposition 6.3.6.6.
For every `k ≥ 2` and every `(k - 1)`-truncated object `u` of `X`, every `k`-truncated object `x'` of `X_{/u}` with a
`k`-connective morphism to a final object is the fiber of a pullback square whose other source
corners are final and whose apex is `(k + 1)`-truncated and `2`-connective over a final object. -/
def HasGerbeDelooping (X : SSet.{u + 1}) : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (u : X _⦋0⦌), IsTruncatedObject ((k : ℤ) - 1) u →
    let Xu := simplicialOvercategory (SSet.const u : (Δ[0] : SSet.{u + 1}) ⟶ X)
    ∀ (x' : Xu _⦋0⦌) (t' : Xu _⦋0⦌) (q : Edge x' t'),
      IsFinal Xu t' →
      IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) q →
      IsTruncatedObject (k : ℤ) x' →
      ∃ (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Xu),
        IsPullbackSquare σ ∧
        Nonempty (HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) ≅
          HomotopyCategory.mk x') ∧
        IsFinal Xu (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
        IsFinal Xu (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧
        IsTruncatedObject ((k : ℤ) + 1) (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) ∧
        ∃ s : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))
            (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)),
          IsNConnective (2 : WithBot (WithTop ℕ)) s

/-- Every ∞-topos has `(k - 1)`-truncations with `k`-connective units, in the form used by
`GeometricMorphism.essSurj_truncated_of_truncation_and_delooping`. -/
theorem IsInfinityTopos.exists_truncation_edge_pred {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (k : ℕ) (hk : 2 ≤ k) (x : X _⦋0⦌) :
    ∃ (u : X _⦋0⦌) (η : Edge x u),
      IsTruncatedObject ((k : ℤ) - 1) u ∧
      IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) η := by
  let := hX.connectivityAmbient.quasicategory
  obtain ⟨u, η, hτ, hη⟩ :=
    hX.exists_isLocalizationMorphism_truncated (n := (k : ℤ) - 1) (by omega) x
  refine ⟨u, η, ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ η).1 hτ).1, ?_⟩
  rwa [sub_add_cancel, connectivityDegreeOfInt_natCast] at hη

/-- **HTT Proposition 6.3.6.6, relative to the gerbe-delooping boundary.** Let
`f : X → Y` be a geometric morphism of ∞-topoi whose inverse image is fully faithful and
essentially surjective on `1`-truncated objects. If `X` has gerbe delooping in point slices
(`HasGerbeDelooping X`, supplied in the source by Proposition 7.2.1.13 and Theorem 7.2.2.26),
then the inverse image is essentially surjective on `n`-truncated objects for every `n`.
The boundary `HasGerbeDelooping X` remains an explicit hypothesis. -/
theorem GeometricMorphism.essSurj_truncated_of_hasGerbeDelooping
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} X Y)
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss1 : ∀ x : X _⦋0⦌, IsTruncatedObject 1 x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x))
    (hDeloop : HasGerbeDelooping X)
    (n : ℤ) (x : X _⦋0⦌) (hx : IsTruncatedObject n x) :
    (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x) :=
  f.essSurj_truncated_of_truncation_and_delooping hFF hEss1
    (fun k hk ↦ f.sourceTopos.exists_truncation_edge_pred k hk) hDeloop n x hx

end

end HigherToposTheory

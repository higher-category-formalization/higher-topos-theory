module

public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter5.TruncationLeftExactComparison

import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.InfinityToposTruncationAmbient
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity

/-!
# Geometric morphisms preserve truncations

[HTT Proposition 6.3.1.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=620), April 2017,
printed p. 602. Let `f_* : X ⟶ Y` be a geometric morphism of ∞-topoi with left adjoint `f^*`.

1. Both `f^*` and `f_*` carry `k`-truncated objects to `k`-truncated objects and `k`-truncated
   morphisms to `k`-truncated morphisms. Both functors are left exact, so this is
   [HTT Proposition 5.5.6.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=514). The
   statements hold for every integer `k`, in particular for every `k ≥ -2`.
2. There is a canonical equivalence `f^* ∘ τ≤k^Y ≃ τ≤k^X ∘ f^*`. This is
   [HTT Proposition 5.5.6.28](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=518), and the
   right adjoint it needs is the given `f_*`.

## Main results

- `GeometricMorphism.isTruncatedObject_inverseImage`,
  `GeometricMorphism.isTruncatedObject_pushforward`,
  `GeometricMorphism.isTruncatedMorphism_inverseImage`,
  `GeometricMorphism.isTruncatedMorphism_pushforward`: the first assertion.
- `GeometricMorphism.areHomotopic_truncation_inverseImage`: the equivalence of functors
  `τ≤k^X ∘ f^* ≃ τ≤k f^* ∘ τ≤k^Y` for given `k`-truncation reflections, where
  `τ≤k f^* : τ≤k Y ⟶ τ≤k X` is the restriction of `f^*`.
- `GeometricMorphism.areHomotopic_truncation_inverseImage_ι`: the same equivalence in `X`.
- `GeometricMorphism.exists_truncation_inverseImage`: for `k ≥ -2` the truncation reflections
  exist (HTT Proposition 5.5.6.18 for ∞-topoi, in every ambient universe:
  `IsInfinityTopos.isReflectiveSubcategory_truncated_anyUniverse`), so the comparison needs no
  hypothesis.
- `GeometricMorphism.existsUnique_truncationComparison_inverseImage`: the canonical equivalence.
  For units `uX` and `uY` of the truncation reflections, there is a unique morphism
  `φ : τ≤k^X ∘ f^* ⟶ τ≤k f^* ∘ τ≤k^Y` of `ho Fun(Y, τ≤k X)` compatible with the units, and it is
  an isomorphism.
- `GeometricMorphism.exists_truncationComparison_inverseImage`: the canonical equivalence for
  `k ≥ -2`, with the truncation reflections and their units supplied.

## Scope

All statements hold for a geometric morphism `GeometricMorphism.{u, v}` of ∞-topoi in an
arbitrary ambient universe `max (u + 1) v`, the printed setting being `v = u + 1`.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

namespace GeometricMorphism

section

variable {X Y : SSet.{max (u + 1) v}} (f : GeometricMorphism.{u, v} X Y)

/-- The pushforward of a geometric morphism is left exact, as a right adjoint. -/
theorem isLeftExact_pushforward : IsLeftExact f.pushforward :=
  f.adjunction.isLeftExact_right (IsInfinityTopos.admitsFiniteColimits_op f.sourceTopos)

/-- **HTT Proposition 6.3.1.9**, first assertion for objects and the inverse image. The inverse
image carries `k`-truncated objects to `k`-truncated objects. -/
theorem isTruncatedObject_inverseImage (k : ℤ) (y : Y _⦋0⦌) (hy : IsTruncatedObject k y) :
    IsTruncatedObject k (f.inverseImage.app (op ⦋0⦌) y) := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  exact f.leftExact.preservesTruncatedObjects
    (IsInfinityTopos.admitsFiniteColimits_op f.targetTopos) k y hy

/-- **HTT Proposition 6.3.1.9**, first assertion for objects and the pushforward. The pushforward
carries `k`-truncated objects to `k`-truncated objects. -/
theorem isTruncatedObject_pushforward (k : ℤ) (x : X _⦋0⦌) (hx : IsTruncatedObject k x) :
    IsTruncatedObject k (f.pushforward.app (op ⦋0⦌) x) := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  exact f.isLeftExact_pushforward.preservesTruncatedObjects
    (IsInfinityTopos.admitsFiniteColimits_op f.sourceTopos) k x hx

variable [X.Quasicategory] [Y.Quasicategory]

/-- **HTT Proposition 6.3.1.9**, first assertion for morphisms and the inverse image. The inverse
image carries `k`-truncated morphisms to `k`-truncated morphisms. -/
theorem isTruncatedMorphism_inverseImage (k : ℤ) {a b : Y _⦋0⦌} (e : Edge a b)
    (he : IsTruncatedMorphism k e) : IsTruncatedMorphism k (e.map f.inverseImage) :=
  IsLeftExact.isTruncatedMorphism_map f.leftExact (fun K _ p ↦
    admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      (IsInfinityTopos.admitsFiniteColimits_op f.targetTopos) K p) k e he

/-- **HTT Proposition 6.3.1.9**, first assertion for morphisms and the pushforward. The
pushforward carries `k`-truncated morphisms to `k`-truncated morphisms. -/
theorem isTruncatedMorphism_pushforward (k : ℤ) {a b : X _⦋0⦌} (e : Edge a b)
    (he : IsTruncatedMorphism k e) : IsTruncatedMorphism k (e.map f.pushforward) :=
  IsLeftExact.isTruncatedMorphism_map f.isLeftExact_pushforward (fun K _ p ↦
    admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      (IsInfinityTopos.admitsFiniteColimits_op f.sourceTopos) K p) k e he

/-- **HTT Proposition 6.3.1.9**, second assertion. Let `RX : X ⟶ τ≤k X` and `RY : Y ⟶ τ≤k Y` be
left adjoint to the inclusions. Then `RX ∘ f^*` is equivalent to `τ≤k f^* ∘ RY`, where
`τ≤k f^*` is the restriction of the inverse image to the `k`-truncated objects. -/
theorem areHomotopic_truncation_inverseImage {k : ℤ}
    {RX : X ⟶ (truncatedObjects k X : SSet.{max (u + 1) v})}
    {RY : Y ⟶ (truncatedObjects k Y : SSet.{max (u + 1) v})}
    (hRX : IsQuasicategoryLeftAdjoint RX (truncatedObjects k X).ι)
    (hRY : IsQuasicategoryLeftAdjoint RY (truncatedObjects k Y).ι) :
    AreHomotopic (f.inverseImage ≫ RX)
      (RY ≫ truncatedObjectsMap f.inverseImage k (f.isTruncatedObject_inverseImage k)) :=
  f.leftExact.areHomotopic_truncation_comp f.adjunction
    (IsInfinityTopos.admitsFiniteColimits_op f.targetTopos)
    (IsInfinityTopos.admitsFiniteColimits_op f.sourceTopos) hRY hRX

/-- **HTT Proposition 6.3.1.9**, second assertion in the ambient ∞-topos: `ι ∘ RX ∘ f^*` is
equivalent to `f^* ∘ ι ∘ RY`. -/
theorem areHomotopic_truncation_inverseImage_ι {k : ℤ}
    {RX : X ⟶ (truncatedObjects k X : SSet.{max (u + 1) v})}
    {RY : Y ⟶ (truncatedObjects k Y : SSet.{max (u + 1) v})}
    (hRX : IsQuasicategoryLeftAdjoint RX (truncatedObjects k X).ι)
    (hRY : IsQuasicategoryLeftAdjoint RY (truncatedObjects k Y).ι) :
    AreHomotopic (f.inverseImage ≫ RX ≫ (truncatedObjects k X).ι)
      (RY ≫ (truncatedObjects k Y).ι ≫ f.inverseImage) :=
  f.leftExact.areHomotopic_truncation_comp_ι f.adjunction
    (IsInfinityTopos.admitsFiniteColimits_op f.targetTopos)
    (IsInfinityTopos.admitsFiniteColimits_op f.sourceTopos) hRY hRX

/-- **HTT Proposition 6.3.1.9**, second assertion, the canonical equivalence. Let `uX` and `uY` be
units of `k`-truncation reflections `RX ⊣ ι` and `RY ⊣ ι`. There is a unique morphism
`φ : RX ∘ f^* ⟶ τ≤k f^* ∘ RY` of `ho Fun(Y, τ≤k X)` compatible with the truncation units: the unit
`f^* ⟶ ι ∘ RX ∘ f^*` of `X` at `f^*`, followed by `ι ∘ φ`, is `f^*` applied to `uY`. This `φ` is
an isomorphism. -/
theorem existsUnique_truncationComparison_inverseImage {k : ℤ}
    {RX : X ⟶ (truncatedObjects k X : SSet.{max (u + 1) v})}
    {RY : Y ⟶ (truncatedObjects k Y : SSet.{max (u + 1) v})}
    {uX : AdjunctionUnitTransformation RX (truncatedObjects k X).ι} (huX : uX.IsUnit)
    {uY : AdjunctionUnitTransformation RY (truncatedObjects k Y).ι} (huY : uY.IsUnit) :
    ∃! φ : functorHomotopyObj (f.inverseImage ≫ RX) ⟶
        functorHomotopyObj
          (RY ≫ truncatedObjectsMap f.inverseImage k (f.isTruncatedObject_inverseImage k)),
      (natTransHom (uX.along f.inverseImage) ≫
          natTransWhiskerRight (truncatedObjects k X).ι rfl rfl φ =
        natTransWhiskerRight f.inverseImage (Category.id_comp _)
          (truncation_comp_ι_eq f.inverseImage _ RY) (natTransHom uY)) ∧ IsIso φ :=
  f.leftExact.existsUnique_truncationComparison_isIso f.adjunction
    (IsInfinityTopos.admitsFiniteColimits_op f.targetTopos)
    (IsInfinityTopos.admitsFiniteColimits_op f.sourceTopos) huY huX

end

/-- **HTT Proposition 6.3.1.9.** For `k ≥ -2` the two ∞-topoi have `k`-truncation reflections
`RX` and `RY`, and `RX ∘ f^*` is equivalent to `τ≤k f^* ∘ RY`. -/
theorem exists_truncation_inverseImage {X Y : SSet.{max (u + 1) v}} [X.Quasicategory]
    [Y.Quasicategory] (f : GeometricMorphism.{u, v} X Y) {k : ℤ} (hk : -2 ≤ k) :
    ∃ (RX : X ⟶ (truncatedObjects k X : SSet.{max (u + 1) v}))
      (RY : Y ⟶ (truncatedObjects k Y : SSet.{max (u + 1) v})),
      IsQuasicategoryLeftAdjoint RX (truncatedObjects k X).ι ∧
        IsQuasicategoryLeftAdjoint RY (truncatedObjects k Y).ι ∧
          AreHomotopic (f.inverseImage ≫ RX)
            (RY ≫ truncatedObjectsMap f.inverseImage k (f.isTruncatedObject_inverseImage k)) := by
  obtain ⟨RX, hRX⟩ := f.sourceTopos.isReflectiveSubcategory_truncated_anyUniverse hk
  obtain ⟨RY, hRY⟩ := f.targetTopos.isReflectiveSubcategory_truncated_anyUniverse hk
  exact ⟨RX, RY, hRX, hRY, f.areHomotopic_truncation_inverseImage hRX hRY⟩

/-- **HTT Proposition 6.3.1.9**, the canonical equivalence. For `k ≥ -2` the two ∞-topoi have
`k`-truncation reflections `RX` and `RY` with units `uX` and `uY`, and there is a unique
isomorphism `φ : RX ∘ f^* ⟶ τ≤k f^* ∘ RY` of `ho Fun(Y, τ≤k X)` compatible with the truncation
units. -/
theorem exists_truncationComparison_inverseImage {X Y : SSet.{max (u + 1) v}} [X.Quasicategory]
    [Y.Quasicategory] (f : GeometricMorphism.{u, v} X Y) {k : ℤ} (hk : -2 ≤ k) :
    ∃ (RX : X ⟶ (truncatedObjects k X : SSet.{max (u + 1) v}))
      (RY : Y ⟶ (truncatedObjects k Y : SSet.{max (u + 1) v}))
      (uX : AdjunctionUnitTransformation RX (truncatedObjects k X).ι)
      (uY : AdjunctionUnitTransformation RY (truncatedObjects k Y).ι),
      uX.IsUnit ∧ uY.IsUnit ∧
        ∃! φ : functorHomotopyObj (f.inverseImage ≫ RX) ⟶
            functorHomotopyObj
              (RY ≫ truncatedObjectsMap f.inverseImage k (f.isTruncatedObject_inverseImage k)),
          (natTransHom (uX.along f.inverseImage) ≫
              natTransWhiskerRight (truncatedObjects k X).ι rfl rfl φ =
            natTransWhiskerRight f.inverseImage (Category.id_comp _)
              (truncation_comp_ι_eq f.inverseImage _ RY) (natTransHom uY)) ∧ IsIso φ := by
  obtain ⟨RX, hRX⟩ := f.sourceTopos.isReflectiveSubcategory_truncated_anyUniverse hk
  obtain ⟨RY, hRY⟩ := f.targetTopos.isReflectiveSubcategory_truncated_anyUniverse hk
  let : (truncatedObjects k X : SSet.{max (u + 1) v}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (truncatedObjects k Y : SSet.{max (u + 1) v}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨uX, huX⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hRX
  obtain ⟨uY, huY⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hRY
  exact ⟨RX, RY, uX, uY, huX, huY, f.existsUnique_truncationComparison_inverseImage huX huY⟩

end GeometricMorphism

end HigherToposTheory

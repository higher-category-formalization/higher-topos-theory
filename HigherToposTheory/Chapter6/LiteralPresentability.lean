module

public import HigherToposTheory.Chapter5.PresentableFibrations
public import HigherToposTheory.Chapter5.PresheafPresentabilityUniversal
public import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
public import HigherToposTheory.Chapter6.LiteralAccessibility
public import HigherToposTheory.Chapter6.SemitoposSlices

import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter6.SliceTopoi

/-!
# Presentable fibrations and semitopoi with the literal definition of presentability

An ∞-category is presentable if it is accessible and admits small colimits, [HTT Definition
5.5.0.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=474), and it is accessible if it is
equivalent to `Ind_κ(C₀)` for a small ∞-category `C₀` and a regular cardinal `κ`, [HTT Definition
5.4.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=441). The modules on presentable
fibrations, presheaves and semitopoi use `IsPresentableQuasicategory` instead, where accessibility
has the form of HTT Proposition 5.4.2.2 (3). By `isPresentableQuasicategory_iff_isIndAccessible`
both notions agree for ∞-categories in `SSet.{u + 1}`, where small means `u`-small. Here we restate
the definitions and results with the literal notion.

* `PresentableFibrations.isPresentableFibration_iff_isIndAccessible`: [HTT Definition
  5.5.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=485).
* `isIndAccessible_and_admitsSmallColimits_printedPresheaves` and
  `categoricalEquivalences_printedYonedaRestriction_of_isIndAccessible`: `P(S)` is presentable, and
  functors `P(S) ⟶ D` that preserve small colimits are the same as functors `S ⟶ D` if `D` is
  presentable, see [HTT Remark
  5.5.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=486).
* `isSemitopos_iff_isIndAccessible`: [HTT Definition
  6.2.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=604). The Book has two copies of this
  definition, which agree by `isSemitopos_iff_infinityToposIsSemitopos`.
* `IsInfinityTopos.isSemitopos`: HTT Remark 6.2.3.2 for `IsSemitopos`. With the previous theorem and
  `IsSemitopos.simplicialOvercategory` this gives Remarks 6.2.3.2 and 6.2.3.3 with the literal
  definition, see `IsInfinityTopos.isIndAccessible_and_universal_and_effective` and
  `IsSemitopos.isIndAccessible_and_universal_and_effective_simplicialOvercategory`.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-! ### Presentable fibrations -/

namespace PresentableFibrations

/-- **HTT Definition 5.5.3.2.** A map `p` is a presentable fibration if and only if it is a
Cartesian and a coCartesian fibration and each fiber is accessible in the sense of HTT Definition
5.4.2.1 and admits small colimits. -/
theorem isPresentableFibration_iff_isIndAccessible {X S : SSet.{u + 1}} (p : X ⟶ S) :
    IsPresentableFibration.{u, u + 1} p ↔
      IsCartesianFibration p ∧ IsCocartesianFibration p ∧
        ∀ s : S _⦋0⦌, IsIndAccessible.{u} (strictFiber p s) ∧
          AdmitsSmallColimits.{u, u + 1} (strictFiber p s) := by
  have key (h : IsCartesianFibration p) (s : S _⦋0⦌) :
      IsPresentableQuasicategory.{u, u + 1} (strictFiber p s) ↔
        IsIndAccessible.{u} (strictFiber p s) ∧
          AdmitsSmallColimits.{u, u + 1} (strictFiber p s) := by
    let : InnerFibration (pullback.snd p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s)) :=
      (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback p _)
        ((innerFibration_iff p).1 h.innerFibration))
    let : (strictFiber p s).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd p (SSet.const s))
    exact isPresentableQuasicategory_iff_isIndAccessible
  exact ⟨fun h ↦ ⟨h.1, h.2, fun s ↦ (key h.1 s).1 (h.3 s)⟩,
    fun ⟨h, h', hs⟩ ↦ ⟨h, h', fun s ↦ (key h s).2 (hs s)⟩⟩

end PresentableFibrations

/-! ### Presheaves -/

/-- **HTT Remark 5.5.3.7, the first assertion.** The ∞-category of presheaves on a small simplicial
set is accessible in the sense of HTT Definition 5.4.2.1 and admits small colimits. -/
theorem isIndAccessible_and_admitsSmallColimits_printedPresheaves (S : SSet.{u}) :
    IsIndAccessible.{u} (printedPresheaves S) ∧
      AdmitsSmallColimits.{u, u + 1} (printedPresheaves S) :=
  isPresentableQuasicategory_iff_isIndAccessible.1
    (PresheafPresentabilityUniversal.isPresentableQuasicategory_printedPresheaves S)

/-- Let `D` be accessible in the sense of HTT Definition 5.4.2.1 with small colimits. Composition
with the Yoneda embedding is an equivalence from the functors `P(S) ⟶ D` that preserve small
colimits to all functors `S ⟶ D`. This is HTT Theorem 5.1.5.6 as used in HTT Remark 5.5.3.7. -/
theorem categoricalEquivalences_printedYonedaRestriction_of_isIndAccessible (S : SSet.{u})
    {D : SSet.{u + 1}} [D.Quasicategory] (hD : IsIndAccessible.{u} D)
    (hD' : AdmitsSmallColimits.{u, u + 1} D) :
    categoricalEquivalences (PresheafUniversalProperty.yonedaRestriction S D) :=
  PresheafPresentabilityUniversal.categoricalEquivalences_printedYonedaRestriction_of_isPresentable
    S (isPresentableQuasicategory_iff_isIndAccessible.2 ⟨hD, hD'⟩)

/-! ### Semitopoi -/

/-- The two definitions of semitopoi in the Book agree. -/
theorem isSemitopos_iff_infinityToposIsSemitopos {X : SSet.{v}} :
    IsSemitopos.{u, v} X ↔ InfinityToposIsSemitopos.IsSemitopos.{u, v} X :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2, h.3⟩⟩

/-- **HTT Definition 6.2.3.1.** An ∞-category `X` is a semitopos if and only if it is accessible in
the sense of HTT Definition 5.4.2.1, admits small colimits, these are universal, and the underlying
groupoid of the Čech nerve of every morphism is effective. -/
theorem isSemitopos_iff_isIndAccessible {X : SSet.{u + 1}} [X.Quasicategory] :
    IsSemitopos.{u, u + 1} X ↔
      (IsIndAccessible.{u} X ∧ AdmitsSmallColimits.{u, u + 1} X) ∧
        HasSmallUniversalColimits.{u + 1, u} X ∧
          ∀ {a b : X _⦋0⦌} (f : SSet.Edge a b) (V : AugmentedSimplicialObjectIn X),
            IsCechNerveOf V f → IsEffectiveGroupoid V.forget :=
  ⟨fun h ↦ ⟨isPresentableQuasicategory_iff_isIndAccessible.1 h.1, h.2, h.3⟩,
    fun h ↦ ⟨isPresentableQuasicategory_iff_isIndAccessible.2 h.1, h.2.1, h.2.2⟩⟩

/-- **HTT Remark 6.2.3.2.** Every ∞-topos is a semitopos. -/
theorem IsInfinityTopos.isSemitopos {X : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X) :
    IsSemitopos.{u, max (u + 1) v} X :=
  isSemitopos_iff_infinityToposIsSemitopos.2
    (InfinityToposIsSemitopos.isSemitopos_of_isInfinityTopos hX)

/-- **HTT Remark 6.2.3.2** with the literal definitions: every ∞-topos satisfies the conditions of
HTT Definition 6.2.3.1. -/
theorem IsInfinityTopos.isIndAccessible_and_universal_and_effective {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    (IsIndAccessible.{u} X ∧ AdmitsSmallColimits.{u, u + 1} X) ∧
      HasSmallUniversalColimits.{u + 1, u} X ∧
        ∀ {a b : X _⦋0⦌} (f : SSet.Edge a b) (V : AugmentedSimplicialObjectIn X),
          IsCechNerveOf V f → IsEffectiveGroupoid V.forget :=
  have : X.Quasicategory := IsInfinityTopos.quasicategory_ambient.{u, u + 1} hX
  isSemitopos_iff_isIndAccessible.1 (IsInfinityTopos.isSemitopos.{u, u + 1} hX)

/-- **HTT Remark 6.2.3.3** with the literal definition in the conclusion: if `X` is a semitopos,
then the overcategory `X_{/x}` satisfies the conditions of HTT Definition 6.2.3.1 for every object
`x`. The hypothesis is also equivalent to the literal one, by `isSemitopos_iff_isIndAccessible`. -/
theorem IsSemitopos.isIndAccessible_and_universal_and_effective_simplicialOvercategory
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsSemitopos.{u, u + 1} X) (x : X _⦋0⦌) :
    let Y := HigherToposTheory.simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)
    (IsIndAccessible.{u} Y ∧ AdmitsSmallColimits.{u, u + 1} Y) ∧
      HasSmallUniversalColimits.{u + 1, u} Y ∧
        ∀ {a b : Y _⦋0⦌} (f : SSet.Edge a b) (V : AugmentedSimplicialObjectIn Y),
          IsCechNerveOf V f → IsEffectiveGroupoid V.forget :=
  have := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)
  isSemitopos_iff_isIndAccessible.1 (hX.simplicialOvercategory x)

end HigherToposTheory

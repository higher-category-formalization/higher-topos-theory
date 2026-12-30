module

public import HigherToposTheory.Chapter6.FilteredToposCartesianSections
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter6.SliceTopoi

/-!
# HTT Proposition 6.3.3.5 over an arbitrary filtered partially ordered set

This module assembles
[HTT Proposition 6.3.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=624)
(April 9, 2017, printed pp. 606–607) over an arbitrary `u`-small filtered partially ordered set:

> Let `A` be a (small) filtered partially ordered set, let `p : X → N(A)` be a topos fibration,
> and let `Y ⊆ Map_{N(A)}(N(A), X)` be the full subcategory spanned by the Cartesian sections of
> `p`. For each `α ∈ A`, the evaluation map `π_* : Y → X_α` is a geometric morphism of ∞-topoi.

(The printed statement writes `p : X → N(A)^op` and omits "topos fibration"; the proof uses a
topos fibration `p : X → N(A)`, as recorded in the ledger.)

`FilteredToposEvaluation.exists_geometricMorphism_cartesianSectionsEvaluation_of_localization`
reduces the statement to the conclusion of HTT Proposition 6.3.3.3 on `UpperSet α`, and
`FilteredToposCartesianSections` proves the localization half of that conclusion unconditionally.
The remaining input is that `Y` is an ∞-topos. In the source this is the combination of
Proposition 6.3.3.3 with HTT Lemma 6.3.3.2 (the ∞-category of sections of a topos fibration over
a small simplicial set is an ∞-topos).

* `IsInfinityTopos.cartesianSections_upperSet`: if `Y` is an ∞-topos, so is the ∞-category of
  Cartesian sections of the restriction of `p` to `UpperSet α` (Corollary 3.3.3.2 through the
  cofinal restriction `trivialKanFibrations_cartesianSectionsRestriction_upperSet`).
* `exists_geometricMorphism_cartesianSectionsEvaluation_of_isInfinityTopos`: if `Y` is an
  ∞-topos, then `cartesianSectionsEvaluation p (nerveVertex α)` is the pushforward of a geometric
  morphism. No hypothesis on `UpperSet α` remains.
* `isInfinityTopos_cartesianSections_filtered`: the statement of HTT Lemma 6.3.3.2, taken as an
  explicit hypothesis for every topos fibration over a degreewise `u`-small simplicial set,
  implies that `Y` is an ∞-topos.
* `exists_geometricMorphism_cartesianSectionsEvaluation_filtered`: **HTT Proposition 6.3.3.5**
  at full scope, relative to the statement of HTT Lemma 6.3.3.2.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (sectionSpace)
open HigherToposTheory.FilteredToposCartesianSections
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-- If the ∞-category of Cartesian sections of a Cartesian fibration `p : X ⟶ nerve A` over a
directed partially ordered set is an ∞-topos, then so is the ∞-category of Cartesian sections of
the restriction of `p` to `UpperSet α`. The restriction map is a trivial Kan fibration
(HTT Corollary 3.3.3.2 applied to the cofinal inclusion `UpperSet α ⊆ A`). -/
theorem IsInfinityTopos.cartesianSections_upperSet
    {A : Type (max (u + 1) v)} [PartialOrder A] [IsDirected A (· ≤ ·)]
    {X : SSet.{max (u + 1) v}} {p : X ⟶ nerve A} (hp : IsCartesianFibration p) (α : A)
    (hY : IsInfinityTopos.{u, v} (cartesianSections p : SSet.{max (u + 1) v})) :
    IsInfinityTopos.{u, v}
      (cartesianSections (pullback.snd p (upperSetInclusion α)) : SSet.{max (u + 1) v}) := by
  let p' := pullback.snd p (upperSetInclusion α)
  let : InnerFibration p' :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p (upperSetInclusion α))
      hp).innerFibration
  let : (sectionSpace p' (𝟙 (nerve (UpperSet α)))).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p' (𝟙 _)
  let : (cartesianSections p' : SSet.{max (u + 1) v}).Quasicategory :=
    fullSubcategory_quasicategory _
  have htriv := trivialKanFibrations_cartesianSectionsRestriction_upperSet hp α
  exact hY.of_categoricalEquivalences
    (SSet.categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ htriv))

/-- **HTT Proposition 6.3.3.5, given that the Cartesian sections form an ∞-topos.**
Let `A` be a `u`-small directed partially ordered set, `α : A`, and `p : X ⟶ nerve A` a topos
fibration. If the ∞-category `cartesianSections p` of Cartesian sections of `p` is an ∞-topos,
then the literal evaluation
`cartesianSectionsEvaluation p (nerveVertex α) : cartesianSections p ⟶ pullback p (const α)` is
the pushforward of a geometric morphism of ∞-topoi. The localization half of HTT
Proposition 6.3.3.3 on `UpperSet α` is supplied by
`isReflectiveSubcategory_cartesianSections_filteredTopos`. -/
theorem exists_geometricMorphism_cartesianSectionsEvaluation_of_isInfinityTopos
    {A : Type (u + 1)} [PartialOrder A] [Small.{u} A] [IsDirected A (· ≤ ·)] (α : A)
    {X : SSet.{u + 1}} {p : X ⟶ nerve A} (hp : IsToposFibration.{u, u + 1} p)
    (hY : IsInfinityTopos.{u, u + 1} (cartesianSections p : SSet.{u + 1})) :
    ∃ g : GeometricMorphism.{u, u + 1} (cartesianSections p : SSet.{u + 1})
        (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex α))),
      g.pushforward = cartesianSectionsEvaluation p (nerveVertex α) := by
  let : Small.{u} (UpperSet α) := small_of_injective Subtype.val_injective
  let : Nonempty (UpperSet α) := ⟨⟨α, le_rfl⟩⟩
  let : IsDirected (UpperSet α) (· ≤ ·) :=
    ⟨fun a b ↦ by
      obtain ⟨c, hac, hbc⟩ := IsDirected.directed (r := (· ≤ ·)) a.val b.val
      exact ⟨⟨c, a.property.trans hac⟩, hac, hbc⟩⟩
  exact exists_geometricMorphism_cartesianSectionsEvaluation_of_localization α hp
    (hY.cartesianSections_upperSet hp.isCartesian α)
    (isReflectiveSubcategory_cartesianSections_filteredTopos (hp.pullback (upperSetInclusion α)))

/-- The nerve of a `u`-small partially ordered set is degreewise `u`-small. -/
private theorem small_nerve_of_small {A : Type (u + 1)} [PartialOrder A] [Small.{u} A] :
    FunctorToTypes.Small.{u} (nerve A) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{u} (ComposableArrows A n)
    exact small_of_injective (f := fun (x : ComposableArrows A n) (i : Fin (n + 1)) ↦ x.obj i)
      fun a b h ↦ ComposableArrows.ext (congrFun h) (by subsingleton)

/-- Relative to the statement of **HTT Lemma 6.3.3.2** (the ∞-category of sections of a topos
fibration over a degreewise `u`-small simplicial set is an ∞-topos), the ∞-category of Cartesian
sections of a topos fibration over a `u`-small filtered partially ordered set is an ∞-topos
(HTT Proposition 6.3.3.3 and Lemma 6.3.3.4). The hypothesis `hSections` is the literal
statement of Lemma 6.3.3.2. -/
theorem isInfinityTopos_cartesianSections_filtered
    (hSections : ∀ {X S : SSet.{u + 1}} [FunctorToTypes.Small.{u} S] {p : X ⟶ S},
      IsToposFibration.{u, u + 1} p → IsInfinityTopos.{u, u + 1} (sectionSpace p (𝟙 S)))
    {A : Type (u + 1)} [PartialOrder A] [Small.{u} A] [Nonempty A] [IsDirected A (· ≤ ·)]
    {X : SSet.{u + 1}} {p : X ⟶ nerve A} (hp : IsToposFibration.{u, u + 1} p) :
    IsInfinityTopos.{u, u + 1} (cartesianSections p : SSet.{u + 1}) := by
  let : FunctorToTypes.Small.{u} (nerve A) := small_nerve_of_small
  exact isInfinityTopos_cartesianSections_of_isInfinityTopos_sectionSpace hp (hSections hp)

/-- **HTT Proposition 6.3.3.5, relative to the statement of HTT Lemma 6.3.3.2.**
Let `A` be a `u`-small filtered partially ordered set, `α : A`, and `p : X ⟶ nerve A` a topos
fibration, and let `Y = cartesianSections p` be the ∞-category of Cartesian sections of `p`.
Assume the statement of HTT Lemma 6.3.3.2 (`hSections`). Then `Y` is an ∞-topos, and the literal
evaluation `cartesianSectionsEvaluation p (nerveVertex α) : Y ⟶ pullback p (const α)` is the
pushforward of a geometric morphism of ∞-topoi. -/
theorem exists_geometricMorphism_cartesianSectionsEvaluation_filtered
    (hSections : ∀ {X S : SSet.{u + 1}} [FunctorToTypes.Small.{u} S] {p : X ⟶ S},
      IsToposFibration.{u, u + 1} p → IsInfinityTopos.{u, u + 1} (sectionSpace p (𝟙 S)))
    {A : Type (u + 1)} [PartialOrder A] [Small.{u} A] [IsDirected A (· ≤ ·)] (α : A)
    {X : SSet.{u + 1}} {p : X ⟶ nerve A} (hp : IsToposFibration.{u, u + 1} p) :
    ∃ g : GeometricMorphism.{u, u + 1} (cartesianSections p : SSet.{u + 1})
        (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex α))),
      g.pushforward = cartesianSectionsEvaluation p (nerveVertex α) := by
  let : Nonempty A := ⟨α⟩
  exact exists_geometricMorphism_cartesianSectionsEvaluation_of_isInfinityTopos α hp
    (isInfinityTopos_cartesianSections_filtered hSections hp)

end

end HigherToposTheory

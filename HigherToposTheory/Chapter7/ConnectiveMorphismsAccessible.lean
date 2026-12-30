module

public import HigherToposTheory.Chapter5.AccessibleCoproducts
public import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.SlicePresentability

import HigherToposTheory.Chapter6.AccessibleDiagramCategories
import HigherToposTheory.Chapter6.AccessibleInvertedObjects
import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter7.HomotopyDimension
import HigherToposTheory.Chapter7.InfinityToposArrowTruncation
import HigherToposTheory.Chapter7.InfinityToposHypercompleteMorphisms

/-!
# The `n`-connective morphisms of an ∞-topos form an accessible ∞-category

[HTT Lemma 6.5.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=685) (April 9, 2017,
printed pp. 667-668). Let `X` be an ∞-topos, let `0 ≤ n ≤ ∞`, and let `D(n) ⊆ Fun(Δ¹, X)` be the
full subcategory on the `n`-connective morphisms. Then `D(n)` is an accessible subcategory of
`Fun(Δ¹, X)` and stable under small colimits. The source says "accessible subcategory of `X`" and
"colimits in `X`"; its proof shows that `Fun(Δ¹, X)` is meant.

In Lean `D(n)` is the full subcategory `fullSubcategory _ (rightClassArrowObjects
(connectiveEdges X n))`. Here `rightClassArrowObjects S` is the class of the objects of `Fun(Δ¹, X)`
given by the morphisms in `S`, for any class `S`.

## Main results

* `IsInfinityTopos.isIndAccessible_connectiveArrows`: `D(n)` is accessible in the sense of HTT
  Definition 5.4.2.1.
* `IsInfinityTopos.isAccessibleFunctor_connectiveArrows_ι`: the inclusion of `D(n)` is an accessible
  functor (HTT Definition 5.4.2.5). With the first result this says that `D(n)` is an accessible
  subcategory (HTT Definition 5.4.7.8).
* `IsInfinityTopos.isStableUnderSmallColimits_connectiveArrows`: `D(n)` is stable under small
  colimits in `Fun(Δ¹, X)`.
* `IsInfinityTopos.isPresentableQuasicategory_connectiveArrows`: so `D(n)` is presentable.

## Comparison with the source

The source uses the truncation of arrows `L`, for which `f` is `n`-connective if and only if `L f`
is an equivalence. The printed proof takes the `n`-truncated morphisms, but it has to take the
`(n - 1)`-truncated ones: the map from two points to one point is `0`-connective and `0`-truncated
and not an equivalence. It then writes `D(n)` as a homotopy fiber product and applies
HTT Proposition 5.4.6.6. For `n = ∞` it uses HTT Proposition 5.4.7.10; the union `⋃ D(m)` printed
there has to be the intersection of the `D(m)` over all finite `m`.

Here all `n` are treated at once: `f` is `n`-connective if and only if it is `m`-connective for all
finite `m ≤ n`, so `D(n)` consists of the objects of `Fun(Δ¹, X)` which a small family of accessible
functors sends to equivalences. Such objects form an accessible subcategory
(`isIndAccessible_fullSubcategory_and_isAccessibleFunctor_ι_of_isEquivalenceEdge`).
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- A morphism is `n`-connective if and only if it is `m`-connective for all finite `m ≤ n`. This
includes `n = ∞`, and `n = -1`, where the condition is empty. -/
theorem isNConnective_iff_forall_natCast_le {X : SSet.{u}} {x y : X _⦋0⦌} (f : Edge x y)
    (n : WithBot (WithTop ℕ)) :
    IsNConnective n f ↔ ∀ m : ℕ, ((m : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ n →
      IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) f := by
  refine ⟨fun h m hm ↦ h.mono hm, fun h ↦ ?_⟩
  induction n with
  | bot => exact isNConnective_bot f
  | coe n =>
    refine (isNConnective_coe_iff _ _).2 ⟨((isNConnective_coe_iff _ _).1
      (h 0 (by exact_mod_cast bot_le))).1, fun k hk ↦ ?_⟩
    have hk' : ((k + 1 : ℕ) : WithTop ℕ) ≤ n := by
      cases n with
      | top => exact le_top
      | coe n => exact WithTop.coe_le_coe.2 (Nat.succ_le_of_lt (WithTop.coe_lt_coe.1 hk))
    exact ((isNConnective_coe_iff _ _).1 (h (k + 1) (WithBot.coe_le_coe.2 hk'))).2 k
      (by exact_mod_cast k.lt_succ_self)

namespace IsInfinityTopos

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- The finite degrees `m ≤ n`. -/
private abbrev FiniteDegrees (n : WithBot (WithTop ℕ)) : Type u :=
  ULift.{u} {m : ℕ // ((m : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ n}

/-- The `n`-connective morphisms are the objects of `Fun(Δ¹, X)` which a small family of functors
sends to equivalences. The functors commute with small filtered colimits. -/
private theorem exists_truncationFunctors (hX : IsInfinityTopos.{u, u + 1} X)
    (n : WithBot (WithTop ℕ)) :
    ∃ M : FiniteDegrees.{u} n → ((ihom (Δ[1] : SSet.{u + 1})).obj X ⟶ (ihom Δ[1]).obj X),
      (∀ j, IsSmallKappaContinuous.{u + 1, u, u} (M j) Cardinal.aleph0.{u}) ∧
        ∀ f : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌,
          rightClassArrowObjects (connectiveEdges X n) (HomotopyCategory.mk f) ↔
            ∀ j, IsEquivalenceEdge (edgeOfArrowVertex ((M j).app (op ⦋0⦌) f)) := by
  have hn (j : FiniteDegrees.{u} n) : (-2 : ℤ) ≤ (j.down.1 : ℤ) - 1 := by lia
  choose L _ hLκ hL using fun j ↦ hX.exists_truncatedArrowReflector (hn j)
  refine ⟨fun j ↦ L j ≫ (fullSubcategory _ _).ι, fun j ↦ ⟨⟨(hLκ j).sourceQuasicategory,
    (hLκ j).isRegular, (hLκ j).exists_colimit⟩, (hLκ j).targetQuasicategory,
      (hLκ j).preserves_colimit⟩, fun f ↦ ?_⟩
  refine (isNConnective_iff_forall_natCast_le _ n).trans (Iff.trans ?_
    (ULift.forall.trans Subtype.forall).symm)
  refine forall₂_congr fun m hm ↦ ?_
  have h := hL ⟨m, hm⟩ (edgeOfArrowVertex f)
  rw [arrowVertex_edgeOfArrowVertex] at h
  refine Iff.trans (Eq.to_iff ?_) h
  have hd : connectivityDegreeOfInt ((m : ℤ) - 1 + 1) = ((m : WithTop ℕ) : WithBot (WithTop ℕ)) :=
    by simp
  exact congrArg (edgeOfArrowVertex f ∈ connectiveEdges X ·) hd.symm

/-- **HTT Lemma 6.5.2.7, stability under colimits.** The full subcategory of `Fun(Δ¹, X)` on the
`n`-connective morphisms of an ∞-topos `X` is stable under small colimits. -/
theorem isStableUnderSmallColimits_connectiveArrows (hX : IsInfinityTopos.{u, u + 1} X)
    (n : WithBot (WithTop ℕ)) :
    IsStableUnderSmallColimits.{u} (rightClassArrowObjects (connectiveEdges X n)) :=
  isStableUnderSmallColimits_iff.2 fun _ _ _ hc h ↦
    (hX.isSaturated_connectiveEdges n).colimit inferInstance hc h

/-- The ∞-category of morphisms of an ∞-topos is presentable. -/
private theorem isPresentableQuasicategory_arrows (hX : IsInfinityTopos.{u, u + 1} X) :
    IsPresentableQuasicategory.{u, u + 1} ((ihom (Δ[1] : SSet.{u + 1})).obj X) :=
  hX.isPresentableQuasicategory.finitePosetDiagrams _ (stdSimplexIsoULiftNerve 1)

private theorem connectiveArrows_accessible (hX : IsInfinityTopos.{u, u + 1} X)
    (n : WithBot (WithTop ℕ)) :
    IsIndAccessible.{u}
        (fullSubcategory _ (rightClassArrowObjects (connectiveEdges X n)) : SSet.{u + 1}) ∧
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
        (fullSubcategory _ (rightClassArrowObjects (connectiveEdges X n))).ι := by
  have : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory := quasicategory_ihom _ X
  have hA := isIndAccessible_iff.2 hX.isPresentableQuasicategory_arrows.1
  obtain ⟨M, hM, hMn⟩ := hX.exists_truncationFunctors n
  exact isIndAccessible_fullSubcategory_and_isAccessibleFunctor_ι_of_isEquivalenceEdge hA
    (fun _ ↦ isIndAccessible_iff.2 hX.isPresentableQuasicategory.1)
    (fun j ↦ ⟨AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2 hA, _, hM j⟩) hMn

/-- **HTT Lemma 6.5.2.7, accessibility.** The full subcategory of `Fun(Δ¹, X)` on the `n`-connective
morphisms of an ∞-topos `X` is accessible in the sense of HTT Definition 5.4.2.1: it is equivalent
to `Ind_κ(C₀)` for a small regular cardinal `κ` and a small ∞-category `C₀`. -/
theorem isIndAccessible_connectiveArrows (hX : IsInfinityTopos.{u, u + 1} X)
    (n : WithBot (WithTop ℕ)) :
    IsIndAccessible.{u}
      (fullSubcategory _ (rightClassArrowObjects (connectiveEdges X n)) : SSet.{u + 1}) :=
  (hX.connectiveArrows_accessible n).1

/-- **HTT Lemma 6.5.2.7, accessibility of the inclusion.** The inclusion into `Fun(Δ¹, X)` of the
full subcategory on the `n`-connective morphisms of an ∞-topos `X` is an accessible functor. So this
full subcategory is an accessible subcategory (HTT Definition 5.4.7.8). -/
theorem isAccessibleFunctor_connectiveArrows_ι (hX : IsInfinityTopos.{u, u + 1} X)
    (n : WithBot (WithTop ℕ)) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
      (fullSubcategory _ (rightClassArrowObjects (connectiveEdges X n))).ι :=
  (hX.connectiveArrows_accessible n).2

/-- The full subcategory of `Fun(Δ¹, X)` on the `n`-connective morphisms of an ∞-topos `X` is
presentable. HTT Lemma 6.5.2.7 states accessibility and stability under small colimits. -/
theorem isPresentableQuasicategory_connectiveArrows (hX : IsInfinityTopos.{u, u + 1} X)
    (n : WithBot (WithTop ℕ)) :
    IsPresentableQuasicategory.{u, u + 1}
      (fullSubcategory _ (rightClassArrowObjects (connectiveEdges X n)) : SSet.{u + 1}) := by
  have : (fullSubcategory _ (rightClassArrowObjects (connectiveEdges X n)) :
    SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  exact isPresentableQuasicategory_iff_isIndAccessible.2 ⟨hX.isIndAccessible_connectiveArrows n,
    IsStableUnderSmallColimits.admitsSmallColimits
      (hX.isStableUnderSmallColimits_connectiveArrows n) hX.isPresentableQuasicategory_arrows.2⟩

end IsInfinityTopos

end

end HigherToposTheory

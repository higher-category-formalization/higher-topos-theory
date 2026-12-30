module

public import HigherToposTheory.Chapter6.NToposSheafEquivalence
public import HigherToposTheory.Chapter6.EfficientGroupoidRelations
public import HigherToposTheory.Chapter6.NToposUniversalColimits
public import HigherToposTheory.Chapter6.TruncatedArrowSubcategories
public import HigherToposTheory.Chapter6.TruncatedLocalClasses

/-!
# Implications of HTT Theorem 6.4.1.5

[HTT Theorem 6.4.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=658)
(April 9, 2017, printed p. 640). Let `𝒳` be a presentable `∞`-category and let `0 ≤ n < ∞`.
The following conditions are equivalent:

1. There exist a small `n`-category `C` with finite limits, a Grothendieck topology on `C`, and an
   equivalence of `𝒳` with `Shv≤n−1(C)`.
2. There exist an `∞`-topos `𝒴` and an equivalence `𝒳 → τ≤n−1 𝒴`.
3. `𝒳` is an `n`-topos.
4. Colimits in `𝒳` are universal, `𝒳` is equivalent to an `n`-category, and the class of
   `(n − 2)`-truncated morphisms in `𝒳` is local.
5. Colimits in `𝒳` are universal, `𝒳` is equivalent to an `n`-category, and for all sufficiently
   large regular cardinals `κ` there is an object of `𝒳` classifying `(n − 2)`-truncated relatively
   `κ`-compact morphisms.
6. `𝒳` satisfies the `n`-categorical Giraud axioms: (i) `𝒳` is equivalent to a presentable
   `n`-category; (ii) colimits in `𝒳` are universal; (iii) if `n > 0`, coproducts in `𝒳` are
   disjoint; (iv) every `n`-efficient groupoid object of `𝒳` is effective.

This file proves two of the implications:

* `htt6415_two_imp_four_truncatedObjects`: (2) ⇒ (4) for `𝒳 = τ≤n−1 𝒴` itself, from HTT
  Propositions 6.4.4.6 and 6.4.4.7. Transporting locality along an arbitrary equivalence
  `𝒳 → τ≤n−1 𝒴` is not done here.
* `htt6415_six_imp_one`: (6) ⇒ (1), from HTT Proposition 6.4.3.6. Axiom (iv) gives one direction
  of the hypothesis of 6.4.3.6. The other direction, that effective groupoid objects are
  `n`-efficient, holds in any `∞`-category equivalent to an `n`-category (HTT
  Proposition 6.4.3.4).

The implications (1) ⇔ (3) and (3) ⇒ (2) are `isNTopos_iff_exists_siteSheafEquivalence` and
`IsNTopos.exists_infinityTopos_truncatedObjects_equivalence` (HTT Remark 6.4.1.7), and (2) ⇒ (3)
is `IsInfinityTopos.isNTopos_of_equivalence`.
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- **HTT Theorem 6.4.1.5, (2) ⇒ (4)**, for `𝒳 = τ≤n−1 𝒴` with `𝒴` an `∞`-topos. Small colimits
in `𝒳` are universal (HTT Proposition 6.4.4.6), `𝒳` is equivalent to an `n`-category, and the
class of `(n − 2)`-truncated morphisms in `𝒳` is local (HTT Proposition 6.4.4.7 and
Definition 6.1.3.8). -/
theorem htt6415_two_imp_four_truncatedObjects {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (n : ℕ) :
    let : (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    HasSmallUniversalColimits.{u + 1, u} (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}) ∧
      (∃ (D : SSet.{u + 1}) (f : D ⟶ (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1})),
        IsNCategory (n : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f) ∧
      IsLocalMorphismClass.{u + 1, u}
        (truncatedArrows (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}) n) := by
  let : (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  refine ⟨hY.hasSmallUniversalColimits_truncatedObjects (by omega),
    (hY.isNTopos_truncatedObjects n).exists_isNCategory, ?_⟩
  have hEq : truncatedArrows (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}) n =
      truncatedEdges (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}) ((n : ℤ) - 2) :=
    Set.ext fun f ↦ mem_truncatedArrows_coe n f
  rw [hEq]
  exact TruncatedLocalClasses.proposition_6_4_4_7_nTopos_isLocalMorphismClass hY n

/-- **HTT Theorem 6.4.1.5, (6) ⇒ (1).** Let `𝒳` be presentable and equivalent to an
`n`-category, with universal small colimits and disjoint coproducts, in which every `n`-efficient
groupoid object is effective. Then there are a small `n`-category `C` with finite limits, a
Grothendieck topology `J` on `C` and a categorical equivalence `𝒳 → Shv≤n−1(C, J)`.

The printed axiom (iii) asks for disjoint coproducts only when `n > 0`. For `n = 0` this
statement assumes them as well. -/
theorem htt6415_six_imp_one {X : SSet.{u + 1}} [X.Quasicategory] {n : ℕ}
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hN : ∃ (D : SSet.{u + 1}) (f : D ⟶ X),
      IsNCategory (n : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hDis : DisjointCoproductPullback.HasDisjointCoproducts X)
    (hiv : ∀ U : SimplicialObjectIn X, IsNEfficientGroupoid n U → IsEffectiveGroupoid U) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory), IsNCategory (n : ℤ) C ∧ AdmitsFiniteColimits C.op ∧
      ∃ (J : InfinityGrothendieckTopology C)
        (g : X ⟶ (truncatedObjects ((n : ℤ) - 1) (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) :
          SSet.{u + 1})),
        categoricalEquivalences g := by
  have hEff := (effectiveGroupoidsAreNEfficient_iff_forall_isNEfficientGroupoid n).1
    ((categoricallyEquivalentToNCategory_iff_effectiveGroupoidsAreNEfficient n).1 hN)
  exact SiteSheaves.exists_categoricalEquivalences_truncatedSheaves hPres hUniv hDis
    fun Q ↦ ⟨hEff Q, hiv Q⟩

end HigherToposTheory

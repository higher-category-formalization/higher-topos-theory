module

public import HigherToposTheory.Chapter6.CotopologicalLocalizations
public import HigherToposTheory.Chapter6.MonomorphismImages

/-!
# Images in an ∞-topos

Every morphism `f : a ⟶ b` of an ∞-topos is an effective epimorphism followed by a monomorphism,
that is, by a `(-1)`-truncated morphism. The middle object is the image of `f`.

As in the book ([HTT §6.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=604)) the image is
the geometric realization of the Čech nerve of `f`. This works in every quasicategory with the
exactness properties `ConnectivityAmbient`, as soon as `f` has a Čech nerve
(`ConnectivityAmbient.exists_image_of_isCechNerveOf`). In an ∞-topos every morphism has one
(`IsInfinityTopos.exists_isCechNerveOf`).
-/

public section

open CategoryTheory SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- **Images in an ∞-topos.** Every morphism `f : a ⟶ b` of an ∞-topos factors in the homotopy
category as an effective epimorphism `e : a ⟶ M` followed by a monomorphism `m : M ⟶ b`. -/
theorem IsInfinityTopos.exists_image {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {a b : X _⦋0⦌} (f : Edge a b) :
    ∃ (M : X _⦋0⦌) (e : Edge a M) (m : Edge M b), IsEffectiveEpimorphism e ∧
      IsTruncatedMorphism (-1) m ∧ homMk e ≫ homMk m = homMk f := by
  obtain ⟨V, hV⟩ := hX.exists_isCechNerveOf f
  obtain ⟨M, e, m, h, he, hm⟩ := hX.connectivityAmbient.exists_image_of_isCechNerveOf hV
  exact ⟨M, e, m, he, hm, h⟩

end HigherToposTheory

module

public import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
public import HigherToposTheory.Chapter6.GrothendieckTopologies

/-!
# Locality of zero-truncated objects in the homotopy category

For a zero-truncated object `z` (all mapping spaces into `z` are homotopy 0-types), the
original represented mapping-space precomposition along an
edge `e : a ⟶ b` is an equivalence exactly when precomposition with the class of `e` is a
bijection on ordinary homotopy-category hom sets into `z`. Thus the locality condition for any
class of actual edges can be tested by ordinary maps into a zero-truncated object.

This comparison uses the truncation condition of [HTT Definition 5.5.6.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=511)
and the actual local-object test in [HTT Definition 6.2.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597).
It is a prerequisite for the ordinary truncation comparison in HTT Warning 7.2.2.31 (PDF p. 754),
Hub #3944 / #3905.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial
open SSet.HomotopyCategory (homMk)

universe u

namespace HigherToposTheory.LocalEquivalences

/-- The actual represented edge into a zero-truncated object is an equivalence exactly when
composition with its original arrow is bijective on homotopy classes. -/
theorem isEquivalenceEdge_representedEdge_iff_bijective {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : Edge a b) {z : C _⦋0⦌} (hz : IsTruncatedObject 0 z) :
    IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm e.edge)) ↔
      Function.Bijective (fun s : HomotopyCategory.mk b ⟶ HomotopyCategory.mk z ↦ homMk e ≫ s) :=
  (isEquivalenceEdge_representedEdge_iff_isIso_homotopyHomPrecompose e z).trans
    (isIso_homotopyHomPrecompose_iff_bijective e hz)

/-- For a zero-truncated object, locality for any class of actual simplicial edges is exactly
the homotopy-category precomposition bijection test for each edge of that class. -/
theorem isLocal_iff_bijective_homMk_comp {C : SSet.{u}} [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) {z : C _⦋0⦌} (hz : IsTruncatedObject 0 z) :
    IsLocal S z ↔ ∀ f ∈ S, Function.Bijective
      (fun s : HomotopyCategory.mk (edgeVertex f 1) ⟶ HomotopyCategory.mk z ↦ homMk (edgeOfMap f) ≫ s) := by
  rw [isLocal_iff_nativePrecomposition]
  refine forall₂_congr fun f _ ↦ ?_
  rw [isIso_nativePrecomposition_iff_representedEdge]
  have hf : SSet.yonedaEquiv.symm (edgeOfMap f).edge = f :=
    Equiv.symm_apply_apply _ _
  simpa only [hf] using isEquivalenceEdge_representedEdge_iff_bijective (edgeOfMap f) hz

end HigherToposTheory.LocalEquivalences

module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonInduction
public import HigherToposTheory.Chapter4.WeakExponentialLimit.RightTransformationRestriction
public import HigherToposTheory.Chapter4.WeakExponentialLimit.TwistedSpine
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonInduction
import LeanFormalizations.Quasicategories.TwistedArrowHorn

/-!
# Spine restriction in the end comparison

Both restrictions in `rightTransformationsRestrict_comp_rightTransformationsToEnd`
are trivial Kan fibrations for the spine inclusion. Thus the comparison on a
simplex is a homotopy equivalence exactly when it is one on the restricted
diagrams. Gluing the unit beads and applying skeletal induction reduces the
general comparison to a homotopy equivalence for the walking arrow.
-/

public section

set_option autoImplicit false

open CategoryTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

/-- Restricting the original diagrams to the spine induces a geometric weak equivalence
on their space of right transformations. -/
theorem simplicialGeometricWeakEquivalences_rightTransformationsRestrict_spine
    {C : SSet.{u}} [C.Quasicategory] (n : ℕ)
    (Z E : (Δ[(List.replicate n 1).sum] : SSet.{u}) ⟶ C) :
    simplicialGeometricWeakEquivalences
      (rightTransformationsRestrict (necklaceSubcomplex (List.replicate n 1)).ι Z E) := by
  rw [← rightTransformationsRestrictTo_rfl]
  exact simplicialGeometricWeakEquivalences_rightTransformationPrecomp_spine n Z E

/-- Any family of sections of the strict mapping end on the spine extends to the
simplex, relative to a prescribed extension on a subcomplex of the parameters. -/
theorem rlp_monomorphisms_comparisonEndRestrict_spine
    {C : SSet.{u}} [C.Quasicategory] (n : ℕ)
    (Z E : (Δ[(List.replicate n 1).sum] : SSet.{u}) ⟶ C) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (comparisonEndRestrict (necklaceSubcomplex (List.replicate n 1)).ι Z E) := by
  rw [← comparisonEndRestrictTo_rfl]
  exact rlp_monomorphisms_sectionSpaceRestrictTo_twistedSpine n
    (rightFibrations_twistedArrowProjection C) (twistedArrowMap_comparisonBase
      (necklaceSubcomplex (List.replicate n 1)).ι Z E)

/-- The actual comparison map can be tested on the two restricted diagrams.
No extension of a chosen transformation or of a chosen section enters the square. -/
theorem hasSimplicialHomotopyInverse_rightTransformationsToEnd_iff_spine
    {C : SSet.{u}} [C.Quasicategory] (n : ℕ)
    (Z E : (Δ[(List.replicate n 1).sum] : SSet.{u}) ⟶ C) :
    HasSimplicialHomotopyInverse (rightTransformationsToEnd Z E) ↔
      HasSimplicialHomotopyInverse (rightTransformationsToEnd
        ((necklaceSubcomplex (List.replicate n 1)).ι ≫ Z)
        ((necklaceSubcomplex (List.replicate n 1)).ι ≫ E)) := by
  let i := (necklaceSubcomplex.{u} (List.replicate n 1)).ι
  have ht := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map
    (rightTransformationsRestrict i Z E)).1
      (simplicialGeometricWeakEquivalences_rightTransformationsRestrict_spine n Z E)
  have he := (isIso_toKanHomotopyCategory_map_iff_of_kan (comparisonEndRestrict i Z E)).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (rlp_monomorphisms_comparisonEndRestrict_spine n Z E))
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan,
    ← isIso_toKanHomotopyCategory_map_iff_of_kan,
    ← isIso_comp_right_iff _ (toKanHomotopyCategory.map (comparisonEndRestrict i Z E)),
    ← Functor.map_comp, ← rightTransformationsRestrict_comp_rightTransformationsToEnd,
    Functor.map_comp, isIso_comp_left_iff]

/-- Gluing unit beads requires only the point and walking-arrow comparisons. -/
theorem endComparisonEquivalence_spine
    (h : EndComparisonEquivalence (Δ[1] : SSet.{u})) (n : ℕ) :
    EndComparisonEquivalence (necklaceSubcomplex.{u} (List.replicate n 1) : SSet) := by
  induction n with
  | zero =>
    rw [List.replicate_zero, necklaceSubcomplex_nil]
    exact endComparisonEquivalence_stdSimplex_zero.of_iso (Subcomplex.topIso _).symm
  | succ n ih =>
    rw [List.replicate_succ]
    exact .of_isPushout (isPushout_necklaceSubcomplex_cons 1 _)
      (stdSimplex.isTerminalObj₀.mono_from _)
      endComparisonEquivalence_stdSimplex_zero h ih

/-- **Walking-arrow reduction of GHN Proposition 5.1.** The hypothesis is a
simplicial homotopy equivalence, not just surjectivity on components. -/
theorem endComparisonEquivalence_of_stdSimplex_one
    (h : EndComparisonEquivalence (Δ[1] : SSet.{u})) (K : SSet.{u}) :
    EndComparisonEquivalence K := by
  apply endComparisonEquivalence_of_stdSimplex_succ
  intro n
  have hs : EndComparisonEquivalence (Δ[(List.replicate (n + 1) 1).sum] : SSet.{u}) := by
    intro C _ Z E
    exact (hasSimplicialHomotopyInverse_rightTransformationsToEnd_iff_spine (n + 1) Z E).2
      (endComparisonEquivalence_spine h (n + 1) C _ _)
  simpa only [List.sum_replicate, smul_eq_mul, mul_one] using hs

end HigherToposTheory.WeakExponentialLimit

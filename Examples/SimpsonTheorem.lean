module

import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.SimpsonTheorem

/-!
# Witnesses and non-examples for Simpson's characterizations of presentability

Concrete positive and negative witnesses for
[HTT Theorem 5.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=475):

* **Spaces** (`spaces.{u}`) and **presheaves on the walking arrow** `P(Δ[1])`: nonconstant
  presentable ∞-categories satisfying all six Simpson characterizations (2)–(6), including
  `κ`-small colimits in `C^κ` for every regular cardinal `κ`, `Ind_κ`-presentations over
  `κ`-closed small ∞-categories, accessible presheaf localizations, and small sets of `κ`-compact
  colimit generators.
* **Subsets of `ℕ`** (`nerve (ULift.{1} (Set ℕ))`): an infinite, nonconstant complete lattice whose
  nerve satisfies all six characterizations, in particular arising as an accessible localization of
  presheaves on a small ∞-category and having a small set of `κ`-compact colimit generators.
* **Finite subsets of `ℕ`** (`nerve (ULift.{1} (Finset ℕ))`): an infinite, nonconstant poset whose
  nerve is accessible (`IsIndAccessible`), yet fails all six characterizations (1)–(6) simultaneously
  because there is no largest finite subset.
-/

open CategoryTheory Opposite SSet HigherToposTheory HigherToposTheory.SimpsonTheorem
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.SimpsonTheorem

/-- The ∞-category of spaces satisfies all six Simpson characterizations of presentability. -/
theorem spaces_satisfies_all_simpson_clauses :
    HasColimitsInAllCompactSubcategories.{u} spaces.{u} ∧
      HasColimitsInAccessibleCompactSubcategory.{u} spaces.{u} ∧
      HasKappaClosedIndPresentation.{u} spaces.{u} ∧
      IsAccessiblePresheafLocalization.{u} spaces.{u} ∧
      HasCompactColimitGenerators.{u} spaces.{u} := by
  have h := simpsonPresentability_tfae spaces.{u}
  have h1 := isIndAccessible_and_admitsSmallColimits_spaces.{u}
  exact ⟨(h.out 1 2).1 h1, (h.out 1 3).1 h1, (h.out 1 4).1 h1, (h.out 1 5).1 h1,
    (h.out 1 6).1 h1⟩

/-- The presheaf ∞-category `P(Δ[1])` on the walking arrow is presentable and satisfies all six
Simpson characterizations, with non-isomorphic representable objects at `0` and `1`. -/
theorem presheaves_arrow_satisfies_simpson_clauses :
    HasColimitsInAllCompactSubcategories.{u} (printedPresheaves (Δ[1] : SSet.{u})) ∧
      HasKappaClosedIndPresentation.{u} (printedPresheaves (Δ[1] : SSet.{u})) ∧
      HasCompactColimitGenerators.{u} (printedPresheaves (Δ[1] : SSet.{u})) ∧
      (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) ≠
        stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
  let P := printedPresheaves (Δ[1] : SSet.{u})
  let : P.Quasicategory := functorSimplicialSet_quasicategory _ _
  have h := simpsonPresentability_tfae P
  have h1 : IsIndAccessible.{u} P ∧ AdmitsSmallColimits.{u, u + 1} P :=
    ⟨isIndAccessible_printedPresheaves (Δ[1] : SSet.{u}),
      admitsSmallColimits_printedPresheaves (Δ[1] : SSet.{u})⟩
  refine ⟨(h.out 1 2).1 h1, (h.out 1 4).1 h1, (h.out 1 6).1 h1, ?_⟩
  intro heq
  have h01 : (0 : Fin 2) = 1 := stdSimplex.obj₀Equiv.symm.injective heq
  exact Fin.zero_ne_one h01

/-- The nerve of a small partially ordered set is accessible. -/
private theorem isIndAccessible_nerve_poset (A : Type u) [PartialOrder A] :
    IsIndAccessible.{u} (nerve (ULift.{u + 1} A)) := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve A)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  exact isIndAccessible_iff.2 (((IsAccessibleQuasicategory.ulift_iff.{u, u} (nerve A)).2
    (isAccessibleQuasicategory_nerve_poset A)).of_categoricalEquivalences
      (categoricalEquivalences.of_isIso (EndpointChain.posetNerveULiftIso A).hom))

/-- The nerve of the complete lattice of subsets of `ℕ` satisfies all six Simpson characterizations
(in particular it is an accessible localization of `P(D)` for a small ∞-category `D` and has a small
set of `κ`-compact colimit generators), and strictly separates `∅` from `Set.univ`. -/
theorem nerve_set_nat_satisfies_all_simpson_clauses :
    HasColimitsInAllCompactSubcategories.{0} (nerve (ULift.{1} (Set ℕ))) ∧
      HasColimitsInAccessibleCompactSubcategory.{0} (nerve (ULift.{1} (Set ℕ))) ∧
      HasKappaClosedIndPresentation.{0} (nerve (ULift.{1} (Set ℕ))) ∧
      IsAccessiblePresheafLocalization.{0} (nerve (ULift.{1} (Set ℕ))) ∧
      HasCompactColimitGenerators.{0} (nerve (ULift.{1} (Set ℕ))) ∧
      (ULift.up (∅ : Set ℕ) : ULift.{1} (Set ℕ)) ≠ ULift.up (Set.univ : Set ℕ) := by
  have h := simpsonPresentability_tfae (nerve (ULift.{1} (Set ℕ)))
  have h1 : IsIndAccessible.{0} (nerve (ULift.{1} (Set ℕ))) ∧
      AdmitsSmallColimits.{0, 1} (nerve (ULift.{1} (Set ℕ))) :=
    (isIndAccessible_and_admitsSmallColimits_nerve_iff_isLUB (Set ℕ)).2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩
  refine ⟨(h.out 1 2).1 h1, (h.out 1 3).1 h1, (h.out 1 4).1 h1, (h.out 1 5).1 h1,
    (h.out 1 6).1 h1, ?_⟩
  intro heq
  have h0 : (∅ : Set ℕ) = Set.univ := congrArg ULift.down heq
  exact Set.empty_ne_univ h0

/-- Negative boundary witness: the nerve of the poset of finite subsets of `ℕ` is accessible in the
sense of HTT Definition 5.4.2.1, yet fails all five equivalent Simpson characterizations (2)–(6)
because `Finset ℕ` has no largest element. -/
theorem nerve_finset_nat_accessible_fails_all_simpson_clauses :
    IsIndAccessible.{0} (nerve (ULift.{1} (Finset ℕ))) ∧
      ¬ HasColimitsInAllCompactSubcategories.{0} (nerve (ULift.{1} (Finset ℕ))) ∧
      ¬ HasColimitsInAccessibleCompactSubcategory.{0} (nerve (ULift.{1} (Finset ℕ))) ∧
      ¬ HasKappaClosedIndPresentation.{0} (nerve (ULift.{1} (Finset ℕ))) ∧
      ¬ IsAccessiblePresheafLocalization.{0} (nerve (ULift.{1} (Finset ℕ))) ∧
      ¬ HasCompactColimitGenerators.{0} (nerve (ULift.{1} (Finset ℕ))) := by
  have hAcc : IsIndAccessible.{0} (nerve (ULift.{1} (Finset ℕ))) :=
    isIndAccessible_nerve_poset (Finset ℕ)
  have hNotPres : ¬ (IsIndAccessible.{0} (nerve (ULift.{1} (Finset ℕ))) ∧
      AdmitsSmallColimits.{0, 1} (nerve (ULift.{1} (Finset ℕ)))) := by
    intro h1
    obtain ⟨t, ht⟩ :=
      (isIndAccessible_and_admitsSmallColimits_nerve_iff_isLUB (Finset ℕ)).1 h1 Set.univ
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset t
    exact hn (Finset.singleton_subset_iff.1 (ht.1 (Set.mem_univ ({n} : Finset ℕ))))
  have h := simpsonPresentability_tfae (nerve (ULift.{1} (Finset ℕ)))
  exact ⟨hAcc,
    fun h2 ↦ hNotPres ((h.out 1 2).2 h2),
    fun h3 ↦ hNotPres ((h.out 1 3).2 h3),
    fun h4 ↦ hNotPres ((h.out 1 4).2 h4),
    fun h5 ↦ hNotPres ((h.out 1 5).2 h5),
    fun h6 ↦ hNotPres ((h.out 1 6).2 h6)⟩

end HigherToposTheory.Examples.SimpsonTheorem

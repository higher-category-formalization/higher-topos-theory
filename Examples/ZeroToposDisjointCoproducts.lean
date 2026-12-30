import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts

/-!
# Concrete Examples and Boundary Controls for HTT Remark 6.4.3.7

1. **Positive witness (`Δ[0]` and `nerve PUnit`)**:
   - `Δ[0]` is a `0`-topos (`isNTopos_zero_stdSimplexZero`) with disjoint coproducts
     (`hasDisjointCoproducts_stdSimplexZero`), categorically equivalent to `Δ[0]`, and its unique
     vertex is both strongly initial and strongly final.
   - `nerve PUnit` has disjoint coproducts and `nerve PUnit ⟶ Δ[0]` is an isomorphism.
2. **Negative witness 1 (`Δ[1]`, the 2-element locale)**:
   - `Δ[1]` is a `0`-topos (`isNTopos_zero_stdSimplexOne`) that is NOT categorically equivalent to
     `Δ[0]` (`not_categoricalEquivalences_toPoint_stdSimplexOne`) and fails disjoint coproducts
     (`not_hasDisjointCoproducts_stdSimplexOne`).
3. **Negative witness 2 (Explicit failing square in `nerve Bool` and `nerve (Opens Bool)`)**:
   - In `nerve Bool`, `selfCoproductSquare (by decide : false ≤ true)` has initial upper-left
     corner `false` and is a pushout square (`true ⊔ true = true`), yet is NOT a pullback square
     (`true ×_{true ⊔ true} true = true ≠ false`).
   - Consequently both `nerve Bool` and `nerve (Opens Bool)` fail `HasDisjointCoproducts`.
4. **Boundary control (Empty `0`-category `nerve PEmpty`)**:
   - `nerve PEmpty` is a `0`-category that vacuously satisfies `HasDisjointCoproducts`, yet fails
     `HasInitialObject` (hence is not a `0`-topos) and is NOT categorically equivalent to `Δ[0]`.
     This confirms that the initial-object hypothesis (automatic for `0`-topoi) is essential in
     the general `0`-category statement.
-/

open CategoryTheory Limits Opposite Order SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.DisjointCoproductPullback
open HigherToposTheory.ZeroToposDisjointCoproducts
open scoped MonoidalCategory Simplicial

namespace HigherToposTheory.ZeroToposDisjointCoproductsExamples

/-! ### 1. Positive witnesses: `Δ[0]` and `nerve PUnit` -/

example :
    IsNTopos.{0, 1} 0 (Δ[0] : SSet.{1}) ∧
      HasDisjointCoproducts (Δ[0] : SSet.{1}) ∧
      categoricalEquivalences (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{1})) :=
  ⟨isNTopos_zero_stdSimplexZero.{0, 1}, hasDisjointCoproducts_stdSimplexZero,
    (hasDisjointCoproducts_iff_categoricalEquivalences_toPoint
      isNTopos_zero_stdSimplexZero.{0, 1}).1 hasDisjointCoproducts_stdSimplexZero⟩

example (x : (Δ[0] : SSet.{1}) _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial (Δ[0] : SSet.{1}) x ∧
      LeanFormalizations.Quasicategories.IsFinal (Δ[0] : SSet.{1}) x :=
  ⟨forall_isInitial_of_isNTopos_zero_of_hasDisjointCoproducts
      isNTopos_zero_stdSimplexZero.{0, 1} hasDisjointCoproducts_stdSimplexZero x,
   forall_isFinal_of_isNTopos_zero_of_hasDisjointCoproducts
      isNTopos_zero_stdSimplexZero.{0, 1} hasDisjointCoproducts_stdSimplexZero x⟩

example :
    HasDisjointCoproducts (nerve PUnit.{1}) ∧
      IsIso (stdSimplex.isTerminalObj₀.from (nerve PUnit.{1})) :=
  ⟨hasDisjointCoproducts_nerve_of_subsingleton, isIso_toPoint_nerve_of_unique⟩

/-! ### 2. Negative witness 1: the nontrivial `0`-topos `Δ[1]` -/

example :
    IsNTopos.{0, 1} 0 (Δ[1] : SSet.{1}) ∧
      ¬ HasDisjointCoproducts (Δ[1] : SSet.{1}) ∧
      ¬ categoricalEquivalences (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1})) :=
  ⟨isNTopos_zero_stdSimplexOne,
    not_hasDisjointCoproducts_stdSimplexOne,
    not_categoricalEquivalences_toPoint_stdSimplexOne⟩

/-! ### 3. Negative witness 2: explicit pushout/non-pullback square in `nerve Bool` and `nerve (Opens Bool)` -/

theorem bool_selfCoproductSquare_witness :
    LeanFormalizations.Quasicategories.IsInitial (nerve Bool)
        (upperLeftCorner (selfCoproductSquare (by decide : false ≤ true))) ∧
      IsPushoutSquare (selfCoproductSquare (by decide : false ≤ true)) ∧
      ¬ IsPullbackSquare (selfCoproductSquare (by decide : false ≤ true)) := by
  refine ⟨?_, isPushoutSquare_selfCoproductSquare _, ?_⟩
  · rw [upperLeftCorner_selfCoproductSquare, isInitial_nerve_iff_nonempty_isInitial]
    exact ⟨Limits.IsInitial.ofUniqueHom (fun x ↦ homOfLE (Bool.false_le x))
      (fun _ _ ↦ Subsingleton.elim _ _)⟩
  · rw [isPullbackSquare_selfCoproductSquare_iff]
    decide

theorem not_hasDisjointCoproducts_nerve_bool : ¬ HasDisjointCoproducts (nerve Bool) := by
  intro hDis
  have h := bool_selfCoproductSquare_witness
  exact h.2.2 (hDis _ h.1 h.2.1)

theorem not_hasDisjointCoproducts_nerve_opens_bool :
    ¬ HasDisjointCoproducts (nerve (Opens Bool)) := by
  intro hDis
  have hEq : (⊤ : Opens Bool) = ⊥ :=
    eq_of_isLeast_of_hasDisjointCoproducts_nerve (fun _ ↦ bot_le) hDis ⊤
  have hMem : true ∈ (⊤ : Opens Bool) := trivial
  rw [hEq] at hMem
  exact hMem

/-! ### 4. Boundary control: empty `0`-category `nerve PEmpty` -/

theorem empty_zeroCategory_boundary :
    IsNCategory 0 (nerve PEmpty.{1}) ∧
      HasDisjointCoproducts (nerve PEmpty.{1}) ∧
      ¬ HasInitialObject (nerve PEmpty.{1}) ∧
      ¬ categoricalEquivalences (stdSimplex.isTerminalObj₀.from (nerve PEmpty.{1})) := by
  refine ⟨isNCategory_zero_nerve PEmpty.{1},
    hasDisjointCoproducts_nerve_of_subsingleton,
    fun ⟨x, _⟩ ↦ (nerveEquiv x).elim, ?_⟩
  intro hEq
  have hEss := ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
    (stdSimplex.isTerminalObj₀.from (nerve PEmpty.{1}))).1 hEq).1
  obtain ⟨x, -⟩ := hEss.mem_essImage (SSet.HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0))
  exact (nerveEquiv (SSet.HomotopyCategory.objEquiv x)).elim

end HigherToposTheory.ZeroToposDisjointCoproductsExamples

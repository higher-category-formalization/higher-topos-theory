module

import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter6.NToposTheorem
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Concrete Examples and Boundary Controls for HTT Theorem 6.4.1.5

1. **Positive `n = 0` witness (`Δ[1]`, the 2-element locale)**:
   - `Δ[1] : SSet.{1}` is a `0`-topos (`isNTopos_zero_stdSimplexOne`), so by `htt6415_tfae 0` it
     satisfies all six conditions `(1)–(6)` of HTT Theorem 6.4.1.5 — in particular, it satisfies
     the `0`-categorical Giraud axioms (`SatisfiesNToposGiraudAxioms 0`) and the unconditional
     truncated classifier criterion (`SatisfiesTruncatedClassifierCriterion 0`), while simultaneously
     failing disjoint coproducts (`¬ HasDisjointCoproducts Δ[1]`). This witnesses that the `n > 0`
     guard in printed axiom (iii) is essential.
2. **Positive `n = 1` witness (`τ≤0 spaces.{0}`, discrete spaces)**:
   - Satisfies all six conditions `(1)–(6)` of `htt6415_tfae 1`, including unconditional printed
     `(5)` (`SatisfiesTruncatedClassifierCriterion 1`) and `(6)` (`SatisfiesNToposGiraudAxioms 1`).
3. **Positive `n = 2` witness (`τ≤1 spaces.{0}`, `1`-groupoids)**:
   - Satisfies all six conditions `(1)–(6)` of `htt6415_tfae 2`, moving beyond ordinary `1`-topoi.
4. **Negative control (`spaces.{0}` at `n = 0`)**:
   - `spaces.{0}` is presentable with universal small colimits, yet is not a `0`-topos (the
     two-point space is not `(-1)`-truncated), so by `htt6415_tfae 0` it fails all six conditions
     `(1)–(6)` at `n = 0`.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.NToposTheorem

/-- Positive `n = 0` witness: `Δ[1]` satisfies all six equivalent conditions of HTT Theorem 6.4.1.5
at `n = 0` — in particular `(1)`, `(5)`, and `(6)` — even though its coproducts are not disjoint. -/
theorem stdSimplexOne_satisfies_htt6415_zero :
    (∃ (C : SSet.{0}) (_ : C.Quasicategory), IsNCategory (0 : ℤ) C ∧ AdmitsFiniteColimits C.op ∧
        ∃ (J : InfinityGrothendieckTopology C) (e : (Δ[1] : SSet.{1}) ⟶ truncatedSiteSheaves 0 J),
          categoricalEquivalences e) ∧
      SatisfiesTruncatedClassifierCriterion 0 (Δ[1] : SSet.{1}) ∧
      SatisfiesNToposGiraudAxioms 0 (Δ[1] : SSet.{1}) ∧
      ¬ DisjointCoproductPullback.HasDisjointCoproducts (Δ[1] : SSet.{1}) := by
  have h3 : IsNTopos.{0, 1} 0 (Δ[1] : SSet.{1}) :=
    ZeroToposDisjointCoproducts.isNTopos_zero_stdSimplexOne
  have hT := htt6415_tfae 0 h3.isPresentableQuasicategory
  exact ⟨(hT.out 3 1).1 h3, (hT.out 3 5).1 h3, (hT.out 3 6).1 h3,
    ZeroToposDisjointCoproducts.not_hasDisjointCoproducts_stdSimplexOne⟩

/-- Positive `n = 1` witness: `τ≤0 spaces.{0}` satisfies conditions `(1)`, `(4)`, `(5)`, and `(6)`
of HTT Theorem 6.4.1.5 at `n = 1` unconditionally. -/
theorem discreteSpaces_satisfies_htt6415_one :
    let : (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    (∃ (C : SSet.{0}) (_ : C.Quasicategory), IsNCategory (1 : ℤ) C ∧ AdmitsFiniteColimits C.op ∧
        ∃ (J : InfinityGrothendieckTopology C)
          (e : (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}) ⟶
            truncatedSiteSheaves 1 J),
          categoricalEquivalences e) ∧
      SatisfiesTruncatedClassifierCriterion 1
        (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}) ∧
      SatisfiesNToposGiraudAxioms 1
        (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}) := by
  let : (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have h3 : IsNTopos.{0, 1} 1 (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}) :=
    isInfinityTopos_spaces.{0}.isNTopos_truncatedObjects 1
  have hT := htt6415_tfae 1 h3.isPresentableQuasicategory
  exact ⟨(hT.out 3 1).1 h3, (hT.out 3 5).1 h3, (hT.out 3 6).1 h3⟩

/-- Positive `n = 2` witness: `τ≤1 spaces.{0}` (the `2`-topos of `1`-groupoids) satisfies
conditions `(1)`, `(5)`, and `(6)` of HTT Theorem 6.4.1.5 at `n = 2`. -/
theorem oneGroupoids_satisfies_htt6415_two :
    let : (truncatedObjects (((2 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    (∃ (C : SSet.{0}) (_ : C.Quasicategory), IsNCategory (2 : ℤ) C ∧ AdmitsFiniteColimits C.op ∧
        ∃ (J : InfinityGrothendieckTopology C)
          (e : (truncatedObjects (((2 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}) ⟶
            truncatedSiteSheaves 2 J),
          categoricalEquivalences e) ∧
      SatisfiesTruncatedClassifierCriterion 2
        (truncatedObjects (((2 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}) ∧
      SatisfiesNToposGiraudAxioms 2
        (truncatedObjects (((2 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}) := by
  let : (truncatedObjects (((2 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have h3 : IsNTopos.{0, 1} 2 (truncatedObjects (((2 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}) :=
    isInfinityTopos_spaces.{0}.isNTopos_truncatedObjects 2
  have hT := htt6415_tfae 2 h3.isPresentableQuasicategory
  exact ⟨(hT.out 3 1).1 h3, (hT.out 3 5).1 h3, (hT.out 3 6).1 h3⟩

/-- Negative control: `spaces.{0}` is presentable with universal small colimits, yet fails
conditions `(1)`, `(3)`, `(5)`, and `(6)` of HTT Theorem 6.4.1.5 at `n = 0`. -/
theorem spaces_fails_htt6415_zero :
    HasSmallUniversalColimits.{1, 0} spaces.{0} ∧
      ¬ IsNTopos.{0, 1} 0 spaces.{0} ∧
      ¬ SatisfiesTruncatedClassifierCriterion 0 spaces.{0} ∧
      ¬ SatisfiesNToposGiraudAxioms 0 spaces.{0} := by
  have hPres : IsPresentableQuasicategory.{0, 1} spaces.{0} :=
    isInfinityTopos_spaces.{0}.isPresentableQuasicategory
  have hT := htt6415_tfae 0 hPres
  have hNot3 : ¬ IsNTopos.{0, 1} 0 spaces.{0} := by
    intro h0
    let twoPoints : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj Bool
    have htr : IsHomotopyTruncated (-1) twoPoints :=
      (isTruncatedObject_spaces_iff (-1) twoPoints).1
        (h0.isTruncatedObject (spaces.ofKan (KanCat.of twoPoints)))
    have hsub : Subsingleton (ZerothHomotopy |twoPoints|) := by
      unfold IsHomotopyTruncated at htr
      rw [ite_eq_right (by decide : ¬ (-1 : ℤ) ≤ -2)] at htr
      exact htr.1 (by decide)
    let e := realizationComponentEquiv twoPoints
    let label : π₀ twoPoints → Bool :=
      π₀.lift (fun x ↦ x) fun _ _ a ↦ a.src_eq.symm.trans a.tgt_eq
    exact Bool.false_ne_true (congrArg label
      (e.injective (hsub.elim (e (π₀.mk false)) (e (π₀.mk true)))))
  exact ⟨isInfinityTopos_spaces.{0}.hasSmallUniversalColimits, hNot3,
    fun h5 ↦ hNot3 ((hT.out 5 3).1 h5),
    fun h6 ↦ hNot3 ((hT.out 6 3).1 h6)⟩

end HigherToposTheory.Examples.NToposTheorem

module

import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter4.QuillenTheoremA
import LeanFormalizations.Quasicategories.FilteredDiagrams

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial
open LeanFormalizations.Quasicategories (IsFinal isFinal_stdSimplexOne_one)

namespace HigherToposTheoryExamples.CofinalFilteredPoset

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})

/-- The two stages are the initial vertex and the full walking arrow. -/
private def stages : Fin 2 →o I.Subcomplex where
  toFun i := if i = 0 then stdSimplex.face {0} else ⊤
  monotone' := by
    intro i j h
    by_cases hj : j = 0
    · have hi : i = 0 := le_antisymm (hj ▸ h) (Fin.zero_le _)
      simp [hi, hj]
    · simp [hj]

private def chosenVertex (i : Fin 2) : (stages i : SSet.{0}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, by
    fin_cases i
    · change stdSimplex.obj₀Equiv.symm 0 ∈ (stdSimplex.face {(0 : Fin 2)}).obj (op ⦋0⦌)
      rw [stdSimplex.face_obj]
      decide
    · exact Set.mem_univ _⟩

private theorem chosenVertex_isFinal (i : Fin 2) : IsFinal (stages i) (chosenVertex i) := by
  fin_cases i
  · let e := stdSimplex.faceSingletonIso.{0} (0 : Fin 2)
    let hT : IsTerminal (stages 0 : SSet.{0}) :=
      IsTerminal.ofIso stdSimplex.isTerminalObj₀ e
    intro n f _
    exact ⟨hT.from _, hT.hom_ext _ _⟩
  · let e := Subcomplex.topIso I
    have h : IsFinal (stages 1) (e.inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) :=
      isFinal_stdSimplexOne_one.map_iso e.symm
    exact h

/-- The assembled map visits both distinct vertices and stays in the initial
vertex stage on the edge of the indexing nerve that is degenerate at zero. -/
example : ∃ j : nerve (Fin 2) ⟶ I,
    j.app (op ⦋0⦌) (ComposableArrows.mk₀ 0) = stdSimplex.obj₀Equiv.symm 0 ∧
    j.app (op ⦋0⦌) (ComposableArrows.mk₀ 1) = stdSimplex.obj₀Equiv.symm 1 ∧
    j.app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 (0 : Fin 2))) ∈
      (stdSimplex.face {0} : I.Subcomplex).obj (op ⦋1⦌) := by
  obtain ⟨j, hVertex, hStage⟩ := exists_stageCompatible_nerveMap stages chosenVertex chosenVertex_isFinal
  exact ⟨j, hVertex 0, hVertex 1, hStage 1 (ComposableArrows.mk₁ (𝟙 (0 : Fin 2)))⟩

private theorem walkingArrow_filtered (κ : Cardinal.{0}) (hκ : κ.IsRegular) :
    IsKappaFiltered I κ :=
  (isKappaFiltered_iff_shared I κ).2
    (LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne hκ)

/-- With natural-number labels, the resulting countably filtered poset has a
weakly contractible strict point-comma over the initial vertex of the walking arrow. -/
example : ∃ (A : Type) (_ : PartialOrder A) (j : nerve A ⟶ I),
    IsKappaFiltered (nerve A) Cardinal.aleph0.{0} ∧
    IsWeaklyContractible (stagePointComma j (SSet.const (stdSimplex.obj₀Equiv.symm 0))) := by
  have hC := walkingArrow_filtered Cardinal.aleph0 Cardinal.isRegular_aleph0
  let : I.Quasicategory := hC.1
  obtain ⟨A, inst, j, hA, hj⟩ := exists_cofinal_filteredPoset_of_cardinal_le
    (D := ℕ) hC Cardinal.mk_nat.ge
  exact ⟨A, inst, j, hA,
    (isCofinal_iff_isWeaklyContractible_pullback j).1 hj (stdSimplex.obj₀Equiv.symm 0)⟩

/-- The uncountable instance bounds each countable family in the resulting
poset and gives a cofinal map into the walking arrow. -/
example : ∃ (A : Type) (_ : PartialOrder A) (j : nerve A ⟶ I),
    (∀ s : ℕ → A, ∃ b : A, ∀ n, s n ≤ b) ∧ IsCofinal j := by
  have hC := walkingArrow_filtered (Cardinal.aleph 1) Cardinal.isRegular_aleph_one
  obtain ⟨A, inst, j, hA, hj⟩ := exists_cofinal_filteredPoset hC
  refine ⟨A, inst, j, fun s ↦ ?_, hj⟩
  have hS : HasCardinalLT (Set.range s) (Cardinal.aleph.{0} 1) := by
    have hNat : HasCardinalLT ℕ (Cardinal.aleph.{0} 1) := by
      rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_nat, ← Cardinal.aleph_zero]
      exact Cardinal.aleph_lt_aleph.2 zero_lt_one
    exact hNat.of_surjective (Set.rangeFactorization s) Set.rangeFactorization_surjective
  obtain ⟨b, hb⟩ := hA (Set.range s) hS
  exact ⟨b, fun n ↦ hb (s n) (Set.mem_range_self n)⟩

end

end HigherToposTheoryExamples.CofinalFilteredPoset

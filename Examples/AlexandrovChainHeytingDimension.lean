module

import HigherToposTheory.Chapter7.AlexandrovChainHeytingDimension

/-!
# Examples and Negative Controls for HTT Proposition 7.2.4.7 Erratum (Hub `#4216`)

Exercises the public API of `HigherToposTheory.Chapter7.AlexandrovChainHeytingDimension` with
narrow imports (never importing `HigherToposTheory`):

1. **Concrete `n = 0` witness and `SierpinskiTwo` identification**:
   - `AlexandrovChain.homeoSierpinskiTwo` identifies `AlexandrovChain 1` with `SierpinskiTwo`
     (sending `⊥` to `closedPt` and `⊤` to `openPt`).
   - `AlexandrovChain 1` satisfies `HasNonStrictBoundaryHeytingDimLE _ 0` (with sharp boundary
     `heytingDim (frontier {⊤}) = 0`) yet fails `HasHeytingDimLE _ 0`, having
     `krullDim = heytingDim = 1`.
2. **Higher finite witnesses (`n = 1`, `n = 2`, and arbitrary `n : ℕ` at symbolic universe `u`)**:
   - `AlexandrovChain.strictBoundaryWitness` on `AlexandrovChain.{0} 2`, `AlexandrovChain.{0} 3`,
     and `AlexandrovChain.{u} (n + 1)`.
   - Exact order isomorphism `AlexandrovChain.irreducibleClosedsOrderIso` and boundary
     homeomorphism `AlexandrovChain.frontierTopHomeo`.
   - Bottom-case (`α = ⊥`) strictness witness `AlexandrovChain.strictBoundaryWitness_bot` on
     `AlexandrovChain.{u} 0`.
3. **Positive verification of the corrected strict boundary bound**:
   - `krullDim_frontier_lt_krullDim_of_irreducible`,
     `heytingDim_frontier_lt_heytingDim_of_irreducible`, and
     `exists_lt_hasHeytingDimLE_frontier_of_irreducible` applied both to `{⊤}` and to the
     non-singleton proper open subset `{1, 2} ⊂ AlexandrovChain.{0} 2` (whose boundary is `{0}`),
     as well as at the limit ordinal `Ordinal.omega0`.
4. **Negative controls**:
   - Failure of the non-strict boundary condition `HasNonStrictBoundaryHeytingDimLE _ n` to imply
     `HasHeytingDimLE _ n` for every `n : ℕ` (`nonStrictBoundary_not_implies_hasHeytingDimLE`),
     and exact equivalence with `HasHeytingDimLE _ (Order.succ β)`
     (`hasNonStrictBoundaryHeytingDimLE_coe_iff`).
   - Necessity of `IrreducibleSpace` in `krullDim_lt_krullDim_of_isClosed_ne_univ`: in the
     reducible Noetherian space `Bool`, the proper closed subset `{true}` satisfies
     `krullDim ({true} : Set Bool) = krullDim Bool = 0`, so strict dimension drop fails.
-/

open TopologicalSpace Topology HigherToposTheory

namespace HigherToposTheory.Examples.AlexandrovChainHeytingDimension

universe u

noncomputable section

/-! ### 1. `n = 0`: `AlexandrovChain 1 ≃ₜ SierpinskiTwo` and strictness witness -/

example : AlexandrovChain.{u} 1 ≃ₜ SierpinskiTwo.{u} :=
  AlexandrovChain.homeoSierpinskiTwo.{u}

example :
    AlexandrovChain.homeoSierpinskiTwo.{0} (⊥ : AlexandrovChain.{0} 1) = SierpinskiTwo.closedPt ∧
      AlexandrovChain.homeoSierpinskiTwo.{0} (⊤ : AlexandrovChain.{0} 1) = SierpinskiTwo.openPt :=
  ⟨AlexandrovChain.homeoSierpinskiTwo_bot, AlexandrovChain.homeoSierpinskiTwo_top⟩

example :
    HasNonStrictBoundaryHeytingDimLE (AlexandrovChain.{0} 1)
        ((0 : Ordinal.{0}) : WithBot Ordinal.{0}) ∧
      ¬ HasHeytingDimLE (AlexandrovChain.{0} 1) ((0 : Ordinal.{0}) : WithBot Ordinal.{0}) ∧
      heytingDim (AlexandrovChain.{0} 1) =
        (((1 : Ordinal.{0}) : WithBot Ordinal.{0}) : WithTop (WithBot Ordinal.{0})) := by
  have hW := AlexandrovChain.strictBoundaryWitness.{0} 0
  refine ⟨hW.2.1, hW.2.2.2.2.1, ?_⟩
  simpa using hW.2.2.2.2.2.2

/-! ### 2. `n = 1`, `n = 2`, arbitrary `n : ℕ`, and `α = ⊥` witnesses (symbolic universe `u`) -/

example :
    frontier ({(⊤ : AlexandrovChain.{0} 2)} : Set (AlexandrovChain.{0} 2)) ≃ₜ
      AlexandrovChain.{0} 1 :=
  AlexandrovChain.frontierTopHomeo.{0} 1

example :
    frontier ({(⊤ : AlexandrovChain.{0} 3)} : Set (AlexandrovChain.{0} 3)) ≃ₜ
      AlexandrovChain.{0} 2 :=
  AlexandrovChain.frontierTopHomeo.{0} 2

example : AlexandrovChain.{0} 2 ≃o IrreducibleCloseds (AlexandrovChain.{0} 2) :=
  AlexandrovChain.irreducibleClosedsOrderIso.{0} 2

example :
    HasNonStrictBoundaryHeytingDimLE (AlexandrovChain.{0} 2)
        ((1 : Ordinal.{0}) : WithBot Ordinal.{0}) ∧
      heytingDim (frontier ({(⊤ : AlexandrovChain.{0} 2)} : Set (AlexandrovChain.{0} 2))) =
        (((1 : Ordinal.{0}) : WithBot Ordinal.{0}) : WithTop (WithBot Ordinal.{0})) ∧
      ¬ HasHeytingDimLE (AlexandrovChain.{0} 2) ((1 : Ordinal.{0}) : WithBot Ordinal.{0}) ∧
      krullDim (AlexandrovChain.{0} 2) = ((2 : Ordinal.{0}) : WithBot Ordinal.{0}) := by
  have hW := AlexandrovChain.strictBoundaryWitness.{0} 1
  refine ⟨by simpa using hW.2.1, by simpa using hW.2.2.2.1, by simpa using hW.2.2.2.2.1, ?_⟩
  simpa using hW.2.2.2.2.2.1

example :
    HasNonStrictBoundaryHeytingDimLE (AlexandrovChain.{0} 3)
        ((2 : Ordinal.{0}) : WithBot Ordinal.{0}) ∧
      heytingDim (frontier ({(⊤ : AlexandrovChain.{0} 3)} : Set (AlexandrovChain.{0} 3))) =
        (((2 : Ordinal.{0}) : WithBot Ordinal.{0}) : WithTop (WithBot Ordinal.{0})) ∧
      ¬ HasHeytingDimLE (AlexandrovChain.{0} 3) ((2 : Ordinal.{0}) : WithBot Ordinal.{0}) ∧
      krullDim (AlexandrovChain.{0} 3) = ((3 : Ordinal.{0}) : WithBot Ordinal.{0}) := by
  have hW := AlexandrovChain.strictBoundaryWitness.{0} 2
  refine ⟨by simpa using hW.2.1, by simpa using hW.2.2.2.1, by simpa using hW.2.2.2.2.1, ?_⟩
  simpa using hW.2.2.2.2.2.1

example (n : ℕ) :
    IsHeytingSpace (AlexandrovChain.{u} (n + 1)) ∧
      HasNonStrictBoundaryHeytingDimLE (AlexandrovChain.{u} (n + 1))
        ((n : Ordinal.{u}) : WithBot Ordinal.{u}) ∧
      (∀ U : Set (AlexandrovChain.{u} (n + 1)), IsOpen U →
        HasHeytingDimLE (frontier U) ((n : Ordinal.{u}) : WithBot Ordinal.{u})) ∧
      heytingDim (frontier ({(⊤ : AlexandrovChain.{u} (n + 1))} : Set (AlexandrovChain.{u} (n + 1)))) =
        (((n : Ordinal.{u}) : WithBot Ordinal.{u}) : WithTop (WithBot Ordinal.{u})) ∧
      ¬ HasHeytingDimLE (AlexandrovChain.{u} (n + 1)) ((n : Ordinal.{u}) : WithBot Ordinal.{u}) ∧
      krullDim (AlexandrovChain.{u} (n + 1)) = (((n + 1 : ℕ) : Ordinal.{u}) : WithBot Ordinal.{u}) ∧
      heytingDim (AlexandrovChain.{u} (n + 1)) =
        ((((n + 1 : ℕ) : Ordinal.{u}) : WithBot Ordinal.{u}) : WithTop (WithBot Ordinal.{u})) :=
  AlexandrovChain.strictBoundaryWitness.{u} n

example :
    HasNonStrictBoundaryHeytingDimLE (AlexandrovChain.{u} 0) ⊥ ∧
      ¬ HasHeytingDimLE (AlexandrovChain.{u} 0) ⊥ :=
  AlexandrovChain.strictBoundaryWitness_bot.{u}

/-! ### 3. Positive verification of the corrected strict boundary bound -/

example (n : ℕ) :
    krullDim (frontier ({(⊤ : AlexandrovChain.{u} (n + 1))} : Set (AlexandrovChain.{u} (n + 1)))) <
      krullDim (AlexandrovChain.{u} (n + 1)) :=
  krullDim_frontier_lt_krullDim_of_irreducible (AlexandrovChain.isOpen_singleton_top (n + 1))

example (n : ℕ) :
    heytingDim (frontier ({(⊤ : AlexandrovChain.{u} (n + 1))} : Set (AlexandrovChain.{u} (n + 1)))) <
      heytingDim (AlexandrovChain.{u} (n + 1)) :=
  heytingDim_frontier_lt_heytingDim_of_irreducible (AlexandrovChain.isOpen_singleton_top (n + 1))

/-- Non-singleton proper open subset `{1, 2} ⊆ AlexandrovChain.{0} 2` (boundary `{0}`). -/
private def upperFromOne : Set (AlexandrovChain.{0} 2) :=
  { x | 1 ≤ x.val.1 }

private theorem isOpen_upperFromOne : IsOpen upperFromOne := by
  intro i j hi hij
  exact Nat.le_trans hi hij

example :
    ∃ γ : WithBot Ordinal.{0}, γ < ((2 : Ordinal.{0}) : WithBot Ordinal.{0}) ∧
      HasHeytingDimLE (frontier upperFromOne) γ :=
  exists_lt_hasHeytingDimLE_frontier_of_irreducible
    (by rw [AlexandrovChain.krullDim_eq]; exact le_rfl) isOpen_upperFromOne

/-- Uniform limit-ordinal application (`β = ω₀`): any open subset of `AlexandrovChain.{u} m`
admits a strict boundary bound `γ < ω₀`. -/
example (m : ℕ) {U : Set (AlexandrovChain.{u} m)} (hUo : IsOpen U) :
    ∃ γ : WithBot Ordinal.{u}, γ < (Ordinal.omega0 : WithBot Ordinal.{u}) ∧
      HasHeytingDimLE (frontier U) γ :=
  exists_lt_hasHeytingDimLE_frontier_of_irreducible
    (by
      rw [AlexandrovChain.krullDim_eq]
      exact WithBot.coe_le_coe.mpr (Ordinal.lt_omega0.mpr ⟨m, rfl⟩).le)
    hUo

/-! ### 4. Negative controls -/

example (n : ℕ) :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      NoetherianSpace X ∧ IsHeytingSpace X ∧ T0Space X ∧ IrreducibleSpace X ∧
        HasNonStrictBoundaryHeytingDimLE X ((n : Ordinal.{u}) : WithBot Ordinal.{u}) ∧
        ¬ HasHeytingDimLE X ((n : Ordinal.{u}) : WithBot Ordinal.{u}) :=
  AlexandrovChain.nonStrictBoundary_not_implies_hasHeytingDimLE.{u} n

example (X : Type u) [TopologicalSpace X] (β : Ordinal.{u}) :
    HasNonStrictBoundaryHeytingDimLE X (β : WithBot Ordinal.{u}) ↔
      HasHeytingDimLE X ((Order.succ β : Ordinal.{u}) : WithBot Ordinal.{u}) :=
  hasNonStrictBoundaryHeytingDimLE_coe_iff X β

/-- Negative control for `IrreducibleSpace` in `krullDim_lt_krullDim_of_isClosed_ne_univ`:
in the reducible Noetherian space `Bool`, the proper closed subset `{true}` has the same
Krull dimension `0` as `Bool`, so `krullDim ({true} : Set Bool) < krullDim Bool` fails. -/
example :
    IsClosed ({true} : Set Bool) ∧
      ({true} : Set Bool) ≠ Set.univ ∧
      ¬ IrreducibleSpace Bool ∧
      ¬ krullDim ({true} : Set Bool) < krullDim Bool := by
  have hClosed : IsClosed ({true} : Set Bool) := isClosed_discrete _
  have hNeUniv : ({true} : Set Bool) ≠ Set.univ := by
    intro hEq
    have hFalse : false ∈ ({true} : Set Bool) := hEq.symm ▸ Set.mem_univ false
    exact Bool.noConfusion hFalse
  have hNotIrr : ¬ IrreducibleSpace Bool := by
    intro hIrr
    have hInter := hIrr.isPreirreducible_univ {true} {false} (isOpen_discrete _) (isOpen_discrete _)
      ⟨true, trivial, rfl⟩ ⟨false, trivial, rfl⟩
    obtain ⟨b, _, hb1, hb2⟩ := hInter
    exact Bool.noConfusion (hb1.symm.trans hb2)
  have hDimBool : krullDim Bool = ((0 : Ordinal.{0}) : WithBot Ordinal.{0}) := by
    apply le_antisymm
    · rw [← hasHeytingDimLE_iff_krullDim_le]
      exact (hasHeytingDimLE_zero_iff_t2Space Bool).2 inferInstance
    · by_contra hNot
      have hLt := lt_of_not_ge hNot
      cases hKr : krullDim Bool with
      | bot =>
        exact ((krullDim_le_bot_iff Bool).1 (hKr ▸ le_rfl)).false true
      | coe β =>
        rw [hKr] at hLt
        exact (not_lt.mpr zero_le (WithBot.coe_lt_coe.mp hLt)).elim
  have hDimTrue : krullDim ({true} : Set Bool) = ((0 : Ordinal.{0}) : WithBot Ordinal.{0}) := by
    apply le_antisymm
    · rw [← hasHeytingDimLE_iff_krullDim_le]
      exact (hasHeytingDimLE_zero_iff_t2Space ({true} : Set Bool)).2 inferInstance
    · by_contra hNot
      have hLt := lt_of_not_ge hNot
      cases hKr : krullDim ({true} : Set Bool) with
      | bot =>
        exact ((krullDim_le_bot_iff ({true} : Set Bool)).1 (hKr ▸ le_rfl)).false ⟨true, rfl⟩
      | coe β =>
        rw [hKr] at hLt
        exact (not_lt.mpr zero_le (WithBot.coe_lt_coe.mp hLt)).elim
  exact ⟨hClosed, hNeUniv, hNotIrr, by rw [hDimTrue, hDimBool]; exact lt_irrefl _⟩

end

end HigherToposTheory.Examples.AlexandrovChainHeytingDimension

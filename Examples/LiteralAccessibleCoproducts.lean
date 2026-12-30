import HigherToposTheory.Chapter5.LiteralAccessibleCoproducts
import Examples.AccessibleCoproducts
import Examples.LiteralAccessibility

/-!
# Examples and discriminating witnesses for literal HTT Lemma 5.4.7.1

We exercise `HigherToposTheory.Chapter5.LiteralAccessibleCoproducts` on five witnesses in the
literal `Ind_κ`-presentation form (`IsIndAccessible`, `IsIndKappaAccessible`, and
`AccessibleFunctorsDefinition.IsAccessible`):

1. **Non-constant varying-cardinal binary coproduct (`pairFamily`: `N(Fin 2) ⨿ N(ℕ)`)**:
   `pairFamily 0 = nerve (ULift.{1, 0} (Fin 2))` is `ℵ₀`-accessible in the literal `Ind_κ` sense
   (`isIndKappaAccessible_pairFamily_zero`), while `pairFamily 1 = nerve (ULift.{1, 0} ℕ)` is
   `ℵ₁`-accessible (`isIndKappaAccessible_pairFamily_one`) and not `ℵ₀`-accessible. By
   `isIndAccessible_sigmaObj_iff`, `∐ pairFamily` is `IsIndAccessible.{0}`, while by
   `isIndKappaAccessible_sigmaObj_iff`, `∐ pairFamily` is not `IsIndKappaAccessible.{0}` at
   `Cardinal.aleph0.{0}` (negative control showing varying cardinals require rank raising).
2. **Non-poset higher-categorical binary coproduct (`spacesAndPresheaves`)**:
   `spacesAndPresheaves false = spaces.{0}` and
   `spacesAndPresheaves true = printedPresheaves (Δ[1] : SSet.{0})`. Both summands satisfy
   `IsIndAccessible.{0}`, and `∐ spacesAndPresheaves` satisfies both `IsIndAccessible.{0}`
   (via `isIndAccessible_sigmaObj_iff`) and `AccessibleFunctorsDefinition.IsAccessible.{0}`
   (via `AccessibleFunctorsDefinition.isAccessible_sigmaObj_iff`).
3. **Countably infinite coproducts (`natFamily` and `ULift.{1, 0} ℕ`-indexed small coproduct)**:
   `natFamily n = nerve (ULift.{1, 0} (Fin (n + 2)))` gives an infinite non-constant coproduct
   satisfying `IsIndAccessible.{0}` via `isIndAccessible_sigmaObj_iff`, and its `ULift.{1, 0} ℕ`
   reindexing witnesses `isIndAccessible_sigmaObj_of_smallIndex_iff`.
4. **Empty coproduct (`PEmpty`)**:
   `∐ (PEmpty.elim : PEmpty.{1} → SSet.{1})` is both `IsIndKappaAccessible.{0}` at
   `Cardinal.aleph0.{0}` (`isIndKappaAccessible_empty`) and `IsIndAccessible.{0}`
   (`isIndAccessible_empty`).
5. **Negative control (`badFamily`: `N(Fin 2) ⨿ N(Discrete (Type 0))`)**:
   `badFamily 0 = nerve (ULift.{1, 0} (Fin 2))` is accessible while
   `badFamily 1 = nerve (Discrete (Type 0))` fails `IsIndAccessible.{0}`, so `∐ badFamily` fails
   `IsIndAccessible.{0}` by `isIndAccessible_sigmaObj_iff`.
-/

open CategoryTheory Limits SSet HigherToposTheory
open HigherToposTheory.Examples.AccessibleCoproducts
open HigherToposTheory.Examples.LiteralAccessibility
open scoped Cardinal Simplicial

namespace HigherToposTheory.Examples.LiteralAccessibleCoproducts

noncomputable section

/-! ### 1. Varying-cardinal binary coproduct: `N(Fin 2) ⨿ N(ℕ)` -/

/-- Satisfiability witness: `pairFamily 0 = N(Fin 2)` is `ℵ₀`-accessible in the literal `Ind_κ`
sense of HTT Definition 5.4.2.1. -/
theorem isIndKappaAccessible_pairFamily_zero :
    IsIndKappaAccessible.{0} (pairFamily 0) Cardinal.aleph0.{0} :=
  isIndKappaAccessible_iff.2 isKappaAccessible_pairFamily_zero

/-- `pairFamily 1 = N(ℕ)` is `ℵ₁`-accessible in the literal `Ind_κ` sense of HTT Definition
5.4.2.1. -/
theorem isIndKappaAccessible_pairFamily_one :
    IsIndKappaAccessible.{0} (pairFamily 1) (Order.succ Cardinal.aleph0.{0}) :=
  isIndKappaAccessible_iff.2 isKappaAccessible_pairFamily_one

/-- By literal HTT Lemma 5.4.7.1 (`isIndAccessible_sigmaObj_iff`), `∐ pairFamily` is
`IsIndAccessible.{0}` despite combining distinct minimal accessibility ranks `ℵ₀` and `ℵ₁`. -/
theorem isIndAccessible_pairFamily_coproduct :
    IsIndAccessible.{0} (∐ pairFamily) := by
  rw [isIndAccessible_sigmaObj_iff]
  intro i
  fin_cases i
  · exact ⟨Cardinal.aleph0.{0}, isIndKappaAccessible_pairFamily_zero⟩
  · exact ⟨Order.succ Cardinal.aleph0.{0}, isIndKappaAccessible_pairFamily_one⟩

/-- Negative control: `∐ pairFamily` is not `ℵ₀`-accessible in the literal `Ind_κ` sense, because
its second summand `N(ℕ)` fails `ℵ₀`-accessibility. -/
theorem not_isIndKappaAccessible_pairFamily_coproduct_aleph0 :
    ¬ IsIndKappaAccessible.{0} (∐ pairFamily) Cardinal.aleph0.{0} := by
  intro h
  have h1 : IsIndKappaAccessible.{0} (pairFamily 1) Cardinal.aleph0.{0} :=
    (isIndKappaAccessible_sigmaObj_iff pairFamily Cardinal.isRegular_aleph0).1 h 1
  exact not_isKappaAccessible_pairFamily_one_aleph0 (isIndKappaAccessible_iff.1 h1)

/-! ### 2. Non-poset binary coproduct: `spaces.{0} ⨿ printedPresheaves Δ[1]` -/

/-- Non-constant, non-poset family pairing the ∞-category of spaces with presheaves on `Δ[1]`. -/
def spacesAndPresheaves (b : Bool) : SSet.{1} :=
  if b then printedPresheaves (Δ[1] : SSet.{0}) else spaces.{0}

instance spacesAndPresheaves_quasicategory (b : Bool) : (spacesAndPresheaves b).Quasicategory := by
  cases b
  · exact inferInstanceAs spaces.{0}.Quasicategory
  · exact inferInstanceAs (printedPresheaves (Δ[1] : SSet.{0})).Quasicategory

/-- The coproduct `spaces.{0} ⨿ printedPresheaves Δ[1]` is literally accessible
(`IsIndAccessible.{0}`) by `isIndAccessible_sigmaObj_iff`. -/
theorem isIndAccessible_spacesAndPresheaves_coproduct :
    IsIndAccessible.{0} (∐ spacesAndPresheaves) := by
  rw [isIndAccessible_sigmaObj_iff]
  rintro (_ | _)
  · exact isIndAccessible_spaces
  · exact isIndAccessible_printedPresheaves (Δ[1] : SSet.{0})

/-- The same coproduct is accessible in the `AccessibleFunctorsDefinition.IsAccessible` predicate. -/
theorem accessibleFunctorsDef_isAccessible_spacesAndPresheaves_coproduct :
    AccessibleFunctorsDefinition.IsAccessible.{0} (∐ spacesAndPresheaves) := by
  rw [AccessibleFunctorsDefinition.isAccessible_sigmaObj_iff]
  rintro (_ | _)
  · exact AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2 isIndAccessible_spaces
  · exact AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2
      (isIndAccessible_printedPresheaves (Δ[1] : SSet.{0}))

/-! ### 3. Countably infinite coproducts (`ℕ` and `ULift.{1, 0} ℕ`) -/

/-- The countably infinite coproduct `∐ natFamily` of finite linear-order nerves `N(Fin (n + 2))`
is literally accessible (`IsIndAccessible.{0}`). -/
theorem isIndAccessible_natFamily_coproduct :
    IsIndAccessible.{0} (∐ natFamily) := by
  rw [isIndAccessible_sigmaObj_iff]
  intro n
  exact isIndAccessible_nerve (Fin (n + 2))

/-- Small-index (`Type 1` with `Small.{0}`) witness using `isIndAccessible_sigmaObj_of_smallIndex_iff`
on `ULift.{1, 0} ℕ`. -/
theorem isIndAccessible_uliftNatFamily_coproduct :
    IsIndAccessible.{0} (∐ fun n : ULift.{1, 0} ℕ ↦ natFamily n.down) := by
  rw [isIndAccessible_sigmaObj_of_smallIndex_iff]
  intro n
  exact isIndAccessible_nerve (Fin (n.down + 2))

/-! ### 4. Empty coproduct -/

/-- The empty coproduct in `SSet.{1}` is `ℵ₀`-accessible in the literal `Ind_κ` sense. -/
theorem isIndKappaAccessible_empty_coproduct_aleph0 :
    IsIndKappaAccessible.{0} (∐ (PEmpty.elim : PEmpty.{1} → SSet.{1})) Cardinal.aleph0.{0} :=
  isIndKappaAccessible_empty _ Cardinal.isRegular_aleph0

/-- The empty coproduct in `SSet.{1}` is literally accessible (`IsIndAccessible.{0}`). -/
theorem isIndAccessible_empty_coproduct :
    IsIndAccessible.{0} (∐ (PEmpty.elim : PEmpty.{1} → SSet.{1})) :=
  isIndAccessible_empty _

/-! ### 5. Negative control: one non-accessible summand breaks literal accessibility of `∐` -/

/-- `badFamily 0 = N(Fin 2)` is accessible while `badFamily 1 = N(Discrete (Type 0))` fails
`IsIndAccessible.{0}`, so `∐ badFamily` is not literally accessible. -/
theorem not_isIndAccessible_badFamily_coproduct :
    ¬ IsIndAccessible.{0} (∐ badFamily) := by
  intro h
  exact not_isIndAccessible_nerve_discrete_type ((isIndAccessible_sigmaObj_iff badFamily).1 h 1)

end

end HigherToposTheory.Examples.LiteralAccessibleCoproducts

module

import all Examples.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.LocalHomotopyDimensionPostnikov

/-!
# Unconditional convergence of Postnikov towers for ∞-topoi locally of finite homotopy dimension

Concrete moving witnesses for **HTT Proposition 7.2.1.10**
(`IsLocallyOfHomotopyDimensionLE.hasConvergentPostnikovTowers`):

* `P(a ← x → b)` (`presheaves span`): a nonconstant presheaf ∞-topos which is locally of homotopy
  dimension `≤ 0` (HTT Example 7.2.1.9) while failing global homotopy dimension `≤ 0`
  (`not_hasHomotopyDimensionLE_zero_span`). We witness unconditionally that Postnikov towers in
  `P(a ← x → b)` are convergent, that conditions `(1)` and `(2)` of HTT Proposition 5.5.6.26 are
  equivalent, that every object admits an effective epimorphism cover with lifts along
  `0`-connective morphisms, and that monotonicity of the local homotopy dimension bound also applies
  (e.g. `≤ 1`).
* `P(Δ¹)` (`presheaves (Δ[1] : SSet.{0})`): a nonconstant arrow-presheaf ∞-topos whose Postnikov
  towers converge unconditionally.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheoryExamples.PresheafHomotopyDimension
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory.PostnikovTowers (HasConvergentPostnikovTowers)
open scoped Simplicial

namespace HigherToposTheoryExamples.LocallyFiniteHomotopyDimensionConvergence

universe u

private theorem isInfinityTopos_presheaves (C : SSet.{u}) [C.Quasicategory] :
    IsInfinityTopos.{u, u + 1} (presheaves C) :=
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  isInfinityTopos_of_iso_presheaves (Iso.refl _)

/-- **HTT Proposition 7.2.1.10 for presheaves on the span `a ← x → b`.** Postnikov towers in
`P(a ← x → b)` converge unconditionally, even though `P(a ← x → b)` does not have global homotopy
dimension `≤ 0`. -/
example :
    (letI := (isInfinityTopos_presheaves span).connectivityAmbient.quasicategory;
      HasConvergentPostnikovTowers (presheaves span)) ∧
      ∃ t, IsFinal (presheaves span) t ∧ ¬ HasHomotopyDimensionLE (presheaves span) t 0 := by
  obtain ⟨t, ht⟩ := exists_isFinal_presheaves span
  exact ⟨(isLocallyOfHomotopyDimensionLE_zero_presheaves span).hasConvergentPostnikovTowers
      (isInfinityTopos_presheaves span),
    t, ht, not_hasHomotopyDimensionLE_zero_span ht⟩

/-- Conditions `(1)` and `(2)` of HTT Proposition 5.5.6.26 are unconditionally equivalent in
`P(a ← x → b)`. -/
example : PostnikovCriterion (presheaves span) :=
  (isLocallyOfHomotopyDimensionLE_zero_presheaves span).postnikovCriterion
    (isInfinityTopos_presheaves span)

/-- Every presheaf on `a ← x → b` admits an effective epimorphism from an object with lifts along
`0`-connective morphisms. -/
example (y : (presheaves span) _⦋0⦌) :
    ∃ (W : (presheaves span) _⦋0⦌) (c : Edge W y), IsEffectiveEpimorphism c ∧
      HasNConnectiveLifts (((0 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) W :=
  (isLocallyOfHomotopyDimensionLE_zero_presheaves span).exists_effectiveEpimorphism_hasNConnectiveLifts
    (isInfinityTopos_presheaves span) y

/-- Monotonicity of local homotopy dimension bounds: `P(a ← x → b)` is also locally of homotopy
dimension `≤ 1`, and its limit towers satisfy `LimitTowerLegsConnective`. -/
example :
    IsLocallyOfHomotopyDimensionLE.{0} (presheaves span) (1 : ℕ) ∧
      LimitTowerLegsConnective (presheaves span) := by
  have h1 : IsLocallyOfHomotopyDimensionLE.{0} (presheaves span) (1 : ℕ) :=
    (isLocallyOfHomotopyDimensionLE_zero_presheaves span).mono (by decide)
  exact ⟨h1, h1.limitTowerLegsConnective (isInfinityTopos_presheaves span)⟩

/-- **HTT Proposition 7.2.1.10 for presheaves on `Δ¹`.** Postnikov towers in `P(Δ¹)` converge
unconditionally. -/
example :
    letI := (isInfinityTopos_presheaves (Δ[1] : SSet.{0})).connectivityAmbient.quasicategory
    HasConvergentPostnikovTowers (presheaves (Δ[1] : SSet.{0})) :=
  (isLocallyOfHomotopyDimensionLE_zero_presheaves (Δ[1] : SSet.{0})).hasConvergentPostnikovTowers
    (isInfinityTopos_presheaves (Δ[1] : SSet.{0}))

end HigherToposTheoryExamples.LocallyFiniteHomotopyDimensionConvergence

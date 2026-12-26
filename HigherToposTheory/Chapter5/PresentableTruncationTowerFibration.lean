module

public import HigherToposTheory.Chapter5.PresentablePostnikovConvergence
public import HigherToposTheory.Chapter5.TruncationTowerFibration

/-!
# Truncation tower coCartesian fibrations for presentable ∞-categories

Discharges the truncation-reflectivity hypothesis of
`HigherToposTheory.Chapter5.TruncationTowerFibration` for every presentable
∞-category `C : SSet.{max (u + 1) w}`, using
`IsPresentableQuasicategory.isReflectiveSubcategory_truncated` (from
[HTT Proposition 5.5.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=515),
mounted in `HigherToposTheory.Chapter5.PresentablePostnikovConvergence`).

This supplies the unconditional coCartesian-fibration statements of
[HTT Remark 5.5.6.24](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=516)
(April 9, 2017, printed pp. 498–499) for arbitrary presentable ∞-categories:
- `isCocartesianFibration_proj_of_isPresentableQuasicategory`:
  `proj C : E ⟶ N(ℤ_{≥ 0}^∞)^op` is a coCartesian fibration.
- `isCocartesianFibration_pretowerProj_of_isPresentableQuasicategory`:
  `pretowerProj C : pretowerTotal C ⟶ N(ℤ_{≥ 0})^op` is a coCartesian fibration.
- `isCocartesianFibration_topToNatCorrespondence_of_isPresentableQuasicategory`:
  pulling back `proj C` along `∞ → n` yields a coCartesian fibration.
- `isCocartesianFibration_natToNatCorrespondence_of_isPresentableQuasicategory`:
  pulling back `proj C` along `m → n` (`n ≤ m`) yields a coCartesian fibration.

Note on scope: the final sentence of HTT Remark 5.5.6.24 (reformulating Postnikov
tower convergence as `C` being the homotopy limit of `⋯ → τ≤2 C → τ≤1 C → τ≤0 C`
via Proposition 3.3.3.1) is not proved here, so `docs/ledger.csv` row `5.5.6.24`
remains `planned`.
-/

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories

universe u w

namespace HigherToposTheory.TruncationTowerFibration

/-- **HTT Remark 5.5.6.24 (for presentable ∞-categories)**: for every presentable
∞-category `C`, `proj C : E ⟶ N(ℤ_{≥ 0}^∞)^op` is unconditionally a coCartesian
fibration. -/
theorem isCocartesianFibration_proj_of_isPresentableQuasicategory
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) :
    IsCocartesianFibration (proj C) :=
  isCocartesianFibration_proj fun n ↦
    hC.isReflectiveSubcategory_truncated (k := (n : ℤ)) (by omega)

/-- **HTT Remark 5.5.6.24 (pretower, for presentable ∞-categories)**: for every
presentable ∞-category `C`, `pretowerProj C : pretowerTotal C ⟶ N(ℤ_{≥ 0})^op` is
unconditionally a coCartesian fibration. -/
theorem isCocartesianFibration_pretowerProj_of_isPresentableQuasicategory
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) :
    IsCocartesianFibration (pretowerProj C) :=
  isCocartesianFibration_pretowerProj fun n ↦
    hC.isReflectiveSubcategory_truncated (k := (n : ℤ)) (by omega)

/-- **HTT Remark 5.5.6.24 (edge `∞ → n`, for presentable ∞-categories)**: for every
presentable ∞-category `C` and `n : ℕ`, the pullback of `proj C` along `∞ → n` is
unconditionally a coCartesian fibration. -/
theorem isCocartesianFibration_topToNatCorrespondence_of_isPresentableQuasicategory
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) (n : ℕ) :
    IsCocartesianFibration (topToNatCorrespondence C n).projection :=
  isCocartesianFibration_topToNatCorrespondence n
    (hC.isReflectiveSubcategory_truncated (k := (n : ℤ)) (by omega))

/-- **HTT Remark 5.5.6.24 (edge `m → n`, for presentable ∞-categories)**: for every
presentable ∞-category `C` and `n ≤ m`, the pullback of `proj C` along `m → n` is
unconditionally a coCartesian fibration. -/
theorem isCocartesianFibration_natToNatCorrespondence_of_isPresentableQuasicategory
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) {n m : ℕ} (hnm : n ≤ m) :
    IsCocartesianFibration (natToNatCorrespondence C hnm).projection :=
  isCocartesianFibration_natToNatCorrespondence hnm
    (hC.isReflectiveSubcategory_truncated (k := (n : ℤ)) (by omega))

end HigherToposTheory.TruncationTowerFibration

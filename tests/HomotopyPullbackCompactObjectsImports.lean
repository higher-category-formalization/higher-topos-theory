module

import HigherToposTheory.Chapter5.HomotopyPullbackCompactObjects

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

/-- Complete list of public declarations exported by
`HigherToposTheory.Chapter5.HomotopyPullbackCompactObjects`. -/
def exportedDeclarations : List Lean.Name := [
  ``HigherToposTheory.IsJoyalHomotopyCartesian.hasSmallKappaFilteredColimits,
  ``HigherToposTheory.IsJoyalHomotopyCartesian.isColimitDiagram_iff_of_smallKappaContinuous,
  ``HigherToposTheory.IsJoyalHomotopyCartesian.isSmallKappaContinuous_fst,
  ``HigherToposTheory.IsJoyalHomotopyCartesian.isSmallKappaContinuous_snd,
  ``HigherToposTheory.IsJoyalHomotopyCartesian.geometric_corepresentingConeComparison,
  ``HigherToposTheory.IsJoyalHomotopyCartesian.isKappaCompactObject,
  ``HigherToposTheory.IsJoyalHomotopyCartesian.smallKappaFilteredColimits_and_compactObjects_of_isSmallKappaContinuous,
  ``HigherToposTheory.IsJoyalHomotopyCartesian.hasKappaFilteredColimits,
  ``HigherToposTheory.IsJoyalHomotopyCartesian.isKappaContinuous_fst,
  ``HigherToposTheory.IsJoyalHomotopyCartesian.isKappaContinuous_snd,
  ``HigherToposTheory.IsJoyalHomotopyCartesian.isKappaCompactObject_of_isKappaContinuous
]

universe u v shape

/-- Multi-step derivation 1: starting from a strict pullback square along a categorical
fibration with `κ`-continuous cospan legs, pass to `IsJoyalHomotopyCartesian`, restrict
continuity to an independent shape universe `shape`, transport the common-image compactness
hypothesis across `sq.w`, and deduce both small `κ`-filtered colimit preservation on the
projections and corepresented colimit preservation on every small `κ`-filtered colimit cone. -/
example {P X B Y : SSet.{u}} [P.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y} {κ : Cardinal.{v}}
    (sq : IsPullback a b p q) (hfib : categoricalFibrations p)
    (hp : IsKappaContinuous p κ) (hq : IsKappaContinuous q κ)
    (v : P _⦋0⦌)
    (hX : IsKappaCompactObject.{u, v, shape} κ (a.app (op ⦋0⦌) v))
    (hB : IsKappaCompactObject.{u, v, shape} κ (b.app (op ⦋0⦌) v))
    (hY : IsKappaCompactObject.{u, v, shape} κ ((b ≫ q).app (op ⦋0⦌) v))
    {K : SSet.{u}} [FunctorToTypes.Small.{shape} K] (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ P) (hc : IsColimitDiagram c) :
    IsSmallKappaContinuous.{u, v, shape} a κ ∧
    IsSmallKappaContinuous.{u, v, shape} b κ ∧
    IsColimitDiagram (liftCorepresentingCone c ≫ corepresentingSpaces (SSet.const v)) := by
  let : B.Quasicategory := hq.domain.quasicategory
  have hCart : IsJoyalHomotopyCartesian a b p q :=
    IsJoyalHomotopyCartesian.of_isPullback sq hfib
  have hp' : IsSmallKappaContinuous.{u, v, shape} p κ := hp.of_indexSize
  have hq' : IsSmallKappaContinuous.{u, v, shape} q κ := hq.of_indexSize
  have hY' : IsKappaCompactObject.{u, v, shape} κ ((a ≫ p).app (op ⦋0⦌) v) := by
    rwa [sq.w]
  have hComp : IsKappaCompactObject.{u, v, shape} κ v :=
    hCart.isKappaCompactObject hp' hq' v hX hB hY'
  have hP : HasSmallKappaFilteredColimits.{u, v, shape} P κ :=
    hCart.hasSmallKappaFilteredColimits hp' hq'
  refine ⟨hCart.isSmallKappaContinuous_fst hp' hq', hCart.isSmallKappaContinuous_snd hp' hq', ?_⟩
  have hComp' : IsKappaCompactObject.{u, v, shape} κ (SSet.yonedaEquiv (SSet.const v)) := by
    simpa only [SSet.yonedaEquiv_const] using hComp
  exact (isKappaCompactObject_iff_corepresentingSpaces hP (SSet.const v)).1 hComp' hK c hc

/-- Multi-step derivation 2: given a Joyal homotopy Cartesian square with small `κ`-continuous
cospan legs and a small `κ`-filtered diagram `d : K ⟶ P`, construct a colimit cone `c`
extending `d` via Clause (1), verify that both projected cones `c ≫ a` and `c ≫ b` are
colimit diagrams, and apply Clause (2) together with `isColimitDiagram_corepresentingSpaces_iff`
to establish the geometric weak equivalence on `corepresentingConeComparison (SSet.const v) c`. -/
example {P X B Y : SSet.{u}} [P.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y} {κ : Cardinal.{v}}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hp : IsSmallKappaContinuous.{u, v, shape} p κ)
    (hq : IsSmallKappaContinuous.{u, v, shape} q κ)
    (v : P _⦋0⦌)
    (hX : IsKappaCompactObject.{u, v, shape} κ (a.app (op ⦋0⦌) v))
    (hB : IsKappaCompactObject.{u, v, shape} κ (b.app (op ⦋0⦌) v))
    (hY : IsKappaCompactObject.{u, v, shape} κ ((a ≫ p).app (op ⦋0⦌) v))
    {K : SSet.{u}} [FunctorToTypes.Small.{shape} K] (hK : IsKappaFiltered K κ)
    (d : K ⟶ P) :
    ∃ c : simplicialRightCone K ⟶ P,
      simplicialRightConeDiagram.app K ≫ c = d ∧
      IsColimitDiagram (c ≫ a) ∧
      IsColimitDiagram (c ≫ b) ∧
      simplicialGeometricWeakEquivalences (corepresentingConeComparison (SSet.const v) c).left := by
  have hBoth := sq.smallKappaFilteredColimits_and_compactObjects_of_isSmallKappaContinuous hp hq
  obtain ⟨c, hd, hc⟩ := hBoth.1.exists_colimit hK d
  have hProj := (sq.isColimitDiagram_iff_of_smallKappaContinuous hp hq hK c).1 hc
  have hComp : IsKappaCompactObject.{u, v, shape} κ (SSet.yonedaEquiv (SSet.const v)) := by
    simpa only [SSet.yonedaEquiv_const] using hBoth.2 v hX hB hY
  have hSpace :=
    (isKappaCompactObject_iff_corepresentingSpaces hBoth.1 (SSet.const v)).1 hComp hK c hc
  exact ⟨c, hd, hProj.1, hProj.2,
    (isColimitDiagram_corepresentingSpaces_iff (SSet.const v) c).1 hSpace⟩

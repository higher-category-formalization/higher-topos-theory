module

public import HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks
public import HigherToposTheory.Chapter5.CompactDiagramObjectsRelative
import HigherToposTheory.Chapter5.HomotopyPullbackColimits
import HigherToposTheory.Chapter5.FilteredStageUnion
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Filtered colimits and compact objects in Joyal homotopy pullbacks

[HTT Lemma 5.4.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=455),
April 2017 edition, printed pp. 437–438.

Given a Joyal homotopy Cartesian square of quasicategories
```
P --a--> X
|        |
b        p
v        v
B --q--> Y
```
and a regular cardinal `κ` such that `X` and `B` admit small `κ`-filtered colimits
and both `p` and `q` preserve them:

1. `IsJoyalHomotopyCartesian.hasSmallKappaFilteredColimits` (**HTT Lemma 5.4.5.7 (1)**):
   the homotopy pullback `P` admits small `κ`-filtered colimits, detected and preserved by
   `a` and `b`.
2. `IsJoyalHomotopyCartesian.isKappaCompactObject` (**HTT Lemma 5.4.5.7 (2)**):
   a vertex `v` of `P` is `κ`-compact whenever `a(v)` in `X`, `b(v)` in `B`, and their
   common image `(a ≫ p)(v) = (b ≫ q)(v)` in `Y` are `κ`-compact.

The simplicial universe `u`, the cardinal universe `v`, and the indexing-shape size
universe `shape` are independent. Common-universe versions using `HasKappaFilteredColimits`
and `IsKappaContinuous` are also provided.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v shape

namespace HigherToposTheory

noncomputable section

variable {P X B Y : SSet.{u}} {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
  {κ : Cardinal.{v}}

/-! ### Clause (1): existence, detection, and preservation of small `κ`-filtered colimits -/

/-- **HTT Lemma 5.4.5.7 (1).** In a Joyal homotopy Cartesian square of quasicategories
where `X` and `B` admit small `κ`-filtered colimits and `p : X ⟶ Y`, `q : B ⟶ Y`
preserve them, the homotopy pullback `P` admits small `κ`-filtered colimits. -/
theorem IsJoyalHomotopyCartesian.hasSmallKappaFilteredColimits
    [P.Quasicategory]
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hp : IsSmallKappaContinuous.{u, v, shape} p κ)
    (hq : IsSmallKappaContinuous.{u, v, shape} q κ) :
    HasSmallKappaFilteredColimits.{u, v, shape} P κ := by
  let : X.Quasicategory := hp.domain.quasicategory
  let : B.Quasicategory := hq.domain.quasicategory
  let : Y.Quasicategory := hp.codomain
  exact ⟨inferInstance, hp.domain.isRegular, fun hK f ↦
    (sq.colimits _ (hp.domain.exists_colimit hK) (hq.domain.exists_colimit hK)
      (hp.preserves_colimit hK) (hq.preserves_colimit hK)).2 f⟩

/-- In the setting of **HTT Lemma 5.4.5.7**, the projections `a : P ⟶ X` and `b : P ⟶ B`
jointly detect small `κ`-filtered colimit diagrams. -/
theorem IsJoyalHomotopyCartesian.isColimitDiagram_iff_of_smallKappaContinuous
    [P.Quasicategory]
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hp : IsSmallKappaContinuous.{u, v, shape} p κ)
    (hq : IsSmallKappaContinuous.{u, v, shape} q κ)
    {K : SSet.{u}} [FunctorToTypes.Small.{shape} K] (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ P) :
    IsColimitDiagram c ↔ IsColimitDiagram (c ≫ a) ∧ IsColimitDiagram (c ≫ b) := by
  let : X.Quasicategory := hp.domain.quasicategory
  let : B.Quasicategory := hq.domain.quasicategory
  let : Y.Quasicategory := hp.codomain
  exact (sq.colimits K (hp.domain.exists_colimit hK) (hq.domain.exists_colimit hK)
    (hp.preserves_colimit hK) (hq.preserves_colimit hK)).1 c

/-- The first projection `a : P ⟶ X` of a Joyal homotopy pullback preserves small
`κ`-filtered colimits. -/
theorem IsJoyalHomotopyCartesian.isSmallKappaContinuous_fst
    [P.Quasicategory]
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hp : IsSmallKappaContinuous.{u, v, shape} p κ)
    (hq : IsSmallKappaContinuous.{u, v, shape} q κ) :
    IsSmallKappaContinuous.{u, v, shape} a κ :=
  ⟨sq.hasSmallKappaFilteredColimits hp hq, hp.domain.quasicategory,
    fun hK c hc ↦ ((sq.isColimitDiagram_iff_of_smallKappaContinuous hp hq hK c).1 hc).1⟩

/-- The second projection `b : P ⟶ B` of a Joyal homotopy pullback preserves small
`κ`-filtered colimits. -/
theorem IsJoyalHomotopyCartesian.isSmallKappaContinuous_snd
    [P.Quasicategory]
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hp : IsSmallKappaContinuous.{u, v, shape} p κ)
    (hq : IsSmallKappaContinuous.{u, v, shape} q κ) :
    IsSmallKappaContinuous.{u, v, shape} b κ :=
  ⟨sq.hasSmallKappaFilteredColimits hp hq, hq.domain.quasicategory,
    fun hK c hc ↦ ((sq.isColimitDiagram_iff_of_smallKappaContinuous hp hq hK c).1 hc).2⟩

/-! ### Clause (2): `κ`-compact objects in Joyal homotopy pullbacks -/

private theorem geometric_corepresentingConeComparison_iff_of_categoricalEquivalence
    {C D K : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {e : C ⟶ D} (he : categoricalEquivalences e) (hK : IsKappaFiltered K κ)
    (x : (Δ[0] : SSet.{u}) ⟶ C) (c : simplicialRightCone K ⟶ C) :
    simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left ↔
      simplicialGeometricWeakEquivalences (corepresentingConeComparison (x ≫ e) (c ≫ e)).left := by
  have hω : HigherToposTheory.IsFiltered K := (isFiltered_iff K).2
    ⟨hK.1, fun {L} hL f ↦ by
      let : L.Finite := hL
      exact hK.2.2 (hasCardinalLT_of_finite L.N κ hK.2.1.aleph0_le) f⟩
  obtain ⟨J, hJ, i, hf, hi⟩ :=
    exists_cofinal_filteredPoset_of_cardinal_le (D := ULift.{u} ℕ) hω (by simp)
  let : CategoryTheory.IsFiltered J := isFiltered_poset_of_isKappaFiltered_nerve hf
  let r := simplicialRightConeFunctor.map i
  rw [geometric_corepresentingConeComparison_iff_cofinal_restriction hi x c,
    geometric_corepresentingConeComparison_iff_cofinal_restriction hi (x ≫ e) (c ≫ e),
    ← Category.assoc r c e]
  let : (simplicialRightCone (nerve J)).Quasicategory :=
    quasicategory_simplicialJoin (nerve J) (Δ[0] : SSet.{u})
  let m := corepresentingLeftFibrationMap e (x := x) (c := r ≫ c) rfl rfl
  exact filteredFamilyComparison_iff_of_categoricalEquivalence m
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_corepresentingLeftFibration x (r ≫ c)))
    ((isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_corepresentingLeftFibration (x ≫ e) ((r ≫ c) ≫ e)))
    (categoricalEquivalences_corepresentingLeftFibrationMap he rfl rfl)

/-- In a Joyal homotopy Cartesian square of quasicategories, the geometric corepresenting
cone comparison at a point `x` and `κ`-filtered cone `c` in `P` follows from the
corresponding comparisons in `X`, `B`, and `Y`. -/
theorem IsJoyalHomotopyCartesian.geometric_corepresentingConeComparison
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    (sq : IsJoyalHomotopyCartesian a b p q)
    {K : SSet.{u}} (hK : IsKappaFiltered K κ)
    (x : (Δ[0] : SSet.{u}) ⟶ P) (c : simplicialRightCone K ⟶ P)
    (hX : simplicialGeometricWeakEquivalences (corepresentingConeComparison (x ≫ a) (c ≫ a)).left)
    (hB : simplicialGeometricWeakEquivalences (corepresentingConeComparison (x ≫ b) (c ≫ b)).left)
    (hY : simplicialGeometricWeakEquivalences
      (corepresentingConeComparison ((x ≫ b) ≫ q) ((c ≫ b) ≫ q)).left) :
    simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  obtain ⟨sq₀, X', B', hB', p', q', i, j, hi, hj, hf, he, he', hgap⟩ := sq
  let : InnerFibration p' :=
    ((quasicategoryIsofibrations_iff p').1
      ((categoricalFibrations_iff_quasicategoryIsofibrations p').1 hf)).1
  let : X'.Quasicategory := quasicategory_of_innerFibration p'
  let T := pullback p' q'
  let pb := IsPullback.of_hasPullback p' q'
  let : InnerFibration (pullback.snd p' q') :=
    ((quasicategoryIsofibrations_iff _).1
      (quasicategoryIsofibrations.of_isPullback pb
        ((categoricalFibrations_iff_quasicategoryIsofibrations p').1 hf))).1
  let : T.Quasicategory := quasicategory_of_innerFibration (pullback.snd p' q')
  let gap : P ⟶ T := joyalPullbackGap sq₀ i j hi hj
  apply (geometric_corepresentingConeComparison_iff_of_categoricalEquivalence hgap hK x c).2
  apply geometric_corepresenting_of_isPullback pb hf hK (x ≫ gap) (c ≫ gap)
  · rw [Category.assoc, joyalPullbackGap_fst, Category.assoc, joyalPullbackGap_fst,
      ← Category.assoc, ← Category.assoc]
    exact (geometric_corepresentingConeComparison_iff_of_categoricalEquivalence
      he hK (x ≫ a) (c ≫ a)).1 hX
  · rw [Category.assoc, joyalPullbackGap_snd, Category.assoc, joyalPullbackGap_snd,
      ← Category.assoc, ← Category.assoc]
    exact (geometric_corepresentingConeComparison_iff_of_categoricalEquivalence
      he' hK (x ≫ b) (c ≫ b)).1 hB
  · have hxY : ((x ≫ gap) ≫ pullback.snd p' q') ≫ q' = (x ≫ b) ≫ q := by
      simp only [gap, Category.assoc, joyalPullbackGap_snd_assoc, hj]
    have hcY : ((c ≫ gap) ≫ pullback.snd p' q') ≫ q' = (c ≫ b) ≫ q := by
      simp only [gap, Category.assoc, joyalPullbackGap_snd_assoc, hj]
    rw [hxY, hcY]
    exact hY

/-- **HTT Lemma 5.4.5.7 (2).** In a Joyal homotopy Cartesian square of quasicategories
where `X` and `B` admit small `κ`-filtered colimits and `p : X ⟶ Y`, `q : B ⟶ Y`
preserve them, a vertex `v` of `P` is `κ`-compact whenever `a(v)` in `X`, `b(v)` in `B`,
and their common image `(a ≫ p)(v) = (b ≫ q)(v)` in `Y` are `κ`-compact. -/
theorem IsJoyalHomotopyCartesian.isKappaCompactObject
    [P.Quasicategory]
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hp : IsSmallKappaContinuous.{u, v, shape} p κ)
    (hq : IsSmallKappaContinuous.{u, v, shape} q κ)
    (v : P _⦋0⦌)
    (hX : IsKappaCompactObject.{u, v, shape} κ (a.app (op ⦋0⦌) v))
    (hB : IsKappaCompactObject.{u, v, shape} κ (b.app (op ⦋0⦌) v))
    (hY : IsKappaCompactObject.{u, v, shape} κ ((a ≫ p).app (op ⦋0⦌) v)) :
    IsKappaCompactObject.{u, v, shape} κ v := by
  let : X.Quasicategory := hp.domain.quasicategory
  let : B.Quasicategory := hq.domain.quasicategory
  let : Y.Quasicategory := hp.codomain
  have hP := sq.hasSmallKappaFilteredColimits hp hq
  rw [← SSet.yonedaEquiv_const v]
  apply (isKappaCompactObject_iff_corepresentingSpaces hP (SSet.const v)).2
  intro K _ hK c hc
  apply (isColimitDiagram_corepresentingSpaces_iff (SSet.const v) c).2
  have ⟨hcX, hcB⟩ := (sq.isColimitDiagram_iff_of_smallKappaContinuous hp hq hK c).1 hc
  have hcY : IsColimitDiagram ((c ≫ b) ≫ q) := hq.preserves_colimit hK (c ≫ b) hcB
  apply sq.geometric_corepresentingConeComparison hK (SSet.const v) c
  · apply (isColimitDiagram_corepresentingSpaces_iff (SSet.const v ≫ a) (c ≫ a)).1
    exact (isKappaCompactObject_iff_corepresentingSpaces hp.domain (SSet.const v ≫ a)).1
      (by simpa only [SSet.const_comp, SSet.yonedaEquiv_const] using hX) hK (c ≫ a) hcX
  · apply (isColimitDiagram_corepresentingSpaces_iff (SSet.const v ≫ b) (c ≫ b)).1
    exact (isKappaCompactObject_iff_corepresentingSpaces hq.domain (SSet.const v ≫ b)).1
      (by simpa only [SSet.const_comp, SSet.yonedaEquiv_const] using hB) hK (c ≫ b) hcB
  · apply (isColimitDiagram_corepresentingSpaces_iff
      ((SSet.const v ≫ b) ≫ q) ((c ≫ b) ≫ q)).1
    exact (isKappaCompactObject_iff_corepresentingSpaces hY.1 ((SSet.const v ≫ b) ≫ q)).1
      (by rw [Category.assoc, ← sq.w, SSet.const_comp, SSet.yonedaEquiv_const]; exact hY)
      hK ((c ≫ b) ≫ q) hcY

/-- **HTT Lemma 5.4.5.7 (clauses (1) and (2) combined).** For a Joyal homotopy Cartesian
square of quasicategories whose legs `p : X ⟶ Y` and `q : B ⟶ Y` are `κ`-continuous,
the homotopy pullback `P` admits small `κ`-filtered colimits and detects `κ`-compactness
from `X`, `B`, and `Y`. -/
theorem IsJoyalHomotopyCartesian.smallKappaFilteredColimits_and_compactObjects_of_isSmallKappaContinuous
    [P.Quasicategory]
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hp : IsSmallKappaContinuous.{u, v, shape} p κ)
    (hq : IsSmallKappaContinuous.{u, v, shape} q κ) :
    HasSmallKappaFilteredColimits.{u, v, shape} P κ ∧
      ∀ v : P _⦋0⦌,
        IsKappaCompactObject.{u, v, shape} κ (a.app (op ⦋0⦌) v) →
        IsKappaCompactObject.{u, v, shape} κ (b.app (op ⦋0⦌) v) →
        IsKappaCompactObject.{u, v, shape} κ ((a ≫ p).app (op ⦋0⦌) v) →
        IsKappaCompactObject.{u, v, shape} κ v :=
  ⟨sq.hasSmallKappaFilteredColimits hp hq, fun v hX hB hY ↦
    sq.isKappaCompactObject hp hq v hX hB hY⟩

/-! ### Common-universe corollaries -/

/-- Common-universe form of **HTT Lemma 5.4.5.7 (1)** for `HasKappaFilteredColimits`
and `IsKappaContinuous`. -/
theorem IsJoyalHomotopyCartesian.hasKappaFilteredColimits
    [P.Quasicategory]
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hp : IsKappaContinuous p κ)
    (hq : IsKappaContinuous q κ) :
    HasKappaFilteredColimits P κ := by
  let : X.Quasicategory := hp.domain.quasicategory
  let : B.Quasicategory := hq.domain.quasicategory
  let : Y.Quasicategory := hp.codomain
  exact ⟨inferInstance, hp.domain.isRegular, fun hK f ↦
    (sq.colimits _ (hp.domain.exists_colimit hK) (hq.domain.exists_colimit hK)
      (hp.preserves_colimit hK) (hq.preserves_colimit hK)).2 f⟩

/-- Common-universe `κ`-continuity of the first projection `a : P ⟶ X`. -/
theorem IsJoyalHomotopyCartesian.isKappaContinuous_fst
    [P.Quasicategory]
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hp : IsKappaContinuous p κ)
    (hq : IsKappaContinuous q κ) :
    IsKappaContinuous a κ := by
  let : X.Quasicategory := hp.domain.quasicategory
  let : B.Quasicategory := hq.domain.quasicategory
  let : Y.Quasicategory := hp.codomain
  exact ⟨sq.hasKappaFilteredColimits hp hq, hp.domain.quasicategory, fun hK c hc ↦
    ((sq.colimits _ (hp.domain.exists_colimit hK) (hq.domain.exists_colimit hK)
      (hp.preserves_colimit hK) (hq.preserves_colimit hK)).1 c).1 hc |>.1⟩

/-- Common-universe `κ`-continuity of the second projection `b : P ⟶ B`. -/
theorem IsJoyalHomotopyCartesian.isKappaContinuous_snd
    [P.Quasicategory]
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hp : IsKappaContinuous p κ)
    (hq : IsKappaContinuous q κ) :
    IsKappaContinuous b κ := by
  let : X.Quasicategory := hp.domain.quasicategory
  let : B.Quasicategory := hq.domain.quasicategory
  let : Y.Quasicategory := hp.codomain
  exact ⟨sq.hasKappaFilteredColimits hp hq, hq.domain.quasicategory, fun hK c hc ↦
    ((sq.colimits _ (hp.domain.exists_colimit hK) (hq.domain.exists_colimit hK)
      (hp.preserves_colimit hK) (hq.preserves_colimit hK)).1 c).1 hc |>.2⟩

/-- Common-universe form of **HTT Lemma 5.4.5.7 (2)** for `IsKappaContinuous`. -/
theorem IsJoyalHomotopyCartesian.isKappaCompactObject_of_isKappaContinuous
    [P.Quasicategory]
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hp : IsKappaContinuous p κ)
    (hq : IsKappaContinuous q κ)
    (v : P _⦋0⦌)
    (hX : IsKappaCompactObject.{u, v, u} κ (a.app (op ⦋0⦌) v))
    (hB : IsKappaCompactObject.{u, v, u} κ (b.app (op ⦋0⦌) v))
    (hY : IsKappaCompactObject.{u, v, u} κ ((a ≫ p).app (op ⦋0⦌) v)) :
    IsKappaCompactObject.{u, v, u} κ v :=
  sq.isKappaCompactObject hp.of_indexSize hq.of_indexSize v hX hB hY

end

end HigherToposTheory

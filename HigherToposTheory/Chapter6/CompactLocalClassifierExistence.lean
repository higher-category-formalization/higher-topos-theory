module

public import HigherToposTheory.Chapter6.CompactLocalClassifiers
public import HigherToposTheory.Chapter6.ObjectClassifierToposCharacterization
public import HigherToposTheory.Chapter6.RelativeCompactCartesianPushouts
public import HigherToposTheory.Chapter6.ArrowClassLocalityLimits
public import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
public import HigherToposTheory.Chapter6.ToposCompactPullbackClosure

/-!
# HTT Proposition 6.1.6.7 and Theorem 6.1.6.8 without hypotheses

HTT Proposition 6.1.6.7 (`CompactLocalClassifiers`) and the forward direction of HTT Theorem
6.1.6.8 (`ObjectClassifierToposCharacterization`) are stated there under two checked hypotheses.
Both are discharged here:

* `RelativeCompactCartesianPushoutHypothesis X τ` is
  [HTT Lemma 6.1.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=586), proved as
  `isRelativelyKappaCompact_fourth_of_cartesianPushoutSquares`. Its printed preconditions (`X`
  presentable with universal colimits, `κ`-accessible for a regular `κ < τ`, `τ` regular, and the
  `τ`-compact objects closed under pullbacks) hold wherever the hypothesis is used
  (`relativeCompactCartesianPushoutHypothesis_of_isKappaAccessible`).
* `ArrowClassLocalityPreservesLimits S_τ` is the `(2) ⇔ (3)` clause of HTT Lemma 6.1.3.7, proved
  for every pullback-stable class as `arrowClassLocalityPreservesLimits`.

## Main results

* `exists_classifyingObject_relativelyKappaCompactLocalClass_threshold`: **HTT Proposition
  6.1.6.7 as printed**: for a presentable `X` with universal small colimits and a local class
  `S`, there is `κ₀` such that for every regular `τ ≥ κ₀`, `S_τ` is local and has a classifying
  object. This uses `relativeCompactCartesianPushoutHypothesis_of_le` (HTT Lemma 6.1.6.6 at every
  regular rank above an accessibility rank, without pullback closure of compact objects).
* `isLocalMorphismClass_relativelyKappaCompactLocalClass_of_pullbackClosed`: `S_τ` is local.
* `exists_classifyingObject_relativelyKappaCompactLocalClass_of_presentable` (fixed rank),
  `exists_classifyingObject_relativelyKappaCompactLocalClass_above_of_presentable` (a rank above
  any cutoff) and `exists_threshold_for_all_sharp_relativelyKappaCompactLocalClass_of_presentable`
  (every uncountable regular rank `τ ≥ σ` sharply larger than an accessibility rank): HTT
  Proposition 6.1.6.7.
* `IsInfinityTopos.exists_isPullbackClosedCompactObjects_threshold`: in any ∞-topos `X`, the
  `τ`-compact objects are closed under pullbacks for every regular cardinal `τ ≥ κ₀` (no sharpness
  hypothesis).
* `IsInfinityTopos.exists_classifyingObject_relativelyKappaCompactLocalClass_threshold`: HTT
  Proposition 6.1.6.7 in its printed regular-rank threshold form for every ∞-topos `X` and every
  local class `S`.
* `IsInfinityTopos.exists_relativelyCompactClassifiers` and
  `isInfinityTopos_iff_universal_and_relativelyCompactClassifiers`: **HTT Theorem 6.1.6.8** in its
  exact printed form (for every regular cardinal `κ ≥ κ₀`, no sharpness hypothesis).
* `IsInfinityTopos.exists_sharpRelativelyCompactClassifiers_of_presentable` and
  `isInfinityTopos_iff_universal_and_sharpRelativelyCompactClassifiers_of_presentable`: the
  earlier sharp-rank threshold forms of HTT Theorem 6.1.6.8, kept for compatibility.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### 1. The two hypotheses -/

/-- **HTT Lemma 6.1.6.6 at rank `τ`**, for `X : SSet.{u + 1}` under its printed preconditions:
`X` is presentable with universal small colimits and `κ`-accessible for a regular `κ < τ`, `τ`
is regular, and the `τ`-compact objects of `X` are closed under pullbacks. Then relative
`τ`-compactness passes to the fourth component of a Cartesian transformation of pushout squares
(`RelativeCompactCartesianPushoutHypothesis X τ`). -/
theorem relativeCompactCartesianPushoutHypothesis_of_isKappaAccessible
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {κ τ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hτ : τ.IsRegular) (hκτ : κ < τ) (hPull : IsPullbackClosedCompactObjects X τ) :
    RelativeCompactCartesianPushoutHypothesis X τ := by
  have hAmb : IsKappaAccessibleQuasicategoryInAmbient.{u, u, 0} X κ :=
    IsKappaAccessibleQuasicategory.isKappaAccessibleQuasicategoryInAmbient.{u, u, 0} hAcc
  intro α hα hσ h00 h10 h01
  exact isRelativelyKappaCompact_fourth_of_cartesianPushoutSquares.{u, u, 0}
    hAcc.1.isRegular hτ hκτ hPres hAmb hUniv hPull α hα hσ h00 h10 h01

/-- **HTT Lemma 6.1.6.6 at every regular rank `τ ≥ κ`**, for `X : SSet.{u + 1}` presentable with
universal small colimits and `κ`-accessible. Unlike
`relativeCompactCartesianPushoutHypothesis_of_isKappaAccessible`, the `τ`-compact objects need
not be closed under pullbacks
(`isRelativelyKappaCompact_fourth_of_cartesianPushoutSquares_of_le`). -/
theorem relativeCompactCartesianPushoutHypothesis_of_le
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {κ τ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hτ : τ.IsRegular) (hκτ : κ ≤ τ) :
    RelativeCompactCartesianPushoutHypothesis X τ := by
  have hAmb : IsKappaAccessibleQuasicategoryInAmbient.{u, u, 0} X κ :=
    IsKappaAccessibleQuasicategory.isKappaAccessibleQuasicategoryInAmbient.{u, u, 0} hAcc
  intro α hα hσ h00 h10 h01
  exact isRelativelyKappaCompact_fourth_of_cartesianPushoutSquares_of_le.{u, u, 0}
    hAcc.1.isRegular hτ hκτ hPres hAmb hUniv α hα hσ h00 h10 h01

/-- The `(2) ⇔ (3)` clause of HTT Lemma 6.1.3.7 for `S_τ`, in a quasicategory with small colimits
and universal small colimits and for a pullback-stable class `S`. -/
theorem arrowClassLocalityPreservesLimits_relativelyKappaCompactLocalClass
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)} (hS : IsPullbackStableArrowClass S) (τ : Cardinal.{u}) :
    ArrowClassLocalityPreservesLimits (relativelyKappaCompactLocalClass X S τ) :=
  arrowClassLocalityPreservesLimits hColim hUniv
    (isPullbackStableArrowClass_relativelyKappaCompactLocalClass hS τ)

/-! ### 2. HTT Proposition 6.1.6.7 -/

/-- **Locality of `S_τ`** (first half of HTT Proposition 6.1.6.7): in a presentable quasicategory
`X : SSet.{u + 1}` with universal small colimits and a local class `S`, for every regular
`τ > κ` with `X` `κ`-accessible and `X^τ` closed under pullbacks, the class
`S_τ = S ∩ relativelyKappaCompactArrows X τ` is local. -/
theorem isLocalMorphismClass_relativelyKappaCompactLocalClass_of_pullbackClosed
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {κ τ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hτ : τ.IsRegular) (hκτ : κ < τ) (hPull : IsPullbackClosedCompactObjects X τ)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S) :
    LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
      (relativelyKappaCompactLocalClass X S τ) :=
  isLocalMorphismClass_relativelyKappaCompactLocalClass hPres.2 hUniv hAcc hτ hκτ hS
    (relativeCompactCartesianPushoutHypothesis_of_isKappaAccessible hPres hUniv hAcc hτ hκτ hPull)

/-- **HTT Proposition 6.1.6.7 (fixed pullback-closed rank `τ`).** Let `X : SSet.{u + 1}` be a
presentable quasicategory with universal small colimits, `κ`-accessible, `S` a local class and
`τ > κ` regular with `X^τ` closed under pullbacks. Then `S_τ` is local, has essentially small
restricted slices, and admits a classifying object. -/
theorem exists_classifyingObject_relativelyKappaCompactLocalClass_of_presentable
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {κ τ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hτ : τ.IsRegular) (hκτ : κ < τ) (hPull : IsPullbackClosedCompactObjects X τ)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S) :
    LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
        (relativelyKappaCompactLocalClass X S τ) ∧
      (∀ x : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u}
        (arrowClassSlice (relativelyKappaCompactLocalClass X S τ) x : SSet.{u + 1})) ∧
      ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactLocalClass X S τ) y :=
  exists_classifyingObject_relativelyKappaCompactLocalClass_of_pullbackClosed hPres.1.1 hPres.2
    hUniv hAcc hτ hκτ hS
    (relativeCompactCartesianPushoutHypothesis_of_isKappaAccessible hPres hUniv hAcc hτ hκτ hPull)
    (arrowClassLocalityPreservesLimits_relativelyKappaCompactLocalClass hPres.2 hUniv hS.1 τ)

/-- **HTT Proposition 6.1.6.7 (as printed).** Let `X : SSet.{u + 1}` be a presentable
quasicategory in which small colimits are universal and let `S` be a local class of morphisms in
`X`. There is a cardinal `κ₀` such that for **every** regular cardinal `τ ≥ κ₀`, the class
`S_τ = S ∩ relativelyKappaCompactArrows X τ` is local, has essentially small restricted slices,
and admits a classifying object. Here `κ₀` is the successor of any accessibility rank of `X`; no
pullback closure of the `τ`-compact objects and no sharpness of `τ` is assumed. -/
theorem exists_classifyingObject_relativelyKappaCompactLocalClass_threshold
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S) :
    ∃ κ₀ : Cardinal.{u}, ∀ {τ : Cardinal.{u}}, τ.IsRegular → κ₀ ≤ τ →
      LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
          (relativelyKappaCompactLocalClass X S τ) ∧
        (∀ x : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u}
          (arrowClassSlice (relativelyKappaCompactLocalClass X S τ) x : SSet.{u + 1})) ∧
        ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactLocalClass X S τ) y := by
  obtain ⟨κ, hAcc⟩ := hPres.1.2
  refine ⟨Order.succ κ, fun {τ} hτ hle ↦ ?_⟩
  have hκτ : κ < τ := lt_of_lt_of_le (Order.lt_succ κ) hle
  exact exists_classifyingObject_relativelyKappaCompactLocalClass_of_pullbackClosed hPres.1.1
    hPres.2 hUniv hAcc hτ hκτ hS
    (relativeCompactCartesianPushoutHypothesis_of_le hPres hUniv hAcc hτ hκτ.le)
    (arrowClassLocalityPreservesLimits_relativelyKappaCompactLocalClass hPres.2 hUniv hS.1 τ)

/-- **HTT Proposition 6.1.6.7 (a rank above any cutoff `κ₀`).** Let `X` be a presentable
quasicategory with universal small colimits and `S` a local class. Above every cutoff `κ₀` there
are regular `κ < τ` with `κ₀ ≤ τ` and `ℵ₀ < τ` such that `X` is `κ`- and `τ`-accessible, `X^τ` is
pullback-closed, and `S_τ` is local, has essentially small restricted slices and has a
classifying object. -/
theorem exists_classifyingObject_relativelyKappaCompactLocalClass_above_of_presentable
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S)
    (κ₀ : Cardinal.{u}) :
    ∃ (κ τ : Cardinal.{u}), κ.IsRegular ∧ τ.IsRegular ∧ κ₀ ≤ τ ∧ κ < τ ∧
      Cardinal.aleph0 < τ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} X τ ∧
      IsPullbackClosedCompactObjects X τ ∧
      LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
        (relativelyKappaCompactLocalClass X S τ) ∧
      (∀ x : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u}
        (arrowClassSlice (relativelyKappaCompactLocalClass X S τ) x : SSet.{u + 1})) ∧
      ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactLocalClass X S τ) y := by
  obtain ⟨κ, τ, hκ, hτ, hκ₀τ, hκτ, hτ₀, hAcc, hAccτ, hPull, -, -, -, -, -⟩ :=
    exists_classifyingObject_relativelyKappaCompactLocalClass_above hPres hUniv hS κ₀
  exact ⟨κ, τ, hκ, hτ, hκ₀τ, hκτ, hτ₀, hAcc, hAccτ, hPull,
    exists_classifyingObject_relativelyKappaCompactLocalClass_of_presentable
      hPres hUniv hAcc hτ hκτ hPull hS⟩

/-- **HTT Proposition 6.1.6.7 (every sharp rank above a cutoff).** In a presentable quasicategory
`X` with universal small colimits and a local class `S`, there are a regular accessibility rank
`κ` of `X` and a cutoff `σ` such that for every uncountable regular `τ ≥ σ` sharply larger than
`κ`, `S_τ` is local, has essentially small restricted slices and has a classifying object. -/
theorem exists_threshold_for_all_sharp_relativelyKappaCompactLocalClass_of_presentable
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S) :
    ∃ (κ σ : Cardinal.{u}), κ.IsRegular ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ ∧
      ∀ {τ : Cardinal.{u}}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
        HasSharpCardinalBound κ τ →
        κ < τ ∧
        IsKappaAccessibleQuasicategory.{u + 1, u, u} X τ ∧
        IsPullbackClosedCompactObjects X τ ∧
        LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
          (relativelyKappaCompactLocalClass X S τ) ∧
        (∀ x : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u}
          (arrowClassSlice (relativelyKappaCompactLocalClass X S τ) x : SSet.{u + 1})) ∧
        ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactLocalClass X S τ) y := by
  obtain ⟨κ, σ, hκ, hAcc, hT⟩ :=
    exists_threshold_for_all_sharp_relativelyKappaCompactLocalClass hPres hUniv hS
  refine ⟨κ, σ, hκ, hAcc, fun {τ} hτ hτ₀ hστ hSh ↦ ?_⟩
  obtain ⟨hκτ, hAccτ, hPull, -, -, -, -, -⟩ := hT hτ hτ₀ hστ hSh
  exact ⟨hκτ, hAccτ, hPull,
    exists_classifyingObject_relativelyKappaCompactLocalClass_of_presentable
      hPres hUniv hAcc hτ hκτ hPull hS⟩

/-! ### 3. HTT Theorem 6.1.6.8 -/

/-- **HTT Theorem 6.1.6.8, `⇒` (threshold form).** An ∞-topos `X : SSet.{u + 1}` has, for some
accessibility rank `κ` and cutoff `σ`, a classifying object for the relatively `τ`-compact
morphisms at every uncountable regular `τ ≥ σ` sharply larger than `κ`. -/
theorem IsInfinityTopos.exists_sharpRelativelyCompactClassifiers_of_presentable
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ κ σ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ ∧
      ∀ τ : Cardinal.{u}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
        HasSharpCardinalBound κ τ →
        ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows X τ) y :=
  hX.exists_sharpRelativelyCompactClassifiers
    (fun hU _ _ hAcc hτ hκτ hPull ↦ relativeCompactCartesianPushoutHypothesis_of_isKappaAccessible
      hX.isPresentableQuasicategory hU hAcc hτ hκτ hPull)
    (fun hU τ _ ↦ arrowClassLocalityPreservesLimits_relativelyKappaCompactLocalClass
      hX.isPresentableQuasicategory.2 hU (fun _ _ _ ↦ trivial) τ)

/-- **HTT Theorem 6.1.6.8 (threshold form).** A presentable quasicategory `X : SSet.{u + 1}` is
an ∞-topos if and only if
1. small colimits in `X` are universal, and
2. for some accessibility rank `κ` and cutoff `σ`, there is a classifying object for the class
   of all relatively `τ`-compact morphisms at every uncountable regular `τ ≥ σ` sharply larger
   than `κ`. -/
theorem isInfinityTopos_iff_universal_and_sharpRelativelyCompactClassifiers_of_presentable
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X) :
    IsInfinityTopos.{u, u + 1} X ↔
      HasSmallUniversalColimits.{u + 1, u} X ∧
        ∃ κ σ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ ∧
          ∀ τ : Cardinal.{u}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
            HasSharpCardinalBound κ τ →
            ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows X τ) y :=
  ⟨fun hT ↦ ⟨hT.hasSmallUniversalColimits,
      hT.exists_sharpRelativelyCompactClassifiers_of_presentable⟩,
    fun ⟨hU, hCl⟩ ↦ isInfinityTopos_of_sharpRelativelyCompactClassifiers hX hU hCl⟩

/-! ### 4. Printed regular-rank forms for ∞-topoi (no sharpness hypothesis) -/

/-- In any ∞-topos `X : SSet.{u + 1}`, there is a cardinal threshold `κ₀ : Cardinal.{u}` such
that for every regular cardinal `τ ≥ κ₀`, the `τ`-compact objects of `X` are closed under
pullbacks (`IsPullbackClosedCompactObjects X τ`), with no sharpness hypothesis. -/
theorem IsInfinityTopos.exists_isPullbackClosedCompactObjects_threshold
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ κ₀ : Cardinal.{u}, ∀ {τ : Cardinal.{u}}, τ.IsRegular → κ₀ ≤ τ →
      IsPullbackClosedCompactObjects X τ := by
  obtain ⟨κ₀, hκ₀⟩ := hX.exists_pullbackClosedCompactObjects_threshold
  exact ⟨κ₀, fun hτ hle P hP h10 h01 h11 ↦ hκ₀ hτ hle P hP h10 h01 h11⟩

/-- **HTT Proposition 6.1.6.7 (printed regular-rank form for any ∞-topos).** Let `X : SSet.{u + 1}`
be an ∞-topos and `S` a local class of morphisms in `X`. There exists a threshold
`κ₀ : Cardinal.{u}` such that for **every** regular cardinal `τ ≥ κ₀`, the `τ`-compact objects
of `X` are closed under pullbacks and `S_τ = S ∩ relativelyKappaCompactArrows X τ` is local, has
essentially small restricted slices, and admits a classifying object. -/
theorem IsInfinityTopos.exists_classifyingObject_relativelyKappaCompactLocalClass_threshold
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S) :
    ∃ κ₀ : Cardinal.{u}, ∀ {τ : Cardinal.{u}}, τ.IsRegular → κ₀ ≤ τ →
      IsPullbackClosedCompactObjects X τ ∧
      LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
          (relativelyKappaCompactLocalClass X S τ) ∧
        (∀ x : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u}
          (arrowClassSlice (relativelyKappaCompactLocalClass X S τ) x : SSet.{u + 1})) ∧
        ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactLocalClass X S τ) y := by
  have hPres := hX.isPresentableQuasicategory
  have hUniv := hX.hasSmallUniversalColimits
  obtain ⟨κ, hAcc⟩ := hPres.1.2
  obtain ⟨κ₁, hPull⟩ := hX.exists_isPullbackClosedCompactObjects_threshold
  refine ⟨max (Order.succ κ) κ₁, fun {τ} hτ hle ↦ ?_⟩
  have hκτ : κ < τ := lt_of_lt_of_le (Order.lt_succ κ) (le_trans (le_max_left _ _) hle)
  have hPullτ : IsPullbackClosedCompactObjects X τ := hPull hτ (le_trans (le_max_right _ _) hle)
  exact ⟨hPullτ, exists_classifyingObject_relativelyKappaCompactLocalClass_of_presentable
    hPres hUniv hAcc hτ hκτ hPullτ hS⟩

/-- **HTT Theorem 6.1.6.8, `⇒` (as printed).** For every ∞-topos `X : SSet.{u + 1}`, there exists
a threshold `κ₀ : Cardinal.{u}` such that for **every** regular cardinal `κ ≥ κ₀`, there exists a
classifying object for the class of all relatively `κ`-compact morphisms in `X`. -/
theorem IsInfinityTopos.exists_relativelyCompactClassifiers
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ κ₀ : Cardinal.{u}, ∀ κ : Cardinal.{u}, κ.IsRegular → κ₀ ≤ κ →
      ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows X κ) y := by
  have hLoc : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
      (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)) :=
    ((SmallColimitDescent.universal_and_cartesianArrowPushouts_iff_isLocalMorphismClass_univ
      hX.isPresentableQuasicategory).1 ⟨hX.hasSmallUniversalColimits,
        hX.hasCartesianArrowPushouts⟩).2
  obtain ⟨κ₀, hκ₀⟩ := hX.exists_classifyingObject_relativelyKappaCompactLocalClass_threshold hLoc
  refine ⟨κ₀, fun κ hκ hle ↦ ?_⟩
  obtain ⟨-, -, -, y, hy⟩ := hκ₀ hκ hle
  refine ⟨y, ?_⟩
  rwa [relativelyKappaCompactLocalClass, Set.univ_inter] at hy

/-- **HTT Theorem 6.1.6.8 (Rezk, as printed).** A presentable quasicategory `X : SSet.{u + 1}` is
an ∞-topos if and only if
1. small colimits in `X` are universal, and
2. for all sufficiently large regular cardinals `κ` (i.e., all regular `κ ≥ κ₀` for some `κ₀`),
   there exists a classifying object for the class of all relatively `κ`-compact morphisms in `X`. -/
theorem isInfinityTopos_iff_universal_and_relativelyCompactClassifiers
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X) :
    IsInfinityTopos.{u, u + 1} X ↔
      HasSmallUniversalColimits.{u + 1, u} X ∧
        ∃ κ₀ : Cardinal.{u}, ∀ κ : Cardinal.{u}, κ.IsRegular → κ₀ ≤ κ →
          ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows X κ) y :=
  ⟨fun hT ↦ ⟨hT.hasSmallUniversalColimits, hT.exists_relativelyCompactClassifiers⟩,
    fun ⟨hU, κ₀, hCl⟩ ↦ isInfinityTopos_of_relativelyCompactClassifiers hX hU κ₀ hCl⟩

end

end HigherToposTheory

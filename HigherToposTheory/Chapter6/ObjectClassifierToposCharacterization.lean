module

public import HigherToposTheory.Chapter6.CompactLocalClassifiers
public import HigherToposTheory.Chapter6.GiraudTopos
public import HigherToposTheory.Chapter6.GiraudFromDescent
public import HigherToposTheory.Chapter6.UniversalColimitsLocalClass
public import HigherToposTheory.Chapter6.SliceGeometricMorphism
public import HigherToposTheory.Chapter6.PresentableFullSubcategories
public import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
public import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison

import HigherToposTheory.Chapter1.AccessibleSubcategoryCriterion

/-!
# ∞-topoi characterized by object classifiers (HTT Theorem 6.1.6.8)

[HTT Theorem 6.1.6.8 (Rezk)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=588)
(April 9, 2017, printed p. 570): let `X` be a presentable ∞-category. Then `X` is an ∞-topos if
and only if

1. colimits in `X` are universal, and
2. for all sufficiently large regular cardinals `κ`, there exists a classifying object for the
   class of all relatively `κ`-compact morphisms in `X`.

## Main results

* `isInfinityTopos_of_relativelyCompactClassifiers`: (1) and (2), as printed (classifiers for
  `relativelyKappaCompactArrows X κ` at every regular `κ ≥ κ₀`), imply that `X` is an ∞-topos.
  This direction is unconditional.
* `isInfinityTopos_of_sharpRelativelyCompactClassifiers`: the same conclusion from the weaker
  threshold form of (2) in which classifiers are only required at the regular cardinals `τ ≥ σ`,
  `ℵ₀ < τ`, that are sharply larger (`HasSharpCardinalBound κ τ`) than an accessibility rank `κ`
  of `X`. Also unconditional.
* `IsInfinityTopos.exists_sharpRelativelyCompactClassifiers`: an ∞-topos satisfies the threshold
  form of (2), given the two inputs that HTT Proposition 6.1.6.7 still takes as hypotheses:
  HTT Lemma 6.1.6.6 (`RelativeCompactCartesianPushoutHypothesis`, assumed under the printed
  hypotheses of that lemma) and the `(2) ⇔ (3)` clause of HTT Lemma 6.1.3.7 for the class of
  relatively `τ`-compact morphisms (`ArrowClassLocalityPreservesLimits`).
* `isInfinityTopos_iff_universal_and_sharpRelativelyCompactClassifiers`: under those two
  hypotheses, `X` is an ∞-topos if and only if (1) and the threshold form of (2) hold.

## Proof

The printed proof reduces both directions to the locality of the class of all morphisms
(Theorems 6.1.0.6 and 6.1.3.9). Here:

* For `⇐`, a small colimit cone `α` in `Fun(Δ¹, X)` with Cartesian base has all its arrows
  relatively `τ`-compact for one regular `τ` sharply above the accessibility rank (both endpoints
  are `τ`-compact and `τ`-compact objects are closed under pullbacks at such ranks, HTT 5.4.7.4).
  The classifier for relatively `τ`-compact morphisms then forces `α` to be Cartesian
  (`isCartesianTransformation_of_classifyingObject`). This is the descent condition (4) of
  HTT 6.1.3.9 (`HasColimitDescent`), which gives Giraud's axioms (HTT 6.1.3.19) and hence an
  ∞-topos (`isInfinityTopos_of_giraud`).
* For `⇒`, an ∞-topos has universal colimits and Cartesian arrow pushouts, so the class of all
  morphisms is local (HTT 6.1.3.9), and the threshold form of HTT Proposition 6.1.6.7
  (`exists_threshold_for_all_sharp_relativelyKappaCompactLocalClass`) with `S` the class of all
  morphisms supplies the classifiers.

The forward direction yields classifiers only at the sharply larger regular ranks, which is the
form in which HTT Proposition 6.1.6.7 is available; the pullback closure of `τ`-compact objects
used there is only proved at such ranks.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### 1. A common sharp rank for a small diagram of arrows -/

/-- In a `κ`-accessible quasicategory `X : SSet.{u + 1}`, for every cutoff `σ` and every `u`-small
diagram `d : K ⟶ Fun(Δ¹, X)`, there is an uncountable regular cardinal `τ ≥ σ`, sharply larger
than `κ`, at which every arrow of `d` is relatively `τ`-compact. -/
theorem exists_sharp_relativelyKappaCompact_rank {X K : SSet.{u + 1}}
    [X.Quasicategory] [FunctorToTypes.Small.{u} K]
    {κ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (σ : Cardinal.{u}) (d : K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ Cardinal.aleph0 < τ ∧ σ ≤ τ ∧
      HasSharpCardinalBound κ τ ∧
      ∀ k : K _⦋0⦌, arrowVertexEquiv X (d.app (op ⦋0⦌) k) ∈ relativelyKappaCompactArrows X τ := by
  have hAcc' := hAcc
  obtain ⟨hCol, B, hBq, hSmallB, g, hg, hComp, hGen⟩ := hAcc'
  let : B.Quasicategory := hBq
  let : FunctorToTypes.Small.{u} B := hSmallB
  let : Small.{u} (K _⦋0⦌) := inferInstanceAs (Small.{u} (K.obj (op ⦋0⦌)))
  obtain ⟨σB, _, _, hBsmall⟩ := exists_isKappaSmall_of_small B
  let fk (k : K _⦋0⦌) : (Δ[1] : SSet.{u + 1}) ⟶ X := arrowVertexEquiv X (d.app (op ⦋0⦌) k)
  have hSrcRank (k : K _⦋0⦌) :=
    hAcc.exists_compact_rank ((fk k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  have hTgtRank (k : K _⦋0⦌) :=
    hAcc.exists_compact_rank ((fk k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
  let rSrc (k : K _⦋0⦌) : Cardinal.{u} := (hSrcRank k).choose
  let rTgt (k : K _⦋0⦌) : Cardinal.{u} := (hTgtRank k).choose
  let supK : Cardinal.{u} :=
    ⨆ s : Shrink.{u} (K _⦋0⦌),
      max (rSrc ((equivShrink.{u} (K _⦋0⦌)).symm s))
        (rTgt ((equivShrink.{u} (K _⦋0⦌)).symm s))
  let μ : Cardinal.{u} := max Cardinal.aleph0 (max σ (max κ (max σB supK)))
  let τ : Cardinal.{u} := Order.succ (2 ^ μ)
  have hμ₀ : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hμτ : μ ≤ τ := le_trans (Cardinal.cantor μ).le (Order.le_succ _)
  have hτReg : τ.IsRegular :=
    Cardinal.isRegular_succ (le_trans hμ₀ (Cardinal.cantor μ).le)
  have hτ₀ : Cardinal.aleph0 < τ :=
    lt_of_le_of_lt (le_trans hμ₀ (Cardinal.cantor μ).le) (Order.lt_succ _)
  have hστ : σ ≤ τ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hμτ
  have hκμ : κ ≤ μ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hκτ : HasSharpCardinalBound κ τ := hasSharpCardinalBound_succ_two_pow hκμ hμ₀
  have hσBτ : σB ≤ τ :=
    le_trans
      (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      hμτ
  have hBτ : IsKappaSmall B τ := lt_of_lt_of_le hBsmall (Cardinal.lift_le.2 hσBτ)
  have hsupKτ : supK ≤ τ :=
    le_trans
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      hμτ
  refine ⟨τ, hτReg, hτ₀, hστ, hκτ, fun k ↦ ?_⟩
  have hkEq : k = (equivShrink.{u} (K _⦋0⦌)).symm (equivShrink.{u} (K _⦋0⦌) k) :=
    ((equivShrink.{u} (K _⦋0⦌)).symm_apply_apply k).symm
  have hMaxLe : max (rSrc k) (rTgt k) ≤ supK := by
    conv_lhs => rw [hkEq]
    exact le_ciSup Cardinal.bddAbove_of_small (equivShrink.{u} (K _⦋0⦌) k)
  have hSrcτ : IsKappaCompactObject.{u + 1, u, u} τ
      ((fk k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
    (hSrcRank k).choose_spec.2.2.of_le hτReg
      (le_trans (le_trans (le_max_left _ _) hMaxLe) hsupKτ)
  have hTgtτ : IsKappaCompactObject.{u + 1, u, u} τ
      ((fk k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) :=
    (hTgtRank k).choose_spec.2.2.of_le hτReg
      (le_trans (le_trans (le_max_right _ _) hMaxLe) hsupKτ)
  exact isRelativelyKappaCompact_of_compactEndpoints
    hCol hτReg hτ₀ hκτ hBτ g hg hComp hGen (fk k) hSrcτ hTgtτ

/-! ### 2. Descent from classifiers at the sharply larger ranks -/

/-- Classifiers for the relatively `τ`-compact morphisms at all uncountable regular `τ ≥ σ`
sharply larger than an accessibility rank `κ` make every small colimit cone in `Fun(Δ¹, X)` with
Cartesian base a Cartesian transformation. -/
theorem isCartesianTransformation_of_sharpRelativelyCompactClassifiers {X K : SSet.{u + 1}}
    [X.Quasicategory] [FunctorToTypes.Small.{u} K]
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {κ σ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hClass : ∀ τ : Cardinal.{u}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
      HasSharpCardinalBound κ τ →
      ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows X τ) y)
    {α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hα : IsColimitDiagram α)
    (hdCart : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α)) :
    IsCartesianTransformation α := by
  obtain ⟨τ, hτReg, hτ₀, hστ, hSharp, hdτ⟩ :=
    exists_sharp_relativelyKappaCompact_rank hAcc σ
      (show K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X from simplicialRightConeDiagram.app K ≫ α)
  obtain ⟨y, hy⟩ := hClass τ hτReg hτ₀ hστ hSharp
  exact isCartesianTransformation_of_classifyingObject (hUniv K) (fun b ↦ hColim b)
    (isPullbackStableArrowClass_relativelyKappaCompactArrows τ) hy hα hdτ hdCart

/-- Under the hypotheses of `isCartesianTransformation_of_sharpRelativelyCompactClassifiers`,
`X` satisfies the descent condition (4) of HTT Theorem 6.1.3.9 (`HasColimitDescent`). -/
theorem hasColimitDescent_of_sharpRelativelyCompactClassifiers {X : SSet.{u + 1}}
    [X.Quasicategory]
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {κ σ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hClass : ∀ τ : Cardinal.{u}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
      HasSharpCardinalBound κ τ →
      ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows X τ) y) :
    HasColimitDescent.{u, u + 1} X := by
  intro K _ α hq hK
  constructor
  · intro hp
    have hα : IsColimitDiagram α := by
      refine (isColimitDiagram_functorSimplicialSet_iff (S := (Δ[1] : SSet.{u + 1})) α
        fun _ ↦ hColim _).2 fun s ↦ ?_
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
      fin_cases i
      · exact hp
      · exact hq
    exact isCartesianTransformation_of_sharpRelativelyCompactClassifiers hColim hUniv hAcc
      hClass hα hK
  · intro hαCart
    have hExColim : ∀ b : K ⟶ X, ∃ c, IsInfinityColimit b c := by
      intro b
      obtain ⟨c, hd, hc⟩ := hColim b
      refine ⟨(simplicialUndercategoryVertexEquiv b).symm ⟨c, hd⟩,
        (isInfinityColimit_iff_isColimitDiagram b _).2 ?_⟩
      rwa [Equiv.apply_symm_apply]
    exact (hasUniversalColimitsOfShape_iff_cartesianTransformation (hUniv K).1 hExColim).1
      (hUniv K) α hαCart hq

/-! ### 3. HTT Theorem 6.1.6.8 -/

/-- **HTT Theorem 6.1.6.8, `⇐` (threshold form).** A presentable quasicategory
`X : SSet.{u + 1}` in which small colimits are universal and which has classifying objects for
the relatively `τ`-compact morphisms at all uncountable regular `τ ≥ σ` sharply larger than an
accessibility rank `κ` of `X` is an ∞-topos. -/
theorem isInfinityTopos_of_sharpRelativelyCompactClassifiers {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hClass : ∃ κ σ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ ∧
      ∀ τ : Cardinal.{u}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
        HasSharpCardinalBound κ τ →
        ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows X τ) y) :
    IsInfinityTopos.{u, u + 1} X := by
  obtain ⟨κ, σ, hAcc, hCl⟩ := hClass
  have hDesc := hasColimitDescent_of_sharpRelativelyCompactClassifiers hX.2 hUniv hAcc hCl
  obtain ⟨-, hU, hD, hE⟩ := htt61319_of_isPresentable hX hDesc
  exact isInfinityTopos_of_giraud
    ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory.{u, u + 1} X).1 hX) hU hD hE

/-- **HTT Theorem 6.1.6.8, `⇐` (as printed).** A presentable quasicategory `X : SSet.{u + 1}`
in which small colimits are universal and which, for all regular cardinals `κ ≥ κ₀`, has a
classifying object for the class of all relatively `κ`-compact morphisms is an ∞-topos. -/
theorem isInfinityTopos_of_relativelyCompactClassifiers {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X) (κ₀ : Cardinal.{u})
    (hClass : ∀ κ : Cardinal.{u}, κ.IsRegular → κ₀ ≤ κ →
      ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows X κ) y) :
    IsInfinityTopos.{u, u + 1} X := by
  obtain ⟨κ, hAcc⟩ := hX.1.2
  exact isInfinityTopos_of_sharpRelativelyCompactClassifiers hX hUniv
    ⟨κ, κ₀, hAcc, fun τ hτ _ hκ₀τ _ ↦ hClass τ hτ hκ₀τ⟩

/-- **HTT Theorem 6.1.6.8, `⇒` (conditional).** An ∞-topos `X : SSet.{u + 1}` has, for some
accessibility rank `κ` and cutoff `σ`, a classifying object for the relatively `τ`-compact
morphisms at every uncountable regular `τ ≥ σ` sharply larger than `κ`. The two hypotheses are
the inputs that HTT Proposition 6.1.6.7 takes: `h6166` is HTT Lemma 6.1.6.6 under its printed
hypotheses (universal colimits, `X` `κ`-accessible, `τ > κ` regular and `τ`-compact objects
closed under pullbacks), and `h6137` is the `(2) ⇔ (3)` clause of HTT Lemma 6.1.3.7 for the
class of relatively `τ`-compact morphisms. -/
theorem IsInfinityTopos.exists_sharpRelativelyCompactClassifiers {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    (h6166 : HasSmallUniversalColimits.{u + 1, u} X → ∀ κ τ : Cardinal.{u},
      IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ → τ.IsRegular → κ < τ →
      IsPullbackClosedCompactObjects X τ → RelativeCompactCartesianPushoutHypothesis X τ)
    (h6137 : HasSmallUniversalColimits.{u + 1, u} X → ∀ τ : Cardinal.{u}, τ.IsRegular →
      ArrowClassLocalityPreservesLimits (relativelyKappaCompactLocalClass X Set.univ τ)) :
    ∃ κ σ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ ∧
      ∀ τ : Cardinal.{u}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
        HasSharpCardinalBound κ τ →
        ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows X τ) y := by
  have hP := hX.isPresentableQuasicategory
  have hU := hX.hasSmallUniversalColimits
  have hLoc : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
      (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)) :=
    ((SmallColimitDescent.universal_and_cartesianArrowPushouts_iff_isLocalMorphismClass_univ
      hP).1 ⟨hU, hX.hasCartesianArrowPushouts⟩).2
  obtain ⟨κ, σ, -, hAcc, hT⟩ := exists_threshold_for_all_sharp_relativelyKappaCompactLocalClass
    hP hU hLoc
  refine ⟨κ, σ, hAcc, fun τ hτ hτ₀ hστ hSh ↦ ?_⟩
  obtain ⟨hκτ, -, hPull, -, -, -, -, hCl⟩ := hT hτ hτ₀ hστ hSh
  obtain ⟨y, hy⟩ := hCl (h6166 hU κ τ hAcc hτ hκτ hPull) (h6137 hU τ hτ)
  refine ⟨y, ?_⟩
  rwa [relativelyKappaCompactLocalClass, Set.univ_inter] at hy

/-- **HTT Theorem 6.1.6.8 (conditional on HTT Lemmas 6.1.6.6 and 6.1.3.7).** A presentable
quasicategory `X : SSet.{u + 1}` is an ∞-topos if and only if
1. small colimits in `X` are universal, and
2. for some accessibility rank `κ` and cutoff `σ`, there is a classifying object for the class
   of all relatively `τ`-compact morphisms at every uncountable regular `τ ≥ σ` sharply larger
   than `κ`.

The hypotheses `h6166` and `h6137` are only used for `⇒`; they are those of
`IsInfinityTopos.exists_sharpRelativelyCompactClassifiers`. The direction `⇐` is
`isInfinityTopos_of_sharpRelativelyCompactClassifiers`, and the printed form of (2) implies the
form used here (`isInfinityTopos_of_relativelyCompactClassifiers`). -/
theorem isInfinityTopos_iff_universal_and_sharpRelativelyCompactClassifiers {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (h6166 : HasSmallUniversalColimits.{u + 1, u} X → ∀ κ τ : Cardinal.{u},
      IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ → τ.IsRegular → κ < τ →
      IsPullbackClosedCompactObjects X τ → RelativeCompactCartesianPushoutHypothesis X τ)
    (h6137 : HasSmallUniversalColimits.{u + 1, u} X → ∀ τ : Cardinal.{u}, τ.IsRegular →
      ArrowClassLocalityPreservesLimits (relativelyKappaCompactLocalClass X Set.univ τ)) :
    IsInfinityTopos.{u, u + 1} X ↔
      HasSmallUniversalColimits.{u + 1, u} X ∧
        ∃ κ σ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ ∧
          ∀ τ : Cardinal.{u}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
            HasSharpCardinalBound κ τ →
            ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows X τ) y :=
  ⟨fun hT ↦ ⟨hT.hasSmallUniversalColimits,
      hT.exists_sharpRelativelyCompactClassifiers h6166 h6137⟩,
    fun ⟨hU, hCl⟩ ↦ isInfinityTopos_of_sharpRelativelyCompactClassifiers hX hU hCl⟩

end

end HigherToposTheory

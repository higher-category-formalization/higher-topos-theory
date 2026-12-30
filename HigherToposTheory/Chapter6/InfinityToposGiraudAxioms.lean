module

public import HigherToposTheory.Chapter5.PresentableSmallLimits
public import HigherToposTheory.Chapter6.GiraudFromDescent
public import HigherToposTheory.Chapter6.SmallColimitDescent
public import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
import HigherToposTheory.Chapter6.SliceTopoi

/-!
# Colimit descent and Giraud's axioms in an ∞-topos

* `presentableHasPullbacks`: the hypothesis `PresentableHasPullbacks` of `htt61319` holds, by
  [HTT Corollary 5.5.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=482)
  (`IsPresentableQuasicategory.exists_limitDiagram`) applied to cospans.
* `IsPresentableQuasicategory.universal_and_cartesianArrowPushouts_iff_hasColimitDescent`: the
  equivalence (1) ⇔ (4) of
  [HTT Theorem 6.1.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=566) for a presentable
  quasicategory, with the pullbacks supplied by `presentableHasPullbacks`.
* `IsInfinityTopos.isPresentableQuasicategory_anyUniverse`: an ∞-topos is presentable, by
  [HTT Theorem 5.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=475) (5) ⇒ (1)
  (`isPresentableQuasicategory_tfae`).
* `IsInfinityTopos.hasColimitDescent`: an ∞-topos satisfies condition (4) of HTT Theorem 6.1.3.9,
  restating `IsInfinityTopos.isColimitDiagram_iff_isCartesianTransformation`.
* `IsInfinityTopos.hasDisjointCoproducts` and `IsInfinityTopos.isEffectiveGroupoid`: the axioms
  (iii) and (iv) of [HTT Theorem 6.1.0.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=547)
  (3) for an ∞-topos, from HTT Proposition 6.1.3.19 (`HasColimitDescent.hasDisjointCoproducts`,
  `HasColimitDescent.isEffectiveGroupoid`).

All statements hold in every ambient universe `max (u + 1) v`.
-/

public section

open CategoryTheory Limits MonoidalClosed SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- **HTT Corollary 5.5.2.4, pullbacks.** A presentable quasicategory admits pullbacks: target
evaluation on its arrows is a Cartesian fibration. This discharges the hypothesis
`PresentableHasPullbacks` of HTT Proposition 6.1.3.19 (`htt61319`) in every ambient universe. -/
theorem presentableHasPullbacks : PresentableHasPullbacks.{u, max (u + 1) v} := by
  intro C _ hC
  apply isCartesianFibration_arrowTarget_iff_cospanLimits.2
  intro d
  let : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{max (u + 1) v}) := fun _ ↦ inferInstance
  obtain ⟨q, hq, hl⟩ := hC.exists_limitDiagram d
  refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩,
    (isInfinityLimit_iff_isLimitDiagram _ _).2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact hl

variable {X : SSet.{max (u + 1) v}}

/-- **HTT Theorem 6.1.3.9, (1) ⇔ (4), for a presentable quasicategory.** In a presentable
quasicategory `X`, colimits are universal and pushouts of Cartesian arrows are Cartesian if and only
if `X` satisfies descent for small colimits (`HasColimitDescent`). -/
theorem IsPresentableQuasicategory.universal_and_cartesianArrowPushouts_iff_hasColimitDescent
    [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, max (u + 1) v} X) :
    HasSmallUniversalColimits.{max (u + 1) v, u} X ∧ HasCartesianArrowPushouts X ↔
      HasColimitDescent.{u, max (u + 1) v} X :=
  SmallColimitDescent.universal_and_cartesianArrowPushouts_iff_hasColimitDescent
    (presentableHasPullbacks.{u, v} X hX) hX.2

/-- **An ∞-topos is presentable**, in every ambient universe `max (u + 1) v`. An ∞-topos is an
accessible left exact localization of presheaves on a small quasicategory, which is condition (5)
of HTT Theorem 5.5.1.1 (`isPresentableQuasicategory_tfae`); condition (1) is presentability in the
sense of HTT Definition 5.5.0.1. -/
theorem IsInfinityTopos.isPresentableQuasicategory_anyUniverse (hX : IsInfinityTopos.{u, v} X) :
    IsPresentableQuasicategory.{u, max (u + 1) v} X := by
  have : X.Quasicategory := IsInfinityTopos.quasicategory_ambient hX
  obtain ⟨C, hC, L, R, hAdj, hR, -, κ, hκ⟩ := hX
  have h5 : HasKappaContinuousPresheafLocalization.{u, v} X :=
    ⟨C, hC, L, R, hAdj, hR, κ, hκ.isRegular, fun hK c hc ↦ hκ.preserves_colimit hK c hc⟩
  exact ((isPresentableQuasicategory_tfae.{u, v} X).out 1 5).2 h5

/-- **HTT Theorem 6.1.3.9 (4) for an ∞-topos**, as the predicate `HasColimitDescent`. -/
theorem IsInfinityTopos.hasColimitDescent (hX : IsInfinityTopos.{u, v} X) :
    HasColimitDescent.{u, max (u + 1) v} X :=
  fun _ _ _ hq hK ↦ hX.isColimitDiagram_iff_isCartesianTransformation hq hK

/-- An ∞-topos admits pullbacks. -/
theorem IsInfinityTopos.isCartesianFibration_arrowTarget (hX : IsInfinityTopos.{u, v} X) :
    IsCartesianFibration (arrowEndpoint X 1) :=
  let : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{max (u + 1) v}) := fun _ ↦ inferInstance
  (hX.hasSmallUniversalColimits_anyUniverse (Λ[2, 2] : SSet.{max (u + 1) v})).1

/-- **HTT Theorem 6.1.0.6, (1) ⇒ (3), axiom (iii).** Coproducts in an ∞-topos are disjoint. -/
theorem IsInfinityTopos.hasDisjointCoproducts (hX : IsInfinityTopos.{u, v} X) :
    DisjointCoproductPullback.HasDisjointCoproducts X :=
  let : X.Quasicategory := IsInfinityTopos.quasicategory_ambient hX
  HasColimitDescent.hasDisjointCoproducts hX.isCartesianFibration_arrowTarget
    (IsInfinityTopos.admitsSmallColimits hX) hX.hasColimitDescent

/-- **HTT Theorem 6.1.0.6, (1) ⇒ (3), axiom (iv).** Every groupoid object of an ∞-topos is
effective. -/
theorem IsInfinityTopos.isEffectiveGroupoid (hX : IsInfinityTopos.{u, v} X)
    (U : SimplicialObjectIn X) (hU : IsGroupoidObject U) : IsEffectiveGroupoid U :=
  let : X.Quasicategory := IsInfinityTopos.quasicategory_ambient hX
  HasColimitDescent.isEffectiveGroupoid (IsInfinityTopos.admitsSmallColimits hX)
    hX.hasColimitDescent U hU

end HigherToposTheory

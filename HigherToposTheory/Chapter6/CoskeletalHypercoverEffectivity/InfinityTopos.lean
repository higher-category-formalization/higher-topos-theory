module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.ToposInputs
public import HigherToposTheory.Chapter6.Hypercoverings
public import HigherToposTheory.Chapter6.SemiSimplexCoskeletal
public import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter6.InfinityToposCountableLimits
import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
import HigherToposTheory.Chapter6.SliceTopoi
import all HigherToposTheory.Chapter4.DiagramSectionTransport
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Hypercover
import all HigherToposTheory.Chapter6.Hypercoverings
import all HigherToposTheory.Chapter6.SimplicialCoskeleton

/-!
# Effectivity of coskeletal hypercovers in an ∞-topos

[HTT Lemma 6.5.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=695).
The coskeletality test uses `N(Δᵒᵖ)` as in Lemma 6.5.3.8. Only this test changes
index presentation: the matching maps and the realization use the original
`U : N(Δ)ᵒᵖ ⟶ X` throughout.

The ambient inputs come from Book main: countable limits
(`IsInfinityTopos.admitsCountableLimits`), small colimits
(`IsInfinityTopos.admitsSmallColimits`, restricted to countable shapes) and
universal small colimits (`IsInfinityTopos.hasSmallUniversalColimits_anyUniverse`,
applied to `N(Δ)ᵒᵖ`).

`isHypercover_iff_isHypercovering` identifies the matching-map form `IsHypercover R U`
used by the induction with `IsHypercovering U` of Definition 6.5.3.2, for every choice
`R` of coskeleton adjunctions, and `IsInfinityTopos.isEffectiveHypercovering_of_isCoskeletal`
states Lemma 6.5.3.9 with `IsEffectiveHypercovering`. This adapter follows a construction
by an independent reviewer.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

open CoskeletalHypercoverEffectivity SemiSimplexCoskeletal

variable {X : SSet.{max (u + 1) v}}

/-- Fix the adjunctions of Notation 6.5.3.1, including restriction to the empty
index for the matching map in degree zero. -/
noncomputable def IsInfinityTopos.matchingAdjunction (hX : IsInfinityTopos.{u, v} X)
    (k : WithBot ℕ) : letI := hX.quasicategory; MatchingAdjunction k X :=
  letI := hX.quasicategory
  Classical.choice (nonempty_matchingAdjunction k X hX.admitsCountableLimits)

namespace CoskeletalHypercoverEffectivity

/-- HTT 6.5.3.9 for any specified choice of right extensions and units.
The same choice is used in the hypothesis and throughout the induction. -/
theorem exists_finalGeometricRealization_of_isInfinityTopos [X.Quasicategory]
    (hX : IsInfinityTopos.{u, v} X) (R : ∀ k, MatchingAdjunction k X)
    (n : ℕ) (U : SimplicialObjectIn X)
    (hU : IsCoskeletal n ((nerveOpIso (AsSmall.{max (u + 1) v} SimplexCategory)).hom ≫ U))
    (hCover : IsHypercover R U) :
    ∃ V : AugmentedSimplicialObjectIn X, IsGeometricRealization U V ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv V.augmentationVertex) :=
  letI : FunctorToTypes.Small.{u} (simplexCategoryNerve.{max (u + 1) v}).op :=
    small_of_countablySmall SimplicialCoskeleton.countablySmall_simplexCategoryNerve_op
  exists_finalGeometricRealization_of_universalColimits hX.admitsCountableLimits
    (fun hK d ↦ letI := small_of_countablySmall.{u} hK; hX.admitsSmallColimits d)
    (hX.hasSmallUniversalColimits_anyUniverse _) R n U
    ((isCoskeletal_iff_pointwiseRightKan n U).1 hU) hCover

/-- **HTT Lemma 6.5.3.9.** In an ∞-topos, every `n`-coskeletal hypercovering
is effective (Definition 6.5.3.2): its colimit is a final object. -/
theorem exists_finalGeometricRealization (hX : IsInfinityTopos.{u, v} X)
    (n : ℕ) (U : SimplicialObjectIn X)
    (hU : IsCoskeletal n ((nerveOpIso (AsSmall.{max (u + 1) v} SimplexCategory)).hom ≫ U))
    (hCover : letI := hX.quasicategory; IsHypercover hX.matchingAdjunction U) :
    ∃ V : AugmentedSimplicialObjectIn X, IsGeometricRealization U V ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv V.augmentationVertex) :=
  letI := hX.quasicategory
  exists_finalGeometricRealization_of_isInfinityTopos hX hX.matchingAdjunction n U hU hCover

/-- Evaluation of a diagram category at a constant vertex is evaluation at that vertex. -/
private theorem diagramEvaluation_const {B : SSet.{u}} (k : B _⦋0⦌) (X : SSet.{u}) :
    diagramEvaluation (SSet.const k : (Δ[0] : SSet.{u}) ⟶ B) X = evalAtVertex k X := by
  have hp : (pre (SSet.const k : (Δ[0] : SSet.{u}) ⟶ B)).app X ≫ pointCotensorNatIso.hom.app X =
      lift (SSet.const ((stdSimplex.obj₀Equiv (n := 0)).symm 0) : (ihom B).obj X ⟶ Δ[0]) (𝟙 _) ≫
        uncurry ((pre (SSet.const k : (Δ[0] : SSet.{u}) ⟶ B)).app X) := by
    rw [pointCotensorNatIso_hom_app, uncurry_eq, ← Category.assoc, ← Category.assoc]
    apply congrArg (· ≫ (ihom.ev Δ[0]).app X)
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.lift_snd, Category.comp_id]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
  rw [diagramEvaluation, hp, uncurry_pre, ← Category.id_comp (evalAtVertex k X),
    comp_evalAtVertex, uncurry_id_eq_ev, ← Category.assoc]
  congr 1

private theorem isEffectiveEpimorphism_congr {X : SSet.{u}} [X.Quasicategory]
    {a b a' b' : X _⦋0⦌} (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge) :
    IsEffectiveEpimorphism e ↔ IsEffectiveEpimorphism e' := by
  obtain rfl : a = a' := by rw [← e.src_eq, ← e'.src_eq, h]
  obtain rfl : b = b' := by rw [← e.tgt_eq, ← e'.tgt_eq, h]
  obtain rfl : e = e' := Edge.ext h
  rfl

/-- The matching-map form of [HTT Definition 6.5.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=693)
agrees with `IsHypercovering`, for every choice `R` of the adjunctions of Notation 6.5.3.1.
Adapted from a proof by an independent reviewer. -/
theorem isHypercover_iff_isHypercovering {X : SSet.{u}} [X.Quasicategory]
    (R : ∀ k, MatchingAdjunction k X) (U : SimplicialObjectIn X) :
    IsHypercover R U ↔ IsHypercovering U := by
  rw [isHypercovering_iff_of_units U (fun n ↦ (R (coskeletonPrevDegree n)).right)
    (fun n ↦ (R (coskeletonPrevDegree n)).unit) (fun n ↦ (R (coskeletonPrevDegree n)).isUnit)]
  refine forall_congr' fun n ↦ isEffectiveEpimorphism_congr _ _ ?_
  have hev : ∀ m : ℕ, diagramEvaluation
      (SSet.const (simplexDegreeVertex.{u} m) : (Δ[0] : SSet.{u}) ⟶ _) X = evalAtDegree X m :=
    fun m ↦ diagramEvaluation_const _ X
  cases n <;>
  · change (diagramEvaluation _ X).app _ _ = (evalAtDegree X _).app _ _
    rw [hev]
    rfl

end CoskeletalHypercoverEffectivity

/-- **[HTT Lemma 6.5.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=695).** In an
∞-topos, every `n`-coskeletal hypercovering (Definition 6.5.3.2) is effective.
Adapted from a proof by an independent reviewer. -/
theorem IsInfinityTopos.isEffectiveHypercovering_of_isCoskeletal (hX : IsInfinityTopos.{u, v} X)
    (n : ℕ) (U : SimplicialObjectIn X)
    (hU : IsCoskeletal n ((nerveOpIso (AsSmall.{max (u + 1) v} SimplexCategory)).hom ≫ U))
    (hCover : IsHypercovering U) : IsEffectiveHypercovering U := by
  let := hX.quasicategory
  obtain ⟨V, hV, hF⟩ := exists_finalGeometricRealization hX n U hU
    ((isHypercover_iff_isHypercovering _ U).2 hCover)
  refine ⟨hCover, V, hV, ?_⟩
  have hv : SSet.yonedaEquiv V.augmentationVertex = V.app (op ⦋0⦌) augmentedEmptyVertex := by
    rw [AugmentedSimplicialObjectIn.augmentationVertex, SSet.yonedaEquiv_comp,
      simplicialObjectAugmentationPoint]
    rfl
  rw [← hv]
  exact (isTruncatedObject_neg_two_iff_isFinal _).1 ((isTruncatedObject_neg_two_iff_isHFinal _).2 hF)

end HigherToposTheory

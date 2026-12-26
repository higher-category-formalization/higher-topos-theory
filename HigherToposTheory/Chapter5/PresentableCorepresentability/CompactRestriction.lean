module

public import HigherToposTheory.Chapter5.PresentableCorepresentability.Classifier
public import HigherToposTheory.Chapter4.CofinalPushouts
public import HigherToposTheory.Chapter5.RightExact

import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import all HigherToposTheory.Chapter5.PresentableCorepresentability.Classifier
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness

/-!
# Cofinality of the compact part of a classifier

For the small replacement in [HTT §7.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=734),
the comparison uses the original classifier. The cone over a diagram in the comma is
constructed over the whole joined diagram in the original total. Compact generation
and continuity move its left apex to a compact stage and preserve the given right tip.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories
  (leftFibrations rightFibrations IsKappaSmall
    quasicategory_op rightFibrations_le_innerFibrations leftFibrations_le_innerFibrations)

universe u v w

namespace HigherToposTheory.PresentableCorepresentability

noncomputable section

private theorem exists_leftCone_of_isKappaCofiltered
    {E K : SSet.{u + 1}} {μ : Cardinal.{w}} (hE : IsKappaCofiltered E μ)
    (hK : IsKappaSmall K μ) (d : K ⟶ E) :
    ∃ q : simplicialLeftCone K ⟶ E, simplicialLeftConeDiagram.app K ≫ q = d := by
  obtain ⟨r, hr⟩ := hE.2.2 ((isKappaSmall_op_iff K μ).2 hK) (opFunctor.map d)
  obtain ⟨q, rfl⟩ := (oppositeLimitConeDiagram_bijective K E).2 r
  rw [oppositeLimitConeDiagram_diagram] at hr
  exact ⟨q, opEquivalence.fullyFaithfulFunctor.map_injective hr⟩

private theorem isKappaCofiltered_of_leftCones {X : SSet.{u + 1}} [X.Quasicategory]
    {μ : Cardinal.{w}} (hμ : μ.IsRegular)
    (h : ∀ {K : SSet.{u + 1}}, IsKappaSmall K μ → ∀ d : K ⟶ X,
      ∃ r : simplicialLeftCone K ⟶ X, simplicialLeftConeDiagram.app K ≫ r = d) :
    IsKappaCofiltered X μ := by
  refine ⟨quasicategory_op, hμ, fun {K} hK j ↦ ?_⟩
  let d := opEquivalence.fullyFaithfulFunctor.preimage
    ((opFunctorCompOpFunctorIso.app K).hom ≫ j)
  obtain ⟨r, hr⟩ := h ((isKappaSmall_op_iff K μ).2 hK) d
  refine ⟨simplicialRightConeFunctor.map (opFunctorCompOpFunctorIso.app K).inv ≫
    oppositeLimitConeDiagram r, ?_⟩
  rw [← simplicialRightConeDiagram.naturality_assoc, Functor.id_map]
  change _ ≫ simplicialRightConeDiagram.app K.op.op ≫ oppositeLimitConeDiagram r = _
  rw [oppositeLimitConeDiagram_diagram, hr]
  exact congrArg ((opFunctorCompOpFunctorIso.app K).inv ≫ ·)
    (opEquivalence.fullyFaithfulFunctor.map_preimage _) |>.trans (Iso.inv_hom_id_assoc _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Extend a diagram of compact-stage arrows into a fixed vertex in the full classifier.
The extension is in the literal comma simplicial set and agrees with the full given
diagram there. The cofilteredness rank and the compactness rank are independent. -/
theorem exists_leftCone_presentableCompactSlice_over
    {C E : SSet.{u + 1}} [C.Quasicategory] {p : E ⟶ C} (hp : leftFibrations p)
    {F : C ⟶ spaces.{u}}
    (hF : LeftFibrationCovariantZigzag (Over.mk p)
      (Over.mk (pullback.snd pointedSpacesProjection F)))
    {κ : Cardinal.{v}} (hcont : IsSmallKappaContinuous.{u + 1, v, u} F κ)
    (hgen : HasCompactColimitPresentations C κ)
    {μ : Cardinal.{w}} (hE : IsKappaCofiltered E μ) (x : E _⦋0⦌)
    {K : SSet.{u + 1}} (hK : IsKappaSmall K μ)
    (j : K ⟶ pullback (pullback.fst p (presentableCompactSubcategory C κ).ι)
      (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ E))) :
    ∃ r : simplicialLeftCone K ⟶ pullback
        (pullback.fst p (presentableCompactSubcategory C κ).ι)
        (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ E)),
      simplicialLeftConeDiagram.app K ≫ r = j := by
  let A := presentableCompactSubcategory C κ
  let t := pullback.fst p A.ι
  let a : (Δ[0] : SSet.{u + 1}) ⟶ E := SSet.const x
  let π := simplicialOvercategoryProjection a
  let d := j ≫ pullback.snd t π
  let q := simplicialOvercategoryHomEquiv a K d
  have hshape : IsKappaSmall (simplicialRightCone K) μ :=
    IsKappaSmall.join hE.2.1.aleph0_le hK
      (hasCardinalLT_of_finite (Δ[0] : SSet.{u + 1}).N _ hE.2.1.aleph0_le)
  let : InnerFibration p := ⟨leftFibrations_le_innerFibrations _ hp⟩
  let : E.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨l, hl⟩ := exists_leftCone_of_isKappaCofiltered hE hshape q.val
  obtain ⟨e, he₀, he₁⟩ := exists_edge_from_presentableCompactStage hp hF hcont hgen
    (simplicialLeftConePoint.app (simplicialRightCone K) ≫ l)
  obtain ⟨r, hr, hr₀⟩ := exists_leftCone_of_edge_to_apex _ l hl e he₁
  let α := simplicialJoinAssocIso (Δ[0] : SSet.{u + 1}) K Δ[0]
  have htip : simplicialJoinInr (simplicialLeftCone K) Δ[0] ≫ α.hom ≫ r = a := by
    change simplicialJoinInr (simplicialJoin Δ[0] K) Δ[0] ≫
      (simplicialJoinAssocIso Δ[0] K Δ[0]).hom ≫ r = a
    rw [inr_simplicialJoinAssocIso_hom_assoc]
    change simplicialRightConePoint.app K ≫ simplicialLeftConeDiagram.app (simplicialRightCone K) ≫ r = a
    rw [hr]
    exact q.property
  let s := (simplicialOvercategoryHomEquiv a (simplicialLeftCone K)).symm ⟨α.hom ≫ r, htip⟩
  have hs : simplicialLeftConeDiagram.app K ≫ s = d := by
    apply (simplicialOvercategoryHomEquiv a K).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    exact (mapInr_simplicialJoinAssocIso_hom_assoc _ _ _ r).trans hr
  have hs₀ : simplicialLeftConePoint.app K ≫ s ≫ π =
      simplicialLeftConePoint.app (simplicialRightCone K) ≫ r := by
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    change simplicialJoinInl Δ[0] K ≫ simplicialJoinInl (simplicialJoin Δ[0] K) Δ[0] ≫
      (simplicialJoinAssocIso Δ[0] K Δ[0]).hom ≫ r = _
    rw [inl_simplicialJoinAssocIso_hom_assoc, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
    rfl

  let f := s ≫ π ≫ p
  have hf : simplicialLeftConeDiagram.app K ≫ f =
      j ≫ pullback.fst t π ≫ pullback.snd p A.ι ≫ A.ι := by
    rw [← Category.assoc (simplicialLeftConeDiagram.app K), hs]
    dsimp only [d]
    rw [Category.assoc, ← pullback.condition_assoc (f := t) (g := π)]
    change j ≫ pullback.fst t π ≫ pullback.fst p A.ι ≫ p = _
    rw [pullback.condition]
  have hf₀ : simplicialLeftConePoint.app K ≫ f = simplicialJoinInl Δ[0] Δ[0] ≫ e ≫ p := by
    dsimp only [f]
    rw [← Category.assoc s, ← Category.assoc (simplicialLeftConePoint.app K), hs₀, hr₀, Category.assoc]
  have hRange : Subcomplex.range f ≤ A := by
    apply simplicialJoin_range_le_fullSubcategory
    · change Subcomplex.range (simplicialLeftConePoint.app K ≫ f) ≤ A
      rw [hf₀]
      exact range_le_fullSubcategory_of_vertices _ _ he₀
    · change Subcomplex.range (simplicialLeftConeDiagram.app K ≫ f) ≤ A
      rw [hf]
      rintro n _ ⟨z, rfl⟩
      exact ((j ≫ pullback.fst t π ≫ pullback.snd p A.ι).app n z).property
  let b := A.lift f hRange
  let c := pullback.lift (s ≫ π) b (by
    rw [Subcomplex.lift_ι]
    exact Category.assoc _ _ _)
  let r' := pullback.lift c s (pullback.lift_fst _ _ _)
  refine ⟨r', pullback.hom_ext ?_ ?_⟩
  · apply (cancel_mono t).1
    change ((simplicialLeftConeDiagram.app K ≫ r') ≫ pullback.fst t π) ≫ t =
      (j ≫ pullback.fst t π) ≫ t
    have hr' : r' ≫ pullback.fst t π = c := pullback.lift_fst _ _ _
    have hc : c ≫ t = s ≫ π := pullback.lift_fst _ _ _
    rw [Category.assoc (simplicialLeftConeDiagram.app K) r',
      Category.assoc (simplicialLeftConeDiagram.app K) (r' ≫ pullback.fst t π), hr', hc,
      ← Category.assoc (simplicialLeftConeDiagram.app K), hs]
    change (j ≫ pullback.snd t π) ≫ π = (j ≫ pullback.fst t π) ≫ t
    rw [Category.assoc, Category.assoc, pullback.condition]
  · change (simplicialLeftConeDiagram.app K ≫ r') ≫ pullback.snd t π = d
    rw [Category.assoc, show r' ≫ pullback.snd t π = s from pullback.lift_snd _ _ _, hs]

/-- The comma of the native compact restriction over any original classifier vertex
is cofiltered. -/
theorem isKappaCofiltered_presentableCompactSlice_over
    {C E : SSet.{u + 1}} [C.Quasicategory] {p : E ⟶ C} (hp : leftFibrations p)
    {F : C ⟶ spaces.{u}}
    (hF : LeftFibrationCovariantZigzag (Over.mk p)
      (Over.mk (pullback.snd pointedSpacesProjection F)))
    {κ : Cardinal.{v}} (hcont : IsSmallKappaContinuous.{u + 1, v, u} F κ)
    (hgen : HasCompactColimitPresentations C κ)
    {μ : Cardinal.{w}} (hE : IsKappaCofiltered E μ) (x : E _⦋0⦌) :
    IsKappaCofiltered (pullback (pullback.fst p (presentableCompactSubcategory C κ).ι)
      (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ E))) μ := by
  let A := presentableCompactSubcategory C κ
  let t := pullback.fst p A.ι
  let σ := pullback.snd p A.ι
  let a : (Δ[0] : SSet.{u + 1}) ⟶ E := SSet.const x
  let π := simplicialOvercategoryProjection a
  let X := pullback t π
  let : InnerFibration p := ⟨leftFibrations_le_innerFibrations _ hp⟩
  let : E.Quasicategory := quasicategory_of_innerFibration p
  let : A.toSSet.Quasicategory := fullSubcategory_quasicategory _
  have hσ : leftFibrations σ := leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp
  let : InnerFibration σ := ⟨leftFibrations_le_innerFibrations _ hσ⟩
  let : (presentableCompactSlice p κ).Quasicategory := quasicategory_of_innerFibration σ
  have hπ : rightFibrations π := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection a)
  have hf : rightFibrations (pullback.fst t π) :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _).flip hπ
  let : InnerFibration (pullback.fst t π) := ⟨rightFibrations_le_innerFibrations _ hf⟩
  let : X.Quasicategory := quasicategory_of_innerFibration (pullback.fst t π)
  exact isKappaCofiltered_of_leftCones hE.2.1
    (exists_leftCone_presentableCompactSlice_over hp hF hcont hgen hE x)

/-- The compact restriction of the cofiltered classifier is initial, equivalently its
opposite is cofinal. -/
theorem isCofinal_op_presentableCompactSlice
    {C E : SSet.{u + 1}} [C.Quasicategory] {p : E ⟶ C} (hp : leftFibrations p)
    {F : C ⟶ spaces.{u}}
    (hF : LeftFibrationCovariantZigzag (Over.mk p)
      (Over.mk (pullback.snd pointedSpacesProjection F)))
    {κ : Cardinal.{v}} (hcont : IsSmallKappaContinuous.{u + 1, v, u} F κ)
    (hgen : HasCompactColimitPresentations C κ)
    {μ : Cardinal.{w}} (hE : IsKappaCofiltered E μ) :
    IsCofinal (opFunctor.map (pullback.fst p (presentableCompactSubcategory C κ).ι)) := by
  let : InnerFibration p := ⟨leftFibrations_le_innerFibrations _ hp⟩
  let : E.Quasicategory := quasicategory_of_innerFibration p
  apply (isLeftCofinal_iff_isCofinal_opFunctor _).1
  apply (isLeftCofinal_iff_isWeaklyContractible_pullback _).2
  intro x
  exact (isWeaklyContractible_op_iff _).1
    (isKappaCofiltered_presentableCompactSlice_over hp hF hcont hgen hE x).isWeaklyContractible

end

end HigherToposTheory.PresentableCorepresentability

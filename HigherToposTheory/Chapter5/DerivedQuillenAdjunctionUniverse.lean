module

public import HigherToposTheory.Chapter5.BifibrantCollageUniverse
public import HigherToposTheory.Chapter5.DerivedQuillenReplacementUniverse
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
public import HigherToposTheory.Chapter2.EnrichedCartesianSquares

/-!
# The derived Quillen adjunction in separate universes

HTT Proposition 5.2.4.6, April 2017, printed p. 353. The adjunction and the
derived transition cylinders live on the coherent nerve of the original
bifibrant collage.
-/

@[expose] public section

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits MonoidalCategory
open LeanFormalizations.Quasicategories MorphismProperty SSet Opposite
open scoped Simplicial

noncomputable section

universe u v w

namespace HigherToposTheory.SplitUniverseQuillen

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "W" => SSet.{max u v}
set_option hygiene false in
set_option quotPrecheck false in
local notation "L" => SSet.uliftFunctor.{v, u}

local notation "N" => simplicialNerveFunctor

open DerivedQuillenAdjunction
open CartesianMonoidalCategory (fst snd)

attribute [local instance] liftedModel

variable {C D : Type (max u v)} [EnrichedCategory V C] [EnrichedCategory V D]
  [ModelCategory (ForgetEnrichment V C)] [ModelCategory (ForgetEnrichment V D)]
  {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
  {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj)
  (hC : HomAxioms C) (hD : HomAxioms D) (A : EnrichedAdjunction F G)

set_option hygiene false in
local notation "F↑" => liftFunctor C F
set_option hygiene false in
local notation "M" => originalCorrespondence F
set_option hygiene false in
local notation "M↑" => DerivedQuillenAdjunction.correspondence F↑

theorem quasicategory_of_iso {X Y : SSet.{w}} (e : X ≅ Y) (h : Y.Quasicategory) :
    X.Quasicategory := by
  let := h
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso e.hom)
  exact quasicategory_of_innerFibration e.hom

set_option backward.isDefEq.respectTransparency false in
theorem originalProjectionPullback :
    IsPullback (totalIso F).hom (originalProjection F) (M↑).projection (𝟙 _) :=
  IsPullback.of_horiz_isIso ⟨(totalIso_over F).trans (Category.comp_id _).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- HTT 5.2.4.6 on the nerve of the original bifibrant collage. The
simplicial Hom objects can live below the universe of objects and nerves. -/
def originalAdjunction :
    QuasicategoryAdjunction (originalNerve.{u, v} (BifibrantCategory C))
      (originalNerve.{u, v} (BifibrantCategory D)) where
  toIntervalCorrespondence := M
  sourceQuasicategory := by
    exact quasicategory_of_iso (endpointIso C) (liftedAdjunction q hC hD A).sourceQuasicategory
  targetQuasicategory := by
    exact quasicategory_of_iso (endpointIso D) (liftedAdjunction q hC hD A).targetQuasicategory
  cartesian := isCartesianFibration_of_isPullback originalProjectionPullback
    (liftedAdjunction q hC hD A).cartesian
  cocartesian := isCartesianFibration_of_isPullback
    (SSet.opEquivalence.{max u v}.functor.map_isPullback originalProjectionPullback)
    (liftedAdjunction q hC hD A).cocartesian

set_option backward.isDefEq.respectTransparency false in
/-- The actual edge of the original nerve specified by an original
enriched point, using the existing comparison for the ordinal [1]. -/
def originalNerveEdgeOfPoint {T : Type (max u v)} [EnrichedCategory V T] {a b : T}
    (p : 𝟙_ V ⟶ (a ⟶[V] b)) : (Δ[1] : W) ⟶ originalNerve.{u, v} T :=
  (coherentNerveEdgeOfPoint (C := lifted.{u, v} T)
    (b := a) (c := b) (Functor.LaxMonoidal.ε L ≫ (L).map p)).val ≫ (nerveLiftIso.{u, v} T).hom

/-- The original left replacement edge in the original nerve. -/
abbrev originalLeftEdge (x : BifibrantCategory C) :
    (Δ[1] : W) ⟶ (originalCorrespondence F).total :=
    originalNerveEdgeOfPoint (T := OriginalCollage.{u, v} F)
      (a := (originalSourceInclusion F).obj x)
      (b := (originalTargetInclusion F).obj
        ((bifibrantEquiv D).symm (originalLeftObject q (bifibrantEquiv C x))))
      (ForgetEnrichment.homTo V (originalLeftReplacement (F := F) (bifibrantEquiv C x)))

set_option backward.isDefEq.respectTransparency false in
theorem originalLeftEdge_transport (x : BifibrantCategory C) :
    originalLeftEdge q x ≫
      (totalIso F).hom =
    (coherentNerveEdgeOfPoint (originalLeftPointLifted q (bifibrantEquiv C x))).val := by
  rw [originalLeftEdge, originalNerveEdgeOfPoint, totalIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [originalLeftPointLifted_eq]
  change ((coherentNerveEdgeOfPoint _).map (collageFunctor F)).val = _
  rw [coherentNerveEdgeOfPoint_map]
  congr 2

/-- The original right replacement edge in the original nerve. -/
abbrev originalRightEdge (y : BifibrantCategory D) :
    (Δ[1] : W) ⟶ (originalCorrespondence F).total :=
    originalNerveEdgeOfPoint (T := OriginalCollage.{u, v} F)
      (a := (originalSourceInclusion F).obj
        ((bifibrantEquiv C).symm (originalRightObject q (bifibrantEquiv D y))))
      (b := (originalTargetInclusion F).obj y)
      (ForgetEnrichment.homTo V (originalRightReplacement (G := G) (bifibrantEquiv D y)) ≫
        counitMate F G (originalRightObject q (bifibrantEquiv D y)).val y.val (A.counit.app y.val))

set_option backward.isDefEq.respectTransparency false in
theorem originalRightEdge_transport (y : BifibrantCategory D) :
    originalRightEdge q A y ≫
      (totalIso F).hom =
    (coherentNerveEdgeOfPoint (originalRightPointLifted q A (bifibrantEquiv D y))).val := by
  rw [originalRightEdge, originalNerveEdgeOfPoint, totalIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [originalRightPointLifted_eq]
  change ((coherentNerveEdgeOfPoint _).map (collageFunctor F)).val = _
  rw [coherentNerveEdgeOfPoint_map]
  congr 2

set_option backward.isDefEq.respectTransparency false in
private theorem intervalFace_map {X Y : SSet.{w}} (f : X ⟶ Y) (i : Fin 2) :
    IntervalCorrespondence.intervalFace X i ≫ (f ▷ (Δ[1] : SSet.{w})) =
      f ≫ IntervalCorrespondence.intervalFace Y i := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp

set_option backward.isDefEq.respectTransparency false in
theorem intervalEdge_map {X Y : SSet.{w}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    IntervalCorrespondence.intervalEdge x ≫ (f ▷ (Δ[1] : SSet.{w})) =
      IntervalCorrespondence.intervalEdge (f.app (op ⦋0⦌) x) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp

def pullCylinder {X Y C₀ D₀ C₁ D₁ : SSet.{w}}
    {R : IntervalCorrespondence C₀ D₀} {S : IntervalCorrespondence C₁ D₁}
    (t : R.total ≅ S.total) (ht : t.hom ≫ S.projection = R.projection) (e : X ≅ Y)
    {left right : X ⟶ R.total} {leftUp rightUp : Y ⟶ S.total}
    (K : S.Cylinder leftUp rightUp)
    (hleft : left ≫ t.hom = e.hom ≫ leftUp)
    (hright : right ≫ t.hom = e.hom ≫ rightUp) :
    R.Cylinder left right where
  hom := (e.hom ▷ (Δ[1] : SSet.{w})) ≫ K.hom ≫ t.inv
  over := by
    have h : t.inv ≫ R.projection = S.projection := by rw [← ht, Iso.inv_hom_id_assoc]
    simp only [Category.assoc, h, K.over, CartesianMonoidalCategory.whiskerRight_snd]
  atSource := by
    rw [← Category.assoc, ← Category.assoc, intervalFace_map]
    simp only [Category.assoc, reassoc_of% K.atSource]
    rw [← Category.assoc, ← hleft, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  atTarget := by
    rw [← Category.assoc, ← Category.assoc, intervalFace_map]
    simp only [Category.assoc, reassoc_of% K.atTarget]
    rw [← Category.assoc, ← hright, Category.assoc, Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem endpointIso_vertex (T : Type (max u v)) [EnrichedCategory V T]
    [ModelCategory (ForgetEnrichment V T)] (x : BifibrantCategory T) :
    (endpointIso T).hom.app (op ⦋0⦌) ((simplicialNerveVertexEquiv
      (ForgetEnrichment V (BifibrantCategory T))).symm x) =
      (coherentNerveVertexEquiv (bifibrant (lifted T))).symm (bifibrantEquiv T x) := by
  let x₀ := (simplicialNerveVertexEquiv (ForgetEnrichment V (BifibrantCategory T))).symm x
  let y := (nerveLiftIso.{u, v} (BifibrantCategory T)).inv.app (op ⦋0⦌) x₀
  apply (coherentNerveVertexEquiv (bifibrant (lifted T))).injective
  change coherentNerveVertexEquiv (bifibrant (lifted T))
    (((N).map (bifibrantFunctor T)).app (op ⦋0⦌) y) =
      coherentNerveVertexEquiv (bifibrant (lifted T)) _
  rw [coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply]
  change bifibrantEquiv T (coherentNerveVertexEquiv (lifted (BifibrantCategory T)) y) =
    bifibrantEquiv T x
  apply congrArg (bifibrantEquiv T)
  rw [← nerveLiftIso_vertex (BifibrantCategory T)]
  have h := congrArg (fun f ↦ f x₀) ((nerveLiftIso.{u, v} (BifibrantCategory T)).inv_hom_id_app (op ⦋0⦌))
  change (nerveLiftIso.{u, v} (BifibrantCategory T)).hom.app (op ⦋0⦌) y = x₀ at h
  rw [h, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
include hC hD in
/-- The derived transition cylinders have the actual original replacement
edges as their components on the two original endpoint nerves. -/
theorem exists_originalCylinders :
    ∃ (f : originalNerve.{u, v} (BifibrantCategory C) ⟶ originalNerve.{u, v} (BifibrantCategory D))
      (g : originalNerve.{u, v} (BifibrantCategory D) ⟶ originalNerve.{u, v} (BifibrantCategory C))
      (K : (M).Cylinder (M).sourceInclusion (f ≫ (M).targetInclusion))
      (J : (M).Cylinder (g ≫ (M).sourceInclusion) (M).targetInclusion),
      (∀ x : BifibrantCategory C, IntervalCorrespondence.intervalEdge
        ((simplicialNerveVertexEquiv (ForgetEnrichment V (BifibrantCategory C))).symm x) ≫
          K.hom = originalLeftEdge q x) ∧
      (∀ y : BifibrantCategory D, IntervalCorrespondence.intervalEdge
        ((simplicialNerveVertexEquiv (ForgetEnrichment V (BifibrantCategory D))).symm y) ≫
          J.hom = originalRightEdge q A y) := by
  obtain ⟨f, g, K, J, hK, hJ⟩ := ReplacementMaps.exists_derivedTransitionCylinders
    (liftQuillen F G q) hC.lift hD.lift (r := originalReplacementMaps q) A.lift
  let e := endpointIso C
  let d := endpointIso D
  have hs : (M).sourceInclusion ≫ (totalIso F).hom = e.hom ≫ (M↑).sourceInclusion := by
    rw [originalCorrespondence_sourceInclusion, sourceComparison]
  have ht : (M).targetInclusion ≫ (totalIso F).hom = d.hom ≫ (M↑).targetInclusion := by
    rw [originalCorrespondence_targetInclusion, targetComparison]
  let f₀ := e.hom ≫ f ≫ d.inv
  let g₀ := d.hom ≫ g ≫ e.inv
  have hf : (f₀ ≫ (M).targetInclusion) ≫ (totalIso F).hom = e.hom ≫ (f ≫ (M↑).targetInclusion) := by
    simp only [f₀, Category.assoc, ht, Iso.inv_hom_id_assoc]
  have hg : (g₀ ≫ (M).sourceInclusion) ≫ (totalIso F).hom = d.hom ≫ (g ≫ (M↑).sourceInclusion) := by
    simp only [g₀, Category.assoc, hs, Iso.inv_hom_id_assoc]
  refine ⟨f₀, g₀, pullCylinder (totalIso F) (totalIso_over F) e K hs hf,
    pullCylinder (totalIso F) (totalIso_over F) d J hg ht, ?_, ?_⟩
  · intro x
    apply (cancel_mono (totalIso F).hom).1
    change (_ ≫ (e.hom ▷ (Δ[1] : W)) ≫ K.hom ≫ (totalIso F).inv) ≫ _ = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, intervalEdge_map]
    dsimp only [e]
    rw [endpointIso_vertex, hK, originalLeftEdge_transport]
  · intro y
    apply (cancel_mono (totalIso F).hom).1
    change (_ ≫ (d.hom ▷ (Δ[1] : W)) ≫ J.hom ≫ (totalIso F).inv) ≫ _ = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, intervalEdge_map]
    dsimp only [d]
    rw [endpointIso_vertex, hJ, originalRightEdge_transport]

set_option backward.isDefEq.respectTransparency false in
include hC hD in
theorem originalLeftEdge_isCocartesianOnOriginalNerve (x : BifibrantCategory C) :
    IsCocartesianEdge (originalProjection F) (originalLeftEdge q x) := by
  apply HigherToposTheory.isCocartesianEdge_of_isPullback originalProjectionPullback
  rw [originalLeftEdge_transport]
  exact (originalReplacementMaps q).leftEdge_isCocartesian
    (q := liftQuillen F G q) (hC := hC.lift) (hD := hD.lift) (bifibrantEquiv C x)

set_option backward.isDefEq.respectTransparency false in
include hC hD in
theorem originalRightEdge_isCartesianOnOriginalNerve (y : BifibrantCategory D) :
    IsCartesianEdge (originalProjection F) (originalRightEdge q A y) := by
  apply HigherToposTheory.isCartesianEdge_of_isPullback originalProjectionPullback
  rw [originalRightEdge_transport]
  exact (originalReplacementMaps q).rightEdge_isCartesian
    (q := liftQuillen F G q) (hC := hC.lift) (hD := hD.lift) A.lift (bifibrantEquiv D y)

set_option backward.isDefEq.respectTransparency false in
include q A hC hD in
/-- Both derived functors are associated to the same original
relative bifibrant nerve. -/
theorem exists_originalDerivedTransitions :
    ∃ f g, (M).IsAssociatedLeft f ∧ (M).IsAssociatedRight g := by
  obtain ⟨f, g, K, J, hK, hJ⟩ := exists_originalCylinders q hC hD A
  refine ⟨f, g, ⟨K, ?_⟩, ⟨J, ?_⟩⟩
  · intro x
    obtain ⟨x, rfl⟩ := (simplicialNerveVertexEquiv (ForgetEnrichment V (BifibrantCategory C))).symm.surjective x
    rw [hK]
    exact originalLeftEdge_isCocartesianOnOriginalNerve q hC hD x
  · intro y
    obtain ⟨y, rfl⟩ := (simplicialNerveVertexEquiv (ForgetEnrichment V (BifibrantCategory D))).symm.surjective y
    rw [hJ]
    exact originalRightEdge_isCartesianOnOriginalNerve q hC hD A y

end HigherToposTheory.SplitUniverseQuillen

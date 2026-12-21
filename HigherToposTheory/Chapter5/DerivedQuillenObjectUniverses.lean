module

public import HigherToposTheory.Chapter5.BifibrantObjectPresentation
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion

/-!
# Derived Quillen adjunctions on independently sized original object types

HTT Proposition 5.2.4.6, April 2017, printed p. 353. The source and target
objects can be in different universes, including below the simplicial Hom
universe. The original model chooses the replacement maps before either lift.
-/

@[expose] public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

universe u v w

namespace HigherToposTheory.SplitUniverseQuillen.ObjectPresentation

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "W" => SSet.{max u v w}
set_option hygiene false in
set_option quotPrecheck false in
local notation "L" => SSet.uliftFunctor.{max v w, u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "U" => ForgetEnrichment V

open DerivedQuillenAdjunction (ReplacementMaps quillenLeft_isCofibrant quillenRight_isFibrant)

attribute [local instance] model liftedModel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type v} {D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  [ModelCategory (U C)] [ModelCategory (U D)]
  {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
  {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj) (A : Adjunction F G)

set_option hygiene false in
local notation "Cₚ" => Objects.{max u v w} C
set_option hygiene false in
local notation "Dₚ" => Objects.{max u v w} D
set_option hygiene false in
local notation "Fₚ" => map.{u, v, w, max u v w, max u v w} F
set_option hygiene false in
local notation "Gₚ" => map.{u, w, v, max u v w, max u v w} G
set_option hygiene false in
local notation "F↑" => liftFunctor.{u, max v w} Cₚ Fₚ
set_option hygiene false in
local notation "G↑" => liftFunctor.{u, max v w} Dₚ Gₚ
set_option hygiene false in
local notation "Aₚ" => Adjunction.present.{u, v, w, max u v w} A
set_option hygiene false in
local notation "M" => correspondence F
set_option hygiene false in
local notation "M↑" => DerivedQuillenAdjunction.correspondence F↑
set_option hygiene false in
local notation "q↑" => liftQuillen Fₚ Gₚ (quillen.{u, v, w, max u v w, max u v w} q)

/-- The original chosen trivial cofibration from the left adjoint value. -/
abbrev leftReplacement (x : BifibrantCategory C) :=
  FibrantObject.HoCat.iResolutionObj (F.forget.obj (ForgetEnrichment.of V x.val))

/-- The original chosen trivial fibration to the right adjoint value. -/
abbrev rightReplacement (y : BifibrantCategory D) :=
  CofibrantObject.HoCat.pResolutionObj (G.forget.obj (ForgetEnrichment.of V y.val))

/-- The original chosen fibrant replacement of a left value is also cofibrant. -/
def leftObject (x : BifibrantCategory C) : BifibrantCategory D := by
  let : IsCofibrant (ForgetEnrichment.of V x.val) := x.property.1
  let : IsCofibrant (F.forget.obj (ForgetEnrichment.of V x.val)) := quillenLeft_isCofibrant q _
  let d := FibrantObject.HoCat.resolutionObj (F.forget.obj (ForgetEnrichment.of V x.val))
  exact ⟨ForgetEnrichment.to V d, inferInstanceAs (IsCofibrant d), inferInstanceAs (IsFibrant d)⟩

/-- The original chosen cofibrant replacement of a right value is also fibrant. -/
def rightObject (y : BifibrantCategory D) : BifibrantCategory C := by
  let : IsFibrant (ForgetEnrichment.of V y.val) := y.property.2
  let : IsFibrant (G.forget.obj (ForgetEnrichment.of V y.val)) := quillenRight_isFibrant q _
  let c := CofibrantObject.HoCat.resolutionObj (G.forget.obj (ForgetEnrichment.of V y.val))
  exact ⟨ForgetEnrichment.to V c, inferInstanceAs (IsCofibrant c), inferInstanceAs (IsFibrant c)⟩

/-- The two successive lifts on the source bifibrant objects. -/
def sourceObjectEquiv : BifibrantCategory C ≃ DerivedQuillenAdjunction.bifibrant (lifted.{u, max v w} Cₚ) :=
  (bifibrantEquiv.{u, v, max u v w} C).trans (SplitUniverseQuillen.bifibrantEquiv.{u, max v w} Cₚ)

/-- The two successive lifts on the target bifibrant objects. -/
def targetObjectEquiv : BifibrantCategory D ≃ DerivedQuillenAdjunction.bifibrant (lifted.{u, max v w} Dₚ) :=
  (bifibrantEquiv.{u, w, max u v w} D).trans (SplitUniverseQuillen.bifibrantEquiv.{u, max v w} Dₚ)

/-- The mounted proof uses the images of the actual original choices. -/
def replacementMaps : ReplacementMaps F↑ G↑ where
  leftObj x := targetObjectEquiv.{u, v, w} (leftObject q (sourceObjectEquiv.{u, v, w}.symm x))
  rightObj y := sourceObjectEquiv.{u, v, w} (rightObject q (targetObjectEquiv.{u, v, w}.symm y))
  leftReplacement x := (ordinaryEquiv.{u, max v w} Dₚ).functor.map
    ((ordinary.{u, w, max u v w} D).functor.map (leftReplacement (F := F) (sourceObjectEquiv.{u, v, w}.symm x)))
  rightReplacement y := (ordinaryEquiv.{u, max v w} Cₚ).functor.map
    ((ordinary.{u, v, max u v w} C).functor.map (rightReplacement (G := G) (targetObjectEquiv.{u, v, w}.symm y)))
  leftCofibration x := by
    let f := leftReplacement (F := F) (sourceObjectEquiv.{u, v, w}.symm x)
    have hf : Cofibration f := inferInstance
    exact (cofibration_map_iff.{u, max v w} Dₚ _).2 ⟨hf.1⟩
  leftWeakEquivalence x := by
    let f := leftReplacement (F := F) (sourceObjectEquiv.{u, v, w}.symm x)
    have hf : WeakEquivalence f := inferInstance
    exact (weakEquivalence_map_iff.{u, max v w} Dₚ _).2 ⟨hf.1⟩
  rightFibration y := by
    let f := rightReplacement (G := G) (targetObjectEquiv.{u, v, w}.symm y)
    have hf : Fibration f := inferInstance
    exact (fibration_map_iff.{u, max v w} Cₚ _).2 ⟨hf.1⟩
  rightWeakEquivalence y := by
    let f := rightReplacement (G := G) (targetObjectEquiv.{u, v, w}.symm y)
    have hf : WeakEquivalence f := inferInstance
    exact (weakEquivalence_map_iff.{u, max v w} Cₚ _).2 ⟨hf.1⟩

/-- The original mixed point supplied by the left replacement. -/
def leftPoint (x : BifibrantCategory C) :
    𝟙_ V ⟶ (F.obj x.val ⟶[V] (leftObject q x).val) :=
  ForgetEnrichment.homTo V (leftReplacement (F := F) x)

/-- The original mixed point supplied by the mate of the right replacement. -/
def rightPoint (y : BifibrantCategory D) :
    𝟙_ V ⟶ (F.obj (rightObject q y).val ⟶[V] y.val) :=
  ForgetEnrichment.homTo V (rightReplacement (G := G) y) ≫
    mate F G (rightObject q y).val y.val (A.counit.app y.val)

/-- The full comparison from the actual collage nerve to the nerve used by the proof. -/
def proofTotalIso (F : EnrichedFunctor V C D) : (correspondence F).total ≅ (M↑).total :=
  totalIso F ≪≫ SplitUniverseQuillen.totalIso.{u, max v w} Fₚ

private theorem proofTotalIso_over : (proofTotalIso F).hom ≫ (M↑).projection = (M).projection := by
  change ((totalIso F).hom ≫ (SplitUniverseQuillen.totalIso.{u, max v w} Fₚ).hom) ≫
    DerivedQuillenAdjunction.nerveProjection F↑ = _
  rw [Category.assoc, SplitUniverseQuillen.totalIso_over]
  rfl

private theorem proofProjectionPullback :
    IsPullback (proofTotalIso F).hom (M).projection (M↑).projection (𝟙 _) :=
  IsPullback.of_horiz_isIso ⟨proofTotalIso_over.trans (Category.comp_id _).symm⟩

/-- The source endpoint comparison used by the mounted proof. -/
def proofSourceIso (C : Type v) [EnrichedCategory V C] [ModelCategory (U C)] :=
  endpointIso.{u, v, max u v w} C ≪≫ SplitUniverseQuillen.endpointIso.{u, max v w} Cₚ

/-- The target endpoint comparison used by the mounted proof. -/
def proofTargetIso (D : Type w) [EnrichedCategory V D] [ModelCategory (U D)] :=
  endpointIso.{u, w, max u v w} D ≪≫ SplitUniverseQuillen.endpointIso.{u, max v w} Dₚ

private theorem sourceComparison_proof : (M).sourceInclusion ≫ (proofTotalIso F).hom =
    (proofSourceIso.{u, v, w} C).hom ≫ (M↑).sourceInclusion := by
  rw [correspondence_sourceInclusion, proofTotalIso, Iso.trans_hom, ← Category.assoc, sourceComparison]
  rw [Category.assoc, originalCorrespondence_sourceInclusion, SplitUniverseQuillen.sourceComparison]
  exact (Category.assoc _ _ _).symm

private theorem targetComparison_proof : (M).targetInclusion ≫ (proofTotalIso F).hom =
    (proofTargetIso.{u, v, w} D).hom ≫ (M↑).targetInclusion := by
  rw [correspondence_targetInclusion, proofTotalIso, Iso.trans_hom, ← Category.assoc, targetComparison]
  rw [Category.assoc, originalCorrespondence_targetInclusion, SplitUniverseQuillen.targetComparison]
  exact (Category.assoc _ _ _).symm

omit [ModelCategory (U C)] [ModelCategory (U D)] in
/-- After both lifts the mate is the simplicial lift of the actual original mate. -/
theorem mate_transport (c : C) (d : D) :
    simplicialCounitMate F↑ G↑ (ULift.up c) (d := ULift.up d) ((Aₚ).lift.counit.app (ULift.up d)) =
      (L).map (mate F G c d (A.counit.app d)) :=
  counitMate_lift Fₚ Gₚ _ _ ((Aₚ).counit.app (ULift.up d))

/-- The edge of the original total nerve given by the chosen left replacement point. -/
def leftEdge (x : BifibrantCategory C) : (Δ[1] : W) ⟶ (M).total :=
  (coherentNerveEdgeOfPoint (C := LiftedCollage.{u, max v w} Fₚ)
    (b := DerivedQuillenAdjunction.source F↑ (sourceObjectEquiv.{u, v, w} x))
    (c := DerivedQuillenAdjunction.target F↑ (targetObjectEquiv.{u, v, w} (leftObject q x)))
    (Functor.LaxMonoidal.ε L ≫ (L).map (leftPoint q x))).val ≫ (proofTotalIso F).inv

/-- The edge of the original total nerve given by the mate of the chosen right replacement. -/
def rightEdge (y : BifibrantCategory D) : (Δ[1] : W) ⟶ (M).total :=
  (coherentNerveEdgeOfPoint (C := LiftedCollage.{u, max v w} Fₚ)
    (b := DerivedQuillenAdjunction.source F↑ (sourceObjectEquiv.{u, v, w} (rightObject q y)))
    (c := DerivedQuillenAdjunction.target F↑ (targetObjectEquiv.{u, v, w} y))
    (Functor.LaxMonoidal.ε L ≫ (L).map (rightPoint q A y))).val ≫ (proofTotalIso F).inv

/-- The comparison carries the original left edge to the mounted proof's chosen edge. -/
theorem leftEdge_transport (x : BifibrantCategory C) :
    leftEdge q x ≫ (proofTotalIso F).hom =
      (coherentNerveEdgeOfPoint ((replacementMaps q).leftPoint (sourceObjectEquiv.{u, v, w} x))).val := by
  rw [leftEdge, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  congr 2

/-- The comparison carries the original right edge to the mounted proof's chosen edge. -/
theorem rightEdge_transport (y : BifibrantCategory D) :
    rightEdge q A y ≫ (proofTotalIso F).hom =
      (coherentNerveEdgeOfPoint ((replacementMaps q).rightPoint (Aₚ).lift (targetObjectEquiv.{u, v, w} y))).val := by
  rw [rightEdge, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  congr 2
  change _ = ForgetEnrichment.homTo W ((ordinaryEquiv.{u, max v w} Cₚ).functor.map _) ≫
    simplicialCounitMate F↑ G↑ (ULift.up (rightObject q y).val) (d := ULift.up y.val)
      ((Aₚ).lift.counit.app (ULift.up y.val))
  rw [ordinaryEquiv_homTo, mate_transport, Category.assoc, ← (L).map_comp]
  rfl

private theorem proofSourceIso_vertex (x : BifibrantCategory C) :
    (proofSourceIso.{u, v, w} C).hom.app (op ⦋0⦌) (vertex.{u, v, max u v w} C x) =
      (coherentNerveVertexEquiv _).symm (sourceObjectEquiv.{u, v, w} x) := by
  change (SplitUniverseQuillen.endpointIso.{u, max v w} Cₚ).hom.app (op ⦋0⦌)
    ((endpointIso.{u, v, max u v w} C).hom.app (op ⦋0⦌) (vertex.{u, v, max u v w} C x)) = _
  rw [endpointIso_vertex, SplitUniverseQuillen.endpointIso_vertex]
  rfl

private theorem proofTargetIso_vertex (y : BifibrantCategory D) :
    (proofTargetIso.{u, v, w} D).hom.app (op ⦋0⦌) (vertex.{u, w, max u v w} D y) =
      (coherentNerveVertexEquiv _).symm (targetObjectEquiv.{u, v, w} y) := by
  change (SplitUniverseQuillen.endpointIso.{u, max v w} Dₚ).hom.app (op ⦋0⦌)
    ((endpointIso.{u, w, max u v w} D).hom.app (op ⦋0⦌) (vertex.{u, w, max u v w} D y)) = _
  rw [endpointIso_vertex, SplitUniverseQuillen.endpointIso_vertex]
  rfl

variable (hC : IsSimplicialModelCategory.{u} (U C)) (hD : IsSimplicialModelCategory.{u} (U D))

/-- HTT 5.2.4.6 on the actual bifibrant collage of the original pair. -/
def originalAdjunction : QuasicategoryAdjunction
    ((SSet.uliftFunctor.{max u v w, max u v}).obj (nerve (BifibrantCategory C)))
    ((SSet.uliftFunctor.{max u v w, max u w}).obj (nerve (BifibrantCategory D))) := by
  let H := ReplacementMaps.adjunction q↑
    (homAxioms.{u, v, max v w} C hC).lift (homAxioms.{u, w, max v w} D hD).lift
    (r := replacementMaps q) (Aₚ).lift
  exact
    { toIntervalCorrespondence := M
      sourceQuasicategory := quasicategory_of_iso (proofSourceIso.{u, v, w} C) H.sourceQuasicategory
      targetQuasicategory := quasicategory_of_iso (proofTargetIso.{u, v, w} D) H.targetQuasicategory
      cartesian := by exact isCartesianFibration_of_isPullback proofProjectionPullback H.cartesian
      cocartesian := by
        exact isCartesianFibration_of_isPullback
          (SSet.opEquivalence.{max u v w}.functor.map_isPullback proofProjectionPullback) H.cocartesian }

include hC hD in
/-- Both derived cylinders have the chosen original replacement edges at their components. -/
theorem exists_originalCylinders :
    ∃ f, ∃ g, ∃ (K : (M).Cylinder (M).sourceInclusion (f ≫ (M).targetInclusion))
      (J : (M).Cylinder (g ≫ (M).sourceInclusion) (M).targetInclusion),
      (∀ x : BifibrantCategory C, IntervalCorrespondence.intervalEdge (vertex.{u, v, max u v w} C x) ≫ K.hom = leftEdge q x) ∧
      (∀ y : BifibrantCategory D, IntervalCorrespondence.intervalEdge (vertex.{u, w, max u v w} D y) ≫ J.hom = rightEdge q A y) := by
  obtain ⟨f, g, K, J, hK, hJ⟩ := ReplacementMaps.exists_derivedTransitionCylinders q↑
    (homAxioms.{u, v, max v w} C hC).lift (homAxioms.{u, w, max v w} D hD).lift
    (r := replacementMaps q) (Aₚ).lift
  let e := proofSourceIso.{u, v, w} C
  let d := proofTargetIso.{u, v, w} D
  let t := proofTotalIso F
  have hs : (M).sourceInclusion ≫ t.hom = e.hom ≫ (M↑).sourceInclusion := sourceComparison_proof
  have ht : (M).targetInclusion ≫ t.hom = d.hom ≫ (M↑).targetInclusion := targetComparison_proof
  let f₀ := e.hom ≫ f ≫ d.inv
  let g₀ := d.hom ≫ g ≫ e.inv
  have hf : (f₀ ≫ (M).targetInclusion) ≫ t.hom = e.hom ≫ (f ≫ (M↑).targetInclusion) := by
    simp only [f₀, Category.assoc, ht, Iso.inv_hom_id_assoc]
  have hg : (g₀ ≫ (M).sourceInclusion) ≫ t.hom = d.hom ≫ (g ≫ (M↑).sourceInclusion) := by
    simp only [g₀, Category.assoc, hs, Iso.inv_hom_id_assoc]
  refine ⟨f₀, g₀, pullCylinder t proofTotalIso_over e K hs hf,
    pullCylinder t proofTotalIso_over d J hg ht, ?_, ?_⟩
  · intro x
    apply (cancel_mono t.hom).1
    change (_ ≫ (e.hom ▷ (Δ[1] : W)) ≫ K.hom ≫ t.inv) ≫ _ = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, intervalEdge_map, proofSourceIso_vertex, hK, leftEdge_transport]
  · intro y
    apply (cancel_mono t.hom).1
    change (_ ≫ (d.hom ▷ (Δ[1] : W)) ≫ J.hom ≫ t.inv) ≫ _ = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, intervalEdge_map, proofTargetIso_vertex, hJ, rightEdge_transport]

include hC hD in
/-- The chosen left replacement is cocartesian over the original interval. -/
theorem leftEdge_isCocartesian (x : BifibrantCategory C) : IsCocartesianEdge (projection F) (leftEdge q x) := by
  apply HigherToposTheory.isCocartesianEdge_of_isPullback proofProjectionPullback
  rw [leftEdge_transport]
  exact (replacementMaps q).leftEdge_isCocartesian q↑
    (homAxioms.{u, v, max v w} C hC).lift (homAxioms.{u, w, max v w} D hD).lift (sourceObjectEquiv x)

include hC hD in
/-- The chosen right replacement is cartesian over the original interval. -/
theorem rightEdge_isCartesian (y : BifibrantCategory D) : IsCartesianEdge (projection F) (rightEdge q A y) := by
  apply HigherToposTheory.isCartesianEdge_of_isPullback proofProjectionPullback
  rw [rightEdge_transport]
  exact (replacementMaps q).rightEdge_isCartesian q↑
    (homAxioms.{u, v, max v w} C hC).lift (homAxioms.{u, w, max v w} D hD).lift (Aₚ).lift (targetObjectEquiv y)

include q A hC hD in
/-- Both associated derived transitions are realized over the same original collage nerve. -/
theorem exists_originalDerivedTransitions : ∃ f g, (M).IsAssociatedLeft f ∧ (M).IsAssociatedRight g := by
  obtain ⟨f, g, K, J, hK, hJ⟩ := exists_originalCylinders q A hC hD
  refine ⟨f, g, ⟨K, ?_⟩, ⟨J, ?_⟩⟩
  · intro ⟨x⟩
    obtain ⟨x, rfl⟩ := (simplicialNerveVertexEquiv (U (BifibrantCategory C))).symm.surjective x
    exact (hK x).symm ▸ leftEdge_isCocartesian q hC hD x
  · intro ⟨y⟩
    obtain ⟨y, rfl⟩ := (simplicialNerveVertexEquiv (U (BifibrantCategory D))).symm.surjective y
    exact (hJ y).symm ▸ rightEdge_isCartesian q A hC hD y

/-- When the endpoint nerves already share the universe of the total nerve, the adjunction
can be stated on the literal endpoint nerves as well as the literal collage nerve. -/
def originalAdjunctionOnNerves {C D : Type v} [EnrichedCategory V C] [EnrichedCategory V D]
    [ModelCategory (U C)] [ModelCategory (U D)]
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj) (A : Adjunction F G)
    (hC : IsSimplicialModelCategory.{u} (U C)) (hD : IsSimplicialModelCategory.{u} (U D)) :
    QuasicategoryAdjunction (nerve (BifibrantCategory C)) (nerve (BifibrantCategory D)) := by
  let H := originalAdjunction q A hC hD
  let e := simplifyNerveLift (nerve (BifibrantCategory C))
  let d := simplifyNerveLift (nerve (BifibrantCategory D))
  exact
    { total := H.total
      projection := H.projection
      source := e.inv ≫ H.source
      target := d.inv ≫ H.target
      sourceEquivalence := by
        change SSet.categoricalEquivalences (e.inv ≫ (correspondence F).source)
        exact SSet.categoricalEquivalences.of_isIso _
      targetEquivalence := by
        change SSet.categoricalEquivalences (d.inv ≫ (correspondence F).target)
        exact SSet.categoricalEquivalences.of_isIso _
      sourceQuasicategory := quasicategory_of_iso e.symm H.sourceQuasicategory
      targetQuasicategory := quasicategory_of_iso d.symm H.targetQuasicategory
      cartesian := H.cartesian
      cocartesian := H.cocartesian }

end HigherToposTheory.SplitUniverseQuillen.ObjectPresentation

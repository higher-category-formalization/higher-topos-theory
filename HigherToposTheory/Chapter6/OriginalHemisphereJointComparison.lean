module

import all HigherToposTheory.Chapter6.OriginalHemisphereJointCylinder

/-!
# Coherent comparison for the evaluated hemisphere pair

HTT Remark 6.5.1.5 (printed p. 660). The two coordinates of a varying
strict probe give one family in the pullback of fat overcategories.
After evaluation the comparison depends only on the map to the strict
product, not on a choice of lower hemisphere lift.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Parameters

variable {V : SmallSimplicialCategory.{u}} {A B C : V} {D T T' K : SSet.{u}}
  (J : simplicialNerveFunctor.obj V ⟶ D)

private theorem jointFamily_parameter (j : T ⟶ T') (g : T' ⊗ K ⟶ A ⟶[SSet] C) :
    j ≫ coherentFamilyClassifier J g = coherentFamilyClassifier J ((j ▷ K) ≫ g) := by
  apply (fatOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  rw [fatOvercategoryHomEquiv_naturality, coherentFamilyClassifier, coherentFamilyClassifier,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  dsimp only [coherentFamilyCone]
  apply fatJoin.hom_ext
  · rw [fatJoin.inl_map_assoc, fatJoin.inl_desc, fatJoin.inl_desc, SSet.comp_const]
  · rw [fatJoin.cylinder_map_assoc, fatJoin.cylinder_desc, fatJoin.cylinder_desc,
      comp_whiskerRight_assoc]
    rfl
  · rw [fatJoin.inr_map_assoc, Category.id_comp, fatJoin.inr_desc, fatJoin.inr_desc]

private theorem jointLift_parameter (j : T ⟶ T') (e : CoherentNerveEdge B C)
    (l : T' ⊗ K ⟶ A ⟶[SSet] B) :
    j ≫ coherentLiftClassifier J e l = coherentLiftClassifier J e ((j ▷ K) ≫ l) := by
  apply (fatOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  rw [fatOvercategoryHomEquiv_naturality, coherentLiftClassifier, coherentLiftClassifier,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  dsimp only [ArrowExtensionPrism.extension]
  apply fatJoin.hom_ext
  · rw [fatJoin.inl_map_assoc, fatJoin.inl_desc, fatJoin.inl_desc, SSet.comp_const]
  · rw [fatJoin.cylinder_map_assoc, fatJoin.cylinder_desc, fatJoin.cylinder_desc, ← Category.assoc]
    congr 1
  · rw [fatJoin.inr_map_assoc, Category.id_comp, fatJoin.inr_desc, fatJoin.inr_desc]

private theorem jointFamily_apex (g : T ⊗ K ⟶ A ⟶[SSet] C) :
    coherentFamilyClassifier J g ≫ fatOvercategoryProjection _ = SSet.const (chartObject J A) := by
  rw [fatOvercategoryProjection_homEquiv, coherentFamilyClassifier, Equiv.apply_symm_apply]
  dsimp only [coherentFamilyCone]
  rw [fatJoin.inl_desc]

end Parameters

open KanSliceBaseChange SplitUniverseQuillen BifibrantSliceMappingComparison BifibrantSliceNerve
open MonoidalClosed

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {X Y Z T T' : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
  (A : KanSlice Z) (i : ℕ) {D : SSet.{u+1}} (J : nerve Z ⟶ D)
  (m : A.val.left ⊗ T ⟶ liftedSphere p q i)
  (hm : m ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom)

private theorem jointCompatibility :
    (L.obj T ◁ lowerSphere i) ≫ liftEnrichedFamily (equatorUniverseIso (i+1))
        (strictSphereEnriched p q A i m hm) =
      liftEnrichedFamily (lowerUniverseIso i) (strictLowerEnriched p q A i m hm) ≫
        probePostcompose (SSet.const (coherentNerveEdgeEquiv _ _
          (strictSliceNerveEdge (boundaryChartMap p q)))) := by
  rw [liftEnrichedFamily_restrict _ _ _ _ (lowerSphereUniverseIso i),
    strictHemisphereEnriched_compatible, ← liftEnrichedPostcompose]
  simp only [liftEnrichedFamily, Functor.map_comp, Category.assoc]

/-- Evaluate the actual coherent hemisphere source before discarding the lower lift. -/
private def jointProbe : L.obj T ⟶ fatEvaluatedSource
    (chartArrow J (strictSliceNerveEdge (boundaryChartMap p q))) i :=
  coherentHemisphereSource (A := A) J (strictSliceNerveEdge (boundaryChartMap p q)) i
    (liftEnrichedFamily (lowerUniverseIso i) (strictLowerEnriched p q A i m hm))
    (liftEnrichedFamily (equatorUniverseIso (i+1)) (strictSphereEnriched p q A i m hm))
    (jointCompatibility p q A i m hm) ≫ fatSourcePair _ i

/-- The sphere projection uses the upper cotensor of the product projection. -/
theorem jointProbe_sphere :
    jointProbe p q A i J m hm ≫ pullback.fst _ _ =
      coherentFamilyClassifier (A := A) (C := midBoundaryObj q) J
        (liftEnrichedFamily (equatorUniverseIso (i+1)) ((β_ T (Sphere i)).hom ≫
          uncurry (strictSphereApexProbe p q A i m hm ≫
            (relativeCotensorMappingIso q (Sphere i) A.val).hom))) := by
  rw [jointProbe, Category.assoc, fatSourcePair, pullback.lift_fst,
    coherentHemisphereSource, pullback.lift_fst, strictSphereEnriched_eq_upperCotensor]

/-- The other projection is the entire coherent triangle, not just the first edge. -/
theorem jointProbe_triangle :
    let e := strictSliceNerveEdge (boundaryChartMap p q)
    jointProbe p q A i J m hm ≫ pullback.snd _ _ =
      coherentLiftClassifier (A := A) J e
        (liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋0⦌) (strictLastEnriched p q A i m hm)) ≫
        fatRestrict edgeParameter (show edgeParameter ≫ cylinderDiagram (chartArrow J e) _ =
          edgeSimplex (chartArrow J e) by
            rw [cylinderDiagram, edgeParameter, lift_snd_assoc, Category.id_comp]) := by
  dsimp only
  rw [jointProbe, Category.assoc, fatSourcePair, pullback.lift_snd,
    coherentHemisphereSource_evaluation, strictLowerEnriched_lastVertex]

private theorem liftFamily_parameter {K H : SSet.{u}} {M : SSet.{u+1}} (d : L.obj K ≅ M)
    (j : T ⟶ T') (g : T' ⊗ K ⟶ H) :
    (L.map j ▷ M) ≫ liftEnrichedFamily d g = liftEnrichedFamily d ((j ▷ K) ≫ g) := by
  dsimp only [liftEnrichedFamily]
  rw [Functor.map_comp, ← Functor.LaxMonoidal.μ_natural_left_assoc,
    whisker_exchange_assoc]

private theorem jointLast_parameter (j : T ⟶ T')
    (n : A.val.left ⊗ T' ⟶ liftedSphere p q i)
    (hn : n ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom)
    (hx : (A.val.left ◁ j) ≫ n ≫ (universalLast p q i).left = m ≫ (universalLast p q i).left) :
    (j ▷ (Δ[0] : SSet.{u})) ≫ strictLastEnriched p q A i n hn = strictLastEnriched p q A i m hm := by
  apply (sliceSimplicialMappingHomEquiv _ _ _).injective
  rw [sliceSimplicialMappingHomEquiv_comp_parameter]
  dsimp only [strictLastEnriched, strictEnrichedFamily]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  change (A.val.left ◁ (j ▷ (Δ[0] : SSet.{u}))) ≫ familyReorder _ _ _ ≫ snd _ _ ≫
      n ≫ (universalLast p q i).left = familyReorder _ _ _ ≫ snd _ _ ≫ m ≫ (universalLast p q i).left
  rw [← hx]
  rfl

set_option maxHeartbeats 1000000 in
/-- Parameter naturality and independence of the lower lift simultaneously:
only agreement after the actual strict product comparison is needed. -/
theorem jointProbe_descent (j : T ⟶ T')
    (n : A.val.left ⊗ T' ⟶ liftedSphere p q i)
    (hn : n ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom)
    (h : (A.val.left ◁ j) ≫ n ≫ (strictSourcePullbackComparison p q i).left =
      m ≫ (strictSourcePullbackComparison p q i).left) :
    L.map j ≫ jointProbe p q A i J n hn = jointProbe p q A i J m hm := by
  apply pullback.hom_ext
  · have hs : j ≫ strictSphereApexProbe p q A i n hn = strictSphereApexProbe p q A i m hm := by
      apply (sliceSimplicialMappingHomEquiv _ _ _).injective
      rw [sliceSimplicialMappingHomEquiv_comp_parameter]
      dsimp only [strictSphereApexProbe]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      apply Over.OverMorphism.ext
      exact (reassoc_of% h) (pullback.fst (normalizedSphereEvaluation q i) p)
    rw [Category.assoc, jointProbe_sphere, jointProbe_sphere, jointFamily_parameter,
      liftFamily_parameter, ← hs, Category.assoc j, uncurry_natural_left]
    rfl
  · have hx : (A.val.left ◁ j) ≫ n ≫ (universalLast p q i).left = m ≫ (universalLast p q i).left := by
      rw [← jointComparison_snd, ← Category.assoc n, ← Category.assoc, h, Category.assoc]
    rw [Category.assoc, jointProbe_triangle, jointProbe_triangle, ← Category.assoc,
      jointLift_parameter, liftFamily_parameter, jointLast_parameter p q A i m hm j n hn hx]

section Mapping

private abbrev jointProduct : KanSlice Z :=
  (kanPostcompose (p ≫ q)).obj (strictSourceProduct p q i)

private def jointArrow : (universalSource p q i).val ⟶ (jointProduct p q i).val :=
  (Over.map (p ≫ q)).map (strictSourcePullbackComparison p q i)

private def jointMapping : sliceEnrichedMapping A.val (universalSource p q i).val ⟶
    sliceEnrichedMapping A.val (jointProduct p q i).val :=
  (sliceSimplicialMappingHomEquiv _ _ _).symm
    (sliceSimplicialMappingHomEquiv _ _ _ (𝟙 _) ≫ jointArrow p q i)

private theorem jointMapping_apply (f : T ⟶ sliceEnrichedMapping A.val (universalSource p q i).val) :
    sliceSimplicialMappingHomEquiv _ _ _ (f ≫ jointMapping p q A i) =
      sliceSimplicialMappingHomEquiv _ _ _ f ≫ jointArrow p q i := by
  rw [sliceSimplicialMappingHomEquiv_comp_parameter, jointMapping, Equiv.apply_symm_apply,
    ← Category.assoc, ← sliceSimplicialMappingHomEquiv_comp_parameter, Category.comp_id]

set_option maxHeartbeats 1000000 in
/-- The actual map on strict enriched mapping spaces is a trivial Kan fibration. -/
theorem jointMapping_trivialKanFibrations : trivialKanFibrations (jointMapping p q A i) := by
  suffices h : (MorphismProperty.monomorphisms SSet.{u}).rlp (jointMapping p q A i) by
    rw [SSet.rlp_monomorphisms] at h
    exact h
  intro U V j hj
  let : Mono j := hj
  constructor
  intro f g sq
  let a := sliceSimplicialMappingHomEquiv _ _ _ f
  let b := sliceSimplicialMappingHomEquiv _ _ _ g
  let c := jointArrow p q i
  have w : CommSq a.left (A.val.left ◁ j) c.left b.left := by
    have h := congrArg (sliceSimplicialMappingHomEquiv _ _ _) sq.w
    rw [jointMapping_apply, sliceSimplicialMappingHomEquiv_comp_parameter] at h
    exact ⟨congrArg Over.Hom.left h⟩
  have hc := strictJointComparison_trivialFibrations p q i
  rw [← cofibrations_rlp] at hc
  let : HasLiftingProperty (A.val.left ◁ j) c.left := hc _ ((cofibration_iff _).mp
    ((SSet.modelCategoryQuillen.cofibration_iff _).mpr (parameter_mono _ j)))
  let d : (sliceSimplicialTensor Z V).obj A.val ⟶ (universalSource p q i).val :=
    Over.homMk w.lift (by rw [← Over.w c, ← Category.assoc, w.fac_right, Over.w])
  refine ⟨⟨⟨(sliceSimplicialMappingHomEquiv _ _ _).symm d, ?_, ?_⟩⟩⟩
  · apply (sliceSimplicialMappingHomEquiv _ _ _).injective
    rw [sliceSimplicialMappingHomEquiv_comp_parameter, Equiv.apply_symm_apply]
    exact Over.OverMorphism.ext w.fac_left
  · apply (sliceSimplicialMappingHomEquiv _ _ _).injective
    rw [jointMapping_apply, Equiv.apply_symm_apply]
    exact Over.OverMorphism.ext w.fac_right

private def jointSourceFamily : largeHom A (universalSource p q i) ⟶
    fatEvaluatedSource (chartArrow J (strictSliceNerveEdge (boundaryChartMap p q))) i :=
  let u := sliceSimplicialMappingHomEquiv A.val (universalSource p q i).val _ (𝟙 _)
  jointProbe p q A i J u.left (Over.w u)

private theorem jointSourceFamily_apply (f : T ⟶ sliceEnrichedMapping A.val (universalSource p q i).val) :
    let v := sliceSimplicialMappingHomEquiv _ _ _ f
    L.map f ≫ jointSourceFamily p q A i J = jointProbe p q A i J v.left (Over.w v) := by
  intro v
  apply jointProbe_descent
  have h := sliceSimplicialMappingHomEquiv_comp_parameter A.val (universalSource p q i).val f (𝟙 _)
  rw [Category.comp_id] at h
  rw [← Category.assoc]
  exact congrArg (· ≫ (strictSourcePullbackComparison p q i).left) (congrArg Over.Hom.left h.symm)

/-- The coherent comparison on the **product** mapping space. -/
private def jointProductFamily : largeHom A (jointProduct p q i) ⟶
    fatEvaluatedSource (chartArrow J (strictSliceNerveEdge (boundaryChartMap p q))) i :=
  L.map (exists_section_of_trivialKanFibrations (jointMapping_trivialKanFibrations p q A i)).choose ≫
    jointSourceFamily p q A i J

set_option maxHeartbeats 1000000 in
/-- The choice of section disappears on every probe, including varying
parameters. This is an equality in the pullback, prior to taking components. -/
theorem jointProductFamily_apply (f : T ⟶ sliceEnrichedMapping A.val (universalSource p q i).val) :
    let v := sliceSimplicialMappingHomEquiv _ _ _ f
    L.map (f ≫ jointMapping p q A i) ≫ jointProductFamily p q A i J =
      jointProbe p q A i J v.left (Over.w v) := by
  intro v
  let s := (exists_section_of_trivialKanFibrations (jointMapping_trivialKanFibrations p q A i)).choose
  have hs : s ≫ jointMapping p q A i = 𝟙 _ :=
    (exists_section_of_trivialKanFibrations (jointMapping_trivialKanFibrations p q A i)).choose_spec
  let g := (f ≫ jointMapping p q A i) ≫ s
  have h : g ≫ jointMapping p q A i = f ≫ jointMapping p q A i := by
    rw [show g = _ from rfl, Category.assoc, hs, Category.comp_id]
  rw [jointProductFamily, ← Category.assoc, ← Functor.map_comp, jointSourceFamily_apply]
  have w := congrArg (sliceSimplicialMappingHomEquiv _ _ _) h
  rw [jointMapping_apply, jointMapping_apply] at w
  have he := jointProbe_descent p q A i J v.left (Over.w v) (𝟙 T)
    (sliceSimplicialMappingHomEquiv _ _ _ g).left (Over.w _) (by
      rw [whiskerLeft_id, Category.id_comp]
      exact congrArg Over.Hom.left w)
  rw [L.map_id, Category.id_comp] at he
  exact he

/-- Forget both legs, retaining their common apex. -/
private def jointApex {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ) :
    fatEvaluatedSource e i ⟶ C :=
  pullback.fst _ _ ≫ fatOvercategoryProjection _

/-- The projection computed on the triangle gives the very same apex. -/
theorem jointApex_eq_triangle {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ) :
    jointApex e i = pullback.snd (fatSphereEvaluation i) (fatEdgeTarget e) ≫
      fatOvercategoryProjection (edgeSimplex e) := by
  have h := congrArg (· ≫ fatOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))
    (pullback.condition (f := fatSphereEvaluation i) (g := fatEdgeTarget e))
  rw [fatOvercategoryProjection_homEquiv, fatOvercategoryProjection_homEquiv,
    fatSphereEvaluation, fatEdgeTarget, fatRestrict_probe, fatRestrict_probe,
    fatJoin.inl_map_assoc, fatJoin.inl_map_assoc, Category.id_comp, Category.id_comp] at h
  rw [jointApex, fatOvercategoryProjection_homEquiv, fatOvercategoryProjection_homEquiv]
  exact h

/-- The comparison is over the prescribed constant apex even on higher simplices. -/
theorem jointProductFamily_apex :
    jointProductFamily p q A i J ≫
      jointApex (chartArrow J (strictSliceNerveEdge (boundaryChartMap p q))) i =
        SSet.const (chartObject J A) := by
  rw [jointProductFamily, Category.assoc, jointSourceFamily, jointApex, ← Category.assoc _
    (pullback.fst _ _), jointProbe_sphere, jointFamily_apex, SSet.comp_const]

/-- The actual map into the fiber, before passage to components. -/
private def jointFixedComparison : largeHom A (jointProduct p q i) ⟶
    pullback (jointApex (chartArrow J (strictSliceNerveEdge (boundaryChartMap p q))) i)
      (pointClass (chartObject J A)) :=
  pullback.lift (jointProductFamily p q A i J) (stdSimplex.isTerminalObj₀.from _)
    (by rw [jointProductFamily_apex, pointClass, SSet.comp_const])

/-- The point of the product mapping space given by the actual strict comparison. -/
private def jointIdentityPoint : (Δ[0] : SSet.{u+1}) ⟶
    largeHom (universalSource p q i) (jointProduct p q i) :=
  pointRelabel ≫ L.map ((sliceSimplicialMappingHomEquiv _ _ (Δ[0] : SSet.{u})).symm
    (Over.homMk (fst _ _ ≫ (jointArrow p q i).left) (by rw [Category.assoc, Over.w]; rfl)))

set_option maxHeartbeats 1200000 in
private theorem jointIdentityPoint_apply :
    let A := universalSource p q i
    jointIdentityPoint p q i ≫ jointFixedComparison p q A i J ≫ pullback.fst _ _ =
      pointRelabel ≫ jointProbe p q A i J (fst _ (Δ[0] : SSet.{u})) rfl := by
  intro A
  let f := (sliceSimplicialMappingHomEquiv A.val A.val (Δ[0] : SSet.{u})).symm
    (Over.homMk (fst _ _) rfl)
  have h : jointIdentityPoint p q i = pointRelabel ≫ L.map (f ≫ jointMapping p q A i) := by
    unfold jointIdentityPoint
    congr 2
    apply (sliceSimplicialMappingHomEquiv _ _ _).injective
    rw [jointMapping_apply, Equiv.apply_symm_apply]
    dsimp only [f]
    rw [Equiv.apply_symm_apply]
    exact Over.OverMorphism.ext rfl
  rw [h, jointFixedComparison, pullback.lift_fst, Category.assoc, jointProductFamily_apply]
  dsimp only [f, A]
  rw [Equiv.apply_symm_apply]
  rfl

set_option maxHeartbeats 1500000 in
/-- Evaluating the fixed-apex comparison on the strict comparison recovers
both initial faces of the retained cylinder, including the whole triangle. -/
theorem jointFixedComparison_identity
    (a : (boundarySlice (chartArrow J (strictSliceNerveEdge (boundaryChartMap p q)))) _⦋0⦌)
    (ha : strictHemisphereLastPoint p q i J a) :
    let A := universalSource p q i
    let e := chartArrow J (strictSliceNerveEdge (boundaryChartMap p q))
    let v := jointIdentityPoint p q i ≫ jointFixedComparison p q A i J ≫ pullback.fst _ _
    let family := strictSphereEnriched p q A i (fst _ (Δ[0] : SSet.{u})) rfl
    (fatOvercategoryHomEquiv _ _ (v ≫ pullback.fst _ _)).val =
      coherentFamilyCone (A := A) (C := midBoundaryObj q) J
        ((pointRelabel ▷ Sphere.{u+1} i) ≫ liftEnrichedFamily (equatorUniverseIso (i+1)) family) ∧
    (fatOvercategoryHomEquiv _ _ (v ≫ pullback.snd _ _)).val =
      fatLastTriangle ≫ nativeLastTriangle e a := by
  intro A e v family
  dsimp only [v]
  rw [jointIdentityPoint_apply]
  constructor
  · rw [Category.assoc, jointProbe, Category.assoc, fatSourcePair, pullback.lift_fst,
      coherentHemisphereSource, pullback.lift_fst, jointFamily_parameter,
      coherentFamilyClassifier, Equiv.apply_symm_apply]
  · rw [Category.assoc, jointProbe_triangle, ← Category.assoc, jointLift_parameter,
      fatRestrict_probe, coherentLiftClassifier, Equiv.apply_symm_apply,
      (fatBoundaryBaseMap_identity_triangle e a).2]
    exact ha.symm

end Mapping

end

end HigherToposTheory.RelativeHomotopyBoundary

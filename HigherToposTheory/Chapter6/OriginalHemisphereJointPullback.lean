module

import all HigherToposTheory.Chapter6.OriginalHemisphereJointFiber

/-!
# Joint pullback comparison at a fixed apex

HTT Remark 6.5.1.5, printed p. 660. The two restrictions agree over the
mapping space into the middle object, before taking components.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false
open BifibrantSliceMappingComparison BifibrantSliceNerve KanSliceBaseChange SplitUniverseQuillen MonoidalClosed

section Strict

variable {X Y Z T : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
  (A : KanSlice Z) (i : ℕ)

private def jointEval : (strictCotensor q (Sphere i)).val ⟶ (midBoundaryObj q).val :=
  Over.homMk (normalizedSphereEvaluation q i) (by
    change (_ ≫ pointCotensorNatIso.hom.app Y) ≫ q = cotensorBase q (Sphere i)
    let b := SSet.const (boundaryLastVertex (i+1)) (X := Δ[0])
    have hn := pointCotensorNatIso.hom.naturality q
    rw [Functor.id_map] at hn
    rw [Category.assoc, ← hn]
    change (pullback.fst _ _ ≫ (pre b).app Y) ≫ _ = _
    rw [Category.assoc, ← (pre b).naturality_assoc, pullback.condition_assoc,
      ← Category.assoc (constantFamily _ _),
      show constantFamily (Sphere i) Z ≫ (pre b).app Z = 𝟙 _ from
        constantFamily_pointEvaluation b Z, Category.id_comp])

private def jointUpper : (jointProduct p q i).val ⟶ (strictCotensor q (Sphere i)).val :=
  Over.homMk (pullback.fst (normalizedSphereEvaluation q i) p) (by
    rw [← Over.w (jointEval q i)]
    change _ ≫ normalizedSphereEvaluation q i ≫ q = _
    rw [pullback.condition_assoc]; rfl)

private def jointLower : (jointProduct p q i).val ⟶ (preBoundaryObj p q).val :=
  Over.homMk (pullback.snd (normalizedSphereEvaluation q i) p) rfl

private theorem jointPost {U V : Over Z} (r : U ⟶ V) (f : T ⟶ sliceEnrichedMapping A.val U) :
    sliceSimplicialMappingHomEquiv _ _ _ (f ≫ strictEnrichedPostcompose A.val r) =
      sliceSimplicialMappingHomEquiv _ _ _ f ≫ r := by
  let m := sliceSimplicialMappingHomEquiv _ _ _ f
  have h : f = (sliceSimplicialMappingHomEquiv _ _ _).symm m :=
    ((sliceSimplicialMappingHomEquiv _ _ _).symm_apply_apply f).symm
  rw [h, Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, strictEnrichedPostcompose_app,
    sliceSimplicialMappingHomEquiv_symm_app, sliceSimplicialMappingHomEquiv_symm_app,
    Over.comp_left, Category.assoc]

private theorem jointPost_ext {U : Over Z} {f g : T ⟶ sliceEnrichedMapping A.val U}
    (h : (sliceSimplicialMappingHomEquiv _ _ _ f).left =
      (sliceSimplicialMappingHomEquiv _ _ _ g).left) : f = g :=
  (sliceSimplicialMappingHomEquiv _ _ _).injective (Over.OverMorphism.ext h)

/-- The strict product gives a pullback also on the large enriched mapping spaces. -/
theorem jointStrict_isPullback :
    IsPullback (L.map (strictEnrichedPostcompose A.val (jointUpper p q i)))
      (L.map (strictEnrichedPostcompose A.val (jointLower p q i)))
      (L.map (strictEnrichedPostcompose A.val (jointEval q i)))
      (L.map (strictEnrichedPostcompose A.val (boundaryChartMap p q))) := by
  apply IsPullback.map
  apply IsPullback.mk'
  · apply jointPost_ext A
    rw [jointPost, jointPost, Over.comp_left, Over.comp_left]
    have h (U V : Over Z) (r : U ⟶ V) :
        sliceSimplicialMappingHomEquiv _ _ _ (strictEnrichedPostcompose A.val r) =
          sliceSimplicialMappingHomEquiv _ _ _ (𝟙 _) ≫ r := by
      simpa only [Category.id_comp] using jointPost A r (𝟙 _)
    rw [h, h, Over.comp_left, Over.comp_left, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) pullback.condition
  · intro T f g hu hl
    apply jointPost_ext A
    apply pullback.hom_ext
    · simpa only [jointPost, Over.comp_left] using! congrArg
        (fun x => (sliceSimplicialMappingHomEquiv _ _ _ x).left) hu
    · simpa only [jointPost, Over.comp_left] using! congrArg
        (fun x => (sliceSimplicialMappingHomEquiv _ _ _ x).left) hl
  · intro T f g h
    let u := sliceSimplicialMappingHomEquiv _ _ _ f
    let l := sliceSimplicialMappingHomEquiv _ _ _ g
    have hw : u.left ≫ normalizedSphereEvaluation q i = l.left ≫ p := by
      simpa only [jointPost, Over.comp_left] using! congrArg
        (fun x => (sliceSimplicialMappingHomEquiv _ _ _ x).left) h
    let m : (sliceSimplicialTensor Z T).obj A.val ⟶ (jointProduct p q i).val :=
      Over.homMk (pullback.lift _ _ hw) (by
        change _ ≫ pullback.snd _ _ ≫ _ = _
        rw [pullback.lift_snd_assoc]; exact Over.w l)
    refine ⟨(sliceSimplicialMappingHomEquiv _ _ _).symm m, ?_, ?_⟩
    · apply jointPost_ext A
      rw [jointPost, Equiv.apply_symm_apply, Over.comp_left]
      exact pullback.lift_fst _ _ hw
    · apply jointPost_ext A
      rw [jointPost, Equiv.apply_symm_apply, Over.comp_left]
      exact pullback.lift_snd _ _ hw

end Strict

section Fat

variable {D : SSet.{u}} {x y : D _⦋0⦌} (e : Edge x y) (i : ℕ) (a : D _⦋0⦌)

private abbrev jointTarget :=
  fatOvercategoryFiberRestrictTo (edgeSimplex e) (stdSimplex.δ (0 : Fin 2))
    (SSet.const y) (edgeSimplex_target e) (pointClass a)

private theorem jointFiber_ext {T K : SSet.{u}} {d : K ⟶ D}
    {f g : T ⟶ fatOvercategoryFiber d (pointClass a)}
    (h : f ≫ pullback.fst _ _ = g ≫ pullback.fst _ _) : f = g :=
  pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Forming the evaluated pair and then fixing the apex gives the
pullback over the actual common target leg. -/
theorem jointFiber_isPullback :
    IsPullback (jointFiberSphere e i a) (jointFiberTriangle e i a)
      (constantFatOverFiberRestrict (sphereLast i) a y) (jointTarget e a) := by
  apply IsPullback.mk'
  · apply jointFiber_ext a
    dsimp only [jointFiberSphere, jointFiberTriangle, jointTarget, constantFatOverFiberRestrict,
      fatOvercategoryFiberRestrictTo, kanPullbackMapOver]
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    exact congrArg (_ ≫ ·) (pullback.condition (f := fatSphereEvaluation i) (g := fatEdgeTarget e))
  · intro T f g hu hl
    apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    apply pullback.hom_ext
    · simpa only [jointFiberSphere, kanPullbackMapOver, Category.assoc, pullback.lift_fst]
        using congrArg (· ≫ pullback.fst _ _) hu
    · simpa only [jointFiberTriangle, kanPullbackMapOver, Category.assoc, pullback.lift_fst]
        using congrArg (· ≫ pullback.fst _ _) hl
  · intro T f g h
    have hw : (f ≫ pullback.fst _ _) ≫ fatSphereEvaluation i =
        (g ≫ pullback.fst _ _) ≫ fatEdgeTarget e := by
      simpa only [constantFatOverFiberRestrict, jointTarget, fatOvercategoryFiberRestrictTo,
        kanPullbackMapOver, Category.assoc, pullback.lift_fst] using!
          congrArg (· ≫ pullback.fst _ _) h
    let l := pullback.lift _ _ hw
    have hl : l ≫ jointApex e i = (f ≫ pullback.snd _ _) ≫ pointClass a := by
      unfold l
      rw [jointApex, pullback.lift_fst_assoc, Category.assoc,
        pullback.condition, Category.assoc]
    refine ⟨pullback.lift _ _ hl, ?_, ?_⟩
    · apply jointFiber_ext a
      simp only [jointFiberSphere, kanPullbackMapOver, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, l]
    · apply jointFiber_ext a
      simp only [jointFiberTriangle, kanPullbackMapOver, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, pullback.lift_snd, l]

end Fat

section Triangle

variable {Z : SSet.{u}} {D : SSet.{u+1}} (J : nerve Z ⟶ D) (A B : KanSlice Z)

private theorem jointPoint_eq :
    fixedPointFamily J A B ≫ pullback.fst _ _ =
      coherentFamilyClassifier (V := C Z) (A := A) (C := B) J
        (fst _ (Δ[0] : SSet.{u+1})) := by
  let g := coherentFamilyClassifier (V := C Z) (A := A) (C := B) J
    (fst _ (Δ[0] : SSet.{u+1}))
  let f : largeHom A B ⟶ fatOvercategoryFiber (SSet.const (chartVertex J B) : (Δ[0] : SSet.{u+1}) ⟶ D)
      (SSet.const (chartVertex J A)) :=
    pullback.lift g (stdSimplex.isTerminalObj₀.from _) (by
      unfold g
      rw [jointFamily_apex, SSet.comp_const])
  suffices f = fixedPointFamily J A B by rw [← this]; exact pullback.lift_fst _ _ _
  apply (cancel_mono (constantFatOverFiberIso _ _).hom).mp
  apply uncurry_injective
  rw [fixedCylinder_uncurry J A B _ (fst _ _)]
  · rw [fixedPointFamily, Category.assoc, Iso.inv_hom_id, Category.comp_id, uncurry_curry]
    simp
  · unfold f g
    rw [pullback.lift_fst, coherentFamilyClassifier, Equiv.apply_symm_apply]
    dsimp only [coherentFamilyCone]
    rw [fatJoin.cylinder_desc]

variable {B B' : KanSlice Z} (e : CoherentNerveEdge (C := C Z) B B')

private def jointTriangleFamily : largeHom A B ⟶
    fatOvercategoryFiber (edgeSimplex (chartArrow J e)) (pointClass (chartVertex J A)) :=
  pullback.lift (coherentLiftClassifier (A := A) J e (fst _ (Δ[0] : SSet.{u+1})) ≫
    fatRestrict edgeParameter (show edgeParameter ≫ cylinderDiagram (chartArrow J e) _ =
      edgeSimplex (chartArrow J e) by
        rw [cylinderDiagram, edgeParameter, lift_snd_assoc, Category.id_comp]))
    (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, fatRestrict, fatOvercategoryChange_projection, Category.comp_id,
        fatOvercategoryProjection_homEquiv, coherentLiftClassifier, Equiv.apply_symm_apply,
        pointClass, SSet.comp_const]
      dsimp only [ArrowExtensionPrism.extension]
      rw [fatJoin.inl_desc])

private theorem jointTriangle_first :
    jointTriangleFamily J A e ≫ fixedTriangleFirst _ _ = fixedPointFamily J A B := by
  simpa only [Category.id_comp] using fixedTriangle_probe J A B e (jointTriangleFamily J A e) (𝟙 _)
    (by rw [jointTriangleFamily, pullback.lift_fst, Category.comp_id])

/-- The third comparison map is the chart mapping family at the target,
not a new choice of path between the two restricted legs. -/
theorem jointTriangle_target (r : B.val ⟶ B'.val) :
    jointTriangleFamily J A (strictSliceNerveEdge r) ≫ jointTarget _ _ =
      L.map (strictEnrichedPostcompose A.val r) ≫ fixedPointFamily J A B' := by
  apply jointFiber_ext
  let e := strictSliceNerveEdge r
  have h : stdSimplex.δ (0 : Fin 2) ≫ edgeParameter = SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, edgeParameter, lift_snd, Category.comp_id, SSet.ι₁_snd]
      exact stdSimplex.δ_zero_eq_const
  rw [Category.assoc, jointTarget, fatOvercategoryFiberRestrictTo, kanPullbackMapOver,
    pullback.lift_fst, jointTriangleFamily, pullback.lift_fst_assoc, Category.assoc,
    fatRestrict_comp _ _ (edgeSimplex_target _) _,
    fatRestrict_congr h _ (show SSet.ι₁ ≫ cylinderDiagram (chartArrow J e) _ =
      SSet.const (chartVertex J B') by
        rw [cylinderDiagram, SSet.ι₁_snd_assoc, ← stdSimplex.δ_zero_eq_const]
        exact edgeSimplex_target _),
    Category.assoc, jointPoint_eq, jointFamily_parameter, whiskerRight_fst,
    liftEnrichedPostcompose (A := A) (U := B) (V := B')]
  exact coherentLiftClassifier_top J e _

end Triangle

section Cube

variable {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
  (A : KanSlice Z) (i : ℕ) {D : SSet.{u+1}} (J : nerve Z ⟶ D)

private theorem jointRelabel_iso {K M : SSet.{u}} (d : K ≅ M) {C : SSet.{u}} (a y : C _⦋0⦌) :
    IsIso (constantFatOverFiberRestrict d.hom a y) := by
  have hi (N : SSet.{u}) : IsIso ((pre d.hom).app N) := by
    refine ⟨(pre d.inv).app N, ?_, ?_⟩
    · rw [← pre_comp_app, d.inv_hom_id, pre_id]; rfl
    · rw [← pre_comp_app, d.hom_inv_id, pre_id]; rfl
  exact IsIso.of_isIso_fac_right (constantFatOverFiberIso_restrict d.hom a y)

private def jointSphereFamily : largeHom A (strictCotensor q (Sphere i)) ⟶
    fatOvercategoryFiber (SSet.const (chartVertex J (midBoundaryObj q)) : Sphere i ⟶ D)
      (pointClass (chartVertex J A)) :=
  letI := jointRelabel_iso (equatorUniverseIso (i+1)) (chartVertex J A) (chartVertex J (midBoundaryObj q))
  strictCotensorProbeFatFamily q (Sphere i) A J ≫
    inv (constantFatOverFiberRestrict (equatorUniverseIso (i+1)).hom _ _)

/-- The sphere coordinate before changing universes. -/
theorem jointComparison_sphere :
    jointFixedComparison p q A i J ≫ jointFiberSphere _ _ _ =
      L.map (strictEnrichedPostcompose A.val (jointUpper p q i)) ≫ jointSphereFamily q A i J := by
  have h := (jointFixedComparison_projections p q A i J (𝟙 _)).1
  have he : jointStrictSphere p q A i (𝟙 _) = strictEnrichedPostcompose A.val (jointUpper p q i) := by
    apply jointPost_ext A
    have h' := jointPost A (jointUpper p q i) (𝟙 _)
    rw [Category.id_comp] at h'
    rw [h', jointStrictSphere, Equiv.apply_symm_apply]; rfl
  rw [he, L.map_id, Category.id_comp] at h
  have := jointRelabel_iso (equatorUniverseIso (i+1)) (chartVertex J A) (chartVertex J (midBoundaryObj q))
  rw [jointSphereFamily, ← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- The entire triangle, rather than just its first edge, factors
through postcomposition with the first projection. -/
theorem jointComparison_triangle :
    jointFixedComparison p q A i J ≫ jointFiberTriangle _ _ _ =
      L.map (strictEnrichedPostcompose A.val (jointLower p q i)) ≫
        jointTriangleFamily J A (strictSliceNerveEdge (boundaryChartMap p q)) := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations (jointMapping_trivialKanFibrations p q A i)
  have he : jointStrictFirst p q A i (s ≫ jointMapping p q A i) =
      strictEnrichedPostcompose A.val (jointLower p q i) := by
    apply jointPost_ext A
    have h' := jointPost A (jointLower p q i) (𝟙 _)
    rw [Category.id_comp] at h'
    rw [h', hs, jointStrictFirst, Equiv.apply_symm_apply]; rfl
  have h := jointProductFamily_apply p q A i J s
  rw [hs, L.map_id, Category.id_comp] at h
  apply jointFiber_ext
  dsimp only [jointFiberTriangle, jointFixedComparison, kanPullbackMapOver, jointTriangleFamily]
  rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, h, jointProbe_triangle,
    jointStrictFirst_lift, he, Category.assoc, pullback.lift_fst, ← Category.assoc (L.map _),
    jointLift_parameter, whiskerRight_fst]

/-- Use the identity first arrow to test the whole sphere mapping space.
The first projection of its pullback is an isomorphism, so the compatibility
on strict pairs determines evaluation even on spheres not lifting along `p`. -/
theorem jointSphere_target :
    jointSphereFamily q A i J ≫ constantFatOverFiberRestrict (sphereLast i) _ _ =
      L.map (strictEnrichedPostcompose A.val (jointEval q i)) ≫ fixedPointFamily J A (midBoundaryObj q) := by
  have hi : IsIso (strictEnrichedPostcompose A.val (boundaryChartMap (𝟙 Y) q)) := by
    have h : strictEnrichedPostcompose A.val (boundaryChartMap (𝟙 Y) q) =
        𝟙 (sliceEnrichedMapping A.val (midBoundaryObj q).val) := by
      apply jointPost_ext A
      have h' := jointPost A (boundaryChartMap (𝟙 Y) q) (𝟙 _)
      rw [Category.id_comp] at h'
      rw [h', Over.comp_left]
      exact Category.comp_id _
    exact h.symm ▸ (inferInstanceAs (IsIso (𝟙 (sliceEnrichedMapping A.val (midBoundaryObj q).val))))
  have s := jointStrict_isPullback (𝟙 Y) q A i
  have := s.isIso_fst_of_isIso
  apply (cancel_epi (L.map (strictEnrichedPostcompose A.val (jointUpper (𝟙 Y) q i)))).mp
  rw [← Category.assoc, ← jointComparison_sphere, Category.assoc,
    (jointFiber_isPullback _ _ _).w, ← Category.assoc, jointComparison_triangle,
    Category.assoc, jointTriangle_target, s.w_assoc]

end Cube

section Equivalence

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private theorem jointPost_fibration {Z : SSet.{u}} (A : KanSlice Z) {U V : Over Z}
    (r : U ⟶ V) [Fibration r.left] : Fibration (strictEnrichedPostcompose A.val r) := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro T T' j hj
  constructor
  intro f g sq
  let a := sliceSimplicialMappingHomEquiv _ _ _ f
  let b := sliceSimplicialMappingHomEquiv _ _ _ g
  have w : CommSq a.left (A.val.left ◁ j) r.left b.left := by
    have h := congrArg (sliceSimplicialMappingHomEquiv _ _ _) sq.w
    rw [jointPost, sliceSimplicialMappingHomEquiv_comp_parameter] at h
    exact ⟨congrArg Over.Hom.left h⟩
  let : HasLiftingProperty (A.val.left ◁ j) r.left :=
    ((ihom.adjunction A.val.left).hasLiftingProperty_iff j r.left).mpr
      (by have h := mem_fibrations ((ihom A.val.left).map r.left)
          rw [← trivialCofibrations_rlp] at h
          exact h _ hj)
  let d : (sliceSimplicialTensor Z T').obj A.val ⟶ U :=
    Over.homMk w.lift (by rw [← Over.w r, ← Category.assoc, w.fac_right, Over.w])
  refine ⟨⟨⟨(sliceSimplicialMappingHomEquiv _ _ _).symm d, ?_, ?_⟩⟩⟩
  · apply jointPost_ext A
    rw [sliceSimplicialMappingHomEquiv_comp_parameter, Equiv.apply_symm_apply]
    exact w.fac_left
  · apply jointPost_ext A
    rw [jointPost, Equiv.apply_symm_apply]
    exact w.fac_right

private theorem jointRestriction_fibration {D : SSet.{u}} [D.Quasicategory]
    (i : ℕ) (a y : D _⦋0⦌) : Fibration (constantFatOverFiberRestrict (sphereLast i) a y) := by
  have : Mono (sphereLast.{u} i) := ⟨fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have := cylinderMappingFiber_kanComplex a y
  have h := constantFatOverFiberIso_restrict (sphereLast i) a y
  rw [← Iso.eq_comp_inv] at h
  rw [h]
  infer_instance

private theorem jointKan {Z : SSet.{u}} (A B : KanSlice Z) :
    (L.obj (sliceEnrichedMapping A.val B.val)).KanComplex := by
  have := kanSliceMappingKan Z A B
  exact kanComplex_ulift (A ⟶[SSet.{u}] B)

private theorem jointPullback_iso {A B S P A' B' S' P' : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [S.KanComplex]
    [A'.KanComplex] [B'.KanComplex] [S'.KanComplex]
    {p : B ⟶ S} [Fibration p] {t : A ⟶ S}
    {p' : B' ⟶ S'} [Fibration p'] {t' : A' ⟶ S'}
    {l : P ⟶ B} {r : P ⟶ A} (h : IsPullback l r p t)
    {l' : P' ⟶ B'} {r' : P' ⟶ A'} (h' : IsPullback l' r' p' t')
    (a : A ⟶ A') (b : B ⟶ B') (z : S ⟶ S') (f : P ⟶ P')
    (ha : a ≫ t' = t ≫ z) (hb : b ≫ p' = p ≫ z)
    (hl : f ≫ l' = l ≫ b) (hr : f ≫ r' = r ≫ a)
    (hA : IsIso (toKanHomotopyCategory.map a))
    (hB : IsIso (toKanHomotopyCategory.map b))
    (hS : IsIso (toKanHomotopyCategory.map z)) : IsIso (toKanHomotopyCategory.map f) := by
  let m := pullback.map p t p' t' b a z hb.symm ha.symm
  have hm : HasSimplicialHomotopyInverse m := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    a b z ha hb ((isIso_toKanHomotopyCategory_map_iff_of_kan _).mp hA)
      ((isIso_toKanHomotopyCategory_map_iff_of_kan _).mp hB)
      ((isIso_toKanHomotopyCategory_map_iff_of_kan _).mp hS)
  have hi : IsIso (toKanHomotopyCategory.map m) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mp
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hm)
  have hf : f ≫ h'.isoPullback.hom = h.isoPullback.hom ≫ m := by
    apply pullback.hom_ext
    · simp only [Category.assoc, m, pullback.map, pullback.lift_fst,
        IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_fst_assoc, hl]
    · simp only [Category.assoc, m, pullback.map, pullback.lift_snd,
        IsPullback.isoPullback_hom_snd, IsPullback.isoPullback_hom_snd_assoc, hr]
  rw [← Iso.eq_comp_inv] at hf
  rw [hf, Functor.map_comp, Functor.map_comp]
  infer_instance

variable {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
  (A : KanSlice Z) (i : ℕ) {D : SSet.{u+1}} [D.Quasicategory] (J : nerve Z ⟶ D)

private theorem jointTriangle_isIso (hJ : categoricalEquivalences J) :
    IsIso (toKanHomotopyCategory.map
      (jointTriangleFamily J A (strictSliceNerveEdge (boundaryChartMap p q)))) := by
  let e := jointChartEdge p q J
  let a := chartVertex J A
  have := kanComplex_fatOvercategoryFiber (edgeSimplex e) (pointClass a)
  have := kanComplex_fatOvercategoryFiber (SSet.const (chartVertex J (preBoundaryObj p q)) :
    (Δ[0] : SSet.{u+1}) ⟶ D) (pointClass a)
  have := Chapter5.ArrowLimits.isIso_toKanHomotopyCategory_of_trivialKan _
    (fixedTriangleFirst_trivial e a)
  have := fixedPointFamily_isIso J A (preBoundaryObj p q) hJ
  have h := congrArg toKanHomotopyCategory.map
    (jointTriangle_first J A (strictSliceNerveEdge (boundaryChartMap p q)))
  rw [Functor.map_comp] at h
  exact IsIso.of_isIso_fac_right h

set_option maxHeartbeats 1400000 in
/-- On the entire mapping space from any strict apex the coherent evaluated
pair is an equivalence, with the two projections identified above. -/
theorem jointFixedComparison_isIso (hJ : categoricalEquivalences J) :
    IsIso (toKanHomotopyCategory.map (jointFixedComparison p q A i J)) := by
  let e := jointChartEdge p q J
  let a := chartVertex J A
  let y := chartVertex J (midBoundaryObj q)
  have := jointKan A (strictCotensor q (Sphere i))
  have := jointKan A (preBoundaryObj p q)
  have := jointKan A (midBoundaryObj q)
  have := kanComplex_fatOvercategoryFiber (edgeSimplex e) (pointClass a)
  have := kanComplex_fatOvercategoryFiber (SSet.const y : Sphere i ⟶ D) (pointClass a)
  have := kanComplex_fatOvercategoryFiber (SSet.const y : (Δ[0] : SSet.{u+1}) ⟶ D) (pointClass a)
  have : Fibration (jointEval q i).left := by
    have : Fibration (sphereLastEvaluation q i) := fibration_relativeEvaluation q _
    change Fibration (sphereLastEvaluation q i ≫ pointCotensorNatIso.hom.app Y)
    infer_instance
  have := jointPost_fibration A (jointEval q i)
  have : Fibration (L.map (strictEnrichedPostcompose A.val (jointEval q i))) := fibration_ulift _
  have := jointRestriction_fibration i a y
  have hs : IsIso (toKanHomotopyCategory.map (jointSphereFamily q A i J)) := by
    have := jointRelabel_iso (equatorUniverseIso (i+1)) a y
    have := fixedSphereFamily_isIso q A i J hJ
    rw [jointSphereFamily, Functor.map_comp]
    infer_instance
  exact jointPullback_iso (jointStrict_isPullback p q A i) (jointFiber_isPullback e i a)
    _ _ _ _ (jointTriangle_target J A (boundaryChartMap p q)) (jointSphere_target q A i J)
    (jointComparison_sphere p q A i J) (jointComparison_triangle p q A i J)
    (jointTriangle_isIso p q A J hJ) hs (fixedPointFamily_isIso J A _ hJ)

private theorem jointFiber_kan {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : Edge x y) (i : ℕ) (a : C _⦋0⦌) : (pullback (jointApex e i) (pointClass a)).KanComplex := by
  have := kanComplex_fatOvercategoryFiber (edgeSimplex e) (pointClass a)
  have := jointRestriction_fibration i a y
  have : Fibration (jointFiberTriangle e i a) := (fibration_iff _).mpr
    ((fibrations _).of_isPullback (jointFiber_isPullback e i a) (mem_fibrations _))
  exact isFibrant_of_fibration (jointFiberTriangle e i a)

/-- The comparison admits an actual simplicial homotopy inverse. -/
theorem jointFixedComparison_homotopyInverse (hJ : categoricalEquivalences J) :
    HasSimplicialHomotopyInverse (jointFixedComparison p q A i J) := by
  have : (largeHom A (jointProduct p q i)).KanComplex := jointKan A _
  have := jointFiber_kan (jointChartEdge p q J) i (chartVertex J A)
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).mp (jointFixedComparison_isIso p q A i J hJ)

end Equivalence

end
end HigherToposTheory.RelativeHomotopyBoundary

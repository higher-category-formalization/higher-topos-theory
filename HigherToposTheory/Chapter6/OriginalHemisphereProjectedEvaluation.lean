module

import all HigherToposTheory.Chapter6.OriginalHemisphereMarkedProductPrism

/-!
# Projected evaluations for the original hemisphere restriction

The evaluations of the two supplied cones are read from their whole-cone
comparisons. The source and target marks are tested at the same identity
in the iterated slice of the original composing simplex.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

set_option backward.isDefEq.respectTransparency false

section WholeCone

open KanSliceBaseChange

private abbrev wholeConeInterval := SSet.coherentIso.{u+1}

private theorem wholeConeLastVertex_endpoint
    {D : SSet.{u+1}} {b : D _⦋0⦌} {n : ℕ}
    (H : fatJoin wholeConeInterval (sphereShape n) ⟶ D)
    (hb : fatJoinInr wholeConeInterval (sphereShape n) ≫ H = SSet.const b)
    (v : wholeConeInterval _⦋0⦌) {a : D _⦋0⦌} (e : Edge a b)
    (he : fatSphereFamilyAtLast n v ≫ H = SSet.yonedaEquiv.symm e.edge) :
    let R := fatJoin.map (𝟙 wholeConeInterval) (liftedSphereLastVertex n) ≫ H
    let hR : fatJoinInr wholeConeInterval (Δ[0] : SSet.{u+1}) ≫ R = pointClass b := by
      dsimp only [R]
      rw [fatJoin.inr_map_assoc, hb, SSet.comp_const]
    let m := (fatOvercategoryHomEquiv (pointClass b) wholeConeInterval).symm ⟨R, hR⟩
    pointClass v ≫ m =
      pointClass (overcategoryVertex e) ≫ fatOvercategoryComparison (pointClass b) := by
  dsimp only
  apply (fatOvercategoryHomEquiv (pointClass b) (Δ[0] : SSet.{u+1})).injective
  apply Subtype.ext
  rw [fatOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply,
    fatOvercategoryHomEquiv_comparison]
  have hv : (simplicialOvercategoryHomEquiv (pointClass b) (Δ[0] : SSet.{u+1})
      (pointClass (overcategoryVertex e))).val =
      (simplicialOvercategoryVertexEquiv (pointClass b) (overcategoryVertex e)).val := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero]
  rw [hv]
  apply fatPointCylinder_detects
  change _ ≫ fatJoin.map (pointClass v) (𝟙 (Δ[0] : SSet.{u+1})) ≫
    fatJoin.map (𝟙 wholeConeInterval) (liftedSphereLastVertex n) ≫ H = _
  rw [← fatSphereFamilyAtLast_restrict_assoc]
  exact he.trans (fatPointCylinder_comparison e).symm

set_option maxHeartbeats 600000 in
/-- Read the last vertex from this whole-cone interval, with the orientation
from the strict evaluation to the supplied evaluation. -/
def StrictSphereConeComparison.evaluationIso
    {X Y : SSet.{u}} {p : X ⟶ Y} [Fibration p]
    {D : SSet.{u+1}} [D.Quasicategory] {J : nerve Y ⟶ D}
    {b : D _⦋0⦌} {n : ℕ} {τ : SphereTruncation b n}
    (H : StrictSphereConeComparison p J τ)
    (hb : b = chartVertex J (fibrationObject p)) :
    HomotopyCategory.mk (overcategoryVertex (((strictSliceEdge (strictCotensorEvaluation p
      (SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ Equator.{u} n))).map J).ofEq rfl hb.symm)) ≅
      HomotopyCategory.mk (overcategoryVertex τ.evaluation) := by
  let e := ((strictSliceEdge (strictCotensorEvaluation p
    (SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ Equator.{u} n))).map J).ofEq rfl hb.symm
  let R := fatJoin.map (𝟙 wholeConeInterval) (liftedSphereLastVertex n) ≫ H.map
  have hR : fatJoinInr wholeConeInterval (Δ[0] : SSet.{u+1}) ≫ R =
      pointClass b := by
    dsimp only [R]
    rw [fatJoin.inr_map_assoc, H.base, SSet.comp_const]
  let m := (fatOvercategoryHomEquiv _ wholeConeInterval).symm ⟨R, hR⟩
  have h₀ := congrArg SSet.yonedaEquiv
    (wholeConeLastVertex_endpoint H.map H.base SSet.coherentIso.x₀ τ.evaluation H.suppliedEvaluation)
  have h₁ := congrArg SSet.yonedaEquiv
    (wholeConeLastVertex_endpoint H.map H.base SSet.coherentIso.x₁ e H.strictEvaluation)
  simp only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h₀ h₁
  let F := fatOvercategoryComparison (pointClass b)
  let G := mapHomotopyCategory F
  let : G.IsEquivalence := (isCategoricalEquivalence_fatOvercategoryComparison _).isEquivalence_mapHomotopyCategory
  let : IsIso (HomotopyCategory.homMk SSet.coherentIso.hom.{u+1}) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨SSet.coherentIso.invStructHom⟩
  let iso := (mapHomotopyCategory m).mapIso (asIso (HomotopyCategory.homMk SSet.coherentIso.hom))
  apply G.preimageIso
  change HomotopyCategory.mk (F.app _ (overcategoryVertex e)) ≅
    HomotopyCategory.mk (F.app _ (overcategoryVertex τ.evaluation))
  rw [← h₁, ← h₀]
  exact iso.symm

end WholeCone

section ProjectedClasses

variable {D E : SSet.{u}} [D.Quasicategory] (Q : D ⟶ E)

/-- Read an arrow at a point of a representable, then project that very arrow. -/
def projectedPointClass {a b : D _⦋0⦌}
    (w : Over.mk (pointClass a) ⟶ pointRepresentable b) :
    HomotopyCategory.mk (Q.app _ a) ⟶ HomotopyCategory.mk (Q.app _ b) :=
  HomotopyCategory.homMk ((readPoint w).map Q)

private abbrev projectedRepresentedClass {a b : D _⦋0⦌}
    (m : pointRepresentable a ⟶ pointRepresentable b) :=
  projectedPointClass Q (chartIdentity a ≫ m)

omit [D.Quasicategory] in
private theorem projectedRepresentedClass_comp {a b c : D _⦋0⦌}
    (m : pointRepresentable a ⟶ pointRepresentable b)
    (n : pointRepresentable b ⟶ pointRepresentable c) :
    projectedRepresentedClass Q (m ≫ n) =
      projectedRepresentedClass Q m ≫ projectedRepresentedClass Q n := by
  obtain ⟨h⟩ := representedEdge_comp m n
  exact (HomotopyCategory.homMk_comp_homMk (h.map Q)).symm

private theorem exists_representableExtension {a b : D _⦋0⦌}
    (w : Over.mk (pointClass a) ⟶ pointRepresentable b) :
    ∃ m : pointRepresentable a ⟶ pointRepresentable b, chartIdentity a ≫ m = w := by
  let sq : CommSq w.left (chartIdentity a).left (pointRepresentable b).hom (pointRepresentable a).hom :=
    ⟨(Over.w w).trans (Over.w (chartIdentity a)).symm⟩
  let : sq.HasLift := ((overcategoryVertex_id_final a).rightAnodyneExtensions_point _
    (representable_rightFibrations _)).sq_hasLift sq
  exact ⟨Over.homMk sq.lift sq.fac_right, Over.OverMorphism.ext sq.fac_left⟩

/-- A prism over the unchanged original point gives equality of the two
projected arrow classes. -/
theorem HemisphereChartPrism.projectedPointClass_eq {a b : D _⦋0⦌}
    {f g : Over.mk (pointClass a) ⟶ pointRepresentable b} (H : HemisphereChartPrism f g) :
    projectedPointClass Q f = projectedPointClass Q g := by
  obtain ⟨m, hm⟩ := exists_representableExtension f
  obtain ⟨n, hn⟩ := exists_representableExtension g
  rw [← hm, ← hn] at H ⊢
  obtain ⟨K, h₀, h₁, _, hb⟩ := exists_representedPrism_of_identityInterval
    (representable_rightFibrations b) m n H.map H.zero H.one H.base
  have h := representedEdge_homMk_eq_of_overPrism m n K h₀ h₁ hb
  change HomotopyCategory.homMk ((representedEdge m).map Q) =
    HomotopyCategory.homMk ((representedEdge n).map Q)
  simpa only [mapHomotopyCategory_map_homMk] using congrArg (mapHomotopyCategory Q).map h

end ProjectedClasses

section AbsoluteTarget

variable {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)

/-- Evaluate on the fat target while keeping the absolute joined equator
equal to its evaluation through the supplied cone. -/
theorem exists_fatTargetEvaluation_onJoinedCone (υ : SphereTruncation (overcategoryVertex e) i) :
    ∃ t : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation),
      nativeJoinedLeg e i ≫ t = evaluatedSphereToRepresentable e i υ ∧ categoricalEquivalences t.left := by
  obtain ⟨s, hs, hsEquiv⟩ := exists_nativeTargetComparison_preservingEvaluation e i υ
  let j := thinToFatTargetInSlice e i
  let R := pointRepresentable (overcategoryVertex υ.evaluation)
  have hj := thinToFatTargetInSlice_categorical e i
  have hR : categoricalFibrations R.hom :=
    (categoricalFibrations_iff_quasicategoryIsofibrations _).2
      (quasicategoryIsofibrations_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection _))
  let sq : CommSq s.left j.left R.hom (fatHemisphereTargetInSlice e i).hom :=
    ⟨(Over.w s).trans (Over.w j).symm⟩
  let : sq.HasLift := (hR _ ⟨thinToFatTargetInSlice_mono e i, hj⟩).sq_hasLift sq
  let t : fatHemisphereTargetInSlice e i ⟶ R := Over.homMk sq.lift sq.fac_right
  have ht : j ≫ t = s := Over.OverMorphism.ext sq.fac_left
  refine ⟨t, ?_, categoricalEquivalences.of_precomp _ _ hj ?_⟩
  · rw [show nativeJoinedLeg e i = nativeTargetIncl e i ≫ j from rfl, Category.assoc, ht, hs]
  · change categoricalEquivalences (j ≫ t).left
    rw [ht]
    exact hsEquiv

private theorem eval_res_prism (υ : SphereTruncation (overcategoryVertex e) i)
    {a : (boundarySlice e) _⦋0⦌}
    (v : Over.mk (pointClass a) ⟶
      Over.mk (sphereConeRestriction υ ≫ (nativeTargetCones e i).hom)) :
    Nonempty (HemisphereChartPrism
      (v ≫ (Over.homMk (sphereConeRestriction υ) rfl :
          Over.mk (sphereConeRestriction υ ≫ (nativeTargetCones e i).hom) ⟶ nativeTargetCones e i) ≫
        evaluatedSphereToRepresentable e i υ)
      (v ≫ Over.homMk (sphereConeToRepresentable υ) (sphereConeToRepresentable_projection υ))) := by
  let R := Over.mk (sphereConeRestriction υ ≫ (nativeTargetCones e i).hom)
  let res : R ⟶ nativeTargetCones e i := Over.homMk (sphereConeRestriction υ) rfl
  let ev : R ⟶ pointRepresentable (overcategoryVertex υ.evaluation) :=
    Over.homMk (sphereConeToRepresentable υ) (sphereConeToRepresentable_projection υ)
  let l := overSection res (sphereConeRestriction_trivialKanFibrations υ)
  have hres : (monomorphisms SSet.{u}).rlp res.left :=
    trivialKanFibrations_eq_rlp_monomorphisms ▸ sphereConeRestriction_trivialKanFibrations υ
  obtain ⟨H⟩ := HemisphereChartPrism.of_trivialLift res
    hres
    (show ((v ≫ res) ≫ l.val) ≫ res = v ≫ res by rw [Category.assoc, l.property, Category.comp_id])
  change Nonempty (HemisphereChartPrism (v ≫ res ≫ l.val ≫ ev) (v ≫ ev))
  exact ⟨by simpa only [Category.id_comp, Category.assoc] using H.whisker (𝟙 _) ev⟩

/-- Evaluate a point of the absolute equator extension on the given
source. Its joined fat classifier gives the same projected class. -/
theorem joinedEquator_projectedClass
    {D : SSet.{u}} (Q : boundarySlice e ⟶ D)
    (υ : SphereTruncation (overcategoryVertex e) i)
    (t : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (ht : nativeJoinedLeg e i ≫ t = evaluatedSphereToRepresentable e i υ)
    {a : (boundarySlice e) _⦋0⦌}
    (v : Over.mk (pointClass a) ⟶
      Over.mk (sphereConeRestriction υ ≫ (nativeTargetCones e i).hom)) :
    let res : Over.mk (sphereConeRestriction υ ≫ (nativeTargetCones e i).hom) ⟶
        nativeTargetCones e i := Over.homMk (sphereConeRestriction υ) rfl
    projectedPointClass Q ((v ≫ res ≫ nativeJoinedLeg e i) ≫ t) =
      projectedPointClass Q
        (v ≫ Over.homMk (sphereConeToRepresentable υ) (sphereConeToRepresentable_projection υ)) := by
  dsimp only
  rw [Category.assoc, Category.assoc, ht]
  obtain ⟨H⟩ := eval_res_prism e i υ v
  exact H.projectedPointClass_eq Q

set_option maxHeartbeats 1000000 in
/-- The absolute constant-upper mark reads the supplied equator evaluation.
This equation uses the same inclusion and cone extension as the mark. -/
theorem exists_constantUpperMark_projectedClass
    {D : SSet.{u}} (Q : boundarySlice e ⟶ D)
    (υ : SphereTruncation (overcategoryVertex e) i)
    {d b : (boundarySlice e) _⦋0⦌}
    (inclusion : pointRepresentable d ⟶ pointRepresentable b)
    (hι : categoricalEquivalences inclusion.left)
    (equatorEval : pointRepresentable d ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (he : categoricalEquivalences equatorEval.left)
    (t : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (ht : nativeJoinedLeg e i ≫ t = evaluatedSphereToRepresentable e i υ) :
    ∃ T : pointRepresentable b ⟶ fatHemisphereTargetInSlice e i,
      projectedRepresentedClass Q inclusion ≫ projectedRepresentedClass Q (T ≫ t) =
        projectedRepresentedClass Q equatorEval := by
  obtain ⟨v, E, T, _, hE, hT, ⟨He⟩⟩ :=
    exists_hemisphereConstantUpperMark e i υ inclusion hι equatorEval he
  refine ⟨T, ?_⟩
  rw [← projectedRepresentedClass_comp, ← Category.assoc, hT, Category.assoc, ht, hE]
  obtain ⟨H⟩ := eval_res_prism e i υ (chartIdentity d ≫ inclusion ≫ v)
  have h := He.projectedPointClass_eq Q
  have h' := H.projectedPointClass_eq Q
  simp only [Category.assoc] at h'
  simpa only [projectedRepresentedClass, Category.assoc] using h'.trans h

/-- Precomposing the absolute mark with a restriction reads the
restriction, the inverse of the actual inclusion and the supplied
equator evaluation in that order. -/
theorem exists_constantUpperRestriction_projectedClass
    {D : SSet.{u}} (Q : boundarySlice e ⟶ D)
    (υ : SphereTruncation (overcategoryVertex e) i)
    {a d b : (boundarySlice e) _⦋0⦌}
    (r : pointRepresentable a ⟶ pointRepresentable b)
    (inclusion : pointRepresentable d ⟶ pointRepresentable b)
    (hι : categoricalEquivalences inclusion.left)
    [IsIso (projectedRepresentedClass Q inclusion)]
    (equatorEval : pointRepresentable d ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (he : categoricalEquivalences equatorEval.left)
    (t : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (ht : nativeJoinedLeg e i ≫ t = evaluatedSphereToRepresentable e i υ) :
    ∃ T : pointRepresentable b ⟶ fatHemisphereTargetInSlice e i,
      projectedPointClass Q ((chartIdentity a ≫ r ≫ T) ≫ t) =
        projectedRepresentedClass Q r ≫ inv (projectedRepresentedClass Q inclusion) ≫
          projectedRepresentedClass Q equatorEval := by
  obtain ⟨T, hT⟩ := exists_constantUpperMark_projectedClass e i Q υ inclusion hι equatorEval he t ht
  refine ⟨T, ?_⟩
  have hT' : projectedRepresentedClass Q (T ≫ t) =
      inv (projectedRepresentedClass Q inclusion) ≫ projectedRepresentedClass Q equatorEval := by
    apply (cancel_epi (projectedRepresentedClass Q inclusion)).1
    simpa only [IsIso.hom_inv_id_assoc] using hT
  have hr := projectedRepresentedClass_comp Q r (T ≫ t)
  rw [hT'] at hr
  simpa only [projectedRepresentedClass, Category.assoc] using hr

/-- Two categorical evaluations of the same fat target differ by an
equivalence of the supplied representable, over the unchanged base. -/
theorem exists_fatTargetEvaluationCorrection
    (υ : SphereTruncation (overcategoryVertex e) i)
    (tAbs t : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (hAbs : categoricalEquivalences tAbs.left) (ht : categoricalEquivalences t.left) :
    ∃ k : pointRepresentable (overcategoryVertex υ.evaluation) ⟶
      pointRepresentable (overcategoryVertex υ.evaluation),
      categoricalEquivalences k.left ∧ Nonempty (HemisphereChartPrism (tAbs ≫ k) t) := by
  let A := fatHemisphereTargetInSlice e i
  let B := pointRepresentable (overcategoryVertex υ.evaluation)
  let : B.left.Quasicategory := quasicategory_simplicialOvercategory _
  have hA : IsRightFibration A.hom :=
    (isRightFibration_iff_rightFibrations _).2 (classifierTarget_rightFibrations e i)
  obtain ⟨s, H, hs, h₀, h₁, hb⟩ := exists_coherentInverseOverRightFibration tAbs hAbs hA
  let K : HemisphereChartPrism (tAbs ≫ s) (𝟙 A) := ⟨H, h₀, h₁, hb⟩
  refine ⟨s ≫ t, categoricalEquivalences.comp_mem _ _ hs ht, ⟨?_⟩⟩
  simpa only [Category.id_comp, Category.assoc] using K.whisker (𝟙 A) t

/-- Read the exact class of the constant-upper restriction through the
checked native evaluation. The correction records the change from the
evaluation that agrees strictly with the absolute equator. -/
theorem exists_constantUpperRestriction_projectedNativeClass
    {D : SSet.{u}} (Q : boundarySlice e ⟶ D)
    (υ : SphereTruncation (overcategoryVertex e) i)
    {a d b : (boundarySlice e) _⦋0⦌}
    (r : pointRepresentable a ⟶ pointRepresentable b)
    (inclusion : pointRepresentable d ⟶ pointRepresentable b)
    (hι : categoricalEquivalences inclusion.left)
    [IsIso (projectedRepresentedClass Q inclusion)]
    (equatorEval : pointRepresentable d ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (he : categoricalEquivalences equatorEval.left)
    (t : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (ht : categoricalEquivalences t.left) :
    ∃ (T : pointRepresentable b ⟶ fatHemisphereTargetInSlice e i)
      (k : pointRepresentable (overcategoryVertex υ.evaluation) ⟶
        pointRepresentable (overcategoryVertex υ.evaluation)),
      categoricalEquivalences k.left ∧
      projectedPointClass Q ((chartIdentity a ≫ r ≫ T) ≫ t) =
        projectedRepresentedClass Q r ≫ inv (projectedRepresentedClass Q inclusion) ≫
          projectedRepresentedClass Q equatorEval ≫ projectedRepresentedClass Q k := by
  obtain ⟨tAbs, htAbs, hAbs⟩ := exists_fatTargetEvaluation_onJoinedCone e i υ
  obtain ⟨T, hT⟩ := exists_constantUpperRestriction_projectedClass e i Q υ r inclusion hι
    equatorEval he tAbs htAbs
  obtain ⟨k, hk, ⟨K⟩⟩ := exists_fatTargetEvaluationCorrection e i υ tAbs t hAbs ht
  refine ⟨T, k, hk, ?_⟩
  have hK := (K.whisker (chartIdentity a ≫ r ≫ T) (𝟙 _)).projectedPointClass_eq Q
  simp only [Category.comp_id] at hK
  rw [← hK]
  have hT' : projectedRepresentedClass Q (r ≫ T ≫ tAbs) =
      projectedRepresentedClass Q r ≫ inv (projectedRepresentedClass Q inclusion) ≫
        projectedRepresentedClass Q equatorEval := by
    simpa only [projectedRepresentedClass, Category.assoc] using hT
  have hComp := projectedRepresentedClass_comp Q (r ≫ T ≫ tAbs) k
  rw [hT'] at hComp
  simpa only [projectedRepresentedClass, Category.assoc] using hComp

end AbsoluteTarget

section SourceSphere

variable {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)

private abbrev sphereCoordinate (a : (boundarySlice e) _⦋0⦌)
    (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i) :=
  s.left ≫ fatSourceUnbased e i ≫ fatSourceSphere e i

set_option maxHeartbeats 800000 in
/-- A coherent sphere comparison whose last vertex is held on the actual
identity base gives a comparison of the two fat source pairs. -/
theorem exists_fatSourcePrism_of_fixedSphere
    {a : (boundarySlice e) _⦋0⦌}
    (v s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i)
    (H : SSet.coherentIso.{u} ⟶ fatOvercategory (SSet.const y : Sphere i ⟶ C))
    (h₀ : pointClass SSet.coherentIso.x₀ ≫ H = sphereCoordinate e i a v)
    (h₁ : pointClass SSet.coherentIso.x₁ ≫ H = sphereCoordinate e i a s)
    (hLast : H ≫ fatSphereEvaluation i =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ pointClass a ≫ fatBoundaryBaseMap e ≫ fatEdgeTarget e) :
    Nonempty (HemisphereChartPrism v s) := by
  let A := (Δ[0] : SSet.{u}) ⊗ SSet.coherentIso.{u}
  let b := fst (Δ[0] : SSet.{u}) SSet.coherentIso.{u} ≫ pointClass a
  let B := b ≫ fatBoundaryBaseMap e
  have hB : snd (Δ[0] : SSet.{u}) SSet.coherentIso.{u} ≫ H ≫ fatSphereEvaluation i =
      B ≫ fatEdgeTarget e := by
    simp only [hLast, B, b, Category.assoc]
    rw [← Category.assoc _ (SSet.stdSimplex.isTerminalObj₀.from _) (pointClass a ≫ _),
      SSet.stdSimplex.isTerminalObj₀.hom_ext
        (snd (Δ[0] : SSet.{u}) SSet.coherentIso.{u} ≫ SSet.stdSimplex.isTerminalObj₀.from _)
        (fst (Δ[0] : SSet.{u}) SSet.coherentIso.{u})]
  let p : A ⟶ fatEvaluatedSource e i := pullback.lift (snd _ _ ≫ H) B (by
    rw [Category.assoc, hB])
  let K : A ⟶ (fatPairOver e i).left := pullback.lift p b (pullback.lift_snd _ _ _)
  have end_eq (w : SSet.coherentIso.{u} _⦋0⦌)
      (r : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i)
      (hw : pointClass w ≫ H = sphereCoordinate e i a r) :
      endInclusion (Δ[0] : SSet.{u}) w ≫ K = (r ≫ fatSourcePairInSlice e i).left := by
    have hr : r.left ≫ (fatHemisphereSourceInSlice e i).hom = pointClass a := Over.w r
    have hr' : r.left ≫ fatSourceUnbased e i ≫ fatHemisphereSourceEvaluation e i =
        pointClass a ≫ fatBoundaryBaseMap e := by
      change r.left ≫ pullback.snd (fatHemisphereSourceEvaluation e i) (fatBoundaryBaseMap e) =
        pointClass a at hr
      rw [pullback.condition, ← Category.assoc, hr]
    apply pullback.hom_ext
    · change (endInclusion _ w ≫ K) ≫ pullback.fst _ _ =
        (r.left ≫ pullback.lift _ _ _) ≫ pullback.fst _ _
      simp only [K, Category.assoc, pullback.lift_fst]
      apply pullback.hom_ext
      · simp only [p, Category.assoc, pullback.lift_fst, lift_snd_assoc]
        change pointClass w ≫ H = r.left ≫ fatSourceUnbased e i ≫ fatSourcePair e i ≫ pullback.fst _ _
        rw [fatSourcePair, pullback.lift_fst]
        exact hw
      · simp only [p, B, b, Category.assoc, pullback.lift_snd, lift_fst_assoc, Category.id_comp]
        change pointClass a ≫ fatBoundaryBaseMap e =
          r.left ≫ fatSourceUnbased e i ≫ fatSourcePair e i ≫ pullback.snd _ _
        rw [fatSourcePair, pullback.lift_snd]
        exact hr'.symm
    · change (endInclusion _ w ≫ K) ≫ pullback.snd _ _ =
        (r.left ≫ pullback.lift _ _ _) ≫ pullback.snd _ _
      simp only [K, b, Category.assoc, pullback.lift_snd, lift_fst_assoc]
      exact hr.symm
  apply exists_fatSourcePrism_of_sphere e i
  exact ⟨K, end_eq _ v h₀, end_eq _ s h₁, pullback.lift_snd _ _ _⟩

set_option maxHeartbeats 850000 in
/-- Mark the source using the given product evaluation. A comparison of
the two actual sphere coordinates over the fixed last vertex identifies
this mark with the transported source. -/
theorem exists_selectedProductSource_of_sphereInterval
    {τ : SphereTruncation y (i + 1)} {P : BoundarySourceProduct e τ}
    {a c : (boundarySlice e) _⦋0⦌}
    (product : pointRepresentable a ⟶ pointRepresentable c)
    (productEval : pointRepresentable c ⟶ pointRepresentable (overcategoryVertex P.evaluation))
    (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i)
    (H : SSet.coherentIso.{u} ⟶ fatOvercategory (SSet.const y : Sphere i ⟶ C))
    (h₀ : pointClass SSet.coherentIso.x₀ ≫ H =
      sphereCoordinate e i a (chartIdentity a ≫ product ≫ productEval ≫ nativeSourceLeg e i τ P))
    (h₁ : pointClass SSet.coherentIso.x₁ ≫ H = sphereCoordinate e i a s)
    (hLast : H ≫ fatSphereEvaluation i =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ pointClass a ≫ fatBoundaryBaseMap e ≫ fatEdgeTarget e) :
    ∃ (v : Over.mk (pointClass a) ⟶ sourceOver e i)
      (S : pointRepresentable a ⟶ fatHemisphereSourceInSlice e i),
      (chartIdentity a ≫ product ≫ productEval ≫
        (sourceRepresentableComparisonData e i τ P).val).left ≫ hemisphereSourceComparison e i =
        v.left ≫ hemisphereSourceComparison e i ∧
      chartIdentity a ≫ S = v ≫ thinToFatSourceInSlice e i ∧
      Nonempty (HemisphereChartPrism (product ≫ productEval ≫ nativeSourceLeg e i τ P) S) ∧
      Nonempty (HemisphereChartPrism (v ≫ thinToFatSourceInSlice e i) s) := by
  obtain ⟨K⟩ := exists_fatSourcePrism_of_fixedSphere e i _ s H h₀ h₁ hLast
  obtain ⟨v, hv, S, hS, ⟨J⟩⟩ := exists_thinMarkedProductSource e i product productEval
  have J' : HemisphereChartPrism
      (chartIdentity a ≫ product ≫ productEval ≫ nativeSourceLeg e i τ P)
      (v ≫ thinToFatSourceInSlice e i) := by
    rw [← hS]
    simpa only [Category.comp_id] using J.whisker (chartIdentity a) (𝟙 _)
  obtain ⟨J''⟩ := J'.nonempty_symm
  have hF : rightFibrations (fatHemisphereSourceInSlice e i).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (fatHemisphereSourceEvaluation_rightFibrations e i)
  exact ⟨v, S, hv, hS, ⟨J⟩, J''.transAtPoint hF K⟩

/-- A source-fiber comparison detects the class of the selected product
evaluation whenever the represented product map is an equivalence. -/
theorem projectedProductClass_eq_of_sourcePrism
    {D : SSet.{u}} (Q : boundarySlice e ⟶ D)
    {τ : SphereTruncation y (i + 1)} {P : BoundarySourceProduct e τ}
    {a c : (boundarySlice e) _⦋0⦌}
    (product : pointRepresentable a ⟶ pointRepresentable c)
    (hp : categoricalEquivalences product.left)
    (m n : pointRepresentable c ⟶ pointRepresentable (overcategoryVertex P.evaluation))
    (H : HemisphereChartPrism
      ((chartIdentity a ≫ product ≫ m) ≫ nativeSourceLeg e i τ P)
      ((chartIdentity a ≫ product ≫ n) ≫ nativeSourceLeg e i τ P)) :
    projectedRepresentedClass Q m = projectedRepresentedClass Q n := by
  let l := nativeSourceLeg e i τ P
  have hl : categoricalEquivalences l.left :=
    categoricalEquivalences.comp_mem _ _ (sourceRepresentableComparisonData e i τ P).property
      (thinToFatSourceInSlice_categorical e i)
  have hF : rightFibrations (fatHemisphereSourceInSlice e i).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (fatHemisphereSourceEvaluation_rightFibrations e i)
  obtain ⟨K⟩ := H.reflectAtPoint (representable_rightFibrations _) hF l hl
  have h := K.projectedPointClass_eq Q
  change projectedRepresentedClass Q (product ≫ m) = projectedRepresentedClass Q (product ≫ n) at h
  rw [projectedRepresentedClass_comp, projectedRepresentedClass_comp] at h
  let : IsIso (projectedRepresentedClass Q product) := by
    change IsIso (HomotopyCategory.homMk ((representedEdge product).map Q))
    rw [← mapHomotopyCategory_map_homMk]
    let : IsIso (HomotopyCategory.homMk (representedEdge product)) := representedEdge_isIso product hp
    infer_instance
  exact (cancel_epi (projectedRepresentedClass Q product)).1 h

end SourceSphere

section OriginalProjection

variable {D : SSet.{u}} [D.Quasicategory] {x y z : D _⦋0⦌}
  {f : Edge x y} {g : Edge y z} {h : Edge x z} (σ : Edge.CompStruct f g h) (i : ℕ)

local notation "e" => triangleEdgeInSlice σ
local notation "Q" => triangleBoundaryProjection σ

set_option maxHeartbeats 850000 in
omit [D.Quasicategory] in
/-- Read an interval of the actual equator and upper families at a fixed
original point. The two joins agree on the moving equator and the
last-vertex evaluation is fixed on the entire interval. -/
theorem exists_fatTargetPrism_of_familyInterval
    {a : (boundarySlice e) _⦋0⦌}
    (s w : Over.mk (pointClass a) ⟶ fatHemisphereTargetInSlice e i)
    (u : SSet.coherentIso.{u} ⟶ fatOvercategory (SSet.const (overcategoryVertex g) : Upper i ⟶ pointSlice D z))
    (l : SSet.coherentIso.{u} ⟶ fatOvercategory (cylinderDiagram e (Equator i)))
    (hjoin : u ≫ equatorUp i = l ≫ fatCylinderTop e (Equator i))
    (hbase : l ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i)) =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ pointClass a ≫ fatBoundaryBaseMap e)
    (h₀ : pointClass SSet.coherentIso.x₀ ≫ u = s.left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i)
    (h₁ : pointClass SSet.coherentIso.x₁ ≫ u = w.left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i)
    (hl₀ : pointClass SSet.coherentIso.x₀ ≫ l = s.left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i)
    (hl₁ : pointClass SSet.coherentIso.x₁ ≫ l = w.left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i) :
    Nonempty (HemisphereChartPrism s w) := by
  let A := (Δ[0] : SSet.{u}) ⊗ SSet.coherentIso.{u}
  let b := fst (Δ[0] : SSet.{u}) SSet.coherentIso.{u} ≫ pointClass a
  let p : A ⟶ fatHemisphereTarget e i := pullback.lift (snd _ _ ≫ u) (snd _ _ ≫ l) (by
    rw [Category.assoc, Category.assoc, hjoin])
  have hp : p ≫ fatHemisphereTargetEvaluation e i = b ≫ fatBoundaryBaseMap e := by
    simp only [p, fatHemisphereTargetEvaluation, Category.assoc, pullback.lift_snd_assoc, hbase]
    have hterm : snd (Δ[0] : SSet.{u}) SSet.coherentIso.{u} ≫
        SSet.stdSimplex.isTerminalObj₀.from _ = fst (Δ[0] : SSet.{u}) SSet.coherentIso.{u} :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [reassoc_of% hterm]
    rfl
  let H : A ⟶ (fatHemisphereTargetInSlice e i).left := pullback.lift p b hp
  have he (v : SSet.coherentIso.{u} _⦋0⦌)
      (r : Over.mk (pointClass a) ⟶ fatHemisphereTargetInSlice e i)
      (hu : pointClass v ≫ u = r.left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i)
      (hl : pointClass v ≫ l = r.left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i) :
      endInclusion (Δ[0] : SSet.{u}) v ≫ H = r.left := by
    apply pullback.hom_ext
    · simp only [H, Category.assoc, pullback.lift_fst]
      apply pullback.hom_ext
      · simp only [p, Category.assoc, pullback.lift_fst, lift_snd_assoc]
        exact hu
      · simp only [p, Category.assoc, pullback.lift_snd, lift_snd_assoc]
        exact hl
    · simp only [H, b, Category.assoc, pullback.lift_snd, lift_fst_assoc]
      exact (Over.w r).symm
  exact ⟨⟨H, he _ s h₀ hl₀, he _ w h₁ hl₁, pullback.lift_snd _ _ _⟩⟩

set_option maxHeartbeats 700000 in
/-- Reading the marked thin restriction through the fixed Book comparison
gives the class of the actual native boundary composed with the marked
product and its selected evaluation. -/
theorem thinRestriction_projectedClass
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)} {P : BoundarySourceProduct e τ}
    (υ : SphereTruncation (overcategoryVertex e) i)
    {a c : (boundarySlice e) _⦋0⦌}
    (product : pointRepresentable a ⟶ pointRepresentable c)
    (productEval : pointRepresentable c ⟶ pointRepresentable (overcategoryVertex P.evaluation))
    (v : Over.mk (pointClass a) ⟶ sourceOver e i)
    (hpair : (chartIdentity a ≫ product ≫ productEval ≫
      (sourceRepresentableComparisonData e i τ P).val).left ≫ hemisphereSourceComparison e i =
        v.left ≫ hemisphereSourceComparison e i)
    (t : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (ht : thinToFatTargetInSlice e i ≫ t = (targetRepresentableComparisonData e i υ).val) :
    projectedPointClass Q ((v ≫ thinToFatSourceInSlice e i ≫ fatHemisphereRestrictionInSlice e i) ≫ t) =
      projectedRepresentedClass Q product ≫ projectedRepresentedClass Q productEval ≫
        HomotopyCategory.homMk (triangleBoundaryEdge σ i τ P υ) := by
  obtain ⟨S, hS, ⟨H⟩⟩ := exists_hemisphereSourceMark_atIdentity e i product productEval v hpair
  have hNative : nativeSourceLeg e i τ P ≫ fatHemisphereRestrictionInSlice e i ≫ t =
      nativeBoundaryRepresentableMap e i τ P υ := by
    change _ = (sourceRepresentableComparisonData e i τ P).val ≫ nativeHemisphereRestriction e i ≫ _
    rw [nativeSourceLeg, Category.assoc, ← Category.assoc (thinToFatSourceInSlice e i),
      ← hemisphereRestriction_thinToFatInSlice, Category.assoc, ht]
  have hH := (H.whisker (chartIdentity a) (fatHemisphereRestrictionInSlice e i ≫ t)).projectedPointClass_eq Q
  have lhs : chartIdentity a ≫ (product ≫ productEval ≫ nativeSourceLeg e i τ P) ≫
      fatHemisphereRestrictionInSlice e i ≫ t =
        chartIdentity a ≫ (product ≫ productEval ≫ nativeBoundaryRepresentableMap e i τ P υ) := by
    simpa only [Category.assoc] using congrArg (fun k ↦ chartIdentity a ≫ product ≫ productEval ≫ k) hNative
  have rhs : chartIdentity a ≫ S ≫ fatHemisphereRestrictionInSlice e i ≫ t =
      (v ≫ thinToFatSourceInSlice e i ≫ fatHemisphereRestrictionInSlice e i) ≫ t := by
    simp only [← Category.assoc, hS]
  rw [lhs, rhs] at hH
  change _ = projectedRepresentedClass Q product ≫ projectedRepresentedClass Q productEval ≫
    projectedRepresentedClass Q (nativeBoundaryRepresentableMap e i τ P υ)
  rw [← projectedRepresentedClass_comp, ← projectedRepresentedClass_comp]
  exact hH.symm

/-- Equality through the absolute equator evaluation transfers to the
exact fat target evaluation extending the native target comparison. -/
theorem projectedRestrictionClass_of_absoluteEvaluation
    {a b : (boundarySlice e) _⦋0⦌}
    (v : Over.mk (pointClass a) ⟶ sourceOver e i)
    (r : pointRepresentable a ⟶ pointRepresentable b)
    (T : pointRepresentable b ⟶ fatHemisphereTargetInSlice e i)
    (υ : SphereTruncation (overcategoryVertex e) i)
    (tAbs t : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (hAbs : categoricalEquivalences tAbs.left)
    (h :
      projectedPointClass Q ((v ≫ thinToFatSourceInSlice e i ≫ fatHemisphereRestrictionInSlice e i) ≫ tAbs) =
        projectedPointClass Q ((chartIdentity a ≫ r ≫ T) ≫ tAbs)) :
    projectedPointClass Q ((v ≫ thinToFatSourceInSlice e i ≫ fatHemisphereRestrictionInSlice e i) ≫ t) =
      projectedPointClass Q ((chartIdentity a ≫ r ≫ T) ≫ t) := by
  obtain ⟨H⟩ := exists_originalRestrictionPrism_of_projectedClass σ i v r T υ tAbs hAbs h
  simpa only [Category.id_comp] using (H.whisker (𝟙 _) t).projectedPointClass_eq Q

end OriginalProjection

section OriginalConeEvaluations

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h)
  {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q] (i : ℕ)
  (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
  (CZ : nerve Z ⟶ pointSlice spaces.{u} z)

local notation "e" => triangleEdgeInSlice σ
local notation "Q" => triangleBoundaryProjection σ

private abbrev chartedConeEvaluation {W V : SSet.{u}} (k : W ⟶ V) [Fibration k]
    {D : SSet.{u+1}} (J : nerve V ⟶ D) (n : ℕ) :=
  (strictSliceEdge (strictCotensorEvaluation k
    (SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ Equator.{u} n))).map J

set_option maxHeartbeats 800000 in
/-- The two ways to reach the source chart agree on the evaluation of
the actual projected equator cone. -/
theorem triangleTargetSphere_evaluation_projects
    (υ : SphereTruncation (overcategoryVertex e) i) :
    (sphereSliceProjection f).app _ (overcategoryVertex (triangleTargetSphere σ υ).evaluation) =
      (Q).app _ (overcategoryVertex υ.evaluation) := by
  rw [triangleBoundaryProjection_eq_sphereProjection]
  change (sphereSliceProjection f).app _ (overcategoryVertex (triangleTargetSphere σ υ).evaluation) =
    (sphereSliceProjection f).app _ ((pointSliceMapTo (sphereSliceProjection g)
      (sphereSliceProjection_triangleVertex σ)).app _ (overcategoryVertex υ.evaluation))
  exact congrArg (fun a ↦ (sphereSliceProjection f).app _ a)
    (pointSliceMapTo_vertex (sphereSliceProjection g) (sphereSliceProjection_triangleVertex σ)
      rfl υ.evaluation).symm

private def upperConeProjectionIso
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    (hz : overcategoryVertex g = chartVertex CZ (fibrationObject q))
    (upper : StrictSphereConeComparison q CZ τ)
    (hUpper : (sphereSliceProjection g).app _
      (overcategoryVertex ((chartedConeEvaluation q CZ (i + 1)).ofEq rfl hz.symm)) =
        strictChartVertex CY (strictEvaluatedSphere q i)) :
    HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation)) :=
  eqToIso (congrArg HomotopyCategory.mk hUpper.symm) ≪≫
    (mapHomotopyCategory (sphereSliceProjection g)).mapIso (upper.evaluationIso hz)

private def equatorConeProjectionIso
    (υ : SphereTruncation (overcategoryVertex e) i)
    (hy : overcategoryVertex f = chartVertex CY (fibrationObject p))
    (lower : StrictSphereConeComparison p CY (triangleTargetSphere σ υ))
    (hLower : (sphereSliceProjection f).app _
      (overcategoryVertex ((chartedConeEvaluation p CY i).ofEq rfl hy.symm)) =
        strictChartVertex CX (strictEvaluatedEquator p i)) :
    HomotopyCategory.mk (strictChartVertex CX (strictEvaluatedEquator p i)) ≅
      HomotopyCategory.mk ((Q).app _ (overcategoryVertex υ.evaluation)) :=
  eqToIso (congrArg HomotopyCategory.mk hLower.symm) ≪≫
    (mapHomotopyCategory (sphereSliceProjection f)).mapIso (lower.evaluationIso hy) ≪≫
    eqToIso (congrArg HomotopyCategory.mk (triangleTargetSphere_evaluation_projects σ i υ))

set_option maxHeartbeats 1000000 in
/-- Lift the evaluations read from the two retained whole-cone comparisons.
The endpoint identifications record the projections of the strict last
vertices in the very charts used by the pullback mate and the fixed lift. -/
theorem exists_originalHemisphereEvaluations_of_coneCharts
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)} {P : BoundarySourceProduct e τ}
    {υ : SphereTruncation (overcategoryVertex e) i}
    {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
    (B : OriginalTriangleBoundary σ τ P υ F)
    (J' : nerve X ⟶ boundarySlice e) (hJ' : J' ≫ Q = CX)
    (mate : AreHomotopic (nervePullback p ≫ CX) (CY ≫ F))
    (hY : categoricalEquivalences CY) (hZ : categoricalEquivalences CZ)
    (hy : overcategoryVertex f = chartVertex CY (fibrationObject p))
    (hz : overcategoryVertex g = chartVertex CZ (fibrationObject q))
    (hUpper : (sphereSliceProjection g).app _
      (overcategoryVertex ((chartedConeEvaluation q CZ (i + 1)).ofEq rfl hz.symm)) =
        strictChartVertex CY (strictEvaluatedSphere q i))
    (hLower : (sphereSliceProjection f).app _
      (overcategoryVertex ((chartedConeEvaluation p CY i).ofEq rfl hy.symm)) =
        strictChartVertex CX (strictEvaluatedEquator p i)) :
    let d := strictChartVertex J' (strictEvaluatedEquator p i)
    let hd : (Q).app _ d = strictChartVertex CX (strictEvaluatedEquator p i) :=
      congrArg (fun J : nerve X ⟶ pointSlice spaces.{u} x ↦
        strictChartVertex J (strictEvaluatedEquator p i)) hJ'
    ∃ (upper : StrictSphereConeComparison q CZ τ)
      (lower : StrictSphereConeComparison p CY (triangleTargetSphere σ υ))
      (productEval : pointRepresentable (strictChartVertex J' (strictSourceProduct p q i)) ⟶
        pointRepresentable (overcategoryVertex P.evaluation))
      (equatorEval : pointRepresentable d ⟶ pointRepresentable (overcategoryVertex υ.evaluation)),
      fatLeftConeCylinder (sphereShape i) ≫
          fatJoin.map (pointClass SSet.coherentIso.x₀ : (Δ[0] : SSet.{u+1}) ⟶ wholeConeInterval)
            (𝟙 _) ≫ lower.map =
        ((equatorUniverseIso i).hom ▷ (Δ[1] : SSet.{u+1})) ≫
          suppliedSphereCylinder υ ≫ sphereSliceProjection g ∧
      categoricalEquivalences productEval.left ∧ categoricalEquivalences equatorEval.left ∧
      projectedRepresentedClass Q productEval =
        (strictProductProjectionIso σ p q B CX CY J' hJ' mate
          (upperConeProjectionIso q i CY CZ hz upper hUpper)).hom ∧
      projectedRepresentedClass Q equatorEval =
        (eqToIso (congrArg HomotopyCategory.mk hd) ≪≫
          equatorConeProjectionIso σ p i CX CY υ hy lower hLower).hom := by
  dsimp only
  obtain ⟨upper, lower, hl⟩ := exists_originalSphereConeComparisons σ p q CY CZ hY hZ hy hz τ υ
  obtain ⟨productEval, equatorEval, hp, he, hpc, hec⟩ := exists_strictProductAndEquatorEvaluation
    σ p q B CX CY J' hJ' mate (upperConeProjectionIso q i CY CZ hz upper hUpper)
    (equatorConeProjectionIso σ p i CX CY υ hy lower hLower)
  refine ⟨upper, lower, productEval, equatorEval, hl, hp, he, ?_, ?_⟩
  · change HomotopyCategory.homMk ((representedEdge productEval).map Q) = _
    simpa only [mapHomotopyCategory_map_homMk] using hpc
  · change HomotopyCategory.homMk ((representedEdge equatorEval).map Q) = _
    simpa only [mapHomotopyCategory_map_homMk] using hec

set_option maxHeartbeats 950000 in
omit [Fibration p] in
/-- The source comparison in the original boundary controls the selected
product evaluation, even with the same upper cone and the same mate. -/
theorem originalComparisonClass_eq_of_productEvaluationClass
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)} {P : BoundarySourceProduct e τ}
    {υ : SphereTruncation (overcategoryVertex e) i}
    {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
    (B₀ B₁ : OriginalTriangleBoundary σ τ P υ F)
    (J' : nerve X ⟶ boundarySlice e) (hJ' : J' ≫ Q = CX)
    (mate : AreHomotopic (nervePullback p ≫ CX) (CY ≫ F))
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation)))
    (h : (strictProductProjectionIso σ p q B₀ CX CY J' hJ' mate sphere).hom =
      (strictProductProjectionIso σ p q B₁ CX CY J' hJ' mate sphere).hom) :
    HomotopyCategory.homMk B₀.comparison = HomotopyCategory.homMk B₁.comparison := by
  let : IsIso (HomotopyCategory.homMk B₀.comparison) := B₀.comparison_isIso
  let : IsIso (HomotopyCategory.homMk B₁.comparison) := B₁.comparison_isIso
  simp only [strictProductProjectionIso, Iso.trans_hom, Iso.symm_hom] at h
  have h' := (cancel_epi _).1 ((cancel_epi _).1 h)
  have hi : (asIso (HomotopyCategory.homMk B₀.comparison)).symm =
      (asIso (HomotopyCategory.homMk B₁.comparison)).symm := Iso.ext h'
  exact congrArg Iso.inv hi

end OriginalConeEvaluations

section OriginalSourceComparison

variable {C : SSet.{u}} [C.Quasicategory] {x y z : C _⦋0⦌}
  {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h) {i : ℕ}
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
  {F : pointSlice C y ⟶ pointSlice C x}

set_option maxHeartbeats 900000 in
/-- The reflected boundary record can be constructed with any specified
source equivalence. Its unit triangles alone therefore do not determine
the source equivalence used by a chart comparison. -/
theorem exists_originalTriangleBoundary_with_comparison
    (hθ : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice C x))
      (SSet.yonedaEquiv.symm (originalSphereUnit τ F).edge))
    (c : Edge ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))
      (F.app _ ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))))
    (hc : IsIso (HomotopyCategory.homMk c)) :
    ∃ B : OriginalTriangleBoundary σ τ P υ F, B.comparison = c := by
  obtain ⟨η, hη⟩ := exists_edge_of_homotopyCategory_hom
    (HomotopyCategory.homMk c ≫ HomotopyCategory.homMk (originalSphereUnit τ F))
  obtain ⟨α⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hη.symm
  have hη' := isLocalizationMorphism_of_equivalence_comp _ α hc hθ
  obtain ⟨δ, l, h₁, h₂, _⟩ := exists_reflectedUnitSquare (truncatedObjectProperty 0 _)
    η (υ.unit.map (triangleBoundaryProjection σ)) hη'
    (OriginalTriangleBoundary.targetIsLocalization σ υ) (triangleBoundaryEdge σ i τ P υ)
  exact ⟨⟨c, hc, η, α, hη', δ, l, h₂.some, h₁.some⟩, rfl⟩

end OriginalSourceComparison

section StrictSphereProbe

open KanSliceBaseChange SplitUniverseQuillen
open CategoryTheory.MonoidalClosed

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private def strictSphereApexProbe {X Y Z T : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration q]
    (A : KanSlice Z) (i : ℕ) (m : A.val.left ⊗ T ⟶ liftedSphere p q i)
    (hm : m ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom) :
    T ⟶ sliceEnrichedMapping A.val (strictCotensor q (Sphere i)).val :=
  (sliceSimplicialMappingHomEquiv A.val (strictCotensor q (Sphere i)).val T).symm
    (Over.homMk (m ≫ (strictSourcePullbackComparison p q i).left ≫
      pullback.fst (normalizedSphereEvaluation q i) p) (by
      change (m ≫ (strictSourcePullbackComparison p q i).left ≫
        pullback.fst (normalizedSphereEvaluation q i) p) ≫ normalizedBase q (Sphere i) = _
      rw [Category.assoc, strictSourcePullbackComparison_sphere, ← strictSphereBase_eq, hm]
      rfl))

variable {X Y Z T : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
  (A : KanSlice Z) (i : ℕ)
  (m : A.val.left ⊗ T ⟶ liftedSphere p q i)
  (hm : m ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom)

set_option maxHeartbeats 850000 in
omit [Fibration p] in
/-- The actual enriched sphere of a strict probe is obtained by composing
the strict product projection with the universal upper cotensor family. -/
theorem strictSphereEnriched_eq_upperCotensor :
    strictSphereEnriched p q A i m hm = (β_ T (Sphere i)).hom ≫
      uncurry (strictSphereApexProbe p q A i m hm ≫
        (relativeCotensorMappingIso q (Sphere i) A.val).hom) := by
  let K := Sphere i
  let U := (fibrationObject q).val
  let C := (strictCotensor q K).val
  let μ := strictSphereApexProbe p q A i m hm
  let n := m ≫ (strictSourcePullbackComparison p q i).left ≫
    pullback.fst (normalizedSphereEvaluation q i) p
  have hμ : (sliceSimplicialMappingHomEquiv A.val C T μ).left = n := by
    dsimp only [μ, C, K, strictSphereApexProbe]
    rw [Equiv.apply_symm_apply]
    rfl
  have hm' : (sliceSimplicialMappingHomEquiv A.val U (T ⊗ K) (strictSphereEnriched p q A i m hm)).left =
      familyReorder A.val.left T K ≫ strictSphereFamily p q i m := by
    change (sliceSimplicialMappingHomEquiv A.val (midBoundaryObj q).val (T ⊗ Sphere i)
      (strictEnrichedFamily (strictSphereFamily p q i m) _)).left = _
    rw [strictEnrichedFamily, Equiv.apply_symm_apply]
    rfl
  apply (sliceSimplicialMappingHomEquiv A.val U (T ⊗ K)).injective
  apply Over.OverMorphism.ext
  rw [sliceSimplicialMappingHomEquiv_comp_parameter]
  change (sliceSimplicialMappingHomEquiv A.val U (T ⊗ K) (strictSphereEnriched p q A i m hm)).left =
    (A.val.left ◁ (β_ T K).hom) ≫
      (sliceSimplicialMappingHomEquiv A.val U (K ⊗ T)
        (uncurry (μ ≫ (relativeCotensorMappingIso q K A.val).hom))).left
  rw [relativeCotensorMappingIso_probe, hμ, strictCotensorFamily_product, hm']
  have hf : strictSphereFamily p q i m =
      uncurry (n ≫ pullback.fst ((ihom K).map q) (constantFamily K Z)) := by
    simpa only [n, Category.assoc] using strictSphereFamily_pullbackComparison p q i m
  rw [hf, uncurry_natural_left]
  have hr : familyReorder A.val.left T K ≫ (K ◁ n) =
      (A.val.left ◁ (β_ T K).hom) ≫
        lift ((A.val.left ◁ snd K T) ≫ n) (snd A.val.left (K ⊗ T) ≫ fst K T) ≫
        (β_ (relativeCotensor q K) K).hom := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro point
    rfl
  rw [← Category.assoc, hr]
  simp only [Category.assoc]

end StrictSphereProbe

end

end HigherToposTheory.RelativeHomotopyBoundary

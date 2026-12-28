module

public import HigherToposTheory.Chapter7.CoherentCovariantDiagramClassifierSmall
public import HigherToposTheory.Chapter7.RelativeDiagramCoreSmallFibres
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter6.ClassifyingObjectCharacterization.Core
import all HigherToposTheory.Chapter6.LeftFibrationUniqueness
import all HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter6.FilteredToposEvaluation

/-! Smallness of the original strict fibres suffices to lower a coherent
classifying diagram to the original spaces universe. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev U := SSet.uliftFunctor.{u + 2, u + 1}

private def liftedVertex {C : SSet.{u + 1}} (v : Δ[0] ⟶ C) : Δ[0] ⟶ U.obj C :=
  (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫ U.map v

set_option backward.isDefEq.respectTransparency false in
private theorem liftedVertex_const {C : SSet.{u + 1}} (x : C _⦋0⦌) :
    liftedVertex (SSet.const x) = SSet.const (ULift.up x : (U.obj C) _⦋0⦌) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  change ULift.up ((SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ C).app (op ⦋0⦌) _) = ULift.up x
  congr 1
  have hpt : ∀ a : (Δ[0] : SSet.{u + 1}) _⦋0⦌,
      (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ C).app (op ⦋0⦌) a = x := fun a ↦ by
    have ha : a = SSet.yonedaEquiv (𝟙 Δ[0]) :=
      stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
    rw [ha]
    exact SSet.yonedaEquiv_const x
  exact hpt _

private theorem isPullback_liftedVertex {E C : SSet.{u + 1}} (p : E ⟶ C) (v : Δ[0] ⟶ C) :
    IsPullback (U.map (pullback.fst p v))
      (U.map (pullback.snd p v) ≫ (uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom)
      (U.map p) (liftedVertex v) := by
  let : PreservesLimitsOfShape WalkingCospan U.{u} := by
    unfold U SSet.uliftFunctor
    infer_instance
  refine ((IsPullback.of_hasPullback p v).map U).of_iso
    (Iso.refl _) (Iso.refl _) (uliftStdIso.{u + 1, u + 2} ⦋0⦌) (Iso.refl _)
    (by simp) (by simp) (by simp) ?_
  simp only [Iso.refl_hom, Category.comp_id, liftedVertex, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem essentiallySmall_classifierValue {E C : SSet.{u + 1}} {p : E ⟶ C}
    (hp : leftFibrations p) (F : U.obj C ⟶ spaces.{u + 1})
    (hF : LeftFibrationCovariantZigzag (Over.mk (U.map p))
      (Over.mk (pullback.snd pointedSpacesProjection F)))
    (x : C _⦋0⦌)
    (hx : IsEssentiallySmallSpace.{u} (pullback p (SSet.const x : Δ[0] ⟶ C))) :
    IsEssentiallySmallSpace.{u} (spaces.vertexEquiv (F.app (op ⦋0⦌) (ULift.up x))).obj := by
  let v : Δ[0] ⟶ C := SSet.const x
  let w := liftedVertex v
  let y := F.app (op ⦋0⦌) (ULift.up x)
  let Y := spaces.vertexEquiv y
  let t := pullback.snd pointedSpacesProjection F
  let : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
  let : (pullback p v).KanComplex := kanComplex_pullback_of_leftFibrations p hp v
  let : Y.obj.KanComplex := Y.property
  have hLift := (leftFibrations_ulift_iff p).2 hp
  have ht : leftFibrations t := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  obtain ⟨m, hm⟩ := exists_covariantHEquivalence_of_zigzag hLift hF
  have hmw : simplicialGeometricWeakEquivalences ((Over.pullback w).map m).left :=
    simplicialGeometricWeakEquivalences_pullback_of_covariantHEquivalences m hLift ht hm w
  have hw : w ≫ F = SSet.const y := by
    rw [show w = SSet.const (ULift.up x : (U.obj C) _⦋0⦌) from liftedVertex_const x,
      SSet.const_comp]
  let e : pullback t w ≅ pointedSpaceFiber (spaces.ofKan Y) :=
    pullbackLeftPullbackSndIso pointedSpacesProjection F w ≪≫
      pullbackSymmetry pointedSpacesProjection (w ≫ F) ≪≫
      eqToIso (congrArg (fun f : (Δ[0] : SSet.{u + 2}) ⟶ spaces.{u + 1} ↦
        pullback f pointedSpacesProjection) hw) ≪≫
      eqToIso (congrArg pointedSpaceFiber (spaces.ofKan_vertexEquiv y).symm)
  have h₀ := (isEssentiallySmallSpace_ulift_iff.{u, u + 1} (pullback p v)).2 hx
  have h₁ := essentiallySmallSpace_of_geometricEquivalence (simplicialGeometricWeakEquivalences.of_isIso
    (isPullback_liftedVertex p v).isoPullback.hom) h₀
  have h₂ := essentiallySmallSpace_of_geometricEquivalence (simplicialGeometricWeakEquivalences.of_isIso e.hom)
    (essentiallySmallSpace_of_geometricEquivalence hmw h₁)
  obtain ⟨mInv, hInv₁, hInv₂⟩ := liftedSpaceToPointedFiber_inverse Y
  have hInv : simplicialGeometricWeakEquivalences mInv :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse ⟨liftedSpaceToPointedFiber Y, hInv₂, hInv₁⟩
  exact (isEssentiallySmallSpace_ulift_iff.{u, u + 1} Y.obj).1
    (essentiallySmallSpace_of_geometricEquivalence hInv h₂)

set_option backward.isDefEq.respectTransparency false in
private theorem covariantZigzag_of_liftedSmallBase
    {E T C : SSet.{u + 1}} {p : E ⟶ C} {q : T ⟶ C}
    (hp : leftFibrations p) (hq : leftFibrations q)
    (h : LeftFibrationCovariantZigzag (Over.mk (U.map p)) (Over.mk (U.map q))) :
    LeftFibrationCovariantZigzag (Over.mk p) (Over.mk q) := by
  obtain ⟨m, hm⟩ := exists_covariantHEquivalence_of_zigzag ((leftFibrations_ulift_iff p).2 hp) h
  let l := fullyFaithfulSSetULift.preimage m.left
  have hl : U.map l = m.left := fullyFaithfulSSetULift.map_preimage m.left
  let m₀ : Over.mk p ⟶ Over.mk q := Over.homMk l (by
    apply fullyFaithfulSSetULift.map_injective
    rw [Functor.map_comp, hl]
    exact m.w)
  refine LeftFibrationCovariantZigzag.of_vertexFibres m₀ hp hq fun v ↦ ?_
  let w := liftedVertex v
  let eP := (isPullback_liftedVertex p v).isoPullback
  let eQ := (isPullback_liftedVertex q v).isoPullback
  let a : pullback p v ⟶ pullback q v := ((Over.pullback v).map m₀).left
  let b : pullback (U.map p) w ⟶ pullback (U.map q) w := ((Over.pullback w).map m).left
  have ha₁ : a ≫ pullback.fst q v = pullback.fst p v ≫ l := pullback.lift_fst _ _ _
  have ha₂ : a ≫ pullback.snd q v = pullback.snd p v := pullback.lift_snd _ _ _
  have hb₁ : b ≫ pullback.fst (U.map q) w = pullback.fst (U.map p) w ≫ m.left := pullback.lift_fst _ _ _
  have hb₂ : b ≫ pullback.snd (U.map q) w = pullback.snd (U.map p) w := pullback.lift_snd _ _ _
  have hComp : eP.hom ≫ b = U.map a ≫ eQ.hom := by
    apply pullback.hom_ext
    · calc
        (eP.hom ≫ b) ≫ _ = U.map (pullback.fst p v) ≫ m.left := by
          rw [Category.assoc, hb₁, ← Category.assoc, (isPullback_liftedVertex p v).isoPullback_hom_fst]
        _ = U.map (pullback.fst p v ≫ l) := by rw [Functor.map_comp, hl]
        _ = (U.map a ≫ eQ.hom) ≫ _ := by
          rw [Category.assoc, (isPullback_liftedVertex q v).isoPullback_hom_fst, ← Functor.map_comp, ha₁]
    · calc
        (eP.hom ≫ b) ≫ _ =
            U.map (pullback.snd p v) ≫ (uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom := by
          rw [Category.assoc, hb₂, (isPullback_liftedVertex p v).isoPullback_hom_snd]
        _ = (U.map a ≫ eQ.hom) ≫ _ := by
          rw [Category.assoc, (isPullback_liftedVertex q v).isoPullback_hom_snd,
            ← Category.assoc, ← Functor.map_comp, ha₂]
  have hb : simplicialGeometricWeakEquivalences b :=
    simplicialGeometricWeakEquivalences_pullback_of_covariantHEquivalences m
      ((leftFibrations_ulift_iff p).2 hp) ((leftFibrations_ulift_iff q).2 hq) hm w
  have hc : simplicialGeometricWeakEquivalences (eP.hom ≫ b) :=
    (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso eP.hom b).2 hb
  rw [hComp, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso] at hc
  exact (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).1 hc

set_option backward.isDefEq.respectTransparency false in
/-- A strict diagram of left fibrations with essentially small strict fibres has one
coherent classifying map in the original universe. It classifies the selected whole
relative nerve after lifting and keeps the comparisons at the original degrees. -/
theorem exists_smallCoherentCovariantDiagramClassifier_of_smallFibres
    {C : SSet.{u + 1}} {D : Type (u + 1)} [SmallCategory D]
    (F : D ⥤ Over C) (hF : ∀ d, leftFibrations (F.obj d).hom)
    (hSmall : ∀ (d : D) (x : C _⦋0⦌),
      IsEssentiallySmallSpace.{u} (pullback (F.obj d).hom (SSet.const x : Δ[0] ⟶ C))) :
    ∃ c : C ⊗ nerve D ⟶ spaces.{u},
      (∃ (G : D ⥤ Over C) (η : F ⟶ G), (∀ d, covariantHEquivalences C (η.app d)) ∧
        leftFibrations (relativeNerveOverProjection G) ∧
        let U := SSet.uliftFunctor.{u + 2, u + 1}
        LeftFibrationCovariantZigzag (Over.mk (U.map (relativeNerveOverProjection G)))
          (Over.mk (pullback.snd pointedSpacesProjection (U.map c ≫ spacesValueUniverseLift.{u})))) ∧
      ∀ d,
        let c' := lift (𝟙 C) (SSet.const (nerveEquiv.symm d)) ≫ c
        LeftFibrationCovariantZigzag (F.obj d) (Over.mk (pullback.snd pointedSpacesProjection c')) := by
  let j (d : D) : C ⟶ C ⊗ nerve D := lift (𝟙 C) (SSet.const (nerveEquiv.symm d))
  obtain ⟨G, η, hη, hG, hTotal, hQ⟩ := exists_coherentCovariantDiagramClassifier F hF
  let Q := smallLeftFibrationDiagram (relativeNerveOverProjection G)
  have hValues (z : (C ⊗ nerve D) _⦋0⦌) :
      IsEssentiallySmallSpace.{u} (spaces.vertexEquiv (Q.app (op ⦋0⦌) (ULift.up z))).obj := by
    obtain ⟨x, y⟩ := z
    obtain ⟨d, rfl⟩ := nerveVertex_surjective y
    have hJ : (U.map (j d)).app (op ⦋0⦌) (ULift.up x) = ULift.up (x, nerveVertex d) := by
      have hconst : (SSet.const (X := C) (nerveVertex d)).app (op ⦋0⦌) x = nerveVertex d := by
        change (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (nerveVertex d) = nerveVertex d
        rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
      change ULift.up (x, (SSet.const (X := C) (nerveVertex d)).app (op ⦋0⦌) x) = _
      rw [hconst]
    have h := essentiallySmall_classifierValue (hF d) (U.map (j d) ≫ Q) (hQ d) x (hSmall d x)
    change IsEssentiallySmallSpace.{u}
      (spaces.vertexEquiv (Q.app (op ⦋0⦌) ((U.map (j d)).app (op ⦋0⦌) (ULift.up x)))).obj at h
    rw [hJ] at h
    exact h
  obtain ⟨c, hc⟩ := exists_smallSpaceFactorization_of_essentiallySmall Q hValues
  refine ⟨c, ⟨G, η, hη, hG, Relation.EqvGen.trans _ _ _ hTotal
    (pointedSpacesPullback_zigzag_of_areHomotopic hc.symm)⟩, fun d ↦ ?_⟩
  let c' := j d ≫ c
  have hComp : AreHomotopic (U.map c' ≫ spacesValueUniverseLift.{u}) (U.map (j d) ≫ Q) := by
    rw [Functor.map_comp, Category.assoc]
    exact hc.comp_left (U.map (j d))
  have hLeft : leftFibrations (pullback.snd pointedSpacesProjection c') :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  have hIso := LeftFibrationCovariantZigzag.of_iso (pointedSpacesValueUniverseLiftPullbackIso c')
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  have hComparison := Relation.EqvGen.trans _ _ _ hIso
    (pointedSpacesPullback_zigzag_of_areHomotopic hComp)
  have hLift := Relation.EqvGen.trans _ _ _ (hQ d) (Relation.EqvGen.symm _ _ hComparison)
  exact covariantZigzag_of_liftedSmallBase (hF d) hLeft hLift

private theorem essentiallySmall_space_opposite {A : SSet.{u + 1}}
    (hA : IsEssentiallySmallSpace.{u} A) : IsEssentiallySmallSpace.{u} A.op := by
  obtain ⟨K, hK, hKan, f, hf⟩ := hA
  let : K.KanComplex := hKan
  exact ⟨K.op, (fun d ↦ small_of_injective (SSet.opObjEquiv (n := d) (X := K)).injective),
    kanComplex_op, SSet.opFunctor.map f, (simplicialGeometricWeakEquivalences_opFunctor_map_iff f).2 hf⟩

set_option backward.isDefEq.respectTransparency false in
/-- The small strict fibres of one actual Cartesian index give a coherent
classifier of its relative degree cores over the opposite site. -/
theorem exists_smallCoherentCovariantClassifier_relativeDiagramDegreeCores_of_smallFibres
    {E B : SSet.{u + 1}} {q : E ⟶ B} (hq : IsCartesianFibration q)
    (hSmall : ∀ (n : SimplexCategory) (b : Δ[0] ⟶ B),
      IsEssentiallySmallSpace.{u} (pullback (relativeDiagramCoreBase q (stdSimplex.obj n)) b)) :
    let D := (AsSmall.{u + 1} SimplexCategory)ᵒᵖ
    ∃ c : B.op ⊗ nerve D ⟶ spaces.{u}, ∀ d,
      let c' := lift (𝟙 B.op) (SSet.const (nerveEquiv.symm d)) ≫ c
      LeftFibrationCovariantZigzag ((relativeDiagramDegreeCoresOverOpposite hq).obj d)
        (Over.mk (pullback.snd pointedSpacesProjection c')) := by
  intro D
  let F := relativeDiagramDegreeCoresOverOpposite hq
  have hLeft (d : D) : leftFibrations (F.obj d).hom := by
    change leftFibrations (opFunctor.map
      (relativeDiagramCoreBase q (stdSimplex.obj (AsSmall.down.obj d.unop))))
    exact (rightFibrations_iff_op_leftFibrations _).1 ((isRightFibration_iff_rightFibrations _).1
      (isRightFibration_relativeDiagramCoreBase hq _))
  have hSmallOp (d : D) (x : B.op _⦋0⦌) :
      IsEssentiallySmallSpace.{u} (pullback (F.obj d).hom (SSet.const x : Δ[0] ⟶ B.op)) := by
    let n := AsSmall.down.obj d.unop
    let p := relativeDiagramCoreBase q (stdSimplex.obj n)
    let b := SSet.const (X := (Δ[0] : SSet.{u + 1})) (SSet.opObjEquiv x)
    have h := essentiallySmall_space_opposite (hSmall n b)
    have hIso : (pullback p b).op ≅ pullback (opFunctor.map p) (SSet.const x : Δ[0] ⟶ B.op) := by
      simpa only [Equiv.symm_apply_apply] using opFiberIso p (SSet.opObjEquiv x)
    exact essentiallySmallSpace_of_geometricEquivalence (simplicialGeometricWeakEquivalences.of_isIso hIso.hom) h
  obtain ⟨c, -, hc⟩ := exists_smallCoherentCovariantDiagramClassifier_of_smallFibres F hLeft hSmallOp
  exact ⟨c, hc⟩

/-- The original classified Cartesian index has its single coherent relative
degree classifier in the original spaces universe. -/
theorem exists_smallCoherentCovariantClassifier_relativeDiagramDegreeCores_of_classified
    {E B : SSet.{u + 1}} [B.Quasicategory] {q : E ⟶ B}
    {χ : B ⟶ ambientOppositeCatInfinity.{u}} (hq : ClassifiesLargeCartesianFibration q χ) :
    let D := (AsSmall.{u + 1} SimplexCategory)ᵒᵖ
    ∃ c : B.op ⊗ nerve D ⟶ spaces.{u}, ∀ d,
      let c' := lift (𝟙 B.op) (SSet.const (nerveEquiv.symm d)) ≫ c
      LeftFibrationCovariantZigzag ((relativeDiagramDegreeCoresOverOpposite hq.1).obj d)
        (Over.mk (pullback.snd pointedSpacesProjection c')) :=
  exists_smallCoherentCovariantClassifier_relativeDiagramDegreeCores_of_smallFibres hq.1 fun n b ↦
    isEssentiallySmallSpace_relativeDiagramCoreDegreeFiber_of_classified hq n.len b

/-- A classified original index and its actual pointed family have a coherent
classifier of their pointed total's degree cores without supplied degree classifiers. -/
theorem exists_smallCoherentCovariantClassifier_pointedRelativeDiagramDegreeCores
    {T E B : SSet.{u + 1}} [B.Quasicategory] {g : T ⟶ E} {q : E ⟶ B}
    {χ : B ⟶ ambientOppositeCatInfinity.{u}} (hq : ClassifiesLargeCartesianFibration q χ)
    (hg : IsRightFibration g)
    {a : T.op ⟶ simplicialUndercategory (onePointSpaceVertex.{u})}
    {F : E.op ⟶ spaces.{u}}
    (hF : IsPullback a (opFunctor.map g) pointedSpacesProjection F) :
    let D := (AsSmall.{u + 1} SimplexCategory)ᵒᵖ
    let hp := isCartesianFibration_comp hg.isCartesianFibration hq.1
    ∃ c : B.op ⊗ nerve D ⟶ spaces.{u}, ∀ d,
      let c' := lift (𝟙 B.op) (SSet.const (nerveEquiv.symm d)) ≫ c
      LeftFibrationCovariantZigzag ((relativeDiagramDegreeCoresOverOpposite hp).obj d)
        (Over.mk (pullback.snd pointedSpacesProjection c')) :=
  exists_smallCoherentCovariantClassifier_relativeDiagramDegreeCores_of_smallFibres
    (isCartesianFibration_comp hg.isCartesianFibration hq.1) fun n b ↦
      isEssentiallySmallSpace_pointedRelativeDiagramCoreDegreeFiber hq hg hF n.len b

end
end HigherToposTheory

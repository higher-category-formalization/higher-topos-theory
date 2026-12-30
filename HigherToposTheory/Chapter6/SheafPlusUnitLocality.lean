module

import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
import all LeanFormalizations.Quasicategories.OvercategoryOpposite
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import all HigherToposTheory.Chapter5.PresheafAmbient
import HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter6.RepresentableSubobjects
public import HigherToposTheory.Chapter6.SheafPlusUnit
import all HigherToposTheory.Chapter6.SheafPlusUnit
/-!
# Locality on the original covering sieve

A sheaf for the actual covering monomorphisms carries the canonical opposite
diagram of a covering sieve into a limit cone. This is the local-value step
in HTT Lemma 6.2.2.14.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod
universe u v
namespace HigherToposTheory.CoveringSievePlus
noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_reparametrize {K K' D : SSet.{u}} [D.Quasicategory]
    (e : simplicialLeftCone K' ≅ simplicialLeftCone K) (a : K' ≅ K)
    (h : simplicialLeftConeDiagram.app K' ≫ e.hom = a.hom ≫ simplicialLeftConeDiagram.app K)
    (q : simplicialLeftCone K ⟶ D) :
    IsLimitDiagram (e.hom ≫ q) ↔ IsLimitDiagram q := by
  refine (isLimitDiagram_iff_representableSectionRestriction (e.hom ≫ q)).trans ?_
  refine Iff.trans ?_ (isLimitDiagram_iff_representableSectionRestriction q).symm
  refine forall_congr' fun x ↦ ?_
  let p := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)
  have hp := (isLeftFibration_iff_leftFibrations p).1 (isLeftFibration_simplicialUndercategoryProjection _)
  rw [LocalEquivalences.geometric_restrict_iff_of_left hp, LocalEquivalences.geometric_restrict_iff_of_left hp]
  exact (LocalEquivalences.geometric_restrict_reparametrize p q e a _ _ h).symm

set_option backward.isDefEq.respectTransparency false in
private def oppositeRightConeReparam {K K' : SSet.{u}}
    (e : simplicialRightCone K' ≅ simplicialRightCone K) :
    simplicialLeftCone K'.op ≅ simplicialLeftCone K.op :=
  (oppositeUnderJoinSimplexIso K' ⦋0⦌).symm ≪≫ SSet.opFunctor.mapIso e ≪≫
    oppositeUnderJoinSimplexIso K ⦋0⦌

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeRightConeReparam_base {K K' : SSet.{u}}
    (e : simplicialRightCone K' ≅ simplicialRightCone K) (a : K' ≅ K)
    (h : simplicialRightConeDiagram.app K' ≫ e.hom = a.hom ≫ simplicialRightConeDiagram.app K) :
    simplicialLeftConeDiagram.app K'.op ≫ (oppositeRightConeReparam e).hom =
      (SSet.opFunctor.mapIso a).hom ≫ simplicialLeftConeDiagram.app K.op := by
  change LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
    ((oppositeUnderJoinSimplexIso K' ⦋0⦌).inv ≫ _) = _
  rw [← oppositeUnderJoinSimplexIso_fixed K' ⦋0⦌, Category.assoc, Iso.hom_inv_id_assoc]
  change _ ≫ SSet.opFunctor.map e.hom ≫ _ = _
  change LeanFormalizations.Quasicategories.simplicialJoinInl K' Δ[0] ≫ e.hom =
    a.hom ≫ LeanFormalizations.Quasicategories.simplicialJoinInl K Δ[0] at h
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc,
    oppositeUnderJoinSimplexIso_fixed]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeRightConeReparam_diagram {K K' D : SSet.{u}}
    (e : simplicialRightCone K' ≅ simplicialRightCone K) (q : simplicialRightCone K ⟶ D) :
    (oppositeRightConeReparam e).hom ≫ oppositeCoconeDiagram q =
      oppositeCoconeDiagram (e.hom ≫ q) := by
  simp only [oppositeRightConeReparam, oppositeCoconeDiagram, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def liftLeftConeReparam {K K' : SSet.{u}}
    (e : simplicialLeftCone K' ≅ simplicialLeftCone K) :
    simplicialLeftCone ((SSet.uliftFunctor.{v,u}).obj K') ≅
      simplicialLeftCone ((SSet.uliftFunctor.{v,u}).obj K) :=
  (liftLeftConeIso.{u,v} K').symm ≪≫ (SSet.uliftFunctor.{v,u}).mapIso e ≪≫ liftLeftConeIso.{u,v} K

set_option backward.isDefEq.respectTransparency false in
private theorem liftLeftConeReparam_base {K K' : SSet.{u}}
    (e : simplicialLeftCone K' ≅ simplicialLeftCone K) (a : K' ≅ K)
    (h : simplicialLeftConeDiagram.app K' ≫ e.hom = a.hom ≫ simplicialLeftConeDiagram.app K) :
    simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{v,u}).obj K') ≫ (liftLeftConeReparam.{u,v} e).hom =
      ((SSet.uliftFunctor.{v,u}).mapIso a).hom ≫
        simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{v,u}).obj K) := by
  change _ ≫ ((liftLeftConeIso.{u,v} K').inv ≫ _) = _
  rw [← liftLeftConeIso_inclusion, Category.assoc, Iso.hom_inv_id_assoc]
  change _ ≫ (SSet.uliftFunctor.{v,u}).map e.hom ≫ _ = _
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc,
    liftLeftConeIso_inclusion]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem liftLeftConeReparam_diagram {K K' D : SSet.{u}}
    (e : simplicialLeftCone K' ≅ simplicialLeftCone K) (q : simplicialLeftCone K ⟶ D) :
    (liftLeftConeReparam.{u,v} e).hom ≫
        ((liftLeftConeIso.{u,v} K).inv ≫ (SSet.uliftFunctor.{v,u}).map q) =
      (liftLeftConeIso.{u,v} K').inv ≫ (SSet.uliftFunctor.{v,u}).map (e.hom ≫ q) := by
  simp only [liftLeftConeReparam, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]



set_option backward.isDefEq.respectTransparency false in
private theorem representedBy_classifies {C : SSet.{u}} [C.Quasicategory] (G : C _⦋0⦌) :
    LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const (ULift.up (SSet.opObjEquiv.symm G)) :
          (Δ[0] : SSet.{u+1}) ⟶ (SSet.uliftFunctor.{u+1,u}).obj C.op)))
      (Over.mk (pullback.snd pointedSpacesProjection (LocalEquivalences.representedBy G))) := by
  let X := (SSet.uliftFunctor.{u+1,u}).obj C.op
  let A := C.op
  let a : A _⦋0⦌ := SSet.opObjEquiv.symm G
  let j := printedYonedaEmbedding A
  let P := Over.mk (simplicialUndercategoryProjection
    (SSet.const (ULift.up a) : (Δ[0] : SSet.{u+1}) ⟶ X))
  let Q := Over.mk (simplicialUndercategoryProjection
    (SSet.const (printedYonedaVertex a) : (Δ[0] : SSet.{u+1}) ⟶ printedPresheaves A))
  let E := evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u}
  let : A.Quasicategory := quasicategory_op
  let : X.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  have h := pointUnderComparison_pullback_zigzag j (ULift.up a) (𝟙 X) (fun x ↦ by
    apply simplicialGeometricWeakEquivalences_of_homotopyInverse
    exact (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap j).1
      (printedYonedaEmbedding_isFullyFaithful (A := A)) _ _)
  have hP := leftFibrations_pointUnder (C := X) (ULift.up a)
  have h₁ : LeftFibrationCovariantZigzag P ((Over.pullback j).obj Q) := by
    have hi : LeftFibrationCovariantZigzag P ((Over.pullback (𝟙 X)).obj P) :=
      LeftFibrationCovariantZigzag.of_iso ((Over.pullbackId (X := X)).app P).symm
        (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hP)
    exact Relation.EqvGen.trans _ _ _ hi
      (castZigzagPullbackTarget (Category.id_comp j) _ _ h)
  have h₂ := zigzag_pullback j (printedYonedaEvaluation_corepresentable a)
  let sq := (IsPullback.of_hasPullback (pullback.snd pointedSpacesProjection E) j).paste_horiz
    (IsPullback.of_hasPullback pointedSpacesProjection E)
  have h₃ : LeftFibrationCovariantZigzag
      ((Over.pullback j).obj (Over.mk (pullback.snd pointedSpacesProjection E)))
      (Over.mk (pullback.snd pointedSpacesProjection (j ≫ E))) :=
    LeftFibrationCovariantZigzag.of_iso (Over.isoMk sq.isoPullback sq.isoPullback_hom_snd)
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  exact Relation.EqvGen.trans _ _ _ h₁ (Relation.EqvGen.trans _ _ _ h₂ h₃)

set_option backward.isDefEq.respectTransparency false in
private theorem valueLift_isLimit_iff {K : SSet.{u+1}} (q : simplicialLeftCone K ⟶ spaces.{u}) :
    IsLimitDiagram ((liftLeftConeIso.{u+1,u+2} K).inv ≫
      (SSet.uliftFunctor.{u+2,u+1}).map q ≫ spacesValueUniverseLift) ↔ IsLimitDiagram q := by
  let V := SSet.uliftFunctor.{u+2,u+1}
  let e := liftLeftConeIso.{u+1,u+2} K
  let p := pullback.snd pointedSpacesProjection q
  let q' := e.inv ≫ V.map q ≫ spacesValueUniverseLift
  have hp : leftFibrations p := leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    leftFibrations_pointedSpacesProjection
  let P := pointedSpacesValueUniverseLiftPullbackIso q
  have hh := ((Over.forget _).mapIso P).hom
  have hq' : IsPullback ((Over.forget _).mapIso P).hom
      (uliftLeftConeProjection.{u+1,u+2} p)
      (pullback.snd pointedSpacesProjection (V.map q ≫ spacesValueUniverseLift)) e.inv := by
    apply (IsPullback.of_horiz_isIso ⟨?_⟩)
    rw [uliftLeftConeProjection, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact P.hom.w
  let r := pullback.snd pointedSpacesProjection q'
  have hSquare := hq'.paste_horiz
    (IsPullback.of_hasPullback pointedSpacesProjection (V.map q ≫ spacesValueUniverseLift))
  have hLarge : LeftFibrationCovariantZigzag
      (Over.mk (uliftLeftConeProjection.{u+1,u+2} p)) (Over.mk r) :=
    LeftFibrationCovariantZigzag.of_iso
      (Over.isoMk hSquare.isoPullback hSquare.isoPullback_hom_snd)
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  exact (isLimitDiagram_iff_classifiedSectionRestriction_native.{u+1,u+1} q' p hp hLarge).trans
    (isLimitDiagram_iff_classifiedSectionRestriction q p (Relation.EqvGen.refl _)).symm


private theorem classifier_zigzag_restrict {X Y : SSet.{u+1}} {P : Over Y} {F : Y ⟶ spaces.{u}}
    (b : X ⟶ Y)
    (h : LeftFibrationCovariantZigzag P (Over.mk (pullback.snd pointedSpacesProjection F))) :
    LeftFibrationCovariantZigzag ((Over.pullback b).obj P)
      (Over.mk (pullback.snd pointedSpacesProjection (b ≫ F))) := by
  let sq := (IsPullback.of_hasPullback (pullback.snd pointedSpacesProjection F) b).paste_horiz
    (IsPullback.of_hasPullback pointedSpacesProjection F)
  exact Relation.EqvGen.trans _ _ _ (zigzag_pullback b h)
    (LeftFibrationCovariantZigzag.of_iso (Over.isoMk sq.isoPullback sq.isoPullback_hom_snd)
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection))

set_option backward.isDefEq.respectTransparency false in
private theorem printedCovariantYoneda_classifies {C : SSet.{u}} [C.Quasicategory] (G : C _⦋0⦌) :
    LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const (ULift.up G) : (Δ[0] : SSet.{u+1}) ⟶ (SSet.uliftFunctor.{u+1,u}).obj C)))
      (Over.mk (pullback.snd pointedSpacesProjection (printedCovariantYonedaRestriction G))) := by
  let : ((SSet.uliftFunctor.{u+1,u}).obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (fixedSource_zigzag_pointUnder (C := (SSet.uliftFunctor.{u+1,u}).obj C) (ULift.up G)))
    (fixedSource_classifiedBy_covariantYoneda G)

private abbrev restrictedPointUnder {A B : SSet.{u}} (b : A ⟶ B) (z : B _⦋0⦌) : Over A :=
  (Over.pullback b).obj (Over.mk (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) z)))

private theorem restrictedPointUnder_iso_zigzag {A B D : SSet.{u}}
    [B.Quasicategory] [D.Quasicategory] (e : B ≅ D)
    (b : A ⟶ B) (z : B _⦋0⦌) (b' : A ⟶ D) (z' : D _⦋0⦌)
    (hb : b ≫ e.hom = b') (hz : e.hom.app (op ⦋0⦌) z = z') :
    LeftFibrationCovariantZigzag (restrictedPointUnder b z) (restrictedPointUnder b' z') := by
  rw [← hb, ← hz]
  apply pointUnderComparison_pullback_zigzag
  intro x
  let : IsIso (HigherToposTheory.rightMappingSpaceMap e.hom z (b.app (op ⦋0⦌) x)) :=
    isIso_rightMappingSpaceMap_of_iso e _ _
  exact simplicialGeometricWeakEquivalences.of_isIso _

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem representedYonedaSieve_zigzag
    (C : SSet.{u}) (G : (printedPresheaves C) _⦋0⦌) :
    let U := SSet.uliftFunctor.{u+1,u}
    let V := SSet.uliftFunctor.{u+2,u+1}
    let W := SSet.uliftFunctor.{u+1,u+1}
    let j := printedOppositeYonedaEmbedding C
    let e := uliftFunctorSelfIso (printedPresheaves C)
    let j' := j ≫ SSet.opFunctor.map e.inv
    LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd pointedSpacesProjection (V.map j' ≫
        LocalEquivalences.representedBy (ULift.up.{u+1} G : (W.obj (printedPresheaves C)) _⦋0⦌))))
      (Over.mk (pullback.snd pointedSpacesProjection
        (V.map ((functionSpaceVertexEquiv (U.obj C.op) spaces.{u}).symm G) ≫ spacesValueUniverseLift))) := by
  dsimp only
  let U := SSet.uliftFunctor.{u+1,u}
  let V := SSet.uliftFunctor.{u+2,u+1}
  let W := SSet.uliftFunctor.{u+1,u+1}
  let P := printedPresheaves C
  let e := uliftFunctorSelfIso P
  let e' := V.mapIso (SSet.opFunctor.mapIso e)
  let j := printedOppositeYonedaEmbedding C
  let b := V.map j
  let b' := V.map (j ≫ SSet.opFunctor.map e.inv)
  let z := SSet.opObjEquiv.symm G
  let G' : (W.obj P) _⦋0⦌ := ULift.up G
  let z' := SSet.opObjEquiv.symm G'
  let f := (functionSpaceVertexEquiv (U.obj C.op) spaces.{u}).symm G
  let : P.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : P.op.Quasicategory := quasicategory_op
  let : (W.obj P).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (W.obj P).op.Quasicategory := quasicategory_op
  let : (V.obj (W.obj P).op).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (V.obj P.op).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have h₁ := classifier_zigzag_restrict b' (representedBy_classifies G')
  have h₂ := classifier_zigzag_restrict b (printedCovariantYoneda_classifies z)
  have hb : b' ≫ e'.hom = b := by
    change V.map (j ≫ SSet.opFunctor.map e.inv) ≫ V.map (SSet.opFunctor.map e.hom) = _
    rw [← Functor.map_comp, Category.assoc, ← Functor.map_comp, e.inv_hom_id]
    have hid := SSet.opFunctor.map_id P
    rw [hid, Category.comp_id]
  have hz : e'.hom.app (op ⦋0⦌) (ULift.up z') = ULift.up z := rfl
  have h₃ := restrictedPointUnder_iso_zigzag e' b' (ULift.up z') b (ULift.up z) hb hz
  have h₄ := printedOppositeYonedaRepresentedDiagram_zigzag C f
  have hf : functionSpaceVertexEquiv (U.obj C.op) spaces.{u} f = G :=
    Equiv.apply_symm_apply _ _
  change LeftFibrationCovariantZigzag
    (Over.mk (pullback.snd pointedSpacesProjection (b ≫
      printedCovariantYonedaRestriction (SSet.opObjEquiv.symm (functionSpaceVertexEquiv _ _ f)))))
    (Over.mk (pullback.snd pointedSpacesProjection (V.map f ≫ spacesValueUniverseLift))) at h₄
  rw [hf] at h₄
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h₁)
    (Relation.EqvGen.trans _ _ _ h₃ (Relation.EqvGen.trans _ _ _ h₂ h₄))

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_iff_of_global_classifier_zigzag {X K : SSet.{u+1}}
    {F G : X ⟶ spaces.{u}} (q : simplicialLeftCone K ⟶ X)
    (h : LeftFibrationCovariantZigzag (Over.mk (pullback.snd pointedSpacesProjection F))
      (Over.mk (pullback.snd pointedSpacesProjection G))) :
    IsLimitDiagram (q ≫ F) ↔ IsLimitDiagram (q ≫ G) := by
  have hq := classifier_zigzag_restrict q h
  have hr := classifier_zigzag_restrict q (Relation.EqvGen.refl (Over.mk (pullback.snd pointedSpacesProjection F)))
  exact (isLimitDiagram_iff_classifiedSectionRestriction (q ≫ F) _ hr).trans
    (isLimitDiagram_iff_classifiedSectionRestriction (q ≫ G) _ hq).symm



set_option backward.isDefEq.respectTransparency false in
private theorem sharedOverProbe_right {K A : SSet.{u}} (p : K ⟶ A) (n : SimplexCategory)
    (k : SSet.stdSimplex.obj n ⟶ leftJoinExtensions p) :
    (((simplicialJoinUnderRightAdjunction K).homEquiv (SSet.stdSimplex.obj n) (Under.mk p)).symm k).right =
      (SSet.yonedaEquiv k).right := by
  let e := (simplicialJoinUnderRightAdjunction K).homEquiv (SSet.stdSimplex.obj n) (Under.mk p)
  have h := simplicialJoinUnderRight_homEquiv_app_right (e.symm k) (op n)
    (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj n)))
  have he : e (e.symm k) = k := e.apply_symm_apply k
  change ((e (e.symm k)).app _ (SSet.yonedaEquiv (𝟙 _))).right = _ at h
  rw [he, Equiv.symm_apply_apply, ← prod_id] at h
  have hm := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id
    (SSet.stdSimplex.obj n, K)
  change (SSet.yonedaEquiv k).right =
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (SSet.stdSimplex.obj n, K)) ≫
      (e.symm k).right at h
  rw [hm, Category.id_comp] at h
  exact h.symm

private theorem bookShared_overSimplex {K A : SSet.{u}} (p : K ⟶ A) (n : SimplexCategory)
    (x : (simplicialOvercategory p).obj (op n)) :
    ((simplicialOvercategoryIsoShared p).hom.app (op n) x).right =
      (simplicialOvercategorySimplexEquiv p n x).val := by
  let k := SSet.yonedaEquiv.symm x
  have h := simplicialOvercategoryIsoShared_homEquiv p k
  have hr := sharedOverProbe_right p n
    (show SSet.stdSimplex.obj n ⟶ leftJoinExtensions p from k ≫ (simplicialOvercategoryIsoShared p).hom)
  replace h := hr.symm.trans h
  dsimp only [k] at h
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    simplicialOvercategoryHomEquiv_stdSimplex, simplicialOvercategoryStdHomEquiv,
    Equiv.trans_apply, Equiv.apply_symm_apply] at h
  exact h

private theorem sharedSliceRight_transport {K A : SSet.{u}} {p q : K ⟶ A} (h : p = q)
    (d : SimplexCategoryᵒᵖ) (x : (leftJoinExtensions p).obj d) :
    ((eqToIso (congrArg leftJoinExtensions h)).hom.app d x).right = x.right := by
  subst q
  rfl

private theorem uliftSharedExtensionsRight {K A : SSet.{u}} (p : K ⟶ A) (d : SimplexCategoryᵒᵖ)
    (x : (leftJoinExtensions p).obj d) :
    ((uliftLeftJoinExtensionsIso.{u, v} p).hom.app d (ULift.up x)).right =
      (uliftStdJoinIso.{u,v} d.unop K).inv ≫ (SSet.uliftFunctor.{v,u}).map x.right := by
  change ((LeanFormalizations.Quasicategories.uliftLeftJoinExtensionsEquiv.{u,v} p d.unop) (ULift.up x)).right = _
  unfold LeanFormalizations.Quasicategories.uliftLeftJoinExtensionsEquiv
  change (uliftStdJoinIso.{u,v} d.unop K).inv ≫ (SSet.uliftFunctor.{v,u}).map x.right ≫ 𝟙 _ = _
  rw [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem uliftSharedPointRight {A : SSet.{u}} (a : A _⦋0⦌) (d : SimplexCategoryᵒᵖ)
    (x : (leftJoinExtensions (SSet.const (X := Δ[0]) a)).obj d) :
    ((uliftPointOvercategoryIso.{u,v} a).hom.app d (ULift.up x)).right =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 _ ×ₘ (uliftStdIso.{u,v} ⦋0⦌).inv) ≫
      (uliftStdJoinIso.{u,v} d.unop (Δ[0] : SSet.{u})).inv ≫
        (SSet.uliftFunctor.{v,u}).map x.right := by
  unfold uliftPointOvercategoryIso
  simp only [Iso.trans_hom, NatTrans.comp_app, CategoryTheory.types_comp_apply, asIso_hom,
    ]
  rw [sharedSliceRight_transport (LeanFormalizations.Quasicategories.uliftPoint_diagram_eq.{u,v} a)]
  change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (𝟙 _ ×ₘ (uliftStdIso.{u,v} ⦋0⦌).inv) ≫
    (((uliftLeftJoinExtensionsIso.{u,v} _).hom.app d (ULift.up x))).right = _
  rw [uliftSharedExtensionsRight]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pointSliceLiftSimplex_right {A : SSet.{u}} (a : A _⦋0⦌) (d : SimplexCategoryᵒᵖ)
    (x : (simplicialOvercategory (SSet.const (X := Δ[0]) a)).obj d) :
    (simplicialOvercategorySimplexEquiv (SSet.const (X := Δ[0]) (ULift.up.{v} a)) d.unop
        ((RepresentableSubobjects.pointSliceLiftIso.{u,v} a).hom.app d (ULift.up x))).val =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 _ ×ₘ (uliftStdIso.{u,v} ⦋0⦌).inv) ≫
      (uliftStdJoinIso.{u,v} d.unop (Δ[0] : SSet.{u})).inv ≫
        (SSet.uliftFunctor.{v,u}).map (simplicialOvercategorySimplexEquiv (SSet.const (X := Δ[0]) a) d.unop x).val := by
  cases d with | op d =>
  rw [← bookShared_overSimplex]
  let b : ((SSet.uliftFunctor.{v,u}).obj A) _⦋0⦌ := ULift.up a
  let p := (SSet.const (X := Δ[0]) b)
  let j : RepresentableSubobjects.pointSlice b ⟶ leftJoinExtensions p :=
    (simplicialOvercategoryIsoShared p).hom
  have hj : (RepresentableSubobjects.pointSliceLiftIso.{u,v} a).hom ≫ j =
    (SSet.uliftFunctor.{v,u}).map (simplicialOvercategoryIsoShared (SSet.const (X := Δ[0]) a)).hom ≫
      (uliftPointOvercategoryIso.{u,v} a).hom := by
    unfold j p b RepresentableSubobjects.pointSliceLiftIso
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Functor.mapIso_hom]
  change (((RepresentableSubobjects.pointSliceLiftIso.{u,v} a).hom ≫ j).app
    (op d) (ULift.up x)).right = _
  rw [hj]
  change ((uliftPointOvercategoryIso.{u,v} a).hom.app (op d)
    (ULift.up ((simplicialOvercategoryIsoShared _).hom.app (op d) x))).right = _
  rw [uliftSharedPointRight, bookShared_overSimplex]


open LeanFormalizations.Quasicategories (uliftJoinIso uliftJoinIso_naturality uliftJoinIso_inr) in
set_option backward.isDefEq.respectTransparency false in
private def uliftRightConeIso (K : SSet.{u}) :
    (SSet.uliftFunctor.{v,u}).obj
      (LeanFormalizations.Quasicategories.simplicialJoin K (Δ[0] : SSet.{u})) ≅
        LeanFormalizations.Quasicategories.simplicialJoin ((SSet.uliftFunctor.{v,u}).obj K) Δ[0] :=
  uliftJoinIso K Δ[0] ≪≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
      ((Iso.refl _).prod (uliftStdIso.{u,v} ⦋0⦌))

set_option backward.isDefEq.respectTransparency false in
private theorem uliftRightConeIso_point (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoinInr ((SSet.uliftFunctor.{v,u}).obj K) Δ[0] ≫ (uliftRightConeIso.{u,v} K).inv =
      (uliftStdIso.{u,v} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{v,u}).map (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0]) := by
  apply (cancel_mono (uliftRightConeIso.{u,v} K).hom).1
  unfold uliftRightConeIso
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, Iso.trans_hom]
  change LeanFormalizations.Quasicategories.simplicialJoinInr _ _ =
    (uliftStdIso.{u,v} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{v,u}).map
      (LeanFormalizations.Quasicategories.simplicialJoinInr K _) ≫
      (LeanFormalizations.Quasicategories.uliftJoinIso K Δ[0]).hom ≫ _
  rw [← Category.assoc ((SSet.uliftFunctor.{v,u}).map _),
    LeanFormalizations.Quasicategories.uliftJoinIso_inr]
  rw [Functor.mapIso_hom]
  change _ = (uliftStdIso.{u,v} ⦋0⦌).inv ≫
    LeanFormalizations.Quasicategories.simplicialJoinInr ((SSet.uliftFunctor.{v,u}).obj K)
      ((SSet.uliftFunctor.{v,u}).obj (Δ[0] : SSet.{u})) ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 _ ×ₘ (uliftStdIso.{u,v} ⦋0⦌).hom)
  rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
    Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem uliftRightConeIso_probe {K : SSet.{u}} (d : SimplexCategory)
    (k : SSet.stdSimplex.obj d ⟶ K) :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (((uliftStdIso.{u,v} d).inv ≫ (SSet.uliftFunctor.{v,u}).map k) ×ₘ 𝟙 Δ[0]) ≫
        (uliftRightConeIso.{u,v} K).inv =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 _ ×ₘ (uliftStdIso.{u,v} ⦋0⦌).inv) ≫ (uliftStdJoinIso.{u,v} d Δ[0]).inv ≫
        (SSet.uliftFunctor.{v,u}).map
          (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (k ×ₘ 𝟙 Δ[0])) := by
  let F := SSet.uliftFunctor.{v,u}
  apply (cancel_mono (uliftRightConeIso.{u,v} K).hom).1
  simp only [Category.assoc, uliftRightConeIso, uliftStdJoinIso,
    Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv]
  have h := LeanFormalizations.Quasicategories.uliftJoinIso_naturality.{u,v}
    k (𝟙 (Δ[0] : SSet.{u}))
  rw [F.map_id] at h
  change _ =
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _ ≫
      (LeanFormalizations.Quasicategories.uliftJoinIso _ _).inv ≫
      (F.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (k ×ₘ 𝟙 _)) ≫
        (LeanFormalizations.Quasicategories.uliftJoinIso _ _).hom) ≫ _
  rw [h, ← Category.assoc (LeanFormalizations.Quasicategories.uliftJoinIso _ _).inv,
    Iso.inv_hom_id, Category.id_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.inv_hom_id,
    Category.comp_id]
  apply congrArg LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
  apply Prod.ext
  · change (uliftStdIso.{u,v} d).inv ≫ F.map k = 𝟙 _ ≫ (uliftStdIso.{u,v} d).inv ≫ F.map k ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  · change 𝟙 _ = (uliftStdIso.{u,v} ⦋0⦌).inv ≫ 𝟙 _ ≫ 𝟙 _ ≫ (uliftStdIso.{u,v} ⦋0⦌).hom
    rw [Category.id_comp, Category.id_comp, Iso.inv_hom_id]

set_option backward.isDefEq.respectTransparency false in
private theorem overProbe_simplex {W B : SSet.{u}} (r : (Δ[0] : SSet.{u}) ⟶ B) (m : W ⟶ simplicialOvercategory r)
      (n : SimplexCategory) (s : SSet.stdSimplex.obj n ⟶ W) :
      (simplicialOvercategorySimplexEquiv r n (m.app (op n) (SSet.yonedaEquiv s))).val =
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (s ×ₘ 𝟙 _) ≫
          (simplicialOvercategoryHomEquiv r W m).val := by
    rw [← SSet.yonedaEquiv_comp]
    have h := simplicialOvercategoryHomEquiv_naturality r s m
    rw [simplicialOvercategoryHomEquiv_stdSimplex, simplicialOvercategoryStdHomEquiv, Equiv.trans_apply] at h
    exact h

set_option backward.isDefEq.respectTransparency false in
private theorem pointSliceLift_probe {K A : SSet.{u}} (a : A _⦋0⦌)
    (k : K ⟶ RepresentableSubobjects.pointSlice a) :
    (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) (ULift.up.{v} a)) _
        ((SSet.uliftFunctor.{v,u}).map k ≫ (RepresentableSubobjects.pointSliceLiftIso.{u,v} a).hom)).val =
      (uliftRightConeIso.{u,v} K).inv ≫ (SSet.uliftFunctor.{v,u}).map
        (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) a) K k).val := by
  let F := SSet.uliftFunctor.{v,u}
  let a' : (F.obj A) _⦋0⦌ := ULift.up a
  let p := SSet.const (X := Δ[0]) a
  let p' := SSet.const (X := Δ[0]) a'
  let q := (simplicialOvercategoryHomEquiv p K k).val
  let q' : simplicialJoin (F.obj K) Δ[0] ⟶ F.obj A :=
    (uliftRightConeIso.{u,v} K).inv ≫ F.map q
  have ha : simplicialRightConePoint.app (F.obj K) ≫ q' = p' := by
    change LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
      ((uliftRightConeIso.{u,v} K).inv ≫ F.map q) = _
    rw [← Category.assoc, uliftRightConeIso_point, Category.assoc, ← Functor.map_comp]
    have hq := (simplicialOvercategoryHomEquiv p K k).property
    change LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0] ≫ q = p at hq
    rw [hq]
    exact LeanFormalizations.Quasicategories.uliftPoint_diagram_eq a
  suffices hh : F.map k ≫ (RepresentableSubobjects.pointSliceLiftIso.{u,v} a).hom =
      (simplicialOvercategoryHomEquiv p' (F.obj K)).symm ⟨q', ha⟩ by
    change (simplicialOvercategoryHomEquiv p' (F.obj K)
      (F.map k ≫ (RepresentableSubobjects.pointSliceLiftIso.{u,v} a).hom)).val = q'
    rw [hh, Equiv.apply_symm_apply]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨x⟩
  let t : SSet.stdSimplex.obj d.unop ⟶ K := SSet.yonedaEquiv.symm x
  let t' := (uliftStdIso.{u,v} d.unop).inv ≫ F.map t
  have ht : SSet.yonedaEquiv t = x := Equiv.apply_symm_apply _ _
  have ht' : SSet.yonedaEquiv t' = ULift.up x := by
    change ULift.up (SSet.yonedaEquiv t) = _
    rw [ht]
  obtain ⟨d⟩ := d
  apply (simplicialOvercategorySimplexEquiv p' d).injective
  apply Subtype.ext
  change (simplicialOvercategorySimplexEquiv p' d
      ((RepresentableSubobjects.pointSliceLiftIso.{u,v} a).hom.app (op d)
        (ULift.up (k.app (op d) x)))).val =
    (simplicialOvercategorySimplexEquiv p' d
      (((simplicialOvercategoryHomEquiv p' (F.obj K)).symm ⟨q', ha⟩).app (op d) (ULift.up x))).val
  rw [pointSliceLiftSimplex_right]
  have hp := overProbe_simplex p k d t
  rw [ht] at hp
  let m := (simplicialOvercategoryHomEquiv p' (F.obj K)).symm ⟨q', ha⟩
  have hp' := overProbe_simplex p' m d t'
  rw [ht'] at hp'
  change _ = (simplicialOvercategorySimplexEquiv p' d (m.app (op d) (ULift.up x))).val
  rw [hp, hp']
  dsimp only [m]
  rw [Equiv.apply_symm_apply]
  change _ = LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (t' ×ₘ 𝟙 Δ[0]) ≫ q'
  dsimp only [q', t']
  have hh := congrArg (· ≫ F.map q) (uliftRightConeIso_probe.{u,v} d t)
  rw [Category.assoc] at hh
  rw [hh]
  let r := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (t ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  let q₀ : LeanFormalizations.Quasicategories.simplicialJoin K (Δ[0] : SSet.{u}) ⟶ A := q
  have hcomp := F.map_comp r q₀
  change _ ≫ _ ≫ F.map (r ≫ q₀) = _ ≫ _ ≫ F.map r ≫ F.map q₀
  rw [hcomp]

open RepresentableSubobjects in
set_option backward.isDefEq.respectTransparency false in
private def liftSieveShapeIso {B : SSet.{u}} (S : InfinitySieve B) :
    liftShape.{u,u+1} (S.subcomplex : SSet.{u}) ≅ ((liftSieve.{u,u+1} S).subcomplex : SSet.{u+1}) := by
  have h (d : SimplexCategoryᵒᵖ) (x : B.obj d) :
      x ∈ S.subcomplex.obj d ↔ ULift.up (ULift.up x) ∈ (liftSieve.{u,u+1} S).subcomplex.obj d := Iff.rfl
  refine NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up (ULift.up x.down.down.val), (h d _).1 x.down.down.property⟩
      invFun := fun x ↦ ULift.up (ULift.up ⟨x.val.down.down, (h d _).2 x.property⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) ?_
  intro d e f
  rfl

open RepresentableSubobjects in
set_option backward.isDefEq.respectTransparency false in
private theorem liftSieveShapeIso_ι {B : SSet.{u}} (S : InfinitySieve B) :
    (liftSieveShapeIso S).hom ≫ (liftSieve.{u,u+1} S).subcomplex.ι =
      (SSet.uliftFunctor.{u+1,u+1}).map ((SSet.uliftFunctor.{u+1,u}).map S.subcomplex.ι) := rfl

open RepresentableSubobjects in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem characteristicOriginalCone_lift {C : SSet.{u}}
    (c : C _⦋0⦌) (S : ObjectSieve c) :
    simplicialRightConeFunctor.map (liftSieveShapeIso S).hom ≫
      (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) (representable.{u,u+1} c)) _
        (sieveDiagram.{u,u+1} c S)).val =
        (uliftRightConeIso.{u+1,u+1} _).inv ≫ (SSet.uliftFunctor.{u+1,u+1}).map
          ((uliftRightConeIso.{u,u+1} _).inv ≫ (SSet.uliftFunctor.{u+1,u}).map (sieveCocone c S)) ≫
            PresheafAmbient.yoneda.{u,u+1} C := by
  let U := SSet.uliftFunctor.{u+1,u}
  let W := SSet.uliftFunctor.{u+1,u+1}
  let k := S.subcomplex.ι
  let i := pointSliceLiftIso.{u,u+1} c
  let i' := pointSliceLiftIso.{u+1,u+1} (C := U.obj C) (ULift.up c)
  let q := U.map k ≫ i.hom
  let j := PresheafAmbient.yoneda.{u,u+1} C
  have h₁ := pointSliceLift_probe.{u,u+1} c k
  have h₂ := pointSliceLift_probe.{u+1,u+1} (A := U.obj C) (ULift.up c) q
  change simplicialJoinBifunctor.map ((liftSieveShapeIso S).hom ×ₘ 𝟙 Δ[0]) ≫
    (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) (representable.{u,u+1} c)) _
      (sieveDiagram.{u,u+1} c S)).val = _ ≫ W.map (_ ≫ U.map (sieveCocone c S)) ≫ j
  rw [← simplicialOvercategoryHomEquiv_naturality]
  have h₀ : (liftSieveShapeIso S).hom ≫ sieveDiagram.{u,u+1} c S =
      (W.map q ≫ i'.hom) ≫ pointSliceMap j (ULift.up (ULift.up c)) := by
    unfold sieveDiagram yonedaSliceMap doubleLiftSliceIso
    rw [← Category.assoc, liftSieveShapeIso_ι, Iso.trans_hom, Functor.mapIso_hom]
    unfold q
    rw [Functor.map_comp]
    rfl
  rw [h₀, pointSliceMap_probe, h₂, h₁]
  rfl


set_option backward.isDefEq.respectTransparency false in
private theorem uliftRightConeIso_base {K : SSet.{u}} :
    (SSet.uliftFunctor.{v,u}).map (simplicialRightConeDiagram.app K) ≫ (uliftRightConeIso.{u,v} K).hom =
      simplicialRightConeDiagram.app ((SSet.uliftFunctor.{v,u}).obj K) := by
  unfold uliftRightConeIso
  rw [Iso.trans_hom, ← Category.assoc]
  change (SSet.uliftFunctor.{v,u}).map (LeanFormalizations.Quasicategories.simplicialJoinInl K Δ[0]) ≫
    (LeanFormalizations.Quasicategories.uliftJoinIso K Δ[0]).hom ≫ _ =
      LeanFormalizations.Quasicategories.simplicialJoinInl _ _
  rw [← Category.assoc, LeanFormalizations.Quasicategories.uliftJoinIso_inl, Functor.mapIso_hom]
  change LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 _ ×ₘ (LeanFormalizations.Quasicategories.uliftStdIso.{u,v} ⦋0⦌).hom) =
        LeanFormalizations.Quasicategories.simplicialJoinInl _ _
  rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]

private abbrev U := SSet.uliftFunctor.{u+1,u}
private abbrev W := SSet.uliftFunctor.{u+1,u+1}

private theorem liftedOpposite_natural {K D : SSet.{u}} (q : K ⟶ D) :
    (liftedOpposite K).hom ≫ SSet.opFunctor.map (U.map q) =
      U.map (SSet.opFunctor.map q) ≫ (liftedOpposite D).hom := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

set_option backward.isDefEq.respectTransparency false in
private def oppositeOfLiftRightConeIso (K : SSet.{u}) :
    simplicialLeftCone (U.obj K.op) ≅ simplicialLeftCone (U.obj K).op :=
  (liftLeftConeIso.{u,u+1} K.op).symm ≪≫
    U.mapIso (oppositeUnderJoinSimplexIso K ⦋0⦌).symm ≪≫
    liftedOpposite (simplicialRightCone K) ≪≫
    SSet.opFunctor.mapIso (uliftRightConeIso.{u,u+1} K) ≪≫
      oppositeUnderJoinSimplexIso (U.obj K) ⦋0⦌

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeOfLiftRightConeIso_base (K : SSet.{u}) :
    simplicialLeftConeDiagram.app (U.obj K.op) ≫ (oppositeOfLiftRightConeIso K).hom =
      (liftedOpposite K).hom ≫ simplicialLeftConeDiagram.app (U.obj K).op := by
  simp only [oppositeOfLiftRightConeIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [← liftLeftConeIso_inclusion, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, ← Functor.map_comp]
  have h : simplicialLeftConeDiagram.app K.op ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).inv =
      SSet.opFunctor.map (simplicialRightConeDiagram.app K) := by
    change LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K.op ≫ _ =
      SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl K Δ[0])
    rw [← oppositeUnderJoinSimplexIso_fixed K ⦋0⦌, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]
  have hn := liftedOpposite_natural (simplicialRightConeDiagram.app K)
  change U.map (SSet.opFunctor.map (simplicialRightConeDiagram.app K)) ≫
    ((liftedOpposite (simplicialRightCone K)).hom ≫
      (SSet.opFunctor.map (uliftRightConeIso.{u,u+1} K).hom ≫ _)) =
      (liftedOpposite K).hom ≫ simplicialLeftConeDiagram.app (U.obj K).op
  rw [← Category.assoc, ← hn, Category.assoc, ← Category.assoc
    (SSet.opFunctor.map (U.map (simplicialRightConeDiagram.app K))), ← Functor.map_comp,
    uliftRightConeIso_base]
  change (liftedOpposite K).hom ≫ (SSet.opFunctor.map
    (LeanFormalizations.Quasicategories.simplicialJoinInl (U.obj K) Δ[0]) ≫
      (oppositeUnderJoinSimplexIso (U.obj K) ⦋0⦌).hom) =
     (liftedOpposite K).hom ≫ LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] (U.obj K).op
  rw [oppositeUnderJoinSimplexIso_fixed]

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeOfLiftRightConeIso_diagram {K D : SSet.{u}}
    (q : simplicialRightCone K ⟶ D) :
    (oppositeOfLiftRightConeIso K).hom ≫ oppositeCoconeDiagram ((uliftRightConeIso.{u,u+1} K).inv ≫ U.map q) =
      (printedYonedaLiftedConeIso K.op).inv ≫ U.map (oppositeCoconeDiagram q) ≫ (liftedOpposite D).hom := by
  simp only [oppositeOfLiftRightConeIso, oppositeCoconeDiagram, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]
  have hCancel : SSet.opFunctor.map (uliftRightConeIso.{u,u+1} K).hom ≫
    SSet.opFunctor.map ((uliftRightConeIso.{u,u+1} K).inv ≫ U.map q) =
      SSet.opFunctor.map (U.map q) := by
    rw [← Functor.map_comp, Iso.hom_inv_id_assoc]
  rw [Functor.map_comp] at hCancel
  have he := liftedOpposite_natural q
  change (liftLeftConeIso.{u,u+1} K.op).inv ≫
    (U.map (oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫
      ((liftedOpposite (simplicialRightCone K)).hom ≫
        (SSet.opFunctor.map (uliftRightConeIso.{u,u+1} K).hom ≫
          (SSet.opFunctor.map (uliftRightConeIso.{u,u+1} K).inv ≫ SSet.opFunctor.map (U.map q))))) =
    (liftLeftConeIso.{u,u+1} K.op).inv ≫
      (U.map (oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫
        (U.map (SSet.opFunctor.map q) ≫ (liftedOpposite D).hom))
  rw [hCancel, he]

private theorem uliftFunctorSelfIso_natural {K D : SSet.{u}} (q : K ⟶ D) :
    (SSet.uliftFunctor.{u,u}).map q ≫ (uliftFunctorSelfIso D).hom =
      (uliftFunctorSelfIso K).hom ≫ q := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem uliftFunctorSelfIso_inv_natural {K D : SSet.{u}} (q : K ⟶ D) :
    (uliftFunctorSelfIso K).inv ≫ (SSet.uliftFunctor.{u,u}).map q =
      q ≫ (uliftFunctorSelfIso D).inv := by
  apply (cancel_mono (uliftFunctorSelfIso D).hom).1
  rw [Category.assoc, uliftFunctorSelfIso_natural, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private def sameUniverseRightConeIso (K : SSet.{u}) :
    simplicialRightCone K ≅ simplicialRightCone ((SSet.uliftFunctor.{u,u}).obj K) :=
  (uliftFunctorSelfIso (simplicialRightCone K)).symm ≪≫ uliftRightConeIso.{u,u} K

set_option backward.isDefEq.respectTransparency false in
private theorem sameUniverseRightConeIso_base (K : SSet.{u}) :
    simplicialRightConeDiagram.app K ≫ (sameUniverseRightConeIso K).hom =
      (uliftFunctorSelfIso K).inv ≫ simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u,u}).obj K) := by
  rw [sameUniverseRightConeIso, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
    ← uliftFunctorSelfIso_inv_natural, Category.assoc, uliftRightConeIso_base]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem sameUniverseRightConeIso_diagram {K D X : SSet.{u}} (q : simplicialRightCone K ⟶ D)
    (j : D ⟶ X) :
    (sameUniverseRightConeIso K).hom ≫
      (uliftRightConeIso.{u,u} K).inv ≫ (SSet.uliftFunctor.{u,u}).map q ≫ (SSet.uliftFunctor.{u,u}).map j =
      q ≫ j ≫ (uliftFunctorSelfIso X).inv := by
  simp only [sameUniverseRightConeIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp, uliftFunctorSelfIso_inv_natural, Category.assoc]


set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a sheaf on the original covering sieve, with its arrows into
the chosen vertex, gives the actual limiting cone of sheaf values. -/
theorem sieveValueCone_isLimit {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (G : (presheaves C) _⦋0⦌) (hG : IsSheaf J G)
    (c : C _⦋0⦌) (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    IsLimitDiagram (sieveValueCone G c S) := by
  let K := (S.subcomplex : SSet.{u})
  let D := ((RepresentableSubobjects.liftSieve.{u,u+1} S).subcomplex : SSet.{u+1})
  let V := SSet.uliftFunctor.{u+2,u+1}
  let a := W.obj (printedPresheaves C)
  let p := SSet.const (X := Δ[0]) (RepresentableSubobjects.representable.{u,u+1} c)
  let q : simplicialRightCone D ⟶ a :=
    (simplicialOvercategoryHomEquiv p D (RepresentableSubobjects.sieveDiagram.{u,u+1} c S)).val
  let q₀ := sieveCocone c S
  let q₁ := (uliftRightConeIso.{u,u+1} K).inv ≫ U.map q₀
  let r := printedYonedaEmbedding C
  let j := printedOppositeYonedaEmbedding C ≫ SSet.opFunctor.map (uliftFunctorSelfIso (printedPresheaves C)).inv
  let R := LocalEquivalences.representedBy (C := a) (ULift.up.{u+1} G : a _⦋0⦌)
  let E := liftSieveShapeIso S
  let e₁ := simplicialRightConeFunctor.mapIso E
  let e₂ := sameUniverseRightConeIso (U.obj K)
  let e₃ := oppositeOfLiftRightConeIso K
  let e := liftLeftConeReparam.{u+1,u+2} (e₃ ≪≫ oppositeRightConeReparam (e₂ ≪≫ e₁))
  let a₂ := (uliftFunctorSelfIso (U.obj K)).symm
  let b := V.mapIso (liftedOpposite K ≪≫ SSet.opFunctor.mapIso (a₂ ≪≫ E))
  have he₁ : simplicialRightConeDiagram.app (W.obj (U.obj K)) ≫ e₁.hom =
      E.hom ≫ simplicialRightConeDiagram.app D :=
    (simplicialRightConeDiagram.naturality E.hom).symm
  have he₂ := sameUniverseRightConeIso_base (U.obj K)
  have he₂' : simplicialRightConeDiagram.app (U.obj K) ≫ (e₂ ≪≫ e₁).hom =
      (a₂ ≪≫ E).hom ≫ simplicialRightConeDiagram.app D := by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, he₂, Category.assoc, he₁, Category.assoc]
    rfl
  have he₃ : simplicialLeftConeDiagram.app (U.obj K.op) ≫ (e₃ ≪≫ oppositeRightConeReparam (e₂ ≪≫ e₁)).hom =
      (liftedOpposite K ≪≫ SSet.opFunctor.mapIso (a₂ ≪≫ E)).hom ≫ simplicialLeftConeDiagram.app D.op := by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, oppositeOfLiftRightConeIso_base,
      Category.assoc, oppositeRightConeReparam_base _ _ he₂', Category.assoc]
  have he : simplicialLeftConeDiagram.app (V.obj (U.obj K.op)) ≫ e.hom =
      b.hom ≫ simplicialLeftConeDiagram.app (V.obj D.op) :=
    liftLeftConeReparam_base.{u+1,u+2} _ _ he₃
  let cone := (liftLeftConeIso.{u+1,u+2} D.op).inv ≫ V.map (oppositeCoconeDiagram q) ≫ R
  have hCone : IsLimitDiagram cone := represented_sieve_isLimit J G hG c S hS
  have h₁ : IsLimitDiagram (e.hom ≫ cone) := (isLimitDiagram_reparametrize e b he cone).2 hCone
  have hNorm₂ : (e₂ ≪≫ e₁).hom ≫ q =
      q₁ ≫ r ≫ (uliftFunctorSelfIso (printedPresheaves C)).inv := by
    rw [Iso.trans_hom, Category.assoc]
    have hh := characteristicOriginalCone_lift c S
    change e₁.hom ≫ q = (uliftRightConeIso.{u+1,u+1} (U.obj K)).inv ≫ W.map q₁ ≫ W.map r at hh
    rw [hh]
    exact sameUniverseRightConeIso_diagram q₁ r
  have hNorm₃ : (e₃ ≪≫ oppositeRightConeReparam (e₂ ≪≫ e₁)).hom ≫
      oppositeCoconeDiagram q =
        (printedYonedaLiftedConeIso K.op).inv ≫ U.map (oppositeCoconeDiagram q₀) ≫ j := by
    rw [Iso.trans_hom, Category.assoc, oppositeRightConeReparam_diagram, hNorm₂,
      ← Category.assoc q₁, oppositeCoconeDiagram_postcomp, oppositeCoconeDiagram_postcomp,
      Category.assoc]
    have hOp := oppositeOfLiftRightConeIso_diagram q₀
    rw [← Category.assoc _ (SSet.opFunctor.map r), ← Category.assoc, ← Category.assoc,
      show e₃.hom ≫ oppositeCoconeDiagram q₁ = _ from hOp]
    unfold j printedOppositeYonedaEmbedding
    simp only [Category.assoc]
    rfl
  let q' := (liftLeftConeIso.{u+1,u+2} (U.obj K.op)).inv ≫
    V.map ((printedYonedaLiftedConeIso K.op).inv ≫ U.map (oppositeCoconeDiagram q₀))
  have hNorm : e.hom ≫ cone = q' ≫ V.map j ≫ R := by
    change e.hom ≫ ((liftLeftConeIso.{u+1,u+2} D.op).inv ≫ V.map (oppositeCoconeDiagram q) ≫ R) = _
    rw [← Category.assoc ((liftLeftConeIso.{u+1,u+2} D.op).inv), ← Category.assoc,
      liftLeftConeReparam_diagram, hNorm₃, ← Category.assoc
        (printedYonedaLiftedConeIso K.op).inv, Functor.map_comp, Category.assoc, Category.assoc]
    rfl
  rw [hNorm, Category.assoc] at h₁
  have hLarge := (isLimitDiagram_iff_of_global_classifier_zigzag q'
    (representedYonedaSieve_zigzag C G)).1 h₁
  apply (valueLift_isLimit_iff (sieveValueCone G c S)).1
  convert hLarge using 1
  change _ ≫ V.map (_ ≫ _) ≫ _ = _
  rw [Functor.map_comp, Category.assoc, Category.assoc]
  rfl

end
end HigherToposTheory.CoveringSievePlus

module

public import HigherToposTheory.Chapter3.RelativeNerveUnstraightening
public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all HigherToposTheory.Chapter1.SimplicialJoin
import LeanFormalizations.Quasicategories.RightMappingTranspose

/-!
# The strict fiber of the relative nerve comparison

The mixed Hom at the first reversed vertex detects the entire coherent
weight of a right mapping simplex. On constant-base simplices this
identifies the actual comparison with the mate of the Book's Q maximum
projection. For Kan diagram values the comparison is thus a pointwise
equivalence of right fibrations.
-/

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.MixedPathQuotient (pt tip)
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex homMap homMap_comp realizedHomMap)
open HigherToposTheory.SimplicialPresheaf.Correspondence (asSCat old apex inclusion)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

private abbrev vo {X : SSet.{u}} (x : X _⦋0⦌) :=
  vertex coherentRealization coherentRealizationObjectsIso x

private abbrev W := rightMappingCoherentWeight coherentRealization.{u} coherentRealizationObjectsIso

private abbrev E (D : SmallSimplicialCategory.{u}) := coherentNerveVertexEquiv D

private abbrev marked {D : SmallSimplicialCategory.{u}} (a b : D) {n : ℕ}
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace ((E D).symm a) ((E D).symm b)) :=
  HigherToposTheory.rightMappingMarkedMap ((E D).symm a) ((E D).symm b) f

private abbrev markedAdjoint {D : SmallSimplicialCategory.{u}} (a b : D) {n : ℕ}
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace ((E D).symm a) ((E D).symm b)) :=
  (coherentRealizationAdjunction.homEquiv _ D).symm (marked a b f)

private theorem markedAdjoint_source {D : SmallSimplicialCategory.{u}} (a b : D) {n : ℕ}
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace ((E D).symm a) ((E D).symm b)) :
    (markedAdjoint a b f).obj (vo (RightMappingComparison.source ⦋n⦌)) = a :=
  (rightMappingAdjoint_vertex coherentRealizationObjectsIso coherentRealizationAdjunction _
    (HigherToposTheory.rightMappingMarkedMap_source ((E D).symm a) ((E D).symm b) f)).trans
    ((coherentNerveVertexEquiv_apply ((E D).symm a)).symm.trans ((E D).apply_symm_apply a))

private theorem markedAdjoint_target {D : SmallSimplicialCategory.{u}} (a b : D) {n : ℕ}
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace ((E D).symm a) ((E D).symm b)) :
    (markedAdjoint a b f).obj (vo (RightMappingComparison.target ⦋n⦌)) = b :=
  (rightMappingAdjoint_vertex coherentRealizationObjectsIso coherentRealizationAdjunction _
    (HigherToposTheory.rightMappingMarkedMap_target ((E D).symm a) ((E D).symm b) f)).trans
    ((coherentNerveVertexEquiv_apply ((E D).symm b)).symm.trans ((E D).apply_symm_apply b))

private theorem isoOfObjects_generator {D : SmallSimplicialCategory.{u}} (a b : D) {n : ℕ}
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace ((E D).symm a) ((E D).symm b)) :
    rightMappingSingularSimplexEquiv coherentRealizationObjectsIso (a ⟶[SSet.{u}] b) ⦋n⦌
        (SSet.yonedaEquiv (f ≫ (coherentNerveRightMappingIsoOfObjects a b).hom)) =
      homMap (markedAdjoint a b f) (markedAdjoint_source a b f) (markedAdjoint_target a b f) := by
  let x := (E D).symm a
  let y := (E D).symm b
  let e : (E D x ⟶[SSet.{u}] E D y) ⟶ (a ⟶[SSet.{u}] b) :=
    eqToHom (by rw [(E D).apply_symm_apply, (E D).apply_symm_apply])
  rw [coherentNerveRightMappingIsoOfObjects_hom, SSet.yonedaEquiv_comp]
  let k := coherentNerveRightMappingComposite x y ≫ e
  have ha := rightMappingAdjunction_homEquiv_app (R := coherentRealization) (d := ⦋n⦌)
    coherentRealizationObjectsIso k (SSet.yonedaEquiv f)
  refine ha.trans ?_
  have hf : SSet.yonedaEquiv.symm (SSet.yonedaEquiv f) = f := Equiv.symm_apply_apply _ _
  refine (congrArg (fun z : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace x y ↦
    (rightMappingRealizationStdSimplexIso coherentRealization coherentRealizationObjectsIso).inv.app ⦋n⦌ ≫
      HigherToposTheory.rightMappingRealization.map z ≫ k) hf).trans ?_
  let r := (rightMappingRealizationStdSimplexIso coherentRealization coherentRealizationObjectsIso).inv.app ⦋n⦌
  let t := HigherToposTheory.rightMappingRealization.map f
  let c := rightMappingComparison x y
  let ε := coherentRealizationAdjunction.counit.app D
  let hx := (coherentNerveVertexEquiv_apply x).symm
  let hy := (coherentNerveVertexEquiv_apply y).symm
  let l := homMap ε hx hy
  let w := realizedHomMap coherentRealization coherentRealizationObjectsIso (marked a b f)
    (HigherToposTheory.rightMappingMarkedMap_source x y f) (HigherToposTheory.rightMappingMarkedMap_target x y f)
  have hg : r ≫ t ≫ c = w := rightMappingComparison_generator x y f
  have hk : k = c ≫ l ≫ e :=
    (congrArg (· ≫ e) (coherentNerveRightMappingComposite_eq_homMap x y)).trans (Category.assoc _ _ _)
  have hl : l ≫ e =
      homMap ε (hx.trans ((E D).apply_symm_apply a)) (hy.trans ((E D).apply_symm_apply b)) := by
    unfold l homMap e
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))
  have hMid : (r ≫ t ≫ c) ≫ l ≫ e = w ≫ l ≫ e :=
    congrArg (fun z : W.obj ⦋n⦌ ⟶ (vo x ⟶[SSet.{u}] vo y) ↦ z ≫ l ≫ e) hg
  have h₁ : r ≫ t ≫ k = r ≫ t ≫ c ≫ l ≫ e :=
    congrArg (r ≫ t ≫ ·) hk
  have h₂ : r ≫ t ≫ c ≫ l ≫ e = (r ≫ t ≫ c) ≫ l ≫ e := by
    simp only [Category.assoc]
  refine h₁.trans (h₂.trans (hMid.trans ?_))
  exact (congrArg (w ≫ ·) hl).trans
      (homMap_comp (F := coherentRealization.map (marked a b f)) (G := ε) (H := markedAdjoint a b f)
        (coherentRealizationAdjunction.homEquiv_symm_apply _ _ _).symm
        ((RightMappingComparison.vertex_map coherentRealization coherentRealizationObjectsIso _ _).trans
          (congrArg vo (HigherToposTheory.rightMappingMarkedMap_source x y f)))
        ((RightMappingComparison.vertex_map coherentRealization coherentRealizationObjectsIso _ _).trans
          (congrArg vo (HigherToposTheory.rightMappingMarkedMap_target x y f)))
        (hx.trans ((E D).apply_symm_apply a)) (hy.trans ((E D).apply_symm_apply b))
        (markedAdjoint_source a b f) (markedAdjoint_target a b f))

private theorem marked_restrict_join {D : SmallSimplicialCategory.{u}} (a b : D) {n : ℕ}
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace ((E D).symm a) ((E D).symm b)) :
    pushout.inl (simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0]) (stdSimplex.isTerminalObj₀.from Δ[n]) ≫
        marked a b f =
      (simplicialOvercategoryFiberHomEquiv (coherentUnstraighteningNervePoint b)
        (coherentUnstraighteningNervePoint a) Δ[n] f).val := by
  let x := (E D).symm a
  let y := (E D).symm b
  let g := f ≫ (HigherToposTheory.rightMappingSpaceIso x y).hom
  change _ ≫ (rightMappingConeDescEquiv Δ[n] x y (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[n] x y g)).val = _
  exact (rightMappingConeDescEquiv_inl (Δ[n] : SSet.{u}) x y
    (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[n] x y g)).trans
      ((HigherToposTheory.rightMappingSpaceIso_probe x y f).trans
      (HigherToposTheory.rightMappingSpaceHomEquiv_val f))

private theorem std_equiv_marked_restrict {D : SmallSimplicialCategory.{u}} (a b : D) {n : ℕ}
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace ((E D).symm a) ((E D).symm b)) :
    (rightMappingSpaceStdSimplexEquiv ((E D).symm a) ((E D).symm b) n f).val =
      (simplicialJoinStdIso n 0).inv ≫
        pushout.inl (simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0]) (stdSimplex.isTerminalObj₀.from Δ[n]) ≫
        marked a b f := by
  rw [rightMappingSpaceStdSimplexEquiv_val, marked_restrict_join]

private abbrev firstWeightLeg (n : ℕ) :
    (pt.{u} (Fin.last n).rev ⟶[SSet.{u}] tip n) ⟶ W.obj ⦋n⦌ :=
  homMap (RightMappingWeightPushout.coneLeg coherentRealizationStdSimplexIso n)
    (CoherentWeight.coneLeg_obj_pt coherentRealizationObjectsIso coherentRealizationStdSimplexIso (Fin.last n).rev)
    (CoherentWeight.coneLeg_obj_tip coherentRealizationObjectsIso coherentRealizationStdSimplexIso n)

private theorem firstWeightLeg_epi (n : ℕ) : Epi (firstWeightLeg.{u} n) := by
  let e := (rightMappingCoherentWeightIso coherentRealizationObjectsIso
    coherentRealizationStdSimplexIso coherentRightMapping_preserves).app ⦋n⦌
  have h : firstWeightLeg.{u} n ≫ e.hom = MixedPathQuotient.toQuotient (Fin.last n).rev :=
    rightMappingCoherentWeightIso_mixed coherentRealizationObjectsIso
      coherentRealizationStdSimplexIso coherentRightMapping_preserves (Fin.last n).rev
  have h₀ : Epi (MixedPathQuotient.toQuotient.{u} (Fin.last n).rev) := by
    rw [Fin.rev_last]
    infer_instance
  have : Epi (firstWeightLeg.{u} n ≫ e.hom) := h.symm ▸ h₀
  have hi : (firstWeightLeg n ≫ e.hom) ≫ e.inv = firstWeightLeg n :=
    (Category.assoc _ _ _).trans
      ((congrArg (firstWeightLeg n ≫ ·) e.hom_inv_id).trans (Category.comp_id _))
  rw [← hi]
  infer_instance

private theorem coneLeg_markedAdjoint {D : SmallSimplicialCategory.{u}} (a b : D) {n : ℕ}
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace ((E D).symm a) ((E D).symm b))
    (G : cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶ D)
    (hg : (rightMappingSpaceStdSimplexEquiv ((E D).symm a) ((E D).symm b) n f).val =
      SSet.yonedaEquiv.symm (G : (simplicialNerveFunctor.obj D).obj (op ⦋n + 1⦌))) :
    RightMappingWeightPushout.coneLeg coherentRealizationStdSimplexIso n ≫ markedAdjoint a b f = G := by
  let uleg : (Δ[n + 1] : SSet.{u}) ⟶ simplicialJoin (Δ[n] : SSet.{u}) Δ[0] :=
    (simplicialJoinStdIso n 0).inv
  let vleg : simplicialJoin (Δ[n] : SSet.{u}) Δ[0] ⟶ rightMappingWeight.obj ⦋n⦌ :=
    pushout.inl (simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0]) (stdSimplex.isTerminalObj₀.from Δ[n])
  let t := uleg ≫ vleg
  have ht : t ≫ marked a b f = SSet.yonedaEquiv.symm
      (G : (simplicialNerveFunctor.obj D).obj (op ⦋n + 1⦌)) :=
    (Category.assoc _ _ _).trans ((std_equiv_marked_restrict a b f).symm.trans hg)
  have h := coherentRealizationAdjunction_generator (markedAdjoint a b f) t
  have h' : SSet.yonedaEquiv (t ≫ marked a b f) =
      (coherentRealizationStdSimplexIso.app ⦋n + 1⦌).inv ≫ coherentRealization.map t ≫ markedAdjoint a b f := by
    simpa only [markedAdjoint, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp] using h
  have hG := h'.symm.trans ((congrArg (SSet.yonedaEquiv (X := simplicialNerveFunctor.obj D)
    (n := ⦋n + 1⦌)) ht).trans (Equiv.apply_symm_apply _ _))
  have hc : RightMappingWeightPushout.coneLeg coherentRealizationStdSimplexIso n =
      (coherentRealizationStdSimplexIso.app ⦋n + 1⦌).inv ≫ coherentRealization.map t := by
    have hmap : coherentRealization.map t = coherentRealization.map uleg ≫ coherentRealization.map vleg :=
      coherentRealization.map_comp uleg vleg
    rw [hmap]
    unfold RightMappingWeightPushout.coneLeg
    rfl
  exact (congrArg (· ≫ markedAdjoint a b f) hc).trans ((Category.assoc _ _ _).trans hG)

private theorem firstWeightLeg_generator {D : SmallSimplicialCategory.{u}} (a b : D) {n : ℕ}
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace ((E D).symm a) ((E D).symm b))
    (G : cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶ D)
    (hg : (rightMappingSpaceStdSimplexEquiv ((E D).symm a) ((E D).symm b) n f).val =
      SSet.yonedaEquiv.symm (G : (simplicialNerveFunctor.obj D).obj (op ⦋n + 1⦌)))
    (ha : G.obj (pt (Fin.last n).rev) = a) (hb : G.obj (tip n) = b) :
    firstWeightLeg n ≫ rightMappingSingularSimplexEquiv coherentRealizationObjectsIso (a ⟶[SSet.{u}] b) ⦋n⦌
        (SSet.yonedaEquiv (f ≫ (coherentNerveRightMappingIsoOfObjects a b).hom)) =
      homMap G ha hb := by
  exact (congrArg (firstWeightLeg n ≫ ·) (isoOfObjects_generator a b f)).trans
    (homMap_comp (coneLeg_markedAdjoint a b f G hg) _ _
      (markedAdjoint_source a b f) (markedAdjoint_target a b f) ha hb)

variable {C : Type u} [SmallCategory C]

private abbrev oldLabel (F : C ⥤ SSet.{u}) (a : C) :=
  old (ordinaryOppositePresheaf F) (op a)

private abbrev apexLabel (F : C ⥤ SSet.{u}) := apex (ordinaryOppositePresheaf F)

private abbrev diagramCorrespondence (F : C ⥤ SSet.{u}) := asSCat (ordinaryOppositePresheaf F)

private abbrev coherentLabeling (F : C ⥤ SSet.{u}) :=
  ordinaryOppositeAugmentation C ≫ inclusion (ordinaryOppositePresheaf F)

private abbrev targetFiber (F : C ⥤ SSet.{u}) (a : C) :=
  pullback (ordinaryOppositeUnstraightening F).hom (ordinaryOppositeNervePoint a)

private abbrev diagramRightMappingSpace (F : C ⥤ SSet.{u}) (a : C) :=
  HigherToposTheory.rightMappingSpace ((E (diagramCorrespondence F)).symm (oldLabel F a))
    ((E (diagramCorrespondence F)).symm (apexLabel F))

private theorem coherentLabeling_point (F : C ⥤ SSet.{u}) (a : C) :
    ordinaryOppositeNervePoint a ≫ (coherentRealizationAdjunction.homEquiv _ _) (coherentLabeling F) =
      coherentUnstraighteningNervePoint (D := diagramCorrespondence F) (oldLabel F a) := by
  exact (coherentTranspose_point (coherentLabeling F) _).trans
    (congrArg (coherentUnstraighteningNervePoint (D := diagramCorrespondence F))
      (congrArg (inclusion (ordinaryOppositePresheaf F)).obj (ordinaryOppositeAugmentation_vertex a)))

/-- Pasting the target fiber pullback gives the actual right mapping space
from the old index to the apex in the presheaf correspondence. -/
def ordinaryOppositeUnstraighteningFiberRightMappingIso (F : C ⥤ SSet.{u}) (a : C) :
    pullback (ordinaryOppositeUnstraightening F).hom (ordinaryOppositeNervePoint a) ≅
      HigherToposTheory.rightMappingSpace
        ((coherentNerveVertexEquiv (asSCat (ordinaryOppositePresheaf F))).symm (old (ordinaryOppositePresheaf F) (op a)))
        ((coherentNerveVertexEquiv (asSCat (ordinaryOppositePresheaf F))).symm (apex (ordinaryOppositePresheaf F))) :=
  pullbackLeftPullbackSndIso
    (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint (D := diagramCorrespondence F) (apexLabel F)))
    ((coherentRealizationAdjunction.homEquiv _ _) (coherentLabeling F)) (ordinaryOppositeNervePoint a) ≪≫
      pullback.congrHom rfl (coherentLabeling_point F a)

/-- The target strict fiber, expressed as the Q-singular complex of the
opposite diagram value. -/
def ordinaryOppositeUnstraighteningFiberSingularIso (F : C ⥤ SSet.{u}) (a : C) :
    pullback (ordinaryOppositeUnstraightening F).hom (ordinaryOppositeNervePoint a) ≅
      (rightMappingSingular coherentRealizationObjectsIso).obj (F.obj a).op :=
  ordinaryOppositeUnstraighteningFiberRightMappingIso F a ≪≫
    coherentNerveRightMappingIsoOfObjects (C := asSCat (ordinaryOppositePresheaf F))
      (old (ordinaryOppositePresheaf F) (op a)) (apex (ordinaryOppositePresheaf F))

private theorem targetFiberRightMappingIso_fst (F : C ⥤ SSet.{u}) (a : C) :
    (ordinaryOppositeUnstraighteningFiberRightMappingIso F a).hom ≫
      pullback.fst (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (D := diagramCorrespondence F) (apexLabel F)))
        (coherentUnstraighteningNervePoint (D := diagramCorrespondence F) (oldLabel F a)) =
    pullback.fst (ordinaryOppositeUnstraightening F).hom (ordinaryOppositeNervePoint a) ≫
      pullback.fst (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (D := diagramCorrespondence F) (apexLabel F)))
        ((coherentRealizationAdjunction.homEquiv _ _) (coherentLabeling F)) := by
  unfold ordinaryOppositeUnstraighteningFiberRightMappingIso
  erw [Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.map, pullback.lift_fst,
    Category.comp_id, pullbackLeftPullbackSndIso_hom_fst]
  rfl

private abbrev fiberToRightMapping (F : C ⥤ SSet.{u}) (a : C) :
    (F.obj a).op ⟶ diagramRightMappingSpace F a :=
  relativeNerveCoherentFiberMap F a ≫ (ordinaryOppositeUnstraighteningFiberRightMappingIso F a).hom

private theorem fiberToRightMapping_fst (F : C ⥤ SSet.{u}) (a : C) :
    fiberToRightMapping F a ≫
      pullback.fst (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (D := diagramCorrespondence F) (apexLabel F)))
        (coherentUnstraighteningNervePoint (D := diagramCorrespondence F) (oldLabel F a)) =
      opFunctor.map (relativeNerveFiberInclusion F a) ≫ relativeNerveCoherentSliceMap F := by
  exact (Category.assoc _ _ _).trans
    ((congrArg (relativeNerveCoherentFiberMap F a ≫ ·) (targetFiberRightMappingIso_fst F a)).trans
      ((relativeNerveCoherentFiberMap_fst_assoc F a _).trans
        (congrArg (opFunctor.map (relativeNerveFiberInclusion F a) ≫ ·)
          (relativeNerveToCoherentUnstraightening_left_fst F))))

private theorem fiberRightMapping_generator {F : C ⥤ SSet.{u}} (a : C) {n : ℕ}
    (v : (F.obj a).op _⦋n⦌) :
    (rightMappingSpaceStdSimplexEquiv ((E (diagramCorrespondence F)).symm (oldLabel F a))
      ((E (diagramCorrespondence F)).symm (apexLabel F)) n
        (SSet.yonedaEquiv.symm v ≫ fiberToRightMapping F a)).val =
      SSet.yonedaEquiv.symm (relativeSimplexCoherentCone
        (constantBaseSimplex F a ⦋n⦌ (opObjEquiv v))) := by
  let p := coherentUnstraighteningNervePoint (D := diagramCorrespondence F) (apexLabel F)
  let x := constantBaseSimplex F a ⦋n⦌ (opObjEquiv v)
  have h := SSet.yonedaEquiv_symm_comp v (opFunctor.map (relativeNerveFiberInclusion F a))
  have hi : SSet.yonedaEquiv.symm v ≫ opFunctor.map (relativeNerveFiberInclusion F a) =
      SSet.yonedaEquiv.symm (opObjEquiv.symm x) := h
  have hf : (SSet.yonedaEquiv.symm v ≫ fiberToRightMapping F a) ≫
      pullback.fst (simplicialOvercategoryProjection p)
        (coherentUnstraighteningNervePoint (D := diagramCorrespondence F) (oldLabel F a)) =
      SSet.yonedaEquiv.symm (opObjEquiv.symm x) ≫ relativeNerveCoherentSliceMap F :=
    (Category.assoc _ _ _).trans ((congrArg (SSet.yonedaEquiv.symm v ≫ ·)
      (fiberToRightMapping_fst F a)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ relativeNerveCoherentSliceMap F) hi)))
  rw [rightMappingSpaceStdSimplexEquiv_val, simplicialOvercategoryFiberHomEquiv_val]
  exact (congrArg (fun z ↦ (simplicialJoinStdIso n 0).inv ≫
    (simplicialOvercategoryHomEquiv p Δ[n] z).val) hf).trans
      ((congrArg ((simplicialJoinStdIso n 0).inv ≫ ·) (relativeNerveCoherentSliceMap_generator x)).trans
        (Iso.inv_hom_id_assoc _ _))

private theorem firstWeightLeg_detects (n : ℕ) (T : SSet.{u}) :
    Function.Injective (fun z : ((rightMappingSingular coherentRealizationObjectsIso).obj T) _⦋n⦌ ↦
      firstWeightLeg n ≫ rightMappingSingularSimplexEquiv coherentRealizationObjectsIso T ⦋n⦌ z) := by
  intro x y h
  have : Epi (firstWeightLeg.{u} n) := firstWeightLeg_epi n
  exact (rightMappingSingularSimplexEquiv coherentRealizationObjectsIso T ⦋n⦌).injective
    ((cancel_epi (firstWeightLeg n)).mp h)

private theorem fiberComparison_mate_app (F : C ⥤ SSet.{u}) (a : C) {n : ℕ}
    (v : (F.obj a).op _⦋n⦌) :
    (coherentNerveRightMappingIsoOfObjects (C := diagramCorrespondence F) (oldLabel F a) (apexLabel F)).hom.app
        (op ⦋n⦌) ((fiberToRightMapping F a).app (op ⦋n⦌) v) =
      ((projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app
        (F.obj a).op).app (op ⦋n⦌) v := by
  let f := SSet.yonedaEquiv.symm v ≫ fiberToRightMapping F a
  let x := constantBaseSimplex F a ⦋n⦌ (opObjEquiv v)
  let a₀ : diagramCorrespondence F := oldLabel F a
  let a₁ : diagramCorrespondence F := apexLabel F
  apply firstWeightLeg_detects n (F.obj a).op
  have hg := firstWeightLeg_generator a₀ a₁ f (relativeSimplexCoherentCone x)
    (fiberRightMapping_generator a v) (relativeSimplexCoherentCone_old_obj x (Fin.last n))
    (relativeSimplexCoherentCone_tip x)
  have hv : SSet.yonedaEquiv (f ≫ (coherentNerveRightMappingIsoOfObjects a₀ a₁).hom) =
      (coherentNerveRightMappingIsoOfObjects a₀ a₁).hom.app (op ⦋n⦌)
        ((fiberToRightMapping F a).app (op ⦋n⦌) v) :=
    (SSet.yonedaEquiv_comp _ _).trans (congrArg
      ((coherentNerveRightMappingIsoOfObjects a₀ a₁).hom.app (op ⦋n⦌))
      ((SSet.yonedaEquiv_comp _ _).trans
        (congrArg ((fiberToRightMapping F a).app (op ⦋n⦌)) (Equiv.apply_symm_apply _ _))))
  rw [coherentRightMappingProjection_eq]
  have hQ := rightMappingRealizationProjection_mate_app coherentRealizationObjectsIso
    coherentRealizationStdSimplexIso coherentRightMapping_preserves v
  refine (congrArg (fun t ↦ firstWeightLeg n ≫
    rightMappingSingularSimplexEquiv coherentRealizationObjectsIso (F.obj a).op ⦋n⦌ t) hv.symm).trans
      (hg.trans ?_)
  exact (relativeSimplexCoherentCone_mixed x (Fin.last n)).trans
    ((relativeNerveCoherentFiber_generator a v).trans
      ((Category.assoc _ _ _).trans (congrArg (firstWeightLeg n ≫ ·) hQ.symm)))

/-- After identifying the target with the Q-singular complex of the actual
diagram value, the strict fiber map is the canonical mate of the maximum
projection. -/
theorem relativeNerveCoherentFiberMap_eq_projectionMate (F : C ⥤ SSet.{u}) (a : C) :
    relativeNerveCoherentFiberMap F a ≫ (ordinaryOppositeUnstraighteningFiberSingularIso F a).hom =
      (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app (F.obj a).op := by
  ext d v
  rcases d with ⟨⟨n⟩⟩
  exact fiberComparison_mate_app F a v

/-- The actual map from the opposite diagram value to the target strict
fiber is a simplicial homotopy equivalence for Kan diagrams. -/
theorem relativeNerveCoherentFiberMap_homotopyInverse (F : C ⥤ SSet.{u})
    (hF : ∀ a, (F.obj a).KanComplex) (a : C) :
    HasSimplicialHomotopyInverse (relativeNerveCoherentFiberMap F a) := by
  let X := (F.obj a).op
  let f := relativeNerveCoherentFiberMap F a
  let e := ordinaryOppositeUnstraighteningFiberSingularIso F a
  let : (F.obj a).KanComplex := hF a
  let : X.KanComplex := inferInstanceAs ((F.obj a).op.KanComplex)
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (targetFiber F a).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (relativeNerveToCoherentUnstraightening_rightFibrations F hF).2 _
  have hmate : IsIso (toKanHomotopyCategory.map
      ((projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app X)) :=
    isIso_map_projectionMate coherentRightMappingAdjunction coherentRightMappingProjection
      (fun T ↦ by
        rw [coherentRightMappingProjection_eq]
        exact isIso_map_rightMappingRealizationProjection coherentRealizationObjectsIso
          coherentRealizationStdSimplexIso coherentRightMapping_preserves T) X
  have h : IsIso (toKanHomotopyCategory.map (f ≫ e.hom)) :=
    (relativeNerveCoherentFiberMap_eq_projectionMate F a).symm ▸ hmate
  have : IsIso (toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map e.hom) :=
    (toKanHomotopyCategory.{u}.map_comp f e.hom) ▸ h
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
    (IsIso.of_isIso_comp_right (toKanHomotopyCategory.map f) (toKanHomotopyCategory.map e.hom))

private theorem actualFiberMap_comp_sourceIso (F : C ⥤ SSet.{u}) (a : C) :
    (ordinaryOppositeRelativeNerveFiberIso F a).hom ≫ vertexFiberMap
      (opFunctor.map (relativeNerveProjection F)) (ordinaryOppositeUnstraightening F).hom
      (relativeNerveToCoherentUnstraightening F).left
      (Over.w (relativeNerveToCoherentUnstraightening F)) (ordinaryOppositeNervePoint a) =
        relativeNerveCoherentFiberMap F a := by
  apply pullback.hom_ext
  · rw [Category.assoc, vertexFiberMap, pullback.lift_fst, ← Category.assoc,
      ordinaryOppositeRelativeNerveFiberIso_hom_fst, relativeNerveCoherentFiberMap_fst]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The comparison is a pointwise equivalence of the actual right
fibrations over the opposite ordinary nerve for a strict Kan diagram. -/
theorem relativeNerveToCoherentUnstraightening_pointwise (F : C ⥤ SSet.{u})
    (hF : ∀ a, (F.obj a).KanComplex) :
    RightFibrationPointwiseEquivalence (relativeNerveToCoherentUnstraightening F) := by
  intro v
  let a : C := nerveEquiv (opObjEquiv (SSet.yonedaEquiv v))
  have h : v = ordinaryOppositeNervePoint a := by
    apply SSet.yonedaEquiv.injective
    exact (congrArg opObjEquiv.symm ((nerveEquiv (C := C)).symm_apply_apply (opObjEquiv (SSet.yonedaEquiv v)))).symm.trans
      (SSet.yonedaEquiv_const _).symm
  rw [h]
  let e := ordinaryOppositeRelativeNerveFiberIso F a
  let m := vertexFiberMap (opFunctor.map (relativeNerveProjection F)) (ordinaryOppositeUnstraightening F).hom
    (relativeNerveToCoherentUnstraightening F).left (Over.w (relativeNerveToCoherentUnstraightening F))
    (ordinaryOppositeNervePoint a)
  obtain ⟨hp, hq⟩ := relativeNerveToCoherentUnstraightening_rightFibrations F hF
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (pullback (opFunctor.map (relativeNerveProjection F)) (ordinaryOppositeNervePoint a)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hp _
  let : (targetFiber F a).KanComplex := kanComplex_pullback_of_rightFibrations _ hq _
  let : (F.obj a).KanComplex := hF a
  let : ((F.obj a).op).KanComplex := inferInstance
  have hb : IsIso (toKanHomotopyCategory.map e.hom ≫ toKanHomotopyCategory.map m) := by
    rw [← Functor.map_comp, actualFiberMap_comp_sourceIso]
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (relativeNerveCoherentFiberMap_homotopyInverse F hF a)
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan m).1 (IsIso.of_isIso_comp_left (toKanHomotopyCategory.map e.hom) _)

/-- The comparison has a simplicial homotopy inverse in the slice over the
opposite ordinary nerve. -/
theorem relativeNerveToCoherentUnstraightening_homotopyInverseOver (F : C ⥤ SSet.{u})
    (hF : ∀ a, (F.obj a).KanComplex) :
    HasSimplicialHomotopyInverseOver (relativeNerveToCoherentUnstraightening F) := by
  obtain ⟨hp, hq⟩ := relativeNerveToCoherentUnstraightening_rightFibrations F hF
  exact ((rightFibrationPointwiseEquivalence_tfae (relativeNerveToCoherentUnstraightening F) hp hq).out 1 2).1
    (relativeNerveToCoherentUnstraightening_pointwise F hF)

/-- The actual total-space comparison is a geometric weak equivalence for
strict Kan-valued diagrams. -/
theorem relativeNerveToCoherentUnstraightening_geometricWeakEquivalence (F : C ⥤ SSet.{u})
    (hF : ∀ a, (F.obj a).KanComplex) :
    simplicialGeometricWeakEquivalences (relativeNerveToCoherentUnstraightening F).left := by
  obtain ⟨g, ⟨H, _⟩, ⟨K, _⟩⟩ := relativeNerveToCoherentUnstraightening_homotopyInverseOver F hF
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse ⟨g.left, ⟨H⟩, ⟨K⟩⟩

end

end HigherToposTheory.RelativeNerve

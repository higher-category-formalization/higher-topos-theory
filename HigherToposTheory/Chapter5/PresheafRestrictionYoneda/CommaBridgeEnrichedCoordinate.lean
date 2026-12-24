module

import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import all HigherToposTheory.Chapter2.RepresentableCoherentUnstraightening
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.presheaves

open SimplicialPresheaf.Correspondence (inclusion apex asSCat)

noncomputable section

variable {B D E : SmallSimplicialCategory.{u}} {S X : SSet.{u}}

private abbrev homDiagram (i : B ⟶ D) (a : D) : SimplicialPresheafDiagram B :=
  ⟨enrichedHomPresheaf i a⟩

/-- The forward Hom map of the actual relative cone associated to a point-slice
probe, in the original old-base and chosen-apex coordinates. -/
private def relativeProbeForward (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (i : B ⟶ D) (a : D) (m : Over.mk p ⟶ coherentUnstraightening (φ ≫ i) a) (x : B) :
    ((coherentRelativeConeBase p φ).obj x ⟶[SSet.{u}] coherentRelativeConeApex p φ) ⟶
      (i.obj x ⟶[SSet.{u}] a) :=
  let g := coherentUnstraighteningHomEquiv p φ i a m
  homMap g.val (congrArg (fun k : B ⟶ D ↦ k.obj x) g.property.1) g.property.2

set_option backward.isDefEq.respectTransparency false in
private theorem relativeProbeForward_comp_evaluation (p : X ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) (a : D)
    (m : Over.mk p ⟶ coherentHomUnstraightening φ i a) (x : B) :
    relativeProbeForward p φ i a (m ≫ coherentHomUnstraighteningComparison φ i a) x =
      SimplicialPresheafDiagram.component
        (coherentStraighteningHomEquiv φ (Over.mk p) (homDiagram i a) m) x := by
  let F := homDiagram i a
  let r := coherentUnstraighteningHomEquiv p φ (inclusion F.presheaf) (apex F.presheaf)
  let e := coherentUnstraighteningHomEquiv p φ i a
  let g := r m
  have h : e (m ≫ coherentHomUnstraighteningComparison φ i a) = relativeEvalMarked p φ i a g := by
    rw [coherentHomUnstraighteningComparison_probe]
    exact e.apply_symm_apply _
  let c (g' : relativeMarkedIntoBase p φ i a) :=
    homMap g'.val (congrArg (fun k : B ⟶ D ↦ k.obj x) g'.property.1) g'.property.2
  exact (congrArg c h).trans ((relativeEvalMarked_forward p φ i a g x).trans
    (coherentStraighteningHomEquiv_mk_component φ p F m x).symm)

private abbrev changeRepresentableProbe (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (i : B ⟶ D) (a : D) (j : B ⟶ E) (b : E)
    (η : homDiagram i a ⟶ homDiagram j b)
    (m : Over.mk p ⟶ coherentUnstraightening (φ ≫ i) a) :
    Over.mk p ⟶ coherentUnstraightening (φ ≫ j) b :=
  m ≫ (coherentHomUnstraighteningIso φ i a).inv ≫
    (coherentUnstraighteningFunctor φ).map η ≫ coherentHomUnstraighteningComparison φ j b

set_option backward.isDefEq.respectTransparency false in
/-- On the original mixed Hom, changing the representable probe acts by the
given transformation at the actual old object. -/
theorem relativeProbeForward_changeRepresentable (p : X ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) (a : D) (j : B ⟶ E) (b : E)
    (η : homDiagram i a ⟶ homDiagram j b)
    (m : Over.mk p ⟶ coherentUnstraightening (φ ≫ i) a) (x : B) :
    relativeProbeForward p φ j b (changeRepresentableProbe p φ i a j b η m) x =
      relativeProbeForward p φ i a m x ≫ SimplicialPresheafDiagram.component η x := by
  let F := homDiagram i a
  let G := homDiagram j b
  let e := coherentHomUnstraighteningIso φ i a
  let m' := m ≫ e.inv
  have hh : m' ≫ coherentHomUnstraighteningComparison φ i a = m := by
    change (m ≫ e.inv) ≫ e.hom = m
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have he : changeRepresentableProbe p φ i a j b η m =
      (m' ≫ (coherentUnstraighteningFunctor φ).map η) ≫ coherentHomUnstraighteningComparison φ j b := by
    simp only [changeRepresentableProbe, m', e, Category.assoc]
  rw [he, relativeProbeForward_comp_evaluation]
  change SimplicialPresheafDiagram.component
    (coherentStraighteningHomEquiv φ (Over.mk p) G (m' ≫ coherentUnstraighteningMap φ η)) x = _
  rw [coherentStraighteningHomEquiv_naturality_diagram, SimplicialPresheafDiagram.component_comp,
    ← relativeProbeForward_comp_evaluation, hh]


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- The comparison uses the lifted tensor-unit map on the actual value. -/
private theorem liftedRepresentableDiagramIso_component
    {C : SmallSimplicialCategory.{u}} (a : C)
    (h : ∀ x : C, (x ⟶[SSet.{u}] a).KanComplex) (x : coherentYonedaLift C) :
    SimplicialPresheafDiagram.component (liftedRepresentableDiagramIso a h).hom x =
      (SSet.uliftFunctor.{u + 1, u}).map (unitNatIso.app (x.down ⟶[SSet.{u}] a)).hom := by
  unfold liftedRepresentableDiagramIso
  dsimp only [Iso.hom]
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

private abbrev classifierProbeCore {C : SmallSimplicialCategory.{u}} {S X : SSet.{u + 1}}
    (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ coherentYonedaLift C) (a : C)
    (h : ∀ x : C, (x ⟶[SSet.{u}] a).KanComplex)
    (m : Over.mk p ⟶ coherentUnstraightening (φ ≫ 𝟙 _) (coherentYonedaLiftObject a)) :=
  changeRepresentableProbe p φ (𝟙 _) (coherentYonedaLiftObject a)
    (coherentRepresentableKanLabel a h) coherentOppositeSpacesPoint
    (liftedRepresentableDiagramIso a h).hom m

set_option backward.isDefEq.respectTransparency false in
/-- Read the exact opposite classifier comparison on the actual mixed Hom,
before reversing the two slice representations. -/
theorem classifierProbeCore_forward {C : SmallSimplicialCategory.{u}} {S X : SSet.{u + 1}}
    (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ coherentYonedaLift C) (a : C)
    (h : ∀ x : C, (x ⟶[SSet.{u}] a).KanComplex)
    (m : Over.mk p ⟶ coherentUnstraightening (φ ≫ 𝟙 _) (coherentYonedaLiftObject a))
    (x : coherentYonedaLift C) :
    relativeProbeForward p φ (coherentRepresentableKanLabel a h) coherentOppositeSpacesPoint
        (classifierProbeCore p φ a h m) x =
      relativeProbeForward p φ (𝟙 _) (coherentYonedaLiftObject a) m x ≫
        (SSet.uliftFunctor.{u + 1, u}).map (unitNatIso.app (x.down ⟶[SSet.{u}] a)).hom := by
  rw [classifierProbeCore, relativeProbeForward_changeRepresentable, liftedRepresentableDiagramIso_component]

set_option backward.isDefEq.respectTransparency false in
private theorem pointedRightUnstraighteningRaw_projection {S : SSet.{u + 1}}
    (b : S ⟶ spaces.{u}.op) :
    ((coherentRepresentableUnstraighteningIso (coherentOppositeSpacesLabel b)
      coherentOppositeSpacesPoint).inv ≫ (coherentPointedRightUnstraighteningIso b).hom).left ≫
        pullback.fst (SSet.opFunctor.map pointedSpacesProjection) b =
      pullback.fst (simplicialOvercategoryProjection liftedPoint)
        ((coherentRealizationAdjunction.homEquiv S _) (coherentOppositeSpacesLabel b)) ≫
        liftedSliceToOpposite.hom := by
  unfold coherentPointedRightUnstraighteningIso
  simp only [Iso.trans_hom, Iso.inv_hom_id_assoc]
  exact IsPullback.isoPullback_hom_fst _

set_option backward.isDefEq.respectTransparency false in
private theorem representableOpposite_label_eq {C : SmallSimplicialCategory.{u}} {S : SSet.{u + 1}}
    (φ : coherentRealization.obj S ⟶ coherentYonedaLift C) (a : C)
    (h : ∀ x : C, (x ⟶[SSet.{u}] a).KanComplex) :
    coherentOppositeSpacesLabel (coherentRepresentableOppositeSpacesDiagram φ a h) =
      φ ≫ coherentRepresentableKanLabel a h := by
  apply (coherentRealizationAdjunction.homEquiv S _).injective
  rw [coherentOppositeSpacesLabel, Equiv.apply_symm_apply]
  change (_ ≫ liftedNerveIso.hom ≫ oppositeSpacesIso.inv) ≫
      oppositeSpacesIso.hom ≫ liftedNerveIso.inv = _
  simp [Category.assoc]

private abbrev pointSliceProjection {S : SSet.{u + 1}}
    (ψ : coherentRealization.obj S ⟶ coherentOppositeSpaces.{u}) :=
  pullback.fst (simplicialOvercategoryProjection liftedPoint)
    ((coherentRealizationAdjunction.homEquiv S _) ψ) ≫ liftedSliceToOpposite.hom

set_option backward.isDefEq.respectTransparency false in
private theorem pointedComparison_rawCast {S : SSet.{u + 1}} (b : S ⟶ spaces.{u}.op)
    (ψ : coherentRealization.obj S ⟶ coherentOppositeSpaces.{u})
    (hψ : coherentOppositeSpacesLabel b = ψ) :
    ((coherentRepresentableUnstraighteningIso ψ coherentOppositeSpacesPoint).inv ≫
        (eqToIso (congrArg (fun k ↦ coherentRepresentableUnstraightening k coherentOppositeSpacesPoint)
          hψ.symm)).hom ≫ (coherentPointedRightUnstraighteningIso b).hom).left ≫
        pullback.fst (SSet.opFunctor.map pointedSpacesProjection) b =
      pointSliceProjection ψ := by
  subst ψ
  simpa only [eqToIso_refl, Iso.refl_hom, Category.id_comp] using
    pointedRightUnstraighteningRaw_projection b

set_option backward.isDefEq.respectTransparency false in
private theorem representableOpposite_projectCore {C : SmallSimplicialCategory.{u}} {S X : SSet.{u + 1}}
    (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ coherentYonedaLift C) (a : C)
    (h : ∀ x : C, (x ⟶[SSet.{u}] a).KanComplex)
    (m : Over.mk p ⟶ coherentUnstraightening φ (coherentYonedaLiftObject a)) :
    (m ≫ (coherentRepresentableOppositeSpacesDiagramIso φ a h).hom).left ≫
        pullback.fst (SSet.opFunctor.map pointedSpacesProjection) (coherentRepresentableOppositeSpacesDiagram φ a h) =
      (classifierProbeCore p φ a h (m ≫ (eqToIso (congrArg
        (fun ψ ↦ coherentUnstraightening ψ (coherentYonedaLiftObject a)) (Category.comp_id φ).symm)).hom)).left ≫
          pointSliceProjection (φ ≫ coherentRepresentableKanLabel a h) := by
  let ψ := φ ≫ coherentRepresentableKanLabel a h
  let b := coherentRepresentableOppositeSpacesDiagram φ a h
  let E := (coherentRepresentableUnstraighteningIso ψ coherentOppositeSpacesPoint).inv ≫
    (eqToIso (congrArg (fun k ↦ coherentRepresentableUnstraightening k coherentOppositeSpacesPoint)
      (representableOpposite_label_eq φ a h).symm)).hom ≫
    (coherentPointedRightUnstraighteningIso b).hom
  let r := classifierProbeCore p φ a h (m ≫ (eqToIso (congrArg
    (fun ψ ↦ coherentUnstraightening ψ (coherentYonedaLiftObject a)) (Category.comp_id φ).symm)).hom)
  have hcomp : m ≫ (coherentRepresentableOppositeSpacesDiagramIso φ a h).hom = r ≫ E := by
    simp only [coherentRepresentableOppositeSpacesDiagramIso, coherentRepresentableUnstraighteningIso,
      E, r, ψ, b, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Category.assoc, eqToIso.inv]
    rfl
  rw [hcomp, Over.comp_left, Category.assoc]
  exact congrArg (r.left ≫ ·) (pointedComparison_rawCast b ψ (representableOpposite_label_eq φ a h))

end
end HigherToposTheory.presheaves

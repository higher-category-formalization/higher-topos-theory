module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.TwistedYonedaClassification
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndReadback
import all HigherToposTheory.Chapter2.CoherentUnstraighteningEnrichment
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherToposTheory.Chapter1.LocalizedKanMaps
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.FilteredUniverse
import all LeanFormalizations.Quasicategories.TwistedArrowMappingSpace
import LeanFormalizations.Quasicategories.PointOvercategoryYoneda
import LeanFormalizations.Quasicategories.EdgeTransport

/-!
# Readback of the original end through the two Yoneda classifiers

The original end of the two diagrams is the mapping space between right
fibrations on the literal product base. The classifier comparison and its
fiber restrictions use the same maps of right fibrations.
-/

public section

set_option autoImplicit false

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {K C : SSet.{u}} {Z E : K ⟶ C}

private abbrev LiftEnd := SSet.uliftFunctor.{u + 1,u}

/-- The original end section as a morphism over `K × Kᵒᵖ`. -/
def originalEndSection (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    endSourceFibration K ⟶ endTargetFibration Z E :=
  (sliceZeroHomEquiv _ _).symm (SSet.yonedaEquiv (s ≫ (endSliceMappingIso Z E).hom))

/-- The test point in the right mapping space representing the specified
edge of the original diagram quasicategory. -/
def diagramEdgeRightTransformation
    (e : ((ihom K).obj C).Edge (diagramVertex Z) (diagramVertex E)) :
    (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E :=
  SSet.yonedaEquiv.symm ((rightMappingSpaceVertexEquiv (diagramVertex Z) (diagramVertex E)).symm e)

set_option backward.isDefEq.respectTransparency false in
theorem originalEndSection_left
    (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    (originalEndSection s).left =
      lift (𝟙 (twistedArrow K)) (stdSimplex.isTerminalObj₀.from _) ≫
        (endFamilyEquiv Z E Δ[0] s).val := by
  unfold originalEndSection
  rw [SSet.yonedaEquiv_comp, endSliceMappingIso_hom_app, Equiv.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On the original twisted index, the section of a diagram edge evaluates
the same edge after the entire indexing simplex has been edgewise subdivided. -/
theorem originalEndSection_diagramEdge_app
    (e : ((ihom K).obj C).Edge (diagramVertex Z) (diagramVertex E))
    (d : SimplexCategoryᵒᵖ) (b : (twistedArrow K).obj d) :
    ((originalEndSection (diagramEdgeRightTransformation e ≫ rightTransformationsToEnd Z E)).left ≫
        pullback.fst (twistedArrowProjection C) (endBaseMap Z E)).app d b =
      ((ihom.ev K).app C).app (twistedArrowOrdinal.op.obj d)
        (b, (SSet.const (Y := twistedArrow ((ihom K).obj C)) e.edge :
          (twistedArrow K) ⟶ _).app d b) := by
  let t := diagramEdgeRightTransformation e
  have ht : t ≫ transformationArrows Z E =
      (SSet.const (Y := twistedArrow ((ihom K).obj C)) e.edge : Δ[0] ⟶ _) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    change (twistedArrowFiberInclusion _ _).app (op ⦋0⦌)
      ((rightMappingSpaceToTwistedArrowFiber _ _).app (op ⦋0⦌) (SSet.yonedaEquiv t)) = e.edge
    rw [rightMappingSpaceToTwistedArrowFiber_vertex]
    simp only [t, diagramEdgeRightTransformation, Equiv.apply_symm_apply]
  rw [originalEndSection_left, Category.assoc, endFamilyEquiv_fst,
    rightTransformationEndFamily_of_test]
  change ((ihom.ev K).app C).app _ (b, (t ≫ transformationArrows Z E).app d
    ((stdSimplex.isTerminalObj₀.from (twistedArrow K)).app d b)) = _
  rw [ht]
  exact congrArg (fun f : twistedArrow K ⟶ twistedArrow ((ihom K).obj C) ↦
    ((ihom.ev K).app C).app _ (b, f.app d b)) (SSet.comp_const (stdSimplex.isTerminalObj₀.from (twistedArrow K)) e.edge)

private abbrev liftedOver (S : SSet.{u}) := Over.post (X := S) LiftEnd

/-- The two-variable printed label for the original source of the end. -/
abbrev classifiedEndSource (K : SSet.{u}) :=
  coherentPointedRightUnstraightening (rightYonedaLabel K)

/-- The printed target label, pulled back along the original two diagrams. -/
def endTargetYonedaLabel (Z E : K ⟶ C) :
    (SSet.uliftFunctor.{u + 1,u}).obj (K ⨯ K.op) ⟶ spaces.{u}.op :=
  LiftEnd.map (endBaseMap Z E) ≫ rightYonedaLabel C

/-- The coherent unstraightening of the original end target's printed label. -/
abbrev classifiedEndTarget (Z E : K ⟶ C) :=
  coherentPointedRightUnstraightening (endTargetYonedaLabel Z E)

set_option backward.isDefEq.respectTransparency false in
private def pointedBaseChange {S T : SSet.{u + 1}} (g : S ⟶ T) (b : T ⟶ spaces.{u}.op) :
    (Over.pullback g).obj (coherentPointedRightUnstraightening b) ≅
      coherentPointedRightUnstraightening (g ≫ b) :=
  (Over.pullback g).mapIso (coherentPointedRightUnstraighteningIso b) ≪≫
    ((Over.pullbackComp g b).app (Over.mk (opFunctor.map pointedSpacesProjection.{u}))).symm ≪≫
    (coherentPointedRightUnstraighteningIso (g ≫ b)).symm

set_option backward.isDefEq.respectTransparency false in
private def liftedTargetPullbackIso (Z E : K ⟶ C) :
    (liftedOver (K ⨯ K.op)).obj (endTargetFibration Z E) ≅
      (Over.pullback (LiftEnd.map (endBaseMap Z E))).obj
        (Over.mk (LiftEnd.map (twistedArrowProjection C))) := by
  let : PreservesLimitsOfShape WalkingCospan LiftEnd.{u} := by
    unfold LiftEnd SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  let h := (IsPullback.of_hasPullback (twistedArrowProjection C) (endBaseMap Z E)).map LiftEnd
  exact Over.isoMk h.isoPullback h.isoPullback_hom_snd

/-- The map from the literal lifted `Tw(C)` pullback to the unstraightening
of the printed target label. -/
def endTargetYonedaMap (Z E : K ⟶ C) :
    (Over.post (SSet.uliftFunctor.{u + 1,u})).obj (endTargetFibration Z E) ⟶
      classifiedEndTarget Z E :=
  (liftedTargetPullbackIso Z E).hom ≫
    (Over.pullback (LiftEnd.map (endBaseMap Z E))).map (twistedProjectionYonedaMap C) ≫
    (pointedBaseChange (LiftEnd.map (endBaseMap Z E)) (rightYonedaLabel C)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem pointedUnstraightening_right {S : SSet.{u + 1}} (b : S ⟶ spaces.{u}.op) :
    rightFibrations (coherentPointedRightUnstraightening b).hom := by
  let r := coherentPointedRightUnstraighteningIso b
  have h : rightFibrations (pullback.snd (SSet.opFunctor.map pointedSpacesProjection) b) :=
    rightFibrations.pullback_snd _ _
      ((leftFibrations_iff_op_rightFibrations _).1 leftFibrations_pointedSpacesProjection)
  exact (rightFibrations.arrow_mk_iso_iff (Arrow.isoMk ((Over.forget S).mapIso r) (Iso.refl _)
    (by simpa using r.hom.w))).2 h

set_option backward.isDefEq.respectTransparency false in
private theorem homotopicOver_pullback {S T : SSet.{u}} {P Q : Over S} (a : T ⟶ S)
    {f g : P ⟶ Q} (h : SimplicialHomotopicOver f g) :
    SimplicialHomotopicOver ((Over.pullback a).map f) ((Over.pullback a).map g) := by
  obtain ⟨H, hH⟩ := h
  let p := pullback.fst P.hom a
  let q := pullback.snd P.hom a
  let l := p ▷ (Δ[1] : SSet.{u}) ≫ H.h
  let r := fst _ (Δ[1] : SSet.{u}) ≫ q
  have c : l ≫ Q.hom = r ≫ a := by
    dsimp only [l, r, p, q]
    rw [Category.assoc, hH, whiskerRight_fst_assoc, Category.assoc, pullback.condition]
  let k := pullback.lift l r c
  have map_fst (j : P ⟶ Q) :
      ((Over.pullback a).map j).left ≫ pullback.fst Q.hom a = p ≫ j.left :=
    pullback.lift_fst _ _ _
  have map_snd (j : P ⟶ Q) :
      ((Over.pullback a).map j).left ≫ pullback.snd Q.hom a = q :=
    pullback.lift_snd _ _ _
  refine ⟨homotopyOfSliceCylinder k ?_ ?_, pullback.lift_snd _ _ _⟩
  · apply pullback.hom_ext
    · change (ι₀ ≫ k) ≫ pullback.fst Q.hom a =
        ((Over.pullback a).map f).left ≫ pullback.fst Q.hom a
      rw [Category.assoc, show k ≫ pullback.fst Q.hom a = l from pullback.lift_fst _ _ _,
        map_fst]
      dsimp only [l]
      rw [SSet.ι₀_comp_assoc, H.h₀]
    · change (_ ≫ _) ≫ pullback.snd Q.hom a = _
      rw [Category.assoc, show k ≫ pullback.snd Q.hom a = r from pullback.lift_snd _ _ _,
        map_snd]
      exact SSet.ι₀_fst_assoc _ q
  · apply pullback.hom_ext
    · change (_ ≫ _) ≫ pullback.fst Q.hom a = _
      rw [Category.assoc, show k ≫ pullback.fst Q.hom a = l from pullback.lift_fst _ _ _,
        map_fst]
      dsimp only [l]
      rw [SSet.ι₁_comp_assoc, H.h₁]
    · change (_ ≫ _) ≫ pullback.snd Q.hom a = _
      rw [Category.assoc, show k ≫ pullback.snd Q.hom a = r from pullback.lift_snd _ _ _,
        map_snd]
      exact SSet.ι₁_fst_assoc _ q

private theorem inverseOver_pullback {S T : SSet.{u}} {P Q : Over S} (a : T ⟶ S)
    {f : P ⟶ Q} (h : HasSimplicialHomotopyInverseOver f) :
    HasSimplicialHomotopyInverseOver ((Over.pullback a).map f) := by
  obtain ⟨g, h, k⟩ := h
  refine ⟨(Over.pullback a).map g, ?_, ?_⟩
  · simpa only [(Over.pullback a).map_comp, (Over.pullback a).map_id P]
      using homotopicOver_pullback a h
  · simpa only [(Over.pullback a).map_comp, (Over.pullback a).map_id Q]
      using homotopicOver_pullback a k

set_option backward.isDefEq.respectTransparency false in
private theorem inverseOver_isoComp {S : SSet.{u}} {A B P Q : Over S}
    (e : A ≅ P) (j : Q ≅ B) {f : P ⟶ Q} (h : HasSimplicialHomotopyInverseOver f) :
    HasSimplicialHomotopyInverseOver (e.hom ≫ f ≫ j.hom) := by
  obtain ⟨g, h, k⟩ := h
  refine ⟨j.inv ≫ g ≫ e.inv, ?_, ?_⟩
  · simpa only [Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id, Category.id_comp,
      Iso.hom_inv_id] using homotopicOver_whisker e.hom e.inv h
  · simpa only [Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id, Category.id_comp,
      Iso.inv_hom_id] using homotopicOver_whisker j.inv j.hom k

private theorem twistedYonedaInverseOver (X : SSet.{u}) [X.Quasicategory] :
    HasSimplicialHomotopyInverseOver (twistedProjectionYonedaMap X) :=
  ((rightFibrationPointwiseEquivalence_tfae (twistedProjectionYonedaMap X)
    (rightFibrations_ulift (rightFibrations_twistedArrowProjection X))
    (pointedUnstraightening_right (rightYonedaLabel X))).out 1 2).1
      (twistedProjectionYonedaMap_pointwise X)

/-- The target classifier has an inverse up to a homotopy over the full
lifted product base. -/
theorem endTargetYonedaMap_inverse (Z E : K ⟶ C) [C.Quasicategory] :
    HasSimplicialHomotopyInverseOver (endTargetYonedaMap Z E) :=
  inverseOver_isoComp (liftedTargetPullbackIso Z E)
    (pointedBaseChange (LiftEnd.map (endBaseMap Z E)) (rightYonedaLabel C))
    (inverseOver_pullback _ (twistedYonedaInverseOver C))

/-- Send the original section to a map between the two coherent
unstraightenings, using the inverse to the source comparison over the base. -/
def classifiedOriginalEndSection [K.Quasicategory]
    (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    classifiedEndSource K ⟶ classifiedEndTarget Z E :=
  (twistedYonedaInverseOver K).choose ≫
    (liftedOver (K ⨯ K.op)).map (originalEndSection s) ≫ endTargetYonedaMap Z E

set_option backward.isDefEq.respectTransparency false in
/-- The comparison square for the transported map commutes by a homotopy
whose base projection is constant. -/
theorem classifiedOriginalEndSection_square [K.Quasicategory]
    (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    SimplicialHomotopicOver (twistedProjectionYonedaMap K ≫ classifiedOriginalEndSection s)
      ((Over.post (SSet.uliftFunctor.{u + 1,u})).map (originalEndSection s) ≫ endTargetYonedaMap Z E) := by
  let f := (liftedOver (K ⨯ K.op)).map (originalEndSection s) ≫ endTargetYonedaMap Z E
  simpa only [classifiedOriginalEndSection, Category.id_comp, Category.assoc, f] using
    homotopicOver_whisker (𝟙 _) f (twistedYonedaInverseOver K).choose_spec.1

private def sliceSectionPoint {S : SSet.{u}} {P Q : Over S} (f : P ⟶ Q) :
    (Δ[0] : SSet.{u}) ⟶ sectionSpace Q.hom P.hom :=
  (sectionSpaceHomEquiv Q.hom P.hom Δ[0]).symm
    ⟨fst P.left Δ[0] ≫ f.left, by rw [Category.assoc, f.w]⟩

private theorem sectionCylinderEndpoint {S : SSet.{u}} {P Q : Over S}
    (i : Fin 2) (k : P.left ⊗ (Δ[1] : SSet.{u}) ⟶ Q.left)
    (hk : k ≫ Q.hom = fst P.left Δ[1] ≫ P.hom)
    (f : P ⟶ Q) (hi : P.left ◁ stdSimplex.δ i ≫ k = fst P.left Δ[0] ≫ f.left) :
    stdSimplex.δ i ≫ (sectionSpaceHomEquiv Q.hom P.hom Δ[1]).symm ⟨k, hk⟩ =
      sliceSectionPoint f := by
  apply (sectionSpaceHomEquiv Q.hom P.hom Δ[0]).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_parameter]
  simpa only [sliceSectionPoint, Equiv.apply_symm_apply] using hi

set_option backward.isDefEq.respectTransparency false in
private theorem homotopicOver_iff_sectionPoints {S : SSet.{u}} {P Q : Over S} (f g : P ⟶ Q) :
    SimplicialHomotopicOver f g ↔
      Nonempty (SSet.Homotopy (sliceSectionPoint f) (sliceSectionPoint g)) := by
  constructor
  · rintro ⟨H, hBase⟩
    let k := (sectionSpaceHomEquiv Q.hom P.hom Δ[1]).symm ⟨H.h, hBase⟩
    have h₀ : stdSimplex.δ (1 : Fin 2) ≫ k = sliceSectionPoint f := by
      apply sectionCylinderEndpoint
      rw [whiskerLeft_δ_source, Category.assoc, H.h₀]
    have h₁ : stdSimplex.δ (0 : Fin 2) ≫ k = sliceSectionPoint g := by
      apply sectionCylinderEndpoint
      rw [whiskerLeft_δ_target, Category.assoc, H.h₁]
    refine ⟨homotopyOfSliceCylinder (snd _ _ ≫ k) ?_ ?_⟩
    · simpa only [SSet.ι₀_snd_assoc, stdSimplex.δ_one_eq_const] using h₀
    · simpa only [SSet.ι₁_snd_assoc, stdSimplex.δ_zero_eq_const] using h₁
  · rintro ⟨H⟩
    let p := lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 Δ[1])
    let k := p ≫ H.h
    have hp (i : Fin 2) : stdSimplex.δ i ≫ p = lift (𝟙 Δ[0]) (stdSimplex.δ i) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [p]
    have h₀ : stdSimplex.δ (1 : Fin 2) ≫ k = sliceSectionPoint f := by
      rw [← Category.assoc, hp, stdSimplex.δ_one_eq_const]
      exact H.h₀
    have h₁ : stdSimplex.δ (0 : Fin 2) ≫ k = sliceSectionPoint g := by
      rw [← Category.assoc, hp, stdSimplex.δ_zero_eq_const]
      exact H.h₁
    let l := sectionSpaceHomEquiv Q.hom P.hom Δ[1] k
    let j := lift (𝟙 P.left) (stdSimplex.isTerminalObj₀.from P.left)
    refine ⟨homotopyOfSliceCylinder l.val ?_ ?_, l.property⟩
    · have h := sectionSpaceHomEquiv_comp_parameter Q.hom P.hom k (stdSimplex.δ (1 : Fin 2))
      rw [h₀, whiskerLeft_δ_source] at h
      simpa only [sliceSectionPoint, Equiv.apply_symm_apply, ← Category.assoc, lift_fst, Category.id_comp, l, j]
        using congrArg (j ≫ ·) h.symm
    · have h := sectionSpaceHomEquiv_comp_parameter Q.hom P.hom k (stdSimplex.δ (0 : Fin 2))
      rw [h₁, whiskerLeft_δ_target] at h
      simpa only [sliceSectionPoint, Equiv.apply_symm_apply, ← Category.assoc, lift_fst, Category.id_comp, l, j]
        using congrArg (j ≫ ·) h.symm

private theorem isEquiv_homotopicOver {S : SSet.{u}} {P Q : Over S} (hQ : rightFibrations Q.hom) :
    Equivalence (SimplicialHomotopicOver (P := P) (Q := Q)) := by
  let X : KanHomotopyCategory.{u} := ⟨Δ[0], kanComplex_standardPoint⟩
  let Y : KanHomotopyCategory.{u} := ⟨sectionSpace Q.hom P.hom, kanComplex_sectionSpace_right hQ _⟩
  have eq (f g : P ⟶ Q) : SimplicialHomotopicOver f g ↔
      KanHomotopyCategory.classOf (X := X) (Y := Y) (sliceSectionPoint f) =
        KanHomotopyCategory.classOf (X := X) (Y := Y) (sliceSectionPoint g) :=
    (homotopicOver_iff_sectionPoints f g).trans
      (KanHomotopyCategory.classOf_eq_iff_homotopy (X := X) (Y := Y)
        (sliceSectionPoint f) (sliceSectionPoint g)).symm
  exact ⟨fun _ ↦ (eq _ _).2 rfl, fun h ↦ (eq _ _).2 ((eq _ _).1 h).symm,
    fun h k ↦ (eq _ _).2 (((eq _ _).1 h).trans ((eq _ _).1 k))⟩

set_option backward.isDefEq.respectTransparency false in
private theorem homotopicOver_cancel {S : SSet.{u}} {P Q R : Over S} {f g : P ⟶ Q}
    {a : Q ⟶ R} (hQ : rightFibrations Q.hom) (ha : HasSimplicialHomotopyInverseOver a)
    (h : SimplicialHomotopicOver (f ≫ a) (g ≫ a)) : SimplicialHomotopicOver f g := by
  obtain ⟨b, h₁, _⟩ := ha
  let eq := isEquiv_homotopicOver (P := P) hQ
  have hF : SimplicialHomotopicOver (f ≫ a ≫ b) f := by
    simpa only [Category.assoc, Category.comp_id] using homotopicOver_whisker f (𝟙 _) h₁
  have hG : SimplicialHomotopicOver (g ≫ a ≫ b) g := by
    simpa only [Category.assoc, Category.comp_id] using homotopicOver_whisker g (𝟙 _) h₁
  have hFG : SimplicialHomotopicOver (f ≫ a ≫ b) (g ≫ a ≫ b) := by
    simpa only [Category.assoc, Category.id_comp] using homotopicOver_whisker (𝟙 _) b h
  exact eq.trans (eq.symm hF) (eq.trans hFG hG)

set_option backward.isDefEq.respectTransparency false in
private theorem homotopicOver_of_lift {S : SSet.{u}} {P Q : Over S} {f g : P ⟶ Q}
    (h : SimplicialHomotopicOver ((liftedOver S).map f) ((liftedOver S).map g)) :
    SimplicialHomotopicOver f g := by
  obtain ⟨H, hBase⟩ := h
  let ff := fullyFaithfulSSetULift.{u,u+1}
  let e := liftCylinderIso.{u,u+1} P.left
  let k := ff.preimage (e.hom ≫ H.h)
  have hk : LiftEnd.map k = e.hom ≫ H.h := ff.map_preimage _
  have hFst : e.hom ≫ fst (LiftEnd.obj P.left) Δ[1] = LiftEnd.map (fst P.left Δ[1]) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨p, t⟩
    rfl
  refine ⟨homotopyOfSliceCylinder k (ff.map_injective ?_) (ff.map_injective ?_),
    ff.map_injective ?_⟩
  · rw [Functor.map_comp, hk, ← Category.assoc, liftCylinderIso_ι₀, H.h₀]
    rfl
  · rw [Functor.map_comp, hk, ← Category.assoc, liftCylinderIso_ι₁, H.h₁]
    rfl
  · change LiftEnd.map (k ≫ Q.hom) = LiftEnd.map (fst P.left Δ[1] ≫ P.hom)
    rw [Functor.map_comp, Functor.map_comp, hk, Category.assoc]
    change e.hom ≫ H.h ≫ ((liftedOver S).obj Q).hom = _
    rw [hBase, ← Category.assoc]
    change (e.hom ≫ fst (LiftEnd.obj P.left) Δ[1]) ≫ LiftEnd.map P.hom = _
    rw [hFst]

set_option backward.isDefEq.respectTransparency false in
private theorem homotopicOver_lift {S : SSet.{u}} {P Q : Over S} {f g : P ⟶ Q}
    (h : SimplicialHomotopicOver f g) :
    SimplicialHomotopicOver ((liftedOver S).map f) ((liftedOver S).map g) := by
  obtain ⟨H, hBase⟩ := h
  let e := liftCylinderIso.{u,u+1} P.left
  let k := e.inv ≫ LiftEnd.map H.h
  have hFst : e.inv ≫ LiftEnd.map (fst P.left Δ[1]) = fst (LiftEnd.obj P.left) Δ[1] := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro z
    rfl
  refine ⟨homotopyOfSliceCylinder k ?_ ?_, ?_⟩
  · change ι₀ ≫ e.inv ≫ LiftEnd.map H.h = LiftEnd.map f.left
    rw [← liftCylinderIso_ι₀ P.left, Category.assoc, e.hom_inv_id_assoc, ← Functor.map_comp,
      H.h₀]
  · change ι₁ ≫ e.inv ≫ LiftEnd.map H.h = LiftEnd.map g.left
    rw [← liftCylinderIso_ι₁ P.left, Category.assoc, e.hom_inv_id_assoc, ← Functor.map_comp,
      H.h₁]
  · change (e.inv ≫ LiftEnd.map H.h) ≫ LiftEnd.map Q.hom =
        fst (LiftEnd.obj P.left) Δ[1] ≫ LiftEnd.map P.hom
    rw [Category.assoc, ← Functor.map_comp, hBase, Functor.map_comp, ← Category.assoc, hFst]

/-- The remaining Yoneda comparison for a specified edge. Both maps are
maps of the two coherent unstraightenings over the same lifted product. -/
def ClassifiedEndSectionMatchesEdge [K.Quasicategory]
    (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E)
    (e : ((ihom K).obj C).Edge (diagramVertex Z) (diagramVertex E)) : Prop :=
  SimplicialHomotopicOver (classifiedOriginalEndSection s)
    (classifiedOriginalEndSection (diagramEdgeRightTransformation e ≫ rightTransformationsToEnd Z E))

set_option backward.isDefEq.respectTransparency false in
/-- A comparison in the classified slice gives a single homotopy in the
original slice. It retains the original projection throughout the cylinder. -/
theorem originalEndSection_homotopicOfClassified [K.Quasicategory] [C.Quasicategory]
    {s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E}
    {e : ((ihom K).obj C).Edge (diagramVertex Z) (diagramVertex E)}
    (h : ClassifiedEndSectionMatchesEdge s e) :
    SimplicialHomotopicOver (originalEndSection s)
      (originalEndSection (diagramEdgeRightTransformation e ≫ rightTransformationsToEnd Z E)) := by
  let t := diagramEdgeRightTransformation e ≫ rightTransformationsToEnd Z E
  let a := twistedProjectionYonedaMap K
  let b := endTargetYonedaMap Z E
  let eq := isEquiv_homotopicOver (P := (liftedOver (K ⨯ K.op)).obj (endSourceFibration K))
    (pointedUnstraightening_right (endTargetYonedaLabel Z E))
  have hst : SimplicialHomotopicOver (a ≫ classifiedOriginalEndSection s)
      (a ≫ classifiedOriginalEndSection t) := by
    simpa only [Category.comp_id] using homotopicOver_whisker a (𝟙 _) h
  have hs := classifiedOriginalEndSection_square s
  have ht := classifiedOriginalEndSection_square t
  have hBase : rightFibrations ((liftedOver (K ⨯ K.op)).obj (endTargetFibration Z E)).hom :=
    rightFibrations_ulift (rightFibrations_endTarget Z E)
  exact homotopicOver_of_lift (homotopicOver_cancel (a := b) hBase (endTargetYonedaMap_inverse Z E)
    (eq.trans (eq.symm hs) (eq.trans hst ht)))

set_option backward.isDefEq.respectTransparency false in
/-- The comparison on the two classified labels is equivalent to a single
homotopy over the literal base between the corresponding original sections. -/
theorem classifiedEndSectionMatchesEdge_iff [K.Quasicategory] [C.Quasicategory]
    (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E)
    (e : ((ihom K).obj C).Edge (diagramVertex Z) (diagramVertex E)) :
    ClassifiedEndSectionMatchesEdge s e ↔
      SimplicialHomotopicOver (originalEndSection s)
        (originalEndSection (diagramEdgeRightTransformation e ≫ rightTransformationsToEnd Z E)) := by
  constructor
  · exact originalEndSection_homotopicOfClassified
  · intro h
    simpa only [ClassifiedEndSectionMatchesEdge, classifiedOriginalEndSection, Category.assoc] using
      homotopicOver_whisker (twistedYonedaInverseOver K).choose (endTargetYonedaMap Z E)
        (homotopicOver_lift h)

/-- The map between the original strict twisted fibers at a vertex of the
actual two-variable base. Its target is the pullback of `Tw(C)`, with the
two chosen diagram endpoints. -/
def originalEndSectionFiber (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E)
    (v : (Δ[0] : SSet.{u}) ⟶ K ⨯ K.op) :
    pullback (twistedArrowProjection K) v ⟶
      pullback (twistedArrowProjection C) (v ≫ endBaseMap Z E) :=
  strictFiberMap (originalEndSection s) v ≫
    (pullbackLeftPullbackSndIso (twistedArrowProjection C) (endBaseMap Z E) v).hom

set_option backward.isDefEq.respectTransparency false in
/-- The fiber map has the literal section as its first projection. This
equation holds on all simplices of the strict source fiber. -/
theorem originalEndSectionFiber_fst (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E)
    (v : (Δ[0] : SSet.{u}) ⟶ K ⨯ K.op) :
    originalEndSectionFiber s v ≫ pullback.fst (twistedArrowProjection C) (v ≫ endBaseMap Z E) =
      pullback.fst (twistedArrowProjection K) v ≫ (originalEndSection s).left ≫
        pullback.fst (twistedArrowProjection C) (endBaseMap Z E) := by
  unfold originalEndSectionFiber
  rw [Category.assoc, pullbackLeftPullbackSndIso_hom_fst, ← Category.assoc]
  exact congrArg (· ≫ pullback.fst (twistedArrowProjection C) (endBaseMap Z E))
    (pullback.lift_fst _ _ _) |>.trans (Category.assoc _ _ _)

/-- Restrict the same original homotopy to every strict twisted fiber. -/
theorem originalEndSectionFiber_homotopicOfClassified [K.Quasicategory] [C.Quasicategory]
    {s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E}
    {e : ((ihom K).obj C).Edge (diagramVertex Z) (diagramVertex E)}
    (h : ClassifiedEndSectionMatchesEdge s e) (v : (Δ[0] : SSet.{u}) ⟶ K ⨯ K.op) :
    Nonempty (SSet.Homotopy (originalEndSectionFiber s v)
      (originalEndSectionFiber (diagramEdgeRightTransformation e ≫ rightTransformationsToEnd Z E) v)) := by
  obtain ⟨H⟩ := homotopicOver_strictFiber (originalEndSection_homotopicOfClassified h) v
  exact KanHomotopyCategory.homotopy_postcomp H
    (pullbackLeftPullbackSndIso (twistedArrowProjection C) (endBaseMap Z E) v).hom

/-- The geometric classes on the original strict twisted fibers agree.
This is the form used for comparison with precomposition. -/
theorem originalEndSectionFiber_class_eq_ofClassified [K.Quasicategory] [C.Quasicategory]
    {s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E}
    {e : ((ihom K).obj C).Edge (diagramVertex Z) (diagramVertex E)}
    (h : ClassifiedEndSectionMatchesEdge s e) (v : (Δ[0] : SSet.{u}) ⟶ K ⨯ K.op) :
    toKanHomotopyCategory.map (originalEndSectionFiber s v) =
      toKanHomotopyCategory.map
        (originalEndSectionFiber (diagramEdgeRightTransformation e ≫ rightTransformationsToEnd Z E) v) := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (pullback (twistedArrowProjection C) (v ≫ endBaseMap Z E)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_twistedArrowProjection C) _
  exact (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2
    (originalEndSectionFiber_homotopicOfClassified h v)

/-- The readback homotopy can be restricted along any map into the original
two-variable base. Vertex fibers use this same change of base. -/
theorem originalEndSection_restrict_homotopicOfClassified [K.Quasicategory] [C.Quasicategory]
    {s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E}
    {e : ((ihom K).obj C).Edge (diagramVertex Z) (diagramVertex E)}
    (h : ClassifiedEndSectionMatchesEdge s e) {A : SSet.{u}} (a : A ⟶ K ⨯ K.op) :
    SimplicialHomotopicOver ((Over.pullback a).map (originalEndSection s))
      ((Over.pullback a).map
        (originalEndSection (diagramEdgeRightTransformation e ≫ rightTransformationsToEnd Z E))) :=
  homotopicOver_pullback a (originalEndSection_homotopicOfClassified h)

set_option backward.isDefEq.respectTransparency false in
private theorem originalEndSection_edgeAt {K C : SSet.{u}} {Z E : K ⟶ C}
    (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) (b : K _⦋1⦌) :
    ((originalEndSection s).left ≫ pullback.fst (twistedArrowProjection C) (endBaseMap Z E)).app
      (op ⦋0⦌) b = MappingEnd.edgeAt s b := by
  rw [originalEndSection_left, Category.assoc]
  let w := stdSimplex.isTerminalObj₀.from (twistedArrow K)
  have hw : w.app (op ⦋0⦌) b = stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; exact Fin.eq_zero _)
  change ((endFamilyEquiv Z E Δ[0] s).val ≫
      pullback.fst (twistedArrowProjection C) (endBaseMap Z E)).app (op ⦋0⦌)
        (b, w.app (op ⦋0⦌) b) = _
  rw [hw]
  exact endFamilyEquiv_edgeAt Z E s b

set_option backward.isDefEq.respectTransparency false in
/-- On a vertex of an actual strict fiber, the first projection evaluates
the original section at the underlying arrow of the index. -/
theorem originalEndSectionFiber_edgeAt (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E)
    (v : (Δ[0] : SSet.{u}) ⟶ K ⨯ K.op)
    (b : (pullback (twistedArrowProjection K) v) _⦋0⦌) :
    ((originalEndSectionFiber s v) ≫ pullback.fst (twistedArrowProjection C)
      (v ≫ endBaseMap Z E)).app (op ⦋0⦌) b =
      MappingEnd.edgeAt s ((pullback.fst (twistedArrowProjection K) v).app (op ⦋0⦌) b) := by
  rw [originalEndSectionFiber_fst, ← Category.assoc (pullback.fst _ _)]
  change ((originalEndSection s).left ≫ pullback.fst _ _).app (op ⦋0⦌)
    ((pullback.fst (twistedArrowProjection K) v).app (op ⦋0⦌) b) = _
  exact originalEndSection_edgeAt s _

/-! ### Restriction at a fixed target vertex -/

private theorem homotopicOver_of_rightAnodynePoint {S : SSet.{u}} {P Q : Over S}
    (hQ : rightFibrations Q.hom) (i : (Δ[0] : SSet.{u}) ⟶ P.left)
    (hi : rightAnodyneExtensions i) {f g : P ⟶ Q}
    (h : i ≫ f.left = i ≫ g.left) :
    SimplicialHomotopicOver f g := by
  let r := pointSectionEvaluation Q.hom P.hom i
  have e : sliceSectionPoint f ≫ r = sliceSectionPoint g ≫ r := by
    apply pullback.hom_ext
    · simp only [r, Category.assoc, pointSectionEvaluation_fst_eq_family, sliceSectionPoint,
        Equiv.apply_symm_apply]
      simp only [whiskerRight_fst_assoc, h]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨H, h₀, h₁, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms
    (rlp_monomorphisms_pointSectionEvaluation_of_rightAnodyne Q.hom hQ P.hom i hi) e rfl
  exact (homotopicOver_iff_sectionPoints f g).2 ⟨homotopyOfCoherentCylinder H h₀ h₁⟩

set_option backward.isDefEq.respectTransparency false in
private theorem pointOvercategoryToTwistedArrow_identity {K : SSet.{u}} (y : K _⦋0⦌) :
    (pointOvercategoryToTwistedArrow y).app (op ⦋0⦌) (pointOvercategoryIdentity y) = (Edge.id y).edge := by
  change collapseOvercategorySimplex (y := y) ⦋0⦌ (pointOvercategoryIdentity y) = _
  unfold collapseOvercategorySimplex pointOvercategorySimplexMap
  simp only [pointOvercategoryIdentity_right, SSet.comp_const]
  change SSet.yonedaEquiv (SSet.const (X := (Δ[1] : SSet.{u})) y) = _
  rw [← SSet.comp_const (stdSimplex.map (SimplexCategory.σ (0 : Fin 1))) y,
    ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_const]
  rfl

private abbrev pointSliceOver {K : SSet.{u}} (y : K _⦋0⦌) : Over (K ⨯ K.op) :=
  Over.mk (pointOvercategoryToTwistedArrow y ≫ twistedArrowProjection K)

private abbrev pointSliceInclusion {K : SSet.{u}} (y : K _⦋0⦌) :
    pointSliceOver y ⟶ endSourceFibration K :=
  Over.homMk (pointOvercategoryToTwistedArrow y) rfl

set_option backward.isDefEq.respectTransparency false in
private theorem originalEndSection_onPointSlice {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    {Z E : K ⟶ C} (s t : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) (y : K _⦋0⦌)
    (h : MappingEnd.edgeAt s (Edge.id y).edge = MappingEnd.edgeAt t (Edge.id y).edge) :
    SimplicialHomotopicOver (pointSliceInclusion y ≫ originalEndSection s)
      (pointSliceInclusion y ≫ originalEndSection t) := by
  let i : (Δ[0] : SSet.{u}) ⟶ (pointSliceOver y).left := SSet.const (pointOvercategoryIdentity y)
  apply homotopicOver_of_rightAnodynePoint (rightFibrations_endTarget Z E) i
    (isFinal_pointOvercategoryIdentity y).rightAnodyneExtensions_point
  apply pullback.hom_ext
  · simp only [Over.comp_left, Category.assoc]
    apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, i, SSet.yonedaEquiv_const]
    change ((originalEndSection s).left ≫ pullback.fst _ _).app (op ⦋0⦌)
        ((pointOvercategoryToTwistedArrow y).app (op ⦋0⦌) (pointOvercategoryIdentity y)) =
      ((originalEndSection t).left ≫ pullback.fst _ _).app (op ⦋0⦌)
        ((pointOvercategoryToTwistedArrow y).app (op ⦋0⦌) (pointOvercategoryIdentity y))
    rwa [pointOvercategoryToTwistedArrow_identity, originalEndSection_edgeAt,
      originalEndSection_edgeAt]
  · exact congrArg (i ≫ ·) (((pointSliceInclusion y ≫ originalEndSection s).w).trans
      ((pointSliceInclusion y ≫ originalEndSection t).w).symm)

private abbrev twistedVertex {K : SSet.{u}} (x y : K _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ K ⨯ K.op :=
  prod.lift (SSet.const x) (SSet.const (SSet.opObjEquiv.symm y))

set_option backward.isDefEq.respectTransparency false in
/-- For a fixed target vertex `y`, the identity trace at `y` determines
the geometric class of the map on the whole strict twisted fiber for
every source vertex `x`. -/
theorem originalEndSectionFiber_class_eq_of_diagonal {K C : SSet.{u}}
    [K.Quasicategory] [C.Quasicategory] {Z E : K ⟶ C}
    (s t : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) (x y : K _⦋0⦌)
    (h : MappingEnd.edgeAt s (Edge.id y).edge = MappingEnd.edgeAt t (Edge.id y).edge) :
    let v := prod.lift (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K)
      (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{u}) ⟶ K.op)
    toKanHomotopyCategory.map (originalEndSectionFiber s v) =
      toKanHomotopyCategory.map (originalEndSectionFiber t v) := by
  dsimp only
  let v := twistedVertex x y
  let M := LeanFormalizations.Quasicategories.rightMappingSpace x y
  let a := stdSimplex.isTerminalObj₀.from M
  let r : M ⟶ pullback (twistedArrowProjection K) v := rightMappingSpaceToTwistedArrowFiber x y
  let i := pullback.fst (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K))
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K)
  let P := endSourceFibration K
  let Q := endTargetFibration Z E
  let A := Over.mk (a ≫ v)
  let e := pointSliceInclusion y
  let j : A ⟶ pointSliceOver y := Over.homMk i (by
    change i ≫ pointOvercategoryToTwistedArrow y ≫ twistedArrowProjection K = a ≫ v
    rw [← Category.assoc]
    change (pullback.fst _ _ ≫ pointOvercategoryToTwistedArrow y) ≫ twistedArrowProjection K = _
    rw [← rightMappingSpaceToTwistedArrowFiber_inclusion, Category.assoc]
    change r ≫ pullback.fst P.hom v ≫ P.hom = _
    rw [pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ v) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hj : (j ≫ e).left = r ≫ pullback.fst P.hom v :=
    (rightMappingSpaceToTwistedArrowFiber_inclusion x y).symm
  have hs : SimplicialHomotopicOver
      (j ≫ e ≫ originalEndSection s) (j ≫ e ≫ originalEndSection t) := by
    simpa only [Category.comp_id] using homotopicOver_whisker j (𝟙 Q)
      (originalEndSection_onPointSlice s t y h)
  let k : M ⟶ pullback A.hom v := pullback.lift (𝟙 M) a (Category.id_comp _)
  let p := pullbackLeftPullbackSndIso (twistedArrowProjection C) (endBaseMap Z E) v
  have compat (w : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
      k ≫ strictFiberMap (j ≫ e ≫ originalEndSection w) v ≫ p.hom =
        r ≫ originalEndSectionFiber w v := by
    apply pullback.hom_ext
    · simp only [Category.assoc, originalEndSectionFiber_fst]
      simp only [p, pullbackLeftPullbackSndIso_hom_fst]
      have hmap : strictFiberMap (j ≫ e ≫ originalEndSection w) v ≫
          pullback.fst (pullback.snd (twistedArrowProjection C) (endBaseMap Z E)) v =
          pullback.fst A.hom v ≫ (j ≫ e ≫ originalEndSection w).left :=
        pullback.lift_fst _ _ _
      rw [reassoc_of% hmap, ← Category.assoc k, pullback.lift_fst, Category.id_comp]
      have hw : (j ≫ e ≫ originalEndSection w).left =
          r ≫ pullback.fst P.hom v ≫ (originalEndSection w).left := by
        rw [← Category.assoc, Over.comp_left, hj, Category.assoc]
      rw [hw, Category.assoc, Category.assoc]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨H⟩ := homotopicOver_strictFiber hs v
  obtain ⟨H'⟩ := KanHomotopyCategory.homotopy_precomp k H
  have hcomp := KanHomotopyCategory.homotopy_postcomp H' p.hom
  rw [Category.assoc, Category.assoc, compat s, compat t] at hcomp
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (pullback (twistedArrowProjection C) (v ≫ endBaseMap Z E)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_twistedArrowProjection C) _
  let : IsIso (toKanHomotopyCategory.map r) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map r).1
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_rightMappingSpaceToTwistedArrowFiber x y))
  apply (cancel_epi (toKanHomotopyCategory.map r)).1
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 hcomp

set_option backward.isDefEq.respectTransparency false in
/-- A chosen diagram edge with the prescribed identity component induces
the geometric class of the original section on every full strict fiber
over that target vertex. -/
theorem originalEndSectionFiber_class_eq_of_diagramEdge [K.Quasicategory] [C.Quasicategory]
    (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E)
    (e : ((ihom K).obj C).Edge (diagramVertex Z) (diagramVertex E))
    (x y : K _⦋0⦌)
    (h : (e.map (PointwiseIsomorphisms.evaluation K C y)).edge =
      MappingEnd.edgeAt s (Edge.id y).edge) :
    let v := prod.lift (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K)
      (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{u}) ⟶ K.op)
    toKanHomotopyCategory.map (originalEndSectionFiber s v) =
      toKanHomotopyCategory.map
        (originalEndSectionFiber (diagramEdgeRightTransformation e ≫ rightTransformationsToEnd Z E) v) := by
  dsimp only
  apply originalEndSectionFiber_class_eq_of_diagonal
  rw [rightTransformationsToEnd_atIdentity, diagramEdgeRightTransformation,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact h.symm

/-- The edge chosen by an `EndReadback` gives the original section's
geometric class on the actual strict source and target twisted fibers. -/
theorem originalEndSectionFiber_class_eq_of_readback [K.Quasicategory] [C.Quasicategory]
    (r : EndReadback Z E) (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) (x y : K _⦋0⦌) :
    let v := prod.lift (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K)
      (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{u}) ⟶ K.op)
    toKanHomotopyCategory.map (originalEndSectionFiber s v) =
      toKanHomotopyCategory.map
        (originalEndSectionFiber
          (diagramEdgeRightTransformation (r.comparison s) ≫ rightTransformationsToEnd Z E) v) :=
  originalEndSectionFiber_class_eq_of_diagramEdge s (r.comparison s) x y (r.atIdentity s y)

/-- The edge selected by the readback agrees with the original section by
a simplicial homotopy of maps into the actual strict target fiber. -/
theorem originalEndSectionFiber_homotopy_of_readback [K.Quasicategory] [C.Quasicategory]
    (r : EndReadback Z E) (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) (x y : K _⦋0⦌) :
    let v := prod.lift (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K)
      (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{u}) ⟶ K.op)
    Nonempty (SSet.Homotopy (originalEndSectionFiber s v)
      (originalEndSectionFiber
        (diagramEdgeRightTransformation (r.comparison s) ≫ rightTransformationsToEnd Z E) v)) := by
  let v := twistedVertex x y
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (pullback (twistedArrowProjection C) (v ≫ endBaseMap Z E)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_twistedArrowProjection C) _
  change Nonempty (SSet.Homotopy (originalEndSectionFiber s v) _)
  exact (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1
    (originalEndSectionFiber_class_eq_of_readback r s x y)

end

end HigherToposTheory.WeakExponentialLimit

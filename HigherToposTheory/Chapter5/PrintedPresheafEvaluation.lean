module

public import HigherToposTheory.Chapter5.PrintedPresheafDensity
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import all HigherToposTheory.Chapter5.CartesianParametrizedOvercategories
import all HigherToposTheory.Chapter5.CorepresentableDiagramComparison
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CoherentCovariantEmbedding
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageKan
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageMappingSpan
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollagePrismComparison
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageRetraction
import all HigherToposTheory.Chapter5.RepresentableSliceComparison
import HigherToposTheory.Chapter2.SimplicialBaseChangeComposition
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter5.RepresentableSliceComparison

/-!
# The original evaluation is corepresentable

[HTT Lemma 5.1.5.2, printed pp. 324–325](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=342).

On the coherent nerve model the representable extends from the point of the
enriched collage. The old-block restriction and evaluation at the new point
compare actual right mapping spaces into every diagram pulled back by the
retraction. On these diagrams evaluation at the new point is the original
evaluation. The strict undercategory fibre maps yield an equivalence of
the classified left fibrations on the model, which descends along the
categorical equivalence to the original presheaf quasicategory.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem leftFibration_pullback {S B : SSet.{u}} {P : Over S} (p : leftFibrations P.hom)
    (f : B ⟶ S) : leftFibrations ((Over.pullback f).obj P).hom :=
  leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) p

private theorem zigzag_pullback {S B : SSet.{u}} {P Q : Over S} (f : B ⟶ S)
    (h : LeftFibrationCovariantZigzag P Q) :
    LeftFibrationCovariantZigzag ((Over.pullback f).obj P) ((Over.pullback f).obj Q) := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  | rel P Q h =>
    obtain ⟨hp, hq, a, ha⟩ := h
    refine LeftFibrationCovariantZigzag.of_vertexFibres ((Over.pullback f).map a)
      (leftFibration_pullback hp f) (leftFibration_pullback hq f) (fun v ↦ ?_)
    have h := simplicialGeometricWeakEquivalences_pullback_of_covariantHEquivalences a hp hq ha (v ≫ f)
    let e := pullbackLeftPullbackSndIso P.hom f v
    let d := pullbackLeftPullbackSndIso Q.hom f v
    have hfac : ((Over.pullback v).map ((Over.pullback f).map a)).left ≫ d.hom =
        e.hom ≫ ((Over.pullback (v ≫ f)).map a).left :=
      baseChangeMap_comp_pullbackLeftPullbackSndIso a.w f v
    apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ d.hom).1
    rw [hfac, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
    exact h

set_option backward.isDefEq.respectTransparency false in
private theorem leftFibrationPullback_zigzag_of_areHomotopic {B S : SSet.{u}} [S.Quasicategory]
    {P : Over S} (hp : leftFibrations P.hom) {f g : B ⟶ S} (h : AreHomotopic f g) :
    LeftFibrationCovariantZigzag ((Over.pullback f).obj P) ((Over.pullback g).obj P) := by
  let := coherentIso_kanComplex.{u}
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).1 h
  let p := pullback.snd P.hom H
  have hl : leftFibrations p := leftFibration_pullback hp H
  have hEndpoint (b : B ⟶ S) (t : coherentIso.{u} _⦋0⦌) (hb : endpoint B t ≫ H = b) :
      LeftFibrationCovariantZigzag ((Over.pullback b).obj P)
        (Over.mk (p ≫ fst B coherentIso)) := by
    let j := endpoint B t
    have hs : IsPullback (pullback.fst p j ≫ pullback.fst P.hom H)
        (pullback.snd p j) P.hom b :=
      hb ▸ (IsPullback.of_hasPullback p j).paste_horiz (IsPullback.of_hasPullback P.hom H)
    let e : Over.mk (pullback.snd p j) ≅ (Over.pullback b).obj P :=
      Over.isoMk hs.isoPullback hs.isoPullback_hom_snd
    exact Relation.EqvGen.trans _ _ _
      (LeftFibrationCovariantZigzag.of_iso e.symm (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hl))
      (endpoint_zigzag p hl t)
  exact Relation.EqvGen.trans _ _ _ (hEndpoint f coherentIso.x₀ h₀)
    (Relation.EqvGen.symm _ _ (hEndpoint g coherentIso.x₁ h₁))

private theorem zigzag_of_categoricalPullback {B S : SSet.{u}} [B.Quasicategory] [S.Quasicategory]
    {P Q : Over S} (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (q : B ⟶ S) (hq' : SSet.categoricalEquivalences q)
    (h : LeftFibrationCovariantZigzag ((Over.pullback q).obj P) ((Over.pullback q).obj Q)) :
    LeftFibrationCovariantZigzag P Q := by
  obtain ⟨r, _, hcomp⟩ := (SSet.categoricalEquivalences_iff_exists_inverse q).1 hq'
  have hEq := (areHomotopic_iff_functionSpaceIsoClass_eq (r ≫ q) (𝟙 S)).2 hcomp
  have hTransport (R : Over S) (hR : leftFibrations R.hom) :
      LeftFibrationCovariantZigzag ((Over.pullback r).obj ((Over.pullback q).obj R)) R := by
    exact Relation.EqvGen.trans _ _ _
      (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp r q).app R).symm
        (leftFibration_pullback hR (r ≫ q)))
      (Relation.EqvGen.trans _ _ _
        (leftFibrationPullback_zigzag_of_areHomotopic hR hEq)
        (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackId).app R) hR))
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hTransport P hp))
    (Relation.EqvGen.trans _ _ _ (zigzag_pullback r h) (hTransport Q hq))


private abbrev Lift := SSet.uliftFunctor.{u+1,u}
private abbrev Nerve := simplicialNerveFunctor.{u}

section Model

variable {D : SmallSimplicialCategory.{u}} (x : D)
  (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex)

private abbrev model : SSet.{u+1} := Lift.obj (Nerve.obj D)
private abbrev collageModel : SSet.{u+1} := Lift.obj (Nerve.obj (simplicialCollage (pointLabel x)))
private abbrev modelPresheaves := (ihom (model (D := D))).obj spaces.{u}
private abbrev collagePresheaves := (ihom (collageModel x)).obj spaces.{u}
private abbrev includeOld := Lift.map (Nerve.map (collageTarget (pointLabel x)))
private abbrev retractOld := Lift.map (Nerve.map (collageRetraction (pointLabel x)))
private abbrev modelVertex : model (D := D) _⦋0⦌ := ULift.up ((coherentNerveVertexEquiv D).symm x)
private abbrev modelRepresentable :=
  functionSpaceVertexEquiv (model (D := D)) spaces.{u} (liftedSimplicialNerveMap (covariantHomLabel x hD))
private abbrev extendedRepresentable :=
  functionSpaceVertexEquiv (collageModel x) spaces.{u} (liftedCollageCover x hD)

private abbrev oldRestriction : collagePresheaves x ⟶ modelPresheaves (D := D) :=
  (pre (includeOld x)).app spaces.{u}

private abbrev retractionRestriction : modelPresheaves (D := D) ⟶ collagePresheaves x :=
  (pre (retractOld x)).app spaces.{u}

private abbrev newEvaluation : collagePresheaves x ⟶ spaces.{u} :=
  evalAtVertex (collageSourceVertex x) spaces.{u}

private theorem retractionRestriction_comp_oldRestriction :
    retractionRestriction x ≫ oldRestriction x = 𝟙 _ := by
  rw [← NatTrans.comp_app, ← pre_map, ← Functor.map_comp, ← Functor.map_comp,
    collageTarget_comp_retraction, Nerve.map_id, Lift.map_id, pre_id]
  rfl

private theorem retractionRestriction_comp_newEvaluation :
    retractionRestriction x ≫ newEvaluation x =
      evalAtVertex (modelVertex x) spaces.{u} := by
  rw [ParametrizedFatOvercategory.pre_eval, collageRetraction_atPoint]

private theorem oldRestriction_representable :
    (oldRestriction x).app (op ⦋0⦌) (extendedRepresentable x hD) = modelRepresentable x hD :=
  collageRepresentablePrism_old_firstVertex x hD

private theorem newEvaluation_representable :
    (newEvaluation x).app (op ⦋0⦌) (extendedRepresentable x hD) = spaces.ofKan onePointSpace.{u} := by
  rw [eval_functionSpaceVertex]
  exact liftedCollageCover_point x hD

private theorem castZigzagPullbackTarget {B C : SSet.{u}} {f g : B ⟶ C}
    (h : f = g) (P : Over B) (Q : Over C)
    (hZ : LeftFibrationCovariantZigzag P ((Over.pullback f).obj Q)) :
    LeftFibrationCovariantZigzag P ((Over.pullback g).obj Q) := by
  subst g
  exact hZ

private theorem collagePointCorepresentsEvaluation :
    LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const (modelRepresentable x hD) : Δ[0] ⟶ modelPresheaves)))
      (Over.mk (pullback.snd pointedSpacesProjection (evalAtVertex (modelVertex x) spaces.{u}))) := by
  let : (model (D := D)).Quasicategory := (quasicategory_ulift_iff _).2
    (nerve_quasicategory_of_locallyKan D hD)
  let : (collageModel x).Quasicategory := liftedCollageQuasicategory x hD
  let a := extendedRepresentable x hD
  let i := oldRestriction x
  let r := retractionRestriction x
  let s := newEvaluation x
  let X := Over.mk (simplicialUndercategoryProjection (SSet.const a : Δ[0] ⟶ collagePresheaves x))
  let Y := Over.mk (simplicialUndercategoryProjection (SSet.const (modelRepresentable x hD) : Δ[0] ⟶ modelPresheaves))
  let Z := Over.mk pointedSpacesProjection.{u}
  have hOld (z : modelPresheaves _⦋0⦌) :
      simplicialGeometricWeakEquivalences
        (HigherToposTheory.rightMappingSpaceMap i a (r.app (op ⦋0⦌) z)) := by
    obtain ⟨G, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective z
    rw [functionSpaceVertexEquiv_pre]
    exact geometric_collageRightMapping_old x hD G
  have hNew (z : modelPresheaves _⦋0⦌) :
      simplicialGeometricWeakEquivalences
        (HigherToposTheory.rightMappingSpaceMap s a (r.app (op ⦋0⦌) z)) := by
    obtain ⟨G, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective z
    rw [functionSpaceVertexEquiv_pre]
    exact geometric_collageRightMapping_point x hD G
  have h₀ : LeftFibrationCovariantZigzag ((Over.pullback r).obj X) ((Over.pullback (𝟙 _)).obj Y) := by
    have h := pointUnderComparison_pullback_zigzag i a r hOld
    rw [oldRestriction_representable] at h
    exact castZigzagPullbackTarget (retractionRestriction_comp_oldRestriction x) ((Over.pullback r).obj X) Y h
  have h₁ : LeftFibrationCovariantZigzag ((Over.pullback r).obj X)
      ((Over.pullback (evalAtVertex (modelVertex x) spaces.{u})).obj Z) := by
    have h := pointUnderComparison_pullback_zigzag s a r hNew
    rw [newEvaluation_representable] at h
    exact castZigzagPullbackTarget (retractionRestriction_comp_newEvaluation x) ((Over.pullback r).obj X) Z h
  have hY : leftFibrations Y.hom :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _
      (Relation.EqvGen.trans _ _ _ h₀ (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackId).app Y) hY))) h₁


end Model

set_option backward.isDefEq.respectTransparency false in
private theorem oldPresentation_at_vertex {A : SSet.{u}} (x : A _⦋0⦌) :
    (oldPresentation A).app (op ⦋0⦌) (printedYonedaEvaluationVertex x) =
      modelVertex (Opposite.op (printedYonedaObject x) : D A) := by
  apply ULift.ext
  apply (coherentNerveVertexEquiv (D A)).injective
  rw [Equiv.apply_symm_apply]
  rw [coherentNerveVertexEquiv_eval]
  change Opposite.op (((spaceUnit A).app (op ⦋0⦌) x).obj ⟨⟨0⟩⟩) = _
  rw [← coherentNerveVertexEquiv_eval]
  exact congrArg Opposite.op (printedYonedaObject_unit x)

set_option backward.isDefEq.respectTransparency false in
private theorem representingPresentation_at_vertex {A : SSet.{u}} (x : A _⦋0⦌) :
    (representingPresentation A).app (op ⦋0⦌) (ULift.up x) =
      ULift.up ((coherentNerveVertexEquiv (NativeCoherentOpposite.O (D A))).symm (op (op (printedYonedaObject x)))) := by
  apply ULift.ext
  apply (coherentNerveVertexEquiv (NativeCoherentOpposite.O (D A))).injective
  rw [Equiv.apply_symm_apply]
  change coherentNerveVertexEquiv (NativeCoherentOpposite.O (D A))
    ((simplicialNerveFunctor.map (NativeCoherentOpposite.toOpOpHom (B A))).app (op ⦋0⦌)
      ((spaceUnit A).app (op ⦋0⦌) x)) = _
  rw [coherentNerveVertexEquiv_naturality]
  exact congrArg (fun b : B A ↦ op (op b)) (printedYonedaObject_unit x)

private theorem restriction_modelRepresentable {A : SSet.{u}} (x : A _⦋0⦌) :
    ((pre (oldPresentation A)).app spaces.{u}).app (op ⦋0⦌)
      (modelRepresentable (op (printedYonedaObject x) : D A) (RSop A)) =
      printedYonedaVertex x := by
  have h := congrArg (fun k ↦ k.app (op ⦋0⦌) (ULift.up x)) (printedYonedaEmbedding_factor A)
  change printedYonedaVertex x =
    ((pre (oldPresentation A)).app spaces.{u}).app (op ⦋0⦌)
      ((coherentCovariantEmbedding (RSop A)).app (op ⦋0⦌)
        ((representingPresentation A).app (op ⦋0⦌) (ULift.up x))) at h
  rw [representingPresentation_at_vertex] at h
  have hv := coherentCovariantEmbedding_vertex (D := D A) (RSop A) (op (printedYonedaObject x))
  exact (h.trans (congrArg (((pre (oldPresentation A)).app spaces.{u}).app (op ⦋0⦌)) hv)).symm

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Lemma 5.1.5.2.** The literal evaluation at an original vertex is
classified by the point undercategory of its original Yoneda presheaf. -/
theorem printedYonedaEvaluation_corepresentable {A : SSet.{u}} (x : A _⦋0⦌) :
    LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const (printedYonedaVertex x) : Δ[0] ⟶ printedPresheaves A)))
      (Over.mk (pullback.snd pointedSpacesProjection
        (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}))) := by
  let : (model (D := D A)).Quasicategory := (quasicategory_ulift_iff _).2
    (nerve_quasicategory_of_locallyKan _ (RSop A))
  let j := (pre (oldPresentation A)).app spaces.{u}
  have hj : SSet.categoricalEquivalences j :=
    (SSet.categoricalEquivalences_iff_pre (oldPresentation A)).1
      (oldPresentation_isCategoricalEquivalence A) spaces.{u}
  let s : D A := op (printedYonedaObject x)
  let a := modelRepresentable s (RSop A)
  let R := pointUnder a
  let P := pointUnder (printedYonedaVertex x)
  let q := evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}
  let T := Over.mk pointedSpacesProjection.{u}
  let Q := (Over.pullback q).obj T
  have hp := leftFibrations_pointUnder (printedYonedaVertex x)
  have hT : leftFibrations T.hom := leftFibrations_pointedSpacesProjection
  have hq := leftFibration_pullback hT q
  apply zigzag_of_categoricalPullback hp hq j hj
  have hR : LeftFibrationCovariantZigzag R ((Over.pullback j).obj P) := by
    have h : ∀ z : modelPresheaves (D := D A) _⦋0⦌,
        simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap j a z) :=
      geometric_rightMap_of_categorical j hj a
    have hZ := pointUnderComparison_pullback_zigzag j a (𝟙 (modelPresheaves (D := D A))) (by
      intro z
      change simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap j a z)
      exact h z)
    rw [restriction_modelRepresentable x] at hZ
    have hZ' := castZigzagPullbackTarget (Category.id_comp j)
      ((Over.pullback (𝟙 _)).obj R) P hZ
    exact Relation.EqvGen.trans _ _ _
      (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackId).app R).symm
        (leftFibration_pullback (leftFibrations_pointUnder a) (𝟙 _))) hZ'
  have he : j ≫ q = evalAtVertex (modelVertex s) spaces.{u} := by
    rw [ParametrizedFatOvercategory.pre_eval, oldPresentation_at_vertex]
  have hQ : LeftFibrationCovariantZigzag R ((Over.pullback j).obj Q) :=
    Relation.EqvGen.trans _ _ _
      (castZigzagPullbackTarget he.symm R T (collagePointCorepresentsEvaluation s (RSop A)))
      (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp j q).app T)
        (leftFibration_pullback hq j))
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hR) hQ


end
end HigherToposTheory
end

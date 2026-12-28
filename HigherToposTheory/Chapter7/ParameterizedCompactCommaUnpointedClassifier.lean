module

public import HigherToposTheory.Chapter7.ParameterizedCompactCommaClassifierLimits
public import HigherToposTheory.Chapter7.RelativeDegreeCoreSiteChange
import HigherToposTheory.Chapter4.RelativeNerveOverBaseSiteChange
import all HigherToposTheory.Chapter7.CoherentCovariantClassifierSmallFibres
import all HigherToposTheory.Chapter5.CompactLeftFibrationLimits
import HigherToposTheory.Chapter6.LeftFibrationUniqueness
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter4.RelativeNerveOverBasePointwise
import all HigherToposTheory.Chapter7.RelativeDegreeCoreRightFibrationClassifier

/-! The unpointed endpoint of the original coherent classifier is the pullback
of one fixed classifier of the original compact index over the complete site. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in
/-- The selected small classifier classifies the actual strict relative nerve.
The model comparison is the given pointwise equivalence of the original diagrams. -/
private theorem relativeNerveSmallClassifier_of_liftedModel
    {C : SSet.{u + 1}} {D : Type (u + 1)} [SmallCategory D] {F G : D ⥤ Over C}
    (η : F ⟶ G) (hη : ∀ d, covariantHEquivalences C (η.app d))
    (hF : leftFibrations (relativeNerveOverProjection F))
    (hG : leftFibrations (relativeNerveOverProjection G))
    (c : C ⊗ nerve D ⟶ spaces.{u})
    (hc : LeftFibrationCovariantZigzag
      (Over.mk ((SSet.uliftFunctor.{u + 2, u + 1}).map (relativeNerveOverProjection G)))
      (Over.mk (pullback.snd pointedSpacesProjection
        ((SSet.uliftFunctor.{u + 2, u + 1}).map c ≫ spacesValueUniverseLift.{u})))) :
    LeftFibrationCovariantZigzag (Over.mk (relativeNerveOverProjection F))
      (Over.mk (pullback.snd pointedSpacesProjection c)) := by
  have hC : leftFibrations (pullback.snd pointedSpacesProjection c) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  apply covariantZigzag_of_liftedSmallBase hF hC
  have hIso := LeftFibrationCovariantZigzag.of_iso (pointedSpacesValueUniverseLiftPullbackIso c)
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  have hz := uliftZigzag_of_covariantComparison (relativeNerveOverMap η) hF hG
    (covariantHEquivalences_relativeNerveOverMap η hF hG hη)
  exact Relation.EqvGen.trans _ _ _ hz
    (Relation.EqvGen.trans _ _ _ hc (Relation.EqvGen.symm _ _ hIso))

set_option backward.isDefEq.respectTransparency false in
/-- Small spaces-valued maps over an arbitrary site are naturally equivalent
when their literal pointed pullbacks are covariantly equivalent. -/
private theorem areHomotopic_of_smallPointedPullbackZigzag
    {C : SSet.{u + 1}} {c c' : C ⟶ spaces.{u}}
    (h : LeftFibrationCovariantZigzag (Over.mk (pullback.snd pointedSpacesProjection c))
      (Over.mk (pullback.snd pointedSpacesProjection c'))) :
    AreHomotopic c c' := by
  let hLeft {w : C ⟶ spaces.{u}} : leftFibrations (pullback.snd pointedSpacesProjection w) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  obtain ⟨m, hm⟩ := exists_covariantHEquivalence_of_zigzag hLeft h
  have hz := uliftZigzag_of_covariantComparison m hLeft hLeft hm
  have h₀ := LeftFibrationCovariantZigzag.of_iso (pointedSpacesValueUniverseLiftPullbackIso c)
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  have h₁ := LeftFibrationCovariantZigzag.of_iso (pointedSpacesValueUniverseLiftPullbackIso c')
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  apply areHomotopic_of_uliftFunctor_map
  apply AreHomotopic.of_comp_isFullyFaithful spacesValueUniverseLift_isFullyFaithful
  exact areHomotopic_of_leftFibrationCovariantZigzag
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h₀) (Relation.EqvGen.trans _ _ _ hz h₁))


set_option backward.isDefEq.respectTransparency false in
private theorem exists_compactCommaFixedUnpointedClassifier
    {S J : SSet.{u + 1}} [S.Quasicategory] {χ : S ⟶ catInfinity.{u}} {q : J ⟶ S}
    (hq : ClassifiesLargeCocartesianFibration q χ) :
    let D := (AsSmall.{u + 1} SimplexCategory)ᵒᵖ
    let F := relativeDiagramDegreeCoresOverOpposite hq.2.1
    ∃ c : S.op.op ⊗ nerve D ⟶ spaces.{u},
      LeftFibrationCovariantZigzag (Over.mk (relativeNerveOverProjection F))
        (Over.mk (pullback.snd pointedSpacesProjection c)) := by
  intro D F
  let : S.op.Quasicategory := quasicategory_op
  have hF (d : D) : leftFibrations (F.obj d).hom := leftFibrations_oppositeDegreeCore hq.2.1 d
  have hSmall (d : D) (x : S.op.op _⦋0⦌) :
      IsEssentiallySmallSpace.{u} (pullback (F.obj d).hom (SSet.const x : Δ[0] ⟶ S.op.op)) :=
    essentiallySmall_oppositeDegreeCoreFibre hq.2.1
      (fun n b ↦ isEssentiallySmallSpace_relativeDiagramCoreDegreeFiber_of_classified hq.2 n.len b) d x
  obtain ⟨c, ⟨G, η, hη, hG, hc⟩, -⟩ :=
    exists_smallCoherentCovariantDiagramClassifier_of_smallFibres F hF hSmall
  exact ⟨c, relativeNerveSmallClassifier_of_liftedModel η hη
    (leftFibrations_relativeNerveOverProjection_of_pointwise F hF) hG c hc⟩

set_option backward.isDefEq.respectTransparency false in
/-- One fixed small coherent classifier of the original compact index works for
every presheaf parameter. The jointly classified pointed arrow has the actual
final-vertex limits, and its unpointed endpoint is naturally equivalent to the
pullback of that fixed classifier over the whole parameter. -/
theorem exists_fixedUnpointedClassifier_parameterizedPresheafDiagonalArrow
    {S J : SSet.{u + 1}} [S.Quasicategory] {χ : S ⟶ catInfinity.{u}} {q : J ⟶ S}
    (hq : ClassifiesLargeCocartesianFibration q χ) :
    let D₀ := (AsSmall.{u + 1} SimplexCategory)ᵒᵖ
    let F₀ := relativeDiagramDegreeCoresOverOpposite hq.2.1
    ∃ c₀ : S.op.op ⊗ nerve D₀ ⟶ spaces.{u},
      LeftFibrationCovariantZigzag (Over.mk (relativeNerveOverProjection F₀))
        (Over.mk (pullback.snd pointedSpacesProjection c₀)) ∧
      ∀ {X : SSet.{u + 1}} [X.Quasicategory] (R : X ⟶ functorSimplicialSet S spaces.{u}),
        let B := (S ⊗ X).op
        let D := D₀ × Fin 2
        let Q := q ▷ X
        let b := uncurry R
        let p := pullback.snd pointedSpacesProjection (Q ≫ b)
        let g := opFunctor.map p
        let hQ := isCocartesianFibration_parameterizedPresheafIndex q hq.1 X
        let hT := isCartesianFibration_pointedPresheafDiagonalRelativeProjection Q b hQ
        ∃ hg : IsRightFibration g,
          let F := relativeDiagramDegreeCoresRightFibrationArrow
            ((isRightFibration_iff_rightFibrations _).1 hg) hQ hT
          ∃ c : B.op ⊗ nerve D ⟶ spaces.{u},
            LeftFibrationCovariantZigzag (Over.mk (relativeNerveOverProjection F))
              (Over.mk (pullback.snd pointedSpacesProjection c)) ∧
            (∀ d, let c' := lift (𝟙 B.op) (SSet.const (nerveEquiv.symm d)) ≫ c
              LeftFibrationCovariantZigzag (F.obj d) (Over.mk (pullback.snd pointedSpacesProjection c'))) ∧
            (∀ n, IsLimitDiagram (chosenSmallRelativeNerveClassifyingCone
              ((B.op ◁ nerveMap (finalVertexSquareIndex n)) ≫ c))) ∧
            AreHomotopic ((B.op ◁ nerveMap (unpointedDegreeCoreIndex.{u + 1})) ≫ c)
              ((opFunctor.map (opFunctor.map (fst S X)) ▷ nerve D₀) ≫ c₀) := by
  intro D₀ F₀
  obtain ⟨c₀, hc₀⟩ := exists_compactCommaFixedUnpointedClassifier hq
  refine ⟨c₀, hc₀, ?_⟩
  intro X hX R B D Q b p g hQ hT
  obtain ⟨hg, c, ⟨G, η, hη, hG, hc⟩, hVal, hLim⟩ :=
    exists_smallCoherentCovariantClassifier_parameterizedPresheafDiagonalArrow_limits hq R
  let hg' := (isRightFibration_iff_rightFibrations _).1 hg
  let F := relativeDiagramDegreeCoresRightFibrationArrow hg' hQ hT
  have hLeft : leftFibrations (relativeNerveOverProjection F) := by
    apply leftFibrations_relativeNerveOverProjection_of_pointwise
    rintro ⟨d, t⟩
    fin_cases t
    · exact leftFibrations_oppositeDegreeCore hT d
    · exact leftFibrations_oppositeDegreeCore hQ d
  have hC := relativeNerveSmallClassifier_of_liftedModel η hη hLeft hG c hc
  refine ⟨hg, c, hC, hVal, hLim, ?_⟩
  let j := unpointedDegreeCoreIndex.{u + 1}
  let k := opFunctor.map (opFunctor.map (fst S X))
  let F₁ := relativeDiagramDegreeCoresOverOpposite (show IsCartesianFibration (opFunctor.map Q) from hQ)
  have hEq : j ⋙ F = F₁ := unpointedDegreeCoreIndex_comp_arrow hg' hQ hT
  have h₁ := relativeNerveOverReindex_classifies j F hLeft c hC
  rw [hEq] at h₁
  have hF₀ : leftFibrations (relativeNerveOverProjection F₀) :=
    leftFibrations_relativeNerveOverProjection_of_pointwise F₀ (leftFibrations_oppositeDegreeCore hq.2.1)
  have h₀ := relativeNerveSitePullback_classifies k F₀ hF₀ c₀ hc₀
  let e : F₁ ≅ F₀ ⋙ Over.pullback k := parameterizedPresheafIndexDegreeCoresIso hq.1
  have hF₁ : leftFibrations (relativeNerveOverProjection F₁) :=
    leftFibrations_relativeNerveOverProjection_of_pointwise F₁ (leftFibrations_oppositeDegreeCore hQ)
  have hPull : leftFibrations (relativeNerveOverProjection (F₀ ⋙ Over.pullback k)) :=
    leftFibrations.of_isPullback (isPullback_relativeNerveSitePullbackMap k F₀) hF₀
  let z := relativeNerveOverMap e.hom
  have hz : covariantHEquivalences _ z :=
    covariantHEquivalences_relativeNerveOverMap e.hom hF₁ hPull
      (fun d ↦ covariantHEquivalences_of_rlp_monomorphisms (e.hom.app d)
        (MorphismProperty.rlp_of_isIso _ _))
  have hZ : LeftFibrationCovariantZigzag (Over.mk (relativeNerveOverProjection F₁))
      (Over.mk (relativeNerveOverProjection (F₀ ⋙ Over.pullback k))) :=
    Relation.EqvGen.rel _ _ ⟨hF₁, hPull, z, hz⟩
  exact areHomotopic_of_smallPointedPullbackZigzag (Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ h₁) (Relation.EqvGen.trans _ _ _ hZ h₀))

end HigherToposTheory

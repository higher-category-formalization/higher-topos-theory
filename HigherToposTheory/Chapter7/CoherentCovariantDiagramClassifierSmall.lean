module

public import HigherToposTheory.Chapter7.CoherentCovariantDiagramClassifier
public import HigherToposTheory.Chapter6.SpacesUniverseEmbedding
import HigherToposTheory.Chapter6.LeftFibrationUniqueness
import HigherToposTheory.Chapter5.GeneratedLocalSmallness
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.ColimitCompletion.EssentialImage
import all HigherToposTheory.Chapter5.CompactLeftFibrationLimits
import LeanFormalizations.Quasicategories.FibrationDuality

/-! # Lowering a coherent spaces classifier

Degreewise classifying maps in the smaller universe certify that the one ambient
classifier takes essentially small values. Its factorization keeps a coherent diagram
over the whole base and shape, with the original degree classifiers up to homotopy.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem isEssentiallySmallSpace_liftedClassifierValue
    (w : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}) _⦋0⦌) :
    IsEssentiallySmallSpace.{u} (spaces.vertexEquiv (spacesValueUniverseLift.{u}.app (op ⦋0⦌) w)).obj := by
  rw [← spacesValueUniverseLiftToEssSmall_ι]
  let y := spacesValueUniverseLiftToEssSmall.{u}.app (op ⦋0⦌) w
  have h : y.val ∈ (fullSubcategory spaces.{u + 1} (fun x ↦
    IsEssentiallySmallSpace.{u} (spaces.vertexEquiv (SSet.HomotopyCategory.objEquiv x)).obj)).obj
      (op ⦋0⦌) := y.property
  exact (mem_fullSubcategory_obj_zero _ _).1 h

/-- Separate small classifying maps for the values of a strict left-fibration diagram
suffice to lower its single coherent ambient classifier. Each degree of the lowered map
still agrees up to homotopy with its prescribed classifier. -/
theorem exists_smallCoherentCovariantDiagramClassifier {C : SSet.{u + 1}}
    {D : Type (u + 1)} [SmallCategory D] (F : D ⥤ Over C) (hF : ∀ d, leftFibrations (F.obj d).hom)
    (b : D → (C ⟶ spaces.{u}))
    (hb : ∀ d : D, LeftFibrationCovariantZigzag (F.obj d)
      (Over.mk (pullback.snd pointedSpacesProjection (b d)))) :
    ∃ c : C ⊗ nerve D ⟶ spaces.{u}, ∀ d,
      let c' := lift (𝟙 C) (SSet.const (nerveEquiv.symm d)) ≫ c
      AreHomotopic c' (b d) ∧ LeftFibrationCovariantZigzag (F.obj d)
        (Over.mk (pullback.snd pointedSpacesProjection c')) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let j (d : D) : C ⟶ C ⊗ nerve D := lift (𝟙 C) (SSet.const (nerveEquiv.symm d))
  obtain ⟨G, η, _, _, _, hQ⟩ := exists_coherentCovariantDiagramClassifier F hF
  let Q := smallLeftFibrationDiagram (relativeNerveOverProjection G)
  have hB (d : D) : AreHomotopic (U.map (b d) ≫ spacesValueUniverseLift.{u}) (U.map (j d) ≫ Q) := by
    let p := pullback.snd pointedSpacesProjection (b d)
    have hp : leftFibrations p :=
      leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
    obtain ⟨m, hm⟩ := exists_covariantHEquivalence_of_zigzag (hF d) (hb d)
    have h₁ := uliftZigzag_of_covariantComparison m (hF d) hp hm
    have h₂ := LeftFibrationCovariantZigzag.of_iso (pointedSpacesValueUniverseLiftPullbackIso (b d))
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
    exact areHomotopic_of_leftFibrationCovariantZigzag
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ h₁ h₂)) (hQ d))
  have hSmall (a : (C ⊗ nerve D) _⦋0⦌) :
      IsEssentiallySmallSpace.{u} (spaces.vertexEquiv (Q.app (op ⦋0⦌) (ULift.up a))).obj := by
    obtain ⟨x, y⟩ := a
    obtain ⟨d, rfl⟩ := nerveVertex_surjective y
    obtain ⟨e⟩ := (hB d).nonempty_vertex_iso (ULift.up x)
    have hJ : (U.map (j d)).app (op ⦋0⦌) (ULift.up x) = ULift.up (x, nerveVertex d) := by
      have hconst : (SSet.const (X := C) (nerveVertex d)).app (op ⦋0⦌) x = nerveVertex d := by
        change (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (nerveVertex d) = nerveVertex d
        rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
      change ULift.up (x, (SSet.const (X := C) (nerveVertex d)).app (op ⦋0⦌) x) = _
      rw [hconst]
    change HomotopyCategory.mk (spacesValueUniverseLift.{u}.app (op ⦋0⦌)
      ((U.map (b d)).app (op ⦋0⦌) (ULift.up x))) ≅
      HomotopyCategory.mk (Q.app (op ⦋0⦌) ((U.map (j d)).app (op ⦋0⦌) (ULift.up x))) at e
    rw [hJ] at e
    exact isEssentiallySmallSpace_vertexEquiv_of_iso e (isEssentiallySmallSpace_liftedClassifierValue _)
  obtain ⟨c, hc⟩ := exists_smallSpaceFactorization_of_essentiallySmall Q hSmall
  let : (U.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hRestrict (d : D) : AreHomotopic (j d ≫ c) (b d) := by
    apply areHomotopic_of_uliftFunctor_map
    apply ColimitCompletion.areHomotopic_of_comp_isFullyFaithful spacesValueUniverseLift_isFullyFaithful
    rw [Functor.map_comp, Category.assoc]
    exact (hc.comp_left (U.map (j d))).trans (hB d).symm
  exact ⟨c, fun d ↦ ⟨hRestrict d, Relation.EqvGen.trans _ _ _ (hb d)
    (pointedSpacesPullback_zigzag_of_areHomotopic (hRestrict d).symm)⟩⟩

/-- Small classifiers for the original relative degree cores give one coherent small
spaces diagram over the opposite base and the whole simplex shape. -/
theorem exists_smallCoherentCovariantClassifier_relativeDiagramDegreeCores
    {Q B : SSet.{u + 1}} {q : Q ⟶ B} (hq : IsCartesianFibration q)
    (b : (AsSmall.{u + 1} SimplexCategory)ᵒᵖ → (B.op ⟶ spaces.{u}))
    (hb : ∀ d, LeftFibrationCovariantZigzag ((relativeDiagramDegreeCoresOverOpposite hq).obj d)
      (Over.mk (pullback.snd pointedSpacesProjection (b d)))) :
    let D := (AsSmall.{u + 1} SimplexCategory)ᵒᵖ
    ∃ c : B.op ⊗ nerve D ⟶ spaces.{u}, ∀ d,
      let c' := lift (𝟙 B.op) (SSet.const (nerveEquiv.symm d)) ≫ c
      AreHomotopic c' (b d) ∧
        LeftFibrationCovariantZigzag ((relativeDiagramDegreeCoresOverOpposite hq).obj d)
          (Over.mk (pullback.snd pointedSpacesProjection c')) := by
  intro D
  apply exists_smallCoherentCovariantDiagramClassifier (relativeDiagramDegreeCoresOverOpposite hq)
    (b := b) (hb := hb)
  intro d
  change leftFibrations (opFunctor.map
    (relativeDiagramCoreBase q (stdSimplex.obj (AsSmall.down.obj d.unop))))
  exact (rightFibrations_iff_op_leftFibrations _).1 ((isRightFibration_iff_rightFibrations _).1
    (isRightFibration_relativeDiagramCoreBase hq _))

end
end HigherToposTheory

module

import all HigherToposTheory.Chapter7.ClassicalEtaleCoefficientSourceFamily
import all HigherToposTheory.Chapter7.ClassicalEtaleConeFamilyBaseReadback

/-! The one equivalence of the original bounded cones over the coefficient family. -/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisEquivalenceRecognition SliceClassification

universe u

noncomputable section
attribute [local instance] kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (dI : letI := I; MorphismProperty.FunctorialFactorizationData
      (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))

set_option maxHeartbeats 500000 in
/-- A supplied simplicial diagram of coefficients has one comparison of the
original colimit cones. Its base is the displayed evaluated-to-source edge,
and each source vertex is the original bounded source cone. -/
private theorem exists_coherentCoefficientConeComparison {B : SSet.{u + 2}} (k : B ⟶ UL.obj spaces.{u}) :
    let T := UL.obj (BoundedMappingIndex J X)
    let p := (MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app spaces.{u + 1}
    let q := k ≫ liftedEvaluationFamily J X
    let E := homotopyPrecomp k (coefficientClassifierComparison J hX I hIcof hIw dI)
    ∃ r : B ⟶ (ihom (simplicialRightCone T)).obj spaces.{u + 1},
      r ≫ p = k ≫ literalBoundedMappingClassifier J hX ∧
      (∀ (b : B _⦋0⦌) (W : KanCat.{u}), k.app (op ⦋0⦌) b = ULift.up (spaces.ofKan W) →
        r.app (op ⦋0⦌) b = functionSpaceVertexEquiv _ _ (boundedSourceCone J X W)) ∧
      ∃ t : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ r),
        IsIso (homMk t) ∧ ((ihom B).map p).app (op ⦋1⦌) t.edge = (natTransEdge E).edge := by
  let T := UL.obj (BoundedMappingIndex J X)
  let : FunctorToTypes.Small.{u + 1} T :=
    fun _ ↦ small_of_injective (f := fun x ↦ x.down) ULift.down_injective
  let p := (MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app spaces.{u + 1}
  let q := k ≫ liftedEvaluationFamily J X
  let F := (ihom T).obj spaces.{u + 1}
  let a : UL.obj spaces.{u} ⟶ F := evaluationBaseClassifier J (X := X)
  let d : UL.obj spaces.{u} ⟶ F := literalBoundedMappingClassifier J hX
  let H : SSet.Homotopy a d := coefficientClassifierComparison J hX I hIcof hIw dI
  let E : SSet.Homotopy (k ≫ a) (k ≫ d) := homotopyPrecomp k H
  obtain ⟨R, hR, hV⟩ := exists_coefficientSourceFamily J hX
  let r := k ≫ R
  have hr : r ≫ p = k ≫ literalBoundedMappingClassifier J hX :=
    (Category.assoc k R p).trans (congrArg (k ≫ ·) hR)
  have hv (b : B _⦋0⦌) (W : KanCat.{u}) (h : k.app (op ⦋0⦌) b = ULift.up (spaces.ofKan W)) :
      r.app (op ⦋0⦌) b = functionSpaceVertexEquiv _ _ (boundedSourceCone J X W) := by
    change R.app (op ⦋0⦌) (k.app (op ⦋0⦌) b) = _
    rw [h, hV]
  have hrc (b : B _⦋0⦌) : IsColimitDiagram
      ((functionSpaceVertexEquiv _ _).symm (r.app (op ⦋0⦌) b)) := by
    obtain ⟨x, hx⟩ := ULift.up_surjective (k.app (op ⦋0⦌) b)
    obtain ⟨W, hW⟩ : ∃ W, spaces.ofKan W = x := spaces.vertexEquiv.symm.surjective x
    have hk : k.app (op ⦋0⦌) b = ULift.up (spaces.ofKan W) :=
      (hx.symm.trans (congrArg ULift.up hW.symm))
    rw [hv b W hk]
    let s : simplicialRightCone T ⟶ spaces.{u + 1} := boundedSourceCone J X W
    let e := functionSpaceVertexEquiv (simplicialRightCone T) spaces.{u + 1}
    change IsColimitDiagram (e.symm (e s))
    rw [Equiv.symm_apply_apply]
    exact boundedSourceCone_isColimit W
  have hE : IsIso (natTransHom E) := by
    have hH := coefficientClassifierComparison_isIso J hX I hIcof hIw dI
    apply (natTransHom_isIso_iff E).2
    intro b
    rw [homEdge_homotopyPrecomp]
    exact (natTransHom_isIso_iff H).1 hH _
  have ha : q ≫ p = k ≫ a := Category.assoc k (liftedEvaluationFamily J X) p
  obtain ⟨t, ht, hb⟩ := lift_coefficientClassifierComparison (q := q) (r := r)
    (liftedEvaluationFamily_isColimit_on J X k) hrc ha hr E hE
  exact ⟨r, hr, hv, t, ht, hb⟩

end

end HigherToposTheory.HoyoisTestSpaceNaturality

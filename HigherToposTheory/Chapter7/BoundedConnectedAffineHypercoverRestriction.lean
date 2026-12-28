module

public import HigherToposTheory.Chapter7.BoundedConnectedAffineHypercoverInitiality

import all HigherToposTheory.Chapter7.BoundedHypercoverInitiality
import HigherToposTheory.Chapter4.CofinalComposition

/-! Coinitiality of the joint stages inside the original bounded full subcomplex. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite

open CoherentHypercoverIndex HypercoverInitiality

universe u

variable (X : Scheme.{u})

/-- The original full subcomplex on the bounded étale codes. -/
abbrev boundedEtaleFullIndex :=
  fullSubcategory (IndexNerve (etaleSplitClass X)) (IsCoded (etaleSplitClass X))

/-- The original incoming refinement edge lifts to the bounded full subcomplex
with its exact target and its jointly qualified source. -/
theorem incoming_boundedConnectedAffineToBounded_edge [IsLocallyNoetherian X]
    (v : (Δ[0] : SSet.{u + 1}) ⟶ (boundedEtaleFullIndex X : SSet.{u + 1})) :
    ∃ e : (Δ[1] : SSet.{u + 1}) ⟶ (boundedEtaleFullIndex X : SSet.{u + 1}),
      stdSimplex.δ (0 : Fin 2) ≫ e = v ∧
        boundedConnectedAffineStage X (HomotopyCategory.mk
          (SSet.yonedaEquiv ((stdSimplex.δ (1 : Fin 2) ≫ e) ≫ (boundedEtaleFullIndex X).ι))) := by
  obtain ⟨e, ht, hs⟩ := incoming_bounded_connectedAffine_edge X (v ≫ (boundedEtaleFullIndex X).ι)
  have hmem : SSet.yonedaEquiv e ∈ (boundedEtaleFullIndex X).obj (op ⦋1⦌) := by
    intro a
    have ha : a = SimplexCategory.δ 0 ∨ a = SimplexCategory.δ 1 := by
      let k : Fin 2 := a.toOrderHom 0
      have h : k = 0 ∨ k = 1 := by omega
      rcases h with h | h
      · exact Or.inr (SimplexCategory.Hom.ext_zero_left _ _ h)
      · exact Or.inl (SimplexCategory.Hom.ext_zero_left _ _ h)
    rcases ha with rfl | rfl
    · change IsCoded _ (HomotopyCategory.mk ((IndexNerve (etaleSplitClass X)).δ
        (0 : Fin 2) (SSet.yonedaEquiv e)))
      rw [← stdSimplex.yonedaEquiv_δ_comp, ht, SSet.yonedaEquiv_comp]
      exact (mem_fullSubcategory_obj_zero _ _).1 (SSet.yonedaEquiv v).property
    · change IsCoded _ (HomotopyCategory.mk ((IndexNerve (etaleSplitClass X)).δ
        (1 : Fin 2) (SSet.yonedaEquiv e)))
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      obtain ⟨j, _, hj⟩ := hs
      exact ⟨j, hj⟩
  let e' : (Δ[1] : SSet.{u + 1}) ⟶ (boundedEtaleFullIndex X : SSet.{u + 1}) :=
    SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv e, hmem⟩
  have he : e' ≫ (boundedEtaleFullIndex X).ι = e := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  refine ⟨e', (cancel_mono (boundedEtaleFullIndex X).ι).1 ?_, ?_⟩
  · rwa [Category.assoc, he]
  · rwa [Category.assoc, he]

private def boundedJointStage : ObjectProperty (boundedEtaleFullIndex X : SSet.{u + 1}).HomotopyCategory :=
  fun v ↦ boundedConnectedAffineStage X ((mapHomotopyCategory (boundedEtaleFullIndex X).ι).obj v)

private theorem boundedJointStage_mk (v : (boundedEtaleFullIndex X : SSet.{u + 1}) _⦋0⦌) :
    boundedJointStage X (HomotopyCategory.mk v) ↔ boundedConnectedAffineStage X
      (HomotopyCategory.mk ((boundedEtaleFullIndex X).ι.app (op ⦋0⦌) v)) := by
  rw [boundedJointStage, mapHomotopyCategory_obj_mk]

private def boundedJointIso :
    (boundedConnectedAffineIndex X : SSet.{u + 1}) ≅ fullSubcategory
      (boundedEtaleFullIndex X : SSet.{u + 1}) (boundedJointStage X) :=
  NatIso.ofComponents (fun n ↦
    Equiv.toIso {
      toFun := fun a ↦ ⟨(boundedConnectedAffineToBounded X).app n a,
        fun v ↦ (boundedJointStage_mk X _).2 (a.property v)⟩
      invFun := fun a ↦ ⟨a.val.val, fun v ↦ (boundedJointStage_mk X _).1 (a.property v)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) })
    (fun f ↦ by ext a; rfl)

/-- The literal inclusion of the jointly qualified stages is coinitial in
the original bounded full subcomplex. -/
theorem boundedConnectedAffineToBounded_initial [IsLocallyNoetherian X] :
    IsLeftCofinal (boundedConnectedAffineToBounded X) := by
  let A : SSet.{u + 1} := boundedEtaleFullIndex X
  let : A.Quasicategory := PointwiseKanExtension.quasicategory_fullSubcategory _
  have h := isLeftCofinal_of_selectedCones (boundedJointStage X)
    (hasSelectedCones_of_refinement (boundedJointStage X)
      (fun _ hK f ↦ exists_boundedCone _ (selectedCones (etaleSplitClass X)) hK f)
      (fun v ↦ by
        obtain ⟨e, ht, hs⟩ := incoming_boundedConnectedAffineToBounded_edge X v
        refine ⟨e, ht, (boundedJointStage_mk X _).2 ?_⟩
        rwa [← SSet.yonedaEquiv_comp]))
  apply (isLeftCofinal_iff_isCofinal_opFunctor _).2
  change IsCofinal (SSet.opFunctor.map ((boundedJointIso X).hom ≫
    (fullSubcategory A (boundedJointStage X)).ι))
  rw [Functor.map_comp]
  exact (isCofinal_of_isIso _).comp ((isLeftCofinal_iff_isCofinal_opFunctor _).1 h)

end HigherToposTheory.SmallEtaleLimitSite

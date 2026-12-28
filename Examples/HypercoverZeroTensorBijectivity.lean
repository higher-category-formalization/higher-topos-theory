module

import all HigherToposTheory.Chapter7.HypercoverZeroTensorBijectivity
import all Examples.VerdierRelativeLifting
import all Examples.HypercoverFiniteRefinement
import HigherToposTheory.Chapter2.HomotopicMorphisms
import LeanFormalizations.Quasicategories.Isofibrations

/-! The empty-boundary probe recovers the other vertex of the coherent interval
on a bounded split stage. Even over the represented object the chosen coefficient
inclusion cannot hit that vertex strictly. -/

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HypercoverZeroTensorExample

open HypercoverFiniteRefinement HypercoverIndex HypercoverZeroTensor
open VerdierRelativeLifting.MovingExample

universe u

noncomputable section
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] (X : C)

private abbrev siteTopology : GrothendieckTopology C := ⊥
private abbrev splitIndex := ObjectClass.split siteTopology X
private abbrev originalStage : Index (splitIndex X) :=
  ofAugmentation (splitIndex X) (𝟙 (U X)) (HypercoverFiniteRefinementExample.Split.id_isSplitHypercover X siteTopology)

private abbrev otherVertex : presheafTensor (U X) point ⟶ (G : Cᵒᵖ ⥤ SSet.{u}) :=
  presheafTensorMapRight (U X) (stdSimplex.δ (0 : Fin 2)) ≫ bottomFamily X

private theorem no_strict_point_preimage (g : presheafTensor (U X) point ⟶ F) :
    g ≫ f ≠ otherVertex X := by
  intro e
  have he := congrArg (fun k : presheafTensor (U X) point ⟶ G =>
    (k.app (op X)).app (op ⦋0⦌) (𝟙 X, stdSimplex.obj₀Equiv.symm 0)) e
  have hEnd : stdSimplex.δ (0 : Fin 2) ≫ forward = SSet.const coherentIso.x₁ := by
    simp only [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq,
      SSet.yonedaEquiv_symm_zero]
  have h := congrArg (fun k : point ⟶ walk => k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hEnd
  exact coherentIso_x₀_ne_x₁ (he.trans h)

/-- The map with the other label has no strict preimage on the original tensor.
Its actual class has a preimage after a bounded split refinement. -/
private theorem moving_zeroTensor_preimage :
    (∀ g : presheafTensor (U X) point ⟶ F, g ≫ f ≠ otherVertex X) ∧
      ∃ (j : BoundedSplitHypercover.Index siteTopology X)
        (r : decode (splitIndex X) j ⟶ originalStage X)
        (g : presheafTensor (decode (splitIndex X) j).obj.left point ⟶ F),
        zeroTensorClass (g ≫ f) =
          zeroTensorClass (presheafTensorMapLeft r.hom.left point ≫ otherVertex X) := by
  refine ⟨no_strict_point_preimage X, ?_⟩
  exact exists_bounded_zeroTensor_preimage (originalStage X) f (coefficientLocalEquivalence _)
    (fun _ => LeanFormalizations.Quasicategories.kanComplex_standardPoint)
    (fun _ => coherentIso_kanComplex) (otherVertex X)

private abbrev firstLabel : presheafTensor (U X) point ⟶ (G : Cᵒᵖ ⥤ SSet.{u}) :=
  presheafTensorMapRight (U X) firstVertex ≫ bottomFamily X

/-- On the original tensor the two endpoint maps are distinct. One endpoint at
the represented stage and the other at a bounded stage agree in the original colimit. -/
private theorem moving_zeroTensor_injectivity
    (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : let := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : let := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) =
      LocalModelStructure.localEquivalences siteTopology)
    (dM : let := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u}))
      (fibrations (Cᵒᵖ ⥤ SSet.{u}))) :
    firstLabel X ≠ otherVertex X ∧
      ∃ (j : BoundedSplitHypercover.Index siteTopology X)
        (r : decode (splitIndex X) j ⟶ originalStage X),
        colimit.ι (zeroDiagram (splitIndex X) G) (op (of.{u} (originalStage X)))
            (zeroTensorClass (firstLabel X)) =
          colimit.ι (zeroDiagram (splitIndex X) G) (op (of.{u} (decode (splitIndex X) j)))
            (zeroTensorClass (presheafTensorMapLeft r.hom.left Δ[0] ≫ otherVertex X)) := by
  refine ⟨fun e => no_strict_point_preimage X (topFamily X) ((inputSquare X).trans e), ?_⟩
  let a := originalStage X
  obtain ⟨j, ⟨r⟩⟩ := exists_bounded_refinement a
  let w := decode (splitIndex X) j
  let : walk.{u}.KanComplex := coherentIso_kanComplex
  refine ⟨j, r, originalZeroComparison_injective M hMcof hMw dM walk (splitIndex X) ?_⟩
  have ha := (splitIndex X).isHypercover _ a.property
  have hw := (splitIndex X).isHypercover _ w.property
  calc
    _ = originalZeroStage M hMcof hMw dM walk ha (zeroTensorClass (firstLabel X)) :=
      originalZeroComparison_stage M hMcof hMw dM walk a _
    _ = originalZeroStage M hMcof hMw dM walk ha (zeroTensorClass (otherVertex X)) :=
      congrArg (originalZeroStage M hMcof hMw dM walk ha)
        (class_eq_of_cylinder (bottomFamily X) rfl rfl)
    _ = originalZeroStage M hMcof hMw dM walk hw
        (restrict r.hom.left G (zeroTensorClass (otherVertex X))) :=
      (originalZeroStage_refinement M hMcof hMw dM walk ha hw r.hom.left (Over.w r.hom) _).symm
    _ = originalZeroStage M hMcof hMw dM walk hw
        (zeroTensorClass (presheafTensorMapLeft r.hom.left Δ[0] ≫ otherVertex X)) :=
      congrArg (originalZeroStage M hMcof hMw dM walk hw)
        (restrict_zeroTensorClass r.hom.left (otherVertex X))
    _ = _ := (originalZeroComparison_stage M hMcof hMw dM walk w _).symm


/-- The inverse comparison recovers the first labelled representative from the
localized image of the other endpoint of the actual cylinder. -/
private theorem moving_zeroTensor_inverse
    (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : let := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : let := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) =
      LocalModelStructure.localEquivalences siteTopology)
    (dM : let := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u}))
      (fibrations (Cᵒᵖ ⥤ SSet.{u}))) :
    let : walk.{u}.KanComplex := coherentIso_kanComplex
    let a := originalStage X
    let ha := (splitIndex X).isHypercover _ a.property
    (originalZeroComparisonEquiv M hMcof hMw dM walk (splitIndex X)).symm
        (originalZeroStage M hMcof hMw dM walk ha (zeroTensorClass (otherVertex X))) =
      colimit.ι (zeroDiagram (splitIndex X) G) (op (of.{u} a)) (zeroTensorClass (firstLabel X)) := by
  let : walk.{u}.KanComplex := coherentIso_kanComplex
  let a := originalStage X
  let ha := (splitIndex X).isHypercover _ a.property
  let E := targetChart M hMcof hMw dM walk (U X)
  let e := originalZeroComparisonEquiv M hMcof hMw dM walk (splitIndex X)
  change e.symm (originalZeroStage M hMcof hMw dM walk ha (zeroTensorClass (otherVertex X))) = _
  apply e.injective
  rw [Equiv.apply_symm_apply]
  apply E.symm.injective
  apply (restrict_bijective M hMcof hMw ha (originalReplacement_fibrant M dM walk)).1
  erw [originalZeroStage_readback M hMcof hMw dM walk ha (otherVertex X),
    originalZeroComparisonEquiv_readback M hMcof hMw dM walk a (firstLabel X)]
  exact (class_eq_of_cylinder (bottomFamily X ≫ originalUnit M dM walk)
    (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm).symm

end

end HigherToposTheory.HypercoverZeroTensorExample

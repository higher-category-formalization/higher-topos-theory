module

public import HigherToposTheory.Chapter7.DisjointEtaleDiscreteShape
public import HigherToposTheory.Chapter7.DisjointEtaleComponentMapping

/-! Evaluation of the coherent augmentation on the original geometric points. -/

public noncomputable section

open CategoryTheory MonoidalClosed Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating any original chart augmentation leg at a scheme point agrees
with evaluating at the summand selected by its actual map to the base. This
is equality of maps of test mapping spaces. -/
theorem chartMapping_evaluation_atPoint (Y : KanCat.{u}) (a : (ChartGeneratedStrict K)ᵒᵖ)
    (y : ((originalSchemeStage K a.unop.obj).obj (op ⦋0⦌)).left) :
    ((chartDiscreteToAffineMapping K Y ≫ chartAffineToComponentMapping K Y).app a).hom ≫
        (pre (SSet.yonedaEquiv.symm ((Equiv.cast
          (originalSchemeComponents_obj K a.unop.obj (op ⦋0⦌))).symm
            (ConnectedComponents.mk y)))).app Y.obj =
      (pre (SSet.yonedaEquiv.symm
        (component K (((originalSchemeStage K a.unop.obj).obj (op ⦋0⦌)).hom y)) :
          (Δ[0] : SSet.{u}) ⟶ (discreteKan I).obj)).app Y.obj := by
  rw [chartMapping_composite, ← NatTrans.comp_app, ← pre_map]
  congr 2
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact (originalComponentAugmentation_point K a.unop.obj (op ⦋0⦌) y).trans
    (Equiv.apply_symm_apply _ _).symm

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

module

public import HigherToposTheory.Chapter7.MonotoneCollage
public import HigherToposTheory.Chapter5.AdjunctionUnitComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter7.OpenRestriction
import all HigherToposTheory.Chapter7.ClosedSubspaceSheaves
import all HigherToposTheory.Chapter7.IrreducibleSpaceShape
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation

/-!
# The collapse unit for an ordinary monotone collage

The monotone collapse onto the target induces a unit on presheaves. It
restricts to the original mixed arrow at every point of the source poset.
This is the order-theoretic form of the collapse used for pro-open inclusions,
without a compact-open presentation or a topology on either poset.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst)
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder)
open scoped Simplicial

universe u

namespace HigherToposTheory.MonotoneCollage

noncomputable section

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] (f : Q →o P)

private theorem targetCollapse_le (a : MonotoneCollage f) : targetHom f (collapseOrderHom f a) ≤ a := by
  cases a with
  | source V => exact target_le_source.2 (le_refl (f V))
  | target U => exact target_le_target.2 (le_refl U)

abbrev targetNerve := nerveMap (targetHom f).monotone.functor.op
abbrev collapseNerve := nerveMap (collapseOrderHom f).monotone.functor.op

private abbrev collapseCylinder :=
  counitCylinder (targetHom f) (collapseOrderHom f) (targetCollapse_le f)

private theorem targetNerve_comp_collapseNerve : targetNerve f ≫ collapseNerve f = 𝟙 _ :=
  congrArg nerveMap (CategoryTheory.Functor.ext (G := 𝟭 _) (fun _ ↦ rfl)
    fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem targetNerve_whisker_collapseCylinder :
    (targetNerve f ▷ (Δ[1] : SSet.{u})) ≫ collapseCylinder f = fst _ _ ≫ targetNerve f := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    CategoryTheory.Functor.ext (fun k ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
  exact (counitCylinderFunctor_obj _ _ (targetCollapse_le f) (op (target (z.1.obj k).unop))
    (((SSet.stdSimplex.isoNerve 1).hom.app d z.2).obj k)).elim id id

private theorem collapseCylinder_comp_collapseNerve :
    collapseCylinder f ≫ collapseNerve f = fst _ _ ≫ collapseNerve f := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    CategoryTheory.Functor.ext (fun k ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
  exact (counitCylinderFunctor_obj _ _ (targetCollapse_le f) (z.1.obj k)
    (((SSet.stdSimplex.isoNerve 1).hom.app d z.2).obj k)).elim
    (congrArg (collapseOrderHom f).monotone.functor.op.obj)
    (congrArg (collapseOrderHom f).monotone.functor.op.obj)

/-- The prescribed transformation given by the monotone collapse. -/
def collapsePrecompositionUnit (C : SSet.{u}) :
    AdjunctionUnitTransformation ((pre (targetNerve f)).app C)
      ((pre (collapseNerve f)).app C) := by
  refine simplicialHomotopyOfCylinder (IrreducibleSpaceShape.preCylinder (collapseCylinder f) C) ?_ ?_
  · rw [IrreducibleSpaceShape.preCylinder_endpoint _ _ SSet.ι₀ _ rfl,
      show SSet.ι₀ ≫ collapseCylinder f = 𝟙 _ from ι₀_nerveNatTransCylinder _,
      MonoidalClosed.pre_id, NatTrans.id_app]
  · rw [IrreducibleSpaceShape.preCylinder_endpoint _ _ SSet.ι₁ _ rfl,
      show SSet.ι₁ ≫ collapseCylinder f = collapseNerve f ≫ targetNerve f
        from ι₁_nerveNatTransCylinder _, MonoidalClosed.pre_map, NatTrans.comp_app]

/-- The prescribed collapse transformation is the unit of the precomposition
adjunction. -/
theorem collapsePrecompositionUnit_isUnit (C : SSet.{u}) [C.Quasicategory] :
    (collapsePrecompositionUnit f C).IsUnit := by
  let : ((ihom (nerve (MonotoneCollage f)ᵒᵖ)).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve Pᵒᵖ)).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine (collapsePrecompositionUnit f C).isUnit_of_strict ?_ ?_ ?_
  · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, targetNerve_comp_collapseNerve,
      MonoidalClosed.pre_id, NatTrans.id_app]
  · change IrreducibleSpaceShape.preCylinder (collapseCylinder f) _ ≫
        (pre (targetNerve f)).app _ = _
    rw [IrreducibleSpaceShape.preCylinder_pre, targetNerve_whisker_collapseCylinder,
      IrreducibleSpaceShape.preCylinder_fst]
  · change ((pre (collapseNerve f)).app _ ▷ (Δ[1] : SSet.{u})) ≫
        IrreducibleSpaceShape.preCylinder (collapseCylinder f) _ = _
    rw [IrreducibleSpaceShape.pre_preCylinder, collapseCylinder_comp_collapseNerve,
      IrreducibleSpaceShape.preCylinder_fst]

/-- At a source open, evaluation of the prescribed transformation is the
original mixed edge of the presheaf on the collage. -/
theorem collapsePrecompositionUnit_evalSource {C : SSet.{u}}
    (G : nerve (MonotoneCollage f)ᵒᵖ ⟶ C) (V : Q) :
    (((collapsePrecompositionUnit f C).component (functionSpaceVertexEquiv _ C G)).map
      (evalAtVertex (posetOpVertex (source V)) C)).edge =
    ((nerve.edgeMk ((homOfLE (target_le_source.2 (le_refl (f V)))).op)).map G).edge := by
  have hc : cylinderEdge (collapseCylinder f) (posetOpVertex (source V)) =
      (nerve.edgeMk ((homOfLE (target_le_source.2 (le_refl (f V)))).op)).edge :=
    WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder _ _
  rw [Edge.map_edge, show ((collapsePrecompositionUnit f C).component
      (functionSpaceVertexEquiv _ C G)).edge =
      cylinderEdge (collapsePrecompositionUnit f C).h (functionSpaceVertexEquiv _ C G)
    from SSet.yonedaEquiv.symm.injective (by
      rw [AdjunctionUnitTransformation.component_yoneda, cylinderEdge, Equiv.symm_apply_apply]), ← cylinderEdge_comp]
  change cylinderEdge (IrreducibleSpaceShape.preCylinder (collapseCylinder f) _ ≫
    evalAtVertex (posetOpVertex (source V)) C) _ = _
  rw [cylinderEdge_preCylinder, Equiv.symm_apply_apply, hc]
  rfl

end

end HigherToposTheory.MonotoneCollage

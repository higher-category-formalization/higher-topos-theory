module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictPointedMap
import all HigherToposTheory.Chapter1.EnrichedDiagramHomotopyEvaluation

/-! The underlying arrow of the exact strict pointed enrichment descends
to a strict based map, and its descent respects literal composition. -/

open CategoryTheory Opposite MonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open BifibrantSliceNerve EnrichedFunctorCategory

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000

private abbrev pointObject {Y : KanCat.{u}} (y : Y.obj _⦋0⦌) : StrictKanOver.{u} :=
  originallyPointed (Y := Y) y

private def descendLiftedKanMap {Y Z : KanCat.{u}}
    (f : ForgetEnrichment.of SSet.{u+1} (show KOp.{u} from op Z) ⟶
      ForgetEnrichment.of SSet.{u+1} (show KOp.{u} from op Y)) : Y ⟶ Z :=
  ((eHomEquiv SSet.{u} (C := KanCat.{u}ᵒᵖ)).symm (fullyFaithfulSSetULift.preimage
    ((Functor.Monoidal.εIso L).inv ≫ ForgetEnrichment.homTo SSet.{u+1} f))).unop

private theorem liftKanMap_descend {Y Z : KanCat.{u}}
    (f : ForgetEnrichment.of SSet.{u+1} (show KOp.{u} from op Z) ⟶
      ForgetEnrichment.of SSet.{u+1} (show KOp.{u} from op Y)) :
    liftKanMap (descendLiftedKanMap f) = f := by
  apply (eHomEquiv SSet.{u+1}).injective
  change ForgetEnrichment.homTo SSet.{u+1} (liftKanMap (descendLiftedKanMap f)) =
    ForgetEnrichment.homTo SSet.{u+1} f
  rw [liftKanMap, transportComponent, ForgetEnrichment.homTo_homOf]
  change (Functor.Monoidal.εIso L).hom ≫
      L.map ((eHomEquiv SSet.{u} (C := KanCat.{u}ᵒᵖ)) ((eHomEquiv SSet.{u} (C := KanCat.{u}ᵒᵖ)).symm
        (fullyFaithfulSSetULift.preimage
          ((Functor.Monoidal.εIso L).inv ≫ ForgetEnrichment.homTo SSet.{u+1} f)))) = _
  rw [Equiv.apply_symm_apply, Functor.FullyFaithful.map_preimage, Iso.hom_inv_id_assoc]

private theorem descendLiftedKanMap_lift {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    descendLiftedKanMap (liftKanMap f) = f := by
  apply Quiver.Hom.op_inj
  change (eHomEquiv SSet.{u} (C := KanCat.{u}ᵒᵖ)).symm (fullyFaithfulSSetULift.preimage
    ((Functor.Monoidal.εIso L).inv ≫ ForgetEnrichment.homTo SSet.{u+1} (liftKanMap f))) = f.op
  have h : ForgetEnrichment.homTo SSet.{u+1} (liftKanMap f) =
      (Functor.Monoidal.εIso L).hom ≫ L.map (eHomEquiv SSet.{u} (C := KanCat.{u}ᵒᵖ) f.op) :=
    ForgetEnrichment.homTo_homOf _ _
  rw [h, Iso.inv_hom_id_assoc, Functor.FullyFaithful.preimage_map]
  exact (eHomEquiv SSet.{u} (C := KanCat.{u}ᵒᵖ)).symm_apply_apply f.op

/-- Every morphism in the strict pointed slice has a strict Kan
representative, recovered from its underlying arrow. -/
theorem originalStrictPointedMap_readback {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌)
    (f : pointObject (Y := Z) z ⟶ pointObject (Y := Y) y) :
    ∃ (g : Y ⟶ Z) (hg : g.hom.app (op ⦋0⦌) y = z), originalStrictPointedMap y z g hg = f := by
  let g := descendLiftedKanMap (Y := Y) (Z := Z) f.left
  have he : liftKanMap g = f.left := liftKanMap_descend (Y := Y) (Z := Z) f.left
  have h := Over.w f
  change f.left ≫ liftKanMap (pointHom (Y := Y) y) = liftKanMap (pointHom (Y := Z) z) at h
  have hw : liftKanMap (pointHom (Y := Y) y ≫ g) = liftKanMap (pointHom (Y := Z) z) :=
    (liftKanMap_comp _ _).symm.trans ((congrArg (· ≫ liftKanMap (pointHom (Y := Y) y)) he).trans h)
  have hraw := (descendLiftedKanMap_lift _).symm.trans
    ((congrArg descendLiftedKanMap hw).trans (descendLiftedKanMap_lift _))
  have hraw' : (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y.obj) ≫ g.hom = SSet.const z := by
    have hh := congrArg (fun m : onePointSpace.{u} ⟶ Z => m.hom) hraw
    change (SSet.const (X := onePointSpace.obj) y) ≫ g.hom = SSet.const z at hh
    let k : (Δ[0] : SSet.{u}) ⟶ onePointSpace.obj :=
      CartesianMonoidalCategory.isTerminalTensorUnit.from _
    have h₀ := congrArg (k ≫ ·) hh
    simpa only [← Category.assoc, SSet.comp_const] using h₀
  have hy := congrArg SSet.yonedaEquiv hraw'
  rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hy
  exact ⟨g, hy, Over.OverMorphism.ext he⟩

theorem originalStrictPointedMap_comp {X Y Z : KanCat.{u}} (x : X.obj _⦋0⦌) (y : Y.obj _⦋0⦌)
    (z : Z.obj _⦋0⦌) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : f.hom.app (op ⦋0⦌) x = y) (hg : g.hom.app (op ⦋0⦌) y = z) :
    originalStrictPointedMap y z g hg ≫ originalStrictPointedMap x y f hf =
      originalStrictPointedMap x z (f ≫ g) ((congrArg (g.hom.app (op ⦋0⦌)) hf).trans hg) :=
  Over.OverMorphism.ext (liftKanMap_comp f g)

end
end HigherToposTheory.HoyoisEquivalenceRecognition

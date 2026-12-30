module

import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.PresheafSpanCurrying
import all HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.ProductRepresentableSlices
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CoherentProductProjection
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter5.PresheafSequentialColimits

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.RelativeCompactCartesianPushout

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem indexProductOpposite_slice (A K : SSet.{u}) (s : K _⦋0⦌) :
    lift (𝟙 (indexLift.{u,w} A.op)) (SSet.const (ULift.up (ULift.up s) :
      (indexLift.{u,w} K) _⦋0⦌)) ≫ (indexProductOpposite.{u,w} A K).inv =
      PresheafAmbient.ambientLift.{u,w}.map (U.map (SSet.opFunctor.map
        (productSlice (A := A) (SSet.opObjEquiv.symm s : K.op _⦋0⦌)))) := by
  let M := PresheafAmbient.ambientLift.{u,w}
  let i := indexProductOpposite.{u,w} A K
  have hFst : i.hom ≫ fst _ _ = M.map (U.map (SSet.opFunctor.map (fst A K.op))) := by
    dsimp only [i, indexProductOpposite, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, tensorIso_hom]
    simp only [Category.assoc, tensorHom_fst, Iso.refl_hom, Category.comp_id]
    change M.map (U.map (opProdIso A K.op).hom) ≫
      M.map (Functor.OplaxMonoidal.δ U A.op K.op.op) ≫
      Functor.OplaxMonoidal.δ M (U.obj A.op) (U.obj K.op.op) ≫ fst _ _ = _
    rw [Functor.OplaxMonoidal.δ_fst, ← M.map_comp_assoc, ← M.map_comp]
    apply congrArg M.map
    rw [Category.assoc, Functor.OplaxMonoidal.δ_fst, ← U.map_comp, opProdIso_hom_fst]
  have hSnd : i.hom ≫ snd _ _ =
      M.map (U.map (SSet.opFunctor.map (snd A K.op) ≫ (SSet.opFunctorCompOpFunctorIso.app K).hom)) := by
    dsimp only [i, indexProductOpposite, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, tensorIso_hom]
    simp only [Category.assoc, tensorHom_snd]
    change M.map (U.map (opProdIso A K.op).hom) ≫
      M.map (Functor.OplaxMonoidal.δ U A.op K.op.op) ≫
      Functor.OplaxMonoidal.δ M (U.obj A.op) (U.obj K.op.op) ≫ snd _ _ ≫
      M.map (U.map (SSet.opFunctorCompOpFunctorIso.app K).hom) = _
    rw [Functor.OplaxMonoidal.δ_snd_assoc, ← M.map_comp_assoc, ← M.map_comp, ← M.map_comp]
    apply congrArg M.map
    rw [Category.assoc, Functor.OplaxMonoidal.δ_snd_assoc,
      ← U.map_comp_assoc, opProdIso_hom_snd, ← U.map_comp]
  apply (cancel_mono i.hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, hFst, ← M.map_comp, ← U.map_comp, ← SSet.opFunctor.map_comp]
    rw [productSlice, lift_fst, SSet.opFunctor.map_id, U.map_id, M.map_id]
  · rw [lift_snd, Category.assoc, hSnd, ← M.map_comp, ← U.map_comp, ← Category.assoc,
      ← SSet.opFunctor.map_comp, productSlice, lift_snd]
    apply (SSet.yonedaEquiv : ((Δ[0] : SSet.{u}) ⟶ K) ≃ K _⦋0⦌).surjective s |>.elim
    intro f hf
    subst s
    rfl

private theorem ambientEval_productRepresentable (A K : SSet.{u})
    (s : K _⦋0⦌) (b : (A ⊗ K.op) _⦋0⦌) :
    ((presheafProductOppositeIso.{u,w} A K).hom ≫
        evalAtVertex (ULift.up (ULift.up s) : (indexLift.{u,w} K) _⦋0⦌)
          (PresheafAmbient.presheaves.{u,w} A)).app (op ⦋0⦌)
      ((PresheafAmbient.yoneda.{u,w} (A ⊗ K.op)).app (op ⦋0⦌) (ULift.up (ULift.up b))) =
    ULift.up (functionSpaceVertexEquiv _ _ (U.map (SSet.opFunctor.map
      (productSlice (A := A) (SSet.opObjEquiv.symm s : K.op _⦋0⦌))) ≫ printedYonedaPresheaf b)) := by
  let B := A ⊗ K.op
  let f := U.map (SSet.opFunctor.map (productSlice (A := A) (SSet.opObjEquiv.symm s : K.op _⦋0⦌)))
  let q := PresheafAmbient.presheavesIso.{u,w} A
  let y := (PresheafAmbient.yoneda.{u,w} B).app (op ⦋0⦌) (ULift.up (ULift.up b))
  let s' : (indexLift.{u,w} K) _⦋0⦌ := ULift.up (ULift.up s)
  have he := eval_presheafProductOppositeIso.{u,w} A K s'
  rw [indexProductOpposite_slice A K s] at he
  have heq : (presheafProductOppositeIso.{u,w} A K).hom ≫ evalAtVertex s' _ =
      (PresheafAmbient.ambientLift.{u,w}).map ((pre f).app spaces.{u}) := by
    apply (cancel_mono q.hom).1
    rw [Category.assoc, he]
    exact (simplicialULiftExpComparison_pre.{u+1,w} f spaces.{u}).symm
  change ((presheafProductOppositeIso.{u,w} A K).hom ≫ evalAtVertex s' _).app (op ⦋0⦌) y = _
  rw [heq]
  apply ULift.ext
  change ((pre f).app spaces.{u}).app (op ⦋0⦌) (printedYonedaVertex b) =
    functionSpaceVertexEquiv _ _ (f ≫ printedYonedaPresheaf b)
  rw [printedYonedaPresheaf_asVertex, SSet.functionSpaceVertexEquiv_pre]

private def upEdge {X : SSet.{u}} {x y : X _⦋0⦌} (f : X.Edge x y) :
    ((SSet.uliftFunctor.{w,u}).obj X).Edge (ULift.up x) (ULift.up y) :=
  Edge.mk (ULift.up f.edge) (congrArg ULift.up f.src_eq) (congrArg ULift.up f.tgt_eq)

private def upComp {X : SSet.{u}} {x y z : X _⦋0⦌}
    {f : X.Edge x y} {g : X.Edge y z} {h : X.Edge x z} (c : Edge.CompStruct f g h) :
    Edge.CompStruct (upEdge.{u,w} f) (upEdge.{u,w} g) (upEdge.{u,w} h) :=
  Edge.CompStruct.mk (ULift.up c.simplex) (congrArg ULift.up c.d₂)
    (congrArg ULift.up c.d₀) (congrArg ULift.up c.d₁)

private theorem liftVertexIso {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    Nonempty (HomotopyCategory.mk (X := (SSet.uliftFunctor.{w,u}).obj X) (ULift.up x) ≅
      HomotopyCategory.mk (ULift.up y)) := by
  let : ((SSet.uliftFunctor.{w,u}).obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom e.hom
  have hInst : IsIso (HomotopyCategory.homMk f) := by rw [hf]; infer_instance
  obtain ⟨ii⟩ := (isIso_homMk_iff_nonempty_invStruct f).1 hInst
  let ff := upEdge.{u,w} f
  let gg := upEdge.{u,w} ii.inv
  refine ⟨⟨HomotopyCategory.homMk ff, HomotopyCategory.homMk gg, ?_, ?_⟩⟩
  · rw [HomotopyCategory.homMk_comp_homMk (upComp.{u,w} ii.homInvId)]
    exact HomotopyCategory.homMk_id _
  · rw [HomotopyCategory.homMk_comp_homMk (upComp.{u,w} ii.invHomId)]
    exact HomotopyCategory.homMk_id _

/-- The actual ambient stage evaluation is initial or equivalent to an
actual ambient representable at the original first coordinate. -/
private theorem ambientEval_productRepresentable_initial_or_representable
    {A K : SSet.{u}} {P : Type u} [PartialOrder P] (e : K.op ≅ nerve P)
    (s : K _⦋0⦌) (b : (A ⊗ K.op) _⦋0⦌) :
    let z := ((presheafProductOppositeIso.{u,w} A K).hom ≫
          evalAtVertex (ULift.up (ULift.up s) : (indexLift.{u,w} K) _⦋0⦌)
            (PresheafAmbient.presheaves.{u,w} A)).app (op ⦋0⦌)
        ((PresheafAmbient.yoneda.{u,w} (A ⊗ K.op)).app (op ⦋0⦌) (ULift.up (ULift.up b)))
    LeanFormalizations.Quasicategories.IsInitial (PresheafAmbient.presheaves.{u,w} A) z ∨
      Nonempty (HomotopyCategory.mk z ≅
        HomotopyCategory.mk ((PresheafAmbient.yoneda.{u,w} A).app (op ⦋0⦌)
          (ULift.up (ULift.up ((fst A K.op).app (op ⦋0⦌) b))))) := by
  dsimp only
  rw [ambientEval_productRepresentable]
  rcases restrict_productRepresentable_of_nervePoset e (SSet.opObjEquiv.symm s) b with hi | he
  · exact Or.inl ((IndAmbient.isInitial_lift_iff _).2 hi)
  · obtain ⟨h⟩ := he
    refine Or.inr ?_
    change Nonempty (HomotopyCategory.mk (X := PresheafAmbient.presheaves.{u,w} A) (ULift.up _) ≅
      HomotopyCategory.mk (X := PresheafAmbient.presheaves.{u,w} A)
        (ULift.up (printedYonedaVertex ((fst A K.op).app (op ⦋0⦌) b))))
    rw [printedYonedaPresheaf_asVertex]
    exact liftVertexIso h

end
end HigherToposTheory.RelativeCompactCartesianPushout

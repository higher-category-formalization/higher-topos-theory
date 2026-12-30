module

import HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.AdjointColimitPreservation
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u w

namespace HigherToposTheory.RelativeCompactCartesianPushout

noncomputable section

private abbrev indexLift (A : SSet.{u}) := PresheafAmbient.ambientLift.{u,w}.obj
  ((SSet.uliftFunctor.{u+1,u}).obj A)

private def indexProductOpposite (A K : SSet.{u}) :
    indexLift.{u,w} (A ⊗ K.op).op ≅ indexLift.{u,w} A.op ⊗ indexLift.{u,w} K := by
  let L := SSet.uliftFunctor.{u+1,u}
  let M := PresheafAmbient.ambientLift.{u,w}
  let i := M.mapIso (L.mapIso (opProdIso A K.op))
  let e₁ := (Functor.Monoidal.μIso L A.op K.op.op).symm
  let e₂ := (Functor.Monoidal.μIso M (L.obj A.op) (L.obj K.op.op)).symm
  let e₃ := M.mapIso (L.mapIso (SSet.opFunctorCompOpFunctorIso.app K))
  exact i ≪≫ M.mapIso e₁ ≪≫ e₂ ≪≫ tensorIso (Iso.refl _) e₃

private def preAppIso {A B C : SSet.{u}} (e : A ≅ B) :
    (ihom A).obj C ≅ (ihom B).obj C where
  hom := (pre e.inv).app C
  inv := (pre e.hom).app C
  hom_inv_id := by simp only [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app]
  inv_hom_id := by simp only [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app]

/-- The original presheaf category on the small product is the ambient
functor simplicial set into the original presheaves. -/
private def presheafProductOppositeIso (A K : SSet.{u}) :
    PresheafAmbient.presheaves.{u,w} (A ⊗ K.op) ≅
      (ihom (indexLift.{u,w} K)).obj (PresheafAmbient.presheaves.{u,w} A) := by
  let E := PresheafAmbient.ambientLift.{u,w}.obj spaces.{u}
  let p := PresheafAmbient.presheavesIso.{u,w} (A ⊗ K.op)
  let q := PresheafAmbient.presheavesIso.{u,w} A
  exact p ≪≫ preAppIso (indexProductOpposite A K) ≪≫
    ihomCurryIso (indexLift.{u,w} A.op) (indexLift.{u,w} K) E ≪≫
    (ihom (indexLift.{u,w} K)).mapIso q.symm

private theorem ihomCurryIso_evalAtVertex {A K E : SSet.{u}} (s : K _⦋0⦌) :
    (ihomCurryIso A K E).hom ≫ evalAtVertex s ((ihom A).obj E) =
      (pre (lift (𝟙 A) (SSet.const s))).app E := by
  apply uncurry_injective
  have hu := uncurry_pre_app E (𝟙 ((ihom (A ⊗ K)).obj E)) (lift (𝟙 A) (SSet.const s))
  simp only [Category.id_comp, uncurry_id_eq_ev] at hu
  rw [comp_evalAtVertex, ihomCurryIso_hom, uncurry_natural_left, uncurry_uncurry_ihomCurry, hu]
  rw [← Category.assoc]
  congr 1

private theorem eval_presheafProductOppositeIso
    (A K : SSet.{u}) (s : (indexLift.{u,w} K) _⦋0⦌) :
    (presheafProductOppositeIso.{u,w} A K).hom ≫
        evalAtVertex s (PresheafAmbient.presheaves.{u,w} A) ≫ (PresheafAmbient.presheavesIso.{u,w} A).hom =
      (PresheafAmbient.presheavesIso.{u,w} (A ⊗ K.op)).hom ≫
        (pre (lift (𝟙 _) (SSet.const s) ≫ (indexProductOpposite.{u,w} A K).inv)).app _ := by
  let i := indexProductOpposite.{u,w} A K
  let p := PresheafAmbient.presheavesIso.{u,w} (A ⊗ K.op)
  let q := PresheafAmbient.presheavesIso.{u,w} A
  let E := PresheafAmbient.ambientLift.{u,w}.obj spaces.{u}
  have hm : (ihom (indexLift.{u,w} K)).map q.inv ≫ evalAtVertex s _ ≫ q.hom = evalAtVertex s _ := by
    have hu := uncurry_natural_right (𝟙 ((ihom (indexLift.{u,w} K)).obj
      ((ihom (indexLift.{u,w} A.op)).obj E))) q.inv
    simp only [Category.id_comp, uncurry_id_eq_ev] at hu
    rw [← Category.assoc, comp_evalAtVertex, hu, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    rw [show evalAtVertex s _ = 𝟙 _ ≫ evalAtVertex s _ from (Category.id_comp _).symm,
      comp_evalAtVertex, uncurry_id_eq_ev]
  change (p.hom ≫ (pre i.inv).app E ≫ (ihomCurryIso _ _ _).hom ≫
      (ihom (indexLift.{u,w} K)).map q.inv) ≫ evalAtVertex s _ ≫ q.hom = _
  simp only [Category.assoc, hm, pre_map, NatTrans.comp_app]
  rw [ihomCurryIso_evalAtVertex (A := indexLift.{u,w} A.op) (E := E) s]

end
end HigherToposTheory.RelativeCompactCartesianPushout

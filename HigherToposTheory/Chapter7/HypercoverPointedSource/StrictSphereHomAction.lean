module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictSphereArrowClass
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictPointedMapReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictHomStage
import all HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory

/-! In the original ordinary strict pointed nerve, precomposition by
the opposite strict arrow is the literal positive based Kan map. -/

open CategoryTheory EnrichedOrdinaryCategory Opposite SSet
open LeanFormalizations.Quasicategories SimplicialComponents
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open BifibrantSliceNerve SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

private abbrev strictOrdinaryEquiv : StrictKanOver.{u} ≌ D.{u} :=
  letI := (strictFibers kPoint.{u}).enrichment
  (ForgetEnrichment.equiv SSet.{u+1} (D := StrictKanOver.{u})).symm

private abbrev ordinaryStrictPoint {Y : KanCat.{u}} (y : Y.obj _⦋0⦌) :=
  strictOrdinaryEquiv.functor.obj (pointObject (Y := Y) y)

private theorem ordinaryStrictVertex_eq {Y : KanCat.{u}} (y : Y.obj _⦋0⦌) :
    simplicialNerveVertex (ordinaryStrictPoint (Y := Y) y) =
      strictVertex kPoint (originallyPointed (Y := Y) y) := by
  apply (simplicialNerveVertexEquiv D).injective
  refine ((simplicialNerveVertexEquiv D).apply_symm_apply _).trans ?_
  have h := (coherentNerveVertexEquiv strictPointedKan).apply_symm_apply (originallyPointed y)
  rw [coherentNerveVertexEquiv_eval] at h
  exact h.symm

private abbrev ordinaryStrictArrow {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌)
    (f : Y ⟶ Z) (hf : f.hom.app (op ⦋0⦌) y = z) :
    ordinaryStrictPoint (Y := Z) z ⟶ ordinaryStrictPoint (Y := Y) y :=
  strictOrdinaryEquiv.functor.map (originalStrictPointedMap y z f hf)

private def strictVertexTransport {Y : KanCat.{u}} (y : Y.obj _⦋0⦌) :
    SSet.HomotopyCategory.mk (simplicialNerveVertex (ordinaryStrictPoint (Y := Y) y)) ≅
      strictVertexObject (Y := Y) y :=
  eqToIso (congrArg SSet.HomotopyCategory.mk (ordinaryStrictVertex_eq (Y := Y) y))

private def strictBasedHom {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌)
    (f : Y ⟶ Z) (hf : f.hom.app (op ⦋0⦌) y = z) :
    strictVertexObject (Y := Z) z ⟶ strictVertexObject (Y := Y) y :=
  (strictVertexTransport z).inv ≫ homMk (simplicialNerveEdge (ordinaryStrictArrow y z f hf)) ≫
    (strictVertexTransport y).hom

private theorem strictBasedHom_comp {X Y Z : KanCat.{u}} (x : X.obj _⦋0⦌) (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌)
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : f.hom.app (op ⦋0⦌) x = y) (hg : g.hom.app (op ⦋0⦌) y = z) :
    strictBasedHom y z g hg ≫ strictBasedHom x y f hf =
      strictBasedHom x z (f ≫ g) ((congrArg (g.hom.app (op ⦋0⦌)) hf).trans hg) := by
  have hp := (strictOrdinaryEquiv.functor.map_comp (originalStrictPointedMap y z g hg)
    (originalStrictPointedMap x y f hf)).symm.trans
      (congrArg strictOrdinaryEquiv.functor.map (originalStrictPointedMap_comp x y z f g hf hg))
  let e := simplicialNerveEdge (ordinaryStrictArrow y z g hg)
  let d := simplicialNerveEdge (ordinaryStrictArrow x y f hf)
  let t := simplicialNerveEdge (ordinaryStrictArrow x z (f ≫ g) ((congrArg (g.hom.app (op ⦋0⦌)) hf).trans hg))
  have H : homMk e ≫ homMk d = homMk t :=
    (homMk_simplicialNerveEdge_comp _ _).trans (congrArg (homMk ∘ simplicialNerveEdge) hp)
  change ((strictVertexTransport z).inv ≫ homMk e ≫ (strictVertexTransport y).hom) ≫
      (strictVertexTransport y).inv ≫ homMk d ≫ (strictVertexTransport x).hom =
    (strictVertexTransport z).inv ≫ homMk t ≫ (strictVertexTransport x).hom
  simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% H]

private theorem strictBasedHom_surjective {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌)
    (h : strictVertexObject (Y := Z) z ⟶ strictVertexObject (Y := Y) y) :
    ∃ f : Y ⟶ Z, ∃ hf : f.hom.app (op ⦋0⦌) y = z, h = strictBasedHom y z f hf := by
  let i := strictVertexTransport (Y := Z) z
  let j := strictVertexTransport (Y := Y) y
  obtain ⟨g, hg⟩ := homMk_simplicialNerveEdge_surjective (ordinaryStrictPoint (Y := Z) z)
    (ordinaryStrictPoint (Y := Y) y) (i.hom ≫ h ≫ j.inv)
  let g' := strictOrdinaryEquiv.fullyFaithfulFunctor.preimage g
  obtain ⟨f, hf, Hf⟩ := originalStrictPointedMap_readback y z g'
  refine ⟨f, hf, ?_⟩
  have hg' : ordinaryStrictArrow y z f hf = g :=
    (congrArg strictOrdinaryEquiv.functor.map Hf).trans (strictOrdinaryEquiv.fullyFaithfulFunctor.map_preimage g)
  rw [← hg'] at hg
  have hx := congrArg (fun t => i.inv ≫ t ≫ j.hom) hg
  change h = i.inv ≫ homMk (simplicialNerveEdge (ordinaryStrictArrow y z f hf)) ≫ j.hom
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using hx.symm


private theorem functorMapTransport_cast {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    {x y x' y' : A} {a b : B} (e : x = x') (d : y = y')
    (ex : F.obj x' = a) (ey : F.obj y' = b) (f : x ⟶ y) :
    Equiv.cast (congrArg₂ (fun (x y : B) => (x ⟶ y)) ex ey)
        (F.map ((eqToIso e).inv ≫ f ≫ (eqToIso d).hom)) =
      Equiv.cast (congrArg₂ (fun (x y : B) => (x ⟶ y))
        ((congrArg F.obj e).trans ex) ((congrArg F.obj d).trans ey)) (F.map f) := by
  subst x' y' a b
  simp

private theorem strictVertexHomComponents_strictBasedHom {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌)
    (f : Y ⟶ Z) (hf : f.hom.app (op ⦋0⦌) y = z) :
    strictVertexHomComponents y z (strictBasedHom y z f hf) = π₀.mk (originalStrictMapPoint y z f hf) := by
  let F := nerveHomotopyCategoryToComponents D.{u}
  let g := ordinaryStrictArrow y z f hf
  let e := congrArg (SSet.HomotopyCategory.mk (X := SimplicialNerve D.{u})) (ordinaryStrictVertex_eq z)
  let d := congrArg (SSet.HomotopyCategory.mk (X := SimplicialNerve D.{u})) (ordinaryStrictVertex_eq y)
  have h := functorMapTransport_cast F e d (strictVertexComponent_eq z) (strictVertexComponent_eq y)
    (homMk (simplicialNerveEdge g))
  change (SimplicialComponents.homEquiv _ _)
      (Equiv.cast _ (F.map ((eqToIso e).inv ≫ homMk (simplicialNerveEdge g) ≫ (eqToIso d).hom))) = _
  rw [h]
  have H := nerveHomotopyCategoryToComponents_map_edge g
  change F.map (homMk (simplicialNerveEdge g)) = _ at H
  rw [H]
  rfl


end
end HigherToposTheory.HoyoisEquivalenceRecognition

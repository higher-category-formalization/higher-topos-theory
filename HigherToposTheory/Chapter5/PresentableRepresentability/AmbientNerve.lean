module

import all HigherToposTheory.Chapter5.PresentableRepresentability.OppositeNerveValueLift
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction

open CategoryTheory BraidedCategory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet SimplicialThickening
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private abbrev L := SSet.uliftFunctor.{w,u}
private abbrev N := simplicialNerveFunctor.{u}

/-- The widened object type with its original simplicial Homs. -/
@[instance_reducible] def ambientObjectEnrichment (B : SmallSimplicialCategory.{u}) :
    EnrichedCategory SSet.{u} (ULift.{w} B) where
  Hom x y := x.down ⟶[SSet.{u}] y.down
  id x := eId SSet.{u} x.down
  comp x y z := eComp SSet.{u} x.down y.down z.down
  id_comp x y := e_id_comp SSet.{u} x.down y.down
  comp_id x y := e_comp_id SSet.{u} x.down y.down
  assoc w x y z := e_assoc SSet.{u} w.down x.down y.down z.down

attribute [local instance] ambientObjectEnrichment

/-- Widen objects and Hom simplicial sets for the common-universe coherent nerve. -/
abbrev ambientCategory (B : SmallSimplicialCategory.{u}) :=
  @simplicialEnrichmentULift.{u,w} (ULift.{w} B) (ambientObjectEnrichment B)

private abbrev thick (d : SimplexCategory) : SmallSimplicialCategory.{u} :=
  cosimplicialThickening.{u}.obj d

private def relabel {A B : SmallSimplicialCategory.{u}} (F : A ⟶ B) :
    EnrichedFunctor SSet.{u} A (ULift.{w} B) where
  obj x := ULift.up (F.obj x)
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

private def ambientCategoryForgetObject (B : SmallSimplicialCategory.{u}) :
    EnrichedFunctor SSet.{u} (ULift.{w} B) B where
  obj := ULift.down
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} x.down y.down z.down ≫ 𝟙 _ =
      (𝟙 (x.down ⟶[SSet.{u}] y.down) ⊗ₘ 𝟙 (y.down ⟶[SSet.{u}] z.down)) ≫ _
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]

private def relabelEquiv (A B : SmallSimplicialCategory.{u}) :
    (A ⟶ B) ≃ EnrichedFunctor SSet.{u} A (ULift.{w} B) := by
  refine ⟨relabel, fun F ↦ F.comp SSet.{u} (ambientCategoryForgetObject B), ?_, ?_⟩
  · intro F
    exact EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ Category.comp_id _)
  · intro F
    exact EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ Category.comp_id _)

private def ordinalComparison (d : SimplexCategory) :
    TransportEnrichment L.{u,w} (thick.{u} d) ≃ thick.{max u w} d where
  toFun x := ⟨⟨x.as.down⟩⟩
  invFun x := ⟨⟨x.as.down⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def ordinalPrecomp (B : SmallSimplicialCategory.{u}) (d : SimplexCategory) :=
  EnrichedFunctor.precompEquiv (C := TransportEnrichment L.{u,w} (ULift.{w} B))
    (uliftOrdinalEnrichedFunctor.{u,w} d.len) (ordinalComparison.{u,w} d)
    (fun _ ↦ rfl) (fun x y ↦ by
      change IsIso (uliftOrdinalHomIso.{u,w} d.len x.as.down y.as.down).hom
      infer_instance)

private def nerveSimplexEquiv (B : SmallSimplicialCategory.{u}) (d : SimplexCategoryᵒᵖ) :
    (L.{u,w}.obj (simplicialNerveFunctor.obj B)).obj d ≃
      (simplicialNerveFunctor.obj (ambientCategory.{u,w} B)).obj d :=
  Equiv.ulift.trans ((relabelEquiv (thick.{u} d.unop) B).trans
    ((enrichedFunctorTransportEquiv L.{u,w} fullyFaithfulSSetULift).trans
      (ordinalPrecomp.{u,w} B d.unop).symm))

set_option backward.isDefEq.respectTransparency false in
private theorem nerveSimplexEquiv_precomp (B : SmallSimplicialCategory.{u}) (d : SimplexCategoryᵒᵖ)
    (x : (L.{u,w}.obj (simplicialNerveFunctor.obj B)).obj d) :
    ordinalPrecomp.{u,w} B d.unop (nerveSimplexEquiv.{u,w} B d x) =
      enrichedFunctorTransport L.{u,w} (relabel x.down) := by
  exact (ordinalPrecomp.{u,w} B d.unop).apply_symm_apply _

set_option backward.isDefEq.respectTransparency false in
/-- The nerve of the lifted enriched category is the lift of its original
nerve. The original object label is carried to the corresponding lifted label. -/
def ambientCategoryNerveIso (B : SmallSimplicialCategory.{u}) :
    (SSet.uliftFunctor.{w,u}).obj (simplicialNerveFunctor.obj B) ≅
      simplicialNerveFunctor.obj (ambientCategory.{u,w} B) := by
  refine NatIso.ofComponents (fun d ↦ (nerveSimplexEquiv.{u,w} B d).toIso) ?_
  intro d e f
  apply ConcreteCategory.hom_ext
  intro x
  change nerveSimplexEquiv.{u,w} B e ((L.{u,w}.obj (simplicialNerveFunctor.obj B)).map f x) =
    (cosimplicialThickening.{max u w}.map f.unop).comp _ (nerveSimplexEquiv.{u,w} B d x)
  apply (ordinalPrecomp.{u,w} B e.unop).injective
  rw [nerveSimplexEquiv_precomp]
  have h := nerveSimplexEquiv_precomp.{u,w} B d x
  simp only [ordinalPrecomp, EnrichedFunctor.precompEquiv_apply] at h ⊢
  rw [← EnrichedFunctor.comp_assoc]
  change _ = (((uliftOrdinalEnrichedFunctor.{u,w} e.unop.len).comp _
    (SimplicialThickening.functor f.unop.toOrderHom.uliftMap)).comp _
      (nerveSimplexEquiv.{u,w} B d x))
  rw [← uliftOrdinalEnrichedFunctor_naturality, EnrichedFunctor.comp_assoc, h]
  change enrichedFunctorTransport L.{u,w} (relabel ((cosimplicialThickening.{u}.map f.unop).comp _ x.down)) =
    (enrichedFunctorTransport L.{u,w} (cosimplicialThickening.{u}.map f.unop)).comp _
      (enrichedFunctorTransport L.{u,w} (relabel x.down))
  rw [← enrichedFunctorTransport_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On vertices the lifted coherent nerve carries the original object to its lift. -/
theorem ambientCategoryNerveIso_vertex (B : SmallSimplicialCategory.{u})
    (x : (simplicialNerveFunctor.obj B) _⦋0⦌) :
    coherentNerveVertexEquiv (ambientCategory.{u,w} B)
      ((ambientCategoryNerveIso.{u,w} B).hom.app (op ⦋0⦌) (ULift.up x)) =
      ULift.up (coherentNerveVertexEquiv B x) := by
  rw [coherentNerveVertexEquiv_eval, coherentNerveVertexEquiv_eval]
  have h := nerveSimplexEquiv_precomp.{u,w} B (op ⦋0⦌) (ULift.up x)
  simp only [ordinalPrecomp, EnrichedFunctor.precompEquiv_apply] at h
  exact congrArg (fun F ↦ F.obj ⟨⟨0⟩⟩) h

local notation "OppSCat" => NativeCoherentOpposite.O

set_option backward.isDefEq.respectTransparency false in
private def ambientOppositeComparison (B : SmallSimplicialCategory.{u}) :
    ambientCategory.{u,w} (OppSCat B) ⟶ OppSCat (ambientCategory.{u,w} B) where
  obj x := op (ULift.up x.down.unop)
  map x y := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    simp only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    let X := (y.down.unop ⟶[SSet.{u}] x.down.unop)
    let Y := (z.down.unop ⟶[SSet.{u}] y.down.unop)
    let t := eComp SSet.{u} z.down.unop y.down.unop x.down.unop
    have hμ : (β_ (L.obj X) (L.obj Y)).hom ≫ Functor.LaxMonoidal.μ L Y X =
        Functor.LaxMonoidal.μ L X Y ≫ L.map (β_ X Y).hom := by
      rw [← cancel_mono (Functor.Monoidal.μIso L Y X).inv]
      apply CartesianMonoidalCategory.hom_ext <;> simp [← Functor.map_comp]
    change Functor.LaxMonoidal.μ L X Y ≫ L.map ((β_ X Y).hom ≫ t) =
      (β_ (L.obj X) (L.obj Y)).hom ≫ Functor.LaxMonoidal.μ L Y X ≫ L.map t
    rw [Functor.map_comp]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.map t) hμ.symm).trans (Category.assoc _ _ _))

private abbrev liftSimplex {B : SmallSimplicialCategory.{u}} {d : SimplexCategory}
    (F : thick.{u} d ⟶ B) : thick.{max u w} d ⟶ ambientCategory.{u,w} B :=
  (ambientCategoryNerveIso.{u,w} B).hom.app (op d) (ULift.up F)

set_option backward.isDefEq.respectTransparency false in
private theorem liftNerve_obj (B : SmallSimplicialCategory.{u}) (d : SimplexCategory)
    (F : thick d ⟶ B) (i : Fin (d.len + 1)) :
    (liftSimplex.{u,w} F).obj (⟨⟨i⟩⟩ : thick.{max u w} d) =
      ULift.up (F.obj (⟨⟨i⟩⟩ : thick.{u} d)) := by
  have h := nerveSimplexEquiv_precomp.{u,w} B (op d) (ULift.up F)
  rw [ordinalPrecomp, EnrichedFunctor.precompEquiv_apply] at h
  exact congrArg (fun K ↦ K.obj (⟨⟨i⟩⟩ : TransportEnrichment L (thick.{u} d))) h

private theorem map_eq_of_enrichedFunctor_eq {C D : Type*} [EnrichedCategory SSet.{u} C]
    [EnrichedCategory SSet.{u} D] {F G : EnrichedFunctor SSet.{u} C D}
    (h : F = G) (x y : C) :
    F.map x y ≫ eqToHom (by rw [h]) = G.map x y := by
  subst G
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem liftNerve_map (B : SmallSimplicialCategory.{u}) (d : SimplexCategory)
    (F : thick d ⟶ B) (i j : Fin (d.len + 1)) :
    (liftSimplex.{u,w} F).map (⟨⟨i⟩⟩ : thick.{max u w} d) (⟨⟨j⟩⟩ : thick.{max u w} d) ≫
      eqToHom (by rw [liftNerve_obj, liftNerve_obj]; rfl) =
    (uliftOrdinalHomIso.{u,w} d.len i j).inv ≫
      L.map (F.map (⟨⟨i⟩⟩ : thick.{u} d) (⟨⟨j⟩⟩ : thick.{u} d)) := by
  have h := nerveSimplexEquiv_precomp.{u,w} B (op d) (ULift.up F)
  rw [ordinalPrecomp, EnrichedFunctor.precompEquiv_apply] at h
  have hm := map_eq_of_enrichedFunctor_eq h
    (⟨⟨i⟩⟩ : TransportEnrichment L (thick.{u} d)) (⟨⟨j⟩⟩ : TransportEnrichment L (thick.{u} d))
  change ((uliftOrdinalHomIso.{u,w} d.len i j).hom ≫ _) ≫ _ = _ at hm
  rw [Category.assoc] at hm
  apply (cancel_epi (uliftOrdinalHomIso.{u,w} d.len i j).hom).1
  rw [Iso.hom_inv_id_assoc]
  exact hm

private abbrev reverseOrdinalMap (d : SimplexCategory) (i j : Fin (d.len+1)) :=
  (NativeCoherentOpposite.revForward.{u} d).map
    (⟨⟨i⟩⟩ : thick.{u} d) (⟨⟨j⟩⟩ : thick.{u} d)

set_option backward.isDefEq.respectTransparency false in
private theorem reverseOrdinalMap_lift (d : SimplexCategory) (i j : Fin (d.len+1)) :
    (uliftOrdinalHomIso.{u,w} d.len i j).hom ≫ reverseOrdinalMap.{max u w} d i j =
      L.map (reverseOrdinalMap.{u} d i j) ≫
        (uliftOrdinalHomIso.{u,w} d.len j.rev i.rev).hom := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro p
  apply nerve.ext_of_isThin
    (C := SimplicialThickening.Path (ULift.up.{max u w} j.rev) (ULift.up.{max u w} i.rev)) (n := n)
  funext q
  apply SimplicialThickening.Path.ext
  change NativeCoherentOpposite.rev '' (((uliftOrdinalHomIso.{u,w} d.len i j).hom.app n p).obj q).I =
    (((uliftOrdinalHomIso.{u,w} d.len j.rev i.rev).hom.app n
      (ULift.up (p.down ⋙ NativeCoherentOpposite.revPaths (ULift.up.{u} i) (ULift.up.{u} j)))).obj q).I
  rw [uliftOrdinalHomIso_hom_app_obj_I, uliftOrdinalHomIso_hom_app_obj_I]
  change _ = _ '' (NativeCoherentOpposite.rev '' (p.down.obj q).I)
  rw [Set.image_image, Set.image_image]

set_option backward.isDefEq.respectTransparency false in
private theorem ambientOppositeComparison_nerve (B : SmallSimplicialCategory.{u}) :
    SSet.opFunctor.map (ambientCategoryNerveIso.{u,w} B).hom ≫
      (reversedNerveIso (ambientCategory.{u,w} B)).hom =
     L.map (reversedNerveIso B).hom ≫
      (ambientCategoryNerveIso.{u,w} (OppSCat B)).hom ≫
        simplicialNerveFunctor.map (ambientOppositeComparison.{u,w} B) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let F : thick.{u} d.unop ⟶ B := (SSet.opObjEquiv s).down
  let I := NativeCoherentOpposite.revForward.{u} d.unop
  let J := NativeCoherentOpposite.revForward.{max u w} d.unop
  let G : thick.{u} d.unop ⟶ OppSCat B := I.comp SSet.{u} (enrichedOppositeFunctor F)
  let K := liftSimplex.{u,w} F
  let M := liftSimplex.{u,w} G
  change J.comp SSet.{max u w} (enrichedOppositeFunctor K) =
    M.comp SSet.{max u w} (ambientOppositeComparison.{u,w} B)
  refine EnrichedFunctor.ext SSet.{max u w} (fun x ↦ ?_) (fun x y ↦ ?_)
  · obtain ⟨⟨i⟩⟩ := x
    change op (K.obj (⟨⟨i.rev⟩⟩ : thick.{max u w} d.unop)) =
      op (ULift.up ((M.obj (⟨⟨i⟩⟩ : thick.{max u w} d.unop)).down.unop))
    dsimp only [K, M]
    rw [liftNerve_obj.{u,w} B, liftNerve_obj.{u,w} (OppSCat B)]
    rfl
  · obtain ⟨⟨i⟩⟩ := x
    obtain ⟨⟨j⟩⟩ := y
    let bi (l : Fin (d.unop.len + 1)) : thick.{max u w} d.unop := ⟨⟨l⟩⟩
    let si (l : Fin (d.unop.len + 1)) : thick.{u} d.unop := ⟨⟨l⟩⟩
    let Z := L.obj (G.obj (si i) ⟶[SSet.{u}] G.obj (si j))
    have hT : (M.obj (bi i) ⟶[SSet.{max u w}] M.obj (bi j)) = Z := by
      dsimp only [M]
      rw [liftNerve_obj, liftNerve_obj]
      rfl
    change (reverseOrdinalMap.{max u w} d.unop i j ≫ K.map (bi j.rev) (bi i.rev)) ≫ eqToHom _ =
      M.map (bi i) (bi j) ≫ 𝟙 _
    rw [Category.comp_id]
    apply (cancel_mono (eqToHom hT)).1
    have hCast : (K.obj (bi j.rev) ⟶[SSet.{max u w}] K.obj (bi i.rev)) = Z := by
      dsimp only [K]
      rw [liftNerve_obj, liftNerve_obj]
      rfl
    rw [Category.assoc, eqToHom_trans, show eqToHom _ = eqToHom hCast from rfl, Category.assoc]
    have hK := liftNerve_map.{u,w} B d.unop F j.rev i.rev
    have hM := liftNerve_map.{u,w} (OppSCat B) d.unop G i j
    change K.map (bi j.rev) (bi i.rev) ≫ eqToHom hCast = _ at hK
    change M.map (bi i) (bi j) ≫ eqToHom hT = _ at hM
    rw [hK, hM, ← Category.assoc]
    have hInv : reverseOrdinalMap.{max u w} d.unop i j ≫
        (uliftOrdinalHomIso.{u,w} d.unop.len j.rev i.rev).inv =
        (uliftOrdinalHomIso.{u,w} d.unop.len i j).inv ≫
          L.map (reverseOrdinalMap.{u} d.unop i j) := by
      apply (cancel_epi (uliftOrdinalHomIso.{u,w} d.unop.len i j).hom).1
      rw [← Category.assoc, reverseOrdinalMap_lift, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Iso.hom_inv_id_assoc]
    rw [hInv, Category.assoc, ← Functor.map_comp]
    rfl

end
end HigherToposTheory.PresentableRepresentability

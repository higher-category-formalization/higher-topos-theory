module

import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictModelValueLift
import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictNerveYoneda
import all HigherToposTheory.Chapter5.PresentableRepresentability.FullyFaithfulYonedaRestriction
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse

open CategoryTheory BraidedCategory EnrichedCategory MonoidalCategory Opposite SSet SimplicialThickening
open LeanFormalizations.Quasicategories
open HigherToposTheory.NativeCoherentOpposite (opHom)
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

attribute [local instance] coherentYonedaLiftObjectEnrichment

private abbrev U := SSet.uliftFunctor.{u+1,u}
private abbrev N := simplicialNerveFunctor.{u}

local notation "OppSCat" => NativeCoherentOpposite.O

set_option backward.isDefEq.respectTransparency false in
private def liftOppositeComparison (B : SmallSimplicialCategory.{u}) :
    coherentYonedaLift (OppSCat B) ⟶ OppSCat (coherentYonedaLift B) where
  obj x := op (ULift.up x.down.unop)
  map x y := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    simp only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    let X := (y.down.unop ⟶[SSet.{u}] x.down.unop)
    let Y := (z.down.unop ⟶[SSet.{u}] y.down.unop)
    let t := eComp SSet.{u} z.down.unop y.down.unop x.down.unop
    have hμ : (β_ (U.obj X) (U.obj Y)).hom ≫ Functor.LaxMonoidal.μ U Y X =
        Functor.LaxMonoidal.μ U X Y ≫ U.map (β_ X Y).hom := by
      rw [← cancel_mono (Functor.Monoidal.μIso U Y X).inv]
      apply CartesianMonoidalCategory.hom_ext <;> simp [← Functor.map_comp]
    change Functor.LaxMonoidal.μ U X Y ≫ U.map ((β_ X Y).hom ≫ t) =
      (β_ (U.obj X) (U.obj Y)).hom ≫ Functor.LaxMonoidal.μ U Y X ≫ U.map t
    rw [Functor.map_comp]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U.map t) hμ.symm).trans (Category.assoc _ _ _))

private abbrev thick (d : SimplexCategory) := cosimplicialThickening.{u}.obj d

private abbrev liftSimplex {B : SmallSimplicialCategory.{u}} {d : SimplexCategory}
    (F : thick.{u} d ⟶ B) : thick.{u+1} d ⟶ coherentYonedaLift B :=
  (coherentYonedaLiftNerveIso B).hom.app (op d) (ULift.up F)

set_option backward.isDefEq.respectTransparency false in
private theorem liftNerve_obj (B : SmallSimplicialCategory.{u}) (d : SimplexCategory)
    (F : thick d ⟶ B) (i : Fin (d.len + 1)) :
    (liftSimplex F).obj (⟨⟨i⟩⟩ : thick.{u+1} d) =
      ULift.up (F.obj (⟨⟨i⟩⟩ : thick.{u} d)) := by
  have h := nerveSimplexEquiv_precomp B (op d) (ULift.up F)
  rw [ordinalPrecomp, EnrichedFunctor.precompEquiv_apply] at h
  exact congrArg (fun K ↦ K.obj (⟨⟨i⟩⟩ : TransportEnrichment U (thick.{u} d))) h

private theorem map_eq_of_enrichedFunctor_eq {C D : Type*} [EnrichedCategory SSet.{u} C]
    [EnrichedCategory SSet.{u} D] {F G : EnrichedFunctor SSet.{u} C D}
    (h : F = G) (x y : C) :
    F.map x y ≫ eqToHom (by rw [h]) = G.map x y := by
  subst G
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem liftNerve_map (B : SmallSimplicialCategory.{u}) (d : SimplexCategory)
    (F : thick d ⟶ B) (i j : Fin (d.len + 1)) :
    (liftSimplex F).map (⟨⟨i⟩⟩ : thick.{u+1} d) (⟨⟨j⟩⟩ : thick.{u+1} d) ≫
      eqToHom (by rw [liftNerve_obj, liftNerve_obj]; rfl) =
    (uliftOrdinalHomIso.{u,u+1} d.len i j).inv ≫
      U.map (F.map (⟨⟨i⟩⟩ : thick.{u} d) (⟨⟨j⟩⟩ : thick.{u} d)) := by
  have h := nerveSimplexEquiv_precomp B (op d) (ULift.up F)
  rw [ordinalPrecomp, EnrichedFunctor.precompEquiv_apply] at h
  have hm := map_eq_of_enrichedFunctor_eq h
    (⟨⟨i⟩⟩ : TransportEnrichment U (thick.{u} d)) (⟨⟨j⟩⟩ : TransportEnrichment U (thick.{u} d))
  change ((uliftOrdinalHomIso.{u,u+1} d.len i j).hom ≫ _) ≫ _ = _ at hm
  rw [Category.assoc] at hm
  apply (cancel_epi (uliftOrdinalHomIso.{u,u+1} d.len i j).hom).1
  rw [Iso.hom_inv_id_assoc]
  exact hm

private abbrev reverseOrdinalMap (d : SimplexCategory) (i j : Fin (d.len+1)) :=
  (NativeCoherentOpposite.revForward.{u} d).map
    (⟨⟨i⟩⟩ : thick.{u} d) (⟨⟨j⟩⟩ : thick.{u} d)

set_option backward.isDefEq.respectTransparency false in
private theorem reverseOrdinalMap_lift (d : SimplexCategory) (i j : Fin (d.len+1)) :
    (uliftOrdinalHomIso.{u,u+1} d.len i j).hom ≫ reverseOrdinalMap.{u+1} d i j =
      U.map (reverseOrdinalMap.{u} d i j) ≫
        (uliftOrdinalHomIso.{u,u+1} d.len j.rev i.rev).hom := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro p
  apply nerve.ext_of_isThin
    (C := SimplicialThickening.Path (ULift.up.{u+1} j.rev) (ULift.up.{u+1} i.rev)) (n := n)
  funext q
  apply SimplicialThickening.Path.ext
  change NativeCoherentOpposite.rev '' (((uliftOrdinalHomIso.{u,u+1} d.len i j).hom.app n p).obj q).I =
    (((uliftOrdinalHomIso.{u,u+1} d.len j.rev i.rev).hom.app n
      (ULift.up (p.down ⋙ NativeCoherentOpposite.revPaths (ULift.up.{u} i) (ULift.up.{u} j)))).obj q).I
  rw [uliftOrdinalHomIso_hom_app_obj_I, uliftOrdinalHomIso_hom_app_obj_I]
  change _ = _ '' (NativeCoherentOpposite.rev '' (p.down.obj q).I)
  rw [Set.image_image, Set.image_image]

set_option backward.isDefEq.respectTransparency false in
private theorem liftOppositeComparison_nerve (B : SmallSimplicialCategory.{u}) :
    SSet.opFunctor.map (coherentYonedaLiftNerveIso B).hom ≫
      (reversedNerveIso (coherentYonedaLift B)).hom =
    (liftedOpposite (N.obj B)).inv ≫ U.map (reversedNerveIso B).hom ≫
      (coherentYonedaLiftNerveIso (OppSCat B)).hom ≫
        simplicialNerveFunctor.map (liftOppositeComparison B) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let F : thick.{u} d.unop ⟶ B := (SSet.opObjEquiv s).down
  let I := NativeCoherentOpposite.revForward.{u} d.unop
  let J := NativeCoherentOpposite.revForward.{u+1} d.unop
  let G : thick.{u} d.unop ⟶ OppSCat B := I.comp SSet.{u} (enrichedOppositeFunctor F)
  let K := liftSimplex F
  let M := liftSimplex G
  change J.comp SSet.{u+1} (enrichedOppositeFunctor K) =
    M.comp SSet.{u+1} (liftOppositeComparison B)
  refine EnrichedFunctor.ext SSet.{u+1} (fun x ↦ ?_) (fun x y ↦ ?_)
  · obtain ⟨⟨i⟩⟩ := x
    change op (K.obj (⟨⟨i.rev⟩⟩ : thick.{u+1} d.unop)) =
      op (ULift.up ((M.obj (⟨⟨i⟩⟩ : thick.{u+1} d.unop)).down.unop))
    dsimp only [K, M]
    rw [liftNerve_obj B, liftNerve_obj (OppSCat B)]
    rfl
  · obtain ⟨⟨i⟩⟩ := x
    obtain ⟨⟨j⟩⟩ := y
    let bi (l : Fin (d.unop.len + 1)) : thick.{u+1} d.unop := ⟨⟨l⟩⟩
    let si (l : Fin (d.unop.len + 1)) : thick.{u} d.unop := ⟨⟨l⟩⟩
    let Z := U.obj (G.obj (si i) ⟶[SSet.{u}] G.obj (si j))
    have hT : (M.obj (bi i) ⟶[SSet.{u+1}] M.obj (bi j)) = Z := by
      dsimp only [M]
      rw [liftNerve_obj, liftNerve_obj]
      rfl
    change (reverseOrdinalMap.{u+1} d.unop i j ≫ K.map (bi j.rev) (bi i.rev)) ≫ eqToHom _ =
      M.map (bi i) (bi j) ≫ 𝟙 _
    rw [Category.comp_id]
    apply (cancel_mono (eqToHom hT)).1
    have hCast : (K.obj (bi j.rev) ⟶[SSet.{u+1}] K.obj (bi i.rev)) = Z := by
      dsimp only [K]
      rw [liftNerve_obj, liftNerve_obj]
      rfl
    rw [Category.assoc, eqToHom_trans, show eqToHom _ = eqToHom hCast from rfl, Category.assoc]
    have hK := liftNerve_map B d.unop F j.rev i.rev
    have hM := liftNerve_map (OppSCat B) d.unop G i j
    change K.map (bi j.rev) (bi i.rev) ≫ eqToHom hCast = _ at hK
    change M.map (bi i) (bi j) ≫ eqToHom hT = _ at hM
    rw [hK, hM, ← Category.assoc]
    have hInv : reverseOrdinalMap.{u+1} d.unop i j ≫
        (uliftOrdinalHomIso.{u,u+1} d.unop.len j.rev i.rev).inv =
        (uliftOrdinalHomIso.{u,u+1} d.unop.len i j).inv ≫
          U.map (reverseOrdinalMap.{u} d.unop i j) := by
      apply (cancel_epi (uliftOrdinalHomIso.{u,u+1} d.unop.len i j).hom).1
      rw [← Category.assoc, reverseOrdinalMap_lift, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Iso.hom_inv_id_assoc]
    rw [hInv, Category.assoc, ← Functor.map_comp]
    rfl

end
end HigherToposTheory.PresentableRepresentability

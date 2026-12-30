module

import all HigherToposTheory.Chapter5.PresentableRepresentability.OppositeNerveValueLift
import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictHomValueLift
import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictModelValueLift
import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictNerveYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedNerveMapping
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction

open CategoryTheory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

attribute [local instance] coherentYonedaLiftObjectEnrichment

private abbrev U := SSet.uliftFunctor.{u+1,u}
private abbrev V := SSet.uliftFunctor.{u+2,u+1}
private abbrev O := NativeCoherentOpposite.O
private abbrev N := simplicialNerveFunctor.{u}
private abbrev E := simplicialNerveEnrichmentULiftIso.{u,u+1} KanCat.{u}

set_option backward.isDefEq.respectTransparency false in
private theorem liftedNerve_valueLift {B : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} B KanCat.{u}) :
    V.map (liftedSimplicialNerveMap F) ≫ spacesValueUniverseLift =
      V.map (coherentYonedaLiftNerveIso B).hom ≫
        liftedSimplicialNerveMap ((liftLabel F).comp SSet.{u+1} kanValueUniverseLift) := by
  rw [← liftedSimplicialNerveMap_transport F]
  change V.map ((coherentYonedaLiftNerveIso B).hom ≫
    simplicialNerveFunctor.map (liftLabel F) ≫ E.hom) ≫
    V.map E.inv ≫ liftedSimplicialNerveMap kanValueUniverseLift = _
  simp only [Functor.map_comp, Category.assoc]
  have hCancel :
      V.map E.hom ≫ V.map E.inv ≫ liftedSimplicialNerveMap kanValueUniverseLift =
        liftedSimplicialNerveMap kanValueUniverseLift :=
    (V.mapIso E).hom_inv_id_assoc _
  rw [hCancel]
  exact congrArg (V.map (coherentYonedaLiftNerveIso B).hom ≫ ·)
    (liftedNerve_precomp (liftLabel F) kanValueUniverseLift)

set_option backward.isDefEq.respectTransparency false in
theorem strictNerveValueLiftCoherence : StrictNerveValueLiftCoherence.{u} := by
  intro B a h
  let D := coherentYonedaLift B
  let T := O D
  let e := liftOppositeComparison B
  let F : EnrichedFunctor SSet.{u} (O B) KanCat.{u} :=
    kanLabel (coherentRepresentableDiagram a).presheaf h
  let Fₗ := liftLabel F
  let G : EnrichedFunctor SSet.{u+1} T KanCat.{u+1} :=
    kanLabel (coherentRepresentableDiagram (coherentYonedaLiftObject a)).presheaf
      (fun x ↦ (kanComplex_ulift_iff _).2 (h x.down))
  let k (x : T) : KanCat.{u+1} :=
    kanValueUniverseLift.obj (F.obj (op x.unop.down))
  let i (x : T) : G.obj x ≅ k x :=
    liftKanObjIso (F.obj (op x.unop.down))
  let G' := conjugateKanLabel G k i
  have hEq : e.comp SSet.{u+1} G' = Fₗ.comp SSet.{u+1} kanValueUniverseLift := by
    refine EnrichedFunctor.ext SSet.{u+1} (fun _ ↦ rfl) (fun x y ↦ ?_)
    change (𝟙 _ ≫ (G.map (e.obj x) (e.obj y) ≫ _)) ≫ eqToHom _ =
      (U.map (F.map x.down y.down) ≫ (rawKanLift.map _ _ ≫ _))
    rw [eqToHom_refl, Category.comp_id, Category.id_comp, ← Category.assoc]
    exact congrArg (· ≫ (Iso.eHomCongr _ (i (e.obj x)) (i (e.obj y))).hom)
      (strictHomLabel_lift_map a h (e.obj x) (e.obj y)).symm
  let t := V.map (SSet.opFunctor.map (coherentYonedaLiftNerveIso B).hom ≫
    (reversedNerveIso D).hom)
  have hHom := (conjugateKanLabel_homotopic G k i).comp_left t
  have hRight :
      t ≫ liftedSimplicialNerveMap G' =
        V.map ((liftedOpposite (N.obj B)).inv ≫ strictNerveRepresentable a h) ≫
          spacesValueUniverseLift := by
    dsimp only [t]
    rw [liftOppositeComparison_nerve B]
    simp only [Functor.map_comp, Category.assoc]
    rw [liftedNerve_precomp, hEq]
    have hV := (liftedNerve_valueLift F).symm
    have hValue := congrArg
      (V.map (liftedOpposite (N.obj B)).inv ≫ V.map (U.map (reversedNerveIso B).hom) ≫ ·) hV
    simpa only [strictNerveRepresentable, Functor.map_comp, Category.assoc] using hValue
  rw [hRight] at hHom
  change AreHomotopic (V.map (SSet.opFunctor.map (coherentYonedaLiftNerveIso B).hom) ≫
      strictNerveRepresentable (coherentYonedaLiftObject a) _) _
  rw [strictNerveRepresentable, ← Category.assoc, ← Functor.map_comp]
  exact hHom

end
end HigherToposTheory.PresentableRepresentability

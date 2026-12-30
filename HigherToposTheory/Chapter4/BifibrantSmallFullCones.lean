module

public import HigherToposTheory.Chapter4.BifibrantSmallFullCocones
public import HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCone
import all HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCone
import all HigherToposTheory.Chapter4.BifibrantSmallFullCocones
import all HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
import all HigherToposTheory.Chapter4.BifibrantNerveSmallFullSubcategories
import all HigherToposTheory.Chapter4.StrictDiagramConeNerves
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse

/-!
# Ordinary cones in small full subcategories of the bifibrant nerve

The strict enriched left cone on the lifted ordinary legs, restricted to the
original index, recovers the actual ordinary cone in the bifibrant nerve.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

universe u v w z

noncomputable section

attribute [local instance] CategoryTheory.uliftCategory uliftEnrichment

variable {I : Type u} [SmallCategory I]
  {A : Type (u + 1)} [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

-- The target can have small Homs without being a small category.
private def leftConeExtension {D : Type v} [Category.{w} D] {F : I ⥤ D} (c : Cone F) :
    Join.{u, u, u, u} (ULift.{u} (Fin 1)) I ⥤ D :=
  Join.mkFunctor ((Functor.const _).obj c.pt) F
    { app := fun p ↦ c.π.app p.2
      naturality := fun _ _ f ↦ c.π.naturality f.2 }

section Lift

variable {C : Type u} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
  {U : C ⥤ D} (hU : U.FullyFaithful)
  {F : I ⥤ D} (c : Cone F)
  (x : I → C) (hx : ∀ i, U.obj (x i) = F.obj i)
  (p : C) (hp : U.obj p = c.pt)

private def liftCone : Cone (liftDiagram hU x hx) where
  pt := p
  π :=
    { app := fun i ↦ hU.preimage (eqToHom hp ≫ c.π.app i ≫ eqToHom (hx i).symm)
      naturality := fun i j f ↦ hU.map_injective (by
        simp [liftDiagram, Category.assoc]) }

private theorem liftCone_extension :
    leftConeExtension (liftCone hU c x hx p hp) ⋙ U = leftConeExtension c := by
  let hobj : ∀ j, (leftConeExtension (liftCone hU c x hx p hp) ⋙ U).obj j =
      (leftConeExtension c).obj j := fun j ↦
    match j with
    | .left _ => hp
    | .right i => hx i
  refine CategoryTheory.Functor.ext hobj fun j k f ↦ ?_
  induction f using Join.homInduction with
  | left i j f =>
    change U.map (𝟙 p) = eqToHom hp ≫ 𝟙 c.pt ≫ eqToHom hp.symm
    simp
  | right i j f =>
    exact hU.map_preimage _
  | edge i j =>
    exact hU.map_preimage _

end Lift

private theorem leftConeExtension_mapCone
    {C : Type v} [Category.{w} C] {D : Type (u + 1)} [Category.{z} D]
    {F : I ⥤ C} (c : Cone F) (G : C ⥤ D) :
    leftConeExtension (G.mapCone c) = leftConeExtension c ⋙ G := by
  refine CategoryTheory.Functor.ext (fun j ↦ by cases j <;> rfl) fun i j f ↦ ?_
  induction f using Join.homInduction with
  | left i j f =>
    change 𝟙 (G.obj c.pt) = 𝟙 _ ≫ G.map (𝟙 c.pt) ≫ 𝟙 _
    simp
  | right i j f =>
    change G.map (F.map f) = 𝟙 _ ≫ G.map (F.map f) ≫ 𝟙 _
    simp
  | edge i j =>
    change G.map (c.π.app j) = 𝟙 _ ≫ G.map (c.π.app j) ≫ 𝟙 _
    simp

private theorem liftedCone_eq {F : I ⥤ BifibrantObject A} (c : Cone F) :
    bifibrantConeNerve c =
      (liftedLeftConeIso I).inv ≫
        liftedStrictDiagramNerve (leftConeExtension c ⋙ bifibrantOrdinary A ⋙
          liftedOrdinary A) := by
  unfold bifibrantConeNerve strictConeNerve
  change (liftedLeftConeIso I).inv ≫
    liftedStrictDiagramNerve (leftConeExtension ((liftedBifibrantOrdinary A).mapCone c)) = _
  rw [leftConeExtension_mapCone, liftedBifibrantOrdinary_eq]

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryLeftConeExtension_vertex {F : I ⥤ BifibrantObject A} (c : Cone F)
    (j : Join.{u, u, u, u} (ULift.{u} (Fin 1)) I) :
    modelBifibrantVertexObject ((bifibrantConeNerve c).app (op ⦋0⦌)
      ((liftedLeftConeIso I).hom.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm j)))) =
      (bifibrantOrdinary A).obj ((leftConeExtension c).obj j) := by
  rw [liftedCone_eq]
  change simplicialNerveVertexEquiv (BifibrantObjectsSimplicial A)
      ((modelBifibrantNerveIso A).hom.app (op ⦋0⦌)
        ((liftedStrictDiagramNerve (leftConeExtension c ⋙ bifibrantOrdinary A ⋙
          liftedOrdinary A)).app (op ⦋0⦌)
          ((liftedLeftConeIso I).inv.app (op ⦋0⦌) ((liftedLeftConeIso I).hom.app (op ⦋0⦌)
            (ULift.up (nerveEquiv.symm j)))))) = _
  rw [Iso.hom_inv_id_app_apply]
  change simplicialNerveVertexEquiv (BifibrantObjectsSimplicial A)
    ((simplicialNerveEnrichmentULiftIso.{u,u + 1} (BifibrantObjectsSimplicial A)).hom.app _ _) = _
  rw [simplicialNerveEnrichmentULiftIso_vertex, coherentNerveVertexEquiv_eval,
    liftedStrictDiagramNerve_vertex]
  rfl

section SmallFull

variable {F : I ⥤ BifibrantObject A} (c : Cone F)
  (T : Set ((modelBifibrantNerve A) _⦋0⦌)) [Small.{u} T]
  (hT : Set.range ((bifibrantConeNerve c).app (op ⦋0⦌)) ⊆ T)

private def coneVertex (j : Join.{u, u, u, u} (ULift.{u} (Fin 1)) I) : (modelBifibrantNerve A) _⦋0⦌ :=
  (bifibrantConeNerve c).app (op ⦋0⦌)
    ((liftedLeftConeIso I).hom.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm j)))

private def smallFullConeObject (j : Join.{u, u, u, u} (ULift.{u} (Fin 1)) I) : BifibrantSmallFull T :=
  equivShrink T ⟨coneVertex c j, hT ⟨_, rfl⟩⟩

private theorem inclusion_smallFullConeObject (j : Join.{u, u, u, u} (ULift.{u} (Fin 1)) I) :
    (inclusion T).obj (smallFullConeObject c T hT j) =
      (bifibrantOrdinary A).obj ((leftConeExtension c).obj j) := by
  change modelBifibrantVertexObject ((equivShrink T).symm
    (equivShrink T ⟨coneVertex c j, hT ⟨_, rfl⟩⟩)).1 = _
  rw [Equiv.symm_apply_apply]
  exact ordinaryLeftConeExtension_vertex c j

/-- The original diagram of a bifibrant cone, lifted through the full
simplicial inclusion on its vertices. -/
def bifibrantSmallFullConeDiagram : I ⥤ BifibrantSmallFull T :=
  liftDiagram (F := F ⋙ bifibrantOrdinary A) (inclusionFullyFaithful T)
    (fun i ↦ smallFullConeObject c T hT (.right i))
    (fun i ↦ inclusion_smallFullConeObject c T hT (.right i))

/-- The original bifibrant cone lifted to the small full simplicial
subcategory. Its legs are the preimages of the original legs under inclusion. -/
def bifibrantSmallFullCone : Cone (bifibrantSmallFullConeDiagram c T hT) :=
  liftCone (inclusionFullyFaithful T) ((bifibrantOrdinary A).mapCone c)
    (fun i ↦ smallFullConeObject c T hT (.right i))
    (fun i ↦ inclusion_smallFullConeObject c T hT (.right i))
    (smallFullConeObject c T hT (.left ⟨0⟩))
    (inclusion_smallFullConeObject c T hT (.left ⟨0⟩))

private theorem smallFullCone_extension :
    ordinaryLeftConeExtension (bifibrantSmallFullCone c T hT) ⋙ inclusion T =
      leftConeExtension c ⋙ bifibrantOrdinary A :=
  (liftCone_extension _ _ _ _ _ _).trans (leftConeExtension_mapCone c _)

set_option backward.isDefEq.respectTransparency false in
/-- The lifted nerve of the strict enriched cone, on the ordinary nerve of
the original index, is the actual cone after inclusion. -/
@[reassoc]
theorem bifibrantSmallFullCone_nerve_comp :
    (uliftLeftConeIso (nerve I)).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConeFunctor.map (discreteIndexNerveMap I) ≫
        (ordinaryStrictCone (bifibrantSmallFullCone c T hT)).nerve) ≫
      bifibrantSmallFullNerveMap T = bifibrantConeNerve c := by
  rw [ordinaryStrictCone_nerve, Functor.map_comp, Category.assoc,
    bifibrantSmallFullNerveMap, liftedStrictDiagramNerve_comp_assoc,
    Iso.hom_inv_id, Category.comp_id, ← Functor.assoc,
    smallFullCone_extension c T hT, liftedCone_eq]
  have h : liftedLeftConeIso.{u, u + 1} I =
      L.mapIso (ordinaryLeftConeNerveIso I) ≪≫ uliftLeftConeIso (nerve I) := by
    apply Iso.ext
    rfl
  rw [h, Iso.trans_inv, Functor.mapIso_inv, Category.assoc, Functor.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- A supplied corestriction is the lifted strict enriched cone on the
ordinary nerve of the index, under the small-full nerve identification. -/
theorem bifibrantSmallFullCone_nerve_eq_corestriction
    (q' : simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)) ⟶
      (fullSubcategory (modelBifibrantNerve A)
        (fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ T) : SSet.{u + 1}))
    (hq' : q' ≫ (fullSubcategory (modelBifibrantNerve A)
      (fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ T)).ι = bifibrantConeNerve c) :
    (uliftLeftConeIso (nerve I)).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConeFunctor.map (discreteIndexNerveMap I) ≫
        (ordinaryStrictCone (bifibrantSmallFullCone c T hT)).nerve) ≫
      (bifibrantSmallFullNerveIso T).hom = q' := by
  apply (cancel_mono (fullSubcategory (modelBifibrantNerve A)
    (fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ T)).ι).1
  simpa only [Category.assoc, bifibrantSmallFullNerveIso_hom_ι, hq'] using
    bifibrantSmallFullCone_nerve_comp c T hT

end SmallFull

end

end HigherToposTheory

module

public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter4.StrictFilteredRightCones
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# Coherent nerves of strict cones

The ordinary cone extensions give the actual joined diagrams in the coherent
nerve, with a base equation in the ambient simplicial universe.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory

universe u v

noncomputable section

variable {I : Type u} [SmallCategory I]
  {D : Type (max u v)} [SmallCategory D] [SimplicialCategory D]

/-- The nerve of the strict diagram, using the original coherent nerve of its target. -/
@[expose]
def liftedStrictDiagramNerve (F : I ⥤ D) : (SSet.uliftFunctor.{v, u}).obj (nerve I) ⟶ SimplicialNerve D :=
  (show (SSet.uliftFunctor.{v, u}).obj (nerve I) ⟶ nerve D from
    { app := fun _ ↦ ↾fun c ↦ c.down ⋙ F
      naturality := fun _ _ _ ↦ rfl }) ≫ ordinaryToSimplicialNerve D

/-- Each vertex is sent to the actual value of the supplied ordinary diagram. -/
theorem liftedStrictDiagramNerve_vertex (F : I ⥤ D) (i : I) :
    ((liftedStrictDiagramNerve.{u, v} F).app (op ⦋0⦌)
      (ULift.up (nerveEquiv.symm i))).obj ⟨⟨0⟩⟩ = F.obj i := rfl

@[reassoc]
theorem liftedStrictDiagramNerve_restrict {J : Type u} [SmallCategory J]
    (G : J ⥤ I) (F : I ⥤ D) :
    (SSet.uliftFunctor.{v, u}).map (nerveMap G) ≫ liftedStrictDiagramNerve F = liftedStrictDiagramNerve (G ⋙ F) := by
  ext d x
  rfl

/-- The ordinary cone extension of the supplied cocone. -/
def ordinaryRightConeExtension {F : I ⥤ D} (c : Cocone F) : OrdinaryRightCone I ⥤ D :=
  Join.mkFunctor F ((Functor.const _).obj c.pt)
    { app := fun p ↦ c.ι.app p.1
      naturality := fun _ _ f ↦ c.ι.naturality f.1 }

/-- The ordinary cone extension of the supplied cone. -/
def ordinaryLeftConeExtension {F : I ⥤ D} (c : Cone F) : Join (ULift.{u} (Fin 1)) I ⥤ D :=
  Join.mkFunctor ((Functor.const _).obj c.pt) F
    { app := fun p ↦ c.π.app p.2
      naturality := fun _ _ f ↦ c.π.naturality f.2 }

private def liftedRightConeIso (I : Type u) [SmallCategory I] :
    (SSet.uliftFunctor.{v, u}).obj (nerve (OrdinaryRightCone I)) ≅ simplicialRightCone ((SSet.uliftFunctor.{v, u}).obj (nerve I)) :=
  (SSet.uliftFunctor.{v, u}).mapIso (OrdinaryRightCone.nerveIso I) ≪≫ uliftJoinStdIso.{u, v} (nerve I) ⦋0⦌

set_option backward.isDefEq.respectTransparency false in
private theorem liftedRightConeIso_base (I : Type u) [SmallCategory I] :
    (SSet.uliftFunctor.{v, u}).map (nerveMap (OrdinaryRightCone.incl I)) ≫ (liftedRightConeIso.{u, v} I).hom =
      simplicialRightConeDiagram.app ((SSet.uliftFunctor.{v, u}).obj (nerve I)) := by
  rw [liftedRightConeIso, Iso.trans_hom, ← Category.assoc, Functor.mapIso_hom,
    ← Functor.map_comp, OrdinaryRightCone.nerveIso_hom_base]
  exact uliftJoinStdIso_inl _ _

private def ordinaryLeftConeIso (I : Type u) [SmallCategory I] :
    nerve (Join (ULift.{u} (Fin 1)) I) ≅ simplicialLeftCone (nerve I) :=
  nerveJoinIso (ULift.{u} (Fin 1)) I ≪≫
    simplicialJoinBifunctor.mapIso ((stdSimplex.isoNerve 0).symm.prod (Iso.refl (nerve I)))

private theorem ordinaryLeftConeIso_base (I : Type u) [SmallCategory I] :
    nerveMap (Join.inclRight (ULift.{u} (Fin 1)) I) ≫ (ordinaryLeftConeIso I).hom =
      simplicialLeftConeDiagram.app (nerve I) := by
  have h : simplicialLeftConeDiagram.app (nerve I) ≫ (ordinaryLeftConeIso I).inv =
      nerveMap (Join.inclRight (ULift.{u} (Fin 1)) I) := by
    change simplicialJoinInr Δ[0] (nerve I) ≫
      (simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 (nerve I)) ≫ _) = _
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
    exact nerveJoinIso_inr (ULift.{u} (Fin 1)) I
  rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private def liftedLeftConeIso (I : Type u) [SmallCategory I] :
    (SSet.uliftFunctor.{v, u}).obj (nerve (Join (ULift.{u} (Fin 1)) I)) ≅ simplicialLeftCone ((SSet.uliftFunctor.{v, u}).obj (nerve I)) :=
  (SSet.uliftFunctor.{v, u}).mapIso (ordinaryLeftConeIso I) ≪≫ uliftJoinIso _ _ ≪≫
    simplicialJoinBifunctor.mapIso ((uliftStdIso ⦋0⦌).prod (Iso.refl _))

set_option backward.isDefEq.respectTransparency false in
private theorem liftedLeftConeIso_base (I : Type u) [SmallCategory I] :
    (SSet.uliftFunctor.{v, u}).map (nerveMap (Join.inclRight (ULift.{u} (Fin 1)) I)) ≫ (liftedLeftConeIso.{u, v} I).hom =
      simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{v, u}).obj (nerve I)) := by
  simp only [liftedLeftConeIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← Functor.map_comp, ordinaryLeftConeIso_base, ← Category.assoc]
  change ((SSet.uliftFunctor.{v, u}).map (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] (nerve I)) ≫ (uliftJoinIso _ _).hom) ≫ _ = _
  rw [uliftJoinIso_inr]
  exact (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
    (uliftStdIso.{u, v} ⦋0⦌).hom (𝟙 ((SSet.uliftFunctor.{v, u}).obj (nerve I)))).trans
      (Category.id_comp _)

/-- The actual coherent nerve of the ordinary right cone extension. -/
def strictCoconeNerve {F : I ⥤ D} (c : Cocone F) :
    simplicialRightCone ((SSet.uliftFunctor.{v, u}).obj (nerve I)) ⟶ SimplicialNerve D :=
  (liftedRightConeIso I).inv ≫ liftedStrictDiagramNerve (ordinaryRightConeExtension c)

/-- The actual coherent nerve of the ordinary left cone extension. -/
def strictConeNerve {F : I ⥤ D} (c : Cone F) :
    simplicialLeftCone ((SSet.uliftFunctor.{v, u}).obj (nerve I)) ⟶ SimplicialNerve D :=
  (liftedLeftConeIso I).inv ≫ liftedStrictDiagramNerve (ordinaryLeftConeExtension c)

/-- The right cone restricts exactly to the supplied strict diagram. -/
@[reassoc]
theorem strictCoconeNerve_base {F : I ⥤ D} (c : Cocone F) :
    simplicialRightConeDiagram.app ((SSet.uliftFunctor.{v, u}).obj (nerve I)) ≫ strictCoconeNerve c =
      liftedStrictDiagramNerve F := by
  rw [strictCoconeNerve, ← liftedRightConeIso_base, Category.assoc, Iso.hom_inv_id_assoc,
    liftedStrictDiagramNerve_restrict]
  rfl

/-- The left cone restricts exactly to the supplied strict diagram. -/
@[reassoc]
theorem strictConeNerve_base {F : I ⥤ D} (c : Cone F) :
    simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{v, u}).obj (nerve I)) ≫ strictConeNerve c =
      liftedStrictDiagramNerve F := by
  rw [strictConeNerve, ← liftedLeftConeIso_base, Category.assoc, Iso.hom_inv_id_assoc,
    liftedStrictDiagramNerve_restrict]
  rfl

end

end HigherToposTheory

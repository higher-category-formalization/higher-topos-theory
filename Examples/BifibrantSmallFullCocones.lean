module

import HigherToposTheory.Chapter4.BifibrantSmallFullCocones
import HigherToposTheory.Chapter1.DiscreteSpaces
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
import all HigherToposTheory.Chapter4.StrictDiagramConeNerves
import all HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels

/-!
In the actual Kan–Quillen model, fix the one-object diagram at the point and
its cocone apex at the discrete two-point space. The leg selects either point.
The two cocone nerves corestrict to a common small full subcategory, where the
comparison with their strict enriched cocones applies to each choice of leg.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open Opposite SSet HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.BifibrantSmallFullCocones

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory
attribute [local instance] nativeKanOrdinaryEnrichment

private abbrev I := Discrete (PUnit : Type)
private abbrev star : I := ⟨PUnit.unit⟩
private abbrev Point : SSet.{0} := (SimplicialObject.const (Type 0)).obj PUnit
private abbrev Two : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool
private abbrev diagram : I ⥤ SSet.{0} := (Functor.const I).obj Point

private def leg (b : Bool) : Point ⟶ Two where
  app _ := ↾fun _ ↦ b
  naturality _ _ _ := rfl

private theorem leg_ne : leg false ≠ leg true := by
  intro h
  exact Bool.noConfusion (congr($(h).app (op ⦋0⦌) (PUnit.unit : Point _⦋0⦌)))

private def ordinaryCocone (b : Bool) : Cocone diagram where
  pt := Two
  ι := { app := fun _ ↦ leg b
         naturality := fun _ _ _ ↦ Category.id_comp _ |>.trans (Category.comp_id _).symm }

private def movingCocone (b : Bool) :=
  pointwiseBifibrantCocone (fun _ ↦ ⟨kanIsCofibrant Point, inferInstanceAs (IsFibrant Point)⟩)
    (ordinaryCocone b) ⟨kanIsCofibrant Two, inferInstanceAs (IsFibrant Two)⟩

private abbrev K := (SSet.uliftFunctor.{1,0}).obj (nerve I)
private abbrev N := modelBifibrantNerve.{0,1,0} SSet.{0}
private abbrev q (b : Bool) : simplicialRightCone K ⟶ N := bifibrantCoconeNerve (movingCocone b)

private def vertexRange (b : Bool) : Set (N _⦋0⦌) := Set.range ((q b).app (op ⦋0⦌))

private instance smallConeVertices : Small.{0} ((simplicialRightCone K) _⦋0⦌) :=
  small_of_surjective (f := fun j : OrdinaryRightCone I ↦
    (liftedRightConeIso.{0,1} I).hom.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm j))) (by
      intro z
      refine ⟨nerveEquiv (((liftedRightConeIso.{0,1} I).inv.app (op ⦋0⦌) z).down), ?_⟩
      refine Eq.trans (congrArg ((liftedRightConeIso.{0,1} I).hom.app (op ⦋0⦌)) ?_)
        (Iso.inv_hom_id_app_apply (liftedRightConeIso.{0,1} I) (op ⦋0⦌) z)
      exact congrArg ULift.up (nerveEquiv.symm_apply_apply _))

private instance (b : Bool) : Small.{0} (vertexRange b) :=
  small_range ((q b).app (op ⦋0⦌))

private def T : Set (N _⦋0⦌) := vertexRange false ∪ vertexRange true

private instance : Small.{0} T := small_union _ _

private theorem hT (b : Bool) : Set.range ((q b).app (op ⦋0⦌)) ⊆ T := by
  cases b
  · exact Set.subset_union_left
  · exact Set.subset_union_right

private abbrev C := fullSubcategory N (fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ T)

private def corestriction (b : Bool) : simplicialRightCone K ⟶ (C : SSet.{1}) :=
  Subcomplex.lift (q b) (range_le_fullSubcategory_of_vertices _ _ (fun z ↦ hT b ⟨z, rfl⟩))

private theorem corestriction_ι (b : Bool) : corestriction b ≫ C.ι = q b :=
  Subcomplex.lift_ι _ _

private abbrev liftedCocone (b : Bool) := bifibrantSmallFullCocone (movingCocone b) T (hT b)

private abbrev strictMap (b : Bool) :=
  simplicialRightConeFunctor.map (discreteIndexNerveMap I) ≫
    (ordinaryStrictCocone (liftedCocone b)).nerve

private theorem ordinaryComparison (b : Bool) :
    strictMap b = (OrdinaryRightCone.nerveIso I).inv ≫
      nerveMap (ordinaryRightConeExtension (liftedCocone b)) ≫
        ordinaryToSimplicialNerve (BifibrantSmallFull T) :=
  ordinaryStrictCocone_nerve (liftedCocone b)

private theorem comparison (b : Bool) :
    (uliftRightConeIso (nerve I)).inv ≫ (SSet.uliftFunctor.{1,0}).map (strictMap b) ≫
      (bifibrantSmallFullNerveIso T).hom = corestriction b :=
  bifibrantSmallFullCocone_nerve_eq_corestriction (movingCocone b) T (hT b) _ (corestriction_ι b)

section Edges

open CartesianMonoidalCategory

variable {D : Type 1} [SmallCategory D] [SimplicialCategory D]

private abbrev src : SimplicialThickening (ULift.{1} (Fin 2)) := ⟨⟨0⟩⟩
private abbrev tgt : SimplicialThickening (ULift.{1} (Fin 2)) := ⟨⟨1⟩⟩

/-- Decode a coherent edge by evaluating its Hom map at the endpoint path. -/
private def edgeValue (σ : (SimplicialNerve D) _⦋1⦌) : σ.obj src ⟶ σ.obj tgt :=
  (eHomEquiv SSet.{1}).symm (SSet.const (nerveEquiv.symm
    (thickeningEndpointPath src.as tgt.as (by decide))) ≫ σ.map src tgt)

private theorem edgeValue_lifted (F : OrdinaryRightCone I ⥤ D) :
    edgeValue ((liftedStrictDiagramNerve.{0,1} F).app (op ⦋1⦌)
      (ULift.up (ComposableArrows.mk₁ (Join.edge star (ULift.up (0 : Fin 1)))))) =
    F.map (Join.edge star (ULift.up (0 : Fin 1))) := by
  let f := Join.edge star (ULift.up (0 : Fin 1))
  have h : (ordinaryChainSimplex (ComposableArrows.mk₁ f ⋙ F)).map src tgt =
      toUnit _ ≫ eHomEquiv SSet.{1} (F.map f) :=
    ordinaryChainSimplex_map _ _ _ (by decide)
  change edgeValue (ordinaryChainSimplex (ComposableArrows.mk₁ f ⋙ F)) = _
  unfold edgeValue
  apply (eHomEquiv SSet.{1}).injective
  rw [Equiv.apply_symm_apply]
  rw [h]
  refine (comp_toUnit_assoc _ _).trans ?_
  simp only [toUnit_unit]
  exact Category.id_comp _

private theorem edgeValue_heq {σ τ : (SimplicialNerve D) _⦋1⦌} (h : σ = τ) :
    HEq (edgeValue σ) (edgeValue τ) := by
  cases h
  rfl

end Edges

private abbrev U := liftedBifibrantOrdinary.{0,1,0} SSet.{0}

private abbrev extension (b : Bool) := ordinaryRightConeExtension (U.mapCocone (movingCocone b))

private def movingEdge (b : Bool) :=
  (liftedStrictDiagramNerve.{0,1} (extension b)).app (op ⦋1⦌)
    (ULift.up (ComposableArrows.mk₁ (Join.edge star (ULift.up (0 : Fin 1)))))

private theorem movingEdge_value (b : Bool) :
    edgeValue (movingEdge b) = U.map ((movingCocone b).ι.app star) :=
  edgeValue_lifted (extension b)

private theorem movingEdge_ne : movingEdge false ≠ movingEdge true := by
  intro h
  have hh := edgeValue_heq (σ := movingEdge false) (τ := movingEdge true) h
  have e : edgeValue (movingEdge false) = edgeValue (movingEdge true) := eq_of_heq hh
  rw [movingEdge_value, movingEdge_value] at e
  have hU : U.Faithful := by
    constructor
    intro X Y f g hfg
    apply (eHomEquiv SSet.{0}).injective
    apply (SplitUniverseQuillen.liftPointEquiv.{0,1} _).injective
    exact congrArg (ForgetEnrichment.homTo SSet.{1}) hfg
  have he := U.map_injective e
  exact leg_ne (congrArg (fun f ↦ f.hom) he)

/-- The actual corestrictions differ on the edge from the diagram vertex to the apex. -/
private theorem corestriction_ne : corestriction false ≠ corestriction true := by
  intro h
  have he : q false = q true := by rw [← corestriction_ι, ← corestriction_ι, h]
  unfold q bifibrantCoconeNerve strictCoconeNerve at he
  have he' : liftedStrictDiagramNerve.{0,1} (extension false) =
      liftedStrictDiagramNerve.{0,1} (extension true) :=
    (cancel_epi (liftedRightConeIso.{0,1} I).inv).1 he
  apply movingEdge_ne
  unfold movingEdge
  rw [he']

/-- The ordinary-index restrictions of the strict enriched nerves retain the moving leg. -/
private theorem strictMap_ne : strictMap false ≠ strictMap true := by
  intro h
  apply corestriction_ne
  rw [← comparison, ← comparison, h]

end

end HigherToposTheory.Examples.BifibrantSmallFullCocones

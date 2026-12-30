module

import HigherToposTheory.Chapter4.BifibrantSmallFullCones
import all Examples.BifibrantSmallFullCocones
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
import all HigherToposTheory.Chapter4.StrictDiagramConeNerves
import all HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels

/-!
In the actual Kan–Quillen model, fix the one-object diagram at the discrete
two-point space and its cone apex at the point. The leg selects either point.
The two cone nerves corestrict to a common small full subcategory, where the
comparison with their strict enriched cones applies to each choice of leg.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open Opposite SSet HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.BifibrantSmallFullCones

noncomputable section

local instance model : ModelCategory SSet.{0} := kanQuillenModelCategory
attribute [local instance] nativeKanOrdinaryEnrichment

open BifibrantSmallFullCocones (I star Point Two leg leg_ne src tgt edgeValue edgeValue_heq U)

private abbrev diagram : I ⥤ SSet.{0} := (Functor.const I).obj Two

private def ordinaryCone (b : Bool) : Cone diagram where
  pt := Point
  π := { app := fun _ ↦ leg b
         naturality := fun _ _ _ ↦ Category.id_comp _ |>.trans (Category.comp_id _).symm }

private def movingCone (b : Bool) :=
  pointwiseBifibrantCone (fun _ ↦ ⟨kanIsCofibrant Two, inferInstanceAs (IsFibrant Two)⟩)
    (ordinaryCone b) ⟨kanIsCofibrant Point, inferInstanceAs (IsFibrant Point)⟩

private abbrev K := (SSet.uliftFunctor.{1,0}).obj (nerve I)
private abbrev N := modelBifibrantNerve.{0,1,0} SSet.{0}
private abbrev q (b : Bool) : simplicialLeftCone K ⟶ N := bifibrantConeNerve (movingCone b)

private def vertexRange (b : Bool) : Set (N _⦋0⦌) := Set.range ((q b).app (op ⦋0⦌))

private instance smallConeVertices : Small.{0} ((simplicialLeftCone K) _⦋0⦌) :=
  small_of_surjective (f := fun j : Join (ULift.{0} (Fin 1)) I ↦
    (liftedLeftConeIso.{0,1} I).hom.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm j))) (by
      intro z
      refine ⟨nerveEquiv (((liftedLeftConeIso.{0,1} I).inv.app (op ⦋0⦌) z).down), ?_⟩
      refine Eq.trans (congrArg ((liftedLeftConeIso.{0,1} I).hom.app (op ⦋0⦌)) ?_)
        (Iso.inv_hom_id_app_apply (liftedLeftConeIso.{0,1} I) (op ⦋0⦌) z)
      exact congrArg ULift.up (nerveEquiv.symm_apply_apply _))

private instance smallVertexRange (b : Bool) : Small.{0} (vertexRange b) :=
  small_range ((q b).app (op ⦋0⦌))

private def T : Set (N _⦋0⦌) := vertexRange false ∪ vertexRange true

private instance smallT : Small.{0} T := small_union _ _

private theorem hT (b : Bool) : Set.range ((q b).app (op ⦋0⦌)) ⊆ T := by
  cases b
  · exact Set.subset_union_left
  · exact Set.subset_union_right

private abbrev C := fullSubcategory N (fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ T)

private def corestriction (b : Bool) : simplicialLeftCone K ⟶ (C : SSet.{1}) :=
  Subcomplex.lift (q b) (range_le_fullSubcategory_of_vertices _ _ (fun z ↦ hT b ⟨z, rfl⟩))

private theorem corestriction_ι (b : Bool) : corestriction b ≫ C.ι = q b :=
  Subcomplex.lift_ι _ _

private abbrev liftedCone (b : Bool) := bifibrantSmallFullCone (movingCone b) T (hT b)

private abbrev strictMap (b : Bool) :=
  simplicialLeftConeFunctor.map (discreteIndexNerveMap I) ≫
    (ordinaryStrictCone (liftedCone b)).nerve

private theorem ordinaryComparison (b : Bool) :
    strictMap b = (ordinaryLeftConeNerveIso I).inv ≫
      nerveMap (ordinaryLeftConeExtension (liftedCone b)) ≫
        ordinaryToSimplicialNerve (BifibrantSmallFull T) :=
  ordinaryStrictCone_nerve (liftedCone b)

private theorem comparison (b : Bool) :
    (uliftLeftConeIso (nerve I)).inv ≫ (SSet.uliftFunctor.{1,0}).map (strictMap b) ≫
      (bifibrantSmallFullNerveIso T).hom = corestriction b :=
  bifibrantSmallFullCone_nerve_eq_corestriction (movingCone b) T (hT b) _ (corestriction_ι b)

section Edges

open CartesianMonoidalCategory

variable {D : Type 1} [SmallCategory D] [SimplicialCategory D]

private theorem edgeValue_lifted (F : Join (ULift.{0} (Fin 1)) I ⥤ D) :
    edgeValue ((liftedStrictDiagramNerve.{0,1} F).app (op ⦋1⦌)
      (ULift.up (ComposableArrows.mk₁ (Join.edge (ULift.up (0 : Fin 1)) star)))) =
    F.map (Join.edge (ULift.up (0 : Fin 1)) star) := by
  let f := Join.edge (ULift.up (0 : Fin 1)) star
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

end Edges

private abbrev extension (b : Bool) := ordinaryLeftConeExtension (U.mapCone (movingCone b))

private def movingEdge (b : Bool) :=
  (liftedStrictDiagramNerve.{0,1} (extension b)).app (op ⦋1⦌)
    (ULift.up (ComposableArrows.mk₁ (Join.edge (ULift.up (0 : Fin 1)) star)))

private theorem movingEdge_value (b : Bool) :
    edgeValue (movingEdge b) = U.map ((movingCone b).π.app star) :=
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

/-- The actual corestrictions differ on the edge from the apex to the diagram vertex. -/
private theorem corestriction_ne : corestriction false ≠ corestriction true := by
  intro h
  have he : q false = q true := by rw [← corestriction_ι, ← corestriction_ι, h]
  unfold q bifibrantConeNerve strictConeNerve at he
  have he' : liftedStrictDiagramNerve.{0,1} (extension false) =
      liftedStrictDiagramNerve.{0,1} (extension true) :=
    (cancel_epi (liftedLeftConeIso.{0,1} I).inv).1 he
  apply movingEdge_ne
  unfold movingEdge
  rw [he']

/-- The ordinary-index restrictions of the strict enriched nerves retain the moving leg. -/
private theorem strictMap_ne : strictMap false ≠ strictMap true := by
  intro h
  apply corestriction_ne
  rw [← comparison, ← comparison, h]

end

end HigherToposTheory.Examples.BifibrantSmallFullCones

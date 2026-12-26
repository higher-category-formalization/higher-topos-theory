module

public import HigherToposTheory.Chapter3.EnrichedModel.ChangeBaseLift
public import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomHomotopyLimitRecognition
public import HigherToposTheory.Chapter3.EnrichedModel.LocalizedChunkLimits
public import HigherToposTheory.Chapter1.HomotopyLimitFilteredColimits
public import LeanFormalizations.Quasicategories.FilteredUniverse

import HigherToposTheory.Chapter1.DiagramModelStructures
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomCofibrations
import HigherToposTheory.Chapter3.EnrichedModel.KanEnrichedWeakEquivalence
import HigherToposTheory.Chapter4.InjectiveFibrancyUniverseLift
import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Universe-lift preservation of homotopy limits in Kan–Quillen simplicial categories

For `SSet.uliftFunctor.{v, u} : SSet.{u} ⥤ SSet.{max u v}`, the base-change functor
`ssetChangeBaseLift := changeBaseLift.{u, v} SSet.uliftFunctor.{v, u}` on small simplicial
categories is fully faithful, preserves `u`-small colimits and `u`-small limits, preserves and
reflects Dwyer–Kan weak equivalences, and preserves cofibrations.

For `v = u + 1`, `changeBaseLift_ssetULift_preservesHomotopyLimit` shows that
`ssetChangeBaseLift.{u, u + 1}` preserves all `u`-small homotopy limit cones in `Cat_Δ`
(discharging the `(hlift)` hypothesis of
`IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit` for Kan–Quillen simplicial sets).
The proof checks the comparison map `lim (R ⋙ L) ⟶ lim T` against an injective trivial
cofibration `R ⋙ L ⟶ T` into an injectively fibrant diagram:
- on mapping spaces, `limitHomDiagram_injectivelyFibrant` and `InjectiveLift.fibrant` reduce to
  weak equivalences between injectively fibrant diagrams of simplicial sets;
- essential surjectivity on `π₀` follows by enclosing a given compatible object tuple `z` inside a
  `u`-small subdiagram `Z ⊆ T` closed under the homwise relative deformation retractions
  (`exists_relativeDeformationRetraction_of_anodyne` + `cofibration_hom_of_enrichedCofibration`)
  and finite `π₀`-isomorphism zigzags, shrinking `Z` to `Type u`, and extending along an injective
  trivial cofibration into an injectively fibrant replacement in `Fun(K, Cat_{SSet.{u}})`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open HigherToposTheory.EnrichedModel.FilteredEnrichedColimits
  (castHom mapHom mapHom_rfl mapHom_comp)
open HigherToposTheory.WeakExponentialLimit
open scoped SSet.modelCategoryQuillen

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe u v

attribute [local instance] enrichedCategory kanQuillenModelCategory isMonoidal_weakEquivalences_kan
  preservesColimits_tensorLeft_sset preservesColimits_tensorRight_sset

set_option backward.isDefEq.respectTransparency false

/-! ### Basic properties of `changeBaseLift SSet.uliftFunctor` -/

section BasicProperties

/-- `SSet.uliftFunctor.{v, u}` preserves all `u`-small colimits. -/
theorem preservesColimits_ssetULift :
    PreservesColimitsOfSize.{u, u} SSet.uliftFunctor.{v, u} := by
  unfold SSet.uliftFunctor SimplicialObject.whiskering
  infer_instance

/-- `SSet.uliftFunctor.{v, u}` preserves all `u`-small limits. -/
theorem preservesLimits_ssetULift :
    PreservesLimitsOfSize.{u, u} SSet.uliftFunctor.{v, u} := by
  unfold SSet.uliftFunctor SimplicialObject.whiskering
  infer_instance

/-- The universe-lifting base-change functor on small simplicial categories. -/
abbrev ssetChangeBaseLift :
    EnrichedCat.{u, u + 1, u} SSet.{u} ⥤
      EnrichedCat.{max u v, max u v + 1, max u v} SSet.{max u v} :=
  changeBaseLift.{u, v} SSet.uliftFunctor.{v, u}

/-- `ssetChangeBaseLift` is fully faithful. -/
def fullyFaithful_ssetChangeBaseLift : (ssetChangeBaseLift.{u, v}).FullyFaithful where
  preimage {C D} F :=
    let ff := fullyFaithfulSSetULift.{u, v}
    let fmap (x y : C) : (SSet.uliftFunctor.{v, u}).obj (x ⟶[SSet.{u}] y) ⟶
        (SSet.uliftFunctor.{v, u}).obj ((F.obj (ULift.up x)).down ⟶[SSet.{u}] (F.obj (ULift.up y)).down) :=
      F.map (ULift.up x) (ULift.up y)
    { obj := fun x ↦ (F.obj (ULift.up x)).down
      map := fun x y ↦ ff.preimage (fmap x y)
      map_id := fun x ↦ by
        apply ff.map_injective
        rw [Functor.map_comp, ff.map_preimage]
        have hm := F.map_id (ULift.up x)
        change (Functor.LaxMonoidal.ε SSet.uliftFunctor.{v, u} ≫
            (SSet.uliftFunctor.{v, u}).map (eId SSet.{u} x)) ≫ fmap x x =
          Functor.LaxMonoidal.ε SSet.uliftFunctor.{v, u} ≫
            (SSet.uliftFunctor.{v, u}).map (eId SSet.{u} (F.obj (ULift.up x)).down) at hm
        rw [Category.assoc] at hm
        exact (cancel_epi (Functor.LaxMonoidal.ε SSet.uliftFunctor.{v, u})).1 hm
      map_comp := fun x y z ↦ by
        apply ff.map_injective
        rw [Functor.map_comp, ff.map_preimage, Functor.map_comp]
        have hm := F.map_comp (ULift.up x) (ULift.up y) (ULift.up z)
        change (Functor.LaxMonoidal.μ SSet.uliftFunctor.{v, u} _ _ ≫
            (SSet.uliftFunctor.{v, u}).map (eComp SSet.{u} x y z)) ≫ fmap x z =
          (fmap x y ⊗ₘ fmap y z) ≫
            Functor.LaxMonoidal.μ SSet.uliftFunctor.{v, u} _ _ ≫
            (SSet.uliftFunctor.{v, u}).map (eComp SSet.{u} _ _ _) at hm
        rw [Category.assoc, ← ff.map_preimage (fmap x y), ← ff.map_preimage (fmap y z),
          Functor.LaxMonoidal.μ_natural_assoc] at hm
        exact (cancel_epi (Functor.LaxMonoidal.μ SSet.uliftFunctor.{v, u} _ _)).1 hm }
  map_preimage {C D} F := by
    refine EnrichedFunctor.ext SSet.{max u v} (fun ⟨_⟩ ↦ rfl) fun ⟨x⟩ ⟨y⟩ ↦ ?_
    have h := fullyFaithfulSSetULift.{u, v}.map_preimage
      (show (SSet.uliftFunctor.{v, u}).obj (x ⟶[SSet.{u}] y) ⟶
        (SSet.uliftFunctor.{v, u}).obj ((F.obj (ULift.up x)).down ⟶[SSet.{u}] (F.obj (ULift.up y)).down) from
        F.map (ULift.up x) (ULift.up y))
    exact (Category.comp_id _).trans h
  preimage_map {C D} F := by
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
    exact (Category.comp_id _).trans (fullyFaithfulSSetULift.{u, v}.preimage_map (F.map x y))

/-- `π₀` of a universe-lifted simplicial set is canonically equivalent to `π₀` of the original. -/
private def pi0ULiftEquiv (X : SSet.{u}) :
    π₀ ((SSet.uliftFunctor.{v, u}).obj X) ≃ π₀ X where
  toFun := π₀.lift (fun x ↦ π₀.mk x.down) fun a b e ↦
    π₀.sound (Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq))
  invFun := π₀.lift (fun x ↦ π₀.mk (X := (SSet.uliftFunctor.{v, u}).obj X) (ULift.up x)) fun a b e ↦
    π₀.sound (Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq))
  left_inv c := by induction c using π₀.rec with | mk x => rfl
  right_inv c := by induction c using π₀.rec with | mk x => rfl

@[simp]
private theorem pi0ULiftEquiv_mk (X : SSet.{u}) (x : X.obj (op (SimplexCategory.mk 0))) :
    pi0ULiftEquiv.{u, v} X (π₀.mk (X := (SSet.uliftFunctor.{v, u}).obj X) (ULift.up x)) =
      π₀.mk x := rfl

@[simp]
private theorem pi0ULiftEquiv_symm_mk (X : SSet.{u}) (x : X.obj (op (SimplexCategory.mk 0))) :
    (pi0ULiftEquiv.{u, v} X).symm (π₀.mk x) =
      π₀.mk (X := (SSet.uliftFunctor.{v, u}).obj X) (ULift.up x) := rfl

private theorem μ_ssetULift_app (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (a : X.obj d) (b : Y.obj d) :
    (Functor.LaxMonoidal.μ SSet.uliftFunctor.{v, u} X Y).app d
        ((ULift.up.{v} a, ULift.up.{v} b) : ((SSet.uliftFunctor.{v, u}).obj X ⊗
          (SSet.uliftFunctor.{v, u}).obj Y).obj d) =
      ULift.up.{v} (a, b) := by
  have h1 := congrArg (fun φ : ((SSet.uliftFunctor.{v, u}).obj X ⊗
      (SSet.uliftFunctor.{v, u}).obj Y).obj d ⟶ ((SSet.uliftFunctor.{v, u}).obj X).obj d ↦
      φ (ULift.up.{v} a, ULift.up.{v} b))
    (NatTrans.congr_app (Functor.Monoidal.μ_fst SSet.uliftFunctor.{v, u} X Y) d)
  have h2 := congrArg (fun φ : ((SSet.uliftFunctor.{v, u}).obj X ⊗
      (SSet.uliftFunctor.{v, u}).obj Y).obj d ⟶ ((SSet.uliftFunctor.{v, u}).obj Y).obj d ↦
      φ (ULift.up.{v} a, ULift.up.{v} b))
    (NatTrans.congr_app (Functor.Monoidal.μ_snd SSet.uliftFunctor.{v, u} X Y) d)
  apply ULift.ext
  apply Prod.ext
  · exact congrArg ULift.down h1
  · exact congrArg ULift.down h2

/-- The component category of `ssetChangeBaseLift.obj C` is equivalent to `ComponentCategory C`. -/
private def componentEquivULift (C : EnrichedCat.{u, u + 1, u} SSet.{u}) :
    ComponentCategory.{u} C ≌ ComponentCategory.{max u v} ((ssetChangeBaseLift.{u, v}).obj C) where
  functor :=
    { obj := fun x ↦ SimplicialComponents.of (C := (ssetChangeBaseLift.{u, v}).obj C)
        (ULift.up (show (C : Type u) from x))
      map := fun {x y} f ↦ (pi0ULiftEquiv.{u, v} ((show (C : Type u) from x) ⟶[SSet.{u}] y)).symm f
      map_id := fun x ↦ by
        let x' : C := x
        let ux : (ssetChangeBaseLift.{u, v}).obj C := ULift.up x'
        have h1 : 𝟙 (SimplicialComponents.of x') = homMk ((eId SSet.{u} x').app _ PUnit.unit) :=
          (homMk_id x').symm
        have h2 : 𝟙 (SimplicialComponents.of ux) = homMk ((eId SSet.{max u v} ux).app _ PUnit.unit) :=
          (homMk_id ux).symm
        change (pi0ULiftEquiv.{u, v} _).symm (𝟙 (SimplicialComponents.of x')) =
          𝟙 (SimplicialComponents.of ux)
        rw [h1, h2]
        rfl
      map_comp := fun {x y z} f g ↦ by
        let x' : C := x; let y' : C := y; let z' : C := z
        let ux : (ssetChangeBaseLift.{u, v}).obj C := ULift.up x'
        let uy : (ssetChangeBaseLift.{u, v}).obj C := ULift.up y'
        let uz : (ssetChangeBaseLift.{u, v}).obj C := ULift.up z'
        obtain ⟨a, ha⟩ := homMk_surjective x' y' f
        obtain ⟨b, hb⟩ := homMk_surjective y' z' g
        change (pi0ULiftEquiv.{u, v} _).symm (f ≫ g) =
          (show SimplicialComponents.of ux ⟶ SimplicialComponents.of uy from
            (pi0ULiftEquiv.{u, v} _).symm f) ≫
          (show SimplicialComponents.of uy ⟶ SimplicialComponents.of uz from
            (pi0ULiftEquiv.{u, v} _).symm g)
        rw [← ha, ← hb, homMk_comp]
        refine Eq.trans ?_ (homMk_comp (C := (ssetChangeBaseLift.{u, v}).obj C)
          (x := ux) (y := uy) (z := uz) (ULift.up a) (ULift.up b)).symm
        apply congrArg (π₀.mk (X := ux ⟶[SSet.{max u v}] uz))
        change ULift.up (((eComp SSet.{u} x' y' z').app _) (a, b)) =
          ((SSet.uliftFunctor.{v, u}).map (eComp SSet.{u} x' y' z')).app _
            ((Functor.LaxMonoidal.μ SSet.uliftFunctor.{v, u} _ _).app _ (ULift.up a, ULift.up b))
        rw [μ_ssetULift_app]
        rfl }
  inverse :=
    { obj := fun x ↦ SimplicialComponents.of (show ((ssetChangeBaseLift.{u, v}).obj C : Type (max u v)) from x).down
      map := fun {x y} f ↦ pi0ULiftEquiv.{u, v} _ f
      map_id := fun x ↦ by
        let x' : (ssetChangeBaseLift.{u, v}).obj C := x
        have h1 : 𝟙 (SimplicialComponents.of x') = homMk ((eId SSet.{max u v} x').app _ PUnit.unit) :=
          (homMk_id x').symm
        have h2 : 𝟙 (SimplicialComponents.of x'.down) = homMk ((eId SSet.{u} x'.down).app _ PUnit.unit) :=
          (homMk_id x'.down).symm
        change pi0ULiftEquiv.{u, v} _ (𝟙 (SimplicialComponents.of x')) = 𝟙 (SimplicialComponents.of x'.down)
        rw [h1, h2]
        rfl
      map_comp := fun {x y z} f g ↦ by
        let x' : (ssetChangeBaseLift.{u, v}).obj C := x
        let y' : (ssetChangeBaseLift.{u, v}).obj C := y
        let z' : (ssetChangeBaseLift.{u, v}).obj C := z
        obtain ⟨a, ha⟩ := homMk_surjective x' y' f
        obtain ⟨b, hb⟩ := homMk_surjective y' z' g
        change pi0ULiftEquiv.{u, v} _ (f ≫ g) =
          (show SimplicialComponents.of x'.down ⟶ SimplicialComponents.of y'.down from
            pi0ULiftEquiv.{u, v} _ f) ≫
          (show SimplicialComponents.of y'.down ⟶ SimplicialComponents.of z'.down from
            pi0ULiftEquiv.{u, v} _ g)
        rw [← ha, ← hb, homMk_comp]
        refine Eq.trans ?_ (homMk_comp (C := C) a.down b.down).symm
        apply congrArg (π₀.mk (X := x'.down ⟶[SSet.{u}] z'.down))
        change (((SSet.uliftFunctor.{v, u}).map (eComp SSet.{u} x'.down y'.down z'.down)).app _
            ((Functor.LaxMonoidal.μ SSet.uliftFunctor.{v, u} _ _).app _ (a, b))).down =
          ((eComp SSet.{u} x'.down y'.down z'.down).app _) (a.down, b.down)
        rcases a with ⟨a⟩; rcases b with ⟨b⟩
        rw [μ_ssetULift_app]
        rfl }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {x y} f ↦ by
    dsimp only [Iso.refl_hom, Functor.id_map, Functor.comp_map]
    rw [Category.comp_id, Category.id_comp]
    exact ((pi0ULiftEquiv.{u, v} _).apply_symm_apply f).symm)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {x y} f ↦ by
    dsimp only [Iso.refl_hom, Functor.id_map, Functor.comp_map]
    rw [Category.comp_id, Category.id_comp]
    exact (pi0ULiftEquiv.{u, v} _).symm_apply_apply f)
  functor_unitIso_comp := fun x ↦ by
    let x' : C := x
    let ux : (ssetChangeBaseLift.{u, v}).obj C := ULift.up x'
    change (pi0ULiftEquiv.{u, v} _).symm (𝟙 (SimplicialComponents.of x')) ≫
        𝟙 (SimplicialComponents.of ux) = 𝟙 (SimplicialComponents.of ux)
    rw [Category.comp_id, ← homMk_id x', ← homMk_id ux]
    rfl

private theorem componentEquivULift_naturality {C D : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (F : C ⟶ D) :
    componentFunctor F ⋙ (componentEquivULift.{u, v} D).functor =
      (componentEquivULift.{u, v} C).functor ⋙
        componentFunctor ((ssetChangeBaseLift.{u, v}).map F) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ ?_
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  obtain ⟨a, rfl⟩ := homMk_surjective (show (C : Type u) from x) y f
  rfl

/-- `ssetChangeBaseLift` preserves and reflects Dwyer–Kan weak equivalences. -/
theorem enrichedWeakEquivalences_ssetChangeBaseLift_iff
    {C D : EnrichedCat.{u, u + 1, u} SSet.{u}} (F : C ⟶ D) :
    enrichedWeakEquivalences SSet.{max u v} ((ssetChangeBaseLift.{u, v}).map F) ↔
      enrichedWeakEquivalences SSet.{u} F := by
  rw [enrichedWeakEquivalences_kan, enrichedWeakEquivalences_kan]
  refine and_congr ?_ ?_
  · constructor
    · intro h x y
      exact (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u, v} (F.map x y)).1
        (h (ULift.up x) (ULift.up y))
    · intro h ⟨x⟩ ⟨y⟩
      exact (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u, v} (F.map x y)).2 (h x y)
  · constructor
    · intro h
      refine ⟨fun y ↦ ?_⟩
      obtain ⟨⟨x⟩, ⟨e⟩⟩ := h.mem_essImage ((componentEquivULift.{u, v} D).functor.obj y)
      refine ⟨SimplicialComponents.of x, ⟨?_⟩⟩
      have he : (componentEquivULift.{u, v} D).functor.obj
          ((componentFunctor F).obj (SimplicialComponents.of x)) ≅
          (componentEquivULift.{u, v} D).functor.obj y := e
      exact (componentEquivULift.{u, v} D).fullyFaithfulFunctor.preimageIso he
    · intro h
      refine ⟨fun ⟨y⟩ ↦ ?_⟩
      obtain ⟨x, ⟨e⟩⟩ := h.mem_essImage (SimplicialComponents.of y)
      exact ⟨SimplicialComponents.of (ULift.up (show (C : Type u) from x)),
        ⟨(componentEquivULift.{u, v} D).functor.mapIso e⟩⟩

private theorem monoidal_μ_map_leftUnitor_hom_η
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] :
    Functor.LaxMonoidal.μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom ≫ Functor.OplaxMonoidal.η F =
      (Functor.OplaxMonoidal.η F ⊗ₘ Functor.OplaxMonoidal.η F) ≫ (λ_ (𝟙_ D)).hom := by
  have h1 : (Functor.LaxMonoidal.ε F ▷ F.obj (𝟙_ C)) ≫
      Functor.LaxMonoidal.μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom =
      (λ_ (F.obj (𝟙_ C))).hom := (Functor.LaxMonoidal.left_unitality F (𝟙_ C)).symm
  have h2 : Functor.LaxMonoidal.μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom =
      (Functor.OplaxMonoidal.η F ▷ F.obj (𝟙_ C)) ≫ (λ_ (F.obj (𝟙_ C))).hom := by
    rw [← h1, ← Category.assoc, ← Category.assoc, ← comp_whiskerRight, Functor.Monoidal.η_ε,
      id_whiskerRight, Category.id_comp]
  rw [← Category.assoc, h2, Category.assoc, ← leftUnitor_naturality, ← Category.assoc,
    ← tensorHom_def]

/-- `ssetChangeBaseLift` maps `addObject` to an arrow isomorphic to `addObject` in the larger
universe. -/
private def ssetChangeBaseLift_addObject_arrowIso :
    CategoryTheory.Arrow.mk ((ssetChangeBaseLift.{u, v}).map (addObject SSet.{u})) ≅
      CategoryTheory.Arrow.mk (addObject SSet.{max u v}) := by
  let eL : (ssetChangeBaseLift.{u, v}).obj (empty SSet.{u}) ≅ empty SSet.{max u v} :=
    let g : (ssetChangeBaseLift.{u, v}).obj (empty SSet.{u}) ⟶ empty SSet.{max u v} :=
      { obj := fun x ↦ PEmpty.elim x.down
        map := fun x ↦ PEmpty.elim x.down
        map_id := fun x ↦ PEmpty.elim x.down
        map_comp := fun x ↦ PEmpty.elim x.down }
    have : IsIso g := isIso_of_bijective_of_hom_isIso g
      ⟨fun x ↦ PEmpty.elim x.down, fun y ↦ PEmpty.elim y⟩
      (fun x ↦ PEmpty.elim x.down)
    asIso g
  let eR : (ssetChangeBaseLift.{u, v}).obj (point SSet.{u}) ≅ point SSet.{max u v} :=
    let g : (ssetChangeBaseLift.{u, v}).obj (point SSet.{u}) ⟶ point SSet.{max u v} :=
      { obj := fun _ ↦ PUnit.unit
        map := fun _ _ ↦ Functor.OplaxMonoidal.η SSet.uliftFunctor.{v, u}
        map_id := fun _ ↦ by
          change (Functor.LaxMonoidal.ε SSet.uliftFunctor.{v, u} ≫
              (SSet.uliftFunctor.{v, u}).map (𝟙 (𝟙_ SSet.{u}))) ≫
              Functor.OplaxMonoidal.η SSet.uliftFunctor.{v, u} = 𝟙 _
          rw [(SSet.uliftFunctor.{v, u}).map_id, Category.comp_id, Functor.Monoidal.ε_η]
        map_comp := fun _ _ _ ↦ by
          change (Functor.LaxMonoidal.μ SSet.uliftFunctor.{v, u} (𝟙_ SSet.{u}) (𝟙_ SSet.{u}) ≫
              (SSet.uliftFunctor.{v, u}).map (λ_ (𝟙_ SSet.{u})).hom) ≫
              Functor.OplaxMonoidal.η SSet.uliftFunctor.{v, u} =
            (Functor.OplaxMonoidal.η SSet.uliftFunctor.{v, u} ⊗ₘ
              Functor.OplaxMonoidal.η SSet.uliftFunctor.{v, u}) ≫ (λ_ (𝟙_ SSet.{max u v})).hom
          rw [Category.assoc, monoidal_μ_map_leftUnitor_hom_η] }
    have : IsIso g := isIso_of_bijective_of_hom_isIso g
      ⟨fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ _ ↦ rfl, fun ⟨⟩ ↦ ⟨⟨⟨⟩⟩, rfl⟩⟩ (fun _ _ ↦ inferInstance)
    asIso g
  exact Arrow.isoMk eL eR (EnrichedFunctor.ext _
    (fun (x : (ssetChangeBaseLift.{u, v}).obj (empty SSet.{u})) ↦ PEmpty.elim x.down)
    (fun (x : (ssetChangeBaseLift.{u, v}).obj (empty SSet.{u})) ↦ PEmpty.elim x.down))

/-- `ssetChangeBaseLift` maps `walkingArrowMap f` to an arrow isomorphic to
`walkingArrowMap (SSet.uliftFunctor.map f)`. -/
private def ssetChangeBaseLift_walkingArrowMap_arrowIso {X Y : SSet.{u}} (f : X ⟶ Y) :
    CategoryTheory.Arrow.mk ((ssetChangeBaseLift.{u, v}).map (walkingArrowMap f)) ≅
      CategoryTheory.Arrow.mk (walkingArrowMap ((SSet.uliftFunctor.{v, u}).map f)) := by
  have : PreservesColimitsOfSize.{u, u} SSet.uliftFunctor.{v, u} := preservesColimits_ssetULift
  have : PreservesColimitsOfSize.{0, 0} SSet.uliftFunctor.{v, u} :=
    preservesSmallestColimits_of_preservesColimits SSet.uliftFunctor.{v, u}
  have hInit : IsInitial ((SSet.uliftFunctor.{v, u}).obj (⊥_ SSet.{u})) :=
    initialIsInitial.isInitialObj SSet.uliftFunctor.{v, u} _
  let mapObj {K : SSet.{u}} :
      WalkingArrow.Obj.{u} K → WalkingArrow.Obj.{max u v} ((SSet.uliftFunctor.{v, u}).obj K)
    | .source => .source
    | .target => .target
  let invObj {K : SSet.{u}} :
      WalkingArrow.Obj.{max u v} ((SSet.uliftFunctor.{v, u}).obj K) → WalkingArrow.Obj.{u} K
    | .source => .source
    | .target => .target
  let mkIso (K : SSet.{u}) :
      (ssetChangeBaseLift.{u, v}).obj (walkingArrow K) ≅
        walkingArrow ((SSet.uliftFunctor.{v, u}).obj K) :=
    let g : (ssetChangeBaseLift.{u, v}).obj (walkingArrow K) ⟶
        walkingArrow ((SSet.uliftFunctor.{v, u}).obj K) :=
      { obj := fun x ↦ mapObj x.down
        map := fun ⟨a⟩ ⟨b⟩ ↦ match a, b with
          | .source, .source => Functor.OplaxMonoidal.η SSet.uliftFunctor.{v, u}
          | .source, .target => 𝟙 _
          | .target, .source => hInit.to _
          | .target, .target => Functor.OplaxMonoidal.η SSet.uliftFunctor.{v, u}
        map_id := fun ⟨a⟩ ↦ by
          cases a <;>
          · change (Functor.LaxMonoidal.ε SSet.uliftFunctor.{v, u} ≫
                (SSet.uliftFunctor.{v, u}).map (𝟙 (𝟙_ SSet.{u}))) ≫
                Functor.OplaxMonoidal.η SSet.uliftFunctor.{v, u} = 𝟙 _
            rw [(SSet.uliftFunctor.{v, u}).map_id, Category.comp_id, Functor.Monoidal.ε_η]
        map_comp := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ ↦ by
          cases a <;> cases b <;> cases c
          · -- source, source, source
            change (Functor.LaxMonoidal.μ _ _ _ ≫ (SSet.uliftFunctor.{v, u}).map (λ_ _).hom) ≫
                Functor.OplaxMonoidal.η _ = (Functor.OplaxMonoidal.η _ ⊗ₘ Functor.OplaxMonoidal.η _) ≫
                (λ_ _).hom
            rw [Category.assoc, monoidal_μ_map_leftUnitor_hom_η]
          · -- source, source, target
            change (Functor.LaxMonoidal.μ _ (𝟙_ SSet.{u}) K ≫
                (SSet.uliftFunctor.{v, u}).map (λ_ K).hom) ≫ 𝟙 _ =
              (Functor.OplaxMonoidal.η _ ⊗ₘ 𝟙 _) ≫ (λ_ ((SSet.uliftFunctor.{v, u}).obj K)).hom
            have h1 := (Functor.LaxMonoidal.left_unitality SSet.uliftFunctor.{v, u} K).symm
            rw [Category.comp_id, tensorHom_id, ← h1, ← Category.assoc, ← Category.assoc,
              ← comp_whiskerRight, Functor.Monoidal.η_ε, id_whiskerRight, Category.id_comp]
          · -- source, target, source
            exact (hInit.isInitialObj (tensorLeft _) _).hom_ext _ _
          · -- source, target, target
            change (Functor.LaxMonoidal.μ _ K (𝟙_ SSet.{u}) ≫
                (SSet.uliftFunctor.{v, u}).map (ρ_ K).hom) ≫ 𝟙 _ =
              (𝟙 _ ⊗ₘ Functor.OplaxMonoidal.η _) ≫ (ρ_ ((SSet.uliftFunctor.{v, u}).obj K)).hom
            have h1 := (Functor.LaxMonoidal.right_unitality SSet.uliftFunctor.{v, u} K).symm
            rw [Category.comp_id, id_tensorHom, ← h1, ← Category.assoc, ← Category.assoc,
              ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.η_ε,
              MonoidalCategory.whiskerLeft_id, Category.id_comp]
          · -- target, source, source
            exact (hInit.isInitialObj (tensorRight _) _).hom_ext _ _
          · -- target, source, target
            exact (hInit.isInitialObj (tensorRight _) _).hom_ext _ _
          · -- target, target, source
            exact (hInit.isInitialObj (tensorLeft _) _).hom_ext _ _
          · -- target, target, target
            change (Functor.LaxMonoidal.μ _ _ _ ≫ (SSet.uliftFunctor.{v, u}).map (λ_ _).hom) ≫
                Functor.OplaxMonoidal.η _ = (Functor.OplaxMonoidal.η _ ⊗ₘ Functor.OplaxMonoidal.η _) ≫
                (λ_ _).hom
            rw [Category.assoc, monoidal_μ_map_leftUnitor_hom_η] }
    have : IsIso g := isIso_of_bijective_of_hom_isIso g
      ⟨fun ⟨a⟩ ⟨b⟩ h ↦ by cases a <;> cases b <;> simp [g, mapObj] at h ⊢,
       fun a ↦ ⟨ULift.up (invObj a), by cases a <;> rfl⟩⟩ fun ⟨a⟩ ⟨b⟩ ↦ by
        cases a <;> cases b
        · change IsIso (Functor.OplaxMonoidal.η SSet.uliftFunctor.{v, u}); infer_instance
        · change IsIso (𝟙 _); infer_instance
        · change IsIso (hInit.to (⊥_ SSet.{max u v}))
          have heq : hInit.to (⊥_ SSet.{max u v}) = (hInit.uniqueUpToIso initialIsInitial).hom :=
            hInit.hom_ext _ _
          rw [heq]; infer_instance
        · change IsIso (Functor.OplaxMonoidal.η SSet.uliftFunctor.{v, u}); infer_instance
    asIso g
  refine Arrow.isoMk (mkIso X) (mkIso Y) (EnrichedFunctor.ext _
    (fun ⟨a⟩ ↦ by cases a <;> rfl) fun ⟨a⟩ ⟨b⟩ ↦ ?_)
  cases a <;> cases b
  · change ((SSet.uliftFunctor.{v, u}).map (𝟙 _) ≫ Functor.OplaxMonoidal.η _) ≫ 𝟙 _ =
      Functor.OplaxMonoidal.η _ ≫ 𝟙 _
    simp
  · change ((SSet.uliftFunctor.{v, u}).map f ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ (SSet.uliftFunctor.{v, u}).map f
    simp
  · exact hInit.hom_ext _ _
  · change ((SSet.uliftFunctor.{v, u}).map (𝟙 _) ≫ Functor.OplaxMonoidal.η _) ≫ 𝟙 _ =
      Functor.OplaxMonoidal.η _ ≫ 𝟙 _
    simp

private theorem ofHoms_ulift_boundary_eq_I :
    ofHoms (fun n : ULift.{u} ℕ ↦ (boundary.{u} n.down).ι) = SSet.modelCategoryQuillen.I.{u} := by
  ext X Y f
  constructor
  · rintro ⟨n⟩; exact ⟨n.down⟩
  · rintro ⟨n⟩; exact ⟨ULift.up n⟩

/-- `ssetChangeBaseLift` preserves cofibrations in the Kan–Quillen enriched model structure. -/
theorem cofibrations_ssetChangeBaseLift {C D : EnrichedCat.{u, u + 1, u} SSet.{u}}
    {F : C ⟶ D} (hF : enrichedCofibrations SSet.{u} F) :
    enrichedCofibrations SSet.{max u v} ((ssetChangeBaseLift.{u, v}).map F) := by
  have : PreservesColimitsOfSize.{u, u} SSet.uliftFunctor.{v, u} := preservesColimits_ssetULift
  have : PreservesColimitsOfSize.{u, u} (ssetChangeBaseLift.{u, v}) :=
    preservesColimitsOfSize_changeBaseLift SSet.uliftFunctor.{v, u}
  have : PreservesColimitsOfSize.{0, 0} (ssetChangeBaseLift.{u, v}) :=
    preservesSmallestColimits_of_preservesColimits (ssetChangeBaseLift.{u, v})
  have : HasColimitsOfSize.{u, u} (EnrichedCat.{u, u + 1, u} SSet.{u}) :=
    isExcellentModelCategory_kan.{u}.hasColimitsOfSize_enrichedCat
  have : HasColimitsOfSize.{max u v, max u v}
      (EnrichedCat.{max u v, max u v + 1, max u v} SSet.{max u v}) :=
    isExcellentModelCategory_kan.{max u v}.hasColimitsOfSize_enrichedCat
  let := isExcellentModelCategory_kan.{max u v}.enrichedModel
  have hC' : cofibrations (EnrichedCat.{max u v, max u v + 1, max u v} SSet.{max u v}) =
      enrichedCofibrations SSet.{max u v} :=
    isExcellentModelCategory_kan.{max u v}.enrichedModel_cofibrations
  have hllp : enrichedCofibrations SSet.{max u v} =
      JoyalBergner.bergnerGenerators.{max u v}.rlp.llp :=
    enrichedCofibrations_kan
  -- Pulling back `enrichedCofibrations SSet.{max u v}` along `ssetChangeBaseLift` is weakly
  -- saturated in universe `u`, since `ssetChangeBaseLift` preserves all `u`-small colimits.
  let P : MorphismProperty (EnrichedCat.{u, u + 1, u} SSet.{u}) :=
    (enrichedCofibrations SSet.{max u v}).inverseImage (ssetChangeBaseLift.{u, v})
  have hP_retract : P.IsStableUnderRetracts := by
    have : (enrichedCofibrations SSet.{max u v}).IsStableUnderRetracts := by rw [hllp]; infer_instance
    constructor
    intro X₁ X₂ Y₁ Y₂ f g r hg
    exact (enrichedCofibrations SSet.{max u v}).of_retract
      (r.map (ssetChangeBaseLift.{u, v})) hg
  have hP_push : P.IsStableUnderCobaseChange := by
    have : (enrichedCofibrations SSet.{max u v}).IsStableUnderCobaseChange := by rw [hllp]; infer_instance
    constructor
    intro A B C' D' f g f' g' sq hf
    exact (enrichedCofibrations SSet.{max u v}).of_isPushout (sq.map (ssetChangeBaseLift.{u, v})) hf
  have hP_trans : P.IsStableUnderTransfiniteComposition.{u} := by
    have hsat : (enrichedCofibrations SSet.{max u v}).IsStableUnderTransfiniteComposition.{u} := by
      rw [hllp]; infer_instance
    constructor
    intro J _ _ _ _
    constructor
    rintro X Y f ⟨t⟩
    have : PreservesWellOrderContinuousOfShape J (ssetChangeBaseLift.{u, v}) := ⟨fun j hj ↦ by
      let : Nonempty (Set.Iio j) := ⟨⟨⊥, hj.bot_lt⟩⟩
      infer_instance⟩
    exact (hsat.isStableUnderTransfiniteCompositionOfShape J).le _
      ⟨{ toTransfiniteCompositionOfShape := t.toTransfiniteCompositionOfShape.map (ssetChangeBaseLift.{u, v})
         map_mem := fun j hj ↦ t.map_mem j hj }⟩
  have : IsWeaklySaturated.{u} P :=
    (isWeaklySaturated_iff_of_hasCoproducts P).2 ⟨hP_push, hP_trans, hP_retract⟩
  -- Every generator of `enrichedCofibrations SSet.{u}` lies in `P`.
  have : IsLocallyPresentable.{u} SSet.{u} := isExcellentModelCategory_kan.{u}.isLocallyPresentable
  have hI : weakSaturation.{u} (ofHoms (fun n : ULift.{u} ℕ ↦ (boundary.{u} n.down).ι)) =
      cofibrations SSet.{u} := by
    rw [ofHoms_ulift_boundary_eq_I]
    exact KanModelStructure.combinatorial.2.2.2.1.symm
  have hgen : weakSaturation.{u}
      (sourceCofibrationGenerators (fun n : ULift.{u} ℕ ↦ (boundary.{u} n.down).ι)) =
      enrichedCofibrations SSet.{u} :=
    weakSaturation_eq_enrichedCofibrations (fun n : ULift.{u} ℕ ↦ (boundary.{u} n.down).ι) hI
  rw [← hgen] at hF
  refine weakSaturation_le (W := P) ?_ F hF
  have : (enrichedCofibrations SSet.{max u v}).RespectsIso := by rw [hllp]; infer_instance
  rintro A B g ⟨k⟩
  cases k with
  | none =>
    change enrichedCofibrations SSet.{max u v} ((ssetChangeBaseLift.{u, v}).map (addObject SSet.{u}))
    rw [((enrichedCofibrations SSet.{max u v}).arrow_mk_iso_iff
      ssetChangeBaseLift_addObject_arrowIso.{u, v})]
    exact fun _ _ p hp ↦ hp _ .object
  | some n =>
    change enrichedCofibrations SSet.{max u v}
      ((ssetChangeBaseLift.{u, v}).map (walkingArrowMap (boundary.{u} n.down).ι))
    rw [((enrichedCofibrations SSet.{max u v}).arrow_mk_iso_iff
      (ssetChangeBaseLift_walkingArrowMap_arrowIso.{u, v} (boundary.{u} n.down).ι))]
    have hmono : Mono ((SSet.uliftFunctor.{v, u}).map (boundary.{u} n.down).ι) := by
      have : PreservesLimitsOfSize.{u, u} SSet.uliftFunctor.{v, u} := preservesLimits_ssetULift
      have : PreservesLimitsOfSize.{0, 0} SSet.uliftFunctor.{v, u} :=
        preservesSmallestLimits_of_preservesLimits SSet.uliftFunctor.{v, u}
      infer_instance
    have hcof : Cofibration ((SSet.uliftFunctor.{v, u}).map (boundary.{u} n.down).ι) :=
      (SSet.modelCategoryQuillen.cofibration_iff _).2 hmono
    exact fun _ _ p hp ↦ hp _ (.hom _ hcof)

private theorem uliftFunctor_map_castHom {C : EnrichedCat.{u, u + 1, u} SSet.{u}}
    {a a' b b' : C} (ha : a = a') (hb : b = b') :
    (SSet.uliftFunctor.{v, u}).map (castHom ha hb) =
      castHom (C := (ssetChangeBaseLift.{u, v}).obj C)
        (congrArg ULift.up ha) (congrArg ULift.up hb) := by
  subst ha; subst hb
  exact (SSet.uliftFunctor.{v, u}).map_id _

/-- `ssetChangeBaseLift` preserves `u`-small strict enriched limits (`limitEnriched`), reindexed
to `AsSmall.{v} K`. -/
def ssetChangeBaseLift_limitEnrichedIso {K : Type u} [SmallCategory K]
    (D : K ⥤ EnrichedCat.{u, u + 1, u} SSet.{u}) :
    (ssetChangeBaseLift.{u, v}).obj (limitEnriched D) ≅
      limitEnriched (AsSmall.down.{u, u, v} (C := K) ⋙ D ⋙ ssetChangeBaseLift.{u, v}) := by
  have : PreservesLimitsOfSize.{u, u} SSet.uliftFunctor.{v, u} := preservesLimits_ssetULift
  let eK : AsSmall.{v} K ≌ K := AsSmall.equiv.{u, u, v}.symm
  let D' := AsSmall.down.{u, u, v} (C := K) ⋙ D ⋙ ssetChangeBaseLift.{u, v}
  let liftCone : Cone D' :=
    ((ssetChangeBaseLift.{u, v}).mapCone (limitEnrichedCone D)).whisker (AsSmall.down.{u, u, v} (C := K))
  let φ : (ssetChangeBaseLift.{u, v}).obj (limitEnriched D) ⟶ limitEnriched D' :=
    limitEnrichedLift D' liftCone
  have hbij : Function.Bijective φ.obj := by
    refine ⟨fun ⟨x⟩ ⟨y⟩ h ↦ ?_, fun z ↦ ?_⟩
    · apply congrArg ULift.up
      apply LimitObjects.ext
      funext k
      exact congrArg ULift.down
        (congrArg (fun w : LimitObjects D' ↦ w.val ((AsSmall.up.{u, u, v} (C := K)).obj k)) h)
    · refine ⟨ULift.up ⟨fun k ↦ (z.val ((AsSmall.up.{u, u, v} (C := K)).obj k)).down,
        fun {j k} f ↦ congrArg ULift.down (z.property ((AsSmall.up.{u, u, v} (C := K)).map f))⟩, ?_⟩
      apply LimitObjects.ext
      funext ⟨k⟩
      rfl
  have hmap : ∀ (x y : (ssetChangeBaseLift.{u, v}).obj (limitEnriched D)), IsIso (φ.map x y) := by
    intro ⟨x⟩ ⟨y⟩
    let isoDiag : AsSmall.down.{u, u, v} (C := K) ⋙ limitHomDiagram D x y ⋙ SSet.uliftFunctor.{v, u} ≅
        limitHomDiagram D' (φ.obj ⟨x⟩) (φ.obj ⟨y⟩) :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {j k} f ↦ by
        rcases j with ⟨j⟩; rcases k with ⟨k⟩; rcases f with ⟨f⟩
        simp only [Functor.comp_map, Iso.refl_hom, Category.comp_id, Category.id_comp]
        change (SSet.uliftFunctor.{v, u}).map (mapHom (D.map f) (x.property f) (y.property f)) =
          mapHom ((ssetChangeBaseLift.{u, v}).map (D.map f))
            ((φ.obj ⟨x⟩).property (ULift.up f)) ((φ.obj ⟨y⟩).property (ULift.up f))
        rw [mapHom, mapHom, Functor.map_comp, uliftFunctor_map_castHom]
        rfl
    have hlim : IsLimit (originalHomCone liftCone ⟨x⟩ ⟨y⟩) := by
      have h1 : IsLimit ((SSet.uliftFunctor.{v, u}).mapCone (limit.cone (limitHomDiagram D x y))) :=
        isLimitOfPreserves SSet.uliftFunctor.{v, u} (limit.isLimit _)
      have h1' : IsLimit (((Cone.postcompose isoDiag.hom).obj
          (((SSet.uliftFunctor.{v, u}).mapCone (limit.cone (limitHomDiagram D x y))).whisker
            (AsSmall.down.{u, u, v} (C := K))))) :=
        (IsLimit.postcomposeHomEquiv isoDiag _).symm (IsLimit.whiskerEquivalence h1 eK)
      refine h1'.ofIsoLimit (Cone.ext (Iso.refl _) fun ⟨k⟩ ↦ ?_)
      simp [liftCone, originalHomCone, limitEnrichedCone, limitEnrichedProjection, isoDiag]
      rfl
    have heq : φ.map ⟨x⟩ ⟨y⟩ = (hlim.conePointUniqueUpToIso (limit.isLimit _)).hom := by
      apply (limit.isLimit _).hom_ext
      intro k
      erw [IsLimit.conePointUniqueUpToIso_hom_comp]
    rw [heq]
    infer_instance
  have : IsIso φ := isIso_of_bijective_of_hom_isIso φ hbij hmap
  exact asIso φ

@[reassoc]
theorem ssetChangeBaseLift_limitEnrichedIso_hom_proj {K : Type u} [SmallCategory K]
    (D : K ⥤ EnrichedCat.{u, u + 1, u} SSet.{u}) (k : K) :
    (ssetChangeBaseLift_limitEnrichedIso.{u, v} D).hom ≫
        limitEnrichedProjection
          (AsSmall.down.{u, u, v} (C := K) ⋙ D ⋙ ssetChangeBaseLift.{u, v})
          ((AsSmall.up.{u, u, v} (C := K)).obj k) =
      (ssetChangeBaseLift.{u, v}).map (limitEnrichedProjection D k) := by
  dsimp only [ssetChangeBaseLift_limitEnrichedIso, asIso_hom]
  exact (limitEnrichedIsLimit _).fac
    (((ssetChangeBaseLift.{u, v}).mapCone (limitEnrichedCone D)).whisker
      (AsSmall.down.{u, u, v} (C := K)))
    ((AsSmall.up.{u, u, v} (C := K)).obj k)

end BasicProperties

/-! ### Preservation of `u`-small homotopy limits along `SSet.{u} ⥤ SSet.{u + 1}` -/

section HomotopyLimitPreservation

private abbrev L : EnrichedCat.{u, u + 1, u} SSet.{u} ⥤
    EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1} :=
  ssetChangeBaseLift.{u, u + 1}

/-- A finite zigzag of `1`-simplices witnessing `π₀.mk x = π₀.mk y` in any simplicial set. -/
private inductive EdgeZigzag {X : SSet.{u + 1}} :
    X.obj (op (SimplexCategory.mk 0)) → X.obj (op (SimplexCategory.mk 0)) → Type (u + 1) where
  | refl (x : X.obj (op (SimplexCategory.mk 0))) : EdgeZigzag x x
  | fwd {x y z : X.obj (op (SimplexCategory.mk 0))} (e : Edge x y) : EdgeZigzag y z → EdgeZigzag x z
  | bwd {x y z : X.obj (op (SimplexCategory.mk 0))} (e : Edge y x) : EdgeZigzag y z → EdgeZigzag x z

private def EdgeZigzag.trans {X : SSet.{u + 1}} {x y z : X.obj (op (SimplexCategory.mk 0))} :
    EdgeZigzag x y → EdgeZigzag y z → EdgeZigzag x z
  | .refl _, q => q
  | .fwd e p, q => .fwd e (p.trans q)
  | .bwd e p, q => .bwd e (p.trans q)

private def EdgeZigzag.symm {X : SSet.{u + 1}} {x y : X.obj (op (SimplexCategory.mk 0))} :
    EdgeZigzag x y → EdgeZigzag y x
  | .refl x => .refl x
  | .fwd e p => p.symm.trans (.bwd e (.refl _))
  | .bwd e p => p.symm.trans (.fwd e (.refl _))

private def EdgeZigzag.edges {X : SSet.{u + 1}} {x y : X.obj (op (SimplexCategory.mk 0))} :
    EdgeZigzag x y → List (X.obj (op (SimplexCategory.mk 1)))
  | .refl _ => []
  | .fwd e p => e.edge :: p.edges
  | .bwd e p => e.edge :: p.edges

private theorem nonempty_edgeZigzag_of_pi0_eq {X : SSet.{u + 1}}
    {x y : X.obj (op (SimplexCategory.mk 0))}
    (h : π₀.mk x = π₀.mk y) : Nonempty (EdgeZigzag x y) := by
  have hrel : Relation.EqvGen (π₀Rel (X := X)) x y := (π₀.mk_eq_mk_iff x y).1 h
  clear h
  induction hrel with
  | rel a b hab =>
    obtain ⟨e⟩ := hab
    exact ⟨.fwd e (.refl b)⟩
  | refl a => exact ⟨.refl a⟩
  | symm a b _ ih =>
    obtain ⟨p⟩ := ih
    exact ⟨p.symm⟩
  | trans a b c _ _ ih1 ih2 =>
    obtain ⟨p⟩ := ih1
    obtain ⟨q⟩ := ih2
    exact ⟨p.trans q⟩

private theorem pi0_mk_eq_of_edgeZigzag_subset {X : SSet.{u + 1}}
    (P : ∀ d : SimplexCategoryᵒᵖ, X.obj d → Prop)
    (hface : ∀ {d e} (f : d ⟶ e) {y}, P d y → P e (X.map f y))
    {x y : X.obj (op (SimplexCategory.mk 0))} (p : EdgeZigzag x y)
    (hx : P (op (SimplexCategory.mk 0)) x) (hy : P (op (SimplexCategory.mk 0)) y)
    (hp : ∀ e ∈ p.edges, P (op (SimplexCategory.mk 1)) e) :
    let Y : SSet.{u + 1} :=
      { obj := fun d ↦ { w // P d w }
        map := fun f ↦ TypeCat.ofHom (fun w : { w // P _ w } ↦ ⟨X.map f w.1, hface f w.2⟩)
        map_id := fun d ↦ by
          ext w; exact congrArg (fun g : X.obj d ⟶ X.obj d ↦ g w.1) (X.map_id d)
        map_comp := fun f g ↦ by
          ext w; exact congrArg (fun h : X.obj _ ⟶ X.obj _ ↦ h w.1) (X.map_comp f g) }
    π₀.mk (X := Y) ⟨x, hx⟩ = π₀.mk (X := Y) ⟨y, hy⟩ := by
  intro Y
  induction p with
  | refl _ => rfl
  | fwd e q ih =>
    have he : P (op (SimplexCategory.mk 1)) e.edge := hp e.edge (List.mem_cons_self ..)
    have hmid : P (op (SimplexCategory.mk 0)) _ := e.tgt_eq ▸ hface (SimplexCategory.δ 0).op he
    have h1 : π₀.mk (X := Y) ⟨_, hx⟩ = π₀.mk (X := Y) ⟨_, hmid⟩ :=
      π₀.sound (Edge.mk ⟨e.edge, he⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq))
    exact h1.trans (ih hmid hy fun s hs ↦ hp s (List.mem_cons_of_mem _ hs))
  | bwd e q ih =>
    have he : P (op (SimplexCategory.mk 1)) e.edge := hp e.edge (List.mem_cons_self ..)
    have hmid : P (op (SimplexCategory.mk 0)) _ := e.src_eq ▸ hface (SimplexCategory.δ 1).op he
    have h1 : π₀.mk (X := Y) ⟨_, hmid⟩ = π₀.mk (X := Y) ⟨_, hx⟩ :=
      π₀.sound (Edge.mk ⟨e.edge, he⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq))
    exact h1.symm.trans (ih hmid hy fun s hs ↦ hp s (List.mem_cons_of_mem _ hs))

private theorem monoidal_map_whiskerRight_δ
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] {X₁ X₂ Y : C} (f : X₁ ⟶ X₂) :
    F.map (f ▷ Y) ≫ Functor.OplaxMonoidal.δ F X₂ Y =
      Functor.OplaxMonoidal.δ F X₁ Y ≫ (F.map f ▷ F.obj Y) := by
  rw [← cancel_epi (Functor.LaxMonoidal.μ F X₁ Y), ← Category.assoc,
    ← Functor.LaxMonoidal.μ_natural_left, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id,
    Functor.Monoidal.μ_δ_assoc]

private theorem monoidal_map_whiskerLeft_δ
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (X : C) {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) :
    F.map (X ◁ g) ≫ Functor.OplaxMonoidal.δ F X Y₂ =
      Functor.OplaxMonoidal.δ F X Y₁ ≫ (F.obj X ◁ F.map g) := by
  rw [← cancel_epi (Functor.LaxMonoidal.μ F X Y₁), ← Category.assoc,
    ← Functor.LaxMonoidal.μ_natural_right, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id,
    Functor.Monoidal.μ_δ_assoc]

private theorem monoidal_map_leftUnitor_inv_δ
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (X : C) :
    F.map (λ_ X).inv ≫ Functor.OplaxMonoidal.δ F (𝟙_ C) X =
      (λ_ (F.obj X)).inv ≫ (Functor.LaxMonoidal.ε F ▷ F.obj X) := by
  rw [← cancel_mono (Functor.LaxMonoidal.μ F (𝟙_ C) X), Category.assoc, Functor.Monoidal.δ_μ,
    Category.comp_id, Category.assoc, ← Functor.LaxMonoidal.left_unitality_inv]

private theorem monoidal_map_rightUnitor_inv_δ
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (X : C) :
    F.map (ρ_ X).inv ≫ Functor.OplaxMonoidal.δ F X (𝟙_ C) =
      (ρ_ (F.obj X)).inv ≫ (F.obj X ◁ Functor.LaxMonoidal.ε F) := by
  rw [← cancel_mono (Functor.LaxMonoidal.μ F X (𝟙_ C)), Category.assoc, Functor.Monoidal.δ_μ,
    Category.comp_id, Category.assoc, ← Functor.LaxMonoidal.right_unitality_inv]

private theorem monoidal_map_associator_inv_δ
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (X Y Z : C) :
    F.map (α_ X Y Z).inv ≫ Functor.OplaxMonoidal.δ F (X ⊗ Y) Z ≫
      (Functor.OplaxMonoidal.δ F X Y ▷ F.obj Z) =
    Functor.OplaxMonoidal.δ F X (Y ⊗ Z) ≫ (F.obj X ◁ Functor.OplaxMonoidal.δ F Y Z) ≫
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv := by
  rw [← cancel_epi (Functor.LaxMonoidal.μ F X (Y ⊗ Z)),
    ← cancel_epi (F.obj X ◁ Functor.LaxMonoidal.μ F Y Z)]
  have h1 := Functor.LaxMonoidal.associativity_inv F X Y Z
  calc
    (F.obj X ◁ Functor.LaxMonoidal.μ F Y Z) ≫ Functor.LaxMonoidal.μ F X (Y ⊗ Z) ≫
        F.map (α_ X Y Z).inv ≫ Functor.OplaxMonoidal.δ F (X ⊗ Y) Z ≫
        (Functor.OplaxMonoidal.δ F X Y ▷ F.obj Z)
      = ((F.obj X ◁ Functor.LaxMonoidal.μ F Y Z) ≫ Functor.LaxMonoidal.μ F X (Y ⊗ Z) ≫
          F.map (α_ X Y Z).inv) ≫ Functor.OplaxMonoidal.δ F (X ⊗ Y) Z ≫
          (Functor.OplaxMonoidal.δ F X Y ▷ F.obj Z) := by simp only [Category.assoc]
    _ = ((α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫ (Functor.LaxMonoidal.μ F X Y ▷ F.obj Z) ≫
          Functor.LaxMonoidal.μ F (X ⊗ Y) Z) ≫ Functor.OplaxMonoidal.δ F (X ⊗ Y) Z ≫
          (Functor.OplaxMonoidal.δ F X Y ▷ F.obj Z) := by rw [h1]
    _ = (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv := by
        simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, ← comp_whiskerRight,
          Functor.Monoidal.μ_δ, id_whiskerRight, Category.comp_id]
    _ = (F.obj X ◁ Functor.LaxMonoidal.μ F Y Z) ≫ Functor.LaxMonoidal.μ F X (Y ⊗ Z) ≫
        Functor.OplaxMonoidal.δ F X (Y ⊗ Z) ≫ (F.obj X ◁ Functor.OplaxMonoidal.δ F Y Z) ≫
        (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv := by
        simp only [Functor.Monoidal.μ_δ_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          Functor.Monoidal.μ_δ, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Shrink a `u`-small diagram `Z : K ⥤ Cat_{SSet.{u+1}}` down to `K ⥤ Cat_{SSet.{u}}`. -/
private def shrinkEnrichedCat (C : EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1})
    [Small.{u} C] [∀ x y : C, FunctorToTypes.Small.{u} (x ⟶[SSet.{u + 1}] y)] :
    EnrichedCat.{u, u + 1, u} SSet.{u} :=
  let e := equivShrink.{u} C
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  let iso (x y : Shrink.{u} C) := simplicialShrinkLiftIso ((e.symm x) ⟶[SSet.{u + 1}] (e.symm y))
  @EnrichedCat.of SSet.{u} _ _ (Shrink.{u} C)
    { Hom := fun x y ↦ FunctorToTypes.shrink.{u} ((e.symm x) ⟶[SSet.{u + 1}] (e.symm y))
      id := fun x ↦ ff.preimage (Functor.OplaxMonoidal.η SSet.uliftFunctor.{u + 1, u} ≫
        eId SSet.{u + 1} (e.symm x) ≫ (iso x x).inv)
      comp := fun x y z ↦ ff.preimage (Functor.OplaxMonoidal.δ SSet.uliftFunctor.{u + 1, u} _ _ ≫
        ((iso x y).hom ⊗ₘ (iso y z).hom) ≫ eComp SSet.{u + 1} (e.symm x) (e.symm y) (e.symm z) ≫
        (iso x z).inv)
      id_comp := fun x y ↦ by
        apply ff.map_injective
        rw [(SSet.uliftFunctor.{u + 1, u}).map_comp, (SSet.uliftFunctor.{u + 1, u}).map_comp,
          (SSet.uliftFunctor.{u + 1, u}).map_id, ff.map_preimage]
        rw [reassoc_of% (monoidal_map_whiskerRight_δ SSet.uliftFunctor.{u + 1, u} _),
          reassoc_of% (monoidal_map_leftUnitor_inv_δ SSet.uliftFunctor.{u + 1, u} _),
          ff.map_preimage]
        simp only [comp_whiskerRight_assoc]
        rw [← comp_whiskerRight_assoc, Functor.Monoidal.ε_η, id_whiskerRight, Category.id_comp]
        rw [← tensorHom_id ((iso x x).inv), tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
          Category.id_comp, ← tensorHom_id (eId SSet.{u + 1} (e.symm x)),
          tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp,
          tensorHom_def'_assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp_assoc, Iso.hom_inv_id]
      comp_id := fun x y ↦ by
        apply ff.map_injective
        rw [(SSet.uliftFunctor.{u + 1, u}).map_comp, (SSet.uliftFunctor.{u + 1, u}).map_comp,
          (SSet.uliftFunctor.{u + 1, u}).map_id, ff.map_preimage]
        rw [reassoc_of% (monoidal_map_whiskerLeft_δ SSet.uliftFunctor.{u + 1, u} _ _),
          reassoc_of% (monoidal_map_rightUnitor_inv_δ SSet.uliftFunctor.{u + 1, u} _),
          ff.map_preimage]
        simp only [MonoidalCategory.whiskerLeft_comp_assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.ε_η,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
        rw [← id_tensorHom (X := _) (iso y y).inv, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
          Category.id_comp, ← id_tensorHom (X := _) (eId SSet.{u + 1} (e.symm y)),
          tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp,
          tensorHom_def_assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id_assoc, Iso.hom_inv_id]
      assoc := fun a b c d ↦ by
        apply ff.map_injective
        simp only [(SSet.uliftFunctor.{u + 1, u}).map_comp, ff.map_preimage]
        rw [reassoc_of% (monoidal_map_whiskerRight_δ SSet.uliftFunctor.{u + 1, u} _),
          reassoc_of% (monoidal_map_whiskerLeft_δ SSet.uliftFunctor.{u + 1, u} _ _),
          ff.map_preimage, ff.map_preimage]
        have h1 : (((iso a b).hom ⊗ₘ (iso b c).hom) ≫ eComp SSet.{u + 1} (e.symm a) (e.symm b) (e.symm c) ≫
            (iso a c).inv) ▷ _ ≫ ((iso a c).hom ⊗ₘ (iso c d).hom) =
          (((iso a b).hom ⊗ₘ (iso b c).hom) ⊗ₘ (iso c d).hom) ≫
            eComp SSet.{u + 1} (e.symm a) (e.symm b) (e.symm c) ▷ _ := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc,
            Category.assoc, Iso.inv_hom_id, Category.comp_id, ← tensorHom_id,
            tensorHom_comp_tensorHom, Category.comp_id]
        have h2 : _ ◁ (((iso b c).hom ⊗ₘ (iso c d).hom) ≫ eComp SSet.{u + 1} (e.symm b) (e.symm c) (e.symm d) ≫
            (iso b d).inv) ≫ ((iso a b).hom ⊗ₘ (iso b d).hom) =
          ((iso a b).hom ⊗ₘ ((iso b c).hom ⊗ₘ (iso c d).hom)) ≫
            _ ◁ eComp SSet.{u + 1} (e.symm b) (e.symm c) (e.symm d) := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc,
            Category.assoc, Iso.inv_hom_id, Category.comp_id, ← id_tensorHom,
            tensorHom_comp_tensorHom, Category.comp_id]
        rw [comp_whiskerRight_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
          reassoc_of% h1, reassoc_of% h2,
          reassoc_of% (monoidal_map_associator_inv_δ SSet.uliftFunctor.{u + 1, u} _ _ _),
          ← associator_inv_naturality_assoc, e_assoc_assoc] }

/-- Canonical isomorphism `L.obj (shrinkEnrichedCat C) ≅ C`. -/
private def shrinkEnrichedCatIso (C : EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1})
    [Small.{u} C] [∀ x y : C, FunctorToTypes.Small.{u} (x ⟶[SSet.{u + 1}] y)] :
    L.obj (shrinkEnrichedCat C) ≅ C := by
  let e := equivShrink.{u} C
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  let g : L.obj (shrinkEnrichedCat C) ⟶ C :=
    { obj := fun x ↦ e.symm x.down
      map := fun x y ↦ (simplicialShrinkLiftIso ((e.symm x.down) ⟶[SSet.{u + 1}] (e.symm y.down))).hom
      map_id := fun x ↦ by
        change (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
            (SSet.uliftFunctor.{u + 1, u}).map (ff.preimage _)) ≫ _ = _
        rw [ff.map_preimage]
        simp only [Category.assoc]
        rw [Functor.Monoidal.ε_η_assoc]
        dsimp only [e]
        rw [Iso.inv_hom_id, Category.comp_id]
      map_comp := fun x y z ↦ by
        change (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u}
              (FunctorToTypes.shrink.{u} ((e.symm x.down) ⟶[SSet.{u + 1}] (e.symm y.down)))
              (FunctorToTypes.shrink.{u} ((e.symm y.down) ⟶[SSet.{u + 1}] (e.symm z.down))) ≫
            (SSet.uliftFunctor.{u + 1, u}).map (ff.preimage _)) ≫ _ = _
        rw [ff.map_preimage]
        simp only [Category.assoc]
        dsimp only [e]
        rw [Functor.Monoidal.μ_δ_assoc, Iso.inv_hom_id, Category.comp_id] }
  have : IsIso g := isIso_of_bijective_of_hom_isIso g
    ⟨fun ⟨a⟩ ⟨b⟩ h ↦ congrArg ULift.up (e.symm.injective h),
     fun y ↦ ⟨ULift.up (e y), e.symm_apply_apply y⟩⟩
    (fun _ _ ↦ inferInstance)
  exact asIso g

/-- Shrink a `u`-small diagram `Z : K ⥤ Cat_{SSet.{u+1}}` down to `K ⥤ Cat_{SSet.{u}}` with
natural isomorphism `shrinkDiagram Z ⋙ L ≅ Z`. -/
private def shrinkDiagram {K : Type u} [SmallCategory K]
    (Z : K ⥤ EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1})
    [∀ k, Small.{u} (Z.obj k)]
    [∀ k (x y : Z.obj k), FunctorToTypes.Small.{u} (x ⟶[SSet.{u + 1}] y)] :
    K ⥤ EnrichedCat.{u, u + 1, u} SSet.{u} where
  obj k := shrinkEnrichedCat (Z.obj k)
  map {j k} f := (fullyFaithful_ssetChangeBaseLift.{u, u + 1}).preimage
    ((shrinkEnrichedCatIso (Z.obj j)).hom ≫ Z.map f ≫ (shrinkEnrichedCatIso (Z.obj k)).inv)
  map_id k := by
    apply (fullyFaithful_ssetChangeBaseLift.{u, u + 1}).map_injective
    rw [(ssetChangeBaseLift.{u, u + 1}).map_id,
      (fullyFaithful_ssetChangeBaseLift.{u, u + 1}).map_preimage, Z.map_id,
      Category.id_comp, Iso.hom_inv_id]
  map_comp {i j k} f g := by
    apply (fullyFaithful_ssetChangeBaseLift.{u, u + 1}).map_injective
    rw [(ssetChangeBaseLift.{u, u + 1}).map_comp,
      (fullyFaithful_ssetChangeBaseLift.{u, u + 1}).map_preimage,
      (fullyFaithful_ssetChangeBaseLift.{u, u + 1}).map_preimage,
      (fullyFaithful_ssetChangeBaseLift.{u, u + 1}).map_preimage, Z.map_comp]
    simp [Category.assoc]

private def shrinkDiagramIso {K : Type u} [SmallCategory K]
    (Z : K ⥤ EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1})
    [∀ k, Small.{u} (Z.obj k)]
    [∀ k (x y : Z.obj k), FunctorToTypes.Small.{u} (x ⟶[SSet.{u + 1}] y)] :
    shrinkDiagram Z ⋙ L ≅ Z :=
  NatIso.ofComponents (fun k ↦ shrinkEnrichedCatIso (Z.obj k)) fun {j k} f ↦ by
    change L.map ((fullyFaithful_ssetChangeBaseLift.{u, u + 1}).preimage _) ≫ _ = _
    rw [(fullyFaithful_ssetChangeBaseLift.{u, u + 1}).map_preimage, Category.assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Small closure of hom simplices inside `T` indexed directly on `u`-small object sets `IdxZ k`. -/
private inductive CatWordStep {K : Type u} [SmallCategory K]
    {R : K ⥤ EnrichedCat.{u, u + 1, u} SSet.{u}}
    (IdxZ : K → Type u)
    (inZ : ∀ k, R.obj k → IdxZ k) (zIdx : ∀ k, IdxZ k)
    (mapIdx : ∀ {j k : K}, (j ⟶ k) → IdxZ j → IdxZ k)
    (a : ∀ k : K, R.obj k) (l1 l2 : K → ℕ) :
    (_k : K) → IdxZ _k → IdxZ _k → SimplexCategoryᵒᵖ → Type u where
  | base (k : K) (x y : R.obj k) (d : SimplexCategoryᵒᵖ) (s : (x ⟶[SSet.{u}] y).obj d) :
      CatWordStep IdxZ inZ zIdx mapIdx a l1 l2 k (inZ k x) (inZ k y) d
  | id_s (k : K) (u : IdxZ k) (d : SimplexCategoryᵒᵖ) :
      CatWordStep IdxZ inZ zIdx mapIdx a l1 l2 k u u d
  | ho_f (k : K) : CatWordStep IdxZ inZ zIdx mapIdx a l1 l2 k (inZ k (a k)) (zIdx k) (op (SimplexCategory.mk 0))
  | ho_g (k : K) : CatWordStep IdxZ inZ zIdx mapIdx a l1 l2 k (zIdx k) (inZ k (a k)) (op (SimplexCategory.mk 0))
  | ho_e1 (k : K) (idx : Fin (l1 k)) :
      CatWordStep IdxZ inZ zIdx mapIdx a l1 l2 k (inZ k (a k)) (inZ k (a k)) (op (SimplexCategory.mk 1))
  | ho_e2 (k : K) (idx : Fin (l2 k)) :
      CatWordStep IdxZ inZ zIdx mapIdx a l1 l2 k (zIdx k) (zIdx k) (op (SimplexCategory.mk 1))
  | face {k : K} {u v : IdxZ k} {d e : SimplexCategoryᵒᵖ} (φ : d ⟶ e) :
      CatWordStep IdxZ inZ zIdx mapIdx a l1 l2 k u v d →
      CatWordStep IdxZ inZ zIdx mapIdx a l1 l2 k u v e
  | comp {k : K} {u v w : IdxZ k} {d : SimplexCategoryᵒᵖ} :
      CatWordStep IdxZ inZ zIdx mapIdx a l1 l2 k u v d →
      CatWordStep IdxZ inZ zIdx mapIdx a l1 l2 k v w d →
      CatWordStep IdxZ inZ zIdx mapIdx a l1 l2 k u w d
  | arrow {j k : K} (m : j ⟶ k) {u v : IdxZ j} {d : SimplexCategoryᵒᵖ} :
      CatWordStep IdxZ inZ zIdx mapIdx a l1 l2 j u v d →
      CatWordStep IdxZ inZ zIdx mapIdx a l1 l2 k (mapIdx m u) (mapIdx m v) d
  | path (k : K) (x y : R.obj k) {d : SimplexCategoryᵒᵖ} (t : d.unop ⟶ SimplexCategory.mk 1) :
      CatWordStep IdxZ inZ zIdx mapIdx a l1 l2 k (inZ k x) (inZ k y) d →
      CatWordStep IdxZ inZ zIdx mapIdx a l1 l2 k (inZ k x) (inZ k y) d

/-- Evaluation of `CatWordStep` terms to actual simplices in `Tdiag`. -/
private def evalCatWordStep {K : Type u} [SmallCategory K]
    {R : K ⥤ EnrichedCat.{u, u + 1, u} SSet.{u}}
    {Tdiag : K ⥤ EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}}
    (Thom : R ⋙ L ⟶ Tdiag)
    (IdxZ : K → Type u) (objZVal : ∀ k, IdxZ k → Tdiag.obj k)
    (inZ : ∀ k, R.obj k → IdxZ k) (zIdx : ∀ k, IdxZ k)
    (mapIdx : ∀ {j k : K}, (j ⟶ k) → IdxZ j → IdxZ k)
    (h_inZ : ∀ k x, objZVal k (inZ k x) = (Thom.app k).obj (ULift.up x))
    (h_mapIdx : ∀ {j k : K} (m : j ⟶ k) (u : IdxZ j),
      objZVal k (mapIdx m u) = (Tdiag.map m).obj (objZVal j u))
    (ak : ∀ k : K, R.obj k) (l1 l2 : K → ℕ)
    (fk : ∀ k : K, (objZVal k (inZ k (ak k)) ⟶[SSet.{u + 1}] objZVal k (zIdx k)).obj (op (SimplexCategory.mk 0)))
    (gk : ∀ k : K, (objZVal k (zIdx k) ⟶[SSet.{u + 1}] objZVal k (inZ k (ak k))).obj (op (SimplexCategory.mk 0)))
    (e1 : ∀ k : K, Fin (l1 k) →
      (objZVal k (inZ k (ak k)) ⟶[SSet.{u + 1}] objZVal k (inZ k (ak k))).obj (op (SimplexCategory.mk 1)))
    (e2 : ∀ k : K, Fin (l2 k) →
      (objZVal k (zIdx k) ⟶[SSet.{u + 1}] objZVal k (zIdx k)).obj (op (SimplexCategory.mk 1)))
    (HRet : ∀ k (x y : R.obj k),
      ((Thom.app k).obj (ULift.up x) ⟶[SSet.{u + 1}] (Thom.app k).obj (ULift.up y)) ⊗
        (stdSimplex.obj (SimplexCategory.mk 1) : SSet.{u + 1}) ⟶
      ((Thom.app k).obj (ULift.up x) ⟶[SSet.{u + 1}] (Thom.app k).obj (ULift.up y)))
    {k : K} {u v : IdxZ k} {d : SimplexCategoryᵒᵖ} :
    CatWordStep IdxZ inZ zIdx mapIdx ak l1 l2 k u v d →
    (objZVal k u ⟶[SSet.{u + 1}] objZVal k v).obj d
  | .base k x y d s =>
      (eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
        (h_inZ k x).symm (h_inZ k y).symm)).app d
        (((Thom.app k).map (ULift.up x) (ULift.up y)).app d (ULift.up s))
  | .id_s k u d => (eId SSet.{u + 1} (objZVal k u)).app d PUnit.unit
  | .ho_f k => fk k
  | .ho_g k => gk k
  | .ho_e1 k idx => e1 k idx
  | .ho_e2 k idx => e2 k idx
  | .face φ w => (objZVal _ _ ⟶[SSet.{u + 1}] objZVal _ _).map φ
      (evalCatWordStep Thom IdxZ objZVal inZ zIdx mapIdx h_inZ h_mapIdx ak l1 l2 fk gk e1 e2 HRet w)
  | .comp w1 w2 =>
      (eComp SSet.{u + 1} (objZVal _ _) (objZVal _ _) (objZVal _ _)).app _
        (evalCatWordStep Thom IdxZ objZVal inZ zIdx mapIdx h_inZ h_mapIdx ak l1 l2 fk gk e1 e2 HRet w1,
         evalCatWordStep Thom IdxZ objZVal inZ zIdx mapIdx h_inZ h_mapIdx ak l1 l2 fk gk e1 e2 HRet w2)
  | .arrow m w =>
      (mapHom (Tdiag.map m) (h_mapIdx m _).symm (h_mapIdx m _).symm).app _
        (evalCatWordStep Thom IdxZ objZVal inZ zIdx mapIdx h_inZ h_mapIdx ak l1 l2 fk gk e1 e2 HRet w)
  | .path k x y (d := d) t w =>
      (eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
        (h_inZ k x).symm (h_inZ k y).symm)).app d
        ((HRet k x y).app d
          ((eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
            (h_inZ k x) (h_inZ k y))).app d
            (evalCatWordStep Thom IdxZ objZVal inZ zIdx mapIdx h_inZ h_mapIdx ak l1 l2 fk gk e1 e2 HRet w),
           stdSimplex.objEquiv.symm t))

section MainProof

open scoped Simplicial

set_option maxHeartbeats 800000 in
/-- **Preservation of `u`-small homotopy limits under `SSet.{u} ⥤ SSet.{u + 1}`** for Kan–Quillen
simplicial categories (`Cat_Δ`). -/
theorem changeBaseLift_ssetULift_preservesHomotopyLimit
    {K : Type u} [SmallCategory K]
    (D : K ⥤ EnrichedCat.{u, u + 1, u} SSet.{u}) (c : Cone D) :
    letI := isExcellentModelCategory_kan.{u}.enrichedModel
    letI := isExcellentModelCategory_kan.{u}.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{u, u + 1, u} SSet.{u})
    letI := isExcellentModelCategory_kan.{u + 1}.enrichedModel
    letI := isExcellentModelCategory_kan.{u + 1}.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1})
    letI : HasLimitsOfSize.{u, u} (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :=
      hasLimitsOfSizeShrink.{u, u, u + 1, u + 1} _
    IsHomotopyLimit c →
      IsHomotopyLimit ((changeBaseLift.{u, u + 1} SSet.uliftFunctor.{u + 1, u}).mapCone c) := by
  let := isExcellentModelCategory_kan.{u}.enrichedModel
  let := isExcellentModelCategory_kan.{u}.isLocallyPresentable_enrichedCat
  have : HasLimitsOfSize.{u, u} (EnrichedCat.{u, u + 1, u} SSet.{u}) :=
    hasLimitsOfSize_of_isLocallyPresentable
  let := isExcellentModelCategory_kan.{u + 1}.enrichedModel
  let := isExcellentModelCategory_kan.{u + 1}.isLocallyPresentable_enrichedCat
  have : HasLimitsOfSize.{u + 1, u + 1} (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :=
    hasLimitsOfSize_of_isLocallyPresentable
  have : HasLimitsOfSize.{u, u} (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :=
    hasLimitsOfSizeShrink.{u, u, u + 1, u + 1} _
  intro hc
  have : IsLocallyPresentable.{u} SSet.{u} := isExcellentModelCategory_kan.{u}.isLocallyPresentable
  have : IsLocallyPresentable.{u + 1} SSet.{u + 1} :=
    isExcellentModelCategory_kan.{u + 1}.isLocallyPresentable
  have hIu : weakSaturation.{u} (ofHoms (fun n : ULift.{u} ℕ ↦ (boundary.{u} n.down).ι)) =
      cofibrations SSet.{u} := by
    rw [ofHoms_ulift_boundary_eq_I]; exact KanModelStructure.combinatorial.2.2.2.1.symm
  have hMu_cof : cofibrations (EnrichedCat.{u, u + 1, u} SSet.{u}) =
      weakSaturation.{u} (sourceCofibrationGenerators (fun n : ULift.{u} ℕ ↦ (boundary.{u} n.down).ι)) :=
    isExcellentModelCategory_kan.{u}.enrichedModel_cofibrations.trans
      (weakSaturation_eq_enrichedCofibrations (fun n : ULift.{u} ℕ ↦ (boundary.{u} n.down).ι)
        hIu).symm
  have hMu_we : weakEquivalences (EnrichedCat.{u, u + 1, u} SSet.{u}) =
      enrichedWeakEquivalences SSet.{u} :=
    isExcellentModelCategory_kan.{u}.enrichedModel_weakEquivalences
  have hIu1 : weakSaturation.{u + 1} (ofHoms (fun n : ULift.{u + 1} ℕ ↦ (boundary.{u + 1} n.down).ι)) =
      cofibrations SSet.{u + 1} := by
    rw [ofHoms_ulift_boundary_eq_I]; exact KanModelStructure.combinatorial.2.2.2.1.symm
  have hMu1_cof : cofibrations (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) =
      weakSaturation.{u + 1}
        (sourceCofibrationGenerators (fun n : ULift.{u + 1} ℕ ↦ (boundary.{u + 1} n.down).ι)) :=
    isExcellentModelCategory_kan.{u + 1}.enrichedModel_cofibrations.trans
      (weakSaturation_eq_enrichedCofibrations (fun n : ULift.{u + 1} ℕ ↦ (boundary.{u + 1} n.down).ι)
        hIu1).symm
  have hMu1_we : weakEquivalences (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) =
      enrichedWeakEquivalences SSet.{u + 1} :=
    isExcellentModelCategory_kan.{u + 1}.enrichedModel_weakEquivalences
  -- Step 1: Extract an injectively fibrant replacement `R` of `D` in `Fun(K, Cat_{SSet.{u}})`.
  obtain ⟨R, hR⟩ := hc
  -- Step 2: Build an injectively fibrant replacement `T` of `R.diagram ⋙ L` in
  -- `Fun(K, Cat_{SSet.{u+1}})` whose `T.hom` is an injective trivial cofibration!
  have hLP1 : IsLocallyPresentable.{u + 1} (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :=
    isExcellentModelCategory_kan.{u + 1}.isLocallyPresentable_enrichedCat
  let I₁ := sourceCofibrationGenerators (fun n : ULift.{u + 1} ℕ ↦ (boundary.{u + 1} n.down).ι)
  have : IsSmall.{u + 1} I₁ := enrichedGenerators_small.{u + 1, u + 1, u + 2, u + 1} _ _ _
  obtain ⟨J₁, _, hJ₁⟩ := isExcellentModelCategory_kan.{u + 1}.exists_enrichedModel.choose_spec.2.2.2.1
  have hI₁' : I₁.rlp = trivialFibrations (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) := by
    rw [← rlp_weakSaturation.{u + 1}, ← hMu1_cof, cofibrations_rlp]
  have hJ₁' : J₁.rlp = fibrations (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) := by
    rw [← rlp_weakSaturation.{u + 1}, ← hJ₁, trivialCofibrations_rlp]
  -- Reindex `K` to `AsSmall.{u + 1} K : Type (u + 1)` to invoke the injective diagram model.
  let eK : AsSmall.{u + 1} K ≌ K := AsSmall.equiv.{u, u, u + 1}.symm
  let downK : AsSmall.{u + 1} K ⥤ K := AsSmall.down.{u, u, u + 1} (C := K)
  let upK : K ⥤ AsSmall.{u + 1} K := AsSmall.up.{u, u, u + 1} (C := K)
  obtain ⟨Minj1, _, _, _, _, hcof1, hwe1, hfib1, _, _, _⟩ :=
    exists_injectiveDiagramModelCategory (AsSmall.{u + 1} K)
      (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) I₁ J₁ hI₁' hJ₁'
  let term1 := Functor.isTerminalConst (AsSmall.{u + 1} K)
    (terminalIsTerminal (C := EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}))
  let R' : AsSmall.{u + 1} K ⥤ EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1} :=
    downK ⋙ R.diagram ⋙ L
  let fac1 :=
    letI := Minj1
    factorizationData (trivialCofibrations (AsSmall.{u + 1} K ⥤ EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}))
      (fibrations (AsSmall.{u + 1} K ⥤ EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}))
      (term1.from R')
  let T' : AsSmall.{u + 1} K ⥤ EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1} := fac1.Z
  let Thom' : R' ⟶ T' := fac1.i
  let Tdiag : K ⥤ EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1} := upK ⋙ T'
  let Thom : R.diagram ⋙ L ⟶ Tdiag :=
    { app := fun k ↦ Thom'.app (upK.obj k)
      naturality := fun j k f ↦ Thom'.naturality (upK.map f) }
  have hThom_cof : ∀ k : K, Cofibration (Thom.app k) := fun k ↦ by
    have hi : injectiveCofibrations (AsSmall.{u + 1} K) _ fac1.i := by
      let := Minj1; rw [← hcof1]; exact fac1.hi.1
    exact (cofibration_iff _).2 (hi (upK.obj k))
  have hThom_we : ∀ k : K, weakEquivalences (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1})
      (Thom.app k) := fun k ↦ by
    have hi : diagramWeakEquivalences (AsSmall.{u + 1} K) _ fac1.i := by
      let := Minj1; rw [← hwe1]; exact fac1.hi.2
    exact hi (upK.obj k)
  have hT'fib : IsInjectivelyFibrant T' := by
    have hp : injectiveFibrations (AsSmall.{u + 1} K) _ fac1.p := by
      let := Minj1; rw [← hfib1]; exact fac1.hp
    change injectiveFibrations (AsSmall.{u + 1} K) _ (term1.from T')
    rwa [term1.hom_ext (term1.from T') fac1.p]
  have hTfib : IsInjectivelyFibrant Tdiag := by
    intro A B f hf
    have hfp : HasLiftingProperty (Functor.whiskerLeft downK f) (term1.from T') :=
      hT'fib _ ⟨fun ⟨k⟩ ↦ hf.1 k, fun ⟨k⟩ ↦ hf.2 k⟩
    constructor
    intro a b _
    let sq' : CommSq (Functor.whiskerLeft downK a)
        (Functor.whiskerLeft downK f)
        (term1.from T') (term1.from (downK ⋙ B)) := ⟨term1.hom_ext _ _⟩
    obtain ⟨m⟩ := (hfp.sq_hasLift sq').exists_lift
    refine CommSq.HasLift.mk'
      { l := { app := fun k ↦ m.l.app (upK.obj k)
               naturality := fun j k g ↦ m.l.naturality (upK.map g) }
        fac_left := by ext k; exact NatTrans.congr_app m.fac_left (upK.obj k)
        fac_right := (Functor.isTerminalConst K terminalIsTerminal).hom_ext _ _ }
  -- Package `D ⋙ L ⟶ Tdiag` as an `InjectiveFibrantReplacement (D ⋙ L)`.
  let repDL : InjectiveFibrantReplacement (D ⋙ L) :=
    { diagram := Tdiag
      hom := Functor.whiskerRight R.hom L ≫ Thom
      weakEquivalence := fun k ↦ by
        have h1 : weakEquivalences _ (L.map (R.hom.app k)) := by
          rw [hMu1_we, enrichedWeakEquivalences_ssetChangeBaseLift_iff, ← hMu_we]
          exact R.weakEquivalence k
        exact (weakEquivalences _).comp_mem _ _ h1 (hThom_we k)
      fibrant := hTfib }
  -- Step 3: Reduce `IsHomotopyLimit (L.mapCone c)` to showing the limit comparison
  -- `α : limitEnriched R' ⟶ limitEnriched T'` is a DK-equivalence.
  let α : limitEnriched R' ⟶ limitEnriched T' :=
    limitEnrichedLift T' ((Cone.postcompose Thom').obj (limitEnrichedCone R'))
  suffices hα : enrichedWeakEquivalences SSet.{u + 1} α by
    refine ⟨repDL, ?_⟩
    let iR := (limit.isLimit R.diagram).conePointUniqueUpToIso (limitEnrichedIsLimit R.diagram)
    let isLimTdiag : IsLimit ((limitEnrichedCone T').whisker upK) :=
      IsLimit.whiskerEquivalence (limitEnrichedIsLimit T') eK.symm
    let iT := (limit.isLimit Tdiag).conePointUniqueUpToIso isLimTdiag
    let eLim := ssetChangeBaseLift_limitEnrichedIso.{u, u + 1} R.diagram
    have hcomp : repDL.comparison (L.mapCone c) ≫ iT.hom =
        L.map (R.comparison c ≫ iR.hom) ≫ eLim.hom ≫ α := by
      apply isLimTdiag.hom_ext
      intro k
      rw [Category.assoc, IsLimit.conePointUniqueUpToIso_hom_comp]
      change (limit.lift Tdiag ((Cone.postcompose repDL.hom).obj (L.mapCone c)) ≫ limit.π Tdiag k) = _
      rw [limit.lift_π]
      change L.map (c.π.app k) ≫ L.map (R.hom.app k) ≫ Thom.app k = _
      have hfac : α ≫ limitEnrichedProjection T' (upK.obj k) =
          limitEnrichedProjection R' (upK.obj k) ≫ Thom'.app (upK.obj k) :=
        (limitEnrichedIsLimit T').fac _ (upK.obj k)
      change _ = (L.map (R.comparison c ≫ iR.hom) ≫ eLim.hom ≫ α) ≫
        limitEnrichedProjection T' (upK.obj k)
      rw [Category.assoc, Category.assoc, hfac, ← Category.assoc eLim.hom,
        ssetChangeBaseLift_limitEnrichedIso_hom_proj]
      change L.map (c.π.app k) ≫ L.map (R.hom.app k) ≫ Thom.app k =
        L.map (R.comparison c ≫ iR.hom) ≫ L.map (limitEnrichedProjection R.diagram k) ≫ Thom.app k
      rw [← L.map_comp_assoc, ← L.map_comp_assoc]
      congr 1
      apply congrArg L.map
      rw [Category.assoc]
      erw [IsLimit.conePointUniqueUpToIso_hom_comp]
      change c.π.app k ≫ R.hom.app k =
        limit.lift R.diagram ((Cone.postcompose R.hom).obj c) ≫ limit.π R.diagram k
      rw [limit.lift_π]
      rfl
    have hLcomp : WeakEquivalence (L.map (R.comparison c ≫ iR.hom)) := by
      rw [weakEquivalence_iff, hMu1_we, enrichedWeakEquivalences_ssetChangeBaseLift_iff, ← hMu_we]
      let : WeakEquivalence (R.comparison c) := hR
      exact mem_weakEquivalences _
    have hα' : WeakEquivalence α := (weakEquivalence_iff _).2 (hMu1_we.symm ▸ hα)
    have htot : WeakEquivalence (repDL.comparison (L.mapCone c) ≫ iT.hom) := by
      rw [hcomp]; infer_instance
    exact weakEquivalence_of_postcomp _ iT.hom
  -- Step 4: Prove `α` is a DK-equivalence (`enrichedWeakEquivalences SSet.{u+1} α`).
  rw [enrichedWeakEquivalences_kan]
  constructor
  · -- Part 4a: Homwise weak equivalence via `limitHomDiagram_injectivelyFibrant` + `InjectiveLift.fibrant`.
    intro x y
    let x₀ : LimitObjects R.diagram :=
      ⟨fun k ↦ (x.val (upK.obj k)).down,
       fun {_ _} f ↦ congrArg ULift.down (x.property (upK.map f))⟩
    let y₀ : LimitObjects R.diagram :=
      ⟨fun k ↦ (y.val (upK.obj k)).down,
       fun {_ _} f ↦ congrArg ULift.down (y.property (upK.map f))⟩
    have hfib₀ : IsInjectivelyFibrant (limitHomDiagram R.diagram x₀ y₀) :=
      limitHomDiagram_injectivelyFibrant hIu hMu_cof.symm hMu_we R.fibrant x₀ y₀
    have hfib1_K : IsInjectivelyFibrant (limitHomDiagram R.diagram x₀ y₀ ⋙ SSet.uliftFunctor.{u + 1, u}) :=
      InjectiveLift.fibrant hfib₀
    have hfib1 : IsInjectivelyFibrant
        (downK ⋙ limitHomDiagram R.diagram x₀ y₀ ⋙ SSet.uliftFunctor.{u + 1, u}) := by
      intro A B f hf
      have hfK : (injectiveCofibrations K _ ⊓ diagramWeakEquivalences K _)
          (Functor.whiskerLeft upK f) :=
        ⟨fun k ↦ hf.1 (upK.obj k), fun k ↦ hf.2 (upK.obj k)⟩
      constructor
      intro a b _
      let tK := Functor.isTerminalConst K (terminalIsTerminal (C := SSet.{u + 1}))
      let tK' := Functor.isTerminalConst (AsSmall.{u + 1} K) (terminalIsTerminal (C := SSet.{u + 1}))
      let sq : CommSq (Functor.whiskerLeft upK a)
          (Functor.whiskerLeft upK f)
          (tK.from _) (tK.from _) := ⟨tK.hom_ext _ _⟩
      obtain ⟨m⟩ := ((hfib1_K _ hfK).sq_hasLift sq).exists_lift
      refine CommSq.HasLift.mk'
        { l := { app := fun ⟨k⟩ ↦ m.l.app k
                 naturality := fun ⟨j⟩ ⟨k⟩ ⟨g⟩ ↦ m.l.naturality g }
          fac_left := by ext ⟨k⟩ : 2; exact NatTrans.congr_app m.fac_left k
          fac_right := tK'.hom_ext _ _ }
    have hfibT : IsInjectivelyFibrant (limitHomDiagram T' (α.obj x) (α.obj y)) :=
      limitHomDiagram_injectivelyFibrant hIu1 hMu1_cof.symm hMu1_we hT'fib (α.obj x) (α.obj y)
    let isoHom : downK ⋙ limitHomDiagram R.diagram x₀ y₀ ⋙ SSet.uliftFunctor.{u + 1, u} ≅
        limitHomDiagram R' x y :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {j k} f ↦ by
        rcases j with ⟨j⟩; rcases k with ⟨k⟩; rcases f with ⟨f⟩
        simp only [Functor.comp_map, Iso.refl_hom, Category.comp_id, Category.id_comp]
        change (SSet.uliftFunctor.{u + 1, u}).map (mapHom (R.diagram.map f) (x₀.property f) (y₀.property f)) =
          mapHom (R'.map (upK.map f)) (x.property (upK.map f)) (y.property (upK.map f))
        rw [mapHom, mapHom, Functor.map_comp, uliftFunctor_map_castHom]
        rfl
    -- `imageLimitHom R' Thom' x y` is a pointwise weak equivalence between two
    -- injectively fibrant diagrams in `Fun(K', SSet.{u+1})`, hence induces a WE on `lim`!
    let repId : InjectiveFibrantReplacement (limitHomDiagram R' x y) :=
      { diagram := limitHomDiagram R' x y
        hom := 𝟙 _
        weakEquivalence := fun _ ↦ (weakEquivalences SSet.{u + 1}).id_mem _
        fibrant := by
          intro A B f hf
          constructor
          intro a b _
          let t' := Functor.isTerminalConst (AsSmall.{u + 1} K) (terminalIsTerminal (C := SSet.{u + 1}))
          let sq : CommSq (a ≫ isoHom.inv) f (t'.from _) (t'.from _) := ⟨t'.hom_ext _ _⟩
          obtain ⟨m⟩ := ((hfib1 f hf).sq_hasLift sq).exists_lift
          exact CommSq.HasLift.mk'
            { l := m.l ≫ isoHom.hom
              fac_left := by rw [← Category.assoc, m.fac_left, Category.assoc, Iso.inv_hom_id,
                Category.comp_id]
              fac_right := t'.hom_ext _ _ } }
    let repT : InjectiveFibrantReplacement (limitHomDiagram R' x y) :=
      { diagram := limitHomDiagram T' (α.obj x) (α.obj y)
        hom := imageLimitHom R' Thom' x y
        weakEquivalence := fun ⟨k⟩ ↦ by
          have hw := hThom_we k
          rw [hMu1_we, enrichedWeakEquivalences_kan] at hw
          exact hw.1 (x.val (upK.obj k)) (y.val (upK.obj k))
        fibrant := hfibT }
    have : IsSmall.{u + 1} SSet.modelCategoryQuillen.I.{u + 1} := KanModelStructure.combinatorial.2.1
    have : IsSmall.{u + 1} SSet.modelCategoryQuillen.J.{u + 1} := KanModelStructure.combinatorial.2.2.1
    have hI_s : SSet.modelCategoryQuillen.I.{u + 1}.rlp = trivialFibrations SSet.{u + 1} := by
      rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
    have hJ_s : SSet.modelCategoryQuillen.J.{u + 1}.rlp = fibrations SSet.{u + 1} :=
      SSet.modelCategoryQuillen.fibrations_eq.symm
    have hl : IsHomotopyLimit (limit.cone (limitHomDiagram R' x y)) := by
      refine ⟨repId, ?_⟩
      have h1 : repId.comparison (limit.cone (limitHomDiagram R' x y)) = 𝟙 _ := by
        apply limit.hom_ext; intro k; simp [repId, InjectiveFibrantReplacement.comparison]
      rw [h1]
      infer_instance
    have h2 : WeakEquivalence (repT.comparison (limit.cone (limitHomDiagram R' x y))) :=
      (isHomotopyLimit_iff_of_injectiveReplacement hI_s hJ_s
        (limit.cone (limitHomDiagram R' x y)) repT).1 hl
    have heq : α.map x y = repT.comparison (limit.cone (limitHomDiagram R' x y)) := by
      apply limit.hom_ext
      intro k
      simp only [α, repT, InjectiveFibrantReplacement.comparison, limitEnrichedLift, originalHomCone,
        limitEnrichedCone, limitEnrichedProjection, imageLimitHom, limit.lift_π,
        Cone.postcompose_obj_π, NatTrans.comp_app]
      rfl
    rw [heq]
    exact (weakEquivalence_iff _).1 h2
  · -- Part 4b: Essential surjectivity of `componentFunctor α` via small subdiagram closure!
    refine ⟨fun z0 ↦ ?_⟩
    let z' : LimitObjects T' := z0
    let zVal (k : K) : Tdiag.obj k := z'.val (upK.obj k)
    have hzProp {j k : K} (m : j ⟶ k) : (Tdiag.map m).obj (zVal j) = zVal k :=
      z'.property (upK.map m)
    have : HasColimitsOfSize.{u, u} (EnrichedCat.{u, u + 1, u} SSet.{u}) :=
      isExcellentModelCategory_kan.{u}.hasColimitsOfSize_enrichedCat
    have : HasColimitsOfSize.{u + 1, u + 1} (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :=
      isExcellentModelCategory_kan.{u + 1}.hasColimitsOfSize_enrichedCat
    have : HasColimitsOfSize.{u, u} (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :=
      hasColimitsOfSizeShrink.{u, u, u + 1, u + 1} _
    -- For each `k : K`, `Tdiag.obj k` is locally Kan, and `(Thom.app k).map a b` is anodyne into
    -- a Kan complex, hence admits a strict relative deformation retraction `(r, H)`.
    have hTkan (k : K) (u v : Tdiag.obj k) : (u ⟶[SSet.{u + 1}] v).KanComplex := by
      have hfib_k : IsFibrant (Tdiag.obj k) := by
        let tK := Functor.isTerminalConst K
          (terminalIsTerminal (C := EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}))
        exact (isFibrant_iff_of_isTerminal ((tK.from Tdiag).app k) terminalIsTerminal).2
          ((fibration_iff _).2 (injectiveFibrations_le_projectiveFibrations K _ _ hTfib k))
      exact isExcellentModelCategory_kan.{u + 1}.isLocallyFibrant_of_isFibrant (Tdiag.obj k) hfib_k u v
    have hRkan (k : K) (a b : R.diagram.obj k) :
        ((L.obj (R.diagram.obj k)).str.Hom (ULift.up a) (ULift.up b)).KanComplex := by
      have hfib_k : IsFibrant (R.diagram.obj k) := by
        let tK := Functor.isTerminalConst K
          (terminalIsTerminal (C := EnrichedCat.{u, u + 1, u} SSet.{u}))
        exact (isFibrant_iff_of_isTerminal ((tK.from R.diagram).app k) terminalIsTerminal).2
          ((fibration_iff _).2 (injectiveFibrations_le_projectiveFibrations K _ _ R.fibrant k))
      have hk : (a ⟶[SSet.{u}] b).KanComplex :=
        isExcellentModelCategory_kan.{u}.isLocallyFibrant_of_isFibrant (R.diagram.obj k) hfib_k a b
      exact (kanComplex_ulift_iff (a ⟶[SSet.{u}] b)).2 hk
    have hanod (k : K) (a b : R.diagram.obj k) :
        anodyneExtensions ((Thom.app k).map (ULift.up a) (ULift.up b)) := by
      have hcof : Cofibration ((Thom.app k).map (ULift.up a) (ULift.up b)) :=
        let := hThom_cof k
        cofibration_hom_of_enrichedCofibration
          isExcellentModelCategory_kan.{u + 1}.allCofibrant
          isExcellentModelCategory_kan.{u + 1}.cofibration_pushoutProduct
          (fun n : ULift.{u + 1} ℕ ↦ (boundary.{u + 1} n.down).ι)
          hIu1 hMu1_cof (Thom.app k) (ULift.up a) (ULift.up b)
      have hwe : WeakEquivalence ((Thom.app k).map (ULift.up a) (ULift.up b)) := by
        have hw := hThom_we k
        rw [hMu1_we, enrichedWeakEquivalences_kan] at hw
        exact (weakEquivalence_iff _).2 (hw.1 (ULift.up a) (ULift.up b))
      exact (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).2
        ⟨(SSet.modelCategoryQuillen.cofibration_iff _).1 hcof, (weakEquivalence_iff _).1 hwe⟩
    choose rRet hrRet HRet hH0 hH1 hHrel using fun k (a b : R.diagram.obj k) ↦
      let := hRkan k a b
      let := hTkan k ((Thom.app k).obj (ULift.up a)) ((Thom.app k).obj (ULift.up b))
      exists_relativeDeformationRetraction_of_anodyne
        ((Thom.app k).map (ULift.up a) (ULift.up b)) (hanod k a b)
    -- For each `k : K`, extract an object `a k : R.obj k` and a `π₀`-isomorphism witness
    -- `(Thom.app k).obj (ULift.up (a k)) ≅ zVal k` in `ComponentCategory (Tdiag.obj k)`.
    have hEss (k : K) : ∃ (ak : R.diagram.obj k)
        (fk : ((Thom.app k).obj (ULift.up ak) ⟶[SSet.{u + 1}] zVal k) _⦋0⦌)
        (gk : (zVal k ⟶[SSet.{u + 1}] (Thom.app k).obj (ULift.up ak)) _⦋0⦌),
        Nonempty (EdgeZigzag
          ((eComp SSet.{u + 1} ((Thom.app k).obj (ULift.up ak)) (zVal k)
              ((Thom.app k).obj (ULift.up ak))).app (op ⦋0⦌) (fk, gk))
          ((eId SSet.{u + 1} ((Thom.app k).obj (ULift.up ak))).app (op ⦋0⦌) PUnit.unit)) ∧
        Nonempty (EdgeZigzag
          ((eComp SSet.{u + 1} (zVal k) ((Thom.app k).obj (ULift.up ak)) (zVal k)).app (op ⦋0⦌) (gk, fk))
          ((eId SSet.{u + 1} (zVal k)).app (op ⦋0⦌) PUnit.unit)) := by
      have hw := hThom_we k
      rw [hMu1_we, enrichedWeakEquivalences_kan] at hw
      obtain ⟨⟨ak⟩, ⟨iso⟩⟩ := hw.2.mem_essImage (SimplicialComponents.of (zVal k))
      obtain ⟨fk, hfk⟩ := homMk_surjective ((Thom.app k).obj (ULift.up ak)) (zVal k) iso.hom
      obtain ⟨gk, hgk⟩ := homMk_surjective (zVal k) ((Thom.app k).obj (ULift.up ak)) iso.inv
      have h1 : π₀.mk ((eComp SSet.{u + 1} _ _ _).app (op ⦋0⦌) (fk, gk)) =
          π₀.mk ((eId SSet.{u + 1} _).app (op ⦋0⦌) PUnit.unit) := by
        have hi := iso.hom_inv_id
        rw [← hfk, ← hgk, homMk_comp] at hi
        exact hi.trans (homMk_id ((Thom.app k).obj (ULift.up ak))).symm
      have h2 : π₀.mk ((eComp SSet.{u + 1} _ _ _).app (op ⦋0⦌) (gk, fk)) =
          π₀.mk ((eId SSet.{u + 1} _).app (op ⦋0⦌) PUnit.unit) := by
        have hi := iso.inv_hom_id
        rw [← hfk, ← hgk, homMk_comp] at hi
        exact hi.trans (homMk_id (zVal k)).symm
      exact ⟨ak, fk, gk, nonempty_edgeZigzag_of_pi0_eq h1, nonempty_edgeZigzag_of_pi0_eq h2⟩
    choose ak fk gk hp1 hp2 using hEss
    let zz1 (k : K) := Classical.choice (hp1 k)
    let zz2 (k : K) := Classical.choice (hp2 k)
    let l1 (k : K) : ℕ := (zz1 k).edges.length
    let l2 (k : K) : ℕ := (zz2 k).edges.length
    -- Map `Option (R.obj k)` into `Tdiag.obj k`, take its `u`-small image `ObjZ k`, and shrink
    -- `ObjZ k` to `IdxZ k : Type u`!
    let objVal (k : K) : Option (R.diagram.obj k) → Tdiag.obj k := fun u ↦ match u with
      | some x => (Thom.app k).obj (ULift.up x)
      | none => zVal k
    have objVal_map {j k : K} (m : j ⟶ k) (u : Option (R.diagram.obj j)) :
        (Tdiag.map m).obj (objVal j u) = objVal k (u.map (R.diagram.map m).obj) := by
      cases u with
      | none => exact hzProp m
      | some x =>
        exact (congrArg (fun g : L.obj (R.diagram.obj j) ⟶ Tdiag.obj k ↦ g.obj (ULift.up x))
          (Thom.naturality m)).symm
    let ObjZ (k : K) : Type (u + 1) := { w : Tdiag.obj k // w ∈ Set.range (objVal k) }
    have hSmallObjZ (k : K) : Small.{u} (ObjZ k) :=
      small_of_surjective (f := Set.rangeFactorization (objVal k)) Set.rangeFactorization_surjective
    let IdxZ (k : K) : Type u := Shrink.{u} (ObjZ k)
    let objZVal (k : K) (u : IdxZ k) : Tdiag.obj k := ((equivShrink.{u} (ObjZ k)).symm u).1
    let inZ (k : K) (x : R.diagram.obj k) : IdxZ k :=
      equivShrink.{u} (ObjZ k) ⟨(Thom.app k).obj (ULift.up x), some x, rfl⟩
    let zIdx (k : K) : IdxZ k :=
      equivShrink.{u} (ObjZ k) ⟨zVal k, none, rfl⟩
    have h_inZ (k : K) (x : R.diagram.obj k) : objZVal k (inZ k x) = (Thom.app k).obj (ULift.up x) :=
      congrArg Subtype.val ((equivShrink.{u} (ObjZ k)).symm_apply_apply _)
    have h_zIdx (k : K) : objZVal k (zIdx k) = zVal k :=
      congrArg Subtype.val ((equivShrink.{u} (ObjZ k)).symm_apply_apply _)
    let mapIdx {j k : K} (m : j ⟶ k) (u : IdxZ j) : IdxZ k :=
      equivShrink.{u} (ObjZ k) ⟨(Tdiag.map m).obj (objZVal j u), by
        obtain ⟨u₀, hu₀⟩ := ((equivShrink.{u} (ObjZ j)).symm u).2
        exact ⟨u₀.map (R.diagram.map m).obj,
          (objVal_map m u₀).symm.trans (congrArg (Tdiag.map m).obj hu₀)⟩⟩
    have h_mapIdx {j k : K} (m : j ⟶ k) (u : IdxZ j) :
        objZVal k (mapIdx m u) = (Tdiag.map m).obj (objZVal j u) :=
      congrArg Subtype.val ((equivShrink.{u} (ObjZ k)).symm_apply_apply _)
    have h_objZVal_inj (k : K) : Function.Injective (objZVal k) := fun u v h ↦
      (equivShrink.{u} (ObjZ k)).symm.injective (Subtype.ext h)
    -- Transport the `ho` witnesses to `objZVal`.
    let fkZ (k : K) : (objZVal k (inZ k (ak k)) ⟶[SSet.{u + 1}] objZVal k (zIdx k)) _⦋0⦌ :=
      (eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
        (h_inZ k (ak k)).symm (h_zIdx k).symm)).app (op ⦋0⦌) (fk k)
    let gkZ (k : K) : (objZVal k (zIdx k) ⟶[SSet.{u + 1}] objZVal k (inZ k (ak k))) _⦋0⦌ :=
      (eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
        (h_zIdx k).symm (h_inZ k (ak k)).symm)).app (op ⦋0⦌) (gk k)
    let e1Z (k : K) (idx : Fin (l1 k)) :
        (objZVal k (inZ k (ak k)) ⟶[SSet.{u + 1}] objZVal k (inZ k (ak k))) _⦋1⦌ :=
      (eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
        (h_inZ k (ak k)).symm (h_inZ k (ak k)).symm)).app (op ⦋1⦌) ((zz1 k).edges.get idx)
    let e2Z (k : K) (idx : Fin (l2 k)) :
        (objZVal k (zIdx k) ⟶[SSet.{u + 1}] objZVal k (zIdx k)) _⦋1⦌ :=
      (eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
        (h_zIdx k).symm (h_zIdx k).symm)).app (op ⦋1⦌) ((zz2 k).edges.get idx)
    -- Evaluate `CatWordStep` terms to actual simplices in `Tdiag`.
    let evalStep {k : K} {u v : IdxZ k} {d : SimplexCategoryᵒᵖ} :=
      evalCatWordStep Thom IdxZ objZVal inZ zIdx mapIdx h_inZ
        h_mapIdx ak l1 l2 fkZ gkZ e1Z e2Z HRet (k := k) (u := u) (v := v) (d := d)
    -- Membership predicate on hom simplices of `Tdiag.obj k`.
    let Mem (k : K) (u v : IdxZ k) (d : SimplexCategoryᵒᵖ)
        (s : (objZVal k u ⟶[SSet.{u + 1}] objZVal k v).obj d) : Prop :=
      s ∈ Set.range (evalStep (k := k) (u := u) (v := v) (d := d))
    have hMem_face (k : K) (u v : IdxZ k) {d e : SimplexCategoryᵒᵖ} (φ : d ⟶ e)
        {s} (hs : Mem k u v d s) : Mem k u v e ((objZVal k u ⟶[SSet.{u + 1}] objZVal k v).map φ s) := by
      rcases hs with ⟨w, rfl⟩
      exact ⟨.face φ w, rfl⟩
    have hMem_id (k : K) (u : IdxZ k) (d : SimplexCategoryᵒᵖ) :
        Mem k u u d ((eId SSet.{u + 1} (objZVal k u)).app d PUnit.unit) :=
      ⟨.id_s k u d, rfl⟩
    have hMem_comp (k : K) (u v w : IdxZ k) (d : SimplexCategoryᵒᵖ)
        {s₁} (h₁ : Mem k u v d s₁) {s₂} (h₂ : Mem k v w d s₂) :
        Mem k u w d ((eComp SSet.{u + 1} (objZVal k u) (objZVal k v) (objZVal k w)).app d (s₁, s₂)) := by
      rcases h₁ with ⟨w₁, rfl⟩
      rcases h₂ with ⟨w₂, rfl⟩
      exact ⟨.comp w₁ w₂, rfl⟩
    have hMem_arrow {j k : K} (m : j ⟶ k) (u v : IdxZ j) (d : SimplexCategoryᵒᵖ)
        {s} (hs : Mem j u v d s) :
        Mem k (mapIdx m u) (mapIdx m v) d
          ((mapHom (Tdiag.map m) (h_mapIdx m u).symm (h_mapIdx m v).symm).app d s) := by
      rcases hs with ⟨w, rfl⟩
      exact ⟨.arrow m w, rfl⟩
    -- Build the `u`-small subdiagram `Zdiag : K ⥤ Cat_{SSet.{u+1}}`.
    let Zhom (k : K) (u v : IdxZ k) : SSet.{u + 1} :=
      { obj := fun d ↦ { s // Mem k u v d s }
        map := fun φ ↦ TypeCat.ofHom fun s ↦ ⟨_, hMem_face k u v φ s.2⟩
        map_id := fun d ↦ by
          ext s; exact ConcreteCategory.congr_hom ((objZVal k u ⟶[SSet.{u + 1}] objZVal k v).map_id d) s.1
        map_comp := fun φ ψ ↦ by
          ext s; exact ConcreteCategory.congr_hom ((objZVal k u ⟶[SSet.{u + 1}] objZVal k v).map_comp φ ψ) s.1 }
    let Zcat (k : K) : EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1} :=
      @EnrichedCat.of SSet.{u + 1} _ _ (ULift.{u + 1, u} (IdxZ k))
        { Hom := fun u v ↦ Zhom k u.down v.down
          id := fun u ↦
            { app := fun d ↦ TypeCat.ofHom fun _ ↦ ⟨_, hMem_id k u.down d⟩
              naturality := fun d e φ ↦ by
                ext x
                exact ConcreteCategory.congr_hom ((eId SSet.{u + 1} (objZVal k u.down)).naturality φ) x }
          comp := fun u v w ↦
            { app := fun d ↦ TypeCat.ofHom fun p ↦ ⟨_, hMem_comp k u.down v.down w.down d p.1.2 p.2.2⟩
              naturality := fun d e φ ↦ by
                ext p
                exact ConcreteCategory.congr_hom
                  ((eComp SSet.{u + 1} (objZVal k u.down) (objZVal k v.down) (objZVal k w.down)).naturality φ)
                  ((p.1.1, p.2.1) : ((_ ⊗ _) : SSet.{u + 1}).obj d) }
          id_comp := fun u v ↦ by
            ext d s
            exact ConcreteCategory.congr_hom
              (NatTrans.congr_app (e_id_comp SSet.{u + 1} (objZVal k u.down) (objZVal k v.down)) d) s.1
          comp_id := fun u v ↦ by
            ext d s
            exact ConcreteCategory.congr_hom
              (NatTrans.congr_app (e_comp_id SSet.{u + 1} (objZVal k u.down) (objZVal k v.down)) d) s.1
          assoc := fun a' b' c' d' ↦ by
            ext d p
            exact ConcreteCategory.congr_hom
              (NatTrans.congr_app (e_assoc SSet.{u + 1} (objZVal k a'.down) (objZVal k b'.down)
                (objZVal k c'.down) (objZVal k d'.down)) d)
              ((p.1.1, (p.2.1.1, p.2.2.1)) : ((_ ⊗ (_ ⊗ _)) : SSet.{u + 1}).obj d) }
    let ZinclObj (k : K) : Zcat k ⟶ Tdiag.obj k :=
      { obj := fun u ↦ objZVal k u.down
        map := fun u v ↦
          { app := fun d ↦ TypeCat.ofHom fun s ↦ s.1
            naturality := fun _ _ _ ↦ rfl }
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ _ ↦ rfl }
    have hZincl_mono (k : K) (u v : Zcat k) (d : SimplexCategoryᵒᵖ) :
        Function.Injective (((ZinclObj k).map u v).app d) := fun _ _ h ↦ Subtype.ext h
    let Zdiag : K ⥤ EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1} :=
      { obj := Zcat
        map := fun {j k} m ↦
          { obj := fun u ↦ ULift.up (mapIdx m u.down)
            map := fun u v ↦
              { app := fun d ↦ TypeCat.ofHom fun s ↦ ⟨_, hMem_arrow m u.down v.down d s.2⟩
                naturality := fun d e φ ↦ by
                  ext s
                  apply Subtype.ext
                  exact ConcreteCategory.congr_hom
                    ((mapHom (Tdiag.map m) (h_mapIdx m u.down).symm (h_mapIdx m v.down).symm).naturality φ) s.1 }
            map_id := fun u ↦ by
              ext d x
              apply Subtype.ext
              have hm := FilteredEnrichedColimits.mapHom_id (Tdiag.map m) (h_mapIdx m u.down).symm
              exact ConcreteCategory.congr_hom (NatTrans.congr_app hm d) x
            map_comp := fun u v w ↦ by
              ext d p
              apply Subtype.ext
              have hm := FilteredEnrichedColimits.mapHom_eComp (Tdiag.map m)
                (h_mapIdx m u.down).symm (h_mapIdx m v.down).symm (h_mapIdx m w.down).symm
              exact ConcreteCategory.congr_hom (NatTrans.congr_app hm d)
                ((p.1.1, p.2.1) : ((_ ⊗ _) : SSet.{u + 1}).obj d) }
        map_id := fun k ↦ by
          have hobj : ∀ u : Zcat k, ULift.up (mapIdx (𝟙 k) u.down) = u := fun u ↦ by
            cases u with
            | up u =>
              apply congrArg ULift.up
              apply h_objZVal_inj k
              rw [h_mapIdx, Tdiag.map_id]
              rfl
          refine EnrichedFunctor.ext SSet.{u + 1} hobj fun u v ↦ ?_
          ext d s
          apply Subtype.ext
          have h1 := mapHom_congr (Tdiag.map_id k) (h_mapIdx (𝟙 k) u.down).symm
            (h_mapIdx (𝟙 k) v.down).symm (congrArg (objZVal k) (congrArg ULift.down (hobj u)).symm)
            (congrArg (objZVal k) (congrArg ULift.down (hobj v)).symm)
          -- Compare underlying simplices in `Tdiag.obj k`.
          have htr : ∀ {u' v' : Zcat k} (hu : u' = u) (hv : v' = v) (t : ((Zcat k).str.Hom u' v').obj d),
              ((eqToHom (congrArg₂ (fun p q : Zcat k ↦ p ⟶[SSet.{u + 1}] q) hu hv)).app d t).1 =
              (eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                (congrArg (objZVal k ∘ ULift.down) hu) (congrArg (objZVal k ∘ ULift.down) hv))).app d t.1 := by
            intro u' v' hu hv t; subst hu hv; rfl
          have htr' := htr (hobj u) (hobj v)
            ⟨(mapHom (Tdiag.map (𝟙 k)) (h_mapIdx (𝟙 k) u.down).symm (h_mapIdx (𝟙 k) v.down).symm).app d s.1,
              hMem_arrow (𝟙 k) u.down v.down d s.2⟩
          have h2 : mapHom (Tdiag.map (𝟙 k)) (h_mapIdx (𝟙 k) u.down).symm (h_mapIdx (𝟙 k) v.down).symm ≫
              eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                (congrArg (objZVal k ∘ ULift.down) (hobj u)) (congrArg (objZVal k ∘ ULift.down) (hobj v))) =
              𝟙 _ := by
            rw [h1]
            change (𝟙 _ ≫ eqToHom _) ≫ eqToHom _ = 𝟙 _
            rw [Category.id_comp, eqToHom_trans, eqToHom_refl]
          exact htr'.trans (ConcreteCategory.congr_hom (NatTrans.congr_app h2 d) s.1)
        map_comp := fun {i j k} m₁ m₂ ↦ by
          have hobj : ∀ u : Zcat i,
              ULift.up (mapIdx (m₁ ≫ m₂) u.down) = ULift.up (mapIdx m₂ (mapIdx m₁ u.down)) := fun u ↦ by
            cases u with
            | up u =>
              apply congrArg ULift.up
              apply h_objZVal_inj k
              rw [h_mapIdx, h_mapIdx, h_mapIdx, Tdiag.map_comp]
              rfl
          refine EnrichedFunctor.ext SSet.{u + 1} hobj fun u v ↦ ?_
          ext d s
          apply Subtype.ext
          have htr : ∀ {u₁ u₂ v₁ v₂ : Zcat k} (hu : u₁ = u₂) (hv : v₁ = v₂)
              (t : ((Zcat k).str.Hom u₁ v₁).obj d),
              ((eqToHom (congrArg₂ (fun p q : Zcat k ↦ p ⟶[SSet.{u + 1}] q) hu hv)).app d t).1 =
              (eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                (congrArg (objZVal k ∘ ULift.down) hu) (congrArg (objZVal k ∘ ULift.down) hv))).app d t.1 := by
            intro u₁ u₂ v₁ v₂ hu hv t; subst hu hv; rfl
          have htr' := htr (hobj u) (hobj v)
            ⟨(mapHom (Tdiag.map (m₁ ≫ m₂)) (h_mapIdx (m₁ ≫ m₂) u.down).symm (h_mapIdx (m₁ ≫ m₂) v.down).symm).app d s.1,
              hMem_arrow (m₁ ≫ m₂) u.down v.down d s.2⟩
          have hcomp := mapHom_comp (Tdiag.map_comp m₁ m₂).symm
            (h_mapIdx m₁ u.down).symm (h_mapIdx m₁ v.down).symm
            (h_mapIdx m₂ (mapIdx m₁ u.down)).symm (h_mapIdx m₂ (mapIdx m₁ v.down)).symm
            ((h_mapIdx (m₁ ≫ m₂) u.down).symm.trans (congrArg (objZVal k ∘ ULift.down) (hobj u)))
            ((h_mapIdx (m₁ ≫ m₂) v.down).symm.trans (congrArg (objZVal k ∘ ULift.down) (hobj v)))
          have h2 : mapHom (Tdiag.map (m₁ ≫ m₂)) (h_mapIdx (m₁ ≫ m₂) u.down).symm
                (h_mapIdx (m₁ ≫ m₂) v.down).symm ≫
              eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                (congrArg (objZVal k ∘ ULift.down) (hobj u))
                (congrArg (objZVal k ∘ ULift.down) (hobj v))) =
              mapHom (Tdiag.map m₁) (h_mapIdx m₁ u.down).symm (h_mapIdx m₁ v.down).symm ≫
              mapHom (Tdiag.map m₂) (h_mapIdx m₂ (mapIdx m₁ u.down)).symm
                (h_mapIdx m₂ (mapIdx m₁ v.down)).symm := by
            rw [hcomp]
            change (Tdiag.map (m₁ ≫ m₂)).map _ _ ≫ eqToHom _ ≫ eqToHom _ = _
            rw [eqToHom_trans]
            rfl
          exact htr'.trans (ConcreteCategory.congr_hom (NatTrans.congr_app h2 d) s.1) }
    -- Inclusion `Zincl : Zdiag ⟶ Tdiag`.
    let Zincl : Zdiag ⟶ Tdiag :=
      { app := ZinclObj
        naturality := fun {j k} m ↦ by
          refine EnrichedFunctor.ext SSet.{u + 1} (fun u ↦ h_mapIdx m u.down) fun u v ↦ ?_
          ext d s
          change (eqToHom (C := SSet.{u + 1}) (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
              (h_mapIdx m u.down) (h_mapIdx m v.down))).app d
            ((mapHom (Tdiag.map m) (h_mapIdx m u.down).symm (h_mapIdx m v.down).symm).app d s.1) = _
          have hc : mapHom (Tdiag.map m) (h_mapIdx m u.down).symm (h_mapIdx m v.down).symm ≫
              eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                (h_mapIdx m u.down) (h_mapIdx m v.down)) =
              (Tdiag.map m).map (objZVal j u.down) (objZVal j v.down) := by
            change ((Tdiag.map m).map _ _ ≫ eqToHom _) ≫ eqToHom _ = _
            rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app hc d) s.1 }
    have h_eId_eqToHom : ∀ {C : EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}} {a b : C} (h : a = b),
        eId SSet.{u + 1} a ≫ eqToHom (congrArg₂ (fun p q : C ↦ p ⟶[SSet.{u + 1}] q) h h) =
        eId SSet.{u + 1} b := by
      intro C a b h; subst h; exact Category.comp_id _
    have h_eComp_eqToHom : ∀ {C : EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}}
        {a a' b b' c c' : C} (ha : a = a') (hb : b = b') (hc : c = c'),
        eComp SSet.{u + 1} a b c ≫ eqToHom (congrArg₂ (fun p q : C ↦ p ⟶[SSet.{u + 1}] q) ha hc) =
        (eqToHom (congrArg₂ (fun p q : C ↦ p ⟶[SSet.{u + 1}] q) ha hb) ⊗ₘ
          eqToHom (congrArg₂ (fun p q : C ↦ p ⟶[SSet.{u + 1}] q) hb hc)) ≫
        eComp SSet.{u + 1} a' b' c' := by
      intro C a a' b b' c c' ha hb hc; subst ha hb hc; simp
    -- Unit `Zunit : R.diagram ⋙ L ⟶ Zdiag` with `Zunit ≫ Zincl = Thom`.
    let Zunit : R.diagram ⋙ L ⟶ Zdiag :=
      { app := fun k ↦
          { obj := fun x ↦ ULift.up (inZ k x.down)
            map := fun x y ↦
              { app := fun d ↦ TypeCat.ofHom fun s ↦ ⟨_, ⟨.base k x.down y.down d s.down, rfl⟩⟩
                naturality := fun d e φ ↦ by
                  ext s
                  apply Subtype.ext
                  exact ConcreteCategory.congr_hom
                    (((Thom.app k).map x y ≫ eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                      (h_inZ k x.down).symm (h_inZ k y.down).symm)).naturality φ) s }
            map_id := fun x ↦ by
              cases x with
              | up x =>
                ext d t
                apply Subtype.ext
                have hid := (Thom.app k).map_id (ULift.up x)
                have htr := h_eId_eqToHom (h_inZ k x).symm
                have htot := congrArg (· ≫ eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                  (h_inZ k x).symm (h_inZ k x).symm)) hid
                rw [Category.assoc] at htot
                exact ConcreteCategory.congr_hom (NatTrans.congr_app (htot.trans htr) d) t
            map_comp := fun x y w ↦ by
              cases x with
              | up x =>
                cases y with
                | up y =>
                  cases w with
                  | up w =>
                    ext d p
                    apply Subtype.ext
                    have hmc := (Thom.app k).map_comp (ULift.up x) (ULift.up y) (ULift.up w)
                    have htr := h_eComp_eqToHom (h_inZ k x).symm (h_inZ k y).symm (h_inZ k w).symm
                    have htot := congrArg (· ≫ eqToHom (congrArg₂ (fun a b : Tdiag.obj k ↦ a ⟶[SSet.{u + 1}] b)
                      (h_inZ k x).symm (h_inZ k w).symm)) hmc
                    rw [Category.assoc, Category.assoc, htr, tensorHom_comp_tensorHom_assoc] at htot
                    exact ConcreteCategory.congr_hom (NatTrans.congr_app htot d) p }
        naturality := fun {j k} m ↦ by
          have hobj : ∀ x : L.obj (R.diagram.obj j),
              ULift.up (inZ k ((R.diagram.map m).obj x.down)) = ULift.up (mapIdx m (inZ j x.down)) := fun x ↦ by
            cases x with
            | up x =>
              apply congrArg ULift.up
              apply h_objZVal_inj k
              rw [h_inZ, h_mapIdx, h_inZ]
              exact congrArg (fun g : L.obj (R.diagram.obj j) ⟶ Tdiag.obj k ↦ g.obj (ULift.up x))
                (Thom.naturality m)
          refine EnrichedFunctor.ext SSet.{u + 1} hobj fun x y ↦ ?_
          ext d s
          apply Subtype.ext
          have htr : ∀ {u₁ u₂ v₁ v₂ : Zcat k} (hu : u₁ = u₂) (hv : v₁ = v₂)
              (t : ((Zcat k).str.Hom u₁ v₁).obj d),
              ((eqToHom (congrArg₂ (fun p q : Zcat k ↦ p ⟶[SSet.{u + 1}] q) hu hv)).app d t).1 =
              (eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                (congrArg (objZVal k ∘ ULift.down) hu) (congrArg (objZVal k ∘ ULift.down) hv))).app d t.1 := by
            intro u₁ u₂ v₁ v₂ hu hv t; subst hu hv; rfl
          have htr' := htr (hobj x) (hobj y)
            ⟨evalStep (.base k ((R.diagram.map m).obj x.down) ((R.diagram.map m).obj y.down) d
              ((((L.map (R.diagram.map m)).map x y).app d s).down)), ⟨_, rfl⟩⟩
          have hnat_obj (z : L.obj (R.diagram.obj j)) :
              (Thom.app j ≫ Tdiag.map m).obj z = (Thom.app k).obj ((L.map (R.diagram.map m)).obj z) :=
            congrArg (fun g : L.obj (R.diagram.obj j) ⟶ Tdiag.obj k ↦ g.obj z) (Thom.naturality m).symm
          have hc1 : (Thom.app k).obj ((L.map (R.diagram.map m)).obj x) =
              objZVal k (mapIdx m (inZ j x.down)) :=
            (h_inZ k ((R.diagram.map m).obj x.down)).symm.trans (congrArg (objZVal k ∘ ULift.down) (hobj x))
          have hc2 : (Thom.app k).obj ((L.map (R.diagram.map m)).obj y) =
              objZVal k (mapIdx m (inZ j y.down)) :=
            (h_inZ k ((R.diagram.map m).obj y.down)).symm.trans (congrArg (objZVal k ∘ ULift.down) (hobj y))
          have hnat := mapHom_comp (Thom.naturality m) (a := x) (b := y) rfl rfl hc1 hc2
            ((hnat_obj x).trans hc1) ((hnat_obj y).trans hc2)
          have hnat2 := mapHom_comp (rfl : Thom.app j ≫ Tdiag.map m = _) (a := x) (b := y)
            (h_inZ j x.down).symm (h_inZ j y.down).symm
            (h_mapIdx m (inZ j x.down)).symm (h_mapIdx m (inZ j y.down)).symm
            ((hnat_obj x).trans hc1) ((hnat_obj y).trans hc2)
          have h2 : ((L.map (R.diagram.map m)).map x y ≫ (Thom.app k).map _ _ ≫
                eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                  (h_inZ k ((R.diagram.map m).obj x.down)).symm (h_inZ k ((R.diagram.map m).obj y.down)).symm)) ≫
                eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                  (congrArg (objZVal k ∘ ULift.down) (hobj x)) (congrArg (objZVal k ∘ ULift.down) (hobj y))) =
              ((Thom.app j).map x y ≫ eqToHom (congrArg₂ (fun p q : Tdiag.obj j ↦ p ⟶[SSet.{u + 1}] q)
                  (h_inZ j x.down).symm (h_inZ j y.down).symm)) ≫
                mapHom (Tdiag.map m) (h_mapIdx m (inZ j x.down)).symm (h_mapIdx m (inZ j y.down)).symm := by
            have he := hnat.trans hnat2.symm
            change mapHom (L.map (R.diagram.map m)) rfl rfl ≫ mapHom (Thom.app k) hc1 hc2 =
              mapHom (Thom.app j) _ _ ≫ mapHom (Tdiag.map m) _ _ at he
            simp only [mapHom, castHom, Category.assoc, eqToHom_trans] at he ⊢
            exact he
          exact htr'.trans (ConcreteCategory.congr_hom (NatTrans.congr_app h2 d) s) }
    have hZunit_incl : Zunit ≫ Zincl = Thom := by
      ext k : 2
      refine EnrichedFunctor.ext SSet.{u + 1} (fun x ↦ h_inZ k x.down) fun x y ↦ ?_
      ext d s
      change (eqToHom (C := SSet.{u + 1}) _).app d ((eqToHom (C := SSet.{u + 1}) _).app d (((Thom.app k).map x y).app d s)) = _
      have hc : eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
            (h_inZ k x.down).symm (h_inZ k y.down).symm) ≫
          eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
            (h_inZ k x.down) (h_inZ k y.down)) = 𝟙 _ := by
        rw [eqToHom_trans, eqToHom_refl]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hc d) (((Thom.app k).map x y).app d s)
    -- `Zunit` is a pointwise DK-equivalence!
    have hZunit_we (k : K) : enrichedWeakEquivalences SSet.{u + 1} (Zunit.app k) := by
      rw [enrichedWeakEquivalences_kan]
      constructor
      · -- Homwise WE: strict simplicial deformation retraction `(rRet, HRet)` restricts to `Zhom`!
        intro ⟨x⟩ ⟨y⟩
        let eXY := eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
          (h_inZ k x) (h_inZ k y))
        let rZ : Zhom k (inZ k x) (inZ k y) ⟶ ((L.obj (R.diagram.obj k)).str.Hom (ULift.up x) (ULift.up y)) :=
          { app := fun d ↦ TypeCat.ofHom fun s ↦ (rRet k x y).app d (eXY.app d s.1)
            naturality := fun d e φ ↦ by
              ext s
              exact ConcreteCategory.congr_hom ((eXY ≫ rRet k x y).naturality φ) s.1 }
        let HZ : Zhom k (inZ k x) (inZ k y) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ Zhom k (inZ k x) (inZ k y) :=
          { app := fun d ↦ TypeCat.ofHom fun p ↦
              ⟨(eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                  (h_inZ k x).symm (h_inZ k y).symm)).app d
                ((HRet k x y).app d (eXY.app d p.1.1, p.2)), by
                rcases p.1.2 with ⟨w, hw⟩
                refine ⟨.path k x y (stdSimplex.objEquiv p.2) w, ?_⟩
                change (eqToHom (C := SSet.{u + 1}) _).app d
                  ((HRet k x y).app d (eXY.app d (evalStep w), stdSimplex.objEquiv.symm (stdSimplex.objEquiv p.2))) = _
                rw [hw, Equiv.symm_apply_apply]⟩
            naturality := fun d e φ ↦ by
              ext p
              exact ConcreteCategory.congr_hom
                (((eXY ▷ (Δ[1] : SSet.{u + 1})) ≫ HRet k x y ≫
                  eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                    (h_inZ k x).symm (h_inZ k y).symm)).naturality φ)
                ((p.1.1, p.2) : ((_ ⊗ _) : SSet.{u + 1}).obj d) }
        apply simplicialGeometricWeakEquivalences_of_homotopyInverse
        refine hasSimplicialHomotopyInverse_of_strictRetraction _ rZ ?_ HZ ?_ ?_
        · ext d s
          cases s with
          | up s =>
            let s' : ((L.obj (R.diagram.obj k)).str.Hom (ULift.up x) (ULift.up y)).obj d := ULift.up s
            have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hrRet k x y) d) s'
            have hc : eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                  (h_inZ k x).symm (h_inZ k y).symm) ≫ eXY = 𝟙 _ := by
              rw [eqToHom_trans, eqToHom_refl]
            have h2 : eXY.app d ((eqToHom (C := SSet.{u + 1}) _).app d
                (((Thom.app k).map (ULift.up x) (ULift.up y)).app d s')) =
                ((Thom.app k).map (ULift.up x) (ULift.up y)).app d s' :=
              ConcreteCategory.congr_hom (NatTrans.congr_app hc d) _
            change (rRet k x y).app d (eXY.app d ((eqToHom (C := SSet.{u + 1}) _).app d
              (((Thom.app k).map (ULift.up x) (ULift.up y)).app d s'))) = s'
            rw [h2]
            exact h1
        · ext d s
          apply Subtype.ext
          have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app (hH0 k x y) d) (eXY.app d s.1)
          change (eqToHom (C := SSet.{u + 1}) _).app d ((HRet k x y).app d (eXY.app d s.1, _)) = _
          exact congrArg ((eqToHom (C := SSet.{u + 1}) _).app d) h0
        · ext d s
          apply Subtype.ext
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hH1 k x y) d) (eXY.app d s.1)
          have hc : eXY ≫ eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                (h_inZ k x).symm (h_inZ k y).symm) = 𝟙 _ := by
            rw [eqToHom_trans, eqToHom_refl]
          change (eqToHom (C := SSet.{u + 1}) _).app d ((HRet k x y).app d (eXY.app d s.1, _)) = s.1
          exact (congrArg ((eqToHom (C := SSet.{u + 1}) _).app d) h1).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app hc d) s.1)
      · -- Essential surjectivity on `ComponentCategory (Zcat k)`: every object is either `inZ k x`
        -- or `zIdx k`, and `ho_f, ho_g, ho_e1, ho_e2` witness `inZ k (ak k) ≅ zIdx k` in `Zcat k`!
        refine ⟨fun u ↦ ?_⟩
        cases u with
        | up u =>
        obtain ⟨u₀, hu₀⟩ := ((equivShrink.{u} (ObjZ k)).symm u).2
        cases u₀ with
        | some x =>
          have hu : inZ k x = u := h_objZVal_inj k ((h_inZ k x).trans hu₀)
          exact ⟨SimplicialComponents.of (ULift.up x), ⟨eqToIso (congrArg (fun t ↦ SimplicialComponents.of (ULift.up t)) hu)⟩⟩
        | none =>
          have hu : zIdx k = u := h_objZVal_inj k ((h_zIdx k).trans hu₀)
          subst hu
          let fZ : (Zhom k (inZ k (ak k)) (zIdx k)) _⦋0⦌ := ⟨_, ⟨.ho_f k, rfl⟩⟩
          let gZ : (Zhom k (zIdx k) (inZ k (ak k))) _⦋0⦌ := ⟨_, ⟨.ho_g k, rfl⟩⟩
          have h1Z : homMk (C := Zcat k) (x := ULift.up (inZ k (ak k))) (y := ULift.up (zIdx k)) fZ ≫
              homMk (C := Zcat k) (x := ULift.up (zIdx k)) (y := ULift.up (inZ k (ak k))) gZ =
              𝟙 (SimplicialComponents.of (C := Zcat k) (ULift.up (inZ k (ak k)))) := by
            rw [homMk_comp, ← homMk_id]
            -- Transport the `EdgeZigzag` `zz1 k` via `eqToHom` to `objZVal k (inZ k (ak k))`.
            let P1 (d : SimplexCategoryᵒᵖ) (s : ((Thom.app k).obj (ULift.up (ak k)) ⟶[SSet.{u + 1}]
                (Thom.app k).obj (ULift.up (ak k))).obj d) : Prop :=
              Mem k (inZ k (ak k)) (inZ k (ak k)) d
                ((eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                  (h_inZ k (ak k)).symm (h_inZ k (ak k)).symm)).app d s)
            have hP1_face : ∀ {d e} (φ : d ⟶ e) {s}, P1 d s →
                P1 e (((Thom.app k).obj (ULift.up (ak k)) ⟶[SSet.{u + 1}]
                  (Thom.app k).obj (ULift.up (ak k))).map φ s) := by
              intro d e φ s hs
              have hnat : (eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                  (h_inZ k (ak k)).symm (h_inZ k (ak k)).symm)).app e
                  (((Thom.app k).obj (ULift.up (ak k)) ⟶[SSet.{u + 1}]
                    (Thom.app k).obj (ULift.up (ak k))).map φ s) =
                  (objZVal k (inZ k (ak k)) ⟶[SSet.{u + 1}] objZVal k (inZ k (ak k))).map φ
                    ((eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                      (h_inZ k (ak k)).symm (h_inZ k (ak k)).symm)).app d s) :=
                ConcreteCategory.congr_hom
                  ((eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                    (h_inZ k (ak k)).symm (h_inZ k (ak k)).symm)).naturality φ) s
              change Mem k (inZ k (ak k)) (inZ k (ak k)) e _
              rw [hnat]
              exact hMem_face k (inZ k (ak k)) (inZ k (ak k)) φ hs
            have hfg_eq : (eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                  (h_inZ k (ak k)).symm (h_inZ k (ak k)).symm)).app (op ⦋0⦌)
                ((eComp SSet.{u + 1} ((Thom.app k).obj (ULift.up (ak k))) (zVal k)
                  ((Thom.app k).obj (ULift.up (ak k)))).app (op ⦋0⦌) (fk k, gk k)) =
                ((eComp SSet.{u + 1} (objZVal k (inZ k (ak k))) (objZVal k (zIdx k))
                  (objZVal k (inZ k (ak k)))).app (op ⦋0⦌) (fZ.1, gZ.1)) :=
              ConcreteCategory.congr_hom
                (NatTrans.congr_app (h_eComp_eqToHom (h_inZ k (ak k)).symm (h_zIdx k).symm (h_inZ k (ak k)).symm)
                  (op ⦋0⦌))
                ((fk k, gk k) : ((_ ⊗ _) : SSet.{u + 1}).obj (op ⦋0⦌))
            have hid_eq : (eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                  (h_inZ k (ak k)).symm (h_inZ k (ak k)).symm)).app (op ⦋0⦌)
                ((eId SSet.{u + 1} ((Thom.app k).obj (ULift.up (ak k)))).app (op ⦋0⦌) PUnit.unit) =
                (eId SSet.{u + 1} (objZVal k (inZ k (ak k)))).app (op ⦋0⦌) PUnit.unit :=
              ConcreteCategory.congr_hom
                (NatTrans.congr_app (h_eId_eqToHom (h_inZ k (ak k)).symm) (op ⦋0⦌)) PUnit.unit
            have hmem_fg : P1 (op ⦋0⦌) _ := hfg_eq.symm ▸ hMem_comp k _ _ _ (op ⦋0⦌) fZ.2 gZ.2
            have hmem_id : P1 (op ⦋0⦌) _ := hid_eq.symm ▸ hMem_id k _ (op ⦋0⦌)
            have hmem_zz : ∀ e ∈ (zz1 k).edges, P1 (op ⦋1⦌) e := fun e he ↦ by
              obtain ⟨idx, rfl⟩ := List.mem_iff_get.1 he
              exact ⟨.ho_e1 k idx, rfl⟩
            have hpi := pi0_mk_eq_of_edgeZigzag_subset P1 hP1_face (zz1 k) hmem_fg hmem_id hmem_zz
            let H1 : SSet.{u + 1} := (Thom.app k).obj (ULift.up (ak k)) ⟶[SSet.{u + 1}] (Thom.app k).obj (ULift.up (ak k))
            let φ1 : ({ obj := fun d ↦ { w // P1 d w }
                        map := fun φ ↦ TypeCat.ofHom fun w ↦ ⟨_, hP1_face φ w.2⟩
                        map_id := fun d ↦ by ext w; exact ConcreteCategory.congr_hom (H1.map_id d) w.1
                        map_comp := fun φ ψ ↦ by ext w; exact ConcreteCategory.congr_hom (H1.map_comp φ ψ) w.1 } : SSet.{u + 1}) ⟶
                Zhom k (inZ k (ak k)) (inZ k (ak k)) :=
              { app := fun d ↦ TypeCat.ofHom fun w ↦ ⟨_, w.2⟩
                naturality := fun d e φ ↦ by
                  ext w
                  exact ConcreteCategory.congr_hom
                    ((eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                      (h_inZ k (ak k)).symm (h_inZ k (ak k)).symm)).naturality φ) w.1 }
            have hmap := congrArg (mapπ₀ φ1) hpi
            rw [mapπ₀_mk, mapπ₀_mk] at hmap
            change π₀.mk (X := Zhom k (inZ k (ak k)) (inZ k (ak k))) _ = π₀.mk _
            exact (congrArg π₀.mk (Subtype.ext hfg_eq.symm)).trans
              (hmap.trans (congrArg π₀.mk (Subtype.ext hid_eq)))
          have h2Z : homMk (C := Zcat k) (x := ULift.up (zIdx k)) (y := ULift.up (inZ k (ak k))) gZ ≫
              homMk (C := Zcat k) (x := ULift.up (inZ k (ak k))) (y := ULift.up (zIdx k)) fZ =
              𝟙 (SimplicialComponents.of (C := Zcat k) (ULift.up (zIdx k))) := by
            rw [homMk_comp, ← homMk_id]
            let P2 (d : SimplexCategoryᵒᵖ) (s : (zVal k ⟶[SSet.{u + 1}] zVal k).obj d) : Prop :=
              Mem k (zIdx k) (zIdx k) d
                ((eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                  (h_zIdx k).symm (h_zIdx k).symm)).app d s)
            have hP2_face : ∀ {d e} (φ : d ⟶ e) {s}, P2 d s →
                P2 e ((zVal k ⟶[SSet.{u + 1}] zVal k).map φ s) := by
              intro d e φ s hs
              have hnat : (eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                  (h_zIdx k).symm (h_zIdx k).symm)).app e ((zVal k ⟶[SSet.{u + 1}] zVal k).map φ s) =
                  (objZVal k (zIdx k) ⟶[SSet.{u + 1}] objZVal k (zIdx k)).map φ
                    ((eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                      (h_zIdx k).symm (h_zIdx k).symm)).app d s) :=
                ConcreteCategory.congr_hom
                  ((eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                    (h_zIdx k).symm (h_zIdx k).symm)).naturality φ) s
              change Mem k (zIdx k) (zIdx k) e _
              rw [hnat]
              exact hMem_face k (zIdx k) (zIdx k) φ hs
            have hgf_eq : (eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                  (h_zIdx k).symm (h_zIdx k).symm)).app (op ⦋0⦌)
                ((eComp SSet.{u + 1} (zVal k) ((Thom.app k).obj (ULift.up (ak k))) (zVal k)).app (op ⦋0⦌) (gk k, fk k)) =
                ((eComp SSet.{u + 1} (objZVal k (zIdx k)) (objZVal k (inZ k (ak k)))
                  (objZVal k (zIdx k))).app (op ⦋0⦌) (gZ.1, fZ.1)) :=
              ConcreteCategory.congr_hom
                (NatTrans.congr_app (h_eComp_eqToHom (h_zIdx k).symm (h_inZ k (ak k)).symm (h_zIdx k).symm)
                  (op ⦋0⦌))
                ((gk k, fk k) : ((_ ⊗ _) : SSet.{u + 1}).obj (op ⦋0⦌))
            have hid_eq : (eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                  (h_zIdx k).symm (h_zIdx k).symm)).app (op ⦋0⦌)
                ((eId SSet.{u + 1} (zVal k)).app (op ⦋0⦌) PUnit.unit) =
                (eId SSet.{u + 1} (objZVal k (zIdx k))).app (op ⦋0⦌) PUnit.unit :=
              ConcreteCategory.congr_hom
                (NatTrans.congr_app (h_eId_eqToHom (h_zIdx k).symm) (op ⦋0⦌)) PUnit.unit
            have hmem_gf : P2 (op ⦋0⦌) _ := hgf_eq.symm ▸ hMem_comp k _ _ _ (op ⦋0⦌) gZ.2 fZ.2
            have hmem_id : P2 (op ⦋0⦌) _ := hid_eq.symm ▸ hMem_id k _ (op ⦋0⦌)
            have hmem_zz : ∀ e ∈ (zz2 k).edges, P2 (op ⦋1⦌) e := fun e he ↦ by
              obtain ⟨idx, rfl⟩ := List.mem_iff_get.1 he
              exact ⟨.ho_e2 k idx, rfl⟩
            have hpi := pi0_mk_eq_of_edgeZigzag_subset P2 hP2_face (zz2 k) hmem_gf hmem_id hmem_zz
            let H2 : SSet.{u + 1} := zVal k ⟶[SSet.{u + 1}] zVal k
            let φ2 : ({ obj := fun d ↦ { w // P2 d w }
                        map := fun φ ↦ TypeCat.ofHom fun w ↦ ⟨_, hP2_face φ w.2⟩
                        map_id := fun d ↦ by ext w; exact ConcreteCategory.congr_hom (H2.map_id d) w.1
                        map_comp := fun φ ψ ↦ by ext w; exact ConcreteCategory.congr_hom (H2.map_comp φ ψ) w.1 } : SSet.{u + 1}) ⟶
                Zhom k (zIdx k) (zIdx k) :=
              { app := fun d ↦ TypeCat.ofHom fun w ↦ ⟨_, w.2⟩
                naturality := fun d e φ ↦ by
                  ext w
                  exact ConcreteCategory.congr_hom
                    ((eqToHom (congrArg₂ (fun p q : Tdiag.obj k ↦ p ⟶[SSet.{u + 1}] q)
                      (h_zIdx k).symm (h_zIdx k).symm)).naturality φ) w.1 }
            have hmap := congrArg (mapπ₀ φ2) hpi
            rw [mapπ₀_mk, mapπ₀_mk] at hmap
            change π₀.mk (X := Zhom k (zIdx k) (zIdx k)) _ = π₀.mk _
            exact (congrArg π₀.mk (Subtype.ext hgf_eq.symm)).trans
              (hmap.trans (congrArg π₀.mk (Subtype.ext hid_eq)))
          exact ⟨SimplicialComponents.of (C := L.obj (R.diagram.obj k)) (ULift.up (ak k)),
            ⟨⟨homMk (C := Zcat k) fZ, homMk (C := Zcat k) gZ, h1Z, h2Z⟩⟩⟩
    -- Shrink `Zdiag` to `Zsmall : K ⥤ Cat_{SSet.{u}}`, take an injectively fibrant replacement
    -- `q : Zsmall ⟶ Zfib` in `Fun(K, Cat_{SSet.{u}})`, and extend `Zsmall ⋙ L ≅ Zdiag ⟶ Tdiag`
    -- along `q_L`!
    have hSmallZcat (k : K) : Small.{u} (Zdiag.obj k) :=
      ⟨IdxZ k, ⟨Equiv.ulift⟩⟩
    have hSmallZhom (k : K) (u v : Zdiag.obj k) : FunctorToTypes.Small.{u} (u ⟶[SSet.{u + 1}] v) :=
      fun d ↦ small_of_surjective
        (f := Set.rangeFactorization (evalStep (k := k) (u := u.down) (v := v.down) (d := d)))
        Set.rangeFactorization_surjective
    let Zsmall : K ⥤ EnrichedCat.{u, u + 1, u} SSet.{u} := shrinkDiagram Zdiag
    let eZ : Zsmall ⋙ L ≅ Zdiag := shrinkDiagramIso Zdiag
    -- Injective model structure on `K ⥤ Cat_{SSet.{u}}` to factor `Zsmall ⟶ ⊤`.
    have hLP0 : IsLocallyPresentable.{u} (EnrichedCat.{u, u + 1, u} SSet.{u}) :=
      isExcellentModelCategory_kan.{u}.isLocallyPresentable_enrichedCat
    let I₀ := sourceCofibrationGenerators (fun n : ULift.{u} ℕ ↦ (boundary.{u} n.down).ι)
    have : IsSmall.{u} I₀ := enrichedGenerators_small.{u, u, u + 1, u} _ _ _
    obtain ⟨J₀, _, hJ₀⟩ := isExcellentModelCategory_kan.{u}.exists_enrichedModel.choose_spec.2.2.2.1
    have hI₀' : I₀.rlp = trivialFibrations (EnrichedCat.{u, u + 1, u} SSet.{u}) := by
      rw [← rlp_weakSaturation.{u}, ← hMu_cof, cofibrations_rlp]
    have hJ₀' : J₀.rlp = fibrations (EnrichedCat.{u, u + 1, u} SSet.{u}) := by
      rw [← rlp_weakSaturation.{u}, ← hJ₀, trivialCofibrations_rlp]
    obtain ⟨Minj0, _, _, _, _, hcof0, hwe0, hfib0, _, _, _⟩ :=
      exists_injectiveDiagramModelCategory K (EnrichedCat.{u, u + 1, u} SSet.{u}) I₀ J₀ hI₀' hJ₀'
    let term0 := Functor.isTerminalConst K
      (terminalIsTerminal (C := EnrichedCat.{u, u + 1, u} SSet.{u}))
    let fac0 :=
      letI := Minj0
      factorizationData (trivialCofibrations (K ⥤ EnrichedCat.{u, u + 1, u} SSet.{u}))
        (fibrations (K ⥤ EnrichedCat.{u, u + 1, u} SSet.{u}))
        (term0.from Zsmall)
    let Zfib : K ⥤ EnrichedCat.{u, u + 1, u} SSet.{u} := fac0.Z
    let q : Zsmall ⟶ Zfib := fac0.i
    have hq_cof : ∀ k, enrichedCofibrations SSet.{u} (q.app k) := fun k ↦ by
      have hi : injectiveCofibrations K _ fac0.i := by
        let := Minj0; rw [← hcof0]; exact fac0.hi.1
      exact isExcellentModelCategory_kan.{u}.enrichedModel_cofibrations ▸ hi k
    have hq_we : ∀ k, weakEquivalences (EnrichedCat.{u, u + 1, u} SSet.{u}) (q.app k) := fun k ↦ by
      have hi : diagramWeakEquivalences K _ fac0.i := by
        let := Minj0; rw [← hwe0]; exact fac0.hi.2
      exact hi k
    have hZfib_fib : IsInjectivelyFibrant Zfib := by
      have hp : injectiveFibrations K _ fac0.p := by
        let := Minj0; rw [← hfib0]; exact fac0.hp
      change injectiveFibrations K _ (term0.from Zfib)
      rwa [term0.hom_ext (term0.from Zfib) fac0.p]
    -- Extend `eZ.hom ≫ Zincl : Zsmall ⋙ L ⟶ Tdiag` along `q ▷ L : Zsmall ⋙ L ⟶ Zfib ⋙ L`!
    let qL : Zsmall ⋙ L ⟶ Zfib ⋙ L := Functor.whiskerRight q L
    have hqL_triv : (injectiveCofibrations K _ ⊓ diagramWeakEquivalences K _) qL :=
      ⟨fun k ↦ isExcellentModelCategory_kan.{u + 1}.enrichedModel_cofibrations.symm ▸
          cofibrations_ssetChangeBaseLift.{u, u + 1} (hq_cof k),
       fun k ↦ by
          rw [hMu1_we]
          change enrichedWeakEquivalences SSet.{u + 1} (L.map (q.app k))
          rw [enrichedWeakEquivalences_ssetChangeBaseLift_iff, ← hMu_we]
          exact hq_we k⟩
    let termT := Functor.isTerminalConst K
      (terminalIsTerminal (C := EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}))
    let sqExt : CommSq (eZ.hom ≫ Zincl) qL (termT.from Tdiag) (termT.from (Zfib ⋙ L)) :=
      ⟨termT.hom_ext _ _⟩
    obtain ⟨mExt⟩ := ((hTfib qL hqL_triv).sq_hasLift sqExt).exists_lift
    let gExt : Zfib ⋙ L ⟶ Tdiag := mExt.l
    have hgExt : qL ≫ gExt = eZ.hom ≫ Zincl := mExt.fac_left
    -- Pull back `Zunit ≫ eZ.inv : R.diagram ⋙ L ⟶ Zsmall ⋙ L` along `fullyFaithful_ssetChangeBaseLift`
    -- to a pointwise weak equivalence `u0 : R.diagram ⟶ Zsmall`, so `u0 ≫ q : R.diagram ⟶ Zfib`
    -- is a pointwise WE between injectively fibrant diagrams in `Fun(K, Cat_{SSet.{u}})`, hence
    -- induces a DK-equivalence `limitEnriched R.diagram ⟶ limitEnriched Zfib`!
    let ffL := fullyFaithful_ssetChangeBaseLift.{u, u + 1}
    let u0 : R.diagram ⟶ Zsmall :=
      { app := fun k ↦ ffL.preimage ((Zunit ≫ eZ.inv).app k)
        naturality := fun {j k} m ↦ by
          apply ffL.map_injective
          rw [Functor.map_comp, Functor.map_comp, ffL.map_preimage, ffL.map_preimage]
          exact (Zunit ≫ eZ.inv).naturality m }
    have hu0_map : Functor.whiskerRight u0 L = Zunit ≫ eZ.inv := by
      ext k : 2; exact ffL.map_preimage _
    have huq_we (k : K) : weakEquivalences (EnrichedCat.{u, u + 1, u} SSet.{u}) ((u0 ≫ q).app k) := by
      have hu0_k : weakEquivalences (EnrichedCat.{u, u + 1, u} SSet.{u}) (u0.app k) := by
        rw [hMu_we, ← enrichedWeakEquivalences_ssetChangeBaseLift_iff.{u, u + 1}]
        change enrichedWeakEquivalences SSet.{u + 1} (L.map (ffL.preimage ((Zunit ≫ eZ.inv).app k)))
        rw [ffL.map_preimage, ← hMu1_we]
        have h1 : weakEquivalences _ (Zunit.app k) := hMu1_we.symm ▸ hZunit_we k
        have h2 : weakEquivalences _ (eZ.inv.app k) := mem_weakEquivalences _
        exact (weakEquivalences _).comp_mem _ _ h1 h2
      exact (weakEquivalences _).comp_mem _ _ hu0_k (hq_we k)
    -- `limitEnriched R.diagram ⟶ limitEnriched Zfib` is a weak equivalence in `Cat_{SSet.{u}}`.
    let repR_id : InjectiveFibrantReplacement R.diagram :=
      { diagram := R.diagram, hom := 𝟙 _, weakEquivalence := fun _ ↦ (weakEquivalences _).id_mem _,
        fibrant := R.fibrant }
    let repR_Z : InjectiveFibrantReplacement R.diagram :=
      { diagram := Zfib, hom := u0 ≫ q, weakEquivalence := huq_we, fibrant := hZfib_fib }
    have hlim_id : IsHomotopyLimit (limit.cone R.diagram) := by
      refine ⟨repR_id, ?_⟩
      have h1 : repR_id.comparison (limit.cone R.diagram) = 𝟙 _ := by
        apply limit.hom_ext; intro k; simp [repR_id, InjectiveFibrantReplacement.comparison]
      rw [h1]; infer_instance
    have hlim_Z : WeakEquivalence (repR_Z.comparison (limit.cone R.diagram)) :=
      (isHomotopyLimit_iff_of_injectiveReplacement hI₀' hJ₀' (limit.cone R.diagram) repR_Z).1 hlim_id
    let β0 : limitEnriched R.diagram ⟶ limitEnriched Zfib :=
      limitEnrichedLift Zfib ((Cone.postcompose (u0 ≫ q)).obj (limitEnrichedCone R.diagram))
    have hβ0_we : enrichedWeakEquivalences SSet.{u} β0 := by
      let i1 := (limit.isLimit R.diagram).conePointUniqueUpToIso (limitEnrichedIsLimit R.diagram)
      let i2 := (limit.isLimit Zfib).conePointUniqueUpToIso (limitEnrichedIsLimit Zfib)
      have heq : i1.inv ≫ repR_Z.comparison (limit.cone R.diagram) ≫ i2.hom = β0 := by
        apply (limitEnrichedIsLimit Zfib).hom_ext
        intro k
        rw [Category.assoc, Category.assoc]
        erw [IsLimit.conePointUniqueUpToIso_hom_comp]
        change i1.inv ≫ limit.lift Zfib ((Cone.postcompose (u0 ≫ q)).obj (limit.cone R.diagram)) ≫ limit.π Zfib k = _
        rw [limit.lift_π]
        have hβ0k : β0 ≫ (limitEnrichedCone Zfib).π.app k =
            limitEnrichedProjection R.diagram k ≫ (u0 ≫ q).app k :=
          (limitEnrichedIsLimit Zfib).fac _ k
        rw [hβ0k]
        change i1.inv ≫ limit.π R.diagram k ≫ (u0 ≫ q).app k =
          limitEnrichedProjection R.diagram k ≫ (u0 ≫ q).app k
        have hi1 : i1.inv ≫ limit.π R.diagram k = limitEnrichedProjection R.diagram k :=
          (limitEnrichedIsLimit R.diagram).conePointUniqueUpToIso_hom_comp (limit.isLimit R.diagram) k
        rw [← Category.assoc, hi1]
      rw [← hMu_we, ← heq]
      exact mem_weakEquivalences _
    -- Lift `β0` along `L` to `βL : limitEnriched R' ⟶ limitEnriched (downK ⋙ Zfib ⋙ L)`!
    let Zfib' : AsSmall.{u + 1} K ⥤ EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1} :=
      downK ⋙ Zfib ⋙ L
    let βL : limitEnriched R' ⟶ limitEnriched Zfib' :=
      limitEnrichedLift Zfib'
        ((Cone.postcompose (Functor.whiskerLeft downK (Functor.whiskerRight (u0 ≫ q) L))).obj
          (limitEnrichedCone R'))
    have hβL_we : enrichedWeakEquivalences SSet.{u + 1} βL := by
      let e1 := ssetChangeBaseLift_limitEnrichedIso.{u, u + 1} R.diagram
      let e2 := ssetChangeBaseLift_limitEnrichedIso.{u, u + 1} Zfib
      have heq : e1.inv ≫ L.map β0 ≫ e2.hom = βL := by
        apply (limitEnrichedIsLimit Zfib').hom_ext
        intro ⟨k⟩
        rw [Category.assoc, Category.assoc]
        change e1.inv ≫ L.map β0 ≫ e2.hom ≫ limitEnrichedProjection Zfib' (upK.obj k) = _
        have hβ0k : β0 ≫ limitEnrichedProjection Zfib k =
            limitEnrichedProjection R.diagram k ≫ (u0 ≫ q).app k :=
          (limitEnrichedIsLimit Zfib).fac _ k
        have hβLk : βL ≫ limitEnrichedProjection Zfib' (upK.obj k) =
            limitEnrichedProjection R' (upK.obj k) ≫ L.map ((u0 ≫ q).app k) :=
          (limitEnrichedIsLimit Zfib').fac _ (upK.obj k)
        change e1.inv ≫ L.map β0 ≫ e2.hom ≫ limitEnrichedProjection Zfib' (upK.obj k) =
          βL ≫ limitEnrichedProjection Zfib' (upK.obj k)
        rw [ssetChangeBaseLift_limitEnrichedIso_hom_proj, ← L.map_comp, hβ0k, hβLk]
        change e1.inv ≫ L.map (limitEnrichedProjection R.diagram k ≫ (u0 ≫ q).app k) =
          limitEnrichedProjection R' (upK.obj k) ≫ L.map ((u0 ≫ q).app k)
        rw [L.map_comp, ← Category.assoc]
        have he1 : e1.inv ≫ L.map (limitEnrichedProjection R.diagram k) =
            limitEnrichedProjection R' (upK.obj k) := by
          rw [Iso.inv_comp_eq]
          exact (ssetChangeBaseLift_limitEnrichedIso_hom_proj R.diagram k).symm
        exact congrArg (· ≫ L.map ((u0 ≫ q).app k)) he1
      rw [← hMu1_we, ← heq]
      have hLβ : WeakEquivalence (L.map β0) :=
        (weakEquivalence_iff _).2 (hMu1_we.symm ▸ (enrichedWeakEquivalences_ssetChangeBaseLift_iff _).2 hβ0_we)
      exact mem_weakEquivalences _
    -- Map `z` into `Zdiag`, then into `Zfib'`, lift along `βL`, and push along `gExt'`!
    let gExt' : Zfib' ⟶ T' := Functor.whiskerLeft downK gExt
    let γ : limitEnriched Zfib' ⟶ limitEnriched T' :=
      limitEnrichedLift T' ((Cone.postcompose gExt').obj (limitEnrichedCone Zfib'))
    have hβγ : βL ≫ γ = α := by
      apply (limitEnrichedIsLimit T').hom_ext
      intro ⟨k⟩
      change (βL ≫ γ) ≫ limitEnrichedProjection T' (upK.obj k) =
        α ≫ limitEnrichedProjection T' (upK.obj k)
      have hγk : γ ≫ limitEnrichedProjection T' (upK.obj k) =
          limitEnrichedProjection Zfib' (upK.obj k) ≫ gExt.app k :=
        (limitEnrichedIsLimit T').fac _ (upK.obj k)
      have hβk : βL ≫ limitEnrichedProjection Zfib' (upK.obj k) =
          limitEnrichedProjection R' (upK.obj k) ≫ L.map ((u0 ≫ q).app k) :=
        (limitEnrichedIsLimit Zfib').fac _ (upK.obj k)
      have hαk : α ≫ limitEnrichedProjection T' (upK.obj k) =
          limitEnrichedProjection R' (upK.obj k) ≫ Thom'.app (upK.obj k) :=
        (limitEnrichedIsLimit T').fac _ (upK.obj k)
      rw [Category.assoc, hγk, ← Category.assoc, hβk, hαk, Category.assoc]
      have hnat : L.map ((u0 ≫ q).app k) ≫ gExt.app k = Thom.app k := by
        change L.map (u0.app k ≫ q.app k) ≫ gExt.app k = Thom.app k
        rw [L.map_comp, Category.assoc]
        have hq' : qL.app k ≫ gExt.app k = eZ.hom.app k ≫ Zincl.app k := NatTrans.congr_app hgExt k
        have hu' : L.map (u0.app k) = Zunit.app k ≫ eZ.inv.app k := NatTrans.congr_app hu0_map k
        change L.map (u0.app k) ≫ qL.app k ≫ gExt.app k = Thom.app k
        rw [hq', hu', Category.assoc, Iso.inv_hom_id_app_assoc]
        exact NatTrans.congr_app hZunit_incl k
      exact congrArg (limitEnrichedProjection R' (upK.obj k) ≫ ·) hnat
    let zZ : LimitObjects (downK ⋙ Zdiag) :=
      ⟨fun j ↦ ULift.up (zIdx (downK.obj j)), fun {j k} m ↦ by
        apply congrArg ULift.up
        apply h_objZVal_inj _
        rw [h_mapIdx, h_zIdx, h_zIdx]
        exact hzProp (downK.map m)⟩
    let zFib : LimitObjects Zfib' :=
      imageLimitObject (downK ⋙ Zdiag)
        (Functor.whiskerLeft downK (eZ.inv ≫ qL)) zZ
    have hγz : γ.obj zFib = z' := by
      apply LimitObjects.ext
      funext ⟨k⟩
      change (gExt.app k).obj ((qL.app k).obj ((eZ.inv.app k).obj (ULift.up (zIdx k)))) = z'.val (upK.obj k)
      have h1 : (gExt.app k).obj ((qL.app k).obj ((eZ.inv.app k).obj (ULift.up (zIdx k)))) =
          ((eZ.inv ≫ qL ≫ gExt).app k).obj (ULift.up (zIdx k)) := rfl
      rw [h1, hgExt, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      exact h_zIdx k
    rw [enrichedWeakEquivalences_kan] at hβL_we
    obtain ⟨x, ⟨iso⟩⟩ := hβL_we.2.mem_essImage (SimplicialComponents.of zFib)
    refine ⟨x, ⟨?_⟩⟩
    have hiso : (componentFunctor γ).obj ((componentFunctor βL).obj x) ≅
        (componentFunctor γ).obj (SimplicialComponents.of zFib) :=
      (componentFunctor γ).mapIso iso
    have h1 : (componentFunctor γ).obj ((componentFunctor βL).obj x) =
        (componentFunctor α).obj x := by
      rw [← hβγ]
      change (componentFunctor βL ⋙ componentFunctor γ).obj x = _
      rw [← componentFunctor_comp]
      rfl
    have h2 : (componentFunctor γ).obj (SimplicialComponents.of zFib) = z0 :=
      congrArg SimplicialComponents.of hγz
    exact eqToIso h1.symm ≪≫ hiso ≪≫ eqToIso h2

/-- Specialization of `changeBaseLift_ssetULift_preservesHomotopyLimit` to `topCone` matching the
`(hlift)` hypothesis of `IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit`. -/
theorem changeBaseLift_ssetULift_preservesHomotopyLimit_topCone
    {A : Type u} [PartialOrder A] [OrderTop A]
    (D : Aᵒᵖ ⥤ EnrichedCat.{u, u + 1, u} SSet.{u}) :
    letI := isExcellentModelCategory_kan.{u}.enrichedModel
    letI := isExcellentModelCategory_kan.{u}.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{u, u + 1, u} SSet.{u})
    letI := isExcellentModelCategory_kan.{u + 1}.enrichedModel
    letI := isExcellentModelCategory_kan.{u + 1}.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1})
    letI : HasLimitsOfSize.{u, u} (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :=
      hasLimitsOfSizeShrink.{u, u, u + 1, u + 1} _
    IsHomotopyLimit (topCone D) →
      IsHomotopyLimit (topCone (D ⋙ changeBaseLift.{u, u + 1} SSet.uliftFunctor.{u + 1, u})) := by
  let := isExcellentModelCategory_kan.{u}.enrichedModel
  let := isExcellentModelCategory_kan.{u}.isLocallyPresentable_enrichedCat
  have : HasLimitsOfSize.{u, u} (EnrichedCat.{u, u + 1, u} SSet.{u}) :=
    hasLimitsOfSize_of_isLocallyPresentable
  let := isExcellentModelCategory_kan.{u + 1}.enrichedModel
  let := isExcellentModelCategory_kan.{u + 1}.isLocallyPresentable_enrichedCat
  have : HasLimitsOfSize.{u + 1, u + 1} (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :=
    hasLimitsOfSize_of_isLocallyPresentable
  have : HasLimitsOfSize.{u, u} (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :=
    hasLimitsOfSizeShrink.{u, u, u + 1, u + 1} _
  intro h
  rw [← topCone_mapCone]
  exact changeBaseLift_ssetULift_preservesHomotopyLimit _ (topCone D) h

end MainProof

end HomotopyLimitPreservation

end

end HigherToposTheory.EnrichedModel
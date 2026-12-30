module

public import HigherToposTheory.Chapter1.FullSimplicialSubcategoryNerve
public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter4.BifibrantDiagramNerves

/-!
# Small full simplicial subcategories of the bifibrant nerve

For a simplicial model category `A` with objects in `Type (u + 1)` and Hom
simplicial sets in `SSet.{u}`, the coherent nerve `modelBifibrantNerve A` of
its bifibrant objects is not the nerve of a small simplicial category. HTT
Theorem 4.2.4.1 is stated for simplicial categories whose objects form a small
set. To apply it in the proof of HTT Corollary 4.2.4.8, we pass to the full
simplicial subcategory on a small set `T` of vertices.

* `InducedSimplicialCategory f`: the objects of `X` with the simplicial Homs of
  `D` along `f : X → D`, and `inducedSimplicialInclusion f`, its inclusion.
* `BifibrantSmallFull T`: for a `u`-small set `T` of vertices of
  `modelBifibrantNerve A`, a small simplicial category in `Type u` whose objects
  are the elements of `T` and whose Homs are those of `A`.
* `bifibrantSmallFullNerveIso T`: the lifted coherent nerve of
  `BifibrantSmallFull T` is the full simplicial subset of
  `modelBifibrantNerve A` on `T`, over the inclusion.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra MonoidalCategory Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

section Induced

variable {X : Type w} {D : Type v} [EnrichedCategory SSet.{u} D]

/-- The objects of `X` with the simplicial Homs of `D` along `f`. -/
@[expose, nolint unusedArguments]
def InducedSimplicialCategory (_f : X → D) : Type w := X

instance InducedSimplicialCategory.enrichedCategory (f : X → D) :
    EnrichedCategory SSet.{u} (InducedSimplicialCategory f) where
  Hom x y := f x ⟶[SSet.{u}] f y
  id x := eId SSet.{u} (f x)
  comp x y z := eComp SSet.{u} (f x) (f y) (f z)
  id_comp x y := EnrichedCategory.id_comp (f x) (f y)
  comp_id x y := EnrichedCategory.comp_id (f x) (f y)
  assoc x y z w := EnrichedCategory.assoc (f x) (f y) (f z) (f w)

/-- The inclusion of the induced simplicial category, the identity on Homs. -/
@[expose]
def inducedSimplicialInclusion (f : X → D) :
    EnrichedFunctor SSet.{u} (ForgetEnrichment SSet.{u} (InducedSimplicialCategory f))
      (ForgetEnrichment SSet.{u} D) where
  obj := f
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} (f x) (f y) (f z) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} _ _ _
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]

theorem inducedSimplicialInclusion_obj (f : X → D) (x : X) :
    (inducedSimplicialInclusion f).obj x = f x :=
  rfl

theorem isIso_inducedSimplicialInclusion_map (f : X → D)
    (x y : ForgetEnrichment SSet.{u} (InducedSimplicialCategory f)) :
    IsIso ((inducedSimplicialInclusion f).map x y) :=
  inferInstanceAs (IsIso (𝟙 _))

end Induced

section Bifibrant

attribute [local instance] uliftEnrichment

variable {A : Type (u + 1)} [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

/-- The bifibrant objects of `A` as a simplicial category with objects in
`Type (u + 1)` and Homs in `SSet.{u}`. -/
abbrev BifibrantObjectsSimplicial (A : Type (u + 1)) [Category.{u} A] [ModelCategory A]
    [EnrichedOrdinaryCategory SSet.{u} A] : Type (u + 1) :=
  ForgetEnrichment SSet.{u} (ULift.{u} (BifibrantObject A))

/-- The actual coherent nerve of the bifibrant objects is the coherent nerve of
the same simplicial category with Homs in `SSet.{u}`. -/
def modelBifibrantNerveIso (A : Type (u + 1)) [Category.{u} A] [ModelCategory A]
    [EnrichedOrdinaryCategory SSet.{u} A] :
    modelBifibrantNerve.{u, u + 1, u} A ≅ SimplicialNerve (BifibrantObjectsSimplicial A) :=
  simplicialNerveEnrichmentULiftIso.{u, u + 1} (BifibrantObjectsSimplicial A)

/-- The object of a vertex of the bifibrant nerve. -/
def modelBifibrantVertexObject (x : (modelBifibrantNerve.{u, u + 1, u} A) _⦋0⦌) :
    BifibrantObjectsSimplicial A :=
  simplicialNerveVertexEquiv (BifibrantObjectsSimplicial A)
    ((modelBifibrantNerveIso A).hom.app (op ⦋0⦌) x)

theorem modelBifibrantVertexObject_injective :
    Function.Injective (modelBifibrantVertexObject (A := A)) := by
  intro x y h
  have h' := (simplicialNerveVertexEquiv (BifibrantObjectsSimplicial A)).injective h
  have := congrArg ((modelBifibrantNerveIso A).inv.app (op ⦋0⦌)) h'
  rwa [Iso.hom_inv_id_app_apply, Iso.hom_inv_id_app_apply] at this

variable (T : Set ((modelBifibrantNerve.{u, u + 1, u} A) _⦋0⦌)) [Small.{u} T]

/-- The objects of the small full subcategory on `T`. -/
abbrev bifibrantSmallFullObject (x : Shrink.{u} T) : BifibrantObjectsSimplicial A :=
  modelBifibrantVertexObject ((equivShrink T).symm x).1

theorem bifibrantSmallFullObject_injective :
    Function.Injective (bifibrantSmallFullObject T) :=
  fun _ _ h ↦ (equivShrink T).symm.injective (Subtype.ext (modelBifibrantVertexObject_injective h))

/-- The full simplicial subcategory of the bifibrant objects on a `u`-small set
`T` of vertices, as a simplicial category with objects in `Type u`. -/
abbrev BifibrantSmallFull : Type u :=
  ForgetEnrichment SSet.{u} (InducedSimplicialCategory (bifibrantSmallFullObject T))

/-- Its inclusion into all bifibrant objects. -/
abbrev bifibrantSmallFullInclusion :
    EnrichedFunctor SSet.{u} (BifibrantSmallFull T) (BifibrantObjectsSimplicial A) :=
  inducedSimplicialInclusion (bifibrantSmallFullObject T)

/-- The nerve inclusion of the small full subcategory into the bifibrant nerve. -/
def bifibrantSmallFullNerveMap :
    (SSet.uliftFunctor.{u + 1, u}).obj (SimplicialNerve (BifibrantSmallFull T)) ⟶
      modelBifibrantNerve.{u, u + 1, u} A :=
  uliftSimplicialNerveMap (bifibrantSmallFullInclusion T) ≫ (modelBifibrantNerveIso A).inv

instance : Mono (bifibrantSmallFullNerveMap T) := by
  have := mono_uliftSimplicialNerveMap (bifibrantSmallFullInclusion T)
    (bifibrantSmallFullObject_injective T) (isIso_inducedSimplicialInclusion_map _)
  unfold bifibrantSmallFullNerveMap
  infer_instance

theorem isFullOnVertices_bifibrantSmallFullNerveMap :
    IsFullOnVertices (bifibrantSmallFullNerveMap T) :=
  (isFullOnVertices_uliftSimplicialNerveMap (bifibrantSmallFullInclusion T)
    (bifibrantSmallFullObject_injective T) (isIso_inducedSimplicialInclusion_map _)).comp_iso
    (modelBifibrantNerveIso A).symm

/-- The vertices of the nerve inclusion are exactly `T`. -/
theorem range_bifibrantSmallFullNerveMap_zero :
    Set.range ((bifibrantSmallFullNerveMap T).app (op ⦋0⦌)) = T := by
  ext x
  let e := modelBifibrantNerveIso A
  let F := (uliftSimplicialNerveMap (bifibrantSmallFullInclusion T)).app (op ⦋0⦌)
  have hmap : ∀ y, (bifibrantSmallFullNerveMap T).app (op ⦋0⦌) y =
      e.inv.app (op ⦋0⦌) (F y) := fun _ ↦ rfl
  have key := mem_range_uliftSimplicialNerveMap_zero (bifibrantSmallFullInclusion T)
    (bifibrantSmallFullObject_injective T) (isIso_inducedSimplicialInclusion_map _)
  constructor
  · rintro ⟨y, rfl⟩
    have hy : e.hom.app (op ⦋0⦌) ((bifibrantSmallFullNerveMap T).app (op ⦋0⦌) y) ∈
        Set.range F := by
      refine ⟨y, ?_⟩
      rw [hmap, Iso.inv_hom_id_app_apply]
    obtain ⟨z, hz⟩ := (key _).1 hy
    have hz' : modelBifibrantVertexObject ((equivShrink T).symm z).1 =
        modelBifibrantVertexObject ((bifibrantSmallFullNerveMap T).app (op ⦋0⦌) y) := hz
    rw [← modelBifibrantVertexObject_injective hz']
    exact ((equivShrink T).symm z).2
  · intro hxT
    have hmem : e.hom.app (op ⦋0⦌) x ∈ Set.range F := by
      refine (key _).2 ⟨equivShrink T ⟨x, hxT⟩, ?_⟩
      change modelBifibrantVertexObject ((equivShrink T).symm (equivShrink T ⟨x, hxT⟩)).1 = _
      rw [Equiv.symm_apply_apply]
      rfl
    obtain ⟨y, hy⟩ := hmem
    refine ⟨y, ?_⟩
    rw [hmap, hy, Iso.hom_inv_id_app_apply]

/-- The lifted coherent nerve of the small full subcategory on `T` is the full
simplicial subset of `modelBifibrantNerve A` on the vertices `T`. -/
@[expose] def bifibrantSmallFullNerveIso :
    (SSet.uliftFunctor.{u + 1, u}).obj (SimplicialNerve (BifibrantSmallFull T)) ≅
      (fullSubcategory (modelBifibrantNerve.{u, u + 1, u} A)
        (fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ T) : SSet.{u + 1}) :=
  fullOnVerticesIso _ (isFullOnVertices_bifibrantSmallFullNerveMap T) ≪≫
    Subcomplex.eqToIso (by
      change fullSubcategory _ (fun x ↦ SSet.HomotopyCategory.objEquiv x ∈
        Set.range ((bifibrantSmallFullNerveMap T).app (op ⦋0⦌))) = _
      rw [range_bifibrantSmallFullNerveMap_zero])

@[reassoc (attr := simp)]
theorem bifibrantSmallFullNerveIso_hom_ι :
    (bifibrantSmallFullNerveIso T).hom ≫
      (fullSubcategory (modelBifibrantNerve.{u, u + 1, u} A)
        (fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ T)).ι = bifibrantSmallFullNerveMap T :=
  rfl

end Bifibrant

end

end HigherToposTheory

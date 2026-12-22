module

public import HigherToposTheory.Chapter1.NerveJoin
public import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
public import HigherToposTheory.Chapter4.MixedCoherentNerveCounit
public import HigherToposTheory.Chapter4.NerveFunctorInvariance
public import HigherToposTheory.Chapter4.TopologicalNerveUniverse
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter4.InitialObjectDuality
import all HigherToposTheory.Chapter4.TopologicalNerveUniverse

/-!
# The nerve passages for categories with more objects than morphisms

[HTT Remark 1.2.10.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61) and
[HTT Remark 1.2.12.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=63), April 2017,
printed pp. 43 and 45, note that full faithfulness, essential surjectivity and finality of an
object do not change when one passes between topological categories, simplicial categories and
simplicial sets. `HigherToposTheory.Chapter4.NerveFunctorInvariance` and
`HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence` prove this for the coherent nerve and
the topological nerve when objects and hom simplices or points lie in one universe. Here the
objects lie in an arbitrary universe `v` and the hom simplices or points in an arbitrary universe
`u`. This includes the large categories with small mapping spaces.

* Essential surjectivity needs no Kan hypothesis. By `nerveHomotopyCategoryToComponents` the
  homotopy category of the nerve of `C` is that of `C`, for every simplicial category `C`.
* For full faithfulness we replace `C` by `mixedCoherentNerveAmbient C`, in which objects and hom
  simplices are lifted to a common universe. Its nerve is the nerve of `C`, naturally in `C`
  (`mixedCoherentNerveIso_naturality`), and lifting a map of simplicial sets preserves and reflects
  weak homotopy equivalences.
* For final and initial objects we use that the counit `mixedCoherentNerveCounit` is an equivalence.
* A topological category is treated through the singular complexes of its hom spaces, which are Kan
  complexes. Its topological nerve is by definition the coherent nerve of the result.

Except for essential surjectivity the statements for simplicial categories assume that the hom
objects are Kan complexes, as in the common-universe case.

## Main statements

* `SimplicialFunctor.isFullyFaithful_iff_simplicialNerve`,
  `SimplicialFunctor.isEssentiallySurjective_iff_simplicialNerve`,
  `SimplicialFunctor.isGeometricEquivalence_iff_simplicialNerve`,
  `isHFinal_iff_isHFinal_simplicialNerve` and `isHInitial_iff_isHInitial_simplicialNerve`.
* `TopologicalCategory.isFullyFaithful_iff_mixedNerve`,
  `TopologicalCategory.isEssentiallySurjective_iff_mixedNerve`,
  `TopologicalCategory.isGeometricEquivalence_iff_mixedNerve`,
  `TopologicalCategory.isHFinal_iff_isHFinal_mixedNerve` and
  `TopologicalCategory.isHInitial_iff_isHInitial_mixedNerve`.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Essential surjectivity -/

section EssentialSurjectivity

variable {C D : Type v} [Category.{u} C] [SimplicialCategory C] [Category.{u} D]
  [SimplicialCategory D]

/-- **HTT Remark 1.2.10.2**, essential surjectivity and the coherent nerve. A functor `F` of
simplicial categories is essentially surjective exactly when its map of nerves is. No hom object
is assumed to be a Kan complex. -/
theorem SimplicialFunctor.isEssentiallySurjective_iff_simplicialNerve
    (F : EnrichedFunctor SSet.{u} C D) :
    SimplicialFunctor.IsEssentiallySurjective F ↔
      SimplicialMap.IsEssentiallySurjective (SimplicialNerve.map F) := by
  let P := nerveHomotopyCategoryToComponents D
  -- On objects the two functors correspond under the comparisons.
  have hobj (x : (SimplicialNerve C).HomotopyCategory) :
      P.obj ((mapHomotopyCategory (SimplicialNerve.map F)).obj x) =
        (componentFunctor F).obj ((nerveHomotopyCategoryToComponents C).obj x) := rfl
  constructor
  · refine fun h ↦ ⟨fun y ↦ ?_⟩
    obtain ⟨c, ⟨e⟩⟩ := h.mem_essImage (P.obj y)
    obtain ⟨x, rfl⟩ := (nerveHomotopyCategoryToComponents_obj_bijective C).2 c
    exact ⟨x, ⟨P.preimageIso ((eqToIso (hobj x)).trans e)⟩⟩
  · refine fun h ↦ ⟨fun d ↦ ?_⟩
    obtain ⟨y, rfl⟩ := (nerveHomotopyCategoryToComponents_obj_bijective D).2 d
    obtain ⟨x, ⟨e⟩⟩ := h.mem_essImage y
    exact ⟨(nerveHomotopyCategoryToComponents C).obj x,
      ⟨(eqToIso (hobj x)).symm.trans (P.mapIso e)⟩⟩

end EssentialSurjectivity

/-! ### Full faithfulness -/

section FullFaithfulness

/-- A functor of simplicial categories is fully faithful exactly when each map of hom objects is a
weak homotopy equivalence. -/
theorem SimplicialFunctor.isFullyFaithful_iff_weakEquivalence {C : Type v} {D : Type w}
    [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D] (F : EnrichedFunctor SSet.{u} C D) :
    SimplicialFunctor.IsFullyFaithful F ↔
      ∀ x y : C, simplicialGeometricWeakEquivalences (F.map x y) := by
  rw [SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory]
  exact forall_congr' fun x ↦ forall_congr' fun y ↦
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).symm

variable {C D : Type v} [Category.{u} C] [SimplicialCategory C] [Category.{u} D]
  [SimplicialCategory D]

attribute [local instance] mixedCoherentObjectLiftEnrichment

/-- The functor induced by `F` between the categories with objects and hom simplices lifted to a
common universe. -/
@[expose] def mixedCoherentNerveAmbientMap (F : EnrichedFunctor SSet.{u} C D) :
    mixedCoherentNerveAmbient.{u, v} C ⟶ mixedCoherentNerveAmbient.{u, v} D :=
  simplicialEnrichmentULiftMap.{u, v} (mixedCoherentObjectLift C) (D := mixedCoherentObjectLift D)
    ((mixedCoherentObjectDown C).comp SSet.{u} (F.comp SSet.{u} (mixedCoherentObjectUp D)))

/-- The comparison of the nerve of the common-universe replacement with the original nerve is
natural in the simplicial category. -/
theorem mixedCoherentNerveIso_naturality (F : EnrichedFunctor SSet.{u} C D) :
    simplicialNerveFunctor.map (mixedCoherentNerveAmbientMap F) ≫
        (mixedCoherentNerveIso.{u, v} D).hom =
      (mixedCoherentNerveIso.{u, v} C).hom ≫ SimplicialNerve.map F := by
  have h := simplicialNerveEnrichmentULiftIso_naturality.{u, v} (mixedCoherentObjectLift C)
    (D := mixedCoherentObjectLift D)
    ((mixedCoherentObjectDown C).comp SSet.{u} (F.comp SSet.{u} (mixedCoherentObjectUp D)))
  have h' : simplicialNerveMapOfEnrichedFunctor (mixedCoherentObjectLift C)
      ((mixedCoherentObjectDown C).comp SSet.{u} (F.comp SSet.{u} (mixedCoherentObjectUp D))) ≫
        (mixedCoherentObjectNerveIso D).hom =
      (mixedCoherentObjectNerveIso C).hom ≫ SimplicialNerve.map F := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
    change ((s.map x y ≫ 𝟙 _ ≫ F.map (s.obj x).down (s.obj y).down ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ =
      (s.map x y ≫ 𝟙 _) ≫ F.map (s.obj x).down (s.obj y).down
    simp only [Category.comp_id, Category.id_comp]
    exact congrArg (s.map x y ≫ ·) (Category.comp_id _)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (mixedCoherentObjectNerveIso D).hom)
    h).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg ((simplicialNerveEnrichmentULiftIso.{u, v} (mixedCoherentObjectLift C)).hom ≫ ·)
    h').trans (Category.assoc _ _ _).symm

/-- Lifting the universes of objects and hom simplices preserves and reflects full faithfulness. -/
theorem mixedCoherentNerveAmbientMap_isFullyFaithful_iff (F : EnrichedFunctor SSet.{u} C D) :
    SimplicialFunctor.IsFullyFaithful (mixedCoherentNerveAmbientMap.{u, v} F) ↔
      SimplicialFunctor.IsFullyFaithful F := by
  rw [SimplicialFunctor.isFullyFaithful_iff_weakEquivalence,
    SimplicialFunctor.isFullyFaithful_iff_weakEquivalence]
  have h (x y : C) : (mixedCoherentNerveAmbientMap.{u, v} F).map (ULift.up x) (ULift.up y) =
      SSet.uliftFunctor.{v, u}.map (F.map x y) := by
    refine (enrichedFunctorTransport_map _ _ _ _).trans (congrArg _ ?_)
    exact (Category.id_comp _).trans (Category.comp_id _)
  constructor
  · intro H x y
    exact (simplicialGeometricWeakEquivalences_ulift_iff _).1 (h x y ▸ H (ULift.up x) (ULift.up y))
  · rintro H ⟨x⟩ ⟨y⟩
    exact (h x y).symm ▸ (simplicialGeometricWeakEquivalences_ulift_iff _).2 (H x y)

/-- **HTT Remark 1.2.10.2**, full faithfulness and the coherent nerve. Let `F` be a functor between
simplicial categories whose hom objects are Kan complexes. Then `F` is fully faithful exactly when
its map of nerves is. Objects and hom simplices may lie in different universes. -/
theorem SimplicialFunctor.isFullyFaithful_iff_simplicialNerve
    [hC : ∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex] [hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex]
    (F : EnrichedFunctor SSet.{u} C D) :
    SimplicialFunctor.IsFullyFaithful F ↔
      SimplicialMap.IsFullyFaithful (SimplicialNerve.map F) := by
  let : ∀ x y : mixedCoherentNerveAmbient.{u, v} C, (x ⟶[SSet.{max u v}] y).KanComplex :=
    fun x y ↦ (kanComplex_ulift_iff (x.down ⟶[SSet.{u}] y.down)).2 (hC x.down y.down)
  let : ∀ x y : mixedCoherentNerveAmbient.{u, v} D, (x ⟶[SSet.{max u v}] y).KanComplex :=
    fun x y ↦ (kanComplex_ulift_iff (x.down ⟶[SSet.{u}] y.down)).2 (hD x.down y.down)
  have post := SimplicialMap.postcomp_geometricEquivalence_iff
    (simplicialNerveFunctor.map (mixedCoherentNerveAmbientMap.{u, v} F))
    (mixedCoherentNerveIso.{u, v} D).hom (SimplicialMap.IsCategoricalEquivalence.of_isIso _)
  have pre := SimplicialMap.precomp_geometricEquivalence_iff (mixedCoherentNerveIso.{u, v} C).hom
    (SimplicialNerve.map F) (SimplicialMap.IsCategoricalEquivalence.of_isIso _)
  rw [mixedCoherentNerveIso_naturality] at post
  exact (mixedCoherentNerveAmbientMap_isFullyFaithful_iff F).symm.trans
    ((SimplicialFunctor.isFullyFaithful_iff_coherentNerve _).trans (post.1.symm.trans pre.1))

/-- Let `F` be a functor between simplicial categories whose hom objects are Kan complexes. Then
`F` is an equivalence of simplicial categories (Definition 1.1.4.4) exactly when its map of nerves
is a categorical equivalence (Definition 1.1.5.14). -/
theorem SimplicialFunctor.isGeometricEquivalence_iff_simplicialNerve
    [∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex] [∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex]
    (F : EnrichedFunctor SSet.{u} C D) :
    SimplicialFunctor.IsGeometricEquivalence F ↔
      SimplicialMap.IsCategoricalEquivalence (SimplicialNerve.map F) := by
  rw [SimplicialMap.isCategoricalEquivalence_iff_simplicial,
    SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff,
    SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff,
    ← SimplicialMap.isEssentiallySurjective_iff]
  exact and_congr (isFullyFaithful_iff_simplicialNerve F)
    (isEssentiallySurjective_iff_simplicialNerve F)

end FullFaithfulness

/-! ### Final and initial objects -/

section FinalObjects

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  [hC : ∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex]

attribute [local instance] mixedCoherentObjectLiftEnrichment

omit hC in
private theorem isHFinal_ambient_iff (X : C) :
    IsHFinal.{max u v, max u v} (C := mixedCoherentNerveAmbient.{u, v} C) (ULift.up X) ↔
      IsHFinal X :=
  (isHFinal_iff_weakEquivalence.{max u v, max u v} (C := mixedCoherentNerveAmbient.{u, v} C)
    (ULift.up X)).trans <| Iff.trans
      ⟨fun h d ↦ (isWeaklyContractible_ulift_iff.{u, v} (d ⟶[SSet.{u}] X)).1 (h (ULift.up d)),
        fun h d ↦ (isWeaklyContractible_ulift_iff.{u, v} (d.down ⟶[SSet.{u}] X)).2 (h d.down)⟩
      (isHFinal_iff_weakEquivalence X).symm
omit hC in
private theorem isHInitial_ambient_iff (X : C) :
    IsHInitial.{max u v, max u v} (C := mixedCoherentNerveAmbient.{u, v} C) (ULift.up X) ↔
      IsHInitial X :=
  (isHInitial_iff_weakEquivalence.{max u v, max u v} (C := mixedCoherentNerveAmbient.{u, v} C)
    (ULift.up X)).trans <| Iff.trans
      ⟨fun h d ↦ (isWeaklyContractible_ulift_iff.{u, v} (X ⟶[SSet.{u}] d)).1 (h (ULift.up d)),
        fun h d ↦ (isWeaklyContractible_ulift_iff.{u, v} (X ⟶[SSet.{u}] d.down)).2 (h d.down)⟩
      (isHInitial_iff_weakEquivalence X).symm
omit hC in
/-- The counit sends the vertex of `X` to the lift of `X`. -/
private theorem counit_vertex (X : C) : (mixedCoherentNerveCounit.{u, v} C).obj
    (vertex coherentRealization coherentRealizationObjectsIso (simplicialNerveVertex X)) =
      (ULift.up X : mixedCoherentNerveAmbient C) :=
  (mixedCoherentNerveCounit_obj C _).trans (congrArg ULift.up (Equiv.apply_symm_apply _ X))

/-- **HTT Remark 1.2.12.2** for the coherent nerve. When the hom objects of `C` are Kan complexes,
an object of `C` is final exactly when its vertex is final in the nerve of `C`. -/
theorem isHFinal_iff_isHFinal_simplicialNerve (X : C) :
    IsHFinal X ↔ SimplicialMap.IsHFinal (simplicialNerveVertex X) := by
  have h := isHFinal_iff_of_isGeometricEquivalence
    (mixedCoherentNerveCounit_isGeometricEquivalence.{u, v} C)
    (vertex coherentRealization coherentRealizationObjectsIso (simplicialNerveVertex X))
  rw [counit_vertex] at h
  exact (isHFinal_ambient_iff X).symm.trans h

/-- The dual of **HTT Remark 1.2.12.2** for the coherent nerve. When the hom objects of `C` are Kan
complexes, an object of `C` is initial exactly when its vertex is initial in the nerve of `C`. -/
theorem isHInitial_iff_isHInitial_simplicialNerve (X : C) :
    IsHInitial X ↔ SimplicialMap.IsHInitial (simplicialNerveVertex X) := by
  have h := isHInitial_iff_of_isGeometricEquivalence
    (mixedCoherentNerveCounit_isGeometricEquivalence.{u, v} C)
    (vertex coherentRealization coherentRealizationObjectsIso (simplicialNerveVertex X))
  rw [counit_vertex] at h
  exact (isHInitial_ambient_iff X).symm.trans h

end FinalObjects

/-! ### Topological categories -/

namespace TopologicalCategory

variable {C D : TopologicalCategory.{u, v}}

/-- **HTT Remark 1.2.10.2** for the topological nerve: a functor of topological categories is fully
faithful exactly when its map of topological nerves is. -/
theorem isFullyFaithful_iff_mixedNerve (F : C ⟶ D) :
    IsFullyFaithful F ↔ SimplicialMap.IsFullyFaithful (topologicalNerveFunctor.map F) :=
  have (a b : ForgetEnrichment SSet.{u} (singularEnrichment C)) :
      (a ⟶[SSet.{u}] b).KanComplex := singularEnrichmentHom_kanComplex C a b
  have (a b : ForgetEnrichment SSet.{u} (singularEnrichment D)) :
      (a ⟶[SSet.{u}] b).KanComplex := singularEnrichmentHom_kanComplex D a b
  (isFullyFaithful_iff_singular F).trans (SimplicialFunctor.isFullyFaithful_iff_simplicialNerve
    (C := ForgetEnrichment SSet.{u} (singularEnrichment C))
    (D := ForgetEnrichment SSet.{u} (singularEnrichment D))
    (enrichedFunctorTransport (C := C) (D := D) cgSingular F))

/-- **HTT Remark 1.2.10.2** for the topological nerve: a functor of topological categories is
essentially surjective exactly when its map of topological nerves is. -/
theorem isEssentiallySurjective_iff_mixedNerve (F : C ⟶ D) :
    IsEssentiallySurjective F ↔
      SimplicialMap.IsEssentiallySurjective (topologicalNerveFunctor.map F) :=
  (isEssentiallySurjective_iff_singular F).trans
    (SimplicialFunctor.isEssentiallySurjective_iff_simplicialNerve
      (C := ForgetEnrichment SSet.{u} (singularEnrichment C))
      (D := ForgetEnrichment SSet.{u} (singularEnrichment D))
      (enrichedFunctorTransport (C := C) (D := D) cgSingular F))

/-- A functor of topological categories is an equivalence (Definition 1.1.3.6) exactly when its map
of topological nerves is a categorical equivalence (Definition 1.1.5.14). -/
theorem isGeometricEquivalence_iff_mixedNerve (F : C ⟶ D) :
    EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor F) ↔
      SimplicialMap.IsCategoricalEquivalence (topologicalNerveFunctor.map F) := by
  rw [SimplicialMap.IsCategoricalEquivalence, SimplicialMap.homotopyEnrichedFunctor,
    SimplicialMap.isGeometricEquivalence_iff, isGeometricEquivalence_iff]
  exact and_congr (isFullyFaithful_iff_mixedNerve F) (isEssentiallySurjective_iff_mixedNerve F)

/-- **HTT Remark 1.2.12.2** for the topological nerve: an object of a topological category is final
exactly when its vertex is final in the topological nerve. -/
theorem isHFinal_iff_isHFinal_mixedNerve (X : C) :
    IsHFinal X ↔ SimplicialMap.IsHFinal ((originalNerveVertexEquiv C).symm X) :=
  have (a b : ForgetEnrichment SSet.{u} (singularEnrichment C)) :
      (a ⟶[SSet.{u}] b).KanComplex := singularEnrichmentHom_kanComplex C a b
  (isHFinal_iff_singular X).trans (isHFinal_iff_isHFinal_simplicialNerve
    (C := ForgetEnrichment SSet.{u} (singularEnrichment C)) X)

/-- The dual of **HTT Remark 1.2.12.2** for the topological nerve: an object of a topological
category is initial exactly when its vertex is initial in the topological nerve. -/
theorem isHInitial_iff_isHInitial_mixedNerve (X : C) :
    IsHInitial X ↔ SimplicialMap.IsHInitial ((originalNerveVertexEquiv C).symm X) :=
  have (a b : ForgetEnrichment SSet.{u} (singularEnrichment C)) :
      (a ⟶[SSet.{u}] b).KanComplex := singularEnrichmentHom_kanComplex C a b
  (isHInitial_iff_singular X).trans (isHInitial_iff_isHInitial_simplicialNerve
    (C := ForgetEnrichment SSet.{u} (singularEnrichment C)) X)

end TopologicalCategory

end

end HigherToposTheory

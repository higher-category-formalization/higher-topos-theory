module

public import HigherToposTheory.Chapter1.CofibrantFunctorRepresentation
public import HigherToposTheory.Chapter1.CoherentRealizationUniverseLift
public import HigherToposTheory.Chapter4.TopologicalNerveUniverse
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import all HigherToposTheory.Chapter1.GeometricRealizationUniverse
import all HigherToposTheory.Chapter4.TopologicalNerveUniverse

/-!
# Universe lift of topological categories

[HTT Remark 1.2.7.1, printed p. 39](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=57)
puts no size condition on the target C' of a topological functor C ⟶ C'. In
`HigherToposTheory.Chapter1.CofibrantFunctorRepresentation` the remark is proved for C and C' in a
common universe. Here we lift a topological category to a larger universe and prove the remark for
a small cofibrant C and large targets.

`TopologicalCategory.universeLift : TopologicalCategory.{u, u} ⥤ TopologicalCategory.{max u v, max u v}`
replaces the objects by `ULift` and every hom space by its `ULift`, with the same topology
(`universeLiftHomHomeomorph`). A topological functor L C ⟶ D into a topological category D in the
larger universe is a topological functor from C to D: an object map and continuous hom maps
compatible with identities and composition.

## Main statements

* `TopologicalCategory.representsFunctors_universeLift_of_cofibrant`: the large-target clause of
  the remark. Let C be cofibrant in universe `u`. Then the lift of C represents all functors into
  topological categories of universe `max u v`.
* `TopologicalCategory.universeLiftCoherentRealizationIso`: for a simplicial set S in universe `u`,
  the lift of |C[S]| is |C[ULift S]|. It combines `coherentRealizationULiftIso`
  (C[ULift S] ≅ ULift C[S], from `HigherToposTheory.Chapter1.CoherentRealizationUniverseLift`)
  with `universeLiftRealizationIso`: on hom spaces, CG geometric realization commutes with universe
  lift (`geometricRealizationULiftIso`), and every natural transformation between product-preserving
  functors of cartesian monoidal categories is monoidal, so the comparison respects composition.
* `TopologicalCategory.universeLift_map_isGeometricEquivalence`: the lift of a functor that is
  surjective on objects and a weak homotopy equivalence on every hom space is a weak equivalence of
  topological categories (HTT Definition 1.1.3.6).
* `TopologicalCategory.representsFunctors_universeLift_of_cofibrant_of_isGeometricEquivalence`:
  let C be cofibrant in `u` and let ε : A ⟶ C be a weak equivalence that is surjective on objects.
  If the lift of A represents all functors into topological categories of universe `max u v`, so
  does the lift of C. The proof transports the retraction of the mapping-path category P(ε) onto C
  and the constant-path inclusion A ⟶ P(ε) along the lift.
* `TopologicalCategory.representsFunctors_universeLift_of_cofibrant_of_realization` and
  `TopologicalCategory.representsFunctors_universeLift_of_cofibrant_of_iso`: the case
  A = |C[N(C)]|, with ε the counit. The lift of |C[N(C)]| is |C[ULift N(C)]|, which represents
  all functors in universe `max u v` (`representsFunctors_topologicalCoherentRealization`).
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.TopologicalCategory

noncomputable section

/-- The universe lift of a topological category on objects: objects and hom spaces are lifted to
`ULift`, with the original topology on hom spaces. -/
def universeLiftObj (C : TopologicalCategory.{u, u}) : TopologicalCategory.{max u v, max u v} :=
  liftObjEnrichment (liftHomEnrichment.{u, v, u} C)

/-- The universe lift of a topological functor: the same object map and hom maps, conjugated by
`ULift`. -/
def universeLiftMap {C D : TopologicalCategory.{u, u}} (F : C ⟶ D) :
    universeLiftObj.{u, v} C ⟶ universeLiftObj.{u, v} D where
  obj x := ULift.up (F.obj x.down)
  map x y := cgLift.{u, v}.map (F.map x.down y.down)
  map_id x := (enrichedFunctorTransport cgLift.{u, v} F).map_id x.down
  map_comp x y z := (enrichedFunctorTransport cgLift.{u, v} F).map_comp x.down y.down z.down

/-- The universe lift of topological categories, from universe `u` to universe `max u v`.
Objects and hom spaces are lifted to `ULift`, with the original topology on hom spaces. -/
def universeLift : TopologicalCategory.{u, u} ⥤ TopologicalCategory.{max u v, max u v} where
  obj C := universeLiftObj.{u, v} C
  map F := universeLiftMap.{u, v} F
  map_id _ := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦
    (Category.comp_id _).trans (cgLift.{u, v}.map_id _))
  map_comp _ _ := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦
    (Category.comp_id _).trans (cgLift.{u, v}.map_comp _ _))

/-- The objects of the universe lift are the lifts of the original objects. -/
def universeLiftObjEquiv (C : TopologicalCategory.{u, u}) : C ≃ universeLift.{u, v}.obj C :=
  Equiv.ulift.symm

/-- The hom space between two lifted objects is homeomorphic to the original hom space. -/
def universeLiftHomHomeomorph (C : TopologicalCategory.{u, u}) (x y : C) :
    homSpace (C := universeLift.{u, v}.obj C) (universeLiftObjEquiv C x)
      (universeLiftObjEquiv C y) ≃ₜ homSpace x y :=
  Homeomorph.ulift

/-- The lift of a functor acts on lifted objects by the original object map. -/
theorem universeLift_map_obj {C D : TopologicalCategory.{u, u}} (F : C ⟶ D) (x : C) :
    (universeLift.{u, v}.map F).obj (universeLiftObjEquiv C x) =
      universeLiftObjEquiv D (F.obj x) := by
  rfl

/-- Let `F` be surjective on objects and a weak homotopy equivalence on every hom space. Then the
universe lift of `F` is a weak equivalence of topological categories (HTT Definition 1.1.3.6). -/
theorem universeLift_map_isGeometricEquivalence {C D : TopologicalCategory.{u, u}} (F : C ⟶ D)
    (hF : ∀ x y : C, IsWeakHomotopyEquivalence (cgContinuousMap (F.map x y)))
    (hobj : Function.Surjective F.obj) :
    IsGeometricEquivalence (universeLift.{u, v}.map F) := by
  rw [isGeometricEquivalence_iff_weakHomotopyEquivalence]
  refine ⟨fun x y ↦ ?_, fun d ↦ ?_⟩
  · let e₁ := universeLiftHomHomeomorph.{u, v} C x.down y.down
    let e₂ := universeLiftHomHomeomorph.{u, v} D (F.obj x.down) (F.obj y.down)
    have h : cgContinuousMap ((universeLift.{u, v}.map F).map x y) =
        (ContinuousMap.ofClass e₂.symm).comp
          ((cgContinuousMap (F.map x.down y.down)).comp (ContinuousMap.ofClass e₁)) :=
      ContinuousMap.ext fun _ ↦ rfl
    rw [h]
    exact (isWeakHomotopyEquivalence_homeomorph e₂.symm).comp
      ((hF x.down y.down).comp (isWeakHomotopyEquivalence_homeomorph e₁))
  · obtain ⟨x, hx⟩ := hobj d.down
    refine ⟨universeLiftObjEquiv C x, ⟨eqToIso ?_⟩⟩
    exact congrArg toHo ((universeLift_map_obj F x).trans (congrArg ULift.up hx))

/-- A topological category isomorphic to one that represents all functors represents all
functors. -/
theorem RepresentsFunctors.of_iso {C P : TopologicalCategory.{u, u}} (hP : RepresentsFunctors P)
    (e : C ≅ P) : RepresentsFunctors C :=
  hP.of_retract e.hom e.inv e.hom_inv_id

/-- Let `C` be cofibrant in universe `u` and let `ε : A ⟶ C` be a weak equivalence of topological
categories that is surjective on objects. If the universe lift of `A` represents all functors into
topological categories of universe `max u v`, then so does the universe lift of `C`.

The lift of the end-point functor of the mapping-path category P(ε) still has the lifted section,
and the lifted constant-path inclusion A ⟶ P(ε) is still a weak equivalence with a retraction. -/
theorem representsFunctors_universeLift_of_cofibrant_of_isGeometricEquivalence
    {A C : TopologicalCategory.{u, u}} (hC : IsCofibrantObject C)
    (ε : A ⟶ C) (hε : IsGeometricEquivalence ε) (hobj : Function.Surjective ε.obj)
    (hA : RepresentsFunctors (universeLift.{u, v}.obj A)) :
    RepresentsFunctors (universeLift.{u, v}.obj C) := by
  have hmap := ((isGeometricEquivalence_iff_weakHomotopyEquivalence ε).1 hε).1
  obtain ⟨s, hs⟩ := hC (pathEnd ε) (pathEnd_mem_topologicalTrivialFibrations ε hobj hmap) (𝟙 C)
  have hP : RepresentsFunctors (universeLift.{u, v}.obj (pathCategory ε)) :=
    hA.of_section (universeLift.map (pathIncl ε)) (universeLift.map (pathRetract ε))
      (by rw [← Functor.map_comp, pathIncl_comp_pathRetract, CategoryTheory.Functor.map_id])
      ((isGeometricEquivalence_iff_topologicalNerve _).1
        (universeLift_map_isGeometricEquivalence _ (pathInclMap_isWeakHomotopyEquivalence ε)
          (fun a ↦ ⟨a, rfl⟩)))
  exact hP.of_retract (universeLift.map s) (universeLift.map (pathEnd ε))
    (by rw [← Functor.map_comp, hs, CategoryTheory.Functor.map_id])

/-- Let `C` be cofibrant in universe `u`. If the universe lift of |C[N(C)]| represents all functors
into topological categories of universe `max u v`, then so does the universe lift of `C`. -/
theorem representsFunctors_universeLift_of_cofibrant_of_realization {C : TopologicalCategory.{u, u}}
    (hC : IsCofibrantObject C)
    (hA : RepresentsFunctors (universeLift.{u, v}.obj
      (topologicalCoherentRealization.obj (topologicalNerveFunctor.obj C)))) :
    RepresentsFunctors (universeLift.{u, v}.obj C) :=
  representsFunctors_universeLift_of_cofibrant_of_isGeometricEquivalence hC
    (topologicalCoherentRealizationAdjunction.counit.app C)
    (topologicalCoherentRealizationCounit_isGeometricEquivalence C)
    (fun c ↦ ⟨_, (topologicalCoherentRealizationCounit_obj C
      ((topologicalNerveVertexEquiv C).symm c)).trans (Equiv.apply_symm_apply _ c)⟩)
    hA

/-- Let `C` be cofibrant in universe `u`, and suppose that the universe lift of |C[N(C)]| is
isomorphic to |C[T]| for a simplicial set `T` in universe `max u v`. Then for every topological
category `D` in universe `max u v`, every map of topological nerves from the lift of `C` to `D` is
homotopic to the nerve of a topological functor. -/
theorem representsFunctors_universeLift_of_cofibrant_of_iso {C : TopologicalCategory.{u, u}}
    (hC : IsCofibrantObject C) {T : SSet.{max u v}}
    (e : universeLift.{u, v}.obj
        (topologicalCoherentRealization.obj (topologicalNerveFunctor.obj C)) ≅
      topologicalCoherentRealization.obj T) :
    RepresentsFunctors (universeLift.{u, v}.obj C) :=
  representsFunctors_universeLift_of_cofibrant_of_realization hC
    ((representsFunctors_topologicalCoherentRealization T).of_iso e)

section Realization

private abbrev liftedCG : SSet.{u} ⥤ CompactlyGeneratedWeakHausdorff.{max u v} :=
  cgGeometricRealization.{u} ⋙ cgLift.{u, v}

private abbrev realizedLiftCG : SSet.{u} ⥤ CompactlyGeneratedWeakHausdorff.{max u v} :=
  SSet.uliftFunctor.{v, u} ⋙ cgGeometricRealization.{max u v}

/-- CG realization commutes with universe lift, by the ordinary realization comparison. -/
private def cgRealizationULiftIso : realizedLiftCG.{u, v} ≅ liftedCG.{u, v} :=
  (cgForgetToTopFullyFaithful.{max u v}.whiskeringRight _).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft SSet.uliftFunctor.{v, u} cgGeometricRealizationForgetIso.{max u v} ≪≫
      geometricRealizationULiftIso.{u, v} ≪≫
      NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl))

private instance : NatTrans.IsMonoidal cgRealizationULiftIso.{u, v}.inv :=
  NatTrans.IsMonoidal.of_cartesianMonoidalCategory _ _ _

private instance : NatTrans.IsMonoidal cgRealizationULiftIso.{u, v}.hom :=
  NatTrans.IsMonoidal.of_cartesianMonoidalCategory _ _ _

/-- The comparison from the universe lift of a realized simplicial category to the realization of
its universe lift. -/
private def realizationULiftHom (E : SmallSimplicialCategory.{u}) :
    universeLift.{u, v}.obj (cgRealizationEnrichmentFunctor.obj E) ⟶
      cgRealizationEnrichmentFunctor.obj (simplicialCategoryULift.{v, u}.obj E) where
  obj x := x
  map x y := cgRealizationULiftIso.{u, v}.inv.app
    ((show E from x.down) ⟶[SSet.{u}] (show E from y.down))
  map_id x := by
    change (ε cgLift.{u, v} ≫ cgLift.{u, v}.map (ε cgGeometricRealization.{u} ≫
        cgGeometricRealization.{u}.map (eId SSet.{u} (show E from x.down)))) ≫
          cgRealizationULiftIso.{u, v}.inv.app _ =
      ε cgGeometricRealization.{max u v} ≫ cgGeometricRealization.{max u v}.map
        (ε SSet.uliftFunctor.{v, u} ≫
          SSet.uliftFunctor.{v, u}.map (eId SSet.{u} (show E from x.down)))
    have hn := cgRealizationULiftIso.{u, v}.inv.naturality (eId SSet.{u} (show E from x.down))
    have hu := NatTrans.IsMonoidal.unit (τ := cgRealizationULiftIso.{u, v}.inv)
    simp only [Functor.LaxMonoidal.comp_ε, liftedCG, realizedLiftCG, Functor.comp_map] at hn hu
    rw [Functor.map_comp, Category.assoc, Category.assoc, hn, ← Category.assoc, ← Category.assoc,
      hu, Functor.map_comp, Category.assoc]
  map_comp x y z := by
    change (μ cgLift.{u, v} _ _ ≫ cgLift.{u, v}.map (μ cgGeometricRealization.{u} _ _ ≫
        cgGeometricRealization.{u}.map (eComp SSet.{u} (show E from x.down) (show E from y.down)
          (show E from z.down)))) ≫ cgRealizationULiftIso.{u, v}.inv.app _ =
      (cgRealizationULiftIso.{u, v}.inv.app _ ⊗ₘ cgRealizationULiftIso.{u, v}.inv.app _) ≫
        μ cgGeometricRealization.{max u v} _ _ ≫ cgGeometricRealization.{max u v}.map
          (μ SSet.uliftFunctor.{v, u} _ _ ≫ SSet.uliftFunctor.{v, u}.map (eComp SSet.{u}
            (show E from x.down) (show E from y.down) (show E from z.down)))
    have hn := cgRealizationULiftIso.{u, v}.inv.naturality
      (eComp SSet.{u} (show E from x.down) (show E from y.down) (show E from z.down))
    have ht := NatTrans.IsMonoidal.tensor (τ := cgRealizationULiftIso.{u, v}.inv)
      ((show E from x.down) ⟶[SSet.{u}] (show E from y.down))
      ((show E from y.down) ⟶[SSet.{u}] (show E from z.down))
    simp only [Functor.LaxMonoidal.comp_μ, liftedCG, realizedLiftCG, Functor.comp_map,
      Functor.comp_obj] at hn ht
    rw [Functor.map_comp, Category.assoc, Category.assoc, hn, ← Category.assoc, ← Category.assoc,
      ht, Functor.map_comp, Category.assoc, Category.assoc]

private theorem isIso_of_bijective_obj {A B : TopologicalCategory.{u, u}} (F : A ⟶ B)
    (hF : Function.Bijective F.obj) [∀ a b, IsIso (F.map a b)] : IsIso F := by
  have full (a b : A) : IsIso (F.map a b) := inferInstance
  obtain ⟨R, hR, -⟩ := existsUnique_enrichedFactor F hF.1 full (𝟙 B) fun b ↦ hF.2 b
  refine ⟨R, (existsUnique_enrichedFactor F hF.1 full F fun a ↦ ⟨a, rfl⟩).unique ?_ ?_, hR⟩
  · change (F ≫ R) ≫ F = F
    rw [Category.assoc]
    exact (congrArg (F ≫ ·) hR).trans (Category.comp_id F)
  · exact Category.id_comp F

private instance (E : SmallSimplicialCategory.{u}) : IsIso (realizationULiftHom.{u, v} E) := by
  have (a b : universeLift.{u, v}.obj (cgRealizationEnrichmentFunctor.obj E)) :
      IsIso ((realizationULiftHom.{u, v} E).map a b) := by
    change IsIso (cgRealizationULiftIso.{u, v}.inv.app _)
    infer_instance
  exact isIso_of_bijective_obj.{max u v} _ Function.bijective_id

/-- The universe lift of the CG realization of a small simplicial category is the CG realization of
its universe lift: the objects agree, and on hom spaces CG realization commutes with universe lift
as a monoidal functor. -/
def universeLiftRealizationIso (E : SmallSimplicialCategory.{u}) :
    universeLift.{u, v}.obj (cgRealizationEnrichmentFunctor.obj E) ≅
      cgRealizationEnrichmentFunctor.obj (simplicialCategoryULift.{v, u}.obj E) :=
  asIso (realizationULiftHom.{u, v} E)

/-- **Realized coherent realization commutes with universe lift**: for a simplicial set `S` in
universe `u`, the universe lift of |C[S]| is |C[ULift S]|. -/
def universeLiftCoherentRealizationIso (S : SSet.{u}) :
    universeLift.{u, v}.obj (topologicalCoherentRealization.obj S) ≅
      topologicalCoherentRealization.obj ((SSet.uliftFunctor.{v, u}).obj S) :=
  universeLiftRealizationIso.{u, v} (coherentRealization.obj S) ≪≫
    cgRealizationEnrichmentFunctor.mapIso (coherentRealizationULiftIso.{v, u}.app S).symm

/-- The universe lift of a realized coherent realization |C[S]| represents all functors into
topological categories of the larger universe. -/
theorem representsFunctors_universeLift_topologicalCoherentRealization (S : SSet.{u}) :
    RepresentsFunctors (universeLift.{u, v}.obj (topologicalCoherentRealization.obj S)) :=
  (representsFunctors_topologicalCoherentRealization _).of_iso
    (universeLiftCoherentRealizationIso.{u, v} S)

/-- **HTT Remark 1.2.7.1, targets in a larger universe.** Let `C` be a topological category in
universe `u` that is cofibrant in universe `u`. Then for every topological category `D` in
universe `max u v`, every map of topological nerves from the universe lift of `C` to `D` is
homotopic to the nerve of a topological functor. -/
theorem representsFunctors_universeLift_of_cofibrant {C : TopologicalCategory.{u, u}}
    (hC : IsCofibrantObject C) : RepresentsFunctors (universeLift.{u, v}.obj C) :=
  representsFunctors_universeLift_of_cofibrant_of_iso hC
    (universeLiftCoherentRealizationIso.{u, v} _)

end Realization

end

end HigherToposTheory.TopologicalCategory

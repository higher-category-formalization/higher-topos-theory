module

public import HigherToposTheory.Chapter1.SimplicialJoin
public import HigherToposTheory.Chapter1.TopologicalNerve
public import LeanFormalizations.Quasicategories.NerveJoin
public import LeanFormalizations.Quasicategories.EnrichedJoinTransport

/-!
# Nerves of joins

HTT §1.2.8 (April 9, 2017, printed p. 41) identifies the nerve of a
join with the join of the nerves. The ordinary and simplicial cases use
the shared comparison isomorphisms. For topological categories we take
singular complexes of the hom spaces. This preserves terminal objects
and sends the empty space to the empty simplicial set, so change of
enrichment preserves the join presentation.
-/

public section

open CategoryTheory Limits Opposite
open LeanFormalizations.Quasicategories
  (EnrichedJoin EnrichedJoinPresentation enrichedFunctorTransport)
open scoped MonoidalCategory Simplicial CategoryTheory.Prod Topology

universe u v

namespace HigherToposTheory

noncomputable section

/-- The ordinary nerve identifies the categorical and simplicial joins
(HTT §1.2.8, p. 41). -/
abbrev nerveJoinIso (C D : Type u) [Category.{v} C] [Category.{v} D] :
    nerve (Join C D) ≅ simplicialJoin (nerve C) (nerve D) :=
  LeanFormalizations.Quasicategories.nerveJoinIso C D

/-- The simplicial nerve comparison, with independent universes for objects
and simplicial homs (HTT §1.2.8, p. 41). -/
abbrev simplicialNerveJoinIso (C D : Type u) [Category.{v} C] [Category.{v} D]
    [SimplicialCategory C] [SimplicialCategory D] :
    SimplicialNerve (ForgetEnrichment SSet.{v} (EnrichedJoin C D)) ≅
      simplicialJoin (SimplicialNerve C) (SimplicialNerve D) :=
  LeanFormalizations.Quasicategories.simplicialNerveJoinIso C D

/-- The join in the category used for the coherent realization adjunction. -/
@[expose] def simplicialCategoryJoin (C D : SmallSimplicialCategory.{u}) :
    SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} (EnrichedJoin C D)

namespace TopologicalJoin

/-- The empty space as a compactly generated weak Hausdorff space. -/
@[expose] def emptySpace : CompactlyGeneratedWeakHausdorff.{u} :=
  ⟨CompactlyGenerated.of PEmpty.{u + 1}, isWeakHausdorff_of_t2 PEmpty.{u + 1}⟩

/-- Any empty CG space is initial. -/
def isInitialOfIsEmpty (A : CompactlyGeneratedWeakHausdorff.{u}) [IsEmpty A.obj] :
    IsInitial A := by
  refine IsInitial.ofUniqueHom (fun _ ↦ cgHom ⟨fun x ↦ isEmptyElim x, ?_⟩) ?_
  · exact continuous_iff_continuousAt.2 (fun x ↦ isEmptyElim x)
  · intro X f
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    exact isEmptyElim x

/-- Initial objects for the reverse hom spaces of a join. -/
scoped instance : HasInitial CompactlyGeneratedWeakHausdorff.{u} := by
  have : IsEmpty (emptySpace.{u}).obj := inferInstanceAs (IsEmpty PEmpty.{u + 1})
  have h := isInitialOfIsEmpty emptySpace.{u}
  have : ∀ X : CompactlyGeneratedWeakHausdorff.{u}, Nonempty (emptySpace ⟶ X) :=
    fun X ↦ ⟨h.to X⟩
  have : ∀ X : CompactlyGeneratedWeakHausdorff.{u}, Subsingleton (emptySpace ⟶ X) :=
    fun _ ↦ ⟨h.hom_ext⟩
  exact hasInitial_of_unique emptySpace

/-- A map into an initial CG space has empty source. -/
scoped instance : HasStrictInitialObjects CompactlyGeneratedWeakHausdorff.{u} where
  out {I A} f hI := by
    have : IsEmpty A.obj :=
      ⟨fun a ↦ PEmpty.elim ((ConcreteCategory.hom (f ≫ hI.to emptySpace).hom) a)⟩
    exact ⟨⟨hI.to A, (isInitialOfIsEmpty A).hom_ext _ _, hI.hom_ext _ _⟩⟩

end TopologicalJoin

open scoped TopologicalJoin

/-- A vertex of the singular complex of an initial CG space would give a
point in the empty space. -/
def cgSingularIsInitial (A : CompactlyGeneratedWeakHausdorff.{u}) (h : IsInitial A) :
    IsInitial (cgSingular.obj A) := by
  apply SSet.isInitialOfNotNonempty
  rintro ⟨x⟩
  let y := (cgSingular.map (h.to TopologicalJoin.emptySpace) ≫
    cgSingularIso.hom.app TopologicalJoin.emptySpace).app (op ⦋0⦌) x
  exact PEmpty.elim (TopCat.toSSetObjEquiv _ _ y (Convexity.StdSimplex.single 0))

/-- Apply the topological nerve to an enriched functor by taking singular
complexes of the maps on hom spaces. -/
@[expose] def topologicalNerveMap {C D : TopologicalCategory.{u, v}} (F : C ⟶ D) :
    topologicalNerve C ⟶ topologicalNerve D :=
  SimplicialNerve.map (C := ForgetEnrichment SSet.{u} (singularEnrichment C))
    (D := ForgetEnrichment SSet.{u} (singularEnrichment D))
    (enrichedFunctorTransport (C := C) (D := D) cgSingular F)

/-- The topological nerve as a functor, for arbitrary object and hom universes. -/
@[expose] def topologicalNerveFunctor :
    TopologicalCategory.{u, v} ⥤ SSet.{max u v} where
  obj := topologicalNerve
  map := topologicalNerveMap
  map_id C := by
    change SimplicialNerve.map (C := ForgetEnrichment SSet.{u} (singularEnrichment C))
      (D := ForgetEnrichment SSet.{u} (singularEnrichment C))
      (enrichedFunctorTransport (C := C) (D := C) cgSingular
        (EnrichedFunctor.id CompactlyGeneratedWeakHausdorff.{u} C)) = _
    rw [LeanFormalizations.Quasicategories.enrichedFunctorTransport_id]
    rfl
  map_comp {C D E} F G := by
    change SimplicialNerve.map (C := ForgetEnrichment SSet.{u} (singularEnrichment C))
      (D := ForgetEnrichment SSet.{u} (singularEnrichment E))
      (enrichedFunctorTransport (C := C) (D := E) cgSingular
        (EnrichedFunctor.comp CompactlyGeneratedWeakHausdorff.{u}
          (C := C) (D := D) (E := E) F G)) = _
    rw [LeanFormalizations.Quasicategories.enrichedFunctorTransport_comp]
    rfl

variable (C D : TopologicalCategory.{u, v})

/-- The topological join, with a one-point space of forward morphisms
and an empty space of backward morphisms. -/
@[expose] def topologicalJoin : TopologicalCategory.{u, v} :=
  TopologicalCategory.mk (EnrichedJoin C D)

/-- The left inclusion into the topological join. -/
@[expose] def topologicalJoinInl : C ⟶ topologicalJoin C D :=
  EnrichedJoin.inclLeft CompactlyGeneratedWeakHausdorff.{u} C D

/-- The right inclusion into the topological join. -/
@[expose] def topologicalJoinInr : D ⟶ topologicalJoin C D :=
  EnrichedJoin.inclRight CompactlyGeneratedWeakHausdorff.{u} C D

/-- The two inclusions exhibit the topological join as two disjoint
full blocks with the prescribed mixed hom spaces. -/
def topologicalJoinPresentation :
    EnrichedJoinPresentation CompactlyGeneratedWeakHausdorff.{u}
      (C := C) (D := D) (E := topologicalJoin C D)
      (topologicalJoinInl C D) (topologicalJoinInr C D) :=
  EnrichedJoin.presentation _ C D

/-- For topological categories the nerve comparison is the unique
isomorphism respecting both inclusions (HTT §1.2.8, p. 41). -/
theorem existsUnique_topologicalNerveJoinIso :
    ∃! e : topologicalNerve (topologicalJoin C D) ≅
        simplicialJoin (topologicalNerve C) (topologicalNerve D),
      simplicialJoinInl _ _ ≫ e.inv = topologicalNerveMap (topologicalJoinInl C D) ∧
      simplicialJoinInr _ _ ≫ e.inv = topologicalNerveMap (topologicalJoinInr C D) := by
  let P := topologicalJoinPresentation C D
  exact LeanFormalizations.Quasicategories.existsUnique_transportedSimplicialNerveJoinIso
    P cgSingular (fun x y ↦ (P.forward x y).isTerminalObj cgSingular _)
      (fun y x ↦ cgSingularIsInitial _ (P.backward y x))

/-- The topological nerve sends joins to joins (HTT §1.2.8, p. 41). -/
def topologicalNerveJoinIso : topologicalNerve (topologicalJoin C D) ≅
    simplicialJoin (topologicalNerve C) (topologicalNerve D) :=
  (existsUnique_topologicalNerveJoinIso C D).choose

/-- The comparison respects the left inclusion. -/
theorem topologicalNerveJoinIso_inl :
    simplicialJoinInl _ _ ≫ (topologicalNerveJoinIso C D).inv =
      topologicalNerveMap (topologicalJoinInl C D) :=
  (existsUnique_topologicalNerveJoinIso C D).choose_spec.1.1

/-- The comparison respects the right inclusion. -/
theorem topologicalNerveJoinIso_inr :
    simplicialJoinInr _ _ ≫ (topologicalNerveJoinIso C D).inv =
      topologicalNerveMap (topologicalJoinInr C D) :=
  (existsUnique_topologicalNerveJoinIso C D).choose_spec.1.2

/-- Topological join, functorial in both categories. -/
abbrev topologicalJoinBifunctor :
    TopologicalCategory.{u, v} × TopologicalCategory.{u, v} ⥤ TopologicalCategory.{u, v} where
  obj X := topologicalJoin X.1 X.2
  map f := EnrichedJoin.mapPair CompactlyGeneratedWeakHausdorff.{u} f.1 f.2
  map_id X := EnrichedJoin.mapPair_id CompactlyGeneratedWeakHausdorff.{u} X.1 X.2
  map_comp f g :=
    EnrichedJoin.mapPair_comp CompactlyGeneratedWeakHausdorff.{u} f.1 f.2 g.1 g.2

private theorem topologicalJoinMixed :
    LeanFormalizations.Quasicategories.UniqueMixedSimplices
      (topologicalNerveMap (topologicalJoinInl C D))
      (topologicalNerveMap (topologicalJoinInr C D)) := by
  let P := topologicalJoinPresentation C D
  exact LeanFormalizations.Quasicategories.uniqueMixedSimplices_simplicialNerve
    (C := ForgetEnrichment SSet.{u} (singularEnrichment C))
    (D := ForgetEnrichment SSet.{u} (singularEnrichment D))
    (E := ForgetEnrichment SSet.{u} (singularEnrichment (topologicalJoin C D)))
    (enrichedFunctorTransport (C := C) (D := topologicalJoin C D) cgSingular
      (topologicalJoinInl C D))
    (enrichedFunctorTransport (C := D) (D := topologicalJoin C D) cgSingular
      (topologicalJoinInr C D))
    (fun x y ↦ (P.forward x y).isTerminalObj cgSingular _)

variable {C D} {E F : TopologicalCategory.{u, v}}

/-- Naturality for simultaneous changes of both topological categories. -/
theorem topologicalNerveJoinIso_naturality (f : C ⟶ E) (g : D ⟶ F) :
    topologicalNerveMap (topologicalJoinBifunctor.map (f ×ₘ g)) ≫
        (topologicalNerveJoinIso E F).hom =
      (topologicalNerveJoinIso C D).hom ≫
        simplicialJoinBifunctor.map (topologicalNerveMap f ×ₘ topologicalNerveMap g) := by
  have h : LeanFormalizations.Quasicategories.UniqueMixedSimplices
      (topologicalNerveMap f ≫ topologicalNerveMap (topologicalJoinInl E F))
      (topologicalNerveMap g ≫ topologicalNerveMap (topologicalJoinInr E F)) := by
    intro p q x y
    simpa only [Category.assoc] using topologicalJoinMixed E F
      (x ≫ topologicalNerveMap f) (y ≫ topologicalNerveMap g)
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  let compatible := fun k : simplicialJoin (topologicalNerve C) (topologicalNerve D) ⟶
      topologicalNerve (topologicalJoin E F) ↦
    simplicialJoinInl _ _ ≫ k = topologicalNerveMap f ≫ topologicalNerveMap (topologicalJoinInl E F) ∧
    simplicialJoinInr _ _ ≫ k = topologicalNerveMap g ≫ topologicalNerveMap (topologicalJoinInr E F)
  have unique : ∀ {k l}, compatible k → compatible l → k = l := fun ha hb ↦
    h.existsUnique.unique ha hb
  refine unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rw [← Category.assoc, topologicalNerveJoinIso_inl]
    change topologicalNerveFunctor.map _ ≫ topologicalNerveFunctor.map _ =
      topologicalNerveFunctor.map _ ≫ topologicalNerveFunctor.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg topologicalNerveFunctor.map
      (EnrichedJoin.inclLeft_comp_mapPair CompactlyGeneratedWeakHausdorff.{u} f g)
  · rw [← Category.assoc, topologicalNerveJoinIso_inr]
    change topologicalNerveFunctor.map _ ≫ topologicalNerveFunctor.map _ =
      topologicalNerveFunctor.map _ ≫ topologicalNerveFunctor.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg topologicalNerveFunctor.map
      (EnrichedJoin.inclRight_comp_mapPair CompactlyGeneratedWeakHausdorff.{u} f g)
  · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, topologicalNerveJoinIso_inl]
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, topologicalNerveJoinIso_inr]

end

end HigherToposTheory

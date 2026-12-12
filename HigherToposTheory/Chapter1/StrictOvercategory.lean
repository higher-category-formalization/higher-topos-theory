module

public import HigherToposTheory.Chapter1.NerveJoin
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import LeanFormalizations.Quasicategories.EnrichedOverNerve

/-!
# The strict topological overcategory

The construction immediately before HTT Remark 1.2.9.1 (April 9, 2017,
printed p. 42) uses the actual subspaces of strictly commuting triangles.
Postcomposition is continuous and a point in a weakly Hausdorff space is
closed. Thus these particular subspaces are compactly generated.

We construct the comparison from the nerve of the entire strict slice.
The equivalence in Lemma 6.1.3.13 concerns the bifibrant objects of the
induced model category slice.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit toUnit_unique)
open LeanFormalizations.Quasicategories.EnrichedOver (Fibers)
open scoped Simplicial CategoryTheory.Prod Topology

universe u v

namespace HigherToposTheory

noncomputable section

/-- A closed subspace of a compactly generated space has the compactly
generated property for the induced topology. -/
theorem compactlyGeneratedSpace_closedSubspace {X : Type u} [TopologicalSpace X]
    [CompactlyGeneratedSpace X] {s : Set X} (hs : IsClosed s) :
    CompactlyGeneratedSpace s := by
  refine uCompactlyGeneratedSpace_of_isClosed fun t ht => ?_
  have h : IsClosed (Subtype.val '' t : Set X) := by
    refine UCompactlyGeneratedSpace.isClosed fun K f => ?_
    let r := f ⁻¹' s
    have hr : IsClosed r := hs.preimage f.continuous
    let : CompactSpace r := isCompact_iff_compactSpace.mp hr.isCompact
    let g : C(CompHaus.of r, s) :=
      ⟨fun a => ⟨f a.val, a.property⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have he : f ⁻¹' (Subtype.val '' t) = Subtype.val '' (g ⁻¹' t) := by
      ext a
      constructor
      · rintro ⟨b, hb, he⟩
        have ha : a ∈ r := show f a ∈ s from he ▸ b.property
        exact ⟨⟨a, ha⟩, show g ⟨a, ha⟩ ∈ t from (Subtype.ext he : b = g ⟨a, ha⟩) ▸ hb, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨g a, ha, rfl⟩
    rw [he]
    exact hr.isClosedMap_subtype_val _ (ht _ g)
  rw [← Set.preimage_image_eq t Subtype.val_injective]
  exact h.preimage continuous_subtype_val

/-- Weak Hausdorffness is inherited by subspaces. -/
theorem IsWeakHausdorff.subspace {X : Type u} [TopologicalSpace X]
    (h : IsWeakHausdorff X) (s : Set X) : IsWeakHausdorff s := by
  intro K f
  let g : C(K, X) := ⟨fun a => (f a).val, continuous_subtype_val.comp f.continuous⟩
  have he : Set.range f = Subtype.val ⁻¹' Set.range g := by
    ext a
    exact ⟨fun ⟨b, hb⟩ => ⟨b, congrArg Subtype.val hb⟩,
      fun ⟨b, hb⟩ => ⟨b, Subtype.ext hb⟩⟩
  rw [he]
  exact (h K g).preimage continuous_subtype_val

namespace StrictOvercategory

variable {A B : CompactlyGeneratedWeakHausdorff.{u}}

/-- The underlying continuous map of a morphism in CG. -/
abbrev value (f : A ⟶ B) : C(A.obj, B.obj) := ConcreteCategory.hom f.hom

/-- The strict point fiber as a subset of the original space. -/
def fiberSet (f : A ⟶ B) (p : 𝟙_ CompactlyGeneratedWeakHausdorff.{u} ⟶ B) : Set A.obj :=
  value f ⁻¹' {value p PUnit.unit}

/-- A point fiber in CG is closed. -/
theorem fiberSet_closed (f : A ⟶ B) (p : 𝟙_ CompactlyGeneratedWeakHausdorff.{u} ⟶ B) :
    IsClosed (fiberSet f p) :=
  (B.property.isClosed_singleton _).preimage (value f).continuous

/-- The strict fiber has the ordinary subspace topology. -/
def fiber (f : A ⟶ B) (p : 𝟙_ CompactlyGeneratedWeakHausdorff.{u} ⟶ B) :
    CompactlyGeneratedWeakHausdorff.{u} :=
  letI := compactlyGeneratedSpace_closedSubspace (fiberSet_closed f p)
  ⟨CompactlyGenerated.of (fiberSet f p), A.property.subspace _⟩

/-- The inclusion of the actual subspace. -/
def fiberInclusion (f : A ⟶ B) (p : 𝟙_ CompactlyGeneratedWeakHausdorff.{u} ⟶ B) : fiber f p ⟶ A :=
  cgHom ⟨Subtype.val, continuous_subtype_val⟩

theorem fiberInclusion_isClosedEmbedding (f : A ⟶ B)
    (p : 𝟙_ CompactlyGeneratedWeakHausdorff.{u} ⟶ B) :
    Topology.IsClosedEmbedding (value (fiberInclusion f p)) :=
  (fiberSet_closed f p).isClosedEmbedding_subtypeVal

/-- The closed subspace is the pullback in the enriching category. -/
theorem fiber_isPullback (f : A ⟶ B) (p : 𝟙_ CompactlyGeneratedWeakHausdorff.{u} ⟶ B) :
    IsPullback (fiberInclusion f p) (toUnit _) f p := by
  have w : fiberInclusion f p ≫ f = toUnit _ ≫ p := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    exact x.property
  let lift (s : PullbackCone f p) : s.pt ⟶ fiber f p :=
    cgHom ⟨fun x => ⟨value s.fst x, congrArg (fun q => value q x) s.condition⟩,
      (value s.fst).continuous.subtype_mk _⟩
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w lift
    (fun _ => rfl) (fun _ => toUnit_unique _ _) ?_)
  intro s m hm _
  apply ObjectProperty.hom_ext
  apply ConcreteCategory.hom_ext
  intro x
  exact Subtype.ext (congrArg (fun q => value q x) hm)

section Slice

variable {C : TopologicalCategory.{u, v}}

/-- The original ordinary overcategory, prior to specifying the enrichment. -/
abbrev Slice (X : C) := Over (ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} X)

/-- Fibers of postcomposition over the structure maps in CG. -/
def fibers (X : C) :
    Fibers CompactlyGeneratedWeakHausdorff.{u}
      (ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} X) where
  obj a b := fiber (eHomWhiskerLeft _ a.left b.hom) (eHomEquiv _ a.hom)
  ι _ _ := fiberInclusion _ _
  isPullback _ _ := fiber_isPullback _ _

/-- The naive overcategory of HTT §1.2.9 with its strict topological enrichment. -/
def category (X : C) : TopologicalCategory.{u, max u v} where
  Obj := Slice X
  enrichment := (fibers X).enrichment.toEnrichedCategory

/-- The projection from the strict slice, enriched in CG. -/
def forget (X : C) : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} (category X) C :=
  (fibers X).forget

/-- The hom spaces carry exactly the subspace topology. -/
theorem forget_isClosedEmbedding {X : C} (a b : Slice X) :
    Topology.IsClosedEmbedding (value ((forget X).map a b)) :=
  fiberInclusion_isClosedEmbedding _ _

private theorem pair_apply (p : 𝟙_ CompactlyGeneratedWeakHausdorff.{u} ⟶ B) (x : A.obj) :
    value ((ρ_ A).inv ≫ A ◁ p) x = (x, value p PUnit.unit) := by
  apply Prod.ext
  · have h : ((ρ_ A).inv ≫ A ◁ p) ≫ CartesianMonoidalCategory.fst _ _ = 𝟙 A := by
      rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
        CartesianMonoidalCategory.rightUnitor_inv_fst]
    exact congrArg (fun q => value q x) h
  · have h : ((ρ_ A).inv ≫ A ◁ p) ≫ CartesianMonoidalCategory.snd _ _ = toUnit A ≫ p := by
      rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc,
        CartesianMonoidalCategory.rightUnitor_inv_snd]
    exact congrArg (fun q => value q x) h

/-- A point of the ambient hom space is in the slice precisely when it
composes with the second structure arrow to give the first. -/
theorem mem_range_forget_iff {X : C} (a b : Slice X)
    (f : (a.left ⟶[CompactlyGeneratedWeakHausdorff.{u}] b.left).obj) :
    f ∈ Set.range (value ((forget X).map a b)) ↔
      value (eComp CompactlyGeneratedWeakHausdorff.{u} a.left b.left
        (ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} X))
        (f, value (eHomEquiv _ b.hom) PUnit.unit) = value (eHomEquiv _ a.hom) PUnit.unit := by
  rw [← pair_apply (eHomEquiv _ b.hom) f]
  constructor
  · rintro ⟨x, rfl⟩
    exact x.property
  · exact fun h => ⟨⟨f, h⟩, rfl⟩

end Slice

open LeanFormalizations.Quasicategories (EnrichedOver.nervePoint_map enrichedFunctorTransport)

section Nerve
open scoped TopologicalJoin

variable {C D : TopologicalCategory.{u, max u v}}

/-- The vertex given by an object in the singular enrichment. -/
def point (X : C) : Δ[0] ⟶ topologicalNerve C :=
  LeanFormalizations.Quasicategories.EnrichedOver.nervePoint
    (ForgetEnrichment.of SSet.{u} (show singularEnrichment C from X))

/-- The topological nerve map sends the vertex of an object to that of its image. -/
theorem point_map (X : C) (G : C ⟶ D) :
    point X ≫ topologicalNerveMap G =
      point ((show EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D from G).obj X) :=
  EnrichedOver.nervePoint_map
    (ForgetEnrichment.of SSet.{u} (show singularEnrichment C from X))
    (B := ForgetEnrichment SSet.{u} (singularEnrichment D))
    (enrichedFunctorTransport (C := C) (D := D) cgSingular G)

/-- The strict projection viewed as a morphism of topological categories. -/
def projection (X : C) : category X ⟶ C := forget X

/-- The cone with the original structure arrows as legs. -/
def cone (X : C) : topologicalJoin (category X) C ⟶ C :=
  (fibers X).cone C

/-- Restricting the cone to the left block recovers the strict projection. -/
theorem cone_inl (X : C) :
    topologicalJoinInl (category X) C ≫ cone X = projection X :=
  (fibers X).inclLeft_comp_cone C

/-- The cone is constant at `X` on the right block. -/
theorem cone_inr (X : C) :
    topologicalJoinInr (category X) C ≫ cone X =
      (show C ⟶ C from LeanFormalizations.Quasicategories.EnrichedOver.constant
        CompactlyGeneratedWeakHausdorff.{u} C
        (ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} X)) :=
  (fibers X).inclRight_comp_cone C

/-- The mixed maps in the topological cone are precisely the structure arrows. -/
theorem cone_mixed {X : C} (a : Slice X) (y : C) :
    (show EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u}
      (topologicalJoin (category X) C) C from cone X).map
        (LeanFormalizations.Quasicategories.EnrichedJoin.left a)
        (LeanFormalizations.Quasicategories.EnrichedJoin.right y) =
      eHomEquiv CompactlyGeneratedWeakHausdorff.{u} a.hom :=
  (fibers X).cone_map_mixed C a y

/-- Apply the nerve to the strict cone and restrict the right factor to the object vertex. -/
def nerveCone (X : C) : simplicialJoin (topologicalNerve (category X)) Δ[0] ⟶ topologicalNerve C :=
  simplicialJoinBifunctor.map (𝟙 (topologicalNerve (category X)) ×ₘ point X) ≫
    (topologicalNerveJoinIso (category X) C).inv ≫ topologicalNerveMap (cone X)

private theorem map_comp {E : TopologicalCategory.{u, max u v}} (G : C ⟶ D) (H : D ⟶ E) :
    topologicalNerveMap G ≫ topologicalNerveMap H = topologicalNerveMap (G ≫ H) :=
  (topologicalNerveFunctor.map_comp G H).symm

theorem nerveCone_inl (X : C) :
    simplicialJoinInl _ _ ≫ nerveCone X = topologicalNerveMap (projection X) := by
  rw [nerveCone, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
    ← Category.assoc, topologicalNerveJoinIso_inl, map_comp, cone_inl]

theorem nerveCone_inr (X : C) :
    simplicialJoinInr _ _ ≫ nerveCone X = point X := by
  rw [nerveCone, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInr _ _), topologicalNerveJoinIso_inr, map_comp,
    cone_inr, point_map]
  rfl

/-- The comparison from the nerve of the strict topological overcategory
to the simplicial overcategory at the chosen object. -/
def comparison (X : C) :
    topologicalNerve (category X) ⟶ simplicialOvercategory (point X) :=
  (simplicialOvercategoryHomEquiv (point X) _).symm ⟨nerveCone X, nerveCone_inr X⟩

/-- The join extension classifying the comparison is the actual nerve cone. -/
theorem comparison_homEquiv (X : C) :
    (simplicialOvercategoryHomEquiv (point X) _ (comparison X)).val = nerveCone X := by
  rw [comparison, Equiv.apply_symm_apply]

end Nerve

end StrictOvercategory

end

end HigherToposTheory

module

public import HigherToposTheory.Chapter1.BousfieldLocalizationExistence
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.EnrichedQuillenAdjunctions
public import HigherToposTheory.Chapter1.ModelCategoryHomotopyLocalSmallness
public import HigherToposTheory.Chapter5.CoherentNervePrecomposition
public import HigherToposTheory.Chapter5.LocalizationLeftAdjoints
public import HigherToposTheory.Chapter5.ModelNerveHomotopyCategory

import all HigherToposTheory.Chapter1.BousfieldLocalizationGenerators
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints

/-!
# Bousfield localizations from localizations of the underlying ∞-category

Let `A` be a left proper combinatorial simplicial model category. Its underlying ∞-category `N(A°)`
is the simplicial nerve of the full simplicial subcategory `A°` of fibrant-cofibrant objects.
[HTT Proposition A.3.7.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=930), April 2017,
printed p. 912, attaches to an accessible localization `L : N(A°) ⟶ C'` onto a full subcategory a
Bousfield localization `A'` of `A` such that

1. an object `X` is fibrant in `A'` if and only if it is fibrant in `A` and the object of
   `hN(A°) ≃ hA` which it gives lies in `hC'`;
2. a morphism `f` is a weak equivalence in `A'` if and only if `L` sends the morphism of
   `hN(A°) ≃ hA` which it gives to an isomorphism.

`exists_bousfieldLocalization_of_reflective` proves this when `C'` is the full subcategory of the
objects local for a small family `S` of edges of `N(A°)`. The printed hypothesis is instead that `L`
is accessible. The book passes from it to a small `S` by HTT Proposition 5.5.4.2, applied to
`N(A°)`, which is presentable by HTT Proposition A.3.7.6. Neither of these two results is proved in
this library. This is the only difference from the printed proposition.

The model structure `A'` is the localization of `A` at the morphisms given by `S`
(`exists_bousfieldLocalization`, HTT A.3.7.3). That theorem replaces them by cofibrations between
cofibrant objects. The comparison of locality in `N(A°)` with locality for the derived mapping
spaces of `A` is `BifibrantNerve.isLocal_iff_isFibrantMappingLocal`.

Here `A` is an ordinary category with a simplicial enrichment. The comparison `hN(A°) ≃ hA` is
therefore stated for the simplicial category `BifibrantObject A`. The corresponding functor
`SplitUniverseQuillen.ObjectPresentation.bifibrantNerveToLocalization` is for model structures on
the category underlying an enriched category.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open MorphismProperty Opposite SSet
open scoped Simplicial

universe w u v

namespace HigherToposTheory

noncomputable section

variable (C : Type v) [Category.{u} C] [SimplicialCategory C] [original : ModelCategory C]

/-- The underlying ∞-category `N(A°)` of a simplicial model category `A`: the simplicial nerve of
the full simplicial subcategory `A°` of fibrant-cofibrant objects. -/
abbrev bifibrantNerve : SSet.{max u v} := SimplicialNerve (BifibrantObject C)

namespace BifibrantNerve

variable {C}

/-- The object of `A` given by a vertex of `N(A°)`. -/
@[expose] def object (z : (bifibrantNerve C) _⦋0⦌) : C :=
  (simplicialNerveVertexEquiv (BifibrantObject C) z).obj

instance (z : (bifibrantNerve C) _⦋0⦌) : IsCofibrant (object z) :=
  (simplicialNerveVertexEquiv (BifibrantObject C) z).property.1

instance (z : (bifibrantNerve C) _⦋0⦌) : IsFibrant (object z) :=
  (simplicialNerveVertexEquiv (BifibrantObject C) z).property.2

/-- The morphism of `A` given by an edge of `N(A°)`. -/
@[expose] def morphism {x y : (bifibrantNerve C) _⦋0⦌} (e : Edge x y) : object x ⟶ object y :=
  (homOfNerveEdge e).hom

/-- `N(A°)` is an ∞-category. -/
theorem quasicategory (hC : IsSimplicialModelCategory.{u} C) : (bifibrantNerve C).Quasicategory :=
  @CategoryTheory.SimplicialNerve.quasicategory (BifibrantObject C) _ _
    fun X Y ↦ IsSimplicialModelCategory.kanComplex_eHom hC X.obj Y.obj

/-- Morphisms of `A°` joined by an edge of the simplicial Hom become equal in `hA`. -/
theorem localized_map_eq_of_edge (hC : IsSimplicialModelCategory.{u} C) {X Y : BifibrantObject C}
    (f g : X ⟶ Y) (w : Edge (simplicialHomVertex f) (simplicialHomVertex g)) :
    (BifibrantObject.ι ⋙ (weakEquivalences C).Q).map f =
      (BifibrantObject.ι ⋙ (weakEquivalences C).Q).map g := by
  obtain ⟨T, hT⟩ := hC
  have h := T.map_eq_of_mappingEdge hT X.obj Y.obj (weakEquivalences C).Q
    (x := simplicialHomVertex f.hom) (y := simplicialHomVertex g.hom) w
  rwa [T.mappingVertexEquiv_simplicialHomVertex, T.mappingVertexEquiv_simplicialHomVertex] at h

/-- The comparison `hN(A°) ⥤ hA` from the homotopy category of the underlying ∞-category to the
localization of `A` at the weak equivalences. It sends the class of an edge to the image of the
morphism which gives the edge. -/
@[expose] def toLocalization (hC : IsSimplicialModelCategory.{u} C) :
    (bifibrantNerve C).HomotopyCategory ⥤ (weakEquivalences C).Localization :=
  simplicialNerveHomotopyLift (BifibrantObject.ι ⋙ (weakEquivalences C).Q)
    fun _ _ f g w ↦ localized_map_eq_of_edge hC f g w

variable (hC : IsSimplicialModelCategory.{u} C)

theorem toLocalization_obj_mk (x : (bifibrantNerve C) _⦋0⦌) :
    (toLocalization hC).obj (HomotopyCategory.mk x) = (weakEquivalences C).Q.obj (object x) := rfl

theorem toLocalization_map_homMk {x y : (bifibrantNerve C) _⦋0⦌} (e : Edge x y) :
    (toLocalization hC).map (HomotopyCategory.homMk e) =
      (weakEquivalences C).Q.map (morphism e) :=
  simplicialNerveHomotopyLift_map _ _ e

private theorem toLocalization_map_bijective (X Y : BifibrantObject C) :
    Function.Bijective (fun φ : (toSimplicialNerveHomotopyCategory (BifibrantObject C)).obj X ⟶
      (toSimplicialNerveHomotopyCategory (BifibrantObject C)).obj Y ↦
        (toLocalization hC).map φ) := by
  obtain ⟨T, hT⟩ := hC
  refine simplicialNerveHomotopyLift_map_bijective _ _ X Y (fun k ↦ ?_) fun f g h ↦ ?_
  · obtain ⟨g, hg⟩ := map_surjective_of_isLocalization (weakEquivalences C).Q X.obj Y.obj k
    exact ⟨ObjectProperty.homMk g, hg⟩
  · refine T.mappingEdge_of_map_eq hT X.obj Y.obj (weakEquivalences C).Q
      (x := simplicialHomVertex f.hom) (y := simplicialHomVertex g.hom) ?_
    rw [T.mappingVertexEquiv_simplicialHomVertex, T.mappingVertexEquiv_simplicialHomVertex]
    exact h

/-- **The homotopy category of `N(A°)`.** The comparison `hN(A°) ⥤ hA` is an equivalence. -/
instance : (toLocalization hC).IsEquivalence := by
  have key (x y : (bifibrantNerve C).HomotopyCategory) :
      Function.Bijective fun φ : x ⟶ y ↦ (toLocalization hC).map φ := by
    induction x using HomotopyCategory.rec with | mk x
    induction y using HomotopyCategory.rec with | mk y
    obtain ⟨X, rfl⟩ := (simplicialNerveVertexEquiv _).symm.surjective x
    obtain ⟨Y, rfl⟩ := (simplicialNerveVertexEquiv _).symm.surjective y
    exact toLocalization_map_bijective hC X Y
  exact
    { faithful := ⟨fun h ↦ (key _ _).1 h⟩
      full := ⟨fun g ↦ (key _ _).2 g⟩
      essSurj := ⟨fun Z ↦ by
        let e := bifibrantHomotopyCategoryEquivLocalization (weakEquivalences C).Q
        obtain ⟨X, hX⟩ := BifibrantObject.toHoCat_obj_surjective (e.functor.objPreimage Z)
        exact ⟨(toSimplicialNerveHomotopyCategory _).obj X,
          ⟨((bifibrantHomotopyCategoryEquivLocalizationIso (weakEquivalences C).Q).app X).symm ≪≫
            e.functor.mapIso (eqToIso hX) ≪≫ e.functor.objObjPreimageIso Z⟩⟩⟩ }

variable (T : SimplicialTensorCotensor.{u} (C := C)) (hT : T.IsModelCompatible)

/-- Precomposition with an edge of `N(A°)` is an isomorphism on the mapping spaces into `z` if and
only if precomposition with its image in `hA` is an isomorphism on the derived mapping spaces. -/
theorem isIso_homotopyHomPrecompose_iff_derived {x y : (bifibrantNerve C) _⦋0⦌} (e : Edge x y)
    (z : (bifibrantNerve C) _⦋0⦌) :
    IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e)
        (SimplicialMap.homotopyEnrichmentVertex (bifibrantNerve C) z)) ↔
      IsIso ((derivedMappingInto T hT (object z)).map
        ((toLocalization hC).map (HomotopyCategory.homMk e)).op) := by
  refine Iff.trans ?_ (iff_of_eq (congrArg
    (fun f ↦ IsIso ((derivedMappingInto T hT (object z)).map (Quiver.Hom.op f)))
      (toLocalization_map_homMk hC e).symm))
  exact (isIso_homotopyHomPrecompose_iff_eHomWhiskerRight
    (fun X Y : BifibrantObject C ↦
      IsSimplicialModelCategory.kanComplex_eHom ⟨T, hT⟩ X.obj Y.obj) e z).trans
    (isIso_derivedMappingInto_map_iff T hT (object z) (morphism e)).symm

variable {K : Type w} (S : K → ((Δ[1] : SSet.{max u v}) ⟶ bifibrantNerve C))

/-- The morphisms of `A` underlying a family of edges of `N(A°)`. -/
@[expose] def underlyingMaps : MorphismProperty C :=
  ofHoms fun k ↦ morphism (Edge.mk' (SSet.yonedaEquiv (S k)))

/-- A vertex of `N(A°)` is `S`-local if and only if the object of `A` which it gives is local, for
the derived mapping spaces, with respect to the morphisms of `A` given by `S`. -/
theorem isLocal_iff_isFibrantMappingLocal (z : (bifibrantNerve C) _⦋0⦌) :
    LocalizationLeftAdjoints.IsLocal S z ↔
      IsFibrantMappingLocal T hT (bousfieldGenerators (underlyingMaps S)) (object z) := by
  rw [isFibrantMappingLocal_bousfieldGenerators_iff]
  have key (k : K) := (isIso_homotopyHomPrecompose_iff_derived ⟨T, hT⟩ T hT
    (Edge.mk' (SSet.yonedaEquiv (S k))) z).trans (iff_of_eq (congrArg
      (fun f ↦ IsIso ((derivedMappingInto T hT (object z)).map (Quiver.Hom.op f)))
        (toLocalization_map_homMk ⟨T, hT⟩ _)))
  constructor
  · rintro h _ _ _ ⟨k⟩
    exact (key k).1 (h k)
  · exact fun h k ↦ (key k).2 (h _ (ofHoms.mk k))

private theorem isIso_map_op_counit {A B D : Type*} [Category* A] [Category* B] [Category* D]
    (Φ : A ⥤ B) [Φ.IsEquivalence] (F : Bᵒᵖ ⥤ D) {X Y : B} (q : X ⟶ Y) :
    IsIso (F.map (Φ.map (Φ.inv.map q)).op) ↔ IsIso (F.map q.op) :=
  NatIso.isIso_map_iff (Functor.isoWhiskerRight (NatIso.op Φ.asEquivalence.counitIso.symm) F) q.op

/-- Isomorphic objects of the homotopy category give the same derived locality test. -/
private theorem isIso_derivedMappingInto_congr {Z X : C} [IsCofibrant Z] [IsFibrant Z] [IsFibrant X]
    (e : (weakEquivalences C).Q.obj Z ≅ (weakEquivalences C).Q.obj X)
    {A B : (weakEquivalences C).Localization} (g : A ⟶ B) :
    IsIso ((derivedMappingInto T hT Z).map g.op) ↔
      IsIso ((derivedMappingInto T hT X).map g.op) := by
  obtain ⟨p, hp⟩ := map_surjective_of_isLocalization (weakEquivalences C).Q Z X e.hom
  have : WeakEquivalence p :=
    (weakEquivalence_iff_localization_isIso p).2 (hp.symm ▸ inferInstance)
  have h := isFibrantMappingLocal_iff_of_weakEquivalence T hT (ofHoms fun _ : Unit ↦ g) p
  have key (W : C) [IsFibrant W] : IsFibrantMappingLocal T hT (ofHoms fun _ : Unit ↦ g) W ↔
      IsIso ((derivedMappingInto T hT W).map g.op) := by
    constructor
    · exact fun h ↦ h g.op (ofHoms.mk (f := fun _ : Unit ↦ g) ())
    · rintro h ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩
      exact h
  rwa [key, key] at h

variable {S} in
/-- For a fibrant object `X` of `A`, derived locality for the maps underlying `S` is `S`-locality
of the object of `hN(A°)` given by `X`. -/
theorem isFibrantMappingLocal_iff_inv {P : ObjectProperty (bifibrantNerve C).HomotopyCategory}
    (hS : ∀ z, P (HomotopyCategory.mk z) ↔ LocalizationLeftAdjoints.IsLocal S z)
    (X : C) [IsFibrant X] :
    IsFibrantMappingLocal T hT (bousfieldGenerators (underlyingMaps S)) X ↔
      P ((toLocalization hC).inv.obj ((weakEquivalences C).Q.obj X)) := by
  let Φ := toLocalization hC
  obtain ⟨z, hz⟩ : ∃ z, HomotopyCategory.mk z = Φ.inv.obj ((weakEquivalences C).Q.obj X) :=
    ⟨_, rfl⟩
  let e : (weakEquivalences C).Q.obj (object z) ≅ (weakEquivalences C).Q.obj X :=
    Φ.mapIso (eqToIso hz) ≪≫ Φ.asEquivalence.counitIso.app _
  change _ ↔ P (Φ.inv.obj _)
  rw [← hz, hS, isLocal_iff_isFibrantMappingLocal T hT,
    isFibrantMappingLocal_bousfieldGenerators_iff, isFibrantMappingLocal_bousfieldGenerators_iff]
  exact forall₄_congr fun A B i hi ↦ (isIso_derivedMappingInto_congr T hT e _).symm

/-- A reflection of `N(A°)` onto a full subcategory inverts exactly the morphisms which are inverted
by the derived mapping spaces into the objects of the subcategory. -/
theorem isIso_map_reflection_iff (P : ObjectProperty (bifibrantNerve C).HomotopyCategory)
    {L : bifibrantNerve C ⟶ (fullSubcategory (bifibrantNerve C) P : SSet.{max u v})}
    (hadj : IsQuasicategoryLeftAdjoint L (fullSubcategory (bifibrantNerve C) P).ι)
    {x y : (bifibrantNerve C).HomotopyCategory} (φ : x ⟶ y) :
    IsIso ((mapHomotopyCategory L).map φ) ↔ ∀ z, P (HomotopyCategory.mk z) →
      IsIso ((derivedMappingInto T hT (object z)).map ((toLocalization hC).map φ).op) := by
  have : (bifibrantNerve C).Quasicategory := quasicategory ⟨T, hT⟩
  have : (fullSubcategory (bifibrantNerve C) P : SSet.{max u v}).Quasicategory :=
    fullSubcategory_quasicategory P
  induction x using HomotopyCategory.rec with | mk x
  induction y using HomotopyCategory.rec with | mk y
  obtain ⟨e, rfl⟩ := exists_edge_simplicialNerve φ
  refine (LocalizationLeftAdjoints.isIso_map_edge_iff_preHom_rightAdjoint hadj e).trans ?_
  have key (z : (bifibrantNerve C) _⦋0⦌) := isIso_homotopyHomPrecompose_iff_derived hC T hT e z
  exact ⟨fun h z hz ↦ (key z).1 (h ⟨z, (mem_fullSubcategory_obj_zero P z).2 hz⟩),
    fun h z ↦ (key _).2 (h _ ((mem_fullSubcategory_obj_zero P _).1 z.property))⟩

/-- The preceding theorem for the morphism of `hN(A°)` given by a morphism `q` of `hA`. -/
theorem isIso_map_reflection_inv_iff (P : ObjectProperty (bifibrantNerve C).HomotopyCategory)
    {L : bifibrantNerve C ⟶ (fullSubcategory (bifibrantNerve C) P : SSet.{max u v})}
    (hadj : IsQuasicategoryLeftAdjoint L (fullSubcategory (bifibrantNerve C) P).ι)
    {X Y : (weakEquivalences C).Localization} (q : X ⟶ Y) :
    IsIso ((mapHomotopyCategory L).map ((toLocalization hC).inv.map q)) ↔
      ∀ z, P (HomotopyCategory.mk z) → IsIso ((derivedMappingInto T hT (object z)).map q.op) :=
  (isIso_map_reflection_iff hC T hT P hadj _).trans
    (forall₂_congr fun _ _ ↦ isIso_map_op_counit (toLocalization hC) _ q)

end BifibrantNerve

open BifibrantNerve

variable {C}

/-- **HTT Proposition A.3.7.8**, for the localizations given by small sets of morphisms. Let `A` be
a left proper combinatorial simplicial model category, `S` a small family of edges of `N(A°)`, and
`L` a left adjoint of the inclusion of the full subcategory `P` of `S`-local objects of `N(A°)`.
Then `A` has a Bousfield localization `A'` with the following properties. An object `X` of `A` is
fibrant in `A'` if and only if it is fibrant in `A` and its object of `hN(A°) ≃ hA` lies in `P`. A
morphism `f` of `A` is a weak equivalence in `A'` if and only if `L` sends its morphism of
`hN(A°) ≃ hA` to an isomorphism. The model structure `A'` is again combinatorial, simplicial and
left proper.

The printed hypothesis is that `L` is an accessible localization. Such an `L` is a localization as
above by HTT 5.5.4.2 and the presentability of `N(A°)` (HTT A.3.7.6), which are not proved here. -/
theorem exists_bousfieldLocalization_of_reflective
    (hcomb : IsCombinatorialModelCategory.{w} C) (hL : IsLeftProper C)
    (hC : IsSimplicialModelCategory.{u} C)
    (P : ObjectProperty (bifibrantNerve C).HomotopyCategory)
    {L : bifibrantNerve C ⟶ (fullSubcategory (bifibrantNerve C) P : SSet.{max u v})}
    (hadj : IsQuasicategoryLeftAdjoint L (fullSubcategory (bifibrantNerve C) P).ι)
    {K : Type w} (S : K → ((Δ[1] : SSet.{max u v}) ⟶ bifibrantNerve C))
    (hS : ∀ z, P (HomotopyCategory.mk z) ↔ LocalizationLeftAdjoints.IsLocal S z) :
    ∃ A' : LeftBousfieldLocalization C,
      (letI := A'.model; IsCombinatorialModelCategory.{w} C) ∧
      (letI := A'.model; IsSimplicialModelCategory.{u} C) ∧
      (letI := A'.model; IsLeftProper C) ∧
      (∀ X : C, modelIsFibrant A'.model X ↔
        IsFibrant X ∧ P ((toLocalization hC).inv.obj ((weakEquivalences C).Q.obj X))) ∧
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), modelWeakEquivalences A'.model f ↔
        IsIso ((mapHomotopyCategory L).map
          ((toLocalization hC).inv.map ((weakEquivalences C).Q.map f))) := by
  obtain ⟨T, hT⟩ := id hC
  have := hcomb.isLocallyPresentable
  obtain ⟨I, J, _, _, hI, hJ, -, -⟩ := hcomb.exists_generators
  have : IsSmall.{w} (underlyingMaps S) := isSmall_ofHoms _
  obtain ⟨M, hc, hw, hI', hJ', hTM, hLM, hf⟩ :=
    exists_bousfieldLocalization.{w} T hT hL I J hI hJ (underlyingMaps S)
  let : ModelCategory C := original
  have hle : modelWeakEquivalences original ≤ modelWeakEquivalences M :=
    hw ▸ weakEquivalences_le_bousfieldWeakEquivalences T hT _
  have hM₁ : letI := M; IsCombinatorialModelCategory.{w} C :=
    letI := M; ⟨inferInstance, hI', hJ'⟩
  have hM₂ : letI := M; IsSimplicialModelCategory.{u} C := letI := M; ⟨T, hTM⟩
  refine ⟨⟨M, hc, hle⟩, hM₁, hM₂, hLM, fun X ↦ ?_, fun X Y f ↦ ?_⟩
  · refine (hf X).trans (and_congr_right fun hX ↦ ?_)
    have : IsFibrant X := hX
    exact (bousfieldLocalObjects_obj_iff T hT _ X).trans
      (isFibrantMappingLocal_iff_inv hC T hT hS X)
  · refine (iff_of_eq (congrFun (congrFun (congrFun hw X) Y) f)).trans ?_
    refine Iff.trans ?_ (isIso_map_reflection_inv_iff hC T hT P hadj _).symm
    let Φ := toLocalization hC
    refine ⟨fun h z hz ↦ h _ ((isLocal_iff_isFibrantMappingLocal T hT S z).1
      ((hS z).1 hz)), fun h X hX hloc ↦ ?_⟩
    obtain ⟨z, hz⟩ : ∃ z, HomotopyCategory.mk z = Φ.inv.obj ((weakEquivalences C).Q.obj X) :=
      ⟨_, rfl⟩
    have hP := (isFibrantMappingLocal_iff_inv hC T hT hS X).1 hloc
    exact (isIso_derivedMappingInto_congr T hT
      (Φ.mapIso (eqToIso hz) ≪≫ Φ.asEquivalence.counitIso.app _) _).1 (h z (hz ▸ hP))

end

end HigherToposTheory

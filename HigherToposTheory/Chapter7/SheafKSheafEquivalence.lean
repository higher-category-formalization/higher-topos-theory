module

public import HigherToposTheory.Chapter7.DirectImageSheaves
public import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
public import HigherToposTheory.Chapter7.LeftExactFilteredColimits
public import HigherToposTheory.Chapter7.PointwiseRightKanRestriction
public import HigherToposTheory.Chapter7.SmallColimitsLeftExact

import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.SpacesLimitExistence
import all HigherToposTheory.Chapter7.DirectImageSheaves
import all HigherToposTheory.Chapter7.KSheafLocality
import all HigherToposTheory.Chapter7.PosetSquareFamilies
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# The equivalence between sheaves and `K`-sheaves

Let `X` be a locally compact Hausdorff space and `C` a quasicategory with small limits, in which
small filtered colimits exist and are left exact. Let `Shv_KU(X; C)` be the full subcategory of all
presheaves on the compact and open subsets of `X` which satisfy the equivalent conditions of
[HTT Theorem 7.3.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=789). We prove
[HTT Corollary 7.3.4.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=791): the restrictions
```
  Shv(X; C) ⟵ Shv_KU(X; C) ⟶ Shv_K(X; C)
```
to the open and to the compact subsets are equivalences. In fact both are trivial Kan fibrations.
This follows from the uniqueness of Kan extensions, because an object of `Shv_KU(X; C)` is a left
Kan extension of a sheaf, and a right Kan extension of a `K`-sheaf.

A section of the first restriction, followed by the second one, is an equivalence from `Shv(X; C)`
to `Shv_K(X; C)`. It sends a sheaf `F` to the `K`-sheaf whose value at a compact set `K` is the
colimit of the values `F(U)` for all open neighbourhoods `U` of `K`. In the other direction, a
`K`-sheaf `G` is sent to the sheaf whose value at `U` is the limit of the values `G(K)` for all
compact subsets `K` of `U`.

## Comparison with the printed statement

- The printed corollary says "locally compact topological space". The definitions of `K`-sheaves and
  of `Shv_KU(X; C)` in print assume that `X` is also Hausdorff, and we do so here.
- In print `C` is a presentable ∞-category in which filtered colimits are left exact. Such a `C` has
  small colimits by definition and small limits by HTT Corollary 5.5.2.4, and only this is used.
  Presentable ∞-categories are not formalized yet, so we assume small limits and colimits instead.
  See `SmallColimitsLeftExact` for the assumption on filtered colimits. Small limits are needed only
  for the restriction to the compact subsets.
- For the size of `X` see `SheavesAndKSheaves`. For a space `X : Type u`, the case `C = spaces.{u}`
  is stated for `ULift.{u + 1} X`.

## Main definitions and results

- `compactOrOpenSheaves X C`: the full subcategory `Shv_KU(X; C)`, with
  `mem_compactOrOpenSheaves_iff_isSheaf` and `mem_compactOrOpenSheaves_iff_isKSheaf`.
- `restrictionToSheaves` and `restrictionToKSheaves`: the two restrictions, with
  `trivialKanFibrations_restrictionToSheaves` and `trivialKanFibrations_restrictionToKSheaves`.
- `sheavesToKSheaves` and `kSheavesToSheaves`: the two equivalences. They are inverse to each other
  up to homotopy.
- `exists_isColimitDiagram_sheavesToKSheaves` and `exists_isLimitDiagram_kSheavesToSheaves`: the
  description on objects. `kSheafDiagram_sheavesToKSheaves_of_isCompact`: sheaves and `K`-sheaves
  agree on sets that are compact and open.
- `categoricalEquivalences_sheavesToKSheaves_spaces`: the equivalence of `Shv(X)` and `Shv_K(X)`.
-/

public section

open CategoryTheory MonoidalClosed MorphismProperty Opposite SSet TopologicalSpace
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.KSheafLocality
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

/-- Every diagram in `C` whose shape is degreewise `v`-small has a limit diagram. -/
@[expose] def AdmitsSmallLimits (C : SSet.{u}) : Prop :=
  ∀ {K : SSet.{u}} [FunctorToTypes.Small.{v} K] (d : K ⟶ C),
    ∃ q : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q

/-- The ∞-category of spaces has small limits. -/
theorem admitsSmallLimits_spaces : AdmitsSmallLimits.{u + 1, u} spaces.{u} := fun {_} _ d ↦
  (exists_limitDiagram_spaces d).imp fun _ h ↦ ⟨h.1, h.2.2⟩

/-! ### Preliminaries -/

/-- Two maps into the source of a trivial Kan fibration are homotopic if they have the same
composite with it. -/
theorem areHomotopic_of_comp_trivialKanFibration {K Y Z : SSet.{u}} {p : Y ⟶ Z}
    (hp : trivialKanFibrations p) {f g : K ⟶ Y} (h : f ≫ p = g ≫ p) : AreHomotopic f g := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp
  rw [areHomotopic_iff_functionSpaceIsoClass_eq]
  refine (bijective_hoIsoClasses_of_rlp_monomorphisms (rlp_monomorphisms_ihom_map K hp)).1 ?_
  rw [SSet.post_functionSpaceIsoClass, SSet.post_functionSpaceIsoClass, h]

private theorem categoricalEquivalences_of_trivialKanFibrations {Y Z : SSet.{u}} {p : Y ⟶ Z}
    (hp : trivialKanFibrations p) : SSet.categoricalEquivalences p := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp
  exact SSet.categoricalEquivalence_of_rlp_monomorphisms hp

private theorem small_of_iso {K K' : SSet.{u}} (e : K ≅ K') [FunctorToTypes.Small.{v} K] :
    FunctorToTypes.Small.{v} K' := fun n ↦
  small_of_injective (ConcreteCategory.bijective_of_isIso (e.inv.app n)).1

/-- An isomorphism of partially ordered sets induces an isomorphism of the nerves of their
opposites. -/
private def nerveOpOrderIso {P P' : Type u} [PartialOrder P] [PartialOrder P'] (e : P ≃o P') :
    nerve Pᵒᵖ ≅ nerve P'ᵒᵖ where
  hom := nerveMap e.monotone.functor.op
  inv := nerveMap e.symm.monotone.functor.op
  hom_inv_id := by
    apply KSheafLocality.nerve_hom_ext_of_thin_apply
    exact fun x ↦ ComposableArrows.ext₀ (congrArg op (e.symm_apply_apply (x.obj 0).unop))
  inv_hom_id := by
    apply KSheafLocality.nerve_hom_ext_of_thin_apply
    exact fun x ↦ ComposableArrows.ext₀ (congrArg op (e.apply_symm_apply (x.obj 0).unop))

namespace CompactOrOpen

variable (X : Type u) [TopologicalSpace X] (C : SSet.{u})

/-- The open subsets form a full subcategory of the compact and open subsets. -/
private def openIso : nerve (Opens X)ᵒᵖ ≅
    (fullSubcategory (nerve (CompactOrOpen X)ᵒᵖ) (posetObjProp fun S ↦ IsOpen S.1) : SSet.{u}) :=
  nerveOpOrderIso (P' := posetSub fun S : CompactOrOpen X ↦ IsOpen S.1)
    { toFun U := ⟨fromOpen U, U.2⟩
      invFun S := ⟨S.1.1, S.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl } ≪≫ posetFullIso _

private theorem openIso_hom_ι : (openIso X).hom ≫ (fullSubcategory _ _).ι = iU X := by
  rw [openIso, Iso.trans_hom, Category.assoc, posetFullIso_hom_ι]
  rfl

/-- The compact subsets form a full subcategory of the compact and open subsets. -/
private def compactIso : (nerve (CompactSubsets X)).op ≅
    (fullSubcategory (nerve (CompactOrOpen X)ᵒᵖ) (posetObjProp fun S ↦ IsCompact S.1) : SSet.{u}) :=
  (nerveOpIso _).symm ≪≫ nerveOpOrderIso (P' := posetSub fun S : CompactOrOpen X ↦ IsCompact S.1)
    { toFun K := ⟨fromCompact K, K.2⟩
      invFun S := ⟨S.1.1, S.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl } ≪≫ posetFullIso _

private theorem compactIso_hom_ι : (compactIso X).hom ≫ (fullSubcategory _ _).ι = iK X := by
  rw [compactIso, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, posetFullIso_hom_ι]
  rfl

/-- The two identifications of vertices of `Fun(N(K(X))ᵒᵖ, C)` with diagrams agree. -/
private theorem kPresheafVertexEquiv_apply (F : (nerve (CompactSubsets X)).op ⟶ C) :
    kPresheafVertexEquiv X C (functionSpaceVertexEquiv _ C F) = F := by
  apply (kPresheafVertexEquiv X C).symm.injective
  rw [Equiv.symm_apply_apply]
  apply (functionSpaceVertexEquiv _ C).symm.injective
  rw [Equiv.symm_apply_apply]
  refine Eq.trans ?_ (PosetSquareFamily.functionSpaceVertexEquiv_symm_curry
    (CartesianMonoidalCategory.fst _ (Δ[0] : SSet.{u}) ≫ F)
    (SSet.stdSimplex.obj₀Equiv.symm 0)).symm
  rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

variable {X C} in
/-- The vertices of `Shv_K(X; C)` are the `K`-sheaves. -/
theorem mem_kSheaves_vertex [T2Space X] (F : (nerve (CompactSubsets X)).op ⟶ C) :
    functionSpaceVertexEquiv _ C F ∈ (kSheaves X C).obj (op ⦋0⦌) ↔ IsKSheaf F := by
  rw [kSheaves, mem_fullSubcategory_obj_zero]
  exact iff_of_eq (congrArg IsKSheaf (kPresheafVertexEquiv_apply X C F))

/-! ### The full subcategory `Shv_KU(X; C)` -/

/-- The presheaves on the compact and open subsets of `X` which satisfy condition (2) of HTT Theorem
7.3.4.9: the restriction to the open subsets is a sheaf, and the presheaf is a left Kan extension of
it. -/
@[expose] def compactOrOpenSheafObjects :
    ObjectProperty ((ihom (nerve (CompactOrOpen X)ᵒᵖ)).obj C).HomotopyCategory := fun x ↦
  let F := (functionSpaceVertexEquiv _ C).symm (HomotopyCategory.objEquiv x)
  IsSheaf (iU X ≫ F) ∧ IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen X ↦ IsOpen S.1) F

/-- **HTT Corollary 7.3.4.10.** The full subcategory `Shv_KU(X; C)` of `Fun(N(K(X) ∪ U(X))ᵒᵖ, C)`
on the presheaves which satisfy the equivalent conditions of HTT Theorem 7.3.4.9. The definition
uses condition (2) and makes sense for every space `X` and every `C`. The two conditions are known
to be equivalent only under the assumptions of `mem_compactOrOpenSheaves_iff_isKSheaf`. -/
abbrev compactOrOpenSheaves : ((ihom (nerve (CompactOrOpen X)ᵒᵖ)).obj C).Subcomplex :=
  fullSubcategory _ (compactOrOpenSheafObjects X C)

variable {X C}

/-- The vertices of `Shv_KU(X; C)` are the presheaves that satisfy condition (2) of HTT Theorem
7.3.4.9. -/
theorem mem_compactOrOpenSheaves_iff_isSheaf (F : nerve (CompactOrOpen X)ᵒᵖ ⟶ C) :
    functionSpaceVertexEquiv _ C F ∈ (compactOrOpenSheaves X C).obj (op ⦋0⦌) ↔
      IsSheaf (iU X ≫ F) ∧
        IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen X ↦ IsOpen S.1) F := by
  rw [mem_fullSubcategory_obj_zero]
  change (IsSheaf (iU X ≫ (functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C F)) ∧
    IsPointwiseLeftKan _ ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C F))) ↔ _
  rw [Equiv.symm_apply_apply]

/-- The vertices of `Shv_KU(X; C)` are the presheaves that satisfy condition (1) of HTT Theorem
7.3.4.9. -/
theorem mem_compactOrOpenSheaves_iff_isKSheaf [T2Space X] [LocallyCompactSpace X] [Small.{v} X]
    [C.Quasicategory] (hC : HasLeftExactFilteredColimits.{u, v} C)
    (F : nerve (CompactOrOpen X)ᵒᵖ ⟶ C) :
    functionSpaceVertexEquiv _ C F ∈ (compactOrOpenSheaves X C).obj (op ⦋0⦌) ↔
      IsKSheaf (iK X ≫ F) ∧
        IsPointwiseRightKan (posetObjProp fun S : CompactOrOpen X ↦ IsCompact S.1) F :=
  (mem_compactOrOpenSheaves_iff_isSheaf F).trans
    (isKSheaf_and_isPointwiseRightKan_iff X hC F).symm

variable (X C)

/-- The restriction `Shv_KU(X; C) ⟶ Shv(X; C)` to the open subsets. -/
def restrictionToSheaves :
    (compactOrOpenSheaves X C : SSet.{u}) ⟶ (sheavesOfSpace X C : SSet.{u}) :=
  fullSubcategoryPre (iU X) fun F hF ↦
    (mem_sheavesOfSpace_vertex _).2 ((mem_compactOrOpenSheaves_iff_isSheaf F).1 hF).1

@[reassoc]
theorem restrictionToSheaves_ι : restrictionToSheaves X C ≫ (sheavesOfSpace X C).ι =
    (compactOrOpenSheaves X C).ι ≫ (pre (iU X)).app C :=
  fullSubcategoryPre_ι _ _

variable [T2Space X] [LocallyCompactSpace X] [Small.{v} X] [C.Quasicategory]

/-- The restriction `Shv_KU(X; C) ⟶ Shv_K(X; C)` to the compact subsets. -/
def restrictionToKSheaves (hC : HasLeftExactFilteredColimits.{u, v} C) :
    (compactOrOpenSheaves X C : SSet.{u}) ⟶ (kSheaves X C : SSet.{u}) :=
  fullSubcategoryPre (iK X) fun F hF ↦
    (mem_kSheaves_vertex _).2 ((mem_compactOrOpenSheaves_iff_isKSheaf hC F).1 hF).1

@[reassoc]
theorem restrictionToKSheaves_ι (hC : HasLeftExactFilteredColimits.{u, v} C) :
    restrictionToKSheaves X C hC ≫ (kSheaves X C).ι =
      (compactOrOpenSheaves X C).ι ≫ (pre (iK X)).app C :=
  fullSubcategoryPre_ι _ _

omit [T2Space X] [LocallyCompactSpace X] in
private theorem small_compactOrOpen : Small.{v} (CompactOrOpen X) := by
  have : Small.{v} (Set X) := small_of_injective (β := Set (Shrink.{v} X))
    (Set.image_injective.2 (equivShrink X).injective)
  infer_instance

omit [T2Space X] [LocallyCompactSpace X] in
/-- **HTT Corollary 7.3.4.10, open subsets.** The restriction `Shv_KU(X; C) ⟶ Shv(X; C)` is a
trivial Kan fibration. This only uses that small filtered colimits exist in `C`. The space `X` is
arbitrary here, and `Shv_KU(X; C)` consists of the presheaves which satisfy condition (2) of HTT
Theorem 7.3.4.9. -/
theorem trivialKanFibrations_restrictionToSheaves (hC : HasLeftExactFilteredColimits.{u, v} C) :
    trivialKanFibrations (restrictionToSheaves X C) := by
  refine trivialKanFibrations_restriction_of_isPointwiseLeftKan (openIso X) (openIso_hom_ι X)
    (fun F ↦ ?_) (fun F₀ _ x ↦ ?_) (restrictionToSheaves_ι X C)
  · rw [← mem_fullSubcategory_obj_zero (compactOrOpenSheafObjects X C),
      ← mem_fullSubcategory_obj_zero (sheafObjects X C),
      mem_sheavesOfSpace_vertex, and_comm]
    exact mem_compactOrOpenSheaves_iff_isSheaf F
  · -- The colimit over the open sets that contain a given set is filtered.
    obtain ⟨S, rfl⟩ := nerveVertex_surjective x
    have := small_compactOrOpen.{u, v} X
    let e := posetCommaIso (fun S : CompactOrOpen X ↦ IsOpen S.1) S.unop
    have := small_nerve_op_posetSubAbove.{u, v} (fun S : CompactOrOpen X ↦ IsOpen S.1) S.unop
    have := small_of_iso.{u, v} e
    have hfilt : IsFiltered (commaLink (posetObjProp fun S : CompactOrOpen X ↦ IsOpen S.1)
        (posetOpVertex S.unop)) :=
      (isKappaFiltered_iff_of_iso e _).1 (isFiltered_nerve_op_posetSubAbove
        ⟨fromOpen ⊤, Set.subset_univ _, isOpen_univ⟩
        fun A hA B hB ↦ ⟨⟨A.1 ∩ B.1, .inr (hA.2.inter hB.2)⟩,
          ⟨Set.subset_inter hA.1 hB.1, hA.2.inter hB.2⟩, Set.inter_subset_left,
          Set.inter_subset_right⟩)
    obtain ⟨L⟩ := hC _ hfilt
    exact L.exists_isColimitDiagram _

/-- **HTT Corollary 7.3.4.10, compact subsets.** The restriction `Shv_KU(X; C) ⟶ Shv_K(X; C)` is a
trivial Kan fibration. -/
theorem trivialKanFibrations_restrictionToKSheaves (hC : HasLeftExactFilteredColimits.{u, v} C)
    (hLim : AdmitsSmallLimits.{u, v} C) :
    trivialKanFibrations (restrictionToKSheaves X C hC) := by
  refine trivialKanFibrations_restriction_of_isPointwiseRightKan (compactIso X) (compactIso_hom_ι X)
    (fun F ↦ ?_) (fun F₀ _ x ↦ ?_) (restrictionToKSheaves_ι X C hC)
  · rw [← mem_fullSubcategory_obj_zero (compactOrOpenSheafObjects X C),
      ← mem_fullSubcategory_obj_zero (kSheafProperty X C),
      and_comm]
    exact (mem_compactOrOpenSheaves_iff_isKSheaf hC F).trans
      (and_congr_left' (mem_kSheaves_vertex _).symm)
  · obtain ⟨⟨S⟩, rfl⟩ := nerveVertex_surjective x
    have := small_compactOrOpen.{u, v} X
    let Q (S : CompactOrOpen X) : Prop := IsCompact S.1
    have := small_nerve_op.{u, v} (P := posetSubBelow Q S)
    have h : FunctorToTypes.Small.{v} (rightCommaLink (posetObjProp Q) (posetOpVertex S)) :=
      small_of_iso (posetRightCommaIso Q S)
    exact @hLim _ h _

omit [T2Space X] [LocallyCompactSpace X] in
/-- **HTT Corollary 7.3.4.10.** The restriction `Shv_KU(X; C) ⟶ Shv(X; C)` is an equivalence. -/
theorem categoricalEquivalences_restrictionToSheaves
    (hC : HasLeftExactFilteredColimits.{u, v} C) :
    SSet.categoricalEquivalences (restrictionToSheaves X C) :=
  categoricalEquivalences_of_trivialKanFibrations (trivialKanFibrations_restrictionToSheaves X C hC)

/-- **HTT Corollary 7.3.4.10.** The restriction `Shv_KU(X; C) ⟶ Shv_K(X; C)` is an equivalence. -/
theorem categoricalEquivalences_restrictionToKSheaves
    (hC : HasLeftExactFilteredColimits.{u, v} C) (hLim : AdmitsSmallLimits.{u, v} C) :
    SSet.categoricalEquivalences (restrictionToKSheaves X C hC) :=
  categoricalEquivalences_of_trivialKanFibrations
    (trivialKanFibrations_restrictionToKSheaves X C hC hLim)

/-! ### The equivalence of sheaves and `K`-sheaves -/

/-- A choice of left Kan extensions: a section of the restriction
`Shv_KU(X; C) ⟶ Shv(X; C)`. -/
def sheafExtension (hC : HasLeftExactFilteredColimits.{u, v} C) :
    (sheavesOfSpace X C : SSet.{u}) ⟶ (compactOrOpenSheaves X C : SSet.{u}) :=
  (exists_section_of_trivialKanFibrations
    (trivialKanFibrations_restrictionToSheaves X C hC)).choose

omit [T2Space X] [LocallyCompactSpace X] in
@[reassoc]
theorem sheafExtension_restrictionToSheaves (hC : HasLeftExactFilteredColimits.{u, v} C) :
    sheafExtension X C hC ≫ restrictionToSheaves X C = 𝟙 _ :=
  (exists_section_of_trivialKanFibrations
    (trivialKanFibrations_restrictionToSheaves X C hC)).choose_spec

/-- A choice of right Kan extensions: a section of the restriction
`Shv_KU(X; C) ⟶ Shv_K(X; C)`. -/
def kSheafExtension (hC : HasLeftExactFilteredColimits.{u, v} C)
    (hLim : AdmitsSmallLimits.{u, v} C) :
    (kSheaves X C : SSet.{u}) ⟶ (compactOrOpenSheaves X C : SSet.{u}) :=
  (exists_section_of_trivialKanFibrations
    (trivialKanFibrations_restrictionToKSheaves X C hC hLim)).choose

@[reassoc]
theorem kSheafExtension_restrictionToKSheaves (hC : HasLeftExactFilteredColimits.{u, v} C)
    (hLim : AdmitsSmallLimits.{u, v} C) :
    kSheafExtension X C hC hLim ≫ restrictionToKSheaves X C hC = 𝟙 _ :=
  (exists_section_of_trivialKanFibrations
    (trivialKanFibrations_restrictionToKSheaves X C hC hLim)).choose_spec

/-- The functor `Shv(X; C) ⟶ Shv_K(X; C)` which sends a sheaf `F` to the `K`-sheaf `F_K`, where
`F_K(K)` is the colimit of `F(U)` over the open neighbourhoods `U` of `K`. See
`exists_isColimitDiagram_sheavesToKSheaves`. -/
def sheavesToKSheaves (hC : HasLeftExactFilteredColimits.{u, v} C) :
    (sheavesOfSpace X C : SSet.{u}) ⟶ (kSheaves X C : SSet.{u}) :=
  sheafExtension X C hC ≫ restrictionToKSheaves X C hC

/-- The functor `Shv_K(X; C) ⟶ Shv(X; C)` which sends a `K`-sheaf `G` to the sheaf `G_U`, where
`G_U(U)` is the limit of `G(K)` over the compact subsets `K` of `U`. See
`exists_isLimitDiagram_kSheavesToSheaves`. -/
def kSheavesToSheaves (hC : HasLeftExactFilteredColimits.{u, v} C)
    (hLim : AdmitsSmallLimits.{u, v} C) :
    (kSheaves X C : SSet.{u}) ⟶ (sheavesOfSpace X C : SSet.{u}) :=
  kSheafExtension X C hC hLim ≫ restrictionToSheaves X C

/-- **HTT Corollary 7.3.4.10.** Sheaves and `K`-sheaves on a locally compact Hausdorff space are
equivalent. -/
theorem categoricalEquivalences_sheavesToKSheaves (hC : HasLeftExactFilteredColimits.{u, v} C)
    (hLim : AdmitsSmallLimits.{u, v} C) :
    SSet.categoricalEquivalences (sheavesToKSheaves X C hC) :=
  SSet.categoricalEquivalences.comp_mem _ _
    (SSet.categoricalEquivalences.of_postcomp _ _
      (categoricalEquivalences_restrictionToSheaves X C hC)
      (by rw [sheafExtension_restrictionToSheaves]; exact SSet.categoricalEquivalences.id_mem _))
    (categoricalEquivalences_restrictionToKSheaves X C hC hLim)

/-- **HTT Corollary 7.3.4.10**, in the other direction. -/
theorem categoricalEquivalences_kSheavesToSheaves (hC : HasLeftExactFilteredColimits.{u, v} C)
    (hLim : AdmitsSmallLimits.{u, v} C) :
    SSet.categoricalEquivalences (kSheavesToSheaves X C hC hLim) :=
  SSet.categoricalEquivalences.comp_mem _ _
    (SSet.categoricalEquivalences.of_postcomp _ _
      (categoricalEquivalences_restrictionToKSheaves X C hC hLim)
      (by rw [kSheafExtension_restrictionToKSheaves]; exact SSet.categoricalEquivalences.id_mem _))
    (categoricalEquivalences_restrictionToSheaves X C hC)

/-- The composite `Shv(X; C) ⟶ Shv_K(X; C) ⟶ Shv(X; C)` is homotopic to the identity. -/
theorem areHomotopic_sheavesToKSheaves_comp (hC : HasLeftExactFilteredColimits.{u, v} C)
    (hLim : AdmitsSmallLimits.{u, v} C) :
    AreHomotopic (sheavesToKSheaves X C hC ≫ kSheavesToSheaves X C hC hLim) (𝟙 _) := by
  have h : AreHomotopic (restrictionToKSheaves X C hC ≫ kSheafExtension X C hC hLim) (𝟙 _) :=
    areHomotopic_of_comp_trivialKanFibration
      (trivialKanFibrations_restrictionToKSheaves X C hC hLim)
      (by rw [Category.assoc, kSheafExtension_restrictionToKSheaves, Category.comp_id,
        Category.id_comp])
  have h' := (h.comp_left (sheafExtension X C hC)).comp_right (restrictionToSheaves X C)
  rw [Category.comp_id, sheafExtension_restrictionToSheaves] at h'
  simpa only [sheavesToKSheaves, kSheavesToSheaves, Category.assoc] using h'

/-- The composite `Shv_K(X; C) ⟶ Shv(X; C) ⟶ Shv_K(X; C)` is homotopic to the identity. -/
theorem areHomotopic_kSheavesToSheaves_comp (hC : HasLeftExactFilteredColimits.{u, v} C)
    (hLim : AdmitsSmallLimits.{u, v} C) :
    AreHomotopic (kSheavesToSheaves X C hC hLim ≫ sheavesToKSheaves X C hC) (𝟙 _) := by
  have h : AreHomotopic (restrictionToSheaves X C ≫ sheafExtension X C hC) (𝟙 _) :=
    areHomotopic_of_comp_trivialKanFibration (trivialKanFibrations_restrictionToSheaves X C hC)
      (by rw [Category.assoc, sheafExtension_restrictionToSheaves, Category.comp_id,
        Category.id_comp])
  have h' := (h.comp_left (kSheafExtension X C hC hLim)).comp_right (restrictionToKSheaves X C hC)
  rw [Category.comp_id, kSheafExtension_restrictionToKSheaves] at h'
  simpa only [sheavesToKSheaves, kSheavesToSheaves, Category.assoc] using h'

/-! ### The equivalence on objects -/

section Objects

variable {X C}

omit [LocallyCompactSpace X] [Small.{v} X] [C.Quasicategory] in
/-- The diagram `N(K(X))ᵒᵖ ⟶ C` of an object of `Shv_K(X; C)`. -/
@[expose] def kSheafDiagram (G : (kSheaves X C : SSet.{u}) _⦋0⦌) :
    (nerve (CompactSubsets X)).op ⟶ C :=
  (functionSpaceVertexEquiv _ C).symm G.val

omit [LocallyCompactSpace X] [Small.{v} X] [C.Quasicategory] in
theorem isKSheaf_kSheafDiagram (G : (kSheaves X C : SSet.{u}) _⦋0⦌) :
    IsKSheaf (kSheafDiagram G) := by
  rw [← mem_kSheaves_vertex, kSheafDiagram, Equiv.apply_symm_apply]
  exact G.property

omit [T2Space X] [LocallyCompactSpace X] [Small.{v} X] [C.Quasicategory] in
private theorem restrictionToSheaves_val (y : (compactOrOpenSheaves X C : SSet.{u}) _⦋0⦌) :
    ((restrictionToSheaves X C).app (op ⦋0⦌) y).val =
      ((pre (iU X)).app C).app (op ⦋0⦌) y.val := rfl

private theorem restrictionToKSheaves_val (hC : HasLeftExactFilteredColimits.{u, v} C)
    (y : (compactOrOpenSheaves X C : SSet.{u}) _⦋0⦌) :
    ((restrictionToKSheaves X C hC).app (op ⦋0⦌) y).val =
      ((pre (iK X)).app C).app (op ⦋0⦌) y.val := rfl

/-- An object of `Shv_KU(X; C)`, as a presheaf `F`. The restrictions of the object are given by the
restrictions of `F`. -/
private theorem exists_diagram (hC : HasLeftExactFilteredColimits.{u, v} C)
    (y : (compactOrOpenSheaves X C : SSet.{u}) _⦋0⦌) :
    ∃ F : nerve (CompactOrOpen X)ᵒᵖ ⟶ C,
      functionSpaceVertexEquiv _ C F ∈ (compactOrOpenSheaves X C).obj (op ⦋0⦌) ∧
      sheafDiagram ((restrictionToSheaves X C).app (op ⦋0⦌) y) = iU X ≫ F ∧
      kSheafDiagram ((restrictionToKSheaves X C hC).app (op ⦋0⦌) y) = iK X ≫ F := by
  obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv _ C).surjective y.1
  refine ⟨F, hF ▸ y.2, ?_, ?_⟩
  · rw [sheafDiagram, Equiv.symm_apply_eq, restrictionToSheaves_val, ← hF,
      functionSpaceVertexEquiv_pre]
  · rw [kSheafDiagram, Equiv.symm_apply_eq, restrictionToKSheaves_val, ← hF,
      functionSpaceVertexEquiv_pre]

private theorem comp_app_zero {Y Z W : SSet.{u}} (f : Y ⟶ Z) (g : Z ⟶ W) (y : Y _⦋0⦌) :
    (f ≫ g).app (op ⦋0⦌) y = g.app (op ⦋0⦌) (f.app (op ⦋0⦌) y) := rfl

/-- The left Kan extension of a sheaf, as a presheaf `H`. -/
private theorem exists_diagram_of_sheaf (hC : HasLeftExactFilteredColimits.{u, v} C)
    (F : (sheavesOfSpace X C : SSet.{u}) _⦋0⦌) :
    ∃ H : nerve (CompactOrOpen X)ᵒᵖ ⟶ C,
      IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen X ↦ IsOpen S.1) H ∧
      sheafDiagram F = iU X ≫ H ∧
      kSheafDiagram ((sheavesToKSheaves X C hC).app (op ⦋0⦌) F) = iK X ≫ H := by
  have hF := comp_app_zero (sheafExtension X C hC) (restrictionToSheaves X C) F
  rw [sheafExtension_restrictionToSheaves, NatTrans.id_app, ConcreteCategory.id_apply] at hF
  rw [sheavesToKSheaves, comp_app_zero]
  generalize (sheafExtension X C hC).app (op ⦋0⦌) F = y at hF ⊢
  obtain ⟨H, hH, hHU, hHK⟩ := exists_diagram hC y
  exact ⟨H, ((mem_compactOrOpenSheaves_iff_isSheaf H).1 hH).2, hF ▸ hHU, hHK⟩

/-- The right Kan extension of a `K`-sheaf, as a presheaf `H`. -/
private theorem exists_diagram_of_kSheaf (hC : HasLeftExactFilteredColimits.{u, v} C)
    (hLim : AdmitsSmallLimits.{u, v} C) (G : (kSheaves X C : SSet.{u}) _⦋0⦌) :
    ∃ H : nerve (CompactOrOpen X)ᵒᵖ ⟶ C,
      IsPointwiseRightKan (posetObjProp fun S : CompactOrOpen X ↦ IsCompact S.1) H ∧
      sheafDiagram ((kSheavesToSheaves X C hC hLim).app (op ⦋0⦌) G) = iU X ≫ H ∧
      kSheafDiagram G = iK X ≫ H := by
  have hG := comp_app_zero (kSheafExtension X C hC hLim) (restrictionToKSheaves X C hC) G
  rw [kSheafExtension_restrictionToKSheaves, NatTrans.id_app, ConcreteCategory.id_apply] at hG
  rw [show kSheavesToSheaves X C hC hLim =
    kSheafExtension X C hC hLim ≫ restrictionToSheaves X C from rfl, comp_app_zero]
  generalize (kSheafExtension X C hC hLim).app (op ⦋0⦌) G = y at hG ⊢
  obtain ⟨H, hH, hHU, hHK⟩ := exists_diagram hC y
  exact ⟨H, ((mem_compactOrOpenSheaves_iff_isKSheaf hC H).1 hH).2, hHU, hG ▸ hHK⟩

omit [T2Space X] [LocallyCompactSpace X] [Small.{v} X] in
private theorem iK_compactVertex (K : CompactSubsets X) :
    (iK X).app (op ⦋0⦌) (compactVertex K) = posetOpVertex (fromCompact K) := by
  rw [compactVertex, ← nerveOpIso_hom_nerveVertex]
  exact (ConcreteCategory.congr_hom (congr_app nerveOpIso_hom_comp_iK (op ⦋0⦌)) _).trans
    (ComposableArrows.ext₀ rfl)

omit [T2Space X] [LocallyCompactSpace X] [Small.{v} X] in
/-- The colimit over the open neighbourhoods of a compact set, indexed by open sets. -/
private theorem exists_isColimitDiagram_open {H : nerve (CompactOrOpen X)ᵒᵖ ⟶ C}
    (hH : IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen X ↦ IsOpen S.1) H)
    (K : CompactSubsets X) :
    ∃ q : simplicialRightCone (nerve (posetSub fun U : Opens X ↦ K.1 ⊆ U)ᵒᵖ) ⟶ C,
      simplicialRightConeDiagram.app _ ≫ q = nerveMap (posetSubIncl _) ≫ iU X ≫ H ∧
      IsColimitDiagram q ∧
      colimitConeApex q = (iK X ≫ H).app (op ⦋0⦌) (compactVertex K) := by
  let Q (S : CompactOrOpen X) : Prop := IsOpen S.1
  let e : nerve (posetSub fun U : Opens X ↦ K.1 ⊆ U)ᵒᵖ ≅
      nerve (posetSubAbove Q (fromCompact K))ᵒᵖ :=
    nerveOpOrderIso
      { toFun U := ⟨fromOpen U.1, U.2, U.1.2⟩
        invFun S := ⟨⟨S.1.1, S.2.2⟩, S.2.1⟩
        left_inv _ := rfl
        right_inv _ := rfl
        map_rel_iff' := Iff.rfl }
  have hcolim : IsColimitDiagram (posetCocone Q (fromCompact K) ≫ H) := by
    by_cases hK : IsOpen K.1
    · exact isColimitDiagram_posetCocone_of_prop H hK
    · exact (isPointwiseLeftKan_posetObjProp_iff Q H).1 hH _ hK
  let g : simplicialJoin (nerve (posetSub fun U : Opens X ↦ K.1 ⊆ U)ᵒᵖ) (Δ[0] : SSet.{u}) ⟶
      simplicialJoin (nerve (posetSubAbove Q (fromCompact K))ᵒᵖ) (Δ[0] : SSet.{u}) :=
    simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  have hl : simplicialJoinInl _ _ ≫ g ≫ posetCocone Q (fromCompact K) ≫ H =
      nerveMap (posetSubIncl _) ≫ iU X ≫ H := by
    rw [reassoc_of% (joinInl_map e.hom (𝟙 (Δ[0] : SSet.{u})) :
      simplicialJoinInl _ _ ≫ g = e.hom ≫ simplicialJoinInl _ _), posetCocone_inl_assoc]
    rfl
  have hr : simplicialJoinInr _ _ ≫ g ≫ posetCocone Q (fromCompact K) ≫ H =
      SSet.const (H.app (op ⦋0⦌) (posetOpVertex (fromCompact K))) := by
    rw [reassoc_of% (joinInr_map e.hom (𝟙 (Δ[0] : SSet.{u})) :
      simplicialJoinInr _ _ ≫ g = 𝟙 _ ≫ simplicialJoinInr _ _), posetCocone_inr_assoc,
      SSet.const_comp]
  refine ⟨g ≫ posetCocone Q (fromCompact K) ≫ H, hl,
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) _).1 hcolim, ?_⟩
  · refine (congrArg SSet.yonedaEquiv hr).trans ?_
    rw [SSet.yonedaEquiv_const]
    exact congrArg (H.app (op ⦋0⦌)) (iK_compactVertex K).symm

omit [T2Space X] [LocallyCompactSpace X] [Small.{v} X] in
/-- The limit over the compact subsets of an open set, indexed by compact sets. -/
private theorem exists_isLimitDiagram_compact {H : nerve (CompactOrOpen X)ᵒᵖ ⟶ C}
    (hH : IsPointwiseRightKan (posetObjProp fun S : CompactOrOpen X ↦ IsCompact S.1) H)
    (U : Opens X) :
    ∃ q : simplicialLeftCone (nerve (posetSub fun K : CompactSubsets X ↦ K.1 ⊆ U)ᵒᵖ) ⟶ C,
      simplicialLeftConeDiagram.app _ ≫ q =
        nerveMap (posetSubIncl _) ≫ (nerveOpIso _).hom ≫ iK X ≫ H ∧
      IsLimitDiagram q ∧
      SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ q) =
        (iU X ≫ H).app (op ⦋0⦌) (posetOpVertex U) := by
  let Q (S : CompactOrOpen X) : Prop := IsCompact S.1
  let e : nerve (posetSub fun K : CompactSubsets X ↦ K.1 ⊆ U)ᵒᵖ ≅
      nerve (posetSubBelow Q (fromOpen U))ᵒᵖ :=
    nerveOpOrderIso
      { toFun K := ⟨fromCompact K.1, K.2, K.1.2⟩
        invFun S := ⟨⟨S.1.1, S.2.2⟩, S.2.1⟩
        left_inv _ := rfl
        right_inv _ := rfl
        map_rel_iff' := Iff.rfl }
  have hlim : IsLimitDiagram (posetCone Q (fromOpen U) ≫ H) := by
    by_cases hU : IsCompact (U : Set X)
    · exact isLimitDiagram_posetCone_of_prop H hU
    · exact (isPointwiseRightKan_posetObjProp_iff Q H).1 hH _ hU
  let g : simplicialJoin (Δ[0] : SSet.{u}) (nerve (posetSub fun K : CompactSubsets X ↦ K.1 ⊆ U)ᵒᵖ) ⟶
      simplicialJoin (Δ[0] : SSet.{u}) (nerve (posetSubBelow Q (fromOpen U))ᵒᵖ) :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom)
  have hl : simplicialJoinInl _ _ ≫ g ≫ posetCone Q (fromOpen U) ≫ H =
      SSet.const (H.app (op ⦋0⦌) (posetOpVertex (fromOpen U))) := by
    rw [reassoc_of% (joinInl_map (𝟙 (Δ[0] : SSet.{u})) e.hom :
      simplicialJoinInl _ _ ≫ g = 𝟙 _ ≫ simplicialJoinInl _ _), posetCone_inl_assoc,
      SSet.const_comp]
  have hr : simplicialJoinInr _ _ ≫ g ≫ posetCone Q (fromOpen U) ≫ H =
      nerveMap (posetSubIncl _) ≫ (nerveOpIso _).hom ≫ iK X ≫ H := by
    rw [reassoc_of% (joinInr_map (𝟙 (Δ[0] : SSet.{u})) e.hom :
      simplicialJoinInr _ _ ≫ g = e.hom ≫ simplicialJoinInr _ _), posetCone_inr_assoc,
      nerveOpIso_hom_comp_iK_assoc]
    rfl
  refine ⟨g ≫ posetCone Q (fromOpen U) ≫ H, hr,
    (isLimitDiagram_restrict_iff_of_op_cofinal
      (isCofinal_of_isIso (SSet.opFunctor.map e.hom)) _).1 hlim, ?_⟩
  · refine (congrArg SSet.yonedaEquiv hl).trans ?_
    rw [SSet.yonedaEquiv_const]
    exact congrArg (H.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- **The `K`-sheaf of a sheaf.** Let `F` be a sheaf and `F_K` the corresponding `K`-sheaf. For
every compact set `K` there is a colimit diagram whose base is the restriction of `F` to the open
neighbourhoods `U` of `K`, and whose cone point is `F_K(K)`. -/
theorem exists_isColimitDiagram_sheavesToKSheaves (hC : HasLeftExactFilteredColimits.{u, v} C)
    (F : (sheavesOfSpace X C : SSet.{u}) _⦋0⦌) (K : CompactSubsets X) :
    ∃ q : simplicialRightCone (nerve (posetSub fun U : Opens X ↦ K.1 ⊆ U)ᵒᵖ) ⟶ C,
      simplicialRightConeDiagram.app _ ≫ q = nerveMap (posetSubIncl _) ≫ sheafDiagram F ∧
      IsColimitDiagram q ∧
      colimitConeApex q = (kSheafDiagram ((sheavesToKSheaves X C hC).app (op ⦋0⦌) F)).app
        (op ⦋0⦌) (compactVertex K) := by
  obtain ⟨H, hH, hHU, hHK⟩ := exists_diagram_of_sheaf hC F
  rw [hHU, hHK]
  exact exists_isColimitDiagram_open hH K

/-- **The sheaf of a `K`-sheaf.** Let `G` be a `K`-sheaf and `G_U` the corresponding sheaf. For
every open set `U` there is a limit diagram whose base is the restriction of `G` to the compact
subsets `K` of `U`, and whose cone point is `G_U(U)`. -/
theorem exists_isLimitDiagram_kSheavesToSheaves (hC : HasLeftExactFilteredColimits.{u, v} C)
    (hLim : AdmitsSmallLimits.{u, v} C) (G : (kSheaves X C : SSet.{u}) _⦋0⦌) (U : Opens X) :
    ∃ q : simplicialLeftCone (nerve (posetSub fun K : CompactSubsets X ↦ K.1 ⊆ U)ᵒᵖ) ⟶ C,
      simplicialLeftConeDiagram.app _ ≫ q =
        nerveMap (posetSubIncl _) ≫ (nerveOpIso _).hom ≫ kSheafDiagram G ∧
      IsLimitDiagram q ∧
      SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ q) =
        sheafValue ((kSheavesToSheaves X C hC hLim).app (op ⦋0⦌) G) U := by
  obtain ⟨H, hH, hHU, hHK⟩ := exists_diagram_of_kSheaf hC hLim G
  rw [sheafValue, hHU, hHK]
  exact exists_isLimitDiagram_compact hH U

/-- On a set which is compact and open, a sheaf and the corresponding `K`-sheaf have the same value.
In particular they have the same global sections if `X` is compact. -/
theorem kSheafDiagram_sheavesToKSheaves_of_isCompact (hC : HasLeftExactFilteredColimits.{u, v} C)
    (F : (sheavesOfSpace X C : SSet.{u}) _⦋0⦌) (U : Opens X) (hU : IsCompact (U : Set X)) :
    (kSheafDiagram ((sheavesToKSheaves X C hC).app (op ⦋0⦌) F)).app (op ⦋0⦌)
      (compactVertex ⟨U, hU⟩) = sheafValue F U := by
  obtain ⟨H, -, hHU, hHK⟩ := exists_diagram_of_sheaf hC F
  rw [sheafValue, hHU, hHK]
  let K : CompactSubsets X := ⟨U, hU⟩
  have h : (iK X).app (op ⦋0⦌) (compactVertex K) = (iU X).app (op ⦋0⦌) (posetOpVertex U) :=
    (iK_compactVertex K).trans (ComposableArrows.ext₀ rfl)
  exact congrArg (H.app (op ⦋0⦌)) h

end Objects

/-! ### Small limits and colimits, and spaces -/

/-- **HTT Corollary 7.3.4.10** for a locally compact Hausdorff space `X` in the universe `v`, and a
quasicategory `C` that has `v`-small limits and colimits and in which filtered colimits are left
exact: both restrictions of `Shv_KU(X; C)` are equivalences. The printed statement concerns a
presentable `C`. Accessibility is not needed here, but small limits are assumed, while the book
obtains them for a presentable `C` from HTT Corollary 5.5.2.4. -/
theorem categoricalEquivalences_restrictions_of_admitsSmallColimits (X : Type v)
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] (C : SSet.{max v w}) [C.Quasicategory]
    (hC : AdmitsSmallColimits.{v} C) (hLim : AdmitsSmallLimits.{max v w, v} C)
    (h : FilteredColimitsAreLeftExact.{max v w, v} C) :
    SSet.categoricalEquivalences (restrictionToSheaves (ULift.{w} X) C) ∧
      SSet.categoricalEquivalences (restrictionToKSheaves (ULift.{w} X) C
        (hasLeftExactFilteredColimits_of_admitsSmallColimits hC h)) :=
  ⟨categoricalEquivalences_restrictionToSheaves _ C
      (hasLeftExactFilteredColimits_of_admitsSmallColimits hC h),
    categoricalEquivalences_restrictionToKSheaves _ C _ hLim⟩

/-- **HTT Corollary 7.3.4.10 for spaces.** For a locally compact Hausdorff space `X`, the
∞-categories `Shv(X)` of sheaves of spaces and `Shv_K(X)` of `K`-sheaves of spaces are
equivalent. -/
theorem categoricalEquivalences_sheavesToKSheaves_spaces (X : Type u) [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] :
    SSet.categoricalEquivalences
      ((sheavesToKSheaves (ULift.{u + 1} X) spaces.{u} hasLeftExactFilteredColimits_spaces :
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ⟶
          (kSheavesSpaces (ULift.{u + 1} X) : SSet.{u + 1}))) :=
  categoricalEquivalences_sheavesToKSheaves _ _ _ admitsSmallLimits_spaces

end CompactOrOpen

end

end HigherToposTheory

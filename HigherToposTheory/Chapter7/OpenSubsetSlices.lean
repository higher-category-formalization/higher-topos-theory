module

public import HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement
public import HigherToposTheory.Chapter7.OpenRestriction

import HigherToposTheory.Chapter4.CocartesianLeftKanExtension
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.PointwiseLeftKanRestriction
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter6.SmallKanExtensionSections
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.AdjunctionFullSubcategories
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.PosetConeCofinality
import HigherToposTheory.Chapter7.PosetSquareFamilies
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.SheafKSheafEquivalence
import all HigherToposTheory.Chapter4.FullInclusionKanExtension
import all HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.KSheafLocality
import all HigherToposTheory.Chapter7.SheafLimits

/-!
# Open subsets as slices of the ∞-topos of sheaves

Let `U` be an open subset of a small topological space `Y`, and let `s_U` be the subterminal sheaf
of `U`, which is contractible on the open subsets of `U` and empty on all other open subsets. We
show that the slice `Shv(Y)_{/s_U}` is equivalent to `Shv(U)`. The equivalence is the projection to
`Shv(Y)` followed by the restriction to `U`, and it identifies the right adjoint `F ↦ F × s_U` of
the projection with the restriction `Shv(Y) ⟶ Shv(U)`. So the geometric morphism of the slice from
[HTT Proposition 6.3.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=634) is the direct
image along the inclusion of `U`.

We work with an open embedding `j : V ⟶ Y`.

## Main results

- `exists_trivialKanFibrations_simplicialOvercategory_fullSubcategory`: the slice over a final
  object of a full subcategory `D`, if `D` contains all objects which have a morphism to it.
- `isPointwiseLeftKan_iff_isEmptyOutside`: left Kan extension of presheaves of spaces from the open
  subsets of `U` is extension by the empty space.
- `exists_leftAdjoint_sheafOpenRestriction`: the left adjoint `j_!` of the restriction to `V`.
- `categoricalEquivalences_slice_sheafOpenRestriction`,
  `categoricalEquivalences_slice_openSubterminal`: the slice over `s_U` is `Shv(U)`.
- `areHomotopic_slicePullback_sheafOpenRestriction`, `areHomotopic_slicePullback_openSubterminal`:
  the pullback to the slice is the restriction to `U`.

## Proof

A sheaf `F` with a morphism to `s_U` is empty on the open subsets which are not contained in `U`.
Let `D` be the full subcategory of these sheaves. A presheaf is the left Kan extension of its
restriction to the open subsets of `U` if and only if it is empty on all other open subsets, and
such a presheaf is a sheaf if its restriction to `U` is one. By the uniqueness of Kan extensions the
restriction `D ⟶ Shv(U)` is a trivial Kan fibration. The restriction of `s_U` is final, so `s_U` is
final in `D`, and the slice over `s_U` is equivalent to `D`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open TopologicalSpace Topology
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Slices over a final object of a full subcategory -/

/-- Let `D` be the full subcategory of an ∞-category `C` on the objects with the property `P`, and
let `x` be a final object of `D`. If every object of `C` which has a morphism to `x` lies in `D`,
then the projection of the slice `C_{/x}` is a trivial Kan fibration onto `D`. -/
theorem exists_trivialKanFibrations_simplicialOvercategory_fullSubcategory {C : SSet.{u}}
    [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    (x : (fullSubcategory C P : SSet.{u}) _⦋0⦌) (hx : IsFinal (fullSubcategory C P : SSet.{u}) x)
    (hP : ∀ a : (simplicialOvercategory (SSet.const x.1 : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌,
      P (HomotopyCategory.mk ((simplicialOvercategoryProjection _).app (op ⦋0⦌) a))) :
    ∃ r : simplicialOvercategory (SSet.const x.1 : (Δ[0] : SSet.{u}) ⟶ C) ⟶
        (fullSubcategory C P : SSet.{u}),
      r ≫ (fullSubcategory C P).ι = simplicialOvercategoryProjection _ ∧
        trivialKanFibrations r := by
  have : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  let σ : (Δ[0] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}) := SSet.const x
  have hσ : σ ≫ (fullSubcategory C P).ι = SSet.const x.1 := SSet.const_comp _ _
  rw [← hσ] at hP ⊢
  let p := simplicialOvercategoryProjection (σ ≫ (fullSubcategory C P).ι)
  let r : simplicialOvercategory (σ ≫ (fullSubcategory C P).ι) ⟶ (fullSubcategory C P : SSet.{u}) :=
    Subcomplex.lift p (range_le_fullSubcategory_of_vertices _ _ hP)
  have hr : r ≫ (fullSubcategory C P).ι = p := Subcomplex.lift_ι _ _
  refine ⟨r, hr, ?_⟩
  -- The slice is the fibre product with `D`, which is the slice of `D`.
  let s : simplicialOvercategory (σ ≫ (fullSubcategory C P).ι) ⟶
      relativeLink (fullSubcategory C P).ι (σ ≫ (fullSubcategory C P).ι) :=
    pullback.lift (𝟙 _) r ((Category.id_comp _).trans hr.symm)
  have hs₁ : s ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _
  have hs₂ : s ≫ pullback.snd _ _ = r := pullback.lift_snd _ _ _
  have : IsIso s := ⟨pullback.fst _ _, hs₁, by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hs₁, Category.comp_id, Category.id_comp]
    · rw [← cancel_mono (fullSubcategory C P).ι, Category.assoc, Category.assoc, Category.id_comp,
        reassoc_of% hs₂, hr]
      exact pullback.condition⟩
  have h₁ : r = (s ≫ (fullSubcategoryLinkIso P σ).inv) ≫ simplicialOvercategoryProjection σ := by
    rw [← fullSubcategoryLinkIso_hom_projection P σ, Category.assoc, Iso.inv_hom_id_assoc]
    exact hs₂.symm
  rw [h₁]
  have h := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection x).1 hx
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h ⊢
  exact (monomorphisms _).rlp.comp_mem _ _ ((monomorphisms _).rlp.of_isIso _) h

/-! ### Extension by the empty space -/

variable {V Y : Type (u + 1)} [TopologicalSpace V] [TopologicalSpace Y] {j : C(V, Y)}

/-- An object of `spaces` is initial if and only if the underlying Kan complex is empty. -/
theorem isInitial_spaces_iff_isEmpty (x : spaces.{u} _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial spaces.{u} x ↔
      IsEmpty ((spaces.vertexEquiv x).obj _⦋0⦌) := by
  constructor
  · intro h
    obtain ⟨e, h₁, h₀⟩ := h.exists_hom (spaces.ofKan presheaves.emptySpace.{u})
    refine not_nonempty_iff.1 fun hx ↦ ?_
    have h₂ := presheaves.spaceNonempty_of_edge (SSet.Edge.mk e h₁ h₀) hx
    rw [spaces.vertexEquiv_ofKan] at h₂
    exact h₂.elim fun a ↦ PEmpty.elim a
  · intro h
    rw [← spaces.ofKan_vertexEquiv x]
    exact spaces_initial_of_empty _ (isInitial_of_isEmpty fun n ↦ ⟨fun a ↦ h.false
      ((spaces.vertexEquiv x).obj.map (SimplexCategory.const ⦋0⦌ n.unop 0).op a)⟩)

private theorem range_openImage_le (hj : IsOpenEmbedding j) :
    Subcomplex.range (nerveMap (imageOpens hj).monotone.functor.op) ≤
      fullSubcategory (nerve (Opens Y)ᵒᵖ) (posetObjProp (· ≤ imageOpens hj ⊤)) := by
  apply range_le_fullSubcategory_of_vertices
  intro x
  exact (imageOpens hj).monotone le_top

/-- Let `j : V ⟶ Y` be an open embedding. The open subsets of `V` form a full subcategory of the
open subsets of `Y`. -/
private def openImageIso (hj : IsOpenEmbedding j) : nerve (Opens V)ᵒᵖ ≅
    (fullSubcategory (nerve (Opens Y)ᵒᵖ) (posetObjProp (· ≤ imageOpens hj ⊤)) : SSet.{u + 1}) where
  hom := Subcomplex.lift (nerveMap (imageOpens hj).monotone.functor.op) (range_openImage_le hj)
  inv := (fullSubcategory (nerve (Opens Y)ᵒᵖ) (posetObjProp (· ≤ imageOpens hj ⊤))).ι ≫
    nerveMap (preimageOpens j).monotone.functor.op
  hom_inv_id := by
    rw [Subcomplex.lift_ι_assoc]
    apply KSheafLocality.nerve_hom_ext_of_thin_apply
    intro x
    exact ComposableArrows.ext₀ (congrArg op (preimageOpens_imageOpens hj _))
  inv_hom_id := by
    apply (cancel_mono (fullSubcategory _ _).ι).1
    rw [Category.assoc, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨x, hx⟩
    refine CategoryTheory.Functor.ext (fun i ↦ congrArg op
      (imageOpens_preimageOpens_of_le hj (O := ⊤) ?_))
        fun _ _ _ ↦ Subsingleton.elim (α := _ ⟶ _) _ _
    exact (mem_fullSubcategory_obj (posetObjProp (· ≤ imageOpens hj ⊤)) x).1 hx
      (SimplexCategory.const ⦋0⦌ n.unop i)

@[reassoc]
private theorem openImageIso_hom_ι (hj : IsOpenEmbedding j) :
    (openImageIso hj).hom ≫ (fullSubcategory _ _).ι =
      nerveMap (imageOpens hj).monotone.functor.op :=
  Subcomplex.lift_ι _ (range_openImage_le hj)

/-- The presheaf of spaces `F` is empty on all open subsets which are not contained in `U`. -/
@[expose] def IsEmptyOutside (U : Opens Y) (F : nerve (Opens Y)ᵒᵖ ⟶ spaces.{u}) : Prop :=
  ∀ W, ¬ W ≤ U → IsEmpty ((spaces.vertexEquiv (F.app (op ⦋0⦌) (posetOpVertex W))).obj _⦋0⦌)

/-- A presheaf of spaces is the left Kan extension of its restriction to the open subsets of `U` if
and only if it is empty on all other open subsets. -/
theorem isPointwiseLeftKan_iff_isEmptyOutside (U : Opens Y) (F : nerve (Opens Y)ᵒᵖ ⟶ spaces.{u}) :
    IsPointwiseLeftKan (posetObjProp (· ≤ U)) F ↔ IsEmptyOutside U F := by
  rw [isPointwiseLeftKan_posetObjProp_iff]
  refine forall₂_congr fun W hW ↦ ?_
  have : IsEmpty (posetSubAbove (· ≤ U) W) := ⟨fun x ↦ hW (x.2.1.trans x.2.2)⟩
  have hK : Limits.IsInitial (nerve (posetSubAbove (· ≤ U) W)ᵒᵖ) :=
    isInitial_of_isEmpty fun n ↦ ⟨fun x ↦ this.false (x.obj 0).unop⟩
  rw [isColimitDiagram_iff_isInitial_of_isInitial hK, posetCocone_inr_assoc, SSet.const_comp,
    SSet.yonedaEquiv_const, isInitial_spaces_iff_isEmpty]

/-- A presheaf of spaces which is empty outside `U` is a sheaf if its restriction to `U` is a
sheaf. -/
theorem IsEmptyOutside.isSheaf (hj : IsOpenEmbedding j) {F : nerve (Opens Y)ᵒᵖ ⟶ spaces.{u}}
    (hF : IsEmptyOutside (imageOpens hj ⊤) F)
    (h : IsSheaf (nerveMap (imageOpens hj).monotone.functor.op ≫ F)) : IsSheaf F := by
  intro W S hS
  by_cases hW : W ≤ imageOpens hj ⊤
  · -- The cover is the image of a cover of an open subset of `V`.
    obtain ⟨O, rfl⟩ : ∃ O, imageOpens hj O = W := ⟨_, imageOpens_preimageOpens_of_le hj hW⟩
    refine (isLimitDiagram_posetCone_comp_iff_of_embedding (imageOpens hj)
      (imageOpens_le_imageOpens_iff hj).1 F (Q := fun O' ↦ imageOpens hj O' ∈ S)
      (fun _ _ ↦ Iff.rfl) fun O' hO' _ ↦ ⟨_, imageOpens_preimageOpens_of_le hj hO'⟩).1
        (h O {O' | imageOpens hj O' ∈ S} ⟨fun O₁ O₂ h₁₂ h₁ ↦
          hS.1 ((imageOpens hj).monotone h₁₂) h₁, fun O' hO' ↦
          (imageOpens_le_imageOpens_iff hj).1 (hS.2.1 _ hO'), fun v hv ↦ ?_⟩)
    obtain ⟨O', hO', hv'⟩ := Set.mem_iUnion₂.1 (hS.2.2 (Set.mem_image_of_mem j hv))
    exact Set.mem_iUnion₂.2 ⟨preimageOpens j O', by
      rwa [Set.mem_ofPred_eq, imageOpens_preimageOpens_of_le hj (hS.2.1 _ hO')], hv'⟩
  · -- Some member of the cover is not contained in `V`, and `F` is empty there.
    obtain ⟨T, hT, hT'⟩ : ∃ T ∈ S, ¬ T ≤ imageOpens hj ⊤ := by
      by_contra! h'
      refine hW fun y hy ↦ ?_
      obtain ⟨T, hT, hy'⟩ := Set.mem_iUnion₂.1 (hS.2.2 hy)
      exact h' T hT hy'
    let k : (nerve (posetSubBelow (· ∈ S) W)ᵒᵖ) _⦋0⦌ := posetOpVertex ⟨T, hS.2.1 T hT, hT⟩
    refine isLimitDiagram_of_isEmpty_value _ k ?_
    have hk : (simplicialLeftConeDiagram.app _ ≫ posetCone (· ∈ S) W ≫ F).app (op ⦋0⦌) k =
        F.app (op ⦋0⦌) (posetOpVertex T) := by
      change (simplicialJoinInr _ _ ≫ posetCone (· ∈ S) W ≫ F).app (op ⦋0⦌) k = _
      rw [posetCone_inr_assoc]
      exact congrArg (F.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
    exact (congrArg (fun x ↦ IsEmpty ((spaces.vertexEquiv x).obj _⦋0⦌)) hk).mpr (hF T hT')

/-- The sheaves of spaces on `Y` which are empty outside `U`, as presheaves. -/
private def supportedObjects (U : Opens Y) :
    ObjectProperty ((ihom (nerve (Opens Y)ᵒᵖ)).obj spaces.{u}).HomotopyCategory :=
  fun x ↦ IsSheaf ((functionSpaceVertexEquiv _ _).symm (HomotopyCategory.objEquiv x)) ∧
    IsEmptyOutside U ((functionSpaceVertexEquiv _ _).symm (HomotopyCategory.objEquiv x))

private theorem supportedObjects_mk {U : Opens Y} (F : nerve (Opens Y)ᵒᵖ ⟶ spaces.{u}) :
    supportedObjects U (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F)) ↔
      IsSheaf F ∧ IsEmptyOutside U F := by
  change IsSheaf ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ F)) ∧
    IsEmptyOutside U ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ F)) ↔ _
  rw [Equiv.symm_apply_apply]

/-- Restriction to `V` of the sheaves which are empty outside `V`. -/
private def supportedRestriction (hj : IsOpenEmbedding j) :
    (fullSubcategory _ (supportedObjects (imageOpens hj ⊤)) : SSet.{u + 1}) ⟶
      (sheavesOfSpace V spaces.{u} : SSet.{u + 1}) :=
  fullSubcategoryPre (nerveMap (imageOpens hj).monotone.functor.op) fun F hF ↦
    (mem_sheavesOfSpace_vertex _).2 (((supportedObjects_mk F).1
      ((mem_fullSubcategory_obj_zero _ _).1 hF)).1.comp_imageOpens hj)

/-- **Extension by the empty space.** The sheaves of spaces on `V` are equivalent to the sheaves on
`Y` which are empty outside `V`. -/
private theorem trivialKanFibrations_supportedRestriction [Small.{u} Y] (hj : IsOpenEmbedding j) :
    trivialKanFibrations (supportedRestriction hj) := by
  have : Small.{u} (Opens Y) :=
    small_of_injective (β := Set Y) (f := fun U ↦ (U : Set Y)) SetLike.coe_injective
  have : FunctorToTypes.Small.{u} (nerve (Opens Y)ᵒᵖ) := small_nerve_op
  refine trivialKanFibrations_restriction_of_isPointwiseLeftKan (openImageIso hj)
    (openImageIso_hom_ι hj) (fun F ↦ ?_) (fun F₀ _ x ↦ ?_) (fullSubcategoryPre_ι _ _)
  · rw [supportedObjects_mk, isPointwiseLeftKan_iff_isEmptyOutside, and_comm,
      ← mem_fullSubcategory_obj_zero (sheafObjects V spaces.{u}), mem_sheavesOfSpace_vertex]
    exact and_congr_right fun hF ↦ ⟨fun h ↦ h.comp_imageOpens hj, fun h ↦ hF.isSheaf hj h⟩
  · have := small_commaLink (posetObjProp (· ≤ imageOpens hj ⊤)) x
    exact @exists_colimitDiagram_spaces _ this _

/-! ### The slice over the subterminal sheaf of an open subset -/

private theorem isEmptyOutside_of_edge {U : Opens Y}
    {F G : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge F G)
    (hG : IsEmptyOutside U (sheafDiagram G)) : IsEmptyOutside U (sheafDiagram F) := fun W hW ↦
  not_nonempty_iff.1 fun h ↦ not_nonempty_iff.2 (hG W hW)
    (presheaves.spaceNonempty_of_edge (sheafValueMap e W) h)

/-- The inclusion of the sheaves which are empty outside `U` into all sheaves. -/
private theorem exists_supportedInclusion (U : Opens Y) :
    ∃ m : (fullSubcategory _ (supportedObjects U) : SSet.{u + 1}) ⟶
        (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}),
      m ≫ (sheavesOfSpace Y spaces.{u}).ι = (fullSubcategory _ (supportedObjects U)).ι := by
  refine ⟨Subcomplex.lift (fullSubcategory _ (supportedObjects U)).ι ?_, Subcomplex.lift_ι _ _⟩
  apply range_le_fullSubcategory_of_vertices
  intro x
  exact ((mem_fullSubcategory_obj_zero _ _).1 x.2).1

/-- Let `y` be a sheaf on `Y` which is contractible on the open subsets of `V` and empty on all
other open subsets. The slice over `y` is equivalent to the ∞-category of sheaves which are empty
outside `V`. -/
private theorem exists_trivialKanFibrations_slice_supported [Small.{u} Y] (hj : IsOpenEmbedding j)
    (y : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (hy : ∀ W ≤ imageOpens hj ⊤, IsFinal spaces.{u} (sheafValue y W))
    (hy' : IsEmptyOutside (imageOpens hj ⊤) (sheafDiagram y)) :
    ∃ r : simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶
          (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})) ⟶
        (fullSubcategory _ (supportedObjects (imageOpens hj ⊤)) : SSet.{u + 1}),
      r ≫ (fullSubcategory _ (supportedObjects (imageOpens hj ⊤))).ι =
        simplicialOvercategoryProjection _ ≫ (sheavesOfSpace Y spaces.{u}).ι ∧
      trivialKanFibrations r := by
  let S : SSet.{u + 1} := (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})
  let T : SSet.{u + 1} := (fullSubcategory _ (supportedObjects (imageOpens hj ⊤)) : SSet.{u + 1})
  let P : ObjectProperty S.HomotopyCategory := fun x ↦
    IsEmptyOutside (imageOpens hj ⊤) (sheafDiagram (HomotopyCategory.objEquiv x))
  have : T.Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory S P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨m, hm⟩ := exists_supportedInclusion (imageOpens hj ⊤)
  -- The two descriptions of the sheaves which are empty outside `V` agree.
  let t : (fullSubcategory S P : SSet.{u + 1}) ⟶ T :=
    Subcomplex.lift ((fullSubcategory S P).ι ≫ (sheavesOfSpace Y spaces.{u}).ι) (by
      apply range_le_fullSubcategory_of_vertices
      intro x
      exact ⟨isSheaf_sheafDiagram x.1, (mem_fullSubcategory_obj_zero _ _).1 x.2⟩)
  have ht : t ≫ (fullSubcategory _ (supportedObjects (imageOpens hj ⊤))).ι =
      (fullSubcategory S P).ι ≫ (sheavesOfSpace Y spaces.{u}).ι := Subcomplex.lift_ι _ _
  have hrange : Subcomplex.range m ≤ fullSubcategory S P := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    have hx : (m.app (op ⦋0⦌) x).1 = x.1 := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hm (op ⦋0⦌)) x
      exact h
    change IsEmptyOutside _ ((functionSpaceVertexEquiv _ _).symm (m.app (op ⦋0⦌) x).1)
    rw [hx]
    exact ((mem_fullSubcategory_obj_zero _ _).1 x.2).2
  have : IsIso t := by
    refine ⟨Subcomplex.lift m hrange, ?_, ?_⟩
    · rw [← cancel_mono ((fullSubcategory S P).ι ≫ (sheavesOfSpace Y spaces.{u}).ι),
        Category.assoc, Subcomplex.lift_ι_assoc, hm, ht, Category.id_comp]
    · rw [← cancel_mono (fullSubcategory _ (supportedObjects (imageOpens hj ⊤))).ι,
        Category.assoc, ht, Subcomplex.lift_ι_assoc, hm, Category.id_comp]
  let y' : (fullSubcategory S P : SSet.{u + 1}) _⦋0⦌ :=
    ⟨y, (mem_fullSubcategory_obj_zero _ _).2 hy'⟩
  -- The sheaf `y` is final among them, because its restriction to `V` is final.
  have hres : (t ≫ supportedRestriction hj) = (fullSubcategory S P).ι ≫
      sheafOpenRestriction hj spaces.{u} := by
    rw [← cancel_mono (sheavesOfSpace V spaces.{u}).ι, Category.assoc, Category.assoc,
      sheafOpenRestriction_ι, supportedRestriction, fullSubcategoryPre_ι, reassoc_of% ht]
  have hs : categoricalEquivalences (t ≫ supportedRestriction hj) := by
    refine categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalence_of_rlp_monomorphisms ?_)
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact trivialKanFibrations_supportedRestriction hj
  have hfin : IsFinal (fullSubcategory S P : SSet.{u + 1}) y' := by
    refine (isFinal_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hs) y').1 ?_
    rw [hres]
    refine (isFinal_sheavesOfSpace_iff exists_isFinal_spaces _).2 fun O ↦ ?_
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (sheafOpenRestriction_sheafEvaluation hj spaces.{u} O) (op ⦋0⦌)) y
    refine (h.trans (sheafEvaluation_app_vertex _ _)) ▸ hy _ ((imageOpens hj).monotone le_top)
  obtain ⟨r, hr, hr'⟩ := exists_trivialKanFibrations_simplicialOvercategory_fullSubcategory P y'
    hfin fun a ↦ isEmptyOutside_of_edge (overVertexEdgeStruct y a) hy'
  refine ⟨r ≫ t, by rw [Category.assoc, ht, reassoc_of% hr], ?_⟩
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr' ⊢
  exact (monomorphisms _).rlp.comp_mem _ _ hr' ((monomorphisms _).rlp.of_isIso _)

/-- **The slice over an open subset.** Let `j : V ⟶ Y` be an open embedding, and let `y` be a sheaf
on `Y` which is contractible on the open subsets of `V` and empty on all other open subsets. Then
the projection `Shv(Y)_{/y} ⟶ Shv(Y)` followed by the restriction to `V` is an equivalence of
`Shv(Y)_{/y}` with `Shv(V)`. -/
theorem categoricalEquivalences_slice_sheafOpenRestriction [Small.{u} Y] (hj : IsOpenEmbedding j)
    (y : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (hy : ∀ W ≤ imageOpens hj ⊤, IsFinal spaces.{u} (sheafValue y W))
    (hy' : IsEmptyOutside (imageOpens hj ⊤) (sheafDiagram y)) :
    categoricalEquivalences (simplicialOvercategoryProjection (SSet.const y :
      (Δ[0] : SSet.{u + 1}) ⟶ (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})) ≫
        sheafOpenRestriction hj spaces.{u}) := by
  obtain ⟨r, hr, hr'⟩ := exists_trivialKanFibrations_slice_supported hj y hy hy'
  have h : simplicialOvercategoryProjection _ ≫ sheafOpenRestriction hj spaces.{u} =
      r ≫ supportedRestriction hj := by
    rw [← cancel_mono (sheavesOfSpace V spaces.{u}).ι, Category.assoc, Category.assoc,
      sheafOpenRestriction_ι, supportedRestriction, fullSubcategoryPre_ι, reassoc_of% hr]
  rw [h]
  refine categoricalEquivalence_of_rlp_monomorphisms ?_
  have hs := trivialKanFibrations_supportedRestriction hj
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr' hs
  exact (monomorphisms _).rlp.comp_mem _ _ hr' hs

private theorem app_app_of_comp_eq {A B B' D : SSet.{u + 1}} {f : A ⟶ B} {g : B ⟶ D} {f' : A ⟶ B'}
    {g' : B' ⟶ D} (h : f ≫ g = f' ≫ g') (x : A _⦋0⦌) :
    g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) = g'.app (op ⦋0⦌) (f'.app (op ⦋0⦌) x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) x

/-- Extension of presheaves of spaces by the empty space, as a left adjoint and a section of the
restriction to the open subsets of `V`. -/
private theorem exists_presheafExtension [Small.{u} Y] (hj : IsOpenEmbedding j) :
    ∃ L : (ihom (nerve (Opens V)ᵒᵖ)).obj spaces.{u} ⟶ (ihom (nerve (Opens Y)ᵒᵖ)).obj spaces.{u},
      IsQuasicategoryLeftAdjoint L
        ((pre (nerveMap (imageOpens hj).monotone.functor.op)).app spaces.{u}) ∧
      L ≫ (pre (nerveMap (imageOpens hj).monotone.functor.op)).app spaces.{u} = 𝟙 _ ∧
      ∀ G, ∃ F : nerve (Opens Y)ᵒᵖ ⟶ spaces.{u},
        functionSpaceVertexEquiv _ _ F = L.app (op ⦋0⦌) G ∧ IsEmptyOutside (imageOpens hj ⊤) F ∧
          functionSpaceVertexEquiv _ _ (nerveMap (imageOpens hj).monotone.functor.op ≫ F) = G := by
  have : Small.{u} (Opens Y) :=
    small_of_injective (β := Set Y) (f := fun U ↦ (U : Set Y)) SetLike.coe_injective
  have : FunctorToTypes.Small.{u} (nerve (Opens Y)ᵒᵖ) := small_nerve_op
  let B := nerve (Opens Y)ᵒᵖ
  let P : ObjectProperty B.HomotopyCategory := posetObjProp (· ≤ imageOpens hj ⊤)
  let a := openImageIso hj
  have : (fullSubcategory B P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hB : ((ihom B).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hV : ((ihom (nerve (Opens V)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  -- Left Kan extension of presheaves from the open subsets of `V`.
  obtain ⟨L, hL, hLr, hLK⟩ := exists_leftKanSection (D := spaces.{u}) P
    fun {_} _ d ↦ exists_colimitDiagram_spaces d
  let b : (ihom (nerve (Opens V)ᵒᵖ)).obj spaces.{u} ⟶
      (ihom (fullSubcategory B P : SSet.{u + 1})).obj spaces.{u} := (pre a.inv).app _
  let b' : (ihom (fullSubcategory B P : SSet.{u + 1})).obj spaces.{u} ⟶
      (ihom (nerve (Opens V)ᵒᵖ)).obj spaces.{u} := (pre a.hom).app _
  have hbb' : b ≫ b' = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl
  have hb'b : b' ≫ b = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl
  have hpre : (pre (fullSubcategory B P).ι).app spaces.{u} ≫ b' =
      (pre (nerveMap (imageOpens hj).monotone.functor.op)).app spaces.{u} := by
    rw [← openImageIso_hom_ι, pre_map]; rfl
  have adj : IsQuasicategoryLeftAdjoint (b ≫ L)
      ((pre (nerveMap (imageOpens hj).monotone.functor.op)).app spaces.{u}) := hpre ▸
    isQuasicategoryLeftAdjoint_comp _ _ _ _
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id (hbb' ▸ .refl _) (hb'b ▸ .refl _)) hL
  have hsec : (b ≫ L) ≫ (pre (nerveMap (imageOpens hj).monotone.functor.op)).app spaces.{u} =
      𝟙 _ := by
    rw [← hpre, Category.assoc, reassoc_of% hLr, hbb']
  refine ⟨b ≫ L, adj, hsec, fun G ↦ ⟨(functionSpaceVertexEquiv _ _).symm
    ((b ≫ L).app (op ⦋0⦌) G), Equiv.apply_symm_apply _ _, ?_, ?_⟩⟩
  swap
  · rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    have h := app_app_of_comp_eq (hsec.trans (Category.id_comp (𝟙 _)).symm) G
    exact h
  rw [← isPointwiseLeftKan_iff_isEmptyOutside]
  exact fun x ↦ (FullInclusionKanExtension.absolute_iff_relative _).1
    ((hLK (b.app (op ⦋0⦌) G)).pointwise x)

/-- **Extension by the empty space.** Let `j : V ⟶ Y` be an open embedding. The restriction of
sheaves of spaces to `V` has a left adjoint `j_!`. The restriction of `j_! G` to `V` is `G`, and
`j_! G` is empty on the open subsets which are not contained in `V`. -/
theorem exists_leftAdjoint_sheafOpenRestriction [Small.{u} Y] (hj : IsOpenEmbedding j) :
    ∃ e : (sheavesOfSpace V spaces.{u} : SSet.{u + 1}) ⟶
        (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint e (sheafOpenRestriction hj spaces.{u}) ∧
      e ≫ sheafOpenRestriction hj spaces.{u} = 𝟙 _ ∧
      ∀ G, IsEmptyOutside (imageOpens hj ⊤) (sheafDiagram (e.app (op ⦋0⦌) G)) := by
  have hB : ((ihom (nerve (Opens Y)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hV : ((ihom (nerve (Opens V)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨L, adj, hsec, hLK⟩ := exists_presheafExtension hj
  -- It preserves sheaves.
  have hval (G : (sheavesOfSpace V spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
      ∃ F : nerve (Opens Y)ᵒᵖ ⟶ spaces.{u},
        functionSpaceVertexEquiv _ _ F = L.app (op ⦋0⦌) G.1 ∧ IsSheaf F ∧
          IsEmptyOutside (imageOpens hj ⊤) F := by
    obtain ⟨F, hF, hF₁, hF₂⟩ := hLK G.1
    refine ⟨F, hF, hF₁.isSheaf hj ?_, hF₁⟩
    rw [← mem_sheavesOfSpace_vertex, hF₂]
    exact G.2
  let e : (sheavesOfSpace V spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) :=
    Subcomplex.lift ((sheavesOfSpace V spaces.{u}).ι ≫ L) (by
      apply range_le_fullSubcategory_of_vertices
      intro G
      obtain ⟨F, hF, hF', -⟩ := hval G
      refine (mem_fullSubcategory_obj_zero _ _).1 ?_
      exact hF ▸ (mem_sheavesOfSpace_vertex F).2 hF')
  have he : e ≫ (sheavesOfSpace Y spaces.{u}).ι = (sheavesOfSpace V spaces.{u}).ι ≫ L :=
    Subcomplex.lift_ι _ _
  refine ⟨e, adj.fullSubcategories he (sheafOpenRestriction_ι hj spaces.{u}), ?_, fun G ↦ ?_⟩
  · rw [← cancel_mono (sheavesOfSpace V spaces.{u}).ι, Category.assoc, sheafOpenRestriction_ι,
      reassoc_of% he]
    exact (congrArg ((sheavesOfSpace V spaces.{u}).ι ≫ ·) hsec).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · obtain ⟨F, hF, -, hF'⟩ := hval G
    have h : sheafDiagram (e.app (op ⦋0⦌) G) = F := (Equiv.symm_apply_eq _).2
      ((app_app_of_comp_eq he G).trans hF.symm)
    exact h ▸ hF'

/-- **The pullback to the slice over an open subset.** Let `j : V ⟶ Y` and `y` be as in
`categoricalEquivalences_slice_sheafOpenRestriction`, and let `π^* : Shv(Y) ⟶ Shv(Y)_{/y}` be right
adjoint to the projection. Under the equivalence `Shv(Y)_{/y} ≃ Shv(V)` the functor `π^*` is the
restriction to `V`. -/
theorem areHomotopic_slicePullback_sheafOpenRestriction [Small.{u} Y] (hj : IsOpenEmbedding j)
    (y : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (hy : ∀ W ≤ imageOpens hj ⊤, IsFinal spaces.{u} (sheafValue y W))
    (hy' : IsEmptyOutside (imageOpens hj ⊤) (sheafDiagram y))
    {g : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y :
      (Δ[0] : SSet.{u + 1}) ⟶ (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}))}
    (hg : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) g) :
    AreHomotopic (g ≫ simplicialOvercategoryProjection _ ≫ sheafOpenRestriction hj spaces.{u})
      (sheafOpenRestriction hj spaces.{u}) := by
  let p := simplicialOvercategoryProjection (SSet.const y :
      (Δ[0] : SSet.{u + 1}) ⟶ (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}))
  have := quasicategory_simplicialOvercategory (SSet.const y :
      (Δ[0] : SSet.{u + 1}) ⟶ (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}))
  obtain ⟨r, hr, -⟩ := exists_trivialKanFibrations_slice_supported hj y hy hy'
  obtain ⟨m, hm⟩ := exists_supportedInclusion (Y := Y) (imageOpens hj ⊤)
  obtain ⟨e, he, he₁, he₂⟩ := exists_leftAdjoint_sheafOpenRestriction hj
  let s := supportedRestriction hj
  have hms : m ≫ sheafOpenRestriction hj spaces.{u} = s := by
    rw [← cancel_mono (sheavesOfSpace V spaces.{u}).ι, Category.assoc, sheafOpenRestriction_ι]
    exact (congrArg (· ≫ (pre (nerveMap (imageOpens hj).monotone.functor.op)).app _) hm).trans
      (fullSubcategoryPre_ι _ _).symm
  have hrm : r ≫ m = p := by
    rw [← cancel_mono (sheavesOfSpace Y spaces.{u}).ι, Category.assoc, hm, hr]
  -- The extension by the empty space as a functor to the sheaves which are empty outside `V`.
  let k : (sheavesOfSpace V spaces.{u} : SSet.{u + 1}) ⟶
      (fullSubcategory _ (supportedObjects (imageOpens hj ⊤)) : SSet.{u + 1}) :=
    Subcomplex.lift (e ≫ (sheavesOfSpace Y spaces.{u}).ι) (by
      apply range_le_fullSubcategory_of_vertices
      intro G
      exact ⟨isSheaf_sheafDiagram (e.app (op ⦋0⦌) G), he₂ G⟩)
  have hkm : k ≫ m = e := by
    rw [← cancel_mono (sheavesOfSpace Y spaces.{u}).ι, Category.assoc, hm]
    exact Subcomplex.lift_ι _ _
  have hks : k ≫ s = 𝟙 _ := by rw [← hms, reassoc_of% hkm, he₁]
  -- The projection of the slice corresponds to the extension by the empty space.
  have hpe : AreHomotopic (p ≫ sheafOpenRestriction hj spaces.{u} ≫ e) p := by
    have h := (areHomotopic_of_comp_trivialKanFibration
      (trivialKanFibrations_supportedRestriction hj) (f := (r ≫ s) ≫ k) (g := r) (by
        rw [Category.assoc]
        exact (congrArg ((r ≫ s) ≫ ·) hks).trans (Category.comp_id _))).comp_right m
    rwa [Category.assoc, hkm, hrm, ← hms, reassoc_of% hrm, Category.assoc] at h
  have hΦ := categoricalEquivalences_slice_sheafOpenRestriction hj y hy hy'
  obtain ⟨Ψ, h₁, h₂⟩ := exists_homotopyInverse hΦ
  have adj := isQuasicategoryLeftAdjoint_comp _ _ _ _
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁) hg
  refine (adj.of_areHomotopic_left ?_).areHomotopic_rightAdjoint he
  have h₃ := (hpe.comp_left Ψ).symm.trans (by
    have h := h₂.comp_right e
    simpa only [Category.assoc, Category.id_comp] using h)
  exact h₃

/-! ### Subspaces -/

private theorem imageOpens_subtypeVal_top (U : Opens Y) :
    imageOpens (j := ⟨((↑) : U → Y), continuous_subtype_val⟩) U.isOpenEmbedding' ⊤ = U := by
  ext x
  simp

private theorem isEmptyOutside_openSubterminal (U : Opens Y) :
    IsEmptyOutside U (sheafDiagram (openSubterminal U)) := fun _ hW ↦
  isEmpty_sheafSections_openSubterminal hW

/-- **The slice over the subterminal sheaf of an open subset.** Let `U` be an open subset of `Y`
with subterminal sheaf `s_U`. The projection `Shv(Y)_{/s_U} ⟶ Shv(Y)` followed by the restriction to
`U` is an equivalence `Shv(Y)_{/s_U} ≃ Shv(U)`. -/
theorem categoricalEquivalences_slice_openSubterminal [Small.{u} Y] (U : Opens Y) :
    categoricalEquivalences (simplicialOvercategoryProjection (SSet.const (openSubterminal U) :
      (Δ[0] : SSet.{u + 1}) ⟶ (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})) ≫
        sheafOpenRestriction (j := ⟨((↑) : U → Y), continuous_subtype_val⟩) U.isOpenEmbedding'
          spaces.{u}) :=
  categoricalEquivalences_slice_sheafOpenRestriction U.isOpenEmbedding' _
    (fun _ hW ↦ isFinal_sheafValue_openSubterminal (hW.trans (imageOpens_subtypeVal_top U).le))
    ((imageOpens_subtypeVal_top U).symm ▸ isEmptyOutside_openSubterminal U)

/-- Let `π^*` be right adjoint to the projection `Shv(Y)_{/s_U} ⟶ Shv(Y)`. Under the equivalence
`Shv(Y)_{/s_U} ≃ Shv(U)` it is the restriction to `U`. -/
theorem areHomotopic_slicePullback_openSubterminal [Small.{u} Y] (U : Opens Y)
    {g : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const (openSubterminal U) :
        (Δ[0] : SSet.{u + 1}) ⟶ (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}))}
    (hg : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) g) :
    AreHomotopic (g ≫ simplicialOvercategoryProjection _ ≫
      sheafOpenRestriction (j := ⟨((↑) : U → Y), continuous_subtype_val⟩) U.isOpenEmbedding'
        spaces.{u})
      (sheafOpenRestriction (j := ⟨((↑) : U → Y), continuous_subtype_val⟩) U.isOpenEmbedding'
        spaces.{u}) :=
  areHomotopic_slicePullback_sheafOpenRestriction U.isOpenEmbedding' _
    (fun _ hW ↦ isFinal_sheafValue_openSubterminal (hW.trans (imageOpens_subtypeVal_top U).le))
    ((imageOpens_subtypeVal_top U).symm ▸ isEmptyOutside_openSubterminal U) hg

end

end HigherToposTheory

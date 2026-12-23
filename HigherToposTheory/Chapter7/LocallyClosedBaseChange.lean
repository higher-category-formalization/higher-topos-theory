module

public import HigherToposTheory.Chapter7.OpenRestriction

import HigherToposTheory.Chapter5.AdjunctionComposition
import all HigherToposTheory.Chapter7.ClosedBaseChange
import all HigherToposTheory.Chapter7.KSheafRestriction

/-!
# Proper base change along locally closed embeddings

Let `p : X ⟶ Y` be a proper map and `i : Z ⟶ Y` an embedding of locally compact Hausdorff spaces
whose image is locally closed, with fibre product `W`:
```
  W --i'--> X
  |p'       |p
  Z --i-->  Y
```
We show that the canonical map `i^* p_* ⟶ p'_* i'^*` of functors `Shv(X; C) ⟶ Shv(Z; C)` is an
equivalence. This is the case of locally closed embeddings of the nonabelian proper base change
theorem, [HTT Corollary 7.3.1.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=774). In print
`Z ⟶ Y` is an arbitrary continuous map of locally compact Hausdorff spaces. This general case is not
proved here.

The printed statement is about sheaves of spaces, and
[HTT Remark 7.3.1.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=774) discusses sheaves of
complexes of abelian groups. Here, as in `ClosedBaseChange`, the coefficients `C` are any
quasicategory with small limits and left exact small filtered colimits.

## Method

Write `i` as a closed embedding `i₀ : Z ⟶ V` followed by the inclusion `j : V ⟶ Y` of an open
subset. The restriction `sheafInverseImage`, given by `(i^* G)(K) = G(i(K))` on `K`-sheaves, is
defined for all injective continuous maps, and it is compatible with composition. We show that for
the open embedding `j` it agrees with `sheafOpenRestriction`, which sends `F` to `O ↦ F(j(O))`. For
this we use presheaves on the compact and open subsets, as for direct images in `ProperDirectImage`:
precomposition with `S ↦ j(S)` restricts to both functors. Hence `i^*` is homotopic to the composite
of the left adjoints of `j_*` and of `i₀_*`, and so it is left adjoint to `i_*`. Base change for
`i^*` holds strictly on `K`-sheaves, and `i_*` is fully faithful. So
`isLeftAdjointableSquare_of_areHomotopic` applies.

## Main results

- `areHomotopic_sheafInverseImage_sheafOpenRestriction`: the two restrictions to an open subspace.
- `areHomotopic_sheafInverseImage_comp`: restriction along a composite of injective maps.
- `sheafInverseImage_isLeftAdjoint_of_isLocallyClosed`: the adjunction of `i^*` and `i_*` for a
  locally closed embedding `i`.
- `isLeftAdjointableSquare_sheafDirectImage_locallyClosed`: proper base change along locally closed
  embeddings, with `isLeftAdjointableSquare_sheafDirectImage_locallyClosed_subset` for locally
  closed subsets and `isLeftAdjointableSquare_sheafDirectImage_locallyClosed_spaces` for sheaves of
  spaces.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet TopologicalSpace Topology
open HigherToposTheory.CompactOrOpen (sheavesToKSheaves kSheavesToSheaves)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.KSheafLocality
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Restriction to an open subspace on compact and open subsets -/

section OpenEmbedding

variable {V Y : Type u} [TopologicalSpace V] [TopologicalSpace Y] {j : C(V, Y)}

/-- The image of compact and open subsets under an open embedding, as a monotone map. -/
@[expose] def imageCompactOrOpen (hj : IsOpenEmbedding j) : CompactOrOpen V →o CompactOrOpen Y where
  toFun S := ⟨j '' S.1, S.2.imp (·.image j.continuous) (hj.isOpenMap _)⟩
  monotone' _ _ h := Set.image_mono h

@[simp] theorem coe_imageCompactOrOpen (hj : IsOpenEmbedding j) (S : CompactOrOpen V) :
    (imageCompactOrOpen hj S).1 = j '' S.1 := rfl

/-- The image of compact sets agrees with the image in `K(Y) ∪ U(Y)`. -/
@[reassoc]
theorem iK_comp_imageCompactOrOpen (hj : IsOpenEmbedding j) :
    CompactOrOpen.iK V ≫ nerveMap (imageCompactOrOpen hj).monotone.functor.op =
      imageCompactsNerve j ≫ CompactOrOpen.iK Y := by
  rw [← cancel_epi (nerveOpIso (CompactSubsets V)).hom,
    CompactOrOpen.nerveOpIso_hom_comp_iK_assoc, nerveOpIso_hom_comp_imageCompactsNerve_assoc,
    CompactOrOpen.nerveOpIso_hom_comp_iK]
  rfl

/-- The image of open sets agrees with the image in `K(Y) ∪ U(Y)`. -/
@[reassoc]
theorem iU_comp_imageCompactOrOpen (hj : IsOpenEmbedding j) :
    CompactOrOpen.iU V ≫ nerveMap (imageCompactOrOpen hj).monotone.functor.op =
      nerveMap (imageOpens hj).monotone.functor.op ≫ CompactOrOpen.iU Y := rfl

/-- **Neighbourhoods of `j(S)`.** Let `j : V ⟶ Y` be an open embedding and `S` a compact or open
subset of `V`. Then `F(j(S))` is the colimit of `F(U)` over the open sets `U ⊇ j(S)` of `Y` if and
only if it is the colimit of `F(j(O))` over the open sets `O ⊇ S` of `V`. -/
theorem isColimitDiagram_posetCocone_imageCompactOrOpen_iff (hj : IsOpenEmbedding j) {C : SSet.{u}}
    [C.Quasicategory] (F : nerve (CompactOrOpen Y)ᵒᵖ ⟶ C) (S : CompactOrOpen V) :
    IsColimitDiagram (posetCocone (fun O : CompactOrOpen V ↦ IsOpen O.1) S ≫
        nerveMap (imageCompactOrOpen hj).monotone.functor.op ≫ F) ↔
      IsColimitDiagram (posetCocone (fun U : CompactOrOpen Y ↦ IsOpen U.1)
        (imageCompactOrOpen hj S) ≫ F) := by
  refine isColimitDiagram_posetCocone_comp_iff (imageCompactOrOpen hj) F
    (fun O _ hO ↦ hj.isOpenMap _ hO) fun U hSU hU ↦ ⟨?_, .inl ?_⟩
  · exact ⟨⟨j ⁻¹' U.1, .inr (hU.preimage j.continuous)⟩, Set.image_subset_iff.1 hSU,
      hU.preimage j.continuous, Set.image_preimage_subset j U.1⟩
  · exact fun O₁ ⟨h₁, hO₁, hU₁⟩ O₂ ⟨_, hO₂, hU₂⟩ ↦ ⟨⟨O₁.1 ∪ O₂.1, .inr (IsOpen.union hO₁ hO₂)⟩,
      ⟨Set.Subset.trans h₁ Set.subset_union_left, IsOpen.union hO₁ hO₂,
        (Set.image_union j _ _).subset.trans (Set.union_subset hU₁ hU₂)⟩, Set.subset_union_left,
      Set.subset_union_right⟩

/-- If a presheaf `F` on the compact and open subsets of `Y` is a left Kan extension of its
restriction to the open subsets, then so is `S ↦ F(j(S))` for every open embedding `j`. -/
theorem isPointwiseLeftKan_comp_imageCompactOrOpen (hj : IsOpenEmbedding j) {C : SSet.{u}}
    [C.Quasicategory] {F : nerve (CompactOrOpen Y)ᵒᵖ ⟶ C}
    (hF : IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen Y ↦ IsOpen S.1) F) :
    IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen V ↦ IsOpen S.1)
      (nerveMap (imageCompactOrOpen hj).monotone.functor.op ≫ F) := by
  rw [isPointwiseLeftKan_posetObjProp_iff] at hF ⊢
  refine fun S hS ↦ (isColimitDiagram_posetCocone_imageCompactOrOpen_iff hj F S).2 (hF _ fun h ↦ ?_)
  exact hS ((hj.isOpen_iff_image_isOpen).2 h)

variable (hj : IsOpenEmbedding j) (C : SSet.{u}) [C.Quasicategory]

/-- **The restriction on `Shv_KU`** to an open subspace: the functor
`j^* : Shv_KU(Y; C) ⟶ Shv_KU(V; C)` with `(j^* F)(S) = F(j(S))` for every compact or open subset
`S` of `V`. -/
def compactOrOpenRestriction : (CompactOrOpen.compactOrOpenSheaves Y C : SSet.{u}) ⟶
    (CompactOrOpen.compactOrOpenSheaves V C : SSet.{u}) :=
  fullSubcategoryPre (nerveMap (imageCompactOrOpen hj).monotone.functor.op) fun F hF ↦ by
    rw [CompactOrOpen.mem_compactOrOpenSheaves_iff_isSheaf] at hF ⊢
    rw [iU_comp_imageCompactOrOpen_assoc]
    exact ⟨hF.1.comp_imageOpens hj, isPointwiseLeftKan_comp_imageCompactOrOpen hj hF.2⟩

/-- The restriction on `Shv_KU` is precomposition with `S ↦ j(S)` on underlying presheaves. -/
@[reassoc]
theorem compactOrOpenRestriction_ι :
    compactOrOpenRestriction hj C ≫ (CompactOrOpen.compactOrOpenSheaves V C).ι =
      (CompactOrOpen.compactOrOpenSheaves Y C).ι ≫
        (pre (nerveMap (imageCompactOrOpen hj).monotone.functor.op)).app C :=
  fullSubcategoryPre_ι _ _

/-- The restriction to `V` commutes with the restriction to the open subsets. -/
@[reassoc]
theorem compactOrOpenRestriction_restrictionToSheaves :
    compactOrOpenRestriction hj C ≫ CompactOrOpen.restrictionToSheaves V C =
      CompactOrOpen.restrictionToSheaves Y C ≫ sheafOpenRestriction hj C := by
  apply (cancel_mono (sheavesOfSpace V C).ι).1
  rw [Category.assoc, Category.assoc, CompactOrOpen.restrictionToSheaves_ι, sheafOpenRestriction_ι,
    compactOrOpenRestriction_ι_assoc, CompactOrOpen.restrictionToSheaves_ι_assoc,
    ← NatTrans.comp_app, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
    ← MonoidalClosed.pre_map, iU_comp_imageCompactOrOpen]

variable [T2Space V] [T2Space Y] [LocallyCompactSpace V] [LocallyCompactSpace Y] [Small.{v} V]
  [Small.{v} Y] (hC : HasLeftExactFilteredColimits.{u, v} C)

/-- The restriction to `V` commutes with the restriction to the compact subsets. -/
@[reassoc]
theorem compactOrOpenRestriction_restrictionToKSheaves :
    compactOrOpenRestriction hj C ≫ CompactOrOpen.restrictionToKSheaves V C hC =
      CompactOrOpen.restrictionToKSheaves Y C hC ≫ kSheafRestriction hj.injective C := by
  apply (cancel_mono (kSheaves V C).ι).1
  rw [Category.assoc, Category.assoc, CompactOrOpen.restrictionToKSheaves_ι, kSheafRestriction_ι,
    compactOrOpenRestriction_ι_assoc, CompactOrOpen.restrictionToKSheaves_ι_assoc,
    ← NatTrans.comp_app, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
    ← MonoidalClosed.pre_map, iK_comp_imageCompactOrOpen]

/-- For an open embedding `j`, the restriction `F ↦ (O ↦ F(j(O)))` of sheaves corresponds to the
restriction `G ↦ (K ↦ G(j(K)))` of `K`-sheaves. -/
theorem areHomotopic_sheafOpenRestriction_sheavesToKSheaves :
    AreHomotopic (sheafOpenRestriction hj C ≫ sheavesToKSheaves V C hC)
      (sheavesToKSheaves Y C hC ≫ kSheafRestriction hj.injective C) := by
  have h : AreHomotopic (sheafOpenRestriction hj C ≫ CompactOrOpen.sheafExtension V C hC)
      (CompactOrOpen.sheafExtension Y C hC ≫ compactOrOpenRestriction hj C) :=
    areHomotopic_of_comp_trivialKanFibration
      (CompactOrOpen.trivialKanFibrations_restrictionToSheaves V C hC) (by
        rw [Category.assoc, Category.assoc, CompactOrOpen.sheafExtension_restrictionToSheaves,
          compactOrOpenRestriction_restrictionToSheaves,
          CompactOrOpen.sheafExtension_restrictionToSheaves_assoc, Category.comp_id])
  have h' := h.comp_right (CompactOrOpen.restrictionToKSheaves V C hC)
  rwa [Category.assoc, Category.assoc, compactOrOpenRestriction_restrictionToKSheaves,
    ← Category.assoc (CompactOrOpen.sheafExtension Y C hC)] at h'

variable {C}

/-- **Two descriptions of the restriction to an open subspace.** For an open embedding `j` of
locally compact Hausdorff spaces, the functor `sheafInverseImage`, defined by means of `K`-sheaves,
is homotopic to the functor `F ↦ (O ↦ F(j(O)))`. -/
theorem areHomotopic_sheafInverseImage_sheafOpenRestriction (hLim : AdmitsSmallLimits.{u, v} C) :
    AreHomotopic (sheafInverseImage hC hLim hj.injective) (sheafOpenRestriction hj C) := by
  have h₁ := (areHomotopic_sheafOpenRestriction_sheavesToKSheaves hj C hC).symm.comp_right
    (kSheavesToSheaves V C hC hLim)
  have h₂ := (CompactOrOpen.areHomotopic_sheavesToKSheaves_comp V C hC hLim).comp_left
    (sheafOpenRestriction hj C)
  rw [Category.assoc, Category.assoc] at h₁
  rw [Category.comp_id] at h₂
  exact h₁.trans h₂

end OpenEmbedding

/-! ### Composites -/

section Composition

variable {Z V Y : Type u} [TopologicalSpace Z] [TopologicalSpace V] [TopologicalSpace Y]
  [T2Space Z] [T2Space V] [T2Space Y] [LocallyCompactSpace Z] [LocallyCompactSpace V]
  {i : C(Z, V)} {j : C(V, Y)} (hi : Function.Injective i) (hj : Function.Injective j)
  {C : SSet.{u}} [C.Quasicategory]

/-- Restrictions of `K`-sheaves compose: `(j ∘ i)^* = i^* ∘ j^*`. -/
theorem kSheafRestriction_comp (C : SSet.{u}) [C.Quasicategory] :
    kSheafRestriction (i := j.comp i) (hj.comp hi) C =
      kSheafRestriction hj C ≫ kSheafRestriction hi C := by
  apply (cancel_mono (kSheaves Z C).ι).1
  have h : imageCompactsNerve (j.comp i) = imageCompactsNerve i ≫ imageCompactsNerve j := by
    rw [opNerve_comp, show (imageCompacts j).comp (imageCompacts i) = imageCompacts (j.comp i) from
      OrderHom.ext _ _ (funext fun K ↦ Subtype.ext (Set.image_comp j i K.1).symm)]
  rw [Category.assoc, kSheafRestriction_ι, kSheafRestriction_ι, kSheafRestriction_ι_assoc, h,
    MonoidalClosed.pre_map, NatTrans.comp_app]

/-- **Restrictions of sheaves compose.** For injective continuous maps `i` and `j` of locally
compact Hausdorff spaces, `(j ∘ i)^*` is homotopic to `i^* ∘ j^*`. -/
theorem areHomotopic_sheafInverseImage_comp [LocallyCompactSpace Y] [Small.{v} Z] [Small.{v} V]
    [Small.{v} Y] (hC : HasLeftExactFilteredColimits.{u, v} C)
    (hLim : AdmitsSmallLimits.{u, v} C) :
    AreHomotopic (sheafInverseImage (i := j.comp i) hC hLim (hj.comp hi))
      (sheafInverseImage hC hLim hj ≫ sheafInverseImage hC hLim hi) := by
  have h := ((areHomotopic_sheafInverseImage_sheavesToKSheaves hC hLim hj).comp_right
    (kSheafRestriction hi C ≫ kSheavesToSheaves Z C hC hLim)).symm
  rw [Category.assoc, Category.assoc, ← Category.assoc (kSheafRestriction hj C),
    ← kSheafRestriction_comp hi hj C] at h
  exact h

end Composition

/-! ### Locally closed embeddings -/

section LocallyClosed

variable {Z Y : Type u} [TopologicalSpace Z] [TopologicalSpace Y] {i : C(Z, Y)}

/-- An embedding with locally closed image is a closed embedding into an open subset. -/
theorem exists_isClosedEmbedding_opens (hi : IsEmbedding i) (hl : IsLocallyClosed (Set.range i)) :
    ∃ (V : Opens Y) (i₀ : C(Z, V)), IsClosedEmbedding i₀ ∧
      i = (⟨((↑) : V → Y), continuous_subtype_val⟩ : C(V, Y)).comp i₀ := by
  obtain ⟨V, T, hV, hT, h⟩ := hl
  have hiV (z : Z) : i z ∈ V := (h.subset ⟨z, rfl⟩).1
  let i₀ : C(Z, (⟨V, hV⟩ : Opens Y)) := ⟨fun z ↦ ⟨i z, hiV z⟩, by fun_prop⟩
  refine ⟨⟨V, hV⟩, i₀, ⟨.of_comp i₀.continuous continuous_subtype_val hi, ?_⟩, rfl⟩
  convert hT.preimage (continuous_subtype_val (p := (· ∈ (⟨V, hV⟩ : Opens Y)))) using 1
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨z, rfl⟩
    exact (h.subset ⟨z, rfl⟩).2
  · obtain ⟨z, hz⟩ := h.superset ⟨y.2, hy⟩
    exact ⟨z, Subtype.ext hz⟩

variable [T2Space Z] [T2Space Y] [LocallyCompactSpace Z] [LocallyCompactSpace Y] [Small.{v} Z]
  [Small.{v} Y] {C : SSet.{u}} [C.Quasicategory] (hC : HasLeftExactFilteredColimits.{u, v} C)
  (hLim : AdmitsSmallLimits.{u, v} C)

/-- For a locally closed embedding `i`, the functor `i^*` is left adjoint to `i_*`, and `i^* i_*` is
homotopic to the identity. -/
private theorem sheafInverseImage_of_isLocallyClosed (hi : IsEmbedding i)
    (hl : IsLocallyClosed (Set.range i)) :
    IsQuasicategoryLeftAdjoint (sheafInverseImage hC hLim hi.injective) (sheafDirectImage i C) ∧
      AreHomotopic (sheafDirectImage i C ≫ sheafInverseImage hC hLim hi.injective) (𝟙 _) := by
  obtain ⟨V, i₀, hi₀, rfl⟩ := exists_isClosedEmbedding_opens hi hl
  let j : C(V, Y) := ⟨((↑) : V → Y), continuous_subtype_val⟩
  have hj : IsOpenEmbedding j := V.isOpen.isOpenEmbedding_subtypeVal
  have : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  -- The restriction along `i` is the restriction along `j` followed by the one along `i₀`.
  have h : AreHomotopic (sheafInverseImage hC hLim hi.injective)
      (sheafOpenRestriction hj C ≫ sheafInverseImage hC hLim hi₀.injective) :=
    (areHomotopic_sheafInverseImage_comp hi₀.injective hj.injective hC hLim).trans
      ((areHomotopic_sheafInverseImage_sheafOpenRestriction hj hC hLim).comp_right _)
  constructor
  · rw [sheafDirectImage_comp]
    exact (isQuasicategoryLeftAdjoint_comp _ _ _ _ (sheafOpenRestriction_isLeftAdjoint hj C)
      (sheafInverseImage_isLeftAdjoint hC hLim hi₀)).of_areHomotopic_left h.symm
  · refine (h.comp_left _).trans ?_
    rw [sheafDirectImage_comp, Category.assoc, sheafDirectImage_sheafOpenRestriction_assoc hj]
    exact areHomotopic_sheafDirectImage_sheafInverseImage hC hLim hi₀

/-- **Restriction of sheaves is left adjoint to the direct image, for locally closed embeddings.**
Let `i : Z ⟶ Y` be an embedding of locally compact Hausdorff spaces with locally closed image. Then
`i^* : Shv(Y; C) ⟶ Shv(Z; C)` is left adjoint to the direct image `i_*`. -/
theorem sheafInverseImage_isLeftAdjoint_of_isLocallyClosed (hi : IsEmbedding i)
    (hl : IsLocallyClosed (Set.range i)) :
    IsQuasicategoryLeftAdjoint (sheafInverseImage hC hLim hi.injective) (sheafDirectImage i C) :=
  (sheafInverseImage_of_isLocallyClosed hC hLim hi hl).1

/-- For a locally closed embedding `i`, the functor `i^* i_*` on sheaves is homotopic to the
identity. -/
theorem areHomotopic_sheafDirectImage_sheafInverseImage_of_isLocallyClosed (hi : IsEmbedding i)
    (hl : IsLocallyClosed (Set.range i)) :
    AreHomotopic (sheafDirectImage i C ≫ sheafInverseImage hC hLim hi.injective) (𝟙 _) :=
  (sheafInverseImage_of_isLocallyClosed hC hLim hi hl).2

end LocallyClosed

/-! ### Base change -/

section BaseChange

variable {X Y Z W : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W] [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
  [Small.{v} X] [Small.{v} Y] {p : C(X, Y)}

/-- The base change `p'` of a proper map `p` along an embedding `i` is proper. -/
private theorem isProperMap_of_isEmbedding {X Y Z W : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W] {p : C(X, Y)} {i : C(Z, Y)}
    {p' : C(W, Z)} {i' : C(W, X)} (hp : IsProperMap p) (hi : IsEmbedding i) (hi' : IsEmbedding i')
    (h : ∀ w, p (i' w) = i (p' w)) (hr : Set.range i' = p ⁻¹' Set.range i) : IsProperMap p' := by
  convert (hi.toHomeomorph.symm.isProperMap.comp (hp.restrictPreimage (Set.range i))).comp
    ((Homeomorph.setCongr hr).isProperMap.comp hi'.toHomeomorph.isProperMap) using 1
  ext w
  apply hi.toHomeomorph.injective
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
  exact Subtype.ext (h w).symm

/-- **Proper base change along a locally closed embedding**
([HTT Corollary 7.3.1.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=774) for locally
closed embeddings, with more general coefficients). Let
```
  W --i'--> X
  |p'       |p
  Z --i-->  Y
```
be a commutative square of topological spaces such that `W` maps onto the fibre product, where `X`
and `Y` are locally compact Hausdorff spaces, `p` is proper, and `i` and `i'` are embeddings.
Suppose that the image of `i` is locally closed. Then the square of direct images
```
  Shv(W; C) --i'_*--> Shv(X; C)
     |p'_*               |p_*
  Shv(Z; C) --i_*-->  Shv(Y; C)
```
is left adjointable: the canonical map `i^* p_* ⟶ p'_* i'^*`, the mate of `p_* i'_* = i_* p'_*`, is
an equivalence. The assumptions of the source on `Z`, `W` and `p'` follow from the others: `Z` and
`W` are locally compact Hausdorff spaces, and `p'` is proper. -/
theorem isLeftAdjointableSquare_sheafDirectImage_locallyClosed {i : C(Z, Y)} {p' : C(W, Z)}
    {i' : C(W, X)} {C : SSet.{u}} [C.Quasicategory] (hC : HasLeftExactFilteredColimits.{u, v} C)
    (hLim : AdmitsSmallLimits.{u, v} C) (hp : IsProperMap p) (hi : IsEmbedding i)
    (hi' : IsEmbedding i') (hl : IsLocallyClosed (Set.range i)) (h : ∀ w, p (i' w) = i (p' w))
    (hW : ∀ x z, p x = i z → ∃ w, i' w = x ∧ p' w = z) :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square C h)) := by
  have hr : Set.range i' = p ⁻¹' Set.range i := Set.ext fun x ↦
    ⟨fun ⟨w, hw⟩ ↦ ⟨p' w, hw ▸ (h w).symm⟩,
      fun ⟨z, hz⟩ ↦ (hW x z hz.symm).imp fun _ hw ↦ hw.1⟩
  have hl' : IsLocallyClosed (Set.range i') := hr ▸ hl.preimage p.continuous
  have hp' := isProperMap_of_isEmbedding hp hi hi' h hr
  have := hi.t2Space
  have := hi'.t2Space
  have := hl.locallyCompactSpace
  have := hl'.locallyCompactSpace
  have := hi.toHomeomorph.symm.locallyCompactSpace_iff.1 ‹_›
  have := hi'.toHomeomorph.symm.locallyCompactSpace_iff.1 ‹_›
  have : Small.{v} Z := small_of_injective hi.injective
  have : Small.{v} W := small_of_injective hi'.injective
  exact isLeftAdjointableSquare_of_areHomotopic
    (sheafInverseImage_isLeftAdjoint_of_isLocallyClosed hC hLim hi hl)
    (sheafInverseImage_isLeftAdjoint_of_isLocallyClosed hC hLim hi' hl')
    (areHomotopic_sheafDirectImage_sheafInverseImage_of_isLocallyClosed hC hLim hi hl)
    (areHomotopic_sheafDirectImage_sheafInverseImage_of_isLocallyClosed hC hLim hi' hl')
    (areHomotopic_sheafDirectImage_sheafInverseImage_baseChange hC hLim hp hp' hi.injective
      hi'.injective h hW) _

/-- **Proper base change to a locally closed subset.** Let `p : X ⟶ Y` be a proper map of locally
compact Hausdorff spaces and `T` a locally closed subset of `Y`. Then base change along the
inclusion of `T` holds for `p` and its restriction `p⁻¹(T) ⟶ T`. -/
theorem isLeftAdjointableSquare_sheafDirectImage_locallyClosed_subset {C : SSet.{u}}
    [C.Quasicategory] (hC : HasLeftExactFilteredColimits.{u, v} C)
    (hLim : AdmitsSmallLimits.{u, v} C) (hp : IsProperMap p) {T : Set Y} (hT : IsLocallyClosed T) :
    IsLeftAdjointableSquare (strictSquareIso
      (sheafDirectImage_square (p := p) (i := ⟨((↑) : T → Y), continuous_subtype_val⟩)
        (p' := p.restrictPreimage T) (i' := ⟨((↑) : p ⁻¹' T → X), continuous_subtype_val⟩) C
        fun _ ↦ rfl)) :=
  isLeftAdjointableSquare_sheafDirectImage_locallyClosed
    (i := ⟨((↑) : T → Y), continuous_subtype_val⟩) (p' := p.restrictPreimage T)
    (i' := ⟨((↑) : p ⁻¹' T → X), continuous_subtype_val⟩) hC hLim hp .subtypeVal .subtypeVal
    (by simpa only [ContinuousMap.coe_mk, Subtype.range_coe] using hT) (fun _ ↦ rfl) fun x z h ↦
      ⟨⟨x, show p x ∈ T from (show p x = z from h) ▸ z.2⟩, rfl, Subtype.ext h⟩

omit [Small.{v} X] [Small.{v} Y] in
/-- **Proper base change along a locally closed embedding, for sheaves of spaces.** As elsewhere in
the Book, `Shv(X)` is formed on the copy of `X` in the next universe. -/
theorem isLeftAdjointableSquare_sheafDirectImage_locallyClosed_spaces {i : C(Z, Y)} {p' : C(W, Z)}
    {i' : C(W, X)} (hp : IsProperMap p) (hi : IsEmbedding i) (hi' : IsEmbedding i')
    (hl : IsLocallyClosed (Set.range i)) (h : ∀ w, p (i' w) = i (p' w))
    (hW : ∀ x z, p x = i z → ∃ w, i' w = x ∧ p' w = z) :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{u, u + 1} p) (i := uliftContinuousMap.{u, u + 1} i)
      (p' := uliftContinuousMap.{u, u + 1} p') (i' := uliftContinuousMap.{u, u + 1} i')
      spaces.{u} fun w ↦ congrArg ULift.up (h w.down))) :=
  isLeftAdjointableSquare_sheafDirectImage_locallyClosed
    hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
    (isProperMap_uliftContinuousMap hp) hi.uliftMap hi'.uliftMap (by
      convert hl.preimage continuous_uliftDown using 1
      ext y
      exact ⟨fun ⟨z, hz⟩ ↦ ⟨z.down, congrArg ULift.down hz⟩, fun ⟨z, hz⟩ ↦ ⟨⟨z⟩, ULift.ext hz⟩⟩)
    (fun w ↦ congrArg ULift.up (h w.down)) fun x z hx ↦
      (hW x.down z.down (congrArg ULift.down hx)).elim fun w hw ↦
        ⟨⟨w⟩, congrArg ULift.up hw.1, congrArg ULift.up hw.2⟩

end BaseChange

end

end HigherToposTheory

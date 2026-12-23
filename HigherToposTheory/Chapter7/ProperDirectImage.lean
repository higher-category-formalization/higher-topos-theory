module

public import HigherToposTheory.Chapter7.CompactGlobalSections
public import HigherToposTheory.Chapter7.DirectImageSheaves
public import Mathlib.Topology.Maps.Proper.Basic

import all HigherToposTheory.Chapter5.KappaCompactLeftFibrations
import HigherToposTheory.Chapter5.TrivialFibrationContinuity
import all HigherToposTheory.Chapter7.KSheafLocality
import all HigherToposTheory.Chapter7.SheafKSheafEquivalence

/-!
# Direct images under proper maps

Let `p : X ⟶ Y` be a proper map of locally compact Hausdorff spaces and `C` a quasicategory. The
preimage of a compact set is compact, so `(p_* G)(K) = G(p⁻¹ K)` makes sense for a `K`-sheaf `G`
on `X`. We show that `p_* G` is a `K`-sheaf, and that this direct image corresponds to the direct
image of sheaves `(p_* F)(V) = F(p⁻¹ V)` under the equivalences of
[HTT Corollary 7.3.4.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=791).

For the comparison, let `Shv_KU(X; C)` be the ∞-category of the presheaves on the compact and open
subsets of `X` from HTT Theorem 7.3.4.9. The preimage of compact and open subsets is one monotone
map, and precomposition with it gives the middle column of a diagram
```
  Shv(X; C) ⟵ Shv_KU(X; C) ⟶ Shv_K(X; C)
      ↓             ↓              ↓
  Shv(Y; C) ⟵ Shv_KU(Y; C) ⟶ Shv_K(Y; C)
```
of simplicial sets. Both squares commute strictly, and the horizontal maps are trivial Kan
fibrations. Filtered colimits of `K`-sheaves are computed on each compact subset, so the right
column preserves them, and hence so does the left column. For a point `Y` this is
[HTT Corollary 7.3.4.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=794).

## Hypotheses

- A proper map is closed, so for every open `U ⊇ p⁻¹ K` there is an open `V ⊇ K` with `p⁻¹ V ⊆ U`.
  This gives the middle column, for all topological spaces `X` and `Y`.
- For the third axiom of a `K`-sheaf one also needs a compact neighbourhood of `K` inside `V`, so
  `Y` has to be locally compact. The definition of `K`-sheaves requires Hausdorff spaces.
- The restrictions to the open subsets, on the left, are trivial Kan fibrations for all spaces `X`
  and `Y` if `C` has left exact filtered colimits. The restrictions to the compact subsets, on the
  right, are defined under this assumption on `C` for locally compact Hausdorff spaces, and they are
  trivial Kan fibrations if `C` also has small limits. If `Y` is locally compact and `X` is
  Hausdorff, then `X` is locally compact, by `locallyCompactSpace_of_isProperMap`.

## Main definitions and results

- `kSheafDirectImage hp C : Shv_K(X; C) ⟶ Shv_K(Y; C)`, with the sheaf condition
  `KSheafLocality.IsKSheaf.comp_preimageCompactsNerve`. It exists for every quasicategory `C`.
  `kSheafDirectImage_comp`: it is compatible with composition in `p`.
- `compactOrOpenDirectImage hp C : Shv_KU(X; C) ⟶ Shv_KU(Y; C)`, with the two commutative squares
  `compactOrOpenDirectImage_restrictionToSheaves` and
  `compactOrOpenDirectImage_restrictionToKSheaves`.
- `areHomotopic_sheafDirectImage_sheavesToKSheaves`: the direct images of sheaves and of `K`-sheaves
  correspond to each other.
- `areHomotopic_sheafDirectImage_kSheafEvaluation` and `exists_isColimitDiagram_sheafDirectImage`:
  the formula `(p_* F)_K(K) ≃ F_K(p⁻¹ K)`.
- `isSmallKappaContinuous_kSheafDirectImage`, `isSmallKappaContinuous_sheafDirectImage` and
  `isSmallKappaContinuous_sheafDirectImage_spaces`: direct images under proper maps preserve small
  filtered colimits.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet TopologicalSpace
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.KSheafLocality
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Preimages of compact subsets -/

/-- The preimage of compact subsets under a proper map, as a monotone map. -/
@[expose] def preimageCompacts {p : C(X, Y)} (hp : IsProperMap p) :
    CompactSubsets Y →o CompactSubsets X where
  toFun K := ⟨p ⁻¹' K.1, hp.isCompact_preimage K.2⟩
  monotone' _ _ h := Set.preimage_mono h

@[simp] theorem coe_preimageCompacts {p : C(X, Y)} (hp : IsProperMap p) (K : CompactSubsets Y) :
    (preimageCompacts hp K).1 = p ⁻¹' K.1 := rfl

/-- The preimage of compact and open subsets under a proper map, as a monotone map. -/
@[expose] def preimageCompactOrOpen {p : C(X, Y)} (hp : IsProperMap p) :
    CompactOrOpen Y →o CompactOrOpen X where
  toFun S := ⟨p ⁻¹' S.1, S.2.imp hp.isCompact_preimage fun h ↦ h.preimage p.continuous⟩
  monotone' _ _ h := Set.preimage_mono h

@[simp] theorem coe_preimageCompactOrOpen {p : C(X, Y)} (hp : IsProperMap p)
    (S : CompactOrOpen Y) : (preimageCompactOrOpen hp S).1 = p ⁻¹' S.1 := rfl

/-- The map `N(K(Y))ᵒᵖ ⟶ N(K(X))ᵒᵖ` given by the preimage of compact subsets. Its source and target
are opposites of nerves, as in the definition of `IsKSheaf`. -/
abbrev preimageCompactsNerve {p : C(X, Y)} (hp : IsProperMap p) :
    (nerve (CompactSubsets Y)).op ⟶ (nerve (CompactSubsets X)).op :=
  SSet.opFunctor.map (nerveMap (preimageCompacts hp).monotone.functor)

/-- The preimage of compact subsets on the nerve of the opposite and on the opposite of the
nerve. -/
@[reassoc]
theorem nerveOpIso_hom_comp_preimageCompactsNerve {p : C(X, Y)} (hp : IsProperMap p) :
    (nerveOpIso _).hom ≫ preimageCompactsNerve hp =
      nerveMap (preimageCompacts hp).monotone.functor.op ≫ (nerveOpIso _).hom :=
  (nerveMap_op_comp_nerveOpIso_hom _).symm

/-- On vertices, `preimageCompactsNerve` is the preimage of compact subsets. -/
theorem preimageCompactsNerve_vertex {p : C(X, Y)} (hp : IsProperMap p) (K : CompactSubsets Y) :
    (preimageCompactsNerve hp).app (op ⦋0⦌) (compactVertex K) =
      compactVertex (preimageCompacts hp K) := by
  have h := ConcreteCategory.congr_hom
    (congr_app (nerveOpIso_hom_comp_preimageCompactsNerve hp) (op ⦋0⦌)) (posetOpVertex K)
  rw [compactVertex, compactVertex, ← nerveOpIso_hom_nerveVertex, ← nerveOpIso_hom_nerveVertex]
  exact h.trans (congrArg ((nerveOpIso (CompactSubsets X)).hom.app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl))

/-- The preimage of compact sets agrees with the preimage in `K(X) ∪ U(X)`. -/
@[reassoc]
theorem iK_comp_preimageCompactOrOpen {p : C(X, Y)} (hp : IsProperMap p) :
    CompactOrOpen.iK Y ≫ nerveMap (preimageCompactOrOpen hp).monotone.functor.op =
      preimageCompactsNerve hp ≫ CompactOrOpen.iK X := by
  rw [← cancel_epi (nerveOpIso (CompactSubsets Y)).hom,
    CompactOrOpen.nerveOpIso_hom_comp_iK_assoc, nerveOpIso_hom_comp_preimageCompactsNerve_assoc,
    CompactOrOpen.nerveOpIso_hom_comp_iK]
  rfl

/-- The preimage of open sets agrees with the preimage in `K(X) ∪ U(X)`. -/
@[reassoc]
theorem iU_comp_preimageCompactOrOpen {p : C(X, Y)} (hp : IsProperMap p) :
    CompactOrOpen.iU Y ≫ nerveMap (preimageCompactOrOpen hp).monotone.functor.op =
      nerveMap (preimageOpens p).monotone.functor.op ≫ CompactOrOpen.iU X := rfl

/-! ### The direct image of a `K`-sheaf -/

/-- **Compact neighbourhoods of `p⁻¹ K`.** Let `p : X ⟶ Y` be a proper map to a locally compact
space and `K` a compact subset of `Y`. Then `F(p⁻¹ K)` is the colimit of `F(L)` over the compact
sets `L` with `p⁻¹ K ⋐ L` if and only if it is the colimit of `F(p⁻¹ K')` over the compact sets `K'`
with `K ⋐ K'`. -/
theorem isColimitDiagram_posetCocone_preimageCompacts_iff [LocallyCompactSpace Y] {p : C(X, Y)}
    (hp : IsProperMap p) {C : SSet.{u}} [C.Quasicategory] (F : nerve (CompactSubsets X)ᵒᵖ ⟶ C)
    (K : CompactSubsets Y) :
    IsColimitDiagram (posetCocone (fun K' : CompactSubsets Y ↦ WayBelow K.1 K'.1) K ≫
        nerveMap (preimageCompacts hp).monotone.functor.op ≫ F) ↔
      IsColimitDiagram (posetCocone
        (fun L : CompactSubsets X ↦ WayBelow (p ⁻¹' K.1) L.1) (preimageCompacts hp K) ≫ F) := by
  refine isColimitDiagram_posetCocone_comp_iff (preimageCompacts hp) F
    (fun K' _ ⟨V, hV, hKV, hVK'⟩ ↦ ⟨p ⁻¹' V, hV.preimage p.continuous, Set.preimage_mono hKV,
      Set.preimage_mono hVK'⟩) fun L _ ⟨U, hU, hKU, hUL⟩ ↦ ⟨?_, .inl ?_⟩
  · obtain ⟨V, hV, hKV, hVU⟩ := exists_isOpen_preimage_subset hp.isClosedMap hU hKU
    obtain ⟨K', hK', hKK', hK'V⟩ := exists_compact_between K.2 hV hKV
    exact ⟨⟨K', hK'⟩, hKK'.trans interior_subset, ⟨interior K', isOpen_interior, hKK',
      interior_subset⟩, (Set.preimage_mono hK'V).trans (hVU.trans hUL)⟩
  · exact fun K₁ ⟨h₁, ⟨V, hV, hKV, hV₁⟩, hL₁⟩ K₂ ⟨_, _, hL₂⟩ ↦ ⟨unionCompact K₁ K₂,
      ⟨h₁.trans (le_unionCompact_left _ _), ⟨V, hV, hKV, hV₁.trans Set.subset_union_left⟩,
        Set.union_subset hL₁ hL₂⟩, le_unionCompact_left _ _, le_unionCompact_right _ _⟩

/-- **The direct image of a `K`-sheaf under a proper map is a `K`-sheaf.** Let `p : X ⟶ Y` be a
proper map of Hausdorff spaces with `Y` locally compact. If `G` is a `K`-sheaf on `X` with values in
a quasicategory, then `K ↦ G(p⁻¹ K)` is a `K`-sheaf on `Y`. -/
theorem KSheafLocality.IsKSheaf.comp_preimageCompactsNerve [T2Space X] [T2Space Y]
    [LocallyCompactSpace Y] {p : C(X, Y)} (hp : IsProperMap p) {C : SSet.{u}} [C.Quasicategory]
    {G : (nerve (CompactSubsets X)).op ⟶ C} (hG : IsKSheaf G) :
    IsKSheaf (preimageCompactsNerve hp ≫ G) := by
  rw [isKSheaf_iff_posetCocone] at hG ⊢
  refine ⟨?_, fun K K' ↦ ?_, fun K ↦ ?_⟩
  · refine (congrArg (fun x ↦ IsFinal C (G.app (op ⦋0⦌) x))
      (preimageCompactsNerve_vertex hp emptyCompact)).mpr ?_
    exact hG.1
  · rw [nerveOpIso_hom_comp_preimageCompactsNerve_assoc, ← Category.assoc,
      posetSquare_comp_nerveMap]
    exact hG.2.1 (preimageCompacts hp K) (preimageCompacts hp K')
  · rw [nerveOpIso_hom_comp_preimageCompactsNerve_assoc]
    exact (isColimitDiagram_posetCocone_preimageCompacts_iff hp _ K).2
      (hG.2.2 (preimageCompacts hp K))

section KSheaves

variable [T2Space X] [T2Space Y] [LocallyCompactSpace Y] {p : C(X, Y)} (hp : IsProperMap p)
  (C : SSet.{u}) [C.Quasicategory]

/-- **The direct image of `K`-sheaves** along a proper map `p : X ⟶ Y`: the functor
`p_* : Shv_K(X; C) ⟶ Shv_K(Y; C)` with `(p_* G)(K) = G(p⁻¹ K)`. -/
def kSheafDirectImage : (kSheaves X C : SSet.{u}) ⟶ (kSheaves Y C : SSet.{u}) :=
  fullSubcategoryPre (preimageCompactsNerve hp) fun G hG ↦
    (CompactOrOpen.mem_kSheaves_vertex _).2
      (((CompactOrOpen.mem_kSheaves_vertex G).1 hG).comp_preimageCompactsNerve hp)

/-- The direct image is precomposition with `K ↦ p⁻¹ K` on underlying presheaves. -/
@[reassoc]
theorem kSheafDirectImage_ι : kSheafDirectImage hp C ≫ (kSheaves Y C).ι =
    (kSheaves X C).ι ≫ (pre (preimageCompactsNerve hp)).app C :=
  fullSubcategoryPre_ι _ _

/-- **Functoriality.** For proper maps `p : X ⟶ Y` and `q : Y ⟶ Z`, the direct image of `K`-sheaves
along `q ∘ p` is the composite of the direct images, as an equality of functors. -/
theorem kSheafDirectImage_comp {Z : Type u} [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z]
    {q : C(Y, Z)} (hq : IsProperMap q) : kSheafDirectImage (p := q.comp p) (hq.comp hp) C =
      kSheafDirectImage hp C ≫ kSheafDirectImage hq C := by
  apply (cancel_mono (kSheaves Z C).ι).1
  have h : preimageCompactsNerve (p := q.comp p) (hq.comp hp) =
      preimageCompactsNerve hq ≫ preimageCompactsNerve hp := rfl
  rw [Category.assoc, kSheafDirectImage_ι, kSheafDirectImage_ι, kSheafDirectImage_ι_assoc, h,
    MonoidalClosed.pre_map, NatTrans.comp_app]

/-- The value of the direct image at `K` is the value at `p⁻¹ K`, as an equality of functors on
`Shv_K(X; C)`. -/
@[reassoc]
theorem kSheafDirectImage_kSheafEvaluation (K : CompactSubsets Y) :
    kSheafDirectImage hp C ≫ kSheafEvaluation C K =
      kSheafEvaluation C (preimageCompacts hp K) := by
  rw [kSheafEvaluation, kSheafEvaluation, ← preimageCompactsNerve_vertex]
  exact fullSubcategoryPre_evalAtVertex _ _ _

variable {C}

/-- The diagram of the direct image of a `K`-sheaf. -/
theorem kSheafDiagram_kSheafDirectImage (G : (kSheaves X C : SSet.{u}) _⦋0⦌) :
    CompactOrOpen.kSheafDiagram ((kSheafDirectImage hp C).app (op ⦋0⦌) G) =
      preimageCompactsNerve hp ≫ CompactOrOpen.kSheafDiagram G :=
  fullSubcategoryPre_vertex _ _ G

end KSheaves

/-! ### Presheaves on compact and open subsets -/

/-- **Neighbourhoods of `p⁻¹ S`.** Let `p : X ⟶ Y` be proper and `S` a compact or open subset of
`Y`. Then `F(p⁻¹ S)` is the colimit of `F(U)` over the open sets `U ⊇ p⁻¹ S` if and only if it is
the colimit of `F(p⁻¹ V)` over the open sets `V ⊇ S`. -/
theorem isColimitDiagram_posetCocone_preimageCompactOrOpen_iff {p : C(X, Y)} (hp : IsProperMap p)
    {C : SSet.{u}} [C.Quasicategory] (F : nerve (CompactOrOpen X)ᵒᵖ ⟶ C) (S : CompactOrOpen Y) :
    IsColimitDiagram (posetCocone (fun V : CompactOrOpen Y ↦ IsOpen V.1) S ≫
        nerveMap (preimageCompactOrOpen hp).monotone.functor.op ≫ F) ↔
      IsColimitDiagram (posetCocone (fun U : CompactOrOpen X ↦ IsOpen U.1)
        (preimageCompactOrOpen hp S) ≫ F) := by
  refine isColimitDiagram_posetCocone_comp_iff (preimageCompactOrOpen hp) F
    (fun V _ hV ↦ hV.preimage p.continuous) fun U hSU hU ↦ ⟨?_, .inl ?_⟩
  · obtain ⟨V, hV, hSV, hVU⟩ := exists_isOpen_preimage_subset hp.isClosedMap hU hSU
    exact ⟨⟨V, .inr hV⟩, hSV, hV, hVU⟩
  · exact fun V₁ ⟨h₁, hV₁, hU₁⟩ V₂ ⟨_, hV₂, hU₂⟩ ↦ ⟨⟨V₁.1 ∪ V₂.1, .inr (IsOpen.union hV₁ hV₂)⟩,
      ⟨Set.Subset.trans h₁ Set.subset_union_left, IsOpen.union hV₁ hV₂,
        Set.union_subset hU₁ hU₂⟩, Set.subset_union_left, Set.subset_union_right⟩

/-- If a presheaf `F` on the compact and open subsets of `X` is a left Kan extension of its
restriction to the open subsets, then so is `S ↦ F(p⁻¹ S)` for every proper map `p`. -/
theorem isPointwiseLeftKan_comp_preimageCompactOrOpen {p : C(X, Y)} (hp : IsProperMap p)
    {C : SSet.{u}} [C.Quasicategory] {F : nerve (CompactOrOpen X)ᵒᵖ ⟶ C}
    (hF : IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen X ↦ IsOpen S.1) F) :
    IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen Y ↦ IsOpen S.1)
      (nerveMap (preimageCompactOrOpen hp).monotone.functor.op ≫ F) := by
  rw [isPointwiseLeftKan_posetObjProp_iff] at hF ⊢
  refine fun S _ ↦ (isColimitDiagram_posetCocone_preimageCompactOrOpen_iff hp F S).2 ?_
  by_cases hS : IsOpen (preimageCompactOrOpen hp S).1
  · exact isColimitDiagram_posetCocone_of_prop F hS
  · exact hF _ hS

section CompactOrOpenSheaves

variable {p : C(X, Y)} (hp : IsProperMap p) (C : SSet.{u}) [C.Quasicategory]

/-- **The direct image on `Shv_KU`** along a proper map `p : X ⟶ Y`: the functor
`p_* : Shv_KU(X; C) ⟶ Shv_KU(Y; C)` with `(p_* F)(S) = F(p⁻¹ S)` for every compact or open
subset `S` of `Y`. -/
def compactOrOpenDirectImage : (CompactOrOpen.compactOrOpenSheaves X C : SSet.{u}) ⟶
    (CompactOrOpen.compactOrOpenSheaves Y C : SSet.{u}) :=
  fullSubcategoryPre (nerveMap (preimageCompactOrOpen hp).monotone.functor.op) fun F hF ↦ by
    rw [CompactOrOpen.mem_compactOrOpenSheaves_iff_isSheaf] at hF ⊢
    rw [iU_comp_preimageCompactOrOpen_assoc]
    exact ⟨isSheaf_comp_preimageOpens p hF.1,
      isPointwiseLeftKan_comp_preimageCompactOrOpen hp hF.2⟩

/-- The direct image on `Shv_KU` is precomposition with `S ↦ p⁻¹ S` on underlying presheaves. -/
@[reassoc]
theorem compactOrOpenDirectImage_ι :
    compactOrOpenDirectImage hp C ≫ (CompactOrOpen.compactOrOpenSheaves Y C).ι =
      (CompactOrOpen.compactOrOpenSheaves X C).ι ≫
        (pre (nerveMap (preimageCompactOrOpen hp).monotone.functor.op)).app C :=
  fullSubcategoryPre_ι _ _

/-- Direct images commute with the restriction to the open subsets. -/
@[reassoc]
theorem compactOrOpenDirectImage_restrictionToSheaves :
    compactOrOpenDirectImage hp C ≫ CompactOrOpen.restrictionToSheaves Y C =
      CompactOrOpen.restrictionToSheaves X C ≫ sheafDirectImage p C := by
  apply (cancel_mono (sheavesOfSpace Y C).ι).1
  rw [Category.assoc, Category.assoc, CompactOrOpen.restrictionToSheaves_ι, sheafDirectImage_ι,
    compactOrOpenDirectImage_ι_assoc, CompactOrOpen.restrictionToSheaves_ι_assoc,
    ← NatTrans.comp_app, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
    ← MonoidalClosed.pre_map, iU_comp_preimageCompactOrOpen]

variable [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y] [Small.{v} X]
  [Small.{v} Y] (hC : HasLeftExactFilteredColimits.{u, v} C)

/-- Direct images commute with the restriction to the compact subsets. -/
@[reassoc]
theorem compactOrOpenDirectImage_restrictionToKSheaves :
    compactOrOpenDirectImage hp C ≫ CompactOrOpen.restrictionToKSheaves Y C hC =
      CompactOrOpen.restrictionToKSheaves X C hC ≫ kSheafDirectImage hp C := by
  apply (cancel_mono (kSheaves Y C).ι).1
  rw [Category.assoc, Category.assoc, CompactOrOpen.restrictionToKSheaves_ι, kSheafDirectImage_ι,
    compactOrOpenDirectImage_ι_assoc, CompactOrOpen.restrictionToKSheaves_ι_assoc,
    ← NatTrans.comp_app, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
    ← MonoidalClosed.pre_map, iK_comp_preimageCompactOrOpen]

/-- **The two direct images correspond to each other.** The functors `F ↦ (p_* F)_K` and
`F ↦ p_* (F_K)` are homotopic. Small limits in `C` are not assumed. If they exist, then the functors
`F ↦ F_K` are the equivalences of
[HTT Corollary 7.3.4.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=791). -/
theorem areHomotopic_sheafDirectImage_sheavesToKSheaves :
    AreHomotopic (sheafDirectImage p C ≫ CompactOrOpen.sheavesToKSheaves Y C hC)
      (CompactOrOpen.sheavesToKSheaves X C hC ≫ kSheafDirectImage hp C) := by
  have h : AreHomotopic (sheafDirectImage p C ≫ CompactOrOpen.sheafExtension Y C hC)
      (CompactOrOpen.sheafExtension X C hC ≫ compactOrOpenDirectImage hp C) :=
    areHomotopic_of_comp_trivialKanFibration
      (CompactOrOpen.trivialKanFibrations_restrictionToSheaves Y C hC) (by
        rw [Category.assoc, Category.assoc, CompactOrOpen.sheafExtension_restrictionToSheaves,
          compactOrOpenDirectImage_restrictionToSheaves,
          CompactOrOpen.sheafExtension_restrictionToSheaves_assoc, Category.comp_id])
  have h' := h.comp_right (CompactOrOpen.restrictionToKSheaves Y C hC)
  rwa [Category.assoc, Category.assoc, compactOrOpenDirectImage_restrictionToKSheaves,
    ← Category.assoc (CompactOrOpen.sheafExtension X C hC)] at h'

/-- The version of `areHomotopic_sheafDirectImage_sheavesToKSheaves` for the equivalences
`G ↦ G_U` from `K`-sheaves to sheaves. -/
theorem areHomotopic_kSheafDirectImage_kSheavesToSheaves
    (hLim : AdmitsSmallLimits.{u, v} C) :
    AreHomotopic (kSheafDirectImage hp C ≫ CompactOrOpen.kSheavesToSheaves Y C hC hLim)
      (CompactOrOpen.kSheavesToSheaves X C hC hLim ≫ sheafDirectImage p C) := by
  have h : AreHomotopic (kSheafDirectImage hp C ≫ CompactOrOpen.kSheafExtension Y C hC hLim)
      (CompactOrOpen.kSheafExtension X C hC hLim ≫ compactOrOpenDirectImage hp C) :=
    areHomotopic_of_comp_trivialKanFibration
      (CompactOrOpen.trivialKanFibrations_restrictionToKSheaves Y C hC hLim) (by
        rw [Category.assoc, Category.assoc, CompactOrOpen.kSheafExtension_restrictionToKSheaves,
          compactOrOpenDirectImage_restrictionToKSheaves,
          CompactOrOpen.kSheafExtension_restrictionToKSheaves_assoc, Category.comp_id])
  have h' := h.comp_right (CompactOrOpen.restrictionToSheaves Y C)
  rwa [Category.assoc, Category.assoc, compactOrOpenDirectImage_restrictionToSheaves,
    ← Category.assoc (CompactOrOpen.kSheafExtension X C hC hLim)] at h'

/-- **The formula `(p_* F)_K(K) ≃ F_K(p⁻¹ K)`**, natural in the sheaf `F` on `X`, for a proper map
`p : X ⟶ Y` and a compact subset `K` of `Y`. -/
theorem areHomotopic_sheafDirectImage_kSheafEvaluation (K : CompactSubsets Y) :
    AreHomotopic
      (sheafDirectImage p C ≫ CompactOrOpen.sheavesToKSheaves Y C hC ≫ kSheafEvaluation C K)
      (CompactOrOpen.sheavesToKSheaves X C hC ≫ kSheafEvaluation C (preimageCompacts hp K)) := by
  have h := (areHomotopic_sheafDirectImage_sheavesToKSheaves hp C hC).comp_right
    (kSheafEvaluation C K)
  rwa [Category.assoc, Category.assoc, kSheafDirectImage_kSheafEvaluation] at h

variable {C}

omit [T2Space Y] [LocallyCompactSpace Y] [Small.{v} Y] in
/-- **The colimit of `F(p⁻¹ V)` over the open sets `V ⊇ K`.** Let `F` be a sheaf on `X`, let
`p : X ⟶ Y` be proper and `K` a compact subset of `Y`. There is a colimit diagram whose base is the
restriction of `p_* F` to the open neighbourhoods `V` of `K`, and whose cone point is `F_K(p⁻¹ K)`,
the colimit of `F(U)` over all open neighbourhoods `U` of `p⁻¹ K`. -/
theorem exists_isColimitDiagram_sheafDirectImage (F : (sheavesOfSpace X C : SSet.{u}) _⦋0⦌)
    (K : CompactSubsets Y) :
    ∃ q : simplicialRightCone (nerve (posetSub fun V : Opens Y ↦ K.1 ⊆ V)ᵒᵖ) ⟶ C,
      simplicialRightConeDiagram.app _ ≫ q =
        nerveMap (posetSubIncl _) ≫ sheafDiagram ((sheafDirectImage p C).app (op ⦋0⦌) F) ∧
      IsColimitDiagram q ∧
      colimitConeApex q = (CompactOrOpen.kSheafDiagram
        ((CompactOrOpen.sheavesToKSheaves X C hC).app (op ⦋0⦌) F)).app (op ⦋0⦌)
          (compactVertex (preimageCompacts hp K)) := by
  obtain ⟨q, hq, hcolim, hapex⟩ := CompactOrOpen.exists_isColimitDiagram_sheavesToKSheaves hC F
    (preimageCompacts hp K)
  obtain ⟨r, hr, hr', hr''⟩ :=
    exists_isColimitDiagram_preimageNeighborhoods hp.isClosedMap K.1 (sheafDiagram F) hq hcolim
  exact ⟨r, by rw [hr, sheafDiagram_sheafDirectImage], hr', hr''.trans hapex⟩

end CompactOrOpenSheaves

/-! ### Filtered colimits -/

/-- If `p : X ⟶ Y` is proper, `X` is Hausdorff and `Y` is locally compact, then `X` is locally
compact: the preimage of a compact neighbourhood of `p x` is a compact neighbourhood of `x`. -/
theorem locallyCompactSpace_of_isProperMap [T2Space X] [LocallyCompactSpace Y] {p : X → Y}
    (hp : IsProperMap p) : LocallyCompactSpace X := by
  have : WeaklyLocallyCompactSpace X := ⟨fun x ↦ by
    obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds (p x)
    exact ⟨p ⁻¹' K, hp.isCompact_preimage hK, hp.continuous.continuousAt hx⟩⟩
  infer_instance

section FilteredColimits

variable {C D : SSet.{u}} [C.Quasicategory]

/-- Let `C` have left exact small filtered colimits. A functor `G` to `K`-sheaves with values in `C`
preserves small filtered colimits if and only if its values `d ↦ G(d)(K)` do, for every compact
subset `K`. -/
theorem isSmallKappaContinuous_comp_kSheafEvaluation_iff [T2Space X]
    (hC : HasLeftExactFilteredColimits.{u, v} C) (G : D ⟶ (kSheaves X C : SSet.{u})) :
    IsSmallKappaContinuous.{u, w, v} G Cardinal.aleph0 ↔
      ∀ K : CompactSubsets X,
        IsSmallKappaContinuous.{u, w, v} (G ≫ kSheafEvaluation C K) Cardinal.aleph0 := by
  have hev := isSmallKappaContinuous_kSheafEvaluation.{u, v, w} (X := X) hC
  have hassoc {J : SSet.{u}} (q : simplicialRightCone J ⟶ D) (K : CompactSubsets X) :
      IsColimitDiagram ((q ≫ G) ≫ kSheafEvaluation C K) ↔
        IsColimitDiagram (q ≫ G ≫ kSheafEvaluation C K) :=
    Iff.of_eq (congrArg (fun f : simplicialRightCone J ⟶ C ↦ IsColimitDiagram f)
      (Category.assoc _ _ _))
  refine ⟨fun h K ↦ ⟨h.domain, inferInstance, fun hJ q hq ↦
      (hassoc q K).1 ((hev K).preserves_colimit hJ _ (h.preserves_colimit hJ q hq))⟩,
    fun h ↦ ⟨(h emptyCompact).domain, (hev emptyCompact).domain.quasicategory,
      fun {J} _ hJ q hq ↦ ?_⟩⟩
  obtain ⟨L⟩ := hC J (isKappaFiltered_aleph0_iff.2 (isKappaFiltered_aleph0_iff.1 hJ))
  exact (L.isColimitDiagram_kSheaves_iff _).2 fun K ↦
    (hassoc q K).2 ((h K).preserves_colimit hJ q hq)

variable [T2Space X] [T2Space Y] [LocallyCompactSpace Y] {p : C(X, Y)} (hp : IsProperMap p)

/-- The direct image of `K`-sheaves along a proper map preserves small filtered colimits. -/
theorem isSmallKappaContinuous_kSheafDirectImage (hC : HasLeftExactFilteredColimits.{u, v} C) :
    IsSmallKappaContinuous.{u, w, v} (kSheafDirectImage hp C) Cardinal.aleph0 := by
  refine (isSmallKappaContinuous_comp_kSheafEvaluation_iff hC _).2 fun K ↦ ?_
  rw [kSheafDirectImage_kSheafEvaluation]
  exact isSmallKappaContinuous_kSheafEvaluation hC _

include hp in
/-- **Direct images under proper maps commute with filtered colimits.** Let `p : X ⟶ Y` be a proper
map of Hausdorff spaces with `Y` locally compact, and let `C` be a quasicategory with small limits
and left exact small filtered colimits. Then `p_* : Shv(X; C) ⟶ Shv(Y; C)` preserves small filtered
colimits. If `Y` is a point, this is HTT Corollary 7.3.4.12. -/
theorem isSmallKappaContinuous_sheafDirectImage [Small.{v} X] [Small.{v} Y]
    (hC : HasLeftExactFilteredColimits.{u, v} C) (hLim : AdmitsSmallLimits.{u, v} C) :
    IsSmallKappaContinuous.{u, w, v} (sheafDirectImage p C) Cardinal.aleph0 := by
  have := locallyCompactSpace_of_isProperMap hp
  have hq (A : SSet.{u}) : ((ihom A).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  have := hq (nerve (Opens X)ᵒᵖ)
  have := hq (nerve (Opens Y)ᵒᵖ)
  have := hq (nerve (CompactOrOpen X)ᵒᵖ)
  have := hq (nerve (CompactOrOpen Y)ᵒᵖ)
  have hK := isSmallKappaContinuous_kSheafDirectImage.{u, v, w} hp hC
  have := hK.domain.quasicategory
  have := hK.codomain
  rw [← isSmallKappaContinuous_comp_iff_of_trivialKanFibrations
      (CompactOrOpen.trivialKanFibrations_restrictionToSheaves X C hC),
    ← compactOrOpenDirectImage_restrictionToSheaves hp,
    isSmallKappaContinuous_comp_trivialKanFibrations_iff
      (CompactOrOpen.trivialKanFibrations_restrictionToSheaves Y C hC),
    ← isSmallKappaContinuous_comp_trivialKanFibrations_iff
      (CompactOrOpen.trivialKanFibrations_restrictionToKSheaves Y C hC hLim),
    compactOrOpenDirectImage_restrictionToKSheaves,
    isSmallKappaContinuous_comp_iff_of_trivialKanFibrations
      (CompactOrOpen.trivialKanFibrations_restrictionToKSheaves X C hC hLim)]
  exact hK

end FilteredColimits

/-! ### Sheaves of spaces -/

/-- The map `ULift X ⟶ ULift Y` given by a continuous map. -/
@[expose] def uliftContinuousMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X, Y)) : C(ULift.{w} X, ULift.{w} Y) :=
  ⟨ULift.map p, continuous_uliftMap p p.continuous⟩

theorem isProperMap_uliftContinuousMap {p : C(X, Y)} (hp : IsProperMap p) :
    IsProperMap (uliftContinuousMap.{u, w} p) :=
  Homeomorph.ulift.symm.isProperMap.comp (hp.comp Homeomorph.ulift.isProperMap)

/-- **Direct images of sheaves of spaces.** Let `p : X ⟶ Y` be a proper map of Hausdorff spaces with
`Y` locally compact. Then `p_* : Shv(X) ⟶ Shv(Y)` preserves small filtered colimits. As elsewhere in
the Book, `Shv(X)` is formed on the copy of `X` in the next universe. -/
theorem isSmallKappaContinuous_sheafDirectImage_spaces [T2Space X] [T2Space Y]
    [LocallyCompactSpace Y] {p : C(X, Y)} (hp : IsProperMap p) :
    IsSmallKappaContinuous.{u + 1, w, u}
      (sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}) Cardinal.aleph0 :=
  isSmallKappaContinuous_sheafDirectImage (isProperMap_uliftContinuousMap hp)
    hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces

end

end HigherToposTheory

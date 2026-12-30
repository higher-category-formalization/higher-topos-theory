module

public import HigherToposTheory.Chapter7.KSheafRestriction
public import Mathlib.Topology.LocalAtTarget

import all HigherToposTheory.Chapter7.SheafKSheafEquivalence

/-!
# Proper base change along closed embeddings

Let `p : X ⟶ Y` be a proper map and `i : Z ⟶ Y` a closed embedding of locally compact Hausdorff
spaces, with fibre product `W`:
```
  W --i'--> X
  |p'       |p
  Z --i-->  Y
```
We show that the canonical map `i^* p_* ⟶ p'_* i'^*` of functors `Shv(X; C) ⟶ Shv(Z; C)` is an
equivalence. This is the case of closed embeddings of the nonabelian proper base change theorem,
[HTT Corollary 7.3.1.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=774). It is printed for
sheaves of spaces, and
[HTT Remark 7.3.1.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=774) discusses sheaves of
complexes of abelian groups. Here `C` is any quasicategory with small limits and left exact small
filtered colimits.

The proof does not use sheafification or the theory of ∞-topoi. By the equivalences between sheaves
and `K`-sheaves ([HTT Corollary 7.3.4.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=791))
the theorem follows from the one for `K`-sheaves in `KSheafRestriction`. There both functors are
given by the values `G(p⁻¹(K))` for the compact subsets `K` of `Z`.

## Comparison with the printed statement

- In print `Z ⟶ Y` is an arbitrary continuous map of locally compact Hausdorff spaces. For maps
  which are not injective, `K ↦ G(i(K))` is not a `K`-sheaf in general, and the inverse image needs
  sheafification.
- The fibre product may be replaced by any locally compact Hausdorff space `W` with a proper map to
  `Z` and a closed embedding into `X`, such that the square commutes and `W` maps onto the fibre
  product. The map from `W` to the fibre product is then a homeomorphism.
- Left adjointable squares are those of HTT Definition 7.3.1.2, `IsLeftAdjointableSquare`: the
  square of homotopy categories has left adjoints in the direction of `i_*` and `i'_*`, and the
  canonical transformation between their composites with `p_*` and `p'_*` is an isomorphism. By
  `isLeftAdjointable_iff_isIso_pushPullTransform` this does not depend on the choice of the left
  adjoints.

## Main definitions and results

- `sheafInverseImage`: the functor `i^* : Shv(Y; C) ⟶ Shv(Z; C)`, for `i` continuous and injective.
  `sheafInverseImage_isLeftAdjoint`: it is left adjoint to `i_*` if `i` is a closed embedding.
- `isLeftAdjointableSquare_sheafDirectImage`: proper base change along closed embeddings, with
  `isLeftAdjointableSquare_sheafDirectImage_restrictPreimage` for closed subsets and
  `isLeftAdjointableSquare_sheafDirectImage_spaces` for sheaves of spaces.
- `areHomotopic_sheafDirectImage_stalk` and `exists_isColimitDiagram_sheafDirectImage_stalk`: the
  stalk of `p_* F` at `y` is the object of global sections of `F` on the fibre of `p` over `y`.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace Topology
open HigherToposTheory.CompactOrOpen (sheavesToKSheaves kSheavesToSheaves kSheafDiagram)
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.KSheafLocality
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- The ∞-category of sheaves on a space. -/
instance quasicategory_sheavesOfSpace (X : Type u) [TopologicalSpace X] (C : SSet.{u})
    [C.Quasicategory] : (sheavesOfSpace X C : SSet.{u}).Quasicategory :=
  have : ((ihom (nerve (Opens X)ᵒᵖ)).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  inferInstance

/-- Let `U` be a compact open subset of `X`. A `K`-sheaf and the corresponding sheaf have the same
value at `U`, as an equality of functors on `Shv_K(X; C)`. -/
@[reassoc]
theorem CompactOrOpen.kSheavesToSheaves_sheafEvaluation {X : Type u} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [Small.{v} X] {C : SSet.{u}} [C.Quasicategory]
    (hC : HasLeftExactFilteredColimits.{u, v} C) (hLim : AdmitsSmallLimits.{u, v} C) (U : Opens X)
    (hU : IsCompact (U : Set X)) :
    kSheavesToSheaves X C hC hLim ≫ sheafEvaluation C U = kSheafEvaluation C ⟨U, hU⟩ := by
  have h : restrictionToSheaves X C ≫ sheafEvaluation C U =
      restrictionToKSheaves X C hC ≫ kSheafEvaluation C ⟨U, hU⟩ := by
    rw [sheafEvaluation, kSheafEvaluation, restrictionToSheaves_ι_assoc,
      restrictionToKSheaves_ι_assoc, restriction_evalAtVertex]
  rw [show kSheavesToSheaves X C hC hLim =
    kSheafExtension X C hC hLim ≫ restrictionToSheaves X C from rfl, Category.assoc, h,
    kSheafExtension_restrictionToKSheaves_assoc]

section Restriction

variable {Z Y : Type u} [TopologicalSpace Z] [TopologicalSpace Y] [T2Space Z] [T2Space Y]
  [LocallyCompactSpace Z] [LocallyCompactSpace Y] [Small.{v} Z] [Small.{v} Y] {i : C(Z, Y)}
  {C : SSet.{u}} [C.Quasicategory] (hC : HasLeftExactFilteredColimits.{u, v} C)
  (hLim : AdmitsSmallLimits.{u, v} C)

/-- **The restriction of sheaves** along a continuous injective map `i : Z ⟶ Y` of locally compact
Hausdorff spaces: the functor `i^* : Shv(Y; C) ⟶ Shv(Z; C)` which corresponds to the restriction of
`K`-sheaves. The value of `i^* F` at an open set `U` is the limit over the compact subsets `K` of
`U` of the values `F_K(i(K))`, where `F_K(L)` is the colimit of `F(V)` over all open `V ⊇ L`. -/
def sheafInverseImage (hi : Function.Injective i) :
    (sheavesOfSpace Y C : SSet.{u}) ⟶ (sheavesOfSpace Z C : SSet.{u}) :=
  sheavesToKSheaves Y C hC ≫ kSheafRestriction hi C ≫ kSheavesToSheaves Z C hC hLim

private theorem sheafInverseImage_eq (hi : Function.Injective i) :
    sheafInverseImage hC hLim hi =
      sheavesToKSheaves Y C hC ≫ kSheafRestriction hi C ≫ kSheavesToSheaves Z C hC hLim := rfl

/-- Under the equivalences `F ↦ F_K`, the restriction of sheaves corresponds to the restriction of
`K`-sheaves. -/
theorem areHomotopic_sheafInverseImage_sheavesToKSheaves (hi : Function.Injective i) :
    AreHomotopic (sheafInverseImage hC hLim hi ≫ sheavesToKSheaves Z C hC)
      (sheavesToKSheaves Y C hC ≫ kSheafRestriction hi C) := by
  have h := (CompactOrOpen.areHomotopic_kSheavesToSheaves_comp Z C hC hLim).comp_left
    (sheavesToKSheaves Y C hC ≫ kSheafRestriction hi C)
  simpa only [sheafInverseImage_eq, Category.assoc, Category.comp_id] using h

/-- Let `U` be a compact open subset of `Z`. Then the value of `i^* F` at `U` is `F_K(i(U))`, as an
equality of functors on `Shv(Y; C)`. -/
theorem sheafInverseImage_sheafEvaluation (hi : Function.Injective i) (U : Opens Z)
    (hU : IsCompact (U : Set Z)) : sheafInverseImage hC hLim hi ≫ sheafEvaluation C U =
      sheavesToKSheaves Y C hC ≫ kSheafEvaluation C (imageCompacts i ⟨U, hU⟩) := by
  rw [sheafInverseImage_eq, Category.assoc, Category.assoc,
    CompactOrOpen.kSheavesToSheaves_sheafEvaluation hC hLim U hU,
    kSheafRestriction_kSheafEvaluation]

variable (hi : IsClosedEmbedding i)

/-- **Restriction of sheaves is left adjoint to the direct image.** For a closed embedding
`i : Z ⟶ Y` of locally compact Hausdorff spaces, `i^* : Shv(Y; C) ⟶ Shv(Z; C)` is left adjoint to
the direct image `i_*`, given by `(i_* F)(V) = F(i⁻¹ V)`. -/
theorem sheafInverseImage_isLeftAdjoint :
    IsQuasicategoryLeftAdjoint (sheafInverseImage hC hLim hi.injective) (sheafDirectImage i C) :=
  (kSheafRestriction_isLeftAdjoint hi C).of_categoricalEquivalences
    (CompactOrOpen.categoricalEquivalences_sheavesToKSheaves Y C hC hLim)
    (CompactOrOpen.categoricalEquivalences_sheavesToKSheaves Z C hC hLim)
    (areHomotopic_sheafInverseImage_sheavesToKSheaves hC hLim hi.injective)
    (areHomotopic_sheafDirectImage_sheavesToKSheaves hi.isProperMap C hC)

/-- For a closed embedding `i`, the functor `i^* i_*` on sheaves is homotopic to the identity. -/
theorem areHomotopic_sheafDirectImage_sheafInverseImage :
    AreHomotopic (sheafDirectImage i C ≫ sheafInverseImage hC hLim hi.injective) (𝟙 _) := by
  have h := (areHomotopic_sheafDirectImage_sheavesToKSheaves hi.isProperMap C hC).comp_right
    (kSheafRestriction hi.injective C ≫ kSheavesToSheaves Z C hC hLim)
  rw [Category.assoc, Category.assoc, kSheafDirectImage_kSheafRestriction_assoc hi] at h
  exact h.trans (CompactOrOpen.areHomotopic_sheavesToKSheaves_comp Z C hC hLim)

end Restriction

/-! ### Base change -/

section BaseChange

variable {X Y Z W : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W] {p : C(X, Y)} {i : C(Z, Y)} {p' : C(W, Z)} {i' : C(W, X)}

/-- Direct images of sheaves along a commutative square of continuous maps. -/
theorem sheafDirectImage_square (C : SSet.{u}) [C.Quasicategory]
    (h : ∀ w, p (i' w) = i (p' w)) : sheafDirectImage i' C ≫ sheafDirectImage p C =
      sheafDirectImage p' C ≫ sheafDirectImage i C := by
  rw [← sheafDirectImage_comp, ← sheafDirectImage_comp,
    show p.comp i' = i.comp p' from ContinuousMap.ext h]

variable [T2Space X] [T2Space Y] [T2Space Z] [T2Space W] [LocallyCompactSpace X]
  [LocallyCompactSpace Y] [LocallyCompactSpace Z] [LocallyCompactSpace W] [Small.{v} X]
  [Small.{v} Y] [Small.{v} Z] [Small.{v} W] {C : SSet.{u}} [C.Quasicategory]
  (hC : HasLeftExactFilteredColimits.{u, v} C) (hLim : AdmitsSmallLimits.{u, v} C)

/-- **Base change on sheaves, for injective maps.** Let
```
  W --i'--> X
  |p'       |p
  Z --i-->  Y
```
be a commutative square of locally compact Hausdorff spaces such that `W` maps onto the fibre
product, with `p` and `p'` proper and with `i` and `i'` injective. Then the functors `i^* p_*` and
`p'_* i'^*` from `Shv(X; C)` to `Shv(Z; C)` are homotopic. -/
theorem areHomotopic_sheafDirectImage_sheafInverseImage_baseChange (hp : IsProperMap p)
    (hp' : IsProperMap p') (hi : Function.Injective i) (hi' : Function.Injective i')
    (h : ∀ w, p (i' w) = i (p' w)) (hW : ∀ x z, p x = i z → ∃ w, i' w = x ∧ p' w = z) :
    AreHomotopic (sheafDirectImage p C ≫ sheafInverseImage hC hLim hi)
      (sheafInverseImage hC hLim hi' ≫ sheafDirectImage p' C) := by
  have h₁ := (areHomotopic_sheafDirectImage_sheavesToKSheaves hp C hC).comp_right
    (kSheafRestriction hi C ≫ kSheavesToSheaves Z C hC hLim)
  have h₂ := (areHomotopic_kSheafDirectImage_kSheavesToSheaves hp' C hC hLim).comp_left
    (sheavesToKSheaves X C hC ≫ kSheafRestriction hi' C)
  rw [Category.assoc, Category.assoc, ← Category.assoc (kSheafDirectImage hp C),
    kSheafDirectImage_kSheafRestriction_baseChange C hp hp' hi hi' h hW] at h₁
  simpa only [sheafInverseImage_eq, Category.assoc] using
    h₁.trans (by simpa only [Category.assoc] using h₂)

include hC hLim in
/-- **Proper base change along a closed embedding**
([HTT Corollary 7.3.1.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=774) for closed
embeddings, with more general coefficients than spaces). Let
```
  W --i'--> X
  |p'       |p
  Z --i-->  Y
```
be a commutative square of locally compact Hausdorff spaces such that `W` maps onto the fibre
product, with `p` and `p'` proper and with closed embeddings `i` and `i'`. Then the square of direct
images
```
  Shv(W; C) --i'_*--> Shv(X; C)
     |p'_*               |p_*
  Shv(Z; C) --i_*-->  Shv(Y; C)
```
is left adjointable: the canonical map `i^* p_* ⟶ p'_* i'^*`, the mate of `p_* i'_* = i_* p'_*`, is
an equivalence.

The conditions on `Z`, `W` and `p'` are redundant, see
`isLeftAdjointableSquare_sheafDirectImage_locallyClosed`, which also treats locally closed
embeddings. -/
theorem isLeftAdjointableSquare_sheafDirectImage (hp : IsProperMap p) (hp' : IsProperMap p')
    (hi : IsClosedEmbedding i) (hi' : IsClosedEmbedding i') (h : ∀ w, p (i' w) = i (p' w))
    (hW : ∀ x z, p x = i z → ∃ w, i' w = x ∧ p' w = z) :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square C h)) :=
  isLeftAdjointableSquare_of_areHomotopic (sheafInverseImage_isLeftAdjoint hC hLim hi)
    (sheafInverseImage_isLeftAdjoint hC hLim hi')
    (areHomotopic_sheafDirectImage_sheafInverseImage hC hLim hi)
    (areHomotopic_sheafDirectImage_sheafInverseImage hC hLim hi')
    (areHomotopic_sheafDirectImage_sheafInverseImage_baseChange hC hLim hp hp' hi.injective
      hi'.injective h hW) _

include hC hLim in
omit [T2Space Z] [T2Space W] [LocallyCompactSpace Z] [LocallyCompactSpace W] [Small.{v} Z]
  [Small.{v} W] in
/-- **Proper base change to a closed subset.** Let `p : X ⟶ Y` be a proper map of locally compact
Hausdorff spaces and `T` a closed subset of `Y`. Then base change along the inclusion of `T` holds
for `p` and its restriction `p⁻¹(T) ⟶ T`. -/
theorem isLeftAdjointableSquare_sheafDirectImage_restrictPreimage (hp : IsProperMap p) {T : Set Y}
    (hT : IsClosed T) :
    IsLeftAdjointableSquare (strictSquareIso
      (sheafDirectImage_square (p := p) (i := ⟨((↑) : T → Y), continuous_subtype_val⟩)
        (p' := p.restrictPreimage T) (i' := ⟨((↑) : p ⁻¹' T → X), continuous_subtype_val⟩) C
        fun _ ↦ rfl)) :=
  have hT' := (hT.preimage p.continuous).isClosedEmbedding_subtypeVal
  have := hT.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have := hT'.locallyCompactSpace
  isLeftAdjointableSquare_sheafDirectImage (i := ⟨((↑) : T → Y), continuous_subtype_val⟩)
    (p' := p.restrictPreimage T) (i' := ⟨((↑) : p ⁻¹' T → X), continuous_subtype_val⟩) hC hLim hp
    (IsProperMap.restrictPreimage hp T) hT.isClosedEmbedding_subtypeVal hT' (fun _ ↦ rfl)
    fun x z h ↦ ⟨⟨x, show p x ∈ T from (show p x = z from h) ▸ z.2⟩, rfl, Subtype.ext h⟩

end BaseChange

/-- **Proper base change along a closed embedding, for sheaves of spaces.** As elsewhere in the
Book, `Shv(X)` is formed on the copy of `X` in the next universe. The conditions on
`Z`, `W` and `p'` are redundant, see
`isLeftAdjointableSquare_sheafDirectImage_locallyClosed_spaces`. -/
theorem isLeftAdjointableSquare_sheafDirectImage_spaces {X Y Z W : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W] [T2Space X] [T2Space Y]
    [T2Space Z] [T2Space W] [LocallyCompactSpace X] [LocallyCompactSpace Y] [LocallyCompactSpace Z]
    [LocallyCompactSpace W] {p : C(X, Y)} {i : C(Z, Y)} {p' : C(W, Z)} {i' : C(W, X)}
    (hp : IsProperMap p) (hp' : IsProperMap p') (hi : IsClosedEmbedding i)
    (hi' : IsClosedEmbedding i') (h : ∀ w, p (i' w) = i (p' w))
    (hW : ∀ x z, p x = i z → ∃ w, i' w = x ∧ p' w = z) :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{u, u + 1} p) (i := uliftContinuousMap.{u, u + 1} i)
      (p' := uliftContinuousMap.{u, u + 1} p') (i' := uliftContinuousMap.{u, u + 1} i')
      spaces.{u} fun w ↦ congrArg ULift.up (h w.down))) :=
  isLeftAdjointableSquare_sheafDirectImage hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces (isProperMap_uliftContinuousMap hp)
    (isProperMap_uliftContinuousMap hp') hi.uliftMap hi'.uliftMap
    (fun w ↦ congrArg ULift.up (h w.down)) fun x z hx ↦
      (hW x.down z.down (congrArg ULift.down hx)).elim fun w hw ↦
        ⟨⟨w⟩, congrArg ULift.up hw.1, congrArg ULift.up hw.2⟩

/-! ### Fibres -/

section Fiber

variable {X Y W : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
  [T2Space X] [T2Space Y] [T2Space W] [LocallyCompactSpace X] [LocallyCompactSpace Y]
  [CompactSpace W] [Small.{v} X] [Small.{v} Y] [Small.{v} W] {p : C(X, Y)} (hp : IsProperMap p)
  {j : C(W, X)} (hj : Function.Injective j) {y : Y} (hW : Set.range j = p ⁻¹' {y})
  {C : SSet.{u}} [C.Quasicategory] (hC : HasLeftExactFilteredColimits.{u, v} C)
  (hLim : AdmitsSmallLimits.{u, v} C)

/-- A point as a compact subset. -/
abbrev pointCompact (y : Y) : CompactSubsets Y := ⟨{y}, isCompact_singleton⟩

/-- The global sections of the restriction to a compact subspace `W` of `X` are the value `F_K(W)`,
as an equality of functors on `Shv(X; C)`. -/
theorem sheafInverseImage_sheafGlobalSections :
    sheafInverseImage hC hLim hj ≫ sheafGlobalSections W C =
      sheavesToKSheaves X C hC ≫
        kSheafEvaluation C (imageCompacts j ⟨Set.univ, isCompact_univ⟩) :=
  sheafInverseImage_sheafEvaluation hC hLim hj ⊤ isCompact_univ

include hp hW in
/-- **The stalk of a proper direct image.** Let `p : X ⟶ Y` be a proper map of locally compact
Hausdorff spaces and `y` a point of `Y`. Let `j` be the inclusion of the fibre `W` of `p` over `y`.
Then the stalk of `p_* F` at `y` is the object `Γ(W, j^* F)` of global sections on the fibre,
naturally in the sheaf `F` on `X`. The stalk is the value at the point `y` of the `K`-sheaf
corresponding to `p_* F`. -/
theorem areHomotopic_sheafDirectImage_stalk :
    AreHomotopic
      (sheafDirectImage p C ≫ sheavesToKSheaves Y C hC ≫ kSheafEvaluation C (pointCompact y))
      (sheafInverseImage hC hLim hj ≫ sheafGlobalSections W C) := by
  rw [sheafInverseImage_sheafGlobalSections hj hC hLim, show imageCompacts j
    ⟨Set.univ, isCompact_univ⟩ = preimageCompacts hp (pointCompact y) from
      Subtype.ext (Set.image_univ.trans hW)]
  exact areHomotopic_sheafDirectImage_kSheafEvaluation hp C hC _

omit [T2Space Y] [LocallyCompactSpace Y] [Small.{v} Y] in
include hW in
/-- **The stalk of a proper direct image**, on objects. Let `F` be a sheaf on `X`. There is a
colimit diagram whose base is given by the values `F(p⁻¹ V)` for all open neighbourhoods `V` of
`y`, and whose cone point is the object `Γ(W, j^* F)` of global sections on the fibre `W` of `p`
over `y`. -/
theorem exists_isColimitDiagram_sheafDirectImage_stalk (hp : IsProperMap p)
    (F : (sheavesOfSpace X C : SSet.{u}) _⦋0⦌) :
    ∃ q : simplicialRightCone (nerve (posetSub fun V : Opens Y ↦ {y} ⊆ (V : Set Y))ᵒᵖ) ⟶ C,
      simplicialRightConeDiagram.app _ ≫ q =
        nerveMap (posetSubIncl _) ≫ sheafDiagram ((sheafDirectImage p C).app (op ⦋0⦌) F) ∧
      IsColimitDiagram q ∧
      colimitConeApex q = sheafValue ((sheafInverseImage hC hLim hj).app (op ⦋0⦌) F) ⊤ := by
  obtain ⟨q, hq, hcolim, hapex⟩ := exists_isColimitDiagram_sheafDirectImage hp hC F (pointCompact y)
  have hK : preimageCompacts hp (pointCompact y) = imageCompacts j ⟨Set.univ, isCompact_univ⟩ :=
    Subtype.ext (hW.symm.trans Set.image_univ.symm)
  have h₁ := kSheafEvaluation_app_vertex ((sheavesToKSheaves X C hC).app (op ⦋0⦌) F)
    (imageCompacts j ⟨Set.univ, isCompact_univ⟩)
  have h₂ := ConcreteCategory.congr_hom
    (congr_app (sheafInverseImage_sheafGlobalSections hj hC hLim) (op ⦋0⦌)) F
  have h₃ := sheafGlobalSections_app_vertex ((sheafInverseImage hC hLim hj).app (op ⦋0⦌) F)
  rw [hK] at hapex
  exact ⟨q, hq, hcolim, hapex.trans (h₁.symm.trans (h₂.symm.trans h₃))⟩

end Fiber

end

end HigherToposTheory

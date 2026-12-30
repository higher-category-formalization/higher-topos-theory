module

public import HigherToposTheory.Chapter6.ArrowSquares
public import HigherToposTheory.Chapter6.SliceProducts
public import HigherToposTheory.Chapter6.SpacesZeroTruncation
public import HigherToposTheory.Chapter6.SphereHomotopyGroupsZero
public import HigherToposTheory.Chapter7.InfinityToposPoints
public import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity

import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import all HigherToposTheory.Chapter6.CechMonomorphism
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.SphereHomotopyGroupsDiagonal
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# The homotopy group `π₀` of an object

Let `x` be an object of an ∞-topos `X` and let `τ : x ⟶ T` be a `0`-truncation. We show that the
homotopy group `π₀(x)` of
[HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676) is the
projection `x × T ⟶ x`, as an object of the slice over `x`, with the base point whose second
component is `τ`. This is the case of objects in the first part of
[HTT Remark 6.5.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=677);
`HigherToposTheory.Chapter6.SphereHomotopyGroupsZero` treats objects of slices.

For a Kan complex `X` in the ∞-topos of spaces, `T` is the discrete space on the path components
(`HigherToposTheory.Chapter6.SpacesZeroTruncation`). So `π₀(X)` is the projection
`X × π₀ X ⟶ X`, with base point `x ↦ (x, [x])`. These are auxiliary results for
[HTT Remark 6.5.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=678) (Hub #3245), whose
proof reduces to the ∞-category of spaces.

## Main results

- `IsLimitDiagram.isHoProduct`: the projections of a limit cone on two points exhibit a product in
  the homotopy category.
- `ConnectivityAmbient.isTruncatedMorphism_of_isLimitDiagram`: the projection `x × T ⟶ x` is
  `k`-truncated if `T` is `k`-truncated, for `k ≥ -2`.
- `IsInfinityTopos.isLocalizationMorphism_overcategory_of_isPullbackSquare`: the base change of a
  `0`-truncation `τ : y ⟶ T` along the projection `x × T ⟶ T` is a `0`-truncation in the slice over
  `x`. This is the relative statement for the trivial family `x × y ⟶ x`, whose `0`-truncation over
  `x` is `x × T ⟶ x`.
- `IsInfinityTopos.isSphereHomotopyGroup_zero` and `IsInfinityTopos.exists_isSphereHomotopyGroup_zero`:
  the description of `π₀(x)`.
- `isSphereHomotopyGroup_zero_spacesComponentsEdge` and `exists_isSphereHomotopyGroup_zero_spaces`:
  the case of spaces, with `T` the discrete space on the path components.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.SliceClassification (IsHoProduct exists_square_of_comp_eq
  isPullbackSquare_of_isHoProduct)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Products in the homotopy category -/

section Products

variable {C : SSet.{u}} [C.Quasicategory] {v w : C _⦋0⦌}
  {q : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ C}
  {ev₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q)) v}
  {ev₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q)) w}

/-- **Products in the homotopy category.** The projections of a limit cone for a pair `(v, w)`
exhibit its cone point as a product of `v` and `w` in the homotopy category. -/
theorem IsLimitDiagram.isHoProduct (hlim : IsLimitDiagram q)
    (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const v) (SSet.const w))
    (h₁ : SSet.yonedaEquiv.symm ev₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inl) ≫ q)
    (h₂ : SSet.yonedaEquiv.symm ev₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inr) ≫ q) :
    IsHoProduct (homMk ev₁) (homMk ev₂) := by
  intro a
  constructor
  · intro j j' hj
    obtain ⟨hj₁, hj₂⟩ := Prod.mk.inj hj
    obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom (j ≫ homMk ev₁)
    obtain ⟨k, rfl⟩ := exists_sliceSourceHom_eq (f := f) (g := ev₁) j hf.symm
    obtain ⟨k', rfl⟩ := exists_sliceSourceHom_eq (f := f) (g := ev₁) j' (hj₁ ▸ hf.symm)
    exact congrArg sliceSourceHom (hlim.eq_of_sliceSourceHom_comp_eq hq h₁ h₂ hj₂)
  · rintro ⟨k₁, k₂⟩
    obtain ⟨f, rfl⟩ := exists_edge_of_homotopyCategory_hom k₁
    obtain ⟨k, hk⟩ := hlim.exists_sliceSourceHom_comp_eq hq h₁ h₂ f k₂
    exact ⟨sliceSourceHom k, Prod.ext (sliceSourceHom_comp_homMk k) hk⟩

end Products

/-- The leg of a cone on a diagram `S ⟶ C` at a vertex `i` of `S`, as an edge of `C`. -/
private theorem exists_edge_leg {C S : SSet.{u}} {p : S ⟶ C}
    (q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C) (hq : simplicialJoinInr _ _ ≫ q = p)
    (i : (Δ[0] : SSet.{u}) ⟶ S) {z : C _⦋0⦌} (hi : i ≫ p = SSet.const z) :
    ∃ ev : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q)) z,
      SSet.yonedaEquiv.symm ev.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) ≫ q := by
  refine ⟨Edge.mk (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) ≫ q)) ?_ ?_,
      Equiv.symm_apply_apply _ _⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      CechTruncation.δ_one_comp_simplicialJoinStdIso_inv, ← Category.assoc,
      simplicialJoinInl_naturality, Category.id_comp]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv, ← Category.assoc,
      simplicialJoinInr_naturality, Category.assoc, hq, hi, SSet.yonedaEquiv_const]

/-! ### Projections of products -/

private theorem isTerminal_mk_of_isFinal {C : SSet.{u}} [C.Quasicategory] {t : C _⦋0⦌}
    (ht : IsFinal C t) : Nonempty (IsTerminal (HomotopyCategory.mk t)) :=
  ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory

/-- **Projections of products.** Let `C` satisfy `ConnectivityAmbient` (only its pullbacks and final
object are used), and let `q` be a limit
cone for a pair `(v, w)`. If `w` is `k`-truncated, where `k ≥ -2`, then the projection
`v × w ⟶ v` is `k`-truncated. -/
theorem ConnectivityAmbient.isTruncatedMorphism_of_isLimitDiagram {C : SSet.{u}} [C.Quasicategory]
    (hC : ConnectivityAmbient C) {v w : C _⦋0⦌} {k : ℤ}
    {q : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ C} (hlim : IsLimitDiagram q)
    (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const v) (SSet.const w))
    {ev₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q)) v}
    {ev₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q)) w}
    (h₁ : SSet.yonedaEquiv.symm ev₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inl) ≫ q)
    (h₂ : SSet.yonedaEquiv.symm ev₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inr) ≫ q)
    (hk : -2 ≤ k) (hw : IsTruncatedObject k w) : IsTruncatedMorphism k ev₁ := by
  obtain ⟨o, ho⟩ := hC.exists_isFinal
  obtain ⟨hT⟩ := isTerminal_mk_of_isFinal ho
  obtain ⟨vo, -⟩ := exists_edge_of_homotopyCategory_hom (hT.from (HomotopyCategory.mk v))
  obtain ⟨wo, -⟩ := exists_edge_of_homotopyCategory_hom (hT.from (HomotopyCategory.mk w))
  obtain ⟨s, hs⟩ := exists_square_of_comp_eq ev₁ ev₂ vo wo (hT.hom_ext _ _)
  have hpb := isPullbackSquare_of_isHoProduct hC.isCartesianFibration hs ho
    (hlim.isHoProduct hq h₁ h₂)
  have hwo : IsTruncatedMorphism k wo :=
    (isTruncatedObject_source_iff_isTruncatedMorphism
      (((isTruncatedObject_neg_two_iff_isFinal o).2 ho).mono hk) wo).1 hw
  exact isTruncatedMorphism_left_of_isPullbackSquare hpb hs hwo

/-! ### Degree zero -/

namespace IsInfinityTopos

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)

include hX

/-- **`0`-truncation of a trivial family.** Let `τ : y ⟶ T` be a `0`-truncation in an ∞-topos, let
`q` be a limit cone for the pair `(x, T)` with projections `p₁` and `p₂`, and let `w₁ : W ⟶ x × T`
be the base change of `τ` along `p₂`. Then a morphism of the slice over `x` lying over `w₁`, with
target `p₁`, is a `0`-truncation. For `W = x × y` this is the map `x × y ⟶ x × T` over `x`. -/
theorem isLocalizationMorphism_overcategory_of_isPullbackSquare {x y T : X _⦋0⦌} {τ : Edge y T}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 X) (SSet.yonedaEquiv.symm τ.edge))
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X} (hlim : IsLimitDiagram q)
    (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const x) (SSet.const T))
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) x}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) T}
    (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
    (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q)
    {W : X _⦋0⦌} {w₁ : Edge W _} {w₂ : Edge W y} {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X}
    (hs : IsPullbackSquare s) (hsq : IsSquareWithSides s w₁ w₂ p₂ τ)
    {a : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (m : Edge a (overcategoryVertex p₁))
    (hm : (m.map (simplicialOvercategoryProjection _)).edge = w₁.edge) :
    IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm m.edge) := by
  have hC := hX.connectivityAmbient
  have hT : IsTruncatedObject 0 T := ((isLocalizationMorphism_zero_iff_bijective τ).1 hτ).1
  have hp : IsTruncatedObject 0 (overcategoryVertex p₁) :=
    (isTruncatedMorphism_iff_isTruncatedObject_overcategory 0 p₁).1
      (hC.isTruncatedMorphism_of_isLimitDiagram hlim hq h₁ h₂ (by norm_num) hT)
  have hw : IsNConnective (connectivityDegreeOfInt (0 + 1)) w₁ :=
    hC.isNConnective_of_isPullbackSquare hs hsq
      (hX.isNConnective_of_isLocalizationMorphism (n := 0) (by norm_num) hτ)
  exact hC.isLocalizationMorphism_overcategory (n := 0) m
    ((isNConnective_iff_of_edge_eq hm _).2 hw) hp

/-- **HTT Remark 6.5.1.3, degree zero, for objects.** Let `τ : x ⟶ T` be a `0`-truncation of an
object `x` of an ∞-topos. Let `q` be a limit cone for the pair `(x, T)`, with projections `p₁` and
`p₂`, and let `B : id_x ⟶ p₁` be a morphism of the slice over `x` whose second component is `τ`.
Then `(p₁, B)` is the homotopy group `π₀(x)`. -/
theorem isSphereHomotopyGroup_zero {x T : X _⦋0⦌} {τ : Edge x T}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 X) (SSet.yonedaEquiv.symm τ.edge))
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X} (hlim : IsLimitDiagram q)
    (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const x) (SSet.const T))
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) x}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) T}
    (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
    (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q)
    {B : Edge (overcategoryVertex (Edge.id x)) (overcategoryVertex p₁)}
    (hB : sliceSourceHom (homMk B) ≫ homMk p₂ = homMk τ) (k : (∂Δ[0 + 1] : SSet.{u + 1}) _⦋0⦌) :
    IsSphereHomotopyGroup 0 k B := by
  have hC := hX.connectivityAmbient
  have : (twoPoints : SSet.{u + 1}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  obtain ⟨r, hr, hrlim⟩ := hC.exists_isLimitDiagram twoPoints (SSet.const x)
  obtain ⟨κ, h⟩ := hrlim.exists_isConstantConeMorphism hr
  have hB' := isCotensorComponents_twoPoints_of_isLimitDiagram hC.isCartesianFibration h hrlim
    hlim hq h₁ h₂ (fun hs hsq _ m hm ↦
      hX.isLocalizationMorphism_overcategory_of_isPullbackSquare hτ hlim hq h₁ h₂ hs hsq m hm) hB
  exact (isCotensorComponents_boundary_iff k _ B).2
    ((IsCotensorComponents.iff_of_weakEquivalence (g := twoPointsBoundaryIso.hom)
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (hC.exists_isLimitDiagram _ _)).2 hB')

/-- **HTT Remark 6.5.1.3, degree zero, for objects, existence.** For every `0`-truncation
`τ : x ⟶ T` in an ∞-topos there are a limit cone for the pair `(x, T)` and a base point `B` as in
`isSphereHomotopyGroup_zero`, and `(p₁, B)` is the homotopy group `π₀(x)`. -/
theorem exists_isSphereHomotopyGroup_zero {x T : X _⦋0⦌} {τ : Edge x T}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 X) (SSet.yonedaEquiv.symm τ.edge))
    (k : (∂Δ[0 + 1] : SSet.{u + 1}) _⦋0⦌) :
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X)
      (_ : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const x) (SSet.const T))
      (p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) x)
      (p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) T)
      (B : Edge (overcategoryVertex (Edge.id x)) (overcategoryVertex p₁)),
      IsLimitDiagram q ∧
        SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q ∧
        SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q ∧
        sliceSourceHom (homMk B) ≫ homMk p₂ = homMk τ ∧ IsSphereHomotopyGroup 0 k B := by
  have hC := hX.connectivityAmbient
  have : (twoPoints : SSet.{u + 1}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨q, hq, hlim⟩ := hC.exists_isLimitDiagram twoPoints
    (coprod.desc (SSet.const x) (SSet.const T))
  obtain ⟨p₁, h₁⟩ := exists_edge_leg q hq coprod.inl (coprod.inl_desc _ _)
  obtain ⟨p₂, h₂⟩ := exists_edge_leg q hq coprod.inr (coprod.inr_desc _ _)
  obtain ⟨b, hb⟩ := hlim.exists_sliceSourceHom_comp_eq hq h₁ h₂ (Edge.id x) (homMk τ)
  obtain ⟨B, rfl⟩ := exists_edge_of_homotopyCategory_hom b
  exact ⟨q, hq, p₁, p₂, B, hlim, h₁, h₂, hb, hX.isSphereHomotopyGroup_zero hτ hlim hq h₁ h₂ hb k⟩

end IsInfinityTopos

/-! ### Spaces -/

/-- **`π₀` of a space.** Let `X` be a Kan complex. Let `q` be a limit cone in `spaces` for the pair
`(X, π₀ X)`, where `π₀ X` is the discrete space on the path components, with projections `p₁` and
`p₂`. Let `B : id_X ⟶ p₁` be a morphism of the slice over `X` whose second component is the map
`X ⟶ π₀ X`. Then `(p₁, B)` is the homotopy group `π₀(X)` of HTT Definition 6.5.1.1. -/
theorem isSphereHomotopyGroup_zero_spacesComponentsEdge (X : KanCat.{u})
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ spaces.{u}} (hlim : IsLimitDiagram q)
    (hq : simplicialJoinInr _ _ ≫ q =
      coprod.desc (SSet.const (spaces.ofKan X)) (SSet.const (spaces.ofKan (discreteKan (π₀ X.obj)))))
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q))
      (spaces.ofKan X)}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q))
      (spaces.ofKan (discreteKan (π₀ X.obj)))}
    (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
    (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q)
    {B : Edge (overcategoryVertex (Edge.id (spaces.ofKan X))) (overcategoryVertex p₁)}
    (hB : sliceSourceHom (homMk B) ≫ homMk p₂ = homMk (spacesComponentsEdge X))
    (k : (∂Δ[0 + 1] : SSet.{u + 1}) _⦋0⦌) :
    IsSphereHomotopyGroup 0 k B :=
  isInfinityTopos_spaces.isSphereHomotopyGroup_zero (isLocalizationMorphism_spacesComponentsEdge X)
    hlim hq h₁ h₂ hB k

/-- **`π₀` of a space, existence.** For every Kan complex `X` there are a limit cone for the pair
`(X, π₀ X)` in `spaces` and a base point `B` as in `isSphereHomotopyGroup_zero_spacesComponentsEdge`,
and `(p₁, B)` is the homotopy group `π₀(X)`. -/
theorem exists_isSphereHomotopyGroup_zero_spaces (X : KanCat.{u})
    (k : (∂Δ[0 + 1] : SSet.{u + 1}) _⦋0⦌) :
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ spaces.{u})
      (_ : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const (spaces.ofKan X))
        (SSet.const (spaces.ofKan (discreteKan (π₀ X.obj)))))
      (p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q))
        (spaces.ofKan X))
      (p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q))
        (spaces.ofKan (discreteKan (π₀ X.obj))))
      (B : Edge (overcategoryVertex (Edge.id (spaces.ofKan X))) (overcategoryVertex p₁)),
      IsLimitDiagram q ∧
        SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q ∧
        SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q ∧
        sliceSourceHom (homMk B) ≫ homMk p₂ = homMk (spacesComponentsEdge X) ∧
        IsSphereHomotopyGroup 0 k B :=
  isInfinityTopos_spaces.exists_isSphereHomotopyGroup_zero
    (isLocalizationMorphism_spacesComponentsEdge X) k

end

end HigherToposTheory

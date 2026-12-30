module

public import HigherToposTheory.Chapter6.SelfProductSquares
public import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.DiagonalConnectivity
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SlicePullbacks
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import HigherToposTheory.Chapter6.SphereHomotopyGroups
import all HigherToposTheory.Chapter6.SphereHomotopyGroupsDiagonal

/-!
# The homotopy group of a morphism in degree zero

Let `f : x ⟶ y` be a morphism of an ∞-topos `X`, and let `τ : f ⟶ T` be the `0`-truncation of `f` in
the slice over `y`. The first part of
[HTT Remark 6.5.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=677)
says that `π₀(f)` is the pullback `f^* T`, with the base point given by `τ`.

## Main results

- `IsInfinityTopos.isSphereHomotopyGroup_zero_overcategory`: the statement in `X_{/y}`, where
  `f^* T` is the first projection of the product of `f` and `T`, and the base point is the morphism
  with components the identity and `τ`.
- `IsInfinityTopos.exists_isRelativeSphereHomotopyGroup_zero`: the statement in `X`, for an
  arbitrary pullback square.
- `IsInfinityTopos.exists_isRelativeSphereHomotopyGroup_zero_slicePullback`: the statement for a
  pullback functor `f^* : X_{/y} ⟶ X_{/x}`.

## Proof

The cotensor of `f` with two points is the product `f × f` in `X_{/y}`. The morphism `𝟙 × τ` from it
to `f × T` is a base change of `τ`. So its image in `X` is `1`-connective, and it is a
`0`-truncation in the slice over `f`. The diagonal goes to the morphism with components `𝟙` and `τ`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### The components of a self-product -/

section Components

variable {E : SSet.{u}} [E.Quasicategory] {v T : E _⦋0⦌}

private theorem const_yonedaEquiv {Y : SSet.{u}} (i : (Δ[0] : SSet.{u}) ⟶ Y) :
    SSet.const (SSet.yonedaEquiv i) = i := by
  rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

omit [E.Quasicategory] in
private theorem const_eq_desc (v : E _⦋0⦌) :
    (SSet.const v : twoPoints ⟶ E) = coprod.desc (SSet.const v) (SSet.const v) := by
  apply coprod.hom_ext
  · rw [coprod.inl_desc, SSet.comp_const]
  · rw [coprod.inr_desc, SSet.comp_const]

/-- **The components of a self-product.** Let `τ : v ⟶ T` be a morphism of a quasicategory `E` with
pullbacks, and let `r` be a limit cone for the pair `(v, T)` with projections `p₁` and `p₂`. Suppose
that the base change of `τ` along `p₂` is a `0`-truncation over `v`. Then the object `p₁` of the
slice over `v`, with the point `v ⟶ v × T` whose second component is `τ`, represents the components
of `v ^ S` for the shape `S` of two points. -/
theorem isCotensorComponents_twoPoints_of_isLimitDiagram
    (hE : IsCartesianFibration (arrowEndpoint E 1)) {τ : Edge v T}
    {q : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ E}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) twoPoints ⟶ E} (h : IsConstantConeMorphism v q κ)
    (hlim : IsLimitDiagram q) {r : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ E}
    (hrlim : IsLimitDiagram r)
    (hr : simplicialJoinInr _ _ ≫ r = coprod.desc (SSet.const v) (SSet.const T))
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ r)) v}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ r)) T}
    (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inl) ≫ r)
    (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inr) ≫ r)
    (hloc : ∀ {W : E _⦋0⦌} {w₁ : Edge W _} {w₂ : Edge W v} {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E},
      IsPullbackSquare s → IsSquareWithSides s w₁ w₂ p₂ τ →
        ∀ {a : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ E)) _⦋0⦌}
          (m : Edge a (overcategoryVertex p₁)),
          (m.map (simplicialOvercategoryProjection _)).edge = w₁.edge →
            IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm m.edge))
    {B : Edge (overcategoryVertex (Edge.id v)) (overcategoryVertex p₁)}
    (hB : sliceSourceHom (homMk B) ≫ homMk p₂ = homMk τ) :
    IsCotensorComponents (SSet.yonedaEquiv (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints)) B := by
  let : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ E)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hq := h.inr_comp_target
  obtain ⟨e₁, he₁'⟩ := exists_edge_cotensorEvaluation q hq
    (SSet.yonedaEquiv (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints))
  obtain ⟨e₂, he₂'⟩ := exists_edge_cotensorEvaluation q hq
    (SSet.yonedaEquiv (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints))
  have hc₁ := cotensorEvaluation_eq_overcategoryVertex hq he₁'
  have hc₂ := cotensorEvaluation_eq_overcategoryVertex hq he₂'
  have he₁ := he₁'
  have he₂ := he₂'
  rw [const_yonedaEquiv] at he₁ he₂
  have hq' := hq.trans (const_eq_desc v)
  -- The map `v × v ⟶ v × T` over `v`.
  obtain ⟨M, hM⟩ := hrlim.exists_sliceSourceHom_comp_eq hr h₁ h₂ e₁ (homMk e₂ ≫ homMk τ)
  -- The base change of `τ` along `p₂`.
  obtain ⟨W, w₁, w₂, s, hs, hsq⟩ := exists_isPullbackSquare_isSquareWithSides hE p₂ τ
  have hcomm := hsq.homMk_comp_eq
  obtain ⟨w, hw⟩ : ∃ w : Edge W v, homMk w = homMk w₁ ≫ homMk p₁ :=
    exists_edge_of_homotopyCategory_hom (homMk w₁ ≫ homMk p₁)
  obtain ⟨c⟩ := compStruct_of_homMk_comp_eq hw.symm
  obtain ⟨m, hm⟩ := exists_edge_overcategoryVertex_of_compStruct c
  have hmloc := (isLocalizationMorphism_zero_iff_bijective m).1 (hloc hs hsq m hm)
  have hm' : sliceSourceHom (homMk m) = homMk w₁ := sliceSourceHom_homMk hm
  -- The two maps are retracts of each other.
  obtain ⟨j, hj₁, hj₂⟩ := hs.exists_hom hsq.left hsq.top hsq.bottom hsq.right
    (sliceSourceHom M) (homMk e₂) hM
  obtain ⟨j, rfl⟩ := exists_sliceSourceHom_eq (f := e₁) (g := w) j (by
    rw [hw, reassoc_of% hj₁, sliceSourceHom_comp_homMk])
  obtain ⟨r', hr'⟩ := hlim.exists_sliceSourceHom_comp_eq hq' he₁ he₂ w (homMk w₂)
  have hrM : r' ≫ M = homMk m := hrlim.eq_of_sliceSourceHom_comp_eq hr h₁ h₂ (by
    rw [sliceSourceHom_comp, Category.assoc, hM, reassoc_of% hr', hm', hcomm])
  have hjm : j ≫ homMk m = M := hrlim.eq_of_sliceSourceHom_comp_eq hr h₁ h₂ (by
    rw [sliceSourceHom_comp, hm', hj₁])
  have hjr : j ≫ r' = 𝟙 _ := hlim.eq_of_sliceSourceHom_comp_eq hq' he₁ he₂ (by
    rw [sliceSourceHom_comp, Category.assoc, hr', hj₂, sliceSourceHom_id, Category.id_comp])
  obtain ⟨M, rfl⟩ : ∃ M' : Edge (overcategoryVertex e₁) (overcategoryVertex p₁), homMk M' = M :=
    exists_edge_of_homotopyCategory_hom M
  have hMloc : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm M.edge) := by
    refine (isLocalizationMorphism_zero_iff_bijective M).2 ⟨hmloc.1, fun z hz ↦ ⟨?_, ?_⟩⟩
    · intro a b hab
      refine (hmloc.2 z hz).1 ?_
      change homMk m ≫ a = homMk m ≫ b
      rw [← hrM, Category.assoc, Category.assoc]
      exact congrArg _ hab
    · intro g
      obtain ⟨a, ha⟩ := (hmloc.2 z hz).2 (r' ≫ g)
      refine ⟨a, ?_⟩
      change homMk M ≫ a = g
      rw [← hjm, Category.assoc, show homMk m ≫ a = r' ≫ g from ha, reassoc_of% hjr]
  -- The constant map is the diagonal, with second component the identity.
  let P₁ : Edge (overcategoryVertex (Edge.id v)) (overcategoryVertex e₁) :=
    (h.constantPoint _).ofEq rfl hc₁
  let P₂ : Edge (overcategoryVertex (Edge.id v)) (overcategoryVertex e₂) :=
    (h.constantPoint _).ofEq rfl hc₂
  have hP₁ : sliceSourceHom (homMk P₁) = homMk h.apexEdge :=
    sliceSourceHom_homMk (h.map_projection_constantPoint_edge _)
  have hP₂ : sliceSourceHom (homMk P₂) = homMk h.apexEdge :=
    sliceSourceHom_homMk (h.map_projection_constantPoint_edge _)
  have hP : homMk h.apexEdge ≫ homMk e₂ = 𝟙 _ := by
    rw [← hP₂, sliceSourceHom_comp_homMk, HomotopyCategory.homMk_id]
  have hB' : homMk P₁ ≫ homMk M = homMk B := hrlim.eq_of_sliceSourceHom_comp_eq hr h₁ h₂ (by
    rw [sliceSourceHom_comp, Category.assoc, hM, hP₁, reassoc_of% hP, hB])
  have hfin : IsPointedZeroTruncation P₁ B := ⟨M, hMloc, hB'⟩
  exact ⟨q, κ, h, hlim, hfin.of_edge_eq rfl rfl⟩

end Components

/-! ### Degree zero in an ∞-topos -/

namespace IsInfinityTopos

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)

include hX

/-- Base changes of the `0`-truncation of an object of a slice are `0`-truncations. -/
private theorem isLocalizationMorphism_of_isPullbackSquare {y : X _⦋0⦌}
    {v T : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌} {τ : Edge v T}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge))
    {r : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hrlim : IsLimitDiagram r)
    (hr : simplicialJoinInr _ _ ≫ r = coprod.desc (SSet.const v) (SSet.const T))
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ r)) v}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ r)) T}
    (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ r)
    (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ r)
    {W : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {w₁ : Edge W _} {w₂ : Edge W v}
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hs : IsPullbackSquare s) (hsq : IsSquareWithSides s w₁ w₂ p₂ τ)
    {a : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))) _⦋0⦌}
    (m : Edge a (overcategoryVertex p₁))
    (hm : (m.map (simplicialOvercategoryProjection _)).edge = w₁.edge) :
    IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm m.edge) := by
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶
    simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (π.app (op ⦋0⦌) v) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection _
  let Φ := pointSliceMap π v
  have hΦ : categoricalEquivalences Φ := categoricalEquivalences_sliceMapOfEq hπ v rfl
  -- The image of `p₁` in `X` is `0`-truncated.
  obtain ⟨σ, hσ, hσ'⟩ := hrlim.exists_isPullbackSquare_pair hr h₁ h₂
  have hT : IsTruncatedMorphism 0 (overVertexEdgeStruct y T) := by
    rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory,
      overcategoryVertex_overVertexEdgeStruct]
    exact ((isLocalizationMorphism_zero_iff_bijective τ).1 hτ).1
  have hp : IsTruncatedObject 0 (Φ.app (op ⦋0⦌) (overcategoryVertex p₁)) := by
    rw [pointSliceMap_overcategoryVertex]
    exact (isTruncatedMorphism_iff_isTruncatedObject_overcategory 0 _).1
      (isTruncatedMorphism_left_of_isPullbackSquare hσ hσ' hT)
  -- The image of `w₁` in `X` is connective.
  have hside {a b : (simplicialOvercategory
      (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌} {f : Edge a b}
      {g : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]} (h : SSet.yonedaEquiv.symm f.edge = g ≫ s) :
      SSet.yonedaEquiv.symm (f.map π).edge = g ≫ s ≫ π := by
    rw [← Category.assoc, ← h, SSet.yonedaEquiv_symm_comp]
    rfl
  have hw : IsNConnective (connectivityDegreeOfInt (0 + 1)) (w₁.map π) :=
    hX.connectivityAmbient.isNConnective_of_isPullbackSquare
      ((isPullbackSquare_comp_iff_of_isRightFibration hπ s).2 hs)
      ⟨hside hsq.left, hside hsq.top, hside hsq.bottom, hside hsq.right⟩
      (hX.isNConnective_map_of_isLocalizationMorphism_zero τ hτ)
  have hedge : ((m.map Φ).map (simplicialOvercategoryProjection _)).edge = (w₁.map π).edge := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pointSliceMap_projection π v) (op ⦋1⦌)) m.edge
    exact h.trans (congrArg (π.app (op ⦋1⦌)) hm)
  have hloc := hX.connectivityAmbient.isLocalizationMorphism_overcategory (n := 0) (m.map Φ)
    ((isNConnective_iff_of_edge_eq hedge _).2 hw) hp
  have hp' : IsPointedZeroTruncation ((Edge.id a).map Φ) (m.map Φ) := ⟨m.map Φ, hloc, by
    rw [Edge.map_id, HomotopyCategory.homMk_id, Category.id_comp]⟩
  obtain ⟨m', hm', he⟩ := (isPointedZeroTruncation_map_iff hΦ _ _).1 hp'
  rw [HomotopyCategory.homMk_id, Category.id_comp] at he
  rw [isLocalizationMorphism_zero_iff_bijective] at hm' ⊢
  rwa [he] at hm'

/-- **HTT Remark 6.5.1.3, degree zero.** Let `f : x ⟶ y` be a morphism of an ∞-topos `X`, and let
`τ : f ⟶ T` be a `0`-truncation of `f` in the slice `X_{/y}`. Let `r` be a limit cone for the pair
`(f, T)` in `X_{/y}`, with projections `p₁` and `p₂`. So `p₁` is the pullback `f^* T`, as an object
of `(X_{/y})_{/f}`. Let `B` be its point with second component `τ`. Then `(p₁, B)` is the homotopy
group of `f` in degree `0`. -/
theorem isSphereHomotopyGroup_zero_overcategory {x y : X _⦋0⦌} (f : Edge x y)
    {T : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {τ : Edge (overcategoryVertex f) T}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge))
    {r : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hrlim : IsLimitDiagram r)
    (hr : simplicialJoinInr _ _ ≫ r =
      coprod.desc (SSet.const (overcategoryVertex f)) (SSet.const T))
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ r))
      (overcategoryVertex f)}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ r)) T}
    (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ r)
    (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ r)
    {B : Edge (overcategoryVertex (Edge.id (overcategoryVertex f))) (overcategoryVertex p₁)}
    (hB : sliceSourceHom (homMk B) ≫ homMk p₂ = homMk τ) (k : (∂Δ[0 + 1] : SSet.{u + 1}) _⦋0⦌) :
    IsSphereHomotopyGroup 0 k B := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hC := hX.connectivityAmbient
  have : (twoPoints : SSet.{u + 1}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  obtain ⟨q, hq, hlim⟩ := hC.exists_isLimitDiagram_overcategory y twoPoints
    (SSet.const (overcategoryVertex f))
  obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
  have hB' := isCotensorComponents_twoPoints_of_isLimitDiagram
    (isCartesianFibration_arrowTarget_simplicialOvercategory hC.isCartesianFibration y) h hlim hrlim
      hr h₁ h₂ (fun hs hsq _ m hm ↦
        hX.isLocalizationMorphism_of_isPullbackSquare hτ hrlim hr h₁ h₂ hs hsq m hm) hB
  exact (isCotensorComponents_boundary_iff k _ B).2
    ((IsCotensorComponents.iff_of_weakEquivalence (g := twoPointsBoundaryIso.hom)
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (hC.exists_isLimitDiagram_overcategory y _ _)).2 hB')

omit hX in
private theorem sliceMapOfEq_overcategoryVertex {E C : SSet.{u + 1}} (F : E ⟶ C) {a v : E _⦋0⦌}
    {x a' : C _⦋0⦌} (hv : F.app (op ⦋0⦌) v = x) {e : Edge a v} {e' : Edge a' x}
    (h : (e.map F).edge = e'.edge) :
    (sliceMapOfEq F v hv).app (op ⦋0⦌) (overcategoryVertex e) = overcategoryVertex e' := by
  subst hv
  obtain rfl : F.app (op ⦋0⦌) a = a' := by rw [← (e.map F).src_eq, h, e'.src_eq]
  rw [← Edge.ext h]
  exact pointSliceMap_overcategoryVertex F e

omit hX in
private theorem homMk_comp_of_edge_eq' {C : SSet.{u + 1}} {a b c a' b' c' : C _⦋0⦌} {d : Edge a b}
    {e : Edge b c} {f : Edge a c} {d' : Edge a' b'} {e' : Edge b' c'} {f' : Edge a' c'}
    (hd : d.edge = d'.edge) (he : e.edge = e'.edge) (hf : f.edge = f'.edge)
    (h : homMk d ≫ homMk e = homMk f) : homMk d' ≫ homMk e' = homMk f' := by
  obtain rfl : a = a' := by rw [← d.src_eq, hd, d'.src_eq]
  obtain rfl : b = b' := by rw [← d.tgt_eq, hd, d'.tgt_eq]
  obtain rfl : c = c' := by rw [← e.tgt_eq, he, e'.tgt_eq]
  rwa [← Edge.ext hd, ← Edge.ext he, ← Edge.ext hf]

/-- **HTT Remark 6.5.1.3, degree zero.** Let `f : x ⟶ y` be a morphism of an ∞-topos `X`, and let
`τ : f ⟶ p` be a `0`-truncation of `f` in the slice `X_{/y}`. For every pullback square
```
z ⟶ t
|    | p
x ⟶ y
   f
```
the left side `f' : z ⟶ x` is the homotopy group of `f` in degree `0`. Its base point is a section
`x ⟶ z` whose component in `t` is the map `x ⟶ t` under `τ`. In formulas, `π₀(f)` is the pullback
along `f` of the `0`-truncation of `f`. The square exists by
`exists_isPullbackSquare_isSquareWithSides`. -/
theorem exists_isRelativeSphereHomotopyGroup_zero {x y t z : X _⦋0⦌} {f : Edge x y} {p : Edge t y}
    {τ : Edge (overcategoryVertex f) (overcategoryVertex p)}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge))
    {σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} (hσ : IsPullbackSquare σ) {f' : Edge z x}
    {q' : Edge z t} (h : IsSquareWithSides σ f' q' f p) (k : (∂Δ[0 + 1] : SSet.{u + 1}) _⦋0⦌) :
    ∃ b : Edge (overcategoryVertex (Edge.id x)) (overcategoryVertex f'),
      sliceSourceHom (homMk b) ≫ homMk q' = sliceSourceHom (homMk τ) ∧
        IsRelativeSphereHomotopyGroup f 0 k b := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let πE := simplicialOvercategoryProjection (SSet.const (overcategoryVertex f) :
    (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let v := overcategoryVertex f
  let : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶
    simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hv : π.app (op ⦋0⦌) v = x := simplicialOvercategoryProjection_overcategoryVertex f
  have ht : π.app (op ⦋0⦌) (overcategoryVertex p) = t :=
    simplicialOvercategoryProjection_overcategoryVertex p
  obtain ⟨r, p₁, p₂, hrlim, hr, h₁, h₂, hp₁, hp₂⟩ := hσ.exists_isLimitDiagram_pair h
  obtain ⟨B, hB⟩ := hrlim.exists_sliceSourceHom_comp_eq hr h₁ h₂ (Edge.id v) (homMk τ)
  obtain ⟨B, rfl⟩ : ∃ B' : Edge (overcategoryVertex (Edge.id v)) (overcategoryVertex p₁),
    homMk B' = B := exists_edge_of_homotopyCategory_hom B
  have hS := hX.isSphereHomotopyGroup_zero_overcategory f hτ hrlim hr h₁ h₂ hB k
  let Φ := sliceMapOfEq π v hv
  have hid : Φ.app (op ⦋0⦌) (overcategoryVertex (Edge.id v)) = overcategoryVertex (Edge.id x) :=
    sliceMapOfEq_id π v hv
  have hz : Φ.app (op ⦋0⦌) (overcategoryVertex p₁) = overcategoryVertex f' :=
    sliceMapOfEq_overcategoryVertex π hv hp₁
  let b : Edge (overcategoryVertex (Edge.id x)) (overcategoryVertex f') := (B.map Φ).ofEq hid hz
  refine ⟨b, ?_, _, B, hS, eqToIso (congrArg HomotopyCategory.mk hz), ?_⟩
  · -- The underlying morphisms.
    let B₀ : Edge v _ := (B.map πE).ofEq
      (simplicialOvercategoryProjection_overcategoryVertex (Edge.id v))
      (simplicialOvercategoryProjection_overcategoryVertex p₁)
    have hB₀ : homMk B₀ ≫ homMk p₂ = homMk τ := by
      rw [← hB, sliceSourceHom_homMk (e := B) (e' := B₀) rfl]
    let b₀ : Edge x z := (b.map (simplicialOvercategoryProjection _)).ofEq
      (simplicialOvercategoryProjection_overcategoryVertex (Edge.id x))
      (simplicialOvercategoryProjection_overcategoryVertex f')
    let τ₀ : Edge x t := (τ.map π).ofEq hv ht
    rw [sliceSourceHom_homMk (e := b) (e' := b₀) rfl, sliceSourceHom_homMk (e := τ) (e' := τ₀) rfl]
    have hπ : homMk (B₀.map π) ≫ homMk (p₂.map π) = homMk (τ.map π) :=
      ((mapHomotopyCategory π).map_comp _ _).symm.trans (congrArg (mapHomotopyCategory π).map hB₀)
    have hΦ : Φ ≫ simplicialOvercategoryProjection _ = πE ≫ π :=
      simplicialOvercategoryChange_projection _ _ _ _
    exact homMk_comp_of_edge_eq' (ConcreteCategory.congr_hom
      (NatTrans.congr_app hΦ (op ⦋1⦌)) B.edge).symm hp₂ rfl hπ
  · have key {C : SSet.{u + 1}} {o o' s s' : C _⦋0⦌} (β : Edge o s) (ho : o = o') (hs : s = s') :
        homMk (β.ofEq ho rfl) ≫ eqToHom (congrArg HomotopyCategory.mk hs) =
          homMk (β.ofEq ho hs) := by
      subst ho hs
      exact Category.comp_id _
    exact key (B.map Φ) hid hz

/-- **HTT Remark 6.5.1.3, degree zero,** in terms of the pullback functor `f^* : X_{/y} ⟶ X_{/x}`.
Let `τ : f ⟶ T` be a `0`-truncation of `f : x ⟶ y` as an object of the slice `X_{/y}`. Then `f^* T`,
with a suitable base point, is the homotopy group of `f` in degree `0`. -/
theorem exists_isRelativeSphereHomotopyGroup_zero_slicePullback {x y : X _⦋0⦌} {f : Edge x y}
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {T : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {τ : Edge (overcategoryVertex f) T}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge))
    (k : (∂Δ[0 + 1] : SSet.{u + 1}) _⦋0⦌) :
    ∃ b : Edge (overcategoryVertex (Edge.id x)) (P.functor.app (op ⦋0⦌) T),
      IsRelativeSphereHomotopyGroup f 0 k b := by
  let p := overVertexEdgeStruct y T
  have hT : T = overcategoryVertex p := (overcategoryVertex_overVertexEdgeStruct y T).symm
  let q' : Edge _ ((simplicialOvercategoryProjection _).app (op ⦋0⦌) T) := P.edge T
  obtain ⟨b, -, hb⟩ := hX.exists_isRelativeSphereHomotopyGroup_zero (τ := τ.ofEq rfl hT) hτ
    (P.isPullbackSquare_objectSquare T) (f' := overVertexEdgeStruct x (P.functor.app (op ⦋0⦌) T))
      (q' := q') ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor T, (P.objectSquare_zero T).symm,
        (P.objectSquare_one T).symm, P.yonedaEquiv_symm_overVertexEdgeStruct T⟩ k
  rw [← overcategoryVertex_overVertexEdgeStruct x (P.functor.app (op ⦋0⦌) T)]
  exact ⟨b, hb⟩

end IsInfinityTopos

end

end HigherToposTheory

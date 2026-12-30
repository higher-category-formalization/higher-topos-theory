module

public import HigherToposTheory.Chapter6.AdjunctionCounits
public import HigherToposTheory.Chapter6.SliceTautologicalArrow

import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.SquareShapeComparison
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.SliceConnectivity

/-!
# Pullback squares of the unit and the counit of a slice

Let `π_! : X_{/U} ⟶ X` be the projection of a slice and let `r` be a right adjoint, so `r(x)` is
`x × U`. For an object `a` of the slice and an object `x` of `X` the squares
```
  π_! r(x) ⟶ x           a ⟶ r π_!(a)
     ↓        ↓            ↓       ↓
     U   ⟶   1           1_U ⟶  r(U)
```
are pullback squares. The second one is used as follows: a left exact functor `F` on the slice sends
it to a pullback square, so `F` is determined by `F ∘ r` and the arrow `F(1_U) ⟶ F(r(U))`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

namespace SliceClassification

variable {X : SSet.{u}}

/-- Two edges with the same homotopy category classes on all sides bound a square. -/
theorem exists_square_of_comp_eq [X.Quasicategory] {x a b c : X _⦋0⦌} (xa : Edge x a)
    (xb : Edge x b) (ac : Edge a c) (bc : Edge b c)
    (h : homMk xa ≫ homMk ac = homMk xb ≫ homMk bc) :
    ∃ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsSquareWithSides s xa xb ac bc := by
  obtain ⟨s, h₁, h₂, h₃, h₄⟩ := DisjointCoproductPullback.exists_square_of_commuting_edges
    xa xb ac bc h
  exact ⟨s, h₁.symm, h₂.symm, h₃.symm, h₄.symm⟩

/-- The square of components of a natural transformation at an edge. -/
theorem isSquareWithSides_homotopy {K : SSet.{u}} {f g : K ⟶ X} (H : SSet.Homotopy f g)
    {x y : K _⦋0⦌} (e : Edge x y) :
    IsSquareWithSides ((SSet.yonedaEquiv.symm e.edge ▷ (Δ[1] : SSet.{u})) ≫ H.h)
      (e.map f) (homEdge H x) (homEdge H y) (e.map g) := by
  let k : (Δ[1] : SSet.{u}) ⟶ K := SSet.yonedaEquiv.symm e.edge
  have h₀ : k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
    have h := e.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
  have h₁ : k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
    have h := e.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
  have hend (i : Fin 2) : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
      (k ▷ (Δ[1] : SSet.{u})) ≫ H.h =
        lift (SSet.const (k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) (𝟙 _) ≫ H.h :=
    vertexEvaluation_whiskerRight _ k H.h
  have hside (i : Fin 2) : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      (k ▷ (Δ[1] : SSet.{u})) =
        k ≫ lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.comp_const]
  constructor
  · rw [← Category.assoc, hside, Category.assoc]
    refine (SSet.yonedaEquiv_symm_comp _ _).symm.trans (congrArg (k ≫ ·) ?_)
    exact H.h₀.symm
  · rw [hend, h₀]
    exact homEdge_yoneda _ _
  · rw [hend, h₁]
    exact homEdge_yoneda _ _
  · rw [← Category.assoc, hside, Category.assoc]
    refine (SSet.yonedaEquiv_symm_comp _ _).symm.trans (congrArg (k ≫ ·) ?_)
    exact H.h₁.symm

theorem _root_.HigherToposTheory.IsSquareWithSides.swap {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    {x a b c : X _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) :
    IsSquareWithSides ((β_ _ _).hom ≫ s) xb xa bc ac := by
  have h₀ (i : Fin 2) : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      (β_ (Δ[1] : SSet.{u}) Δ[1]).hom = lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) :=
    lift_braiding_hom ..
  have h₁ (i : Fin 2) : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) ≫
      (β_ (Δ[1] : SSet.{u}) Δ[1]).hom = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) :=
    lift_braiding_hom ..
  constructor
  · rw [← Category.assoc, h₀, h.top]
  · rw [← Category.assoc, h₁, h.left]
  · rw [← Category.assoc, h₁, h.right]
  · rw [← Category.assoc, h₀, h.bottom]

theorem _root_.HigherToposTheory.IsSquareWithSides.comp {Y : SSet.{u}}
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    {x a b c : X _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) (F : X ⟶ Y) :
    IsSquareWithSides (s ≫ F) (xa.map F) (xb.map F) (ac.map F) (bc.map F) := by
  have key {a b : X _⦋0⦌} (e : Edge a b) : SSet.yonedaEquiv.symm (e.map F).edge =
      SSet.yonedaEquiv.symm e.edge ≫ F := (SSet.yonedaEquiv_symm_comp _ _).symm
  constructor
  · exact (key _).trans ((congrArg (· ≫ F) h.left).trans (Category.assoc _ _ _))
  · exact (key _).trans ((congrArg (· ≫ F) h.top).trans (Category.assoc _ _ _))
  · exact (key _).trans ((congrArg (· ≫ F) h.bottom).trans (Category.assoc _ _ _))
  · exact (key _).trans ((congrArg (· ≫ F) h.right).trans (Category.assoc _ _ _))

/-- Right fibrations detect pullback squares. -/
theorem isPullbackSquare_iff_comp_rightFibration {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {F : C ⟶ D} (hF : IsRightFibration F)
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : IsPullbackSquare s ↔ IsPullbackSquare (s ≫ F) := by
  rw [← isLimitDiagram_faceSquareShapeIso_iff, hF.isLimitDiagram_iff_comp_faceCospan,
    Category.assoc, isLimitDiagram_faceSquareShapeIso_iff]

variable [X.Quasicategory] (U : X _⦋0⦌)

/-- The structure morphism of an object of the slice. -/
abbrev structEdge (a : (sliceOver U) _⦋0⦌) : Edge ((sliceProj U).app (op ⦋0⦌) a) U :=
  overVertexEdgeStruct U a

private theorem exists_eq_structEdge {w : X _⦋0⦌} (f : HomotopyCategory.mk w ⟶
    HomotopyCategory.mk U) : ∃ (a : (sliceOver U) _⦋0⦌) (h : (sliceProj U).app (op ⦋0⦌) a = w),
      eqToHom (congrArg HomotopyCategory.mk h) ≫ f = homMk (structEdge U a) := by
  obtain ⟨e, rfl⟩ := exists_homMk_eq f
  refine ⟨overcategoryVertex e, simplicialOvercategoryProjection_overcategoryVertex e, ?_⟩
  have key {a b c : X _⦋0⦌} (e : Edge a c) (e' : Edge b c) (h : a = b) (he : e.edge = e'.edge) :
      eqToHom (congrArg HomotopyCategory.mk h) ≫ homMk e' = homMk e := by
    subst h
    rw [Edge.ext he, eqToHom_refl, Category.id_comp]
  exact key _ _ (simplicialOvercategoryProjection_overcategoryVertex e)
    (overVertexEdgeStruct_overcategoryVertex e)

private theorem exists_sliceHom {a b : (sliceOver U) _⦋0⦌}
    (k : HomotopyCategory.mk ((sliceProj U).app (op ⦋0⦌) a) ⟶
      HomotopyCategory.mk ((sliceProj U).app (op ⦋0⦌) b))
    (h : k ≫ homMk (structEdge U b) = homMk (structEdge U a)) :
    ∃ e : Edge a b, homMk (e.map (sliceProj U)) = k := by
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨φ, hφ⟩ := (overHomotopyFunctor U).map_surjective
    (X := HomotopyCategory.mk a) (Y := HomotopyCategory.mk b) (Over.homMk k h)
  obtain ⟨e, rfl⟩ := exists_homMk_eq φ
  refine ⟨e, ?_⟩
  rw [overHomotopyFunctor_map_homMk] at hφ
  exact congrArg CommaMorphism.left hφ

section Counit

variable {r : X ⟶ sliceOver U} (η : AdjunctionUnitTransformation (sliceProj U) r)
  (ε : SSet.Homotopy (r ≫ sliceProj U) (𝟙 X))

/-- The counit `l r x ⟶ x` and the structure morphism of `r x` exhibit `l r x` as a product. -/
private theorem isHoProduct_structEdge_counit
    (hε : ∀ (a : (sliceOver U) _⦋0⦌) (x : X _⦋0⦌), Function.Bijective
      fun g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) x) ↦
        ((mapHomotopyCategory (sliceProj U)).map g ≫ homMk (homEdge ε x) :
          HomotopyCategory.mk ((sliceProj U).app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk x))
    (x : X _⦋0⦌) :
    IsHoProduct (homMk (structEdge U (r.app (op ⦋0⦌) x))) (homMk (homEdge ε x)) := by
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  let q := homMk (structEdge U (r.app (op ⦋0⦌) x))
  intro w
  constructor
  · intro k₁ k₂ h
    obtain ⟨a, rfl, ha⟩ := exists_eq_structEdge U (k₁ ≫ q)
    rw [eqToHom_refl, Category.id_comp] at ha
    obtain ⟨e₁, rfl⟩ := exists_sliceHom U k₁ ha
    obtain ⟨e₂, rfl⟩ := exists_sliceHom U k₂ ((congrArg Prod.fst h).symm.trans ha)
    exact congrArg (mapHomotopyCategory (sliceProj U)).map
      ((hε a x).1 (a₁ := homMk e₁) (a₂ := homMk e₂) (congrArg Prod.snd h))
  · rintro ⟨f, g⟩
    obtain ⟨a, rfl, ha⟩ := exists_eq_structEdge U f
    rw [eqToHom_refl, Category.id_comp] at ha
    obtain ⟨k, hk⟩ := (hε a x).2 g
    obtain ⟨e, rfl⟩ := exists_homMk_eq k
    exact ⟨homMk (e.map (sliceProj U)), Prod.ext ((overEdge_comp_homMk U e).trans ha.symm) hk⟩

/-- **Products in the slice and the counit.** Let `t` be a final object of `X`. The square
```
  l r x ⟶ x
    ↓      ↓
    U  ⟶ t
```
is a pullback square. -/
theorem isPullbackSquare_counit (hX : IsCartesianFibration (arrowEndpoint X 1))
    (hε : ∀ (a : (sliceOver U) _⦋0⦌) (x : X _⦋0⦌), Function.Bijective
      fun g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) x) ↦
        ((mapHomotopyCategory (sliceProj U)).map g ≫ homMk (homEdge ε x) :
          HomotopyCategory.mk ((sliceProj U).app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk x))
    {t : X _⦋0⦌} (ht : IsFinal X t) (x : X _⦋0⦌) (ut : Edge U t) (xt : Edge x t) :
    ∃ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsPullbackSquare s ∧
      IsSquareWithSides s (structEdge U (r.app (op ⦋0⦌) x)) (homEdge ε x) ut xt := by
  obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  obtain ⟨s, hs⟩ := exists_square_of_comp_eq (structEdge U (r.app (op ⦋0⦌) x)) (homEdge ε x) ut xt
    (ht'.hom_ext _ _)
  exact ⟨s, isPullbackSquare_of_isHoProduct hX hs ht
    (isHoProduct_structEdge_counit U ε hε x), hs⟩

/-- The naturality square of the counit at a morphism over `U` is a pullback square. -/
private theorem isPullbackSquare_counit_naturality
    (hX : IsCartesianFibration (arrowEndpoint X 1)) (hfin : ∃ t, IsFinal X t)
    (hε : ∀ (a : (sliceOver U) _⦋0⦌) (x : X _⦋0⦌), Function.Bijective
      fun g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) x) ↦
        ((mapHomotopyCategory (sliceProj U)).map g ≫ homMk (homEdge ε x) :
          HomotopyCategory.mk ((sliceProj U).app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk x))
    {x y : X _⦋0⦌} (e : Edge x y) :
    IsPullbackSquare ((SSet.yonedaEquiv.symm e.edge ▷ (Δ[1] : SSet.{u})) ≫ ε.h) := by
  obtain ⟨t, ht⟩ := hfin
  obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  obtain ⟨ut, -⟩ := exists_homMk_eq (ht'.from (HomotopyCategory.mk U))
  obtain ⟨yt, -⟩ := exists_homMk_eq (ht'.from (HomotopyCategory.mk y))
  obtain ⟨s, hs, hs'⟩ := isPullbackSquare_counit U ε hX hε ht y ut yt
  have h := (isSquareWithSides_homotopy ε e).swap
  rw [← isPullbackSquare_swap] at hs ⊢
  refine isPullbackSquare_of_comp_isHoProduct hX h hs'.swap hs ht ?_
  have hq : homMk (e.map (r ≫ sliceProj U)) ≫ homMk (structEdge U (r.app (op ⦋0⦌) y)) =
      homMk (structEdge U (r.app (op ⦋0⦌) x)) := overEdge_comp_homMk U (e.map r)
  exact hq ▸ (isHoProduct_structEdge_counit U ε hε x).symm

/-- **Units of slices are Cartesian.** The naturality square of the unit at any morphism of the
slice is a pullback square. -/
theorem isPullbackSquare_unit (hX : IsCartesianFibration (arrowEndpoint X 1))
    (hfin : ∃ t, IsFinal X t)
    (hηε : ∀ a : (sliceOver U) _⦋0⦌, (homMk ((homEdge η a).map (sliceProj U)) ≫
        homMk (homEdge ε ((sliceProj U).app (op ⦋0⦌) a)) :
      HomotopyCategory.mk ((sliceProj U).app (op ⦋0⦌) a) ⟶
        HomotopyCategory.mk ((sliceProj U).app (op ⦋0⦌) a)) = 𝟙 _)
    (hε : ∀ (a : (sliceOver U) _⦋0⦌) (x : X _⦋0⦌), Function.Bijective
      fun g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) x) ↦
        ((mapHomotopyCategory (sliceProj U)).map g ≫ homMk (homEdge ε x) :
          HomotopyCategory.mk ((sliceProj U).app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk x))
    {a b : (sliceOver U) _⦋0⦌} (e : Edge a b) :
    IsPullbackSquare ((SSet.yonedaEquiv.symm e.edge ▷ (Δ[1] : SSet.{u})) ≫ η.h) := by
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  rw [isPullbackSquare_iff_comp_rightFibration
    (isRightFibration_simplicialOvercategoryProjection _)]
  refine isPullbackSquare_of_comp_isIso hX ((isSquareWithSides_homotopy η e).comp (sliceProj U))
    (isSquareWithSides_homotopy ε (e.map (sliceProj U)))
    (isPullbackSquare_counit_naturality U ε hX hfin hε _) ?_ ?_
  · exact (hηε a).symm ▸ inferInstanceAs (IsIso (𝟙 _))
  · exact (hηε b).symm ▸ inferInstanceAs (IsIso (𝟙 _))

end Counit

end SliceClassification

end

end HigherToposTheory

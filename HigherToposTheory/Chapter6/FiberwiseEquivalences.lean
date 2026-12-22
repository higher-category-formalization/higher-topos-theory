module

public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.LargeSpaceSheaves
public import HigherToposTheory.Chapter7.PullbackSquareFibres

import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter3.PointedSpacesClassifier
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.SpacesEdgeTransport
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# Pullback stability, fiberwise equivalences, and pointwise equivalences of sheaves

This module provides the pullback, fiberwise, and pointwise equivalence criteria used in Steps 4–5
of [HTT Lemma 6.3.5.25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=648):

- `isPullbackSquare_comp_of_isLeftExact`: left-exact functors preserve pullback squares.
- `isPullbackSquare_swap_iff`: swapping the two factors of `Δ¹ ⊗ Δ¹` preserves pullback squares.
- `isIso_homMk_of_pullback_right_isIso`, `isIso_homMk_of_pullback_bottom_isIso`: in any
  quasicategory, the pullback of an equivalence is an equivalence.
- `IsPullbackSquare.exists_iso_apex`: two pullback squares over equivalent legs of the same target
  morphism have equivalent apexes, compatibly with the projections to the fixed leg.
- `isIso_homMk_pullback_comparison_of_leftExact`: pullback-pasting comparison for a left-exact
  functor `L : C ⟶ D`.
- `isIso_homMk_of_fiber_equivalences_spaces`: a morphism `φ : a ⟶ b` over `c` in `spaces` whose
  induced maps on homotopy fibers over every point of `c` are equivalences is an equivalence.
- `isIso_homMk_sheavesOn_iff`, `isIso_homMk_largeSpaceSheaves_iff`: a morphism in `Shv_C(X)` or
  `Shv_{Ŝ}(X)` is an equivalence iff its evaluation at every vertex `x : X` is an equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (IsFinal HasSimplicialHomotopyInverse arrowEndpoint)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Left exactness and symmetry of pullback squares -/

/-- A left-exact functor between ∞-categories preserves pullback squares. -/
theorem isPullbackSquare_comp_of_isLeftExact {C D : SSet.{u}} {F : C ⟶ D} (hF : IsLeftExact F)
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s) :
    IsPullbackSquare (s ≫ F) := by
  unfold IsPullbackSquare at hs ⊢
  rw [← Category.assoc]
  have hfin : (horn 2 (2 : Fin 3) : SSet.{u}).Finite :=
    inferInstanceAs (Λ[2, 2] : SSet.{u}).Finite
  exact hF.isLimitDiagram_postcomp hfin hs

/-- The coordinate-swap automorphism of the square `Δ¹ ⊗ Δ¹`. -/
def squareSwapIso : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≅ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
  β_ (Δ[1] : SSet.{u}) Δ[1]

private def swapCospanFunctor : CospanPoset.{u} ⥤ CospanPoset.{u} where
  obj x := ⟨⟨(x.down.1.2, x.down.1.1), by
    rcases x with ⟨⟨⟨i, j⟩, h⟩⟩
    intro h'
    exact h (Prod.ext (Prod.mk.inj h').2 (Prod.mk.inj h').1)⟩⟩
  map {x y} f := homOfLE (by
    have h : x.down ≤ y.down := ULift.up_le.1 (leOfHom f)
    exact ULift.up_le.2 ⟨h.2, h.1⟩)

private def swapSquareFunctor : SquarePoset.{u} ⥤ SquarePoset.{u} where
  obj x := ⟨(x.down.2, x.down.1)⟩
  map {x y} f := homOfLE (by
    have h : x.down ≤ y.down := ULift.up_le.1 (leOfHom f)
    exact ULift.up_le.2 ⟨h.2, h.1⟩)

private def swapCospanIso : (horn 2 (2 : Fin 3) : SSet.{u}) ≅ (horn 2 (2 : Fin 3) : SSet.{u}) :=
  horn22IsoNerveCospan ≪≫
    { hom := nerveMap swapCospanFunctor.{u}
      inv := nerveMap swapCospanFunctor.{u}
      hom_inv_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        refine CategoryTheory.Functor.ext (h_obj := fun k ↦ ?_)
          (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
        rcases x.obj k with ⟨⟨⟨i, j⟩, h⟩⟩; rfl
      inv_hom_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        refine CategoryTheory.Functor.ext (h_obj := fun k ↦ ?_)
          (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
        rcases x.obj k with ⟨⟨⟨i, j⟩, h⟩⟩; rfl } ≪≫
    horn22IsoNerveCospan.symm

set_option backward.isDefEq.respectTransparency false in
/-- Swapping the two coordinates of `Δ¹ ⊗ Δ¹` preserves and reflects pullback squares. -/
theorem isPullbackSquare_swap_iff {C : SSet.{u}} [C.Quasicategory]
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPullbackSquare (squareSwapIso.hom ≫ s) ↔ IsPullbackSquare s := by
  have hsqSwap : squareSwapIso.{u}.hom ≫ squareIsoNerve.{u}.hom =
      squareIsoNerve.{u}.hom ≫ nerveMap swapSquareFunctor.{u} := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
    exact CategoryTheory.Functor.ext (h_obj := fun _ ↦ rfl) (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
  have hcone : simplicialLeftConeFunctor.map swapCospanIso.{u}.hom ≫ horn22LeftConeIsoSquare.hom =
      horn22LeftConeIsoSquare.hom ≫ squareSwapIso.hom := by
    apply (cancel_mono squareIsoNerve.{u}.hom).1
    rw [Category.assoc, Category.assoc, hsqSwap]
    dsimp only [horn22LeftConeIsoSquare, swapCospanIso, Iso.trans_hom,
      Iso.symm_hom, Iso.prod_hom, Functor.mapIso_hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hleft : simplicialLeftConeFunctor.map
        (horn22IsoNerveCospan.{u}.hom ≫ nerveMap swapCospanFunctor.{u} ≫
          horn22IsoNerveCospan.{u}.inv) ≫
        simplicialJoinBifunctor.map (stdZeroIsoNerveDiscretePUnit.{u}.prod horn22IsoNerveCospan.{u}).hom =
        simplicialJoinBifunctor.map (stdZeroIsoNerveDiscretePUnit.{u}.prod horn22IsoNerveCospan.{u}).hom ≫
          simplicialJoinBifunctor.map (𝟙 _ ×ₘ nerveMap swapCospanFunctor.{u}) := by
      change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ _) ≫
        simplicialJoinBifunctor.map (stdZeroIsoNerveDiscretePUnit.{u}.hom ×ₘ horn22IsoNerveCospan.{u}.hom) =
        simplicialJoinBifunctor.map (stdZeroIsoNerveDiscretePUnit.{u}.hom ×ₘ horn22IsoNerveCospan.{u}.hom) ≫ _
      rw [← simplicialJoinBifunctor.map_comp, ← simplicialJoinBifunctor.map_comp]
      congr 1
      apply Prod.ext <;> simp
    rw [← Category.assoc, hleft, Category.assoc]
    congr 1
    have hposet : nerveMap (Join.mapPair (𝟭 (Discrete PUnit.{u + 1})) swapCospanFunctor.{u}) ≫
        joinCospanNerveIsoSquare.{u}.hom =
        joinCospanNerveIsoSquare.{u}.hom ≫ nerveMap swapSquareFunctor.{u} := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      refine CategoryTheory.Functor.ext (h_obj := fun k ↦ ?_)
        (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
      cases hxk : x.obj k with
      | left _ =>
        change (joinCospanNerveIsoSquare.hom.app d
          ((nerveMap (Join.mapPair (𝟭 _) swapCospanFunctor)).app d x)).obj k =
          swapSquareFunctor.obj ((joinCospanNerveIsoSquare.hom.app d x).obj k)
        simp [nerveMap, Join.mapPair, joinCospanNerveIsoSquare, joinRemoveBotNerveIso,
          swapCospanFunctor, swapSquareFunctor, hxk]
      | right c =>
        rcases c with ⟨⟨⟨i, j⟩, h⟩⟩
        change (joinCospanNerveIsoSquare.hom.app d
          ((nerveMap (Join.mapPair (𝟭 _) swapCospanFunctor)).app d x)).obj k =
          swapSquareFunctor.obj ((joinCospanNerveIsoSquare.hom.app d x).obj k)
        simp [nerveMap, Join.mapPair, joinCospanNerveIsoSquare, joinRemoveBotNerveIso,
          swapCospanFunctor, swapSquareFunctor, hxk]
    rw [Iso.inv_hom_id_assoc]
    rw [← hposet, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    have hnerve := LeanFormalizations.Quasicategories.nerveJoinIso_naturality
      (𝟭 (Discrete PUnit.{u + 1})) swapCospanFunctor.{u}
    have hid : nerveMap (𝟭 (Discrete PUnit.{u + 1})) = 𝟙 _ := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [hid] at hnerve
    exact hnerve.symm
  unfold IsPullbackSquare
  rw [← Category.assoc, ← hcone, Category.assoc]
  exact (isLimitDiagram_restrict_iff_of_op_cofinal
    (isCofinal_of_isIso (SSet.opFunctor.map swapCospanIso.{u}.hom)) _).symm

/-! ### Pullback of an equivalence -/

/-- The coordinatewise maximum map `Δ¹ ⊗ Δ¹ ⟶ Δ¹`. -/
private def maxSquare : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := TypeCat.ofHom fun p ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun k ↦ max (stdSimplex.asOrderHom p.1 k) (stdSimplex.asOrderHom p.2 k),
       fun _ _ hij ↦ max_le_max ((stdSimplex.asOrderHom p.1).monotone hij)
         ((stdSimplex.asOrderHom p.2).monotone hij)⟩)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro p
    apply stdSimplex.ext; intro k; rfl

private theorem isPullbackSquare_snd_edge {C : SSet.{u}} [C.Quasicategory]
    {a c : C _⦋0⦌} (ac : Edge a c) :
    IsPullbackSquare (snd (Δ[1] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm ac.edge) := by
  rw [← isPullbackSquare_swap_iff]
  have hswap : squareSwapIso.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm ac.edge =
      fst (Δ[1] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm ac.edge := by
    rw [← Category.assoc]; rfl
  rw [hswap]
  let s := fst (Δ[1] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm ac.edge
  have hcur : curry s = SSet.const (SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{u}) Δ[0] ≫
      SSet.yonedaEquiv.symm ac.edge))) := by
    apply uncurry_injective
    rw [uncurry_curry]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
    rfl
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  have hE : IsEquivalenceEdge (curry s) := by
    rw [hcur]
    exact isEquivalenceEdge_const _
  have hcart := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1)
    (SSet.Edge.mk' (SSet.yonedaEquiv (curry s)))).1 hE).1
  rw [SSet.Edge.mk'_edge, Equiv.symm_apply_apply] at hcart
  have hcart' : IsCartesianEdge (arrowEndpoint C 1) (curry s) := hcart
  rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry] at hcart'
  exact hcart'

private theorem edge_id_eq_const_comp {C : SSet.{u}} {a b : C _⦋0⦌} (e : Edge a b) :
    SSet.yonedaEquiv.symm (Edge.id a).edge =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ SSet.yonedaEquiv.symm e.edge ∧
    SSet.yonedaEquiv.symm (Edge.id b).edge =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ SSet.yonedaEquiv.symm e.edge := by
  constructor
  · apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
        SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2)) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [h0, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
    change C.σ 0 a = C.map (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2)).op e.edge
    rw [op_comp, C.map_comp]
    exact congrArg (C.σ 0) e.src_eq.symm
  · apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
        SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2)) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [h1, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
    change C.σ 0 b = C.map (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2)).op e.edge
    rw [op_comp, C.map_comp]
    exact congrArg (C.σ 0) e.tgt_eq.symm

private theorem isSquareWithSides_snd_edge {C : SSet.{u}} {a c : C _⦋0⦌} (ac : Edge a c) :
    IsSquareWithSides (snd (Δ[1] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm ac.edge)
      (Edge.id a) ac ac (Edge.id c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, CartesianMonoidalCategory.lift_snd]
    exact (edge_id_eq_const_comp ac).1
  · rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
  · rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
  · rw [← Category.assoc, CartesianMonoidalCategory.lift_snd]
    exact (edge_id_eq_const_comp ac).2

private theorem isSquareWithSides_maxSquare_edge {C : SSet.{u}} {b c : C _⦋0⦌} (bc : Edge b c) :
    IsSquareWithSides (maxSquare ≫ SSet.yonedaEquiv.symm bc.edge)
      bc bc (Edge.id c) (Edge.id c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ maxSquare = 𝟙 _ := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      apply stdSimplex.ext; intro j
      exact max_eq_left (Fin.zero_le _)
    rw [← Category.assoc, h, Category.id_comp]
  · have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ maxSquare = 𝟙 _ := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      apply stdSimplex.ext; intro j
      exact max_eq_right (Fin.zero_le _)
    rw [← Category.assoc, h, Category.id_comp]
  · have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ maxSquare =
        SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      apply stdSimplex.ext; intro j
      exact max_eq_left (Fin.le_last _)
    rw [← Category.assoc, h]
    exact (edge_id_eq_const_comp bc).2
  · have h : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ maxSquare =
        SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      apply stdSimplex.ext; intro j
      exact max_eq_right (Fin.le_last _)
    rw [← Category.assoc, h]
    exact (edge_id_eq_const_comp bc).2

/-- In any ∞-category, the pullback of an equivalence along an arbitrary morphism is an equivalence
(right side to left side). -/
theorem isIso_homMk_of_pullback_right_isIso {C : SSet.{u}} [C.Quasicategory]
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s)
    {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (hsides : IsSquareWithSides s xa xb ac bc) (hbc : IsIso (homMk bc)) :
    IsIso (homMk xa) := by
  have hiff := hs.isIso_homMk_iff (isPullbackSquare_snd_edge ac) hsides
    (isSquareWithSides_maxSquare_edge bc) (isSquareWithSides_snd_edge ac) hbc
    (by rw [HomotopyCategory.homMk_id]; infer_instance)
    (by rw [HomotopyCategory.homMk_id, Category.comp_id])
  exact hiff.2 (by rw [HomotopyCategory.homMk_id]; infer_instance)

/-- In any ∞-category, the pullback of an equivalence along an arbitrary morphism is an equivalence
(bottom side to top side). -/
theorem isIso_homMk_of_pullback_bottom_isIso {C : SSet.{u}} [C.Quasicategory]
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s)
    {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (hsides : IsSquareWithSides s xa xb ac bc) (hac : IsIso (homMk ac)) :
    IsIso (homMk xb) :=
  isIso_homMk_of_pullback_right_isIso ((isPullbackSquare_swap_iff s).2 hs) hsides.swap hac

/-! ### Uniqueness of pullback apexes up to equivalence -/

private theorem arrowVertex_ext' {C : SSet.{u}} {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (h : (arrowVertexEdge v).edge = (arrowVertexEdge w).edge) : v = w := by
  rw [arrowVertexEdge_edge_eq, arrowVertexEdge_edge_eq] at h
  exact (arrowVertexEquiv C).injective (SSet.yonedaEquiv.injective h)

/-- **Uniqueness of pullbacks up to equivalence.** Let `s₁` and `s₂` be pullback squares in an
∞-category `C` with the same right side `bc : b ⟶ c` and bottom sides `ac : a ⟶ c` and
`ac' : a' ⟶ c`. Given an equivalence `u : a ⟶ a'` such that `u ≫ ac' = ac` in `ho(C)`, there is
an equivalence `e : x ⟶ x'` between the pullback apexes commuting with the top projections
`xb : x ⟶ b` and `xb' : x' ⟶ b` in `ho(C)`. -/
theorem IsPullbackSquare.exists_iso_apex {C : SSet.{u}} [C.Quasicategory]
    {s₁ s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs₁ : IsPullbackSquare s₁) (hs₂ : IsPullbackSquare s₂)
    {x a b c x' a' : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {xa' : Edge x' a'} {xb' : Edge x' b} {ac' : Edge a' c}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₂ : IsSquareWithSides s₂ xa' xb' ac' bc)
    (u : Edge a a') (hu : IsIso (homMk u)) (hcomm : homMk u ≫ homMk ac' = homMk ac) :
    ∃ e : Edge x x', IsIso (homMk e) ∧ homMk e ≫ homMk xb' = homMk xb := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v₀, v₁, F₁, hF₁, h₁₀, h₁₁, h₁₂, h₁₃⟩ :=
    exists_edge_of_square h₁.left h₁.top h₁.bottom h₁.right
  obtain ⟨z₀, z₁, F₂, hF₂, h₂₀, h₂₁, h₂₂, h₂₃⟩ :=
    exists_edge_of_square h₂.left h₂.top h₂.bottom h₂.right
  obtain rfl : v₁ = z₁ := arrowVertex_ext' (h₁₃.symm.trans h₂₃)
  have hC₁ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₁.edge) := by
    rw [hF₁, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]; exact hs₁
  have hC₂ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₂.edge) := by
    rw [hF₂, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]; exact hs₂
  have hedge {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v w) (i : Fin 2) :
      SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C i =
        SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq hcomm
  obtain ⟨τ, hτ₀, hτ₁, hτp⟩ := hC₂.exists_triangle (SSet.yonedaEquiv.symm F₁.edge)
    (by rw [F₁.δ_zero_yonedaEquiv_symm, F₂.δ_zero_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm t.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, h₂₂, hedge])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁, h₁₂, hedge])
  let D : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C := stdSimplex.δ (2 : Fin 3) ≫ τ
  have hDc : IsCartesianEdge (arrowEndpoint C 1) D :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) τ
      (by rw [hτ₀]; exact hC₂)).2 (by rw [hτ₁]; exact hC₁)
  have hDp_edge : ((SSet.Edge.mk' (SSet.yonedaEquiv D)).map (arrowEndpoint C 1)).edge = u.edge := by
    rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp]
    dsimp only [D]
    rw [Category.assoc, hτp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₂]
  have hDp_iso : IsIso (homMk ((SSet.Edge.mk' (SSet.yonedaEquiv D)).map (arrowEndpoint C 1))) :=
    isIso_homMk_of_edge_eq u _ hDp_edge.symm hu
  have hD_iso : IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv D))) :=
    (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1) _).2
      ⟨by rwa [Edge.mk'_edge, Equiv.symm_apply_apply], hDp_iso⟩
  let τ₀ : C _⦋2⦌ := (arrowEndpoint C 0).app (op ⦋2⦌) (SSet.yonedaEquiv τ)
  have hτ₀_d0 : C.δ (0 : Fin 3) τ₀ = xb'.edge := by
    change C.δ 0 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτ₀, hedge, Equiv.apply_symm_apply, h₂₁]
  have hτ₀_d1 : C.δ (1 : Fin 3) τ₀ = xb.edge := by
    change C.δ 1 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτ₁, hedge, Equiv.apply_symm_apply, h₁₁]
  have hτ₀_d2 : C.δ (2 : Fin 3) τ₀ =
      ((SSet.Edge.mk' (SSet.yonedaEquiv D)).map (arrowEndpoint C 0)).edge := by
    change C.δ 2 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    change SSet.yonedaEquiv (D ≫ arrowEndpoint C 0) = _
    rw [SSet.yonedaEquiv_comp]; rfl
  let e : Edge x x' := Edge.mk (C.δ (2 : Fin 3) τ₀)
    (by
      have hsim := congrArg (fun f : C _⦋2⦌ ⟶ C _⦋0⦌ ↦ f τ₀)
        (SimplicialObject.δ_comp_δ (X := C) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl)
      change C.δ 1 (C.δ 2 τ₀) = C.δ 1 (C.δ 1 τ₀) at hsim
      rw [hsim, hτ₀_d1]; exact xb.src_eq)
    (by
      have hsim := congrArg (fun f : C _⦋2⦌ ⟶ C _⦋0⦌ ↦ f τ₀)
        (SimplicialObject.δ_comp_δ (X := C) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))
      change C.δ 0 (C.δ 2 τ₀) = C.δ 1 (C.δ 0 τ₀) at hsim
      rw [hsim, hτ₀_d0]; exact xb'.src_eq)
  have he_iso : IsIso (homMk e) := by
    have hm : IsIso (homMk ((SSet.Edge.mk' (SSet.yonedaEquiv D)).map (arrowEndpoint C 0))) := by
      change IsIso ((mapHomotopyCategory (arrowEndpoint C 0)).map
        (homMk (SSet.Edge.mk' (SSet.yonedaEquiv D))))
      infer_instance
    exact isIso_homMk_of_edge_eq _ e hτ₀_d2.symm hm
  have hcomp : Edge.CompStruct e xb' xb := Edge.CompStruct.mk τ₀ rfl hτ₀_d0 hτ₀_d1
  exact ⟨e, he_iso, HomotopyCategory.homMk_comp_homMk hcomp⟩

/-! ### Pullback-pasting comparison for a left-exact functor -/

/-- **Pullback-pasting comparison for a left-exact functor (Step 5 of HTT Lemma 6.3.5.25).** -/
theorem isIso_homMk_pullback_comparison_of_leftExact {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {L : C ⟶ D} (hL : IsLeftExact L)
    {s₀ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs₀ : IsPullbackSquare s₀)
    {p₀ tC fC gC : C _⦋0⦌} {p₀t : Edge p₀ tC} {p₀f : Edge p₀ fC} {tg : Edge tC gC} {fg : Edge fC gC}
    (h₀ : IsSquareWithSides s₀ p₀t p₀f tg fg) (htC : IsFinal C tC)
    {σ : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ D}
    (hright : IsPullbackSquare (rightSquareInclusion ≫ σ))
    (houter : IsPullbackSquare (outerSquareInclusion ≫ σ))
    {pD tD : D _⦋0⦌} (htD : IsFinal D tD)
    {pDt : Edge pD tD} {pDLf : Edge pD (L.app (op ⦋0⦌) fC)}
    {tDLg : Edge tD (L.app (op ⦋0⦌) gC)}
    (hleftSides : IsSquareWithSides (squareSwapIso.hom ≫ leftSquareInclusion ≫ σ)
      pDt pDLf tDLg (fg.map L))
    (hbot : ∀ u : Edge tD (L.app (op ⦋0⦌) tC),
      homMk u ≫ homMk (tg.map L) = homMk tDLg) :
    IsPullbackSquare (leftSquareInclusion ≫ σ) ∧
      ∃ e : Edge pD (L.app (op ⦋0⦌) p₀), IsIso (homMk e) ∧
        homMk e ≫ homMk (p₀f.map L) = homMk pDLf := by
  have hleft : IsPullbackSquare (leftSquareInclusion ≫ σ) :=
    (isPullbackSquare_left_iff_outer_of_right σ hright).2 houter
  refine ⟨hleft, ?_⟩
  have hLtC : IsFinal D (L.app (op ⦋0⦌) tC) := hL.isFinal_image htC
  obtain ⟨e_u, hu1, hu0⟩ := hLtC.exists_hom tD
  let u : Edge tD (L.app (op ⦋0⦌) tC) := Edge.mk e_u hu1 hu0
  have hu_iso : IsIso (homMk u) := by
    obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal tD).2 htD).isTerminal_homotopyCategory
    obtain ⟨t₂⟩ := ((SimplicialMap.isHFinal_iff_isFinal (L.app (op ⦋0⦌) tC)).2 hLtC).isTerminal_homotopyCategory
    exact isIso_of_isTerminal t₁ t₂ _
  have hLs₀ : IsPullbackSquare (s₀ ≫ L) := isPullbackSquare_comp_of_isLeftExact hL hs₀
  have hLs₀Sides : IsSquareWithSides (s₀ ≫ L) (p₀t.map L) (p₀f.map L) (tg.map L) (fg.map L) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, ← h₀.left,
        Equiv.apply_symm_apply]; rfl
    · apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, ← h₀.top,
        Equiv.apply_symm_apply]; rfl
    · apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, ← h₀.bottom,
        Equiv.apply_symm_apply]; rfl
    · apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, ← h₀.right,
        Equiv.apply_symm_apply]; rfl
  exact ((isPullbackSquare_swap_iff _).2 hleft).exists_iso_apex hLs₀ hleftSides hLs₀Sides u hu_iso
    (hbot u)

/-! ### Fiberwise equivalence detection in `spaces` -/

private theorem fibration_of_isPullback' {P A B S : SSet.{u}} {fst' : P ⟶ A} {snd' : P ⟶ B}
    {f : A ⟶ S} {g : B ⟶ S} (h : IsPullback fst' snd' f g) [HomotopicalAlgebra.Fibration f] :
    HomotopicalAlgebra.Fibration snd' :=
  (modelCategoryQuillen.fibration_iff _).2 (modelCategoryQuillen.J.rlp.of_isPullback h
    ((modelCategoryQuillen.fibration_iff f).1 inferInstance))

set_option backward.isDefEq.respectTransparency false in
/-- **Fiberwise equivalence detection in `spaces`.** Let `φ : a ⟶ b`, `p : a ⟶ c`, and `q : b ⟶ c`
be morphisms in `spaces.{u}` with `homMk φ ≫ homMk q = homMk p`. Suppose that for every point
`y` of `c`, there is a pasting prism `σ : Δ[2] ⊗ Δ[1] ⟶ spaces.{u}` whose right square computes
the homotopy fiber `fib_b` of `q` at `y` (over a final space `t` picking the component of `y`),
whose outer square computes the homotopy fiber `fib_a` of `p` at `y`, and whose left square has
right side `φ` and left side an equivalence `fib_a ⟶ fib_b`. Then `φ` is an equivalence in
`spaces.{u}`. -/
theorem isIso_homMk_of_fiber_equivalences_spaces {a b c : spaces.{u} _⦋0⦌}
    (φ : Edge a b) (p : Edge a c) (q : Edge b c)
    (_ : homMk φ ≫ homMk q = homMk p)
    (hfib : ∀ y : (spaces.vertexEquiv c).obj _⦋0⦌,
      ∃ (fibA fibB t : spaces.{u} _⦋0⦌) (_ : IsFinal spaces.{u} t)
        (σ : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u})
        (fAB : Edge fibA fibB) (fBt : Edge fibB t)
        (fAa : Edge fibA a) (fBb : Edge fibB b) (tc : Edge t c),
        IsPullbackSquare (rightSquareInclusion ≫ σ) ∧
          IsPullbackSquare (outerSquareInclusion ≫ σ) ∧
          IsSquareWithSides (leftSquareInclusion ≫ σ) fAB fAa fBb φ ∧
          IsSquareWithSides (rightSquareInclusion ≫ σ) fBt fBb tc q ∧
          IsIso (homMk fAB) ∧
          ∀ m, mapπ₀ (spacesHom tc).hom m = π₀.mk y) :
    IsIso (homMk φ) := by
  obtain ⟨A, rfl⟩ := spaces.vertexEquiv.symm.surjective a
  obtain ⟨B, rfl⟩ := spaces.vertexEquiv.symm.surjective b
  obtain ⟨C, rfl⟩ := spaces.vertexEquiv.symm.surjective c
  change Edge (spaces.ofKan A) (spaces.ofKan B) at φ
  change Edge (spaces.ofKan A) (spaces.ofKan C) at p
  change Edge (spaces.ofKan B) (spaces.ofKan C) at q
  obtain ⟨φh, rfl⟩ : ∃ φh : A ⟶ B, φ = spacesEdgeOfHom φh := ⟨_, (spacesEdgeOfHom_spacesHom φ).symm⟩
  obtain ⟨qh, rfl⟩ : ∃ qh : B ⟶ C, q = spacesEdgeOfHom qh := ⟨_, (spacesEdgeOfHom_spacesHom q).symm⟩
  have := A.property; have := B.property; have := C.property
  obtain ⟨R⟩ := KanFibrationReplacement.nonempty φh.hom
  have := R.kanComplex_obj
  let R' : KanCat.{u} := KanCat.of R.obj
  let i' : A ⟶ R' := ObjectProperty.homMk R.i
  let p' : R' ⟶ B := ObjectProperty.homMk R.p
  have hi_iso : IsIso (homMk (spacesEdgeOfHom i')) :=
    isIso_homMk_spacesEdgeOfHom i' R.hasSimplicialHomotopyInverse
  have hfac : homMk (spacesEdgeOfHom φh) =
      homMk (spacesEdgeOfHom i') ≫ homMk (spacesEdgeOfHom p') := by
    rw [← homMk_spacesEdgeOfHom_comp]
    congr 1; apply congrArg spacesEdgeOfHom; exact ObjectProperty.hom_ext _ R.fac.symm
  suffices hp'_iso : IsIso (homMk (spacesEdgeOfHom p')) by
    change IsIso (homMk (spacesEdgeOfHom φh))
    rw [hfac]; infer_instance
  refine isIso_homMk_of_contractible_fibres (spacesEdgeOfHom p') fun x ↦ ?_
  let y : C.obj _⦋0⦌ := qh.hom.app (op ⦋0⦌) x
  obtain ⟨fibA, fibB, t, ht, σ, fAB, fBt, fAa, fBb, tc, hR_pb, hO_pb, hLsides, hRsides, hfAB_iso, hy⟩ :=
    hfib (show (spaces.vertexEquiv (spaces.ofKan C)).obj _⦋0⦌ from y)
  have hL_pb : IsPullbackSquare (leftSquareInclusion ≫ σ) :=
    (isPullbackSquare_left_iff_outer_of_right σ hR_pb).2 hO_pb
  obtain ⟨FB, rfl⟩ := spaces.vertexEquiv.symm.surjective fibB
  obtain ⟨T, rfl⟩ := spaces.vertexEquiv.symm.surjective t
  have := FB.property; have := T.property
  obtain ⟨u, hu⟩ : ∃ u : FB ⟶ B, fBb = spacesEdgeOfHom u := ⟨_, (spacesEdgeOfHom_spacesHom fBb).symm⟩
  obtain ⟨tc_h, htc_h⟩ : ∃ tc_h : T ⟶ C, tc = spacesEdgeOfHom tc_h :=
    ⟨_, (spacesEdgeOfHom_spacesHom tc).symm⟩
  -- Step 1: Lift `x : * ⟶ B` to `x̃ : * ⟶ FB` with `π₀.mk (u(x̃)) = π₀.mk x`.
  obtain ⟨e_pt, he_pt1, he_pt0⟩ := ht.exists_hom (spaces.ofKan onePointSpace)
  let ptT : Edge (spaces.ofKan onePointSpace) (spaces.ofKan T) := Edge.mk e_pt he_pt1 he_pt0
  obtain ⟨ptT_h, hptT_h⟩ : ∃ ptT_h : onePointSpace ⟶ T, ptT = spacesEdgeOfHom ptT_h :=
    ⟨_, (spacesEdgeOfHom_spacesHom ptT).symm⟩
  have hpt_comm : homMk ptT ≫ homMk tc =
      homMk (spacesEdgeOfHom (pointHom x)) ≫ homMk (spacesEdgeOfHom qh) := by
    rw [hptT_h, htc_h]
    change homMk (spacesEdgeOfHom ptT_h) ≫ homMk (spacesEdgeOfHom tc_h) =
      homMk (spacesEdgeOfHom (pointHom x)) ≫ homMk (spacesEdgeOfHom qh)
    rw [← homMk_spacesEdgeOfHom_comp ptT_h tc_h, ← homMk_spacesEdgeOfHom_comp (pointHom x) qh]
    refine homMk_eq_of_π₀_mk_eq _ _ ?_
    rw [spacesHom_spacesEdgeOfHom, spacesHom_spacesEdgeOfHom]
    have h1 := hy (π₀.mk (ptT_h.hom.app (op ⦋0⦌) PUnit.unit))
    rw [htc_h, spacesHom_spacesEdgeOfHom] at h1
    exact h1.trans (by
      change π₀.mk (qh.hom.app (op ⦋0⦌) x) =
        π₀.mk (qh.hom.app (op ⦋0⦌) (B.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x))
      rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]; rfl)
  obtain ⟨χ, -, hχ_u⟩ := hR_pb.exists_hom hRsides.left hRsides.top hRsides.bottom hRsides.right
    (homMk ptT) (homMk (spacesEdgeOfHom (pointHom x))) hpt_comm
  obtain ⟨χe, hχe⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom χ
  obtain ⟨x_tilde_h, hx_tilde_h⟩ : ∃ x_tilde_h : onePointSpace ⟶ FB, χe = spacesEdgeOfHom x_tilde_h :=
    ⟨_, (spacesEdgeOfHom_spacesHom χe).symm⟩
  let x_tilde : FB.obj _⦋0⦌ := x_tilde_h.hom.app (op ⦋0⦌) PUnit.unit
  have hx_tilde_eq : x_tilde_h = pointHom x_tilde := eq_pointHom x_tilde_h
  have hu_xtilde : π₀.mk (u.hom.app (op ⦋0⦌) x_tilde) = π₀.mk x := by
    have hcomp_hom : homMk (spacesEdgeOfHom (pointHom x_tilde ≫ u)) =
        homMk (spacesEdgeOfHom (pointHom x)) := by
      rw [homMk_spacesEdgeOfHom_comp, ← hx_tilde_eq, ← hx_tilde_h]
      change homMk χe ≫ homMk (spacesEdgeOfHom u) = homMk (spacesEdgeOfHom (pointHom x))
      rw [hχe, ← hu]
      exact hχ_u
    have hπ := congrFun (mapπ₀_spacesHom_eq_of_homMk_eq hcomp_hom)
      (π₀.mk (PUnit.unit : onePointSpace.{u}.obj _⦋0⦌))
    rw [spacesHom_spacesEdgeOfHom, spacesHom_spacesEdgeOfHom, mapπ₀_mk, mapπ₀_mk] at hπ
    have h1 : (pointHom x_tilde ≫ u).hom.app (op ⦋0⦌) PUnit.unit =
        u.hom.app (op ⦋0⦌) x_tilde := by
      change u.hom.app (op ⦋0⦌) (FB.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x_tilde) = _
      rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]; rfl
    have h2 : (pointHom x).hom.app (op ⦋0⦌) PUnit.unit = x := by
      change B.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
      rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]; rfl
    exact (congrArg π₀.mk h1.symm).trans (hπ.trans (congrArg π₀.mk h2))
  -- Step 2: Pull back `R.p` along `u : FB ⟶ B` to get a trivial Kan fibration.
  have hQ := IsPullback.of_hasPullback u.hom R.p
  have : (pullback u.hom R.p).KanComplex := kanComplex_of_isPullback hQ.flip
  let q₁ : KanCat.of (pullback u.hom R.p) ⟶ FB := ObjectProperty.homMk (pullback.fst u.hom R.p)
  let q₂ : KanCat.of (pullback u.hom R.p) ⟶ R' := ObjectProperty.homMk (pullback.snd u.hom R.p)
  have h₂ := isSquareWithSides_strictKanSquareNerve φh i' (𝟙 B) p'
    ((Category.comp_id _).trans R.fac.symm)
  have h₃ := isSquareWithSides_strictKanSquareNerve q₁ q₂ u p' hQ.w
  have hq₁_iso : IsIso (homMk (spacesEdgeOfHom q₁)) := by
    refine (hL_pb.isIso_homMk_iff
      (isPullbackSquare_strictKanSquareNerve_of_fibration_bottom _ _ _ _ hQ)
      (hu ▸ hLsides) h₂ h₃ hi_iso
      (by rw [homMk_spacesEdgeOfHom_id]; infer_instance)
      (by rw [homMk_spacesEdgeOfHom_id, Category.comp_id])).1 hfAB_iso
  have hq₁_heq : HasSimplicialHomotopyInverse (pullback.fst u.hom R.p) := by
    rw [← isTruncatedKanMap_neg_two_iff, ← isTruncatedMorphism_spacesEdge_iff,
      spacesEdge_eq_spacesEdgeOfHom, isTruncatedMorphism_neg_two_iff_isIso]
    exact hq₁_iso
  have := fibration_of_isPullback' hQ.flip
  have hrlp := (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2
    (simplicialGeometricWeakEquivalences_of_homotopyInverse hq₁_heq)
  -- Step 3: The strict fiber of `R.p` over `u(x̃)` is a pullback of `q₁`, hence final in `spaces`.
  let ux : B.obj _⦋0⦌ := u.hom.app (op ⦋0⦌) x_tilde
  have hpu : (pointHom x_tilde).hom ≫ u.hom = (pointHom ux).hom := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    change u.hom.app d (FB.obj.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x_tilde) =
      B.obj.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (u.hom.app (op ⦋0⦌) x_tilde)
    exact (ConcreteCategory.congr_hom (u.hom.naturality _).symm x_tilde).symm
  have hux_pb := IsPullback.of_hasPullback (pointHom ux).hom R.p
  have : (pullback (pointHom ux).hom R.p).KanComplex := kanComplex_of_isPullback hux_pb.flip
  let Fx : KanCat.{u} := KanCat.of (pullback (pointHom ux).hom R.p)
  let fx₁ : Fx ⟶ onePointSpace := ObjectProperty.homMk (pullback.fst (pointHom ux).hom R.p)
  let fx₂ : Fx ⟶ R' := ObjectProperty.homMk (pullback.snd (pointHom ux).hom R.p)
  have hF_pb : IsPullback
      (pullback.lift (pullback.fst (pointHom ux).hom R.p ≫ (pointHom x_tilde).hom)
        (pullback.snd (pointHom ux).hom R.p) (by
          rw [Category.assoc, hpu, pullback.condition]) : Fx.obj ⟶ pullback u.hom R.p)
      (pullback.fst (pointHom ux).hom R.p) (pullback.fst u.hom R.p) (pointHom x_tilde).hom := by
    refine IsPullback.of_right (h₁₂ := pullback.snd u.hom R.p) (h₂₂ := u.hom) (v₁₃ := R.p) ?_
      (pullback.lift_fst _ _ _) hQ.flip
    rw [pullback.lift_snd, hpu]
    exact hux_pb.flip
  have hfx₁_rlp : (MorphismProperty.monomorphisms SSet.{u}).rlp fx₁.hom :=
    (MorphismProperty.monomorphisms SSet.{u}).rlp.of_isPullback hF_pb hrlp
  have hfx₁_iso : IsIso (homMk (spacesEdgeOfHom fx₁)) :=
    isIso_homMk_spacesEdgeOfHom fx₁
      (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hfx₁_rlp)
  have hFx_final : IsFinal spaces.{u} (spaces.ofKan Fx) :=
    (isTruncatedObject_neg_two_iff_isFinal _).1
      ((isTruncatedObject_iff_of_iso (asIso (homMk (spacesEdgeOfHom fx₁))) (-2)).2
        ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_onePointSpace))
  refine ⟨spaces.ofKan Fx, spaces.ofKan onePointSpace, hFx_final, isFinal_onePointSpace,
    strictKanSquareNerve fx₁.hom fx₂.hom (pointHom ux).hom p'.hom hux_pb.w,
    spacesEdgeOfHom fx₁, spacesEdgeOfHom fx₂, spacesEdgeOfHom (pointHom ux),
    isPullbackSquare_strictKanSquareNerve_of_fibration_bottom _ _ _ _ hux_pb,
    isSquareWithSides_strictKanSquareNerve fx₁ fx₂ (pointHom ux) p' hux_pb.w, fun m ↦ ?_⟩
  rw [spacesHom_spacesEdgeOfHom]
  have hm : m = π₀.mk (PUnit.unit : onePointSpace.{u}.obj _⦋0⦌) := by
    obtain ⟨z, rfl⟩ := π₀.mk_surjective m; rfl
  rw [hm, mapπ₀_mk]
  change π₀.mk (B.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op ux) = π₀.mk x
  rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
  exact hu_xtilde

/-! ### Pointwise equivalence detection in `Shv_C(X)` and `Shv_{Ŝ}(X)` -/

/-- An edge in `Shv_C(X)` is an equivalence if and only if its evaluation at every vertex `x` of
`X` is an equivalence in `C`. -/
theorem isIso_homMk_sheavesOn_iff {X C : SSet.{v}} [C.Quasicategory]
    {F G : (sheavesOn.{u} X C : SSet.{v}) _⦋0⦌}
    (e : (sheavesOn.{u} X C : SSet.{v}).Edge F G) :
    IsIso (homMk e) ↔ ∀ x : X _⦋0⦌, IsIso (homMk (e.map (sheavesOnEvaluation.{u} X C x))) := by
  let : ((ihom X.op).obj C).Quasicategory := functorSimplicialSet_quasicategory X.op C
  have hff : SimplicialMap.IsFullyFaithful (sheavesOn.{u} X C).ι :=
    isFullyFaithful_fullSubcategory_ι _
  obtain ⟨ff⟩ := hff.ordinary
  have hι_iff : IsIso (homMk e) ↔ IsIso (homMk (e.map (sheavesOn.{u} X C).ι)) := by
    constructor
    · intro h
      let : IsIso (homMk e) := h
      exact (mapHomotopyCategory (sheavesOn.{u} X C).ι).map_isIso (homMk e)
    · intro h
      let : IsIso ((mapHomotopyCategory (sheavesOn.{u} X C).ι).map (homMk e)) := h
      exact ff.isIso_of_isIso_map (homMk e)
  rw [hι_iff]
  have hpw := LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff
    (e.map (sheavesOn.{u} X C).ι)
  rw [hpw]
  constructor
  · intro h x
    have hx := h (opObjEquiv.symm x)
    exact isIso_homMk_of_edge_eq _ _ (by
      rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, sheavesOnEvaluation]
      rfl) hx
  · intro h y
    have hy := h (opObjEquiv y)
    exact isIso_homMk_of_edge_eq _ _ (by
      rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, sheavesOnEvaluation,
        Equiv.symm_apply_apply]
      rfl) hy

/-- An edge in `Shv_{Ŝ}(X)` is an equivalence if and only if its evaluation at every vertex `x` of
`X` is an equivalence in `largeSpaces.{u}`. -/
theorem isIso_homMk_largeSpaceSheaves_iff {X : SSet.{u + 1}}
    {F G : (largeSpaceSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    (e : (largeSpaceSheaves.{u} X : SSet.{u + 2}).Edge F G) :
    IsIso (homMk e) ↔ ∀ x : X _⦋0⦌,
      IsIso (homMk (e.map (largeSpaceSheavesEvaluation.{u} X x))) := by
  rw [isIso_homMk_sheavesOn_iff]
  constructor
  · intro h x; exact h (ULift.up x)
  · intro h x; exact h x.down

end

end HigherToposTheory

module

public import HigherToposTheory.Chapter7.FunctorToposLimitProduct
public import HigherToposTheory.Chapter7.RTopProductConeSquare

import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter7.FunctorToposLimitProduct
import all HigherToposTheory.Chapter7.RTopProductConeSquare
import all HigherToposTheory.Chapter7.ProperFilteredColimits
import all HigherToposTheory.Chapter7.SheafToposProducts

/-!
# The right square of the diagonal base-change rectangle is a pullback (HTT Remark 7.3.1.5)

For a geometric morphism `p : X ⟶ Y` of ∞-topoi and a small quasicategory `J`, HTT Remark 7.3.1.5
considers the rectangle in `RTop`

```
X  --δ-->  Fun(J, X)  --lim-->  X
|              |                |
p             p^J               p
v              v                v
Y  --δ-->  Fun(J, Y)  --lim-->  Y
```

and uses that its right square is a pullback. `ProperFilteredColimits` proves this when `J` admits
finite colimits. This file removes that hypothesis.

## Main results

* `categoricalEquivalences_geometricProductComparison_functorTopos`: for every small
  quasicategory `J`, every geometric morphism `π : X ⟶ S` to the ∞-topos of spaces and every
  ∞-topos `W`, composition with `π^J` and with the limit geometric morphism is a categorical
  equivalence `Fun_*(W, Fun(J, X)) ⟶ Fun_*(W, Fun(J, S)) × Fun_*(W, X)`.
* `isPullbackSquare_filteredBaseChange_rightSquare`: every square in `rTop` with the four edges
  of the right square above is a pullback square, for every small quasicategory `J`.
* `exists_cartesianFilteredBaseChangeRectangle`: for every small filtered quasicategory `J` there
  is a Cartesian rectangle in `rTop` with the printed boundary whose left square is left
  adjointable if and only if `p_*` preserves `J`-indexed colimits.

## Method

The limit functor is not an evaluation functor, so the strict square and the fibration used in
the finite-colimit case are not available. Instead the mapping ∞-category statement
(`FunctorToposLimitProduct.categoricalEquivalences_limitProductComparison`, transported along
`J ≅ ulift ((shrink J)ᵒᵖᵒᵖ)`) is fed to the product criterion of `RTopProductConeSquare`, which
needs neither. The passage from a base `Y` to the base `S` by pasting with a square over the
final ∞-topos is the argument of
`ProperFilteredColimits.isPullbackSquare_rightSquare_of_admitsFiniteColimits`, repeated here
with the new input.

The route (compare with the presheaf case of HTT Lemma 7.3.3.8 by a localization, without using
a final object of the index) was proposed by `u9lyfish` in
<https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3903#issuecomment-8129925798>.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial HasSimplicialHomotopyInverse quasicategory_ulift_iff leftCylinderEndpoint)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.FilteredDiagonalBaseChange
open HigherToposTheory.FilteredDiagonalBaseChangeComplete
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.PresheafToposProducts
open HigherToposTheory.PresheafProductTopoi
  (geometricPushforwardPostcomposition geometricPushforwardPostcomposition_ι)
open HigherToposTheory.CellLikePullback
open HigherToposTheory.ProperFilteredColimits
open HigherToposTheory.RTopProductConeSquare
open HigherToposTheory.SheafToposProducts
open HigherToposTheory.ClosedComplementSubtopos (IsGeometricMorphism geometricMorphisms)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.FunctorToposLimitProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- **Product comparison for diagram topoi with the limit leg (after HTT Lemma 7.3.3.8).** For
every small quasicategory `J`, every geometric morphism `π : X ⟶ S` and every ∞-topos `W`,
composition with `π^J : Fun(J, X) ⟶ Fun(J, S)` and with the limit geometric morphism
`Fun(J, X) ⟶ X` is a categorical equivalence
`Fun_*(W, Fun(J, X)) ⟶ Fun_*(W, Fun(J, S)) × Fun_*(W, X)`. -/
theorem categoricalEquivalences_geometricProductComparison_functorTopos
    {J : SSet.{u + 1}} [FunctorToTypes.Small.{u} J] [J.Quasicategory] {X W : SSet.{u + 1}}
    (π : GeometricMorphism.{u, u + 1} X spaces.{u}) (hW : IsInfinityTopos.{u, u + 1} W) :
    SSet.categoricalEquivalences
      (geometricProductComparison (functorGeometricMorphism π J)
        (limitGeometricMorphism π.sourceTopos J) W) := by
  let hX := π.sourceTopos
  let A : SSet.{u} := FunctorToTypes.shrink.{u, u + 1} J
  let eA : (SSet.uliftFunctor.{u + 1, u}).obj A ≅ J := IndAmbient.shrinkLiftIso.{u, u + 1} J
  have : A.Quasicategory := (quasicategory_ulift_iff A).1 (quasicategory_of_iso' eA)
  let C := A.op
  have : C.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let eOp : C.op ≅ A := SSet.opEquivalence.counitIso.app A
  let eJ : (SSet.uliftFunctor.{u + 1, u}).obj C.op ≅ J :=
    (SSet.uliftFunctor.{u + 1, u}).mapIso eOp ≪≫ eA
  let hJX := isInfinityTopos_functorSimplicialSet hX J
  let hJS := isInfinityTopos_functorSimplicialSet isInfinityTopos_spaces.{u} J
  let hPCX := isInfinityTopos_presheavesWith hX C
  let hPC := isInfinityTopos_presheavesWith isInfinityTopos_spaces.{u} C
  have : X.Quasicategory := hX.quasicategory_ambient
  have : (presheavesWith.{u + 1, u} X C).Quasicategory := hPCX.quasicategory_ambient
  have : (presheaves C).Quasicategory := hPC.quasicategory_ambient
  have : ((ihom J).obj X).Quasicategory := hJX.quasicategory_ambient
  have : ((ihom J).obj spaces.{u}).Quasicategory := hJS.quasicategory_ambient
  let eX : ((ihom J).obj X) ≅ presheavesWith.{u + 1, u} X C :=
    { hom := (pre eJ.hom).app X
      inv := (pre eJ.inv).app X
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← pre_map, eJ.inv_hom_id, pre_id]; rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← pre_map, eJ.hom_inv_id, pre_id]; rfl }
  let eS : ((ihom J).obj spaces.{u}) ≅ presheaves C :=
    { hom := (pre eJ.hom).app spaces.{u}
      inv := (pre eJ.inv).app spaces.{u}
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← pre_map, eJ.inv_hom_id, pre_id]; rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← pre_map, eJ.hom_inv_id, pre_id]; rfl }
  have hwTop : eX.hom ≫ presheavesPostcomp C π.pushforward =
      (ihom J).map π.pushforward ≫ eS.hom := ((pre eJ.hom).naturality π.pushforward).symm
  let φtop := functorGeometricMorphism π J
  let φleft := limitGeometricMorphism hX J
  have hφtop : IsGeometricPushforward φtop.pushforward :=
    ⟨φtop.inverseImage, φtop.adjunction, φtop.leftExact⟩
  have hφleft : IsGeometricPushforward φleft.pushforward :=
    ⟨φleft.inverseImage, φleft.adjunction, φleft.leftExact⟩
  have hpR : IsGeometricPushforward π.pushforward :=
    ⟨π.inverseImage, π.adjunction, π.leftExact⟩
  have heX : IsGeometricPushforward eX.hom := isGeometricPushforward_of_iso eX
  have heXinv : IsGeometricPushforward eX.inv := isGeometricPushforward_of_iso eX.symm
  have heS : IsGeometricPushforward eS.hom := isGeometricPushforward_of_iso eS
  let ℓ : presheavesWith.{u + 1, u} X C ⟶ X := eX.inv ≫ φleft.pushforward
  have hℓ : IsGeometricPushforward ℓ := heXinv.comp hφleft
  have hℓAdj : IsQuasicategoryLeftAdjoint
      (diagonalFunctor ((SSet.uliftFunctor.{u + 1, u}).obj C.op) X) ℓ := by
    have h := isQuasicategoryLeftAdjoint_comp (diagonalFunctor J X) eX.hom φleft.pushforward
      eX.inv φleft.adjunction (isQuasicategoryLeftAdjoint_of_iso eX)
    rwa [show diagonalFunctor J X ≫ eX.hom = diagonalFunctor _ X from
      diagonalFunctor_comp_pre eJ.hom X] at h
  have hI := categoricalEquivalences_limitProductComparison (C := C) hX hW hℓ hℓAdj hpR
  have hPost : IsGeometricPushforward (presheavesPostcomp C π.pushforward) :=
    isGeometricPushforward_presheavesPostcomp C hpR
  have hRel : geometricProductComparison φtop φleft W ≫
        (geometricPushforwardPostcomposition eS.hom heS W ⊗ₘ
          𝟙 (geometricMorphisms W X : SSet.{u + 1})) =
      geometricPushforwardPostcomposition eX.hom heX W ≫
        limitProductComparison C hX hℓ hpR W ≫
        (β_ (geometricMorphisms W X : SSet.{u + 1})
          (geometricMorphisms W (presheaves C) : SSet.{u + 1})).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst, braiding_hom_fst]
      dsimp only [geometricProductComparison, limitProductComparison]
      rw [lift_fst_assoc, lift_snd,
        geometricPushforwardPostcomposition_comp hφtop heS (hφtop.comp heS),
        geometricPushforwardPostcomposition_comp heX hPost (heX.comp hPost)]
      exact geometricPushforwardPostcomposition_congr hwTop.symm _ _
    · simp only [Category.assoc, tensorHom_snd, Category.comp_id, braiding_hom_snd]
      dsimp only [geometricProductComparison, limitProductComparison]
      rw [lift_snd, lift_fst,
        geometricPushforwardPostcomposition_comp heX hℓ (heX.comp hℓ)]
      exact geometricPushforwardPostcomposition_congr
        (by dsimp only [ℓ]; rw [Iso.hom_inv_id_assoc]) _ _
  have hIsoS : IsIso (geometricPushforwardPostcomposition eS.hom heS W) :=
    Iso.isIso_hom (geometricPushforwardPostcompositionIso (Y := W) eS)
  have hIsoX : IsIso (geometricPushforwardPostcomposition eX.hom heX W) :=
    Iso.isIso_hom (geometricPushforwardPostcompositionIso (Y := W) eX)
  refine SSet.categoricalEquivalences.of_postcomp _
    (geometricPushforwardPostcomposition eS.hom heS W ⊗ₘ
      𝟙 (geometricMorphisms W X : SSet.{u + 1}))
    (SSet.categoricalEquivalences.of_isIso _) ?_
  rw [hRel]
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _ hI (SSet.categoricalEquivalences.of_isIso _))

/-- For any square `σ` in `rTop` whose `(1, 1)`-corner is `spaces`, whose top edge is homotopic to
`functorGeometricMorphism π J`, and whose left edge is homotopic to `limitGeometricMorphism hX J`
(for any small quasicategory `J`), `σ` is a pullback square in `rTop`. -/
private theorem isPullbackSquare_of_homotopic_functorToposLimit_spaces
    {J : SSet.{u + 1}} [FunctorToTypes.Small.{u} J] [J.Quasicategory]
    {X : SSet.{u + 1}} (π : GeometricMorphism.{u, u + 1} X spaces.{u})
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (h11 : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = spacesRTopVertex.{u})
    (h00 : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) =
      toposVertex (isInfinityTopos_functorSimplicialSet π.sourceTopos J))
    (h10 : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) =
      toposVertex (isInfinityTopos_functorSimplicialSet isInfinityTopos_spaces.{u} J))
    (h01 : σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = toposVertex π.sourceTopos)
    (hTop : homMk (Edge.mk' (SSet.yonedaEquiv (squareTopEdge σ))) ≫
        eqToHom (congrArg HomotopyCategory.mk ((squareTopEdge_tgt_eq σ).trans h10)) =
      eqToHom (congrArg HomotopyCategory.mk ((squareTopEdge_src_eq σ).trans h00)) ≫
        homMk (rTopEdgeOfGM (functorGeometricMorphism π J)))
    (hLeft : homMk (Edge.mk' (SSet.yonedaEquiv (squareLeftEdge σ))) ≫
        eqToHom (congrArg HomotopyCategory.mk ((squareLeftEdge_tgt_eq σ).trans h01)) =
      eqToHom (congrArg HomotopyCategory.mk ((squareLeftEdge_src_eq σ).trans h00)) ≫
        homMk (rTopEdgeOfGM (limitGeometricMorphism π.sourceTopos J))) :
    IsPullbackSquare σ := by
  exact isPullbackSquare_of_geometricProductComparison_homMk (functorGeometricMorphism π J)
    (limitGeometricMorphism π.sourceTopos J)
    (fun hW ↦ categoricalEquivalences_geometricProductComparison_functorTopos π hW) σ
    (h11.symm ▸ isFinal_spaces_rTop.{u}) h00 h10 h01 hTop hLeft

/-- **Right-square pullback in `rTop.{u}` for every small shape (HTT Remark 7.3.1.5).**
Let `J : SSet.{u + 1}` be any `u`-small quasicategory and
`p : GeometricMorphism.{u, u + 1} X Y` any geometric morphism of ∞-topoi. Then **every** square
`σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}` whose sides are `(limitGeometricMorphism p.sourceTopos J,
limitGeometricMorphism p.targetTopos J, functorGeometricMorphism p J, p)` is a pullback square in
`rTop.{u}`. This removes the finite-colimit hypothesis of
`ProperFilteredColimits.isPullbackSquare_rightSquare_of_admitsFiniteColimits`. -/
theorem isPullbackSquare_filteredBaseChange_rightSquare
    {J : SSet.{u + 1}} [FunctorToTypes.Small.{u} J] [J.Quasicategory]
    {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hT : squareTopEdge σ = geometricMorphismEdge (limitGeometricMorphism p.sourceTopos J))
    (hB : squareBottomEdge σ = geometricMorphismEdge (limitGeometricMorphism p.targetTopos J))
    (hL : squareLeftEdge σ = geometricMorphismEdge (functorGeometricMorphism p J))
    (hR : squareRightEdge σ = geometricMorphismEdge p) :
    IsPullbackSquare σ := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  obtain ⟨πY⟩ := exists_geometricMorphism_spaces p.targetTopos
  let πX : GeometricMorphism.{u, u + 1} X spaces.{u} := p.comp πY
  obtain ⟨σY, hYT, hYB, hYL, hYR⟩ := exists_toposSquare_of_areHomotopic
    (limitGeometricMorphism p.targetTopos J)
    (functorGeometricMorphism πY J)
    πY
    (limitGeometricMorphism isInfinityTopos_spaces.{u} J)
    (areHomotopic_rightSquare πY J)
  let σT : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} := (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ
  let σYT : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} := (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σY
  have hShared : leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ σT =
      leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ σYT := by
    change squareRightEdge σT = squareLeftEdge σYT
    rw [(rTopSquare_swap_edges σ).2.2.2, (rTopSquare_swap_edges σY).2.2.1, hB, hYT]
  obtain ⟨V, hVL, hVR⟩ := exists_rectangle_of_squares σT σYT hShared
  -- 1. Right square `σYT` is a pullback square in `rTop.{u}`.
  have hY_top : squareTopEdge σYT = geometricMorphismEdge (functorGeometricMorphism πY J) :=
    (rTopSquare_swap_edges σY).1.trans hYL
  have hY_bot : squareBottomEdge σYT = geometricMorphismEdge πY :=
    (rTopSquare_swap_edges σY).2.1.trans hYR
  have hY_left : squareLeftEdge σYT =
      geometricMorphismEdge (limitGeometricMorphism p.targetTopos J) :=
    (rTopSquare_swap_edges σY).2.2.1.trans hYT
  obtain ⟨hY00, hY10⟩ := (rTopSquare_edge_vertices σYT (functorGeometricMorphism πY J)).1 hY_top
  obtain ⟨hY01, hY11⟩ := (rTopSquare_edge_vertices σYT πY).2 hY_bot
  have hRightPB : IsPullbackSquare (rightSquareInclusion ≫ V) := by
    rw [hVR]
    exact isPullbackSquare_of_homotopic_functorToposLimit_spaces πY σYT
      hY11 hY00 hY10 hY01
      (homMk_rTop_eq_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (squareTopEdge σYT)))
        (rTopEdgeOfGM (functorGeometricMorphism πY J)) (congrArg SSet.yonedaEquiv hY_top))
      (homMk_rTop_eq_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (squareLeftEdge σYT)))
        (rTopEdgeOfGM (limitGeometricMorphism p.targetTopos J)) (congrArg SSet.yonedaEquiv hY_left))
  -- 2. Outer square `outerSquareInclusion ≫ V` is a pullback square in `rTop.{u}`.
  let σO := outerSquareInclusion ≫ V
  have hX_top : squareTopEdge σT = geometricMorphismEdge (functorGeometricMorphism p J) :=
    (rTopSquare_swap_edges σ).1.trans hL
  have hX_bot : squareBottomEdge σT = geometricMorphismEdge p :=
    (rTopSquare_swap_edges σ).2.1.trans hR
  have hX_left : squareLeftEdge σT =
      geometricMorphismEdge (limitGeometricMorphism p.sourceTopos J) :=
    (rTopSquare_swap_edges σ).2.2.1.trans hT
  obtain ⟨hX00, _⟩ := (rTopSquare_edge_vertices σT (functorGeometricMorphism p J)).1 hX_top
  obtain ⟨hX01, _⟩ := (rTopSquare_edge_vertices σT p).2 hX_bot
  have hO_left : squareLeftEdge σO =
      geometricMorphismEdge (limitGeometricMorphism p.sourceTopos J) := by
    have hEq : squareLeftEdge σO = squareLeftEdge (leftSquareInclusion ≫ V) := by
      dsimp only [σO, squareLeftEdge]
      rw [← Category.assoc, ← Category.assoc, leftCylinderEndpoint_zero_comp_outer_eq_left]
    rw [hEq, hVL, hX_left]
  have hO00 : σO.app (op ⦋0⦌) (squareShapeVertex 0 0) =
      toposVertex (isInfinityTopos_functorSimplicialSet p.sourceTopos J) := by
    have hEq : σO.app (op ⦋0⦌) (squareShapeVertex 0 0) =
        (leftSquareInclusion ≫ V).app (op ⦋0⦌) (squareShapeVertex 0 0) := rfl
    rw [hEq, hVL, hX00]
  have hO01 : σO.app (op ⦋0⦌) (squareShapeVertex 0 1) = toposVertex p.sourceTopos := by
    have hEq : σO.app (op ⦋0⦌) (squareShapeVertex 0 1) =
        (leftSquareInclusion ≫ V).app (op ⦋0⦌) (squareShapeVertex 0 1) := rfl
    rw [hEq, hVL, hX01]
  have hO10 : σO.app (op ⦋0⦌) (squareShapeVertex 1 0) =
      toposVertex (isInfinityTopos_functorSimplicialSet isInfinityTopos_spaces.{u} J) := by
    have hEq : σO.app (op ⦋0⦌) (squareShapeVertex 1 0) =
        (rightSquareInclusion ≫ V).app (op ⦋0⦌) (squareShapeVertex 1 0) := rfl
    rw [hEq, hVR, hY10]
  have hO11 : σO.app (op ⦋0⦌) (squareShapeVertex 1 1) = spacesRTopVertex.{u} := by
    have hEq : σO.app (op ⦋0⦌) (squareShapeVertex 1 1) =
        (rightSquareInclusion ≫ V).app (op ⦋0⦌) (squareShapeVertex 1 1) := rfl
    rw [hEq, hVR, hY11]
  have hO_top_hom :
      homMk (Edge.mk' (SSet.yonedaEquiv (squareTopEdge σO))) ≫
        eqToHom (congrArg HomotopyCategory.mk ((squareTopEdge_tgt_eq σO).trans hO10)) =
      eqToHom (congrArg HomotopyCategory.mk ((squareTopEdge_src_eq σO).trans hO00)) ≫
        homMk (rTopEdgeOfGM (functorGeometricMorphism πX J)) := by
    let τTop : (Δ[2] : SSet.{u + 2}) ⟶ rTop.{u} := SSet.ι₀ ≫ V
    have hd2 : (rTop.{u} : SSet.{u + 2}).δ 2 (SSet.yonedaEquiv τTop) =
        (rTopEdgeOfGM (functorGeometricMorphism p J)).edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have h1 : stdSimplex.δ (2 : Fin 3) ≫ τTop = squareTopEdge (leftSquareInclusion ≫ V) := by
        dsimp only [τTop, squareTopEdge]
        rw [← Category.assoc, ← Category.assoc, δ_two_comp_ι₀_eq_leftSquare_top]
      rw [h1, hVL, hX_top]; rfl
    have hd0 : (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv τTop) =
        (rTopEdgeOfGM (functorGeometricMorphism πY J)).edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have h1 : stdSimplex.δ (0 : Fin 3) ≫ τTop = squareTopEdge (rightSquareInclusion ≫ V) := by
        dsimp only [τTop, squareTopEdge]
        rw [← Category.assoc, ← Category.assoc, δ_zero_comp_ι₀_eq_rightSquare_top]
      rw [h1, hVR, hY_top]; rfl
    have hd1 : (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv τTop) =
        SSet.yonedaEquiv (squareTopEdge σO) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have h1 : stdSimplex.δ (1 : Fin 3) ≫ τTop = squareTopEdge σO := by
        dsimp only [τTop, σO, squareTopEdge]
        rw [← Category.assoc, ← Category.assoc, δ_one_comp_ι₀_eq_outerSquare_top]
      rw [h1]
    let eO : Edge (toposVertex (isInfinityTopos_functorSimplicialSet p.sourceTopos J))
        (toposVertex (isInfinityTopos_functorSimplicialSet isInfinityTopos_spaces.{u} J)) :=
      Edge.mk (SSet.yonedaEquiv (squareTopEdge σO))
        ((squareTopEdge_src_eq σO).trans hO00)
        ((squareTopEdge_tgt_eq σO).trans hO10)
    have hCompO : homMk (rTopEdgeOfGM (functorGeometricMorphism p J)) ≫
        homMk (rTopEdgeOfGM (functorGeometricMorphism πY J)) = homMk eO :=
      HomotopyCategory.homMk_comp_homMk
        { simplex := SSet.yonedaEquiv τTop, d₂ := hd2, d₀ := hd0, d₁ := hd1 }
    have hCompGM : homMk (rTopEdgeOfGM (functorGeometricMorphism p J)) ≫
        homMk (rTopEdgeOfGM (functorGeometricMorphism πY J)) =
        homMk (rTopEdgeOfGM (functorGeometricMorphism πX J)) :=
      homMk_rTopEdgeOfGM_comp (functorGeometricMorphism p J) (functorGeometricMorphism πY J)
        (functorGeometricMorphism πX J) (by
          change AreHomotopic ((ihom J).map (p.pushforward ≫ πY.pushforward))
            ((ihom J).map p.pushforward ≫ (ihom J).map πY.pushforward)
          rw [Functor.map_comp]
          exact AreHomotopic.refl _)
    have heO_eq : homMk eO = homMk (rTopEdgeOfGM (functorGeometricMorphism πX J)) :=
      hCompO.symm.trans hCompGM
    rw [← heO_eq]
    exact homMk_rTop_eq_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (squareTopEdge σO))) eO rfl
  have hOuterPB : IsPullbackSquare (outerSquareInclusion ≫ V) :=
    isPullbackSquare_of_homotopic_functorToposLimit_spaces πX σO
      hO11 hO00 hO10 hO01 hO_top_hom
      (homMk_rTop_eq_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (squareLeftEdge σO)))
        (rTopEdgeOfGM (limitGeometricMorphism p.sourceTopos J)) (congrArg SSet.yonedaEquiv hO_left))
  have hLeftPB : IsPullbackSquare (leftSquareInclusion ≫ V) :=
    (isPullbackSquare_left_iff_outer_of_right V hRightPB).2 hOuterPB
  rw [hVL] at hLeftPB
  exact (isPullbackSquare_swap σ).1 hLeftPB

/-- **Cartesian base-change rectangle for every small filtered shape (HTT Remark 7.3.1.5).**
For every `u`-small filtered quasicategory `J` and every geometric morphism
`p : GeometricMorphism.{u, u + 1} X Y`, there exists a **Cartesian rectangle**
`R : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}` with the printed boundary edges whose left square is left
adjointable in `rTop.{u}` if and only if `p.pushforward` preserves `J`-indexed colimits. -/
theorem exists_cartesianFilteredBaseChangeRectangle
    {J : SSet.{u + 1}} [FunctorToTypes.Small.{u} J] [J.Quasicategory] (hJ : IsFiltered J)
    {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y) :
    ∃ R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      squareTopEdge (leftSquareInclusion ≫ R) =
        geometricMorphismEdge (diagonalGeometricMorphism p.sourceTopos J hJ) ∧
      squareBottomEdge (leftSquareInclusion ≫ R) =
        geometricMorphismEdge (diagonalGeometricMorphism p.targetTopos J hJ) ∧
      squareLeftEdge (leftSquareInclusion ≫ R) = geometricMorphismEdge p ∧
      squareRightEdge (leftSquareInclusion ≫ R) =
        geometricMorphismEdge (functorGeometricMorphism p J) ∧
      squareTopEdge (rightSquareInclusion ≫ R) =
        geometricMorphismEdge (limitGeometricMorphism p.sourceTopos J) ∧
      squareBottomEdge (rightSquareInclusion ≫ R) =
        geometricMorphismEdge (limitGeometricMorphism p.targetTopos J) ∧
      rectangleRightEdge R = geometricMorphismEdge p ∧
      IsCartesianRectangle R ∧
      (IsLeftAdjointableToposSquare (leftSquareInclusion ≫ R) ↔
        let : X.Quasicategory := p.sourceTopos.quasicategory
        let : Y.Quasicategory := p.targetTopos.quasicategory
        PreservesColimitsOfShape J p.pushforward) := by
  obtain ⟨R, hLT, hLB, hLL, hLR, hRT, hRB, hRR, -, hCartIff, hAdjIff⟩ :=
    exists_filteredBaseChangeRectangle p J hJ
  have hShared : squareLeftEdge (rightSquareInclusion ≫ R) =
      squareRightEdge (leftSquareInclusion ≫ R) := by
    dsimp only [squareLeftEdge, squareRightEdge, leftSquareInclusion, rightSquareInclusion,
      leftCylinderEndpoint]
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ R) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, SSet.const_comp]; congr 1
    · simp only [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd]
  have hRightPB : IsPullbackSquare (rightSquareInclusion ≫ R) :=
    isPullbackSquare_filteredBaseChange_rightSquare p (rightSquareInclusion ≫ R)
      hRT hRB (hShared.trans hLR) hRR
  exact ⟨R, hLT, hLB, hLL, hLR, hRT, hRB, hRR, hCartIff.2 hRightPB, hAdjIff⟩


end

end HigherToposTheory.FunctorToposLimitProduct

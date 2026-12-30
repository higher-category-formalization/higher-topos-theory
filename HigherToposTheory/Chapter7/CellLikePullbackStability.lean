module

public import HigherToposTheory.Chapter7.CellLikeFiberVsToposComparison
public import HigherToposTheory.Chapter7.CellLikePullback.FunctorToposPullbackSquare
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms

import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter6.SlicePullbackComparison
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter7.CellLikePullback.FunctorToposAlgebraicProduct
import HigherToposTheory.Chapter7.CellLikeProperMorphisms
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms

/-!
# Base-change stability of cell-like geometric morphisms (HTT Remark 7.3.6.8)

This module proves unconditionally
[HTT Remark 7.3.6.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=801)
(April 9, 2017, printed p. 783): cell-like geometric morphisms of ∞-topoi
(`CellLikeFiberVsToposComparison.IsToposCellLike ProperGeometricMorphisms.IsProperGeometricMorphism`)
are stable under pullback (base change) in `ProperGeometricMorphisms.rTop.{u}`.

## Proof outline

Given a pullback square `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}` with left vertical edge `p' : X' ⟶ Y'`
and right vertical edge `p : X ⟶ Y` where `p` is cell-like:

1. Properness of `p'` follows from HTT Proposition 7.3.1.6(3)
   (`ProperGeometricMorphisms.isProperGeometricMorphism_of_isPullbackSquare`).
2. Extracting the bottom edge `q : Y' ⟶ Y` of `σ`, `exists_essSurj_factorization_through_functorTopos`
   factors `q` up to homotopy as `r ≫ π_Y ~ q` through the initial-vertex evaluation
   `π_Y : Fun(K, Y) ⟶ Y` (where `K = U(Cᵒᵖ)` for a finite-limit presheaf presentation of `Y'`)
   with `mapHomotopyCategory r.inverseImage` essentially surjective.
3. By `isPullbackSquare_functorToposPullbackSquare`, the strict square
   `τ := functorToposPullbackSquare hc₁ p` with right vertical edge `p`, left vertical edge
   `pK := Fun(K, p)`, and bottom edge `π_Y` is a pullback square in `rTop.{u}`.
4. Lifting the base composition 2-simplex `r ≫ π_Y ~ q` against the target-Cartesian edge
   `horizontalArrowDiagram τ` via `exists_triangle_of_cartesian_last` yields a pasting rectangle
   `R : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}` with right square `τ`, outer square `σ`, and bottom-left edge `r`.
   By pullback pasting (`isPullbackSquare_left_iff_outer_of_right`), the left square `L` of `R` is
   a pullback square with left vertical `p'`, right vertical `pK`, and bottom `r`.
5. Since `pK` is proper (base change of `p` along `τ`) and has fully faithful inverse image
   (`isFullyFaithful_ihom_map`), its adjunction unit is an isomorphism on every object of
   `Fun(K, Y)`. Applying `CellLikeProperMorphisms.isIso_map_unit_app_iff_of_isPullbackSquare` to
   `L` shows that the unit of `p'^* ⊣ p'_*` is an isomorphism on every object in the essential
   image of `r^*`, hence on every object of `Y'` since `r^*` is essentially surjective.
6. By `IsQuasicategoryLeftAdjoint.isFullyFaithful_iff_isIso_unit`, `p'.inverseImage` is fully
   faithful, so `p'` is cell-like.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.CellLikeFiberVsToposComparison
  (HasFullyFaithfulInverseImage IsToposCellLike)
open HigherToposTheory.CellLikeProperMorphisms (isIso_map_unit_app_iff_of_isPullbackSquare)
open HigherToposTheory.CellLikePullback
  (evalAtInitialGeometricMorphism exists_essSurj_factorization_through_functorTopos
    functorToposGeometricMorphism functorToposPullbackSquare functorToposPullbackSquare_edges
    isInitial_ulift_op_of_isFinal' isPullbackSquare_functorToposPullbackSquare)
open HigherToposTheory.FilteredDiagonalBaseChange (isFullyFaithful_ihom_map)
open HigherToposTheory.ProperGeometricMorphisms
  (IsProperGeometricMorphism geometricMorphismEdge geometricMorphismEdge_ι
    isProperGeometricMorphism_of_isPullbackSquare rTop squareBottomEdge squareLeftEdge
    squareRightEdge squareTopEdge toposVertex quasicategory_rTop)
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint quasicategory_ulift_iff)
open scoped Simplicial

universe u

namespace HigherToposTheory.CellLikePullbackStability

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Private helpers for edges and 2-simplices in `rTop.{u}` -/

private theorem δ_yonedaEquiv {Z : SSet.{u + 2}} (e : (Δ[1] : SSet.{u + 2}) ⟶ Z) (i : Fin 2) :
    Z.δ i (SSet.yonedaEquiv e) = SSet.yonedaEquiv (stdSimplex.δ i ≫ e) := by
  have h := ConcreteCategory.congr_hom (e.naturality (SimplexCategory.δ i).op)
    (stdSimplex.objMk OrderHom.id)
  exact h.symm

private theorem exists_geometricMorphism_of_edge {X Y : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u})
    (hSrc : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const (toposVertex hX))
    (hTgt : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const (toposVertex hY)) :
    ∃ q : GeometricMorphism.{u, u + 1} X Y, e = geometricMorphismEdge q := by
  let s : (rTop.{u} : SSet.{u + 2}) _⦋1⦌ := SSet.yonedaEquiv e
  have hs_src : (rTop.{u} : SSet.{u + 2}).δ 1 s = toposVertex hX := by
    rw [δ_yonedaEquiv, hSrc, SSet.yonedaEquiv_const]
  have hs_tgt : (rTop.{u} : SSet.{u + 2}).δ 0 s = toposVertex hY := by
    rw [δ_yonedaEquiv, hTgt, SSet.yonedaEquiv_const]
  have hA : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 s.1) =
      ProperGeometricMorphisms.toSmallQuasicategory hX := by
    have h1 : (largeCatInfinity.{u}).δ 1 s.1 = (toposVertex hX).1 :=
      congrArg Subtype.val hs_src
    rw [h1]
    exact Equiv.apply_symm_apply _ _
  have hB : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 s.1) =
      ProperGeometricMorphisms.toSmallQuasicategory hY := by
    have h1 : (largeCatInfinity.{u}).δ 0 s.1 = (toposVertex hY).1 :=
      congrArg Subtype.val hs_tgt
    rw [h1]
    exact Equiv.apply_symm_apply _ _
  have hex : ∀ (A B : SmallQuasicategory.{u + 1}),
      catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 s.1) = A →
      catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 s.1) = B →
      ∃ q : GeometricMorphism.{u, u + 1} A.1 B.1,
        ((catInfinity.edgeEquiv.{u + 1} A B).symm q.pushforward).val = SSet.yonedaEquiv.symm s.1 := by
    intro A B hA' hB'
    subst hA' hB'
    obtain ⟨q, hq⟩ := ProperGeometricMorphisms.isGeometricMorphismEdge_of_mem_rTop s
    refine ⟨q, ?_⟩
    rw [hq]
    exact congrArg Subtype.val ((catInfinity.edgeEquiv.{u + 1} _ _).symm_apply_apply
      (ProperGeometricMorphisms.coherentEdgeOfSimplex s.1))
  obtain ⟨q, hq⟩ := hex _ _ hA hB
  refine ⟨q, ?_⟩
  apply (cancel_mono rTop.{u}.ι).1
  rw [geometricMorphismEdge_ι]
  have heι : e ≫ rTop.{u}.ι = SSet.yonedaEquiv.symm s.1 := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [heι, ← hq]

private theorem geometricMorphismEdge_endpoints {X Y : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) :
    stdSimplex.δ (1 : Fin 2) ≫ geometricMorphismEdge p = SSet.const (toposVertex p.sourceTopos) ∧
    stdSimplex.δ (0 : Fin 2) ≫ geometricMorphismEdge p = SSet.const (toposVertex p.targetTopos) := by
  obtain ⟨h₁, h₀, -⟩ := ProperGeometricMorphisms.edgeFunctor_geometricMorphismEdge p
  constructor
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, ← δ_yonedaEquiv]
    apply Subtype.ext
    apply catInfinity.vertexEquiv.{u + 1}.injective
    have hι : (SSet.yonedaEquiv (geometricMorphismEdge p)).1 =
        SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.{u}.ι) := by
      rw [SSet.yonedaEquiv_comp]; rfl
    change catInfinity.vertexEquiv.{u + 1}
      ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (geometricMorphismEdge p)).1) = _
    rw [hι, h₁]
    exact (Equiv.apply_symm_apply _ _).symm
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, ← δ_yonedaEquiv]
    apply Subtype.ext
    apply catInfinity.vertexEquiv.{u + 1}.injective
    have hι : (SSet.yonedaEquiv (geometricMorphismEdge p)).1 =
        SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.{u}.ι) := by
      rw [SSet.yonedaEquiv_comp]; rfl
    change catInfinity.vertexEquiv.{u + 1}
      ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (geometricMorphismEdge p)).1) = _
    rw [hι, h₀]
    exact (Equiv.apply_symm_apply _ _).symm

private theorem exists_rTop_twoSimplex_of_areHomotopic {X Y Z : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} X Y)
    (g : GeometricMorphism.{u, u + 1} Y Z)
    (h : GeometricMorphism.{u, u + 1} X Z)
    (H : AreHomotopic (f.pushforward ≫ g.pushforward) h.pushforward) :
    ∃ α : (Δ[2] : SSet.{u + 2}) ⟶ rTop.{u},
      stdSimplex.δ (2 : Fin 3) ≫ α = geometricMorphismEdge f ∧
      stdSimplex.δ (0 : Fin 3) ≫ α = geometricMorphismEdge g ∧
      stdSimplex.δ (1 : Fin 3) ≫ α = geometricMorphismEdge h := by
  let CX := ProperGeometricMorphisms.toSmallQuasicategory f.sourceTopos
  let CY := ProperGeometricMorphisms.toSmallQuasicategory g.sourceTopos
  let CZ := ProperGeometricMorphisms.toSmallQuasicategory h.targetTopos
  obtain ⟨τ, hτ2, hτ0, hτ1⟩ := ProperGeometricMorphisms.exists_twoSimplex_of_areHomotopic
    (C₀ := CX) (C₁ := CY) (C₂ := CZ)
    (f := f.pushforward) (g := g.pushforward) (h := h.pushforward) H.symm
  have hrange : Subcomplex.range τ ≤ rTop.{u} := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact ProperGeometricMorphisms.mem_rTop_twoSimplex_of_edges
      (A := CX) (B := CY) (D := CZ) τ f g h hτ2 hτ0 hτ1
  let α : (Δ[2] : SSet.{u + 2}) ⟶ rTop.{u} := Subcomplex.lift τ hrange
  have hα : α ≫ rTop.{u}.ι = τ := Subcomplex.lift_ι τ hrange
  refine ⟨α, ?_, ?_, ?_⟩
  · apply (cancel_mono rTop.{u}.ι).1
    rw [Category.assoc, hα, hτ2, geometricMorphismEdge_ι]
  · apply (cancel_mono rTop.{u}.ι).1
    rw [Category.assoc, hα, hτ0, geometricMorphismEdge_ι]
  · apply (cancel_mono rTop.{u}.ι).1
    rw [Category.assoc, hα, hτ1, geometricMorphismEdge_ι]

private theorem squareLeftEdge_leftSquareInclusion (R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
    squareLeftEdge (leftSquareInclusion ≫ R) = squareLeftEdge (outerSquareInclusion ≫ R) := by
  dsimp only [squareLeftEdge, leftSquareInclusion, outerSquareInclusion]
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ R) ?_
  apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
    apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

private theorem squareRightEdge_leftSquareInclusion (R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
    squareRightEdge (leftSquareInclusion ≫ R) = squareLeftEdge (rightSquareInclusion ≫ R) := by
  dsimp only [squareRightEdge, squareLeftEdge, leftSquareInclusion, rightSquareInclusion]
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ R) ?_
  apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
    apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

private theorem δ_one_squareTopEdge (S : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
    stdSimplex.δ (1 : Fin 2) ≫ squareTopEdge S = stdSimplex.δ (1 : Fin 2) ≫ squareLeftEdge S := by
  dsimp only [squareTopEdge, squareLeftEdge]
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ S) ?_
  apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
    apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

private theorem δ_zero_squareTopEdge (S : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
    stdSimplex.δ (0 : Fin 2) ≫ squareTopEdge S = stdSimplex.δ (1 : Fin 2) ≫ squareRightEdge S := by
  dsimp only [squareTopEdge, squareRightEdge]
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ S) ?_
  apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
    apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

/-! ### Main theorem: HTT Remark 7.3.6.8 -/

/-- **Inverse-image clause of HTT Remark 7.3.6.8.** In any pullback square in `rTop.{u}` whose
right vertical edge `p : X ⟶ Y` is cell-like (`IsToposCellLike IsProperGeometricMorphism p`), the
left vertical edge `p' : X' ⟶ Y'` has fully faithful inverse image. -/
theorem hasFullyFaithfulInverseImage_of_isPullbackSquare {X' Y' X Y : SSet.{u + 1}}
    {p' : GeometricMorphism.{u, u + 1} X' Y'} {p : GeometricMorphism.{u, u + 1} X Y}
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hσ : IsPullbackSquare σ)
    (hLeft : squareLeftEdge σ = geometricMorphismEdge p')
    (hRight : squareRightEdge σ = geometricMorphismEdge p)
    (hp : IsToposCellLike IsProperGeometricMorphism p) :
    HasFullyFaithfulInverseImage p' := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let : ((ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : X'.Quasicategory := p'.sourceTopos.quasicategory
  let : Y'.Quasicategory := p'.targetTopos.quasicategory
  let : X.Quasicategory := p.sourceTopos.quasicategory
  let : Y.Quasicategory := p.targetTopos.quasicategory
  -- Step 1: Extract the bottom geometric morphism `q : Y' ⟶ Y` of `σ`
  have hBotSrc : stdSimplex.δ (1 : Fin 2) ≫ squareBottomEdge σ =
      SSet.const (toposVertex p'.targetTopos) := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ squareBottomEdge σ =
        stdSimplex.δ (0 : Fin 2) ≫ squareLeftEdge σ := by
      dsimp only [squareBottomEdge, squareLeftEdge]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
        apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
    rw [h1, hLeft]
    exact (geometricMorphismEdge_endpoints p').2
  have hBotTgt : stdSimplex.δ (0 : Fin 2) ≫ squareBottomEdge σ =
      SSet.const (toposVertex p.targetTopos) := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ squareBottomEdge σ =
        stdSimplex.δ (0 : Fin 2) ≫ squareRightEdge σ := by
      dsimp only [squareBottomEdge, squareRightEdge]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
        apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
    rw [h1, hRight]
    exact (geometricMorphismEdge_endpoints p).2
  obtain ⟨q, hBot⟩ := exists_geometricMorphism_of_edge p'.targetTopos p.targetTopos
    (squareBottomEdge σ) hBotSrc hBotTgt
  -- Step 2: Factor `q` as `r ≫ π_Y ~ q` with `r^*` essentially surjective
  obtain ⟨C, hCq, hCfin, c₁, hc₁, r, hr_es, hr_push⟩ :=
    exists_essSurj_factorization_through_functorTopos q
  let : C.Quasicategory := hCq
  let K := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let k₀ : K _⦋0⦌ := ULift.up (opObjEquiv.symm c₁)
  let : K.Quasicategory := (quasicategory_ulift_iff C.op).2 quasicategory_op
  let : FunctorToTypes.Small.{u} K := fun _ ↦ small_of_injective ULift.down_injective
  have hk₀ := isInitial_ulift_op_of_isFinal' hc₁
  let πY : GeometricMorphism.{u, u + 1} ((ihom K).obj Y) Y :=
    evalAtInitialGeometricMorphism p.targetTopos hk₀
  let pK : GeometricMorphism.{u, u + 1} ((ihom K).obj X) ((ihom K).obj Y) :=
    functorToposGeometricMorphism p K
  -- Step 3: Build the right pullback square `τ` and base composition triangle `α`
  let τ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} := functorToposPullbackSquare hc₁ p
  have hτ : IsPullbackSquare τ := isPullbackSquare_functorToposPullbackSquare hCfin hc₁ p
  have hτ_edges := functorToposPullbackSquare_edges hc₁ p
  have hτ_bot : squareBottomEdge τ = geometricMorphismEdge πY := hτ_edges.2.1
  have hτ_left : squareLeftEdge τ = geometricMorphismEdge pK := hτ_edges.2.2.1
  have hτ_right : squareRightEdge τ = geometricMorphismEdge p := hτ_edges.2.2.2
  obtain ⟨α, hα2, hα0, hα1⟩ := exists_rTop_twoSimplex_of_areHomotopic r πY q hr_push
  -- Step 4: Paste `σ` (outer) and `τ` (right) along `α` via `exists_triangle_of_cartesian_last`
  let G_out := horizontalArrowDiagram σ
  let G_rgt := horizontalArrowDiagram τ
  have hUncurryHoriz : ∀ (S : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}),
      uncurry (horizontalArrowDiagram S) = (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ S := fun S ↦ by
    have h := congrArg ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ ·) (uncurry_horizontalArrowDiagram S)
    simpa [← Category.assoc] using h
  have hG_rgt_cart : IsCartesianEdge (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1) G_rgt := by
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, hUncurryHoriz τ, isPullbackSquare_swap]
    exact hτ
  have hTarget : stdSimplex.δ (0 : Fin 2) ≫ G_out = stdSimplex.δ (0 : Fin 2) ≫ G_rgt := by
    apply uncurry_injective
    apply (cancel_epi (β_ (Δ[0] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom).1
    have hside : ∀ (S : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}),
        (β_ (Δ[0] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom ≫
          uncurry (stdSimplex.δ (0 : Fin 2) ≫ horizontalArrowDiagram S) =
          snd (Δ[0] : SSet.{u + 2}) Δ[1] ≫ squareRightEdge S := by
      intro S
      rw [← horizontalArrowDiagram_comp, uncurry_horizontalArrowDiagram]
      dsimp only [squareRightEdge]
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
        apply stdSimplex.ext; intro k
        change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (a.down.toOrderHom k) = 1
        have ha : a.down.toOrderHom k = 0 := Fin.eq_zero _
        rw [ha]; rfl
      · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl
    rw [hside σ, hside τ, hRight, hτ_right]
  have hEval1 : ∀ (S : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}),
      horizontalArrowDiagram S ≫
        arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1 = squareBottomEdge S := by
    intro S
    change horizontalArrowDiagram S ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) (rTop.{u} : SSet.{u + 2}) = _
    rw [comp_evalAtVertex, hUncurryHoriz S]
    dsimp only [squareBottomEdge]
    rw [← Category.assoc]
    refine congrArg (· ≫ S) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have h1 : stdSimplex.δ (1 : Fin 3) ≫ α = G_out ≫ arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1 := by
    rw [hEval1 σ, hBot, hα1]
  have h0 : stdSimplex.δ (0 : Fin 3) ≫ α = G_rgt ≫ arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1 := by
    rw [hEval1 τ, hτ_bot, hα0]
  obtain ⟨T, hT1, hT0, hTp⟩ := exists_triangle_of_cartesian_last hG_rgt_cart hTarget α h1 h0
  let R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
    (β_ (Δ[2] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom ≫ uncurry T
  have hR_horiz : horizontalArrowDiagram R = T := by
    apply uncurry_injective
    apply (cancel_epi (β_ (Δ[2] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom).1
    exact uncurry_horizontalArrowDiagram R
  have hR_right : rightSquareInclusion ≫ R = τ := by
    have he : horizontalArrowDiagram (rightSquareInclusion ≫ R) = G_rgt := by
      change horizontalArrowDiagram
        ((stdSimplex.δ (0 : Fin 3) ▷ (Δ[1] : SSet.{u + 2})) ≫ R) = G_rgt
      rw [horizontalArrowDiagram_comp, hR_horiz, hT0]
    rw [← uncurry_horizontalArrowDiagram (rightSquareInclusion ≫ R), he,
      uncurry_horizontalArrowDiagram]
  have hR_outer : outerSquareInclusion ≫ R = σ := by
    have he : horizontalArrowDiagram (outerSquareInclusion ≫ R) = G_out := by
      change horizontalArrowDiagram
        ((stdSimplex.δ (1 : Fin 3) ▷ (Δ[1] : SSet.{u + 2})) ≫ R) = G_out
      rw [horizontalArrowDiagram_comp, hR_horiz, hT1]
    rw [← uncurry_horizontalArrowDiagram (outerSquareInclusion ≫ R), he,
      uncurry_horizontalArrowDiagram]
  let L : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} := leftSquareInclusion ≫ R
  have hL : IsPullbackSquare L :=
    (isPullbackSquare_left_iff_outer_of_right R (hR_right.symm ▸ hτ)).2 (hR_outer.symm ▸ hσ)
  -- Identify the four edges of the left pullback square `L`
  have hL_left : squareLeftEdge L = geometricMorphismEdge p' := by
    rw [show L = leftSquareInclusion ≫ R from rfl, squareLeftEdge_leftSquareInclusion R,
      hR_outer, hLeft]
  have hL_right : squareRightEdge L = geometricMorphismEdge pK := by
    rw [show L = leftSquareInclusion ≫ R from rfl, squareRightEdge_leftSquareInclusion R,
      hR_right, hτ_left]
  have hL_bot : squareBottomEdge L = geometricMorphismEdge r := by
    rw [← hEval1 L]
    have hLh : horizontalArrowDiagram L = stdSimplex.δ (2 : Fin 3) ≫ T := by
      change horizontalArrowDiagram
        ((stdSimplex.δ (2 : Fin 3) ▷ (Δ[1] : SSet.{u + 2})) ≫ R) = _
      rw [horizontalArrowDiagram_comp, hR_horiz]
    rw [hLh, Category.assoc, hTp, hα2]
  have hL_topSrc : stdSimplex.δ (1 : Fin 2) ≫ squareTopEdge L =
      SSet.const (toposVertex p'.sourceTopos) := by
    rw [δ_one_squareTopEdge L, hL_left]
    exact (geometricMorphismEdge_endpoints p').1
  have hL_topTgt : stdSimplex.δ (0 : Fin 2) ≫ squareTopEdge L =
      SSet.const (toposVertex pK.sourceTopos) := by
    rw [δ_zero_squareTopEdge L, hL_right]
    exact (geometricMorphismEdge_endpoints pK).1
  obtain ⟨r', hL_top⟩ := exists_geometricMorphism_of_edge p'.sourceTopos pK.sourceTopos
    (squareTopEdge L) hL_topSrc hL_topTgt
  -- Step 5: `pK` is proper and has fully faithful inverse image; transfer unit invertibility
  have hpK_prop : IsProperGeometricMorphism pK :=
    isProperGeometricMorphism_of_isPullbackSquare τ hτ hτ_left hτ_right hp.1
  have hpK_ff : SimplicialMap.IsFullyFaithful pK.inverseImage := by
    dsimp only [pK]
    rw [CellLikePullback.functorToposGeometricMorphism_inverseImage]
    exact isFullyFaithful_ihom_map hp.2
  let : ((ihom K).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨adjpK⟩ := pK.adjunction.nonempty_adjunction
  obtain ⟨adjp'⟩ := p'.adjunction.nonempty_adjunction
  have hpK_unit : ∀ F : ((ihom K).obj Y).HomotopyCategory, IsIso (adjpK.unit.app F) :=
    (pK.adjunction.isFullyFaithful_iff_isIso_unit adjpK).1 hpK_ff
  refine (p'.adjunction.isFullyFaithful_iff_isIso_unit adjp').2 fun U ↦ ?_
  obtain ⟨F, ⟨eU⟩⟩ := hr_es.mem_essImage U
  have hIsoOnF : IsIso (adjp'.unit.app ((mapHomotopyCategory r.inverseImage).obj F)) := by
    have hMapIso : IsIso ((mapHomotopyCategory r.inverseImage).map (adjpK.unit.app F)) := by
      have := hpK_unit F
      exact Functor.map_isIso _ _
    exact (isIso_map_unit_app_iff_of_isPullbackSquare hpK_prop hL hL_top hL_bot hL_left hL_right
      adjpK adjp' F).1 hMapIso
  have hnat := adjp'.unit.naturality eU.hom
  have hIsoRhs : IsIso (adjp'.unit.app ((mapHomotopyCategory r.inverseImage).obj F) ≫
      (mapHomotopyCategory p'.inverseImage ⋙ mapHomotopyCategory p'.pushforward).map eU.hom) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ hIsoOnF (Functor.map_isIso _ eU.hom)
  rw [← hnat] at hIsoRhs
  have hIsoId : IsIso ((𝟭 Y'.HomotopyCategory).map eU.hom) := Functor.map_isIso _ eU.hom
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hIsoId hIsoRhs

/-- **HTT Remark 7.3.6.8.** Cell-like geometric morphisms of ∞-topoi are stable under pullback
(base change) in `ProperGeometricMorphisms.rTop.{u}`: in any pullback square `σ` in `rTop.{u}`
with left vertical edge `p'_* : X' ⟶ Y'` and right vertical edge `p_* : X ⟶ Y`, if `p_*` is
cell-like (`IsToposCellLike IsProperGeometricMorphism p`), then `p'_*` is also cell-like. -/
theorem isToposCellLike_of_isPullbackSquare {X' Y' X Y : SSet.{u + 1}}
    {p' : GeometricMorphism.{u, u + 1} X' Y'} {p : GeometricMorphism.{u, u + 1} X Y}
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hσ : IsPullbackSquare σ)
    (hLeft : squareLeftEdge σ = geometricMorphismEdge p')
    (hRight : squareRightEdge σ = geometricMorphismEdge p)
    (hp : IsToposCellLike IsProperGeometricMorphism p) :
    IsToposCellLike IsProperGeometricMorphism p' :=
  ⟨isProperGeometricMorphism_of_isPullbackSquare σ hσ hLeft hRight hp.1,
    hasFullyFaithfulInverseImage_of_isPullbackSquare σ hσ hLeft hRight hp⟩

/-- Concrete corollary: for any small finitely complete `C` with final object `c₁`,
`K = U(Cᵒᵖ)`, and any cell-like geometric morphism `p : X ⟶ Y`, the induced geometric morphism
`Fun(K, X) ⟶ Fun(K, Y)` is cell-like (as the pullback of `p` along `evalAtInitialGeometricMorphism`). -/
theorem isToposCellLike_functorToposGeometricMorphism
    {C : SSet.{u}} [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    {c₁ : C _⦋0⦌} (hc₁ : IsFinal C c₁)
    {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsToposCellLike IsProperGeometricMorphism p) :
    let K := (SSet.uliftFunctor.{u + 1, u}).obj C.op
    let : FunctorToTypes.Small.{u} K := fun _ ↦ small_of_injective ULift.down_injective
    IsToposCellLike IsProperGeometricMorphism (functorToposGeometricMorphism p K) :=
  let hEdges := functorToposPullbackSquare_edges hc₁ p
  isToposCellLike_of_isPullbackSquare (functorToposPullbackSquare hc₁ p)
    (isPullbackSquare_functorToposPullbackSquare hC hc₁ p)
    hEdges.2.2.1 hEdges.2.2.2 hp

end

end HigherToposTheory.CellLikePullbackStability

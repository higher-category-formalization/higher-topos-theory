module

import HigherToposTheory.Chapter6.SphereHomotopyGroupsIsomorphism
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter7.SkyscraperSheaves
import all HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
import all Examples.ConnectiveMorphisms
import all Examples.InfinityToposTruncationConnectivity
import all Examples.SpacesEffectiveEpimorphisms

/-!
# HTT Lemma 6.5.1.9 and Leibniz-cotensor connectivity for `B(ℤ/2) ⟶ pt`

The map `p : B(ℤ/2) ⟶ pt` in the ∞-topos of spaces is a `0`-truncation (hence `1`-connective) and
is not an equivalence. We verify two concrete consequences:

1. For every choice of the homotopy groups `π₀(B(ℤ/2))` and `π₀(pt)` and every pullback square of
   `π₀(pt)` along `p`, the **map `χ : π₀(B(ℤ/2)) ⟶ p^* π₀(pt)` induced by `p`**
   (`cotensorComponentsMap`) preserves base points and is an isomorphism (`IsIso χ`).
2. For every choice of limit cones `B(ℤ/2)^{S⁰}` and `pt^{S⁰}` and slice pullback along `p`, the
   Leibniz-cotensor gap map `γ : B(ℤ/2)^{S⁰} ⟶ B(ℤ/2) ×_{pt} pt^{S⁰}` is `1`-connective.
-/

open CategoryTheory HigherToposTheory MonoidalCategory Opposite SSet
open HigherToposTheory.LocalEquivalences
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.InfinityToposTruncationConnectivity
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open scoped Simplicial

namespace HigherToposTheory.Examples.SphereHomotopyGroupsIsomorphism

/-- The `0`-truncation `p : B(ℤ/2) ⟶ pt` is not an equivalence, yet the induced map
`χ : π₀(B(ℤ/2)) ⟶ p^* π₀(pt)` compatible with `cotensorComponentsMap` preserves base points and is
an isomorphism. -/
theorem b2_toPt_homotopyGroupMap_isIso (j : (∂Δ[0 + 1] : SSet.{1}) _⦋0⦌) :
    ¬ IsIso (homMk (spacesEdge (toPt B2))) ∧
    ∃ (t : (simplicialOvercategory
        (SSet.const (spaces.ofKan (KanCat.of B2)) : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) _⦋0⦌)
      (b : Edge (overcategoryVertex (Edge.id _)) t) (w : spaces.{0} _⦋0⦌)
      (r : Edge w (spaces.ofKan (KanCat.of pt)))
      (b' : Edge (overcategoryVertex (Edge.id _)) (overcategoryVertex r))
      (z : spaces.{0} _⦋0⦌) (f' : Edge z (spaces.ofKan (KanCat.of B2))) (g' : Edge z w)
      (s : (Δ[1] : SSet.{1}) ⊗ Δ[1] ⟶ spaces.{0})
      (hs : IsSquareWithSides s f' g' (spacesEdge (toPt B2)) r)
      (c₀ c₁ : simplicialJoin (Δ[0] : SSet.{1}) (∂Δ[0 + 1] : SSet.{1}) ⟶ spaces.{0})
      (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const (spaces.ofKan (KanCat.of B2)))
      (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const (spaces.ofKan (KanCat.of pt)))
      (hlim₁ : IsLimitDiagram c₁)
      (σ : Edge (cotensorEvaluation c₀ hc₀ j) t)
      (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
      (σ' : Edge (cotensorEvaluation c₁ hc₁ j) (overcategoryVertex r))
      (ht' : IsTruncatedObject 0 (overcategoryVertex r))
      (χ : HomotopyCategory.mk t ⟶ HomotopyCategory.mk (overcategoryVertex f')),
      IsSphereHomotopyGroup 0 j b ∧ IsSphereHomotopyGroup 0 j b' ∧ IsPullbackSquare s ∧
        IsLimitDiagram c₀ ∧
        homotopyCategoryMap (ArrowsOver.ofSource (spacesEdge (toPt B2))) χ ≫ homMk hs.overEdge =
          cotensorComponentsMap (spacesEdge (toPt B2))
            spacesTopos.connectivityAmbient.isCartesianFibration hc₀ hc₁ hlim₁ j hσ σ' ht' ∧
        IsIso χ := by
  have := spacesAmbient.quasicategory
  have hp : IsLocalizationMorphism (truncatedObjectProperty 0 spaces.{0})
      (SSet.yonedaEquiv.symm (spacesEdge (toPt B2)).edge) := by
    refine (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).2 ⟨?_, fun _ hz ↦
      spacesAmbient.isIso_nativePrecomposition (n := 0) _
        ((isNConnective_one_iff basepoint).2 surjective_mapπ₀_basepoint) hz⟩
    exact ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_pt).mono (by norm_num)
  refine ⟨fun h ↦ not_isIso_basepoint (isIso_of_isIso_toPt basepoint h), ?_⟩
  obtain ⟨t, b, hb⟩ := spacesTopos.exists_isSphereHomotopyGroup (spaces.ofKan (KanCat.of B2)) 0 j
  obtain ⟨t', b', hb'⟩ := spacesTopos.exists_isSphereHomotopyGroup (spaces.ofKan (KanCat.of pt)) 0 j
  obtain ⟨w, r, rfl⟩ : ∃ (w : spaces.{0} _⦋0⦌) (r : Edge w (spaces.ofKan (KanCat.of pt))),
      t' = overcategoryVertex r := ⟨_, _, (overcategoryVertex_overVertexEdgeStruct _ t').symm⟩
  obtain ⟨z, f', g', s, hs_pb, hs⟩ := exists_isPullbackSquare_isSquareWithSides
    spacesTopos.connectivityAmbient.isCartesianFibration (spacesEdge (toPt B2)) r
  obtain ⟨c₀, c₁, hc₀, hc₁, hlim₁, σ, hσ, σ', -, χ, hlim₀, hχ, -, hχ_iso⟩ :=
    spacesTopos.exists_isIso_homotopyGroupMap_of_isLocalizationMorphism_truncated le_rfl hp hb hb'
      hs_pb hs
  exact ⟨t, b, w, r, b', z, f', g', s, hs, c₀, c₁, hc₀, hc₁, hlim₁, σ, hσ, σ',
    hb'.isTruncatedObject, χ, hb, hb', hs_pb, hlim₀, hχ, hχ_iso⟩

/-- For the non-equivalence `1`-connective map `p : B(ℤ/2) ⟶ pt`, the Leibniz-cotensor gap map
`γ : B(ℤ/2)^{S⁰} ⟶ B(ℤ/2) ×_{pt} pt^{S⁰}` is `1`-connective in `spaces` and in
`spaces_{/B(ℤ/2)}`. -/
theorem b2_toPt_leibnizCotensor_gapMap_oneConnective (j : (∂Δ[0 + 1] : SSet.{1}) _⦋0⦌) :
    ¬ IsIso (homMk (spacesEdge (toPt B2))) ∧
    ∃ (c₀ c₁ : simplicialJoin (Δ[0] : SSet.{1}) (∂Δ[0 + 1] : SSet.{1}) ⟶ spaces.{0})
      (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const (spaces.ofKan (KanCat.of B2)))
      (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const (spaces.ofKan (KanCat.of pt)))
      (P : SlicePullback (SSet.const (spaces.ofKan (KanCat.of B2)))
        (SSet.const (spaces.ofKan (KanCat.of pt)))
        (SSet.yonedaEquiv.symm (spacesEdge (toPt B2)).edge))
      (γ : Edge (cotensorEvaluation c₀ hc₀ j)
        (P.functor.app (op ⦋0⦌) (cotensorEvaluation c₁ hc₁ j))),
      IsLimitDiagram c₀ ∧ IsLimitDiagram c₁ ∧
        IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
          (γ.map (simplicialOvercategoryProjection _)) ∧
        IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) γ := by
  have := spacesAmbient.quasicategory
  let : (simplicialOvercategory
      (SSet.const (spaces.ofKan (KanCat.of B2)) : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  refine ⟨fun h ↦ not_isIso_basepoint (isIso_of_isIso_toPt basepoint h), ?_⟩
  have hp : IsNConnective (((1 + 0 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (spacesEdge (toPt B2)) :=
    (isNConnective_one_iff basepoint).2 surjective_mapπ₀_basepoint
  obtain ⟨c₀, hc₀, hlim₀⟩ := spacesAmbient.exists_isLimitDiagram (∂Δ[0 + 1] : SSet.{1})
    (SSet.const (spaces.ofKan (KanCat.of B2)))
  obtain ⟨c₁, hc₁, hlim₁⟩ := spacesAmbient.exists_isLimitDiagram (∂Δ[0 + 1] : SSet.{1})
    (SSet.const (spaces.ofKan (KanCat.of pt)))
  obtain ⟨P⟩ := nonempty_slicePullback spacesAmbient.isCartesianFibration (spacesEdge (toPt B2))
  have hB : Function.Bijective fun φ : HomotopyCategory.mk (cotensorEvaluation c₀ hc₀ j) ⟶
      HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (cotensorEvaluation c₁ hc₁ j)) ↦
        homotopyCategoryMap (ArrowsOver.ofSource (spacesEdge (toPt B2))) φ ≫
          homMk (P.overEdge (cotensorEvaluation c₁ hc₁ j)) :=
    (ArrowsOver.bijective_comp (P.overEdge (cotensorEvaluation c₁ hc₁ j))
      (P.isCartesianEdge_overEdge (cotensorEvaluation c₁ hc₁ j))
      (ArrowsOver.ofSource_app_toInterval _ _ _)).comp
      (ArrowsOver.bijective_map_ofSource (cotensorEvaluation c₀ hc₀ j) _)
  obtain ⟨γ_hom, hγ_hom⟩ := hB.2 (arrowConeSquareClass (spacesEdge (toPt B2)) hc₀ hc₁ hlim₁ j)
  obtain ⟨γ, hγ_eq⟩ : ∃ γ : Edge (cotensorEvaluation c₀ hc₀ j)
      (P.functor.app (op ⦋0⦌) (cotensorEvaluation c₁ hc₁ j)), homMk γ = γ_hom :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom γ_hom
  rw [← hγ_eq] at hγ_hom
  have hconn := spacesAmbient.isNConnective_leibnizCotensor_gapMap 0 1 hp hc₀ hc₁ hlim₀ hlim₁ j P
    hγ_hom
  exact ⟨c₀, c₁, hc₀, hc₁, P, γ, hlim₀, hlim₁, hconn.1, hconn.2⟩

end HigherToposTheory.Examples.SphereHomotopyGroupsIsomorphism

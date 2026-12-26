module

public import HigherToposTheory.Chapter6.NToposGiraudDescent
public import HigherToposTheory.Chapter6.GiraudAxiomsFromDescent
public import HigherToposTheory.Chapter6.UniversalColimitsLocalClass
public import HigherToposTheory.Chapter6.FunctorFamilies
public import HigherToposTheory.Chapter6.ArrowSquares
public import HigherToposTheory.Chapter6.SelfProductSquares
public import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
public import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
public import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
public import HigherToposTheory.Chapter6.SquareShapeComparison
public import HigherToposTheory.Chapter6.MonomorphismCriteria
public import HigherToposTheory.Chapter6.PullbackObjects
public import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusInvertsHigherSpheres
public import HigherToposTheory.Chapter6.TruncatedToposSiteRecognition
public import HigherToposTheory.Chapter6.GroupoidRealizationSquare
import all HigherToposTheory.Chapter6.TruncatedCoproductMorphisms
import all HigherToposTheory.Chapter6.TruncatedToposSiteRecognition
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter6.SphereHomotopyGroupsDiagonal
public import HigherToposTheory.Chapter5.LocalObjectLimits
public import HigherToposTheory.Chapter5.PresentableSmallLimits

/-!
# The shift argument for HTT Proposition 6.4.4.9 (iv)

[HTT Proposition 6.4.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=670)
(April 9, 2017, printed pp. 652–653):

> Let `1 ≤ n ≤ ∞` and let `𝒳` be a presentable `n`-category. Suppose that colimits in `𝒳` are
> universal and that the class of `(n − 2)`-truncated morphisms in `𝒳` is local. Then `𝒳`
> satisfies the `n`-categorical Giraud axioms.

Axioms (i)–(iii) are `htt6449_giraud_i_ii_iii`. This file proves axiom (iv), that every
`n`-efficient groupoid object `U` is effective, by the shift argument of the printed proof
(p. 653), and assembles the full statement (`htt6449`).

* `exists_pairing`: in `Fun(A, X)`, a transformation `α : P ⟶ Q` and a transformation `β` from
  `P` to a constant diagram factor through `W = Q × x₀` by `γ : P ⟶ W`. The square exhibiting `W`
  as a pullback over the final object is pointwise, so the projection `W ⟶ Q` is Cartesian.
* `AugmentedSimplicialObjectIn.decalageToZero`: the transformation from the shift `U'` of an
  augmented simplicial object to the constant diagram `U₀`, by the last vertex `[0] ⟶ [n + 1]`.
  The shift and its map to `U` (`decalageTransformation`) are in `CechDecalage`.
* `isTruncatedMorphism_pairing_app_zero`: the component `U₁ ⟶ U₀ × U₀` of `γ` is
  `(n − 2)`-truncated when `U` is `n`-efficient (`isTruncatedMorphism_of_isNEfficientGroupoid`,
  from `isNEfficientGroupoid_iff_isTruncatedMorphism_of_homotopyFactors`). The other components
  are its pullbacks (`isTruncatedMorphism_app_of_isCartesianEdge`).
* `htt6449_iv_of_isFinal`: axiom (iv) for finite `n` when `X` has a final object. `W` is a
  colimit diagram by universality and `U'` by HTT Lemma 6.1.3.16, so HTT Theorem 6.4.4.5
  (`hasSmallTruncatedDescentIff_of_isLocalMorphismClass`) makes `γ` Cartesian. With the Cartesian
  projection `W ⟶ V` this gives the degree-one square of HTT Proposition 6.1.2.11.
* `htt6449_iv`: axiom (iv) for finite `n`, with the final object of a presentable quasicategory
  (`IsPresentableQuasicategory.exists_final`, at its universes). `htt6449_iv_top` is the case
  `n = ∞`, from colimit descent (HTT Theorem 6.1.3.9 and Proposition 6.1.3.19).
* `htt6449`: HTT Proposition 6.4.4.9 for `1 ≤ n ≤ ∞`.
* `htt6415_four_imp_six`: HTT Theorem 6.4.1.5, (4) ⇒ (6), for `1 ≤ n < ∞`.

The proofs of axioms (iii) and (iv) do not use that `X` is an `n`-category, and the statements
here other than `htt6449` drop that hypothesis. This is what lets (4) ⇒ (6) apply to an `X` that is
only equivalent to an `n`-category. `hasDisjointCoproducts_of_isLocalMorphismClass` and
`hasSmallTruncatedDescentIff_of_isLocalMorphismClass` repeat the arguments of
`htt6449_giraud_i_ii_iii` and `hasSmallTruncatedDescentIff_of_htt6449` without it.

Private declarations reached through `import all`: `transpose_at_face`
(`Chapter6/TruncatedCoproductMorphisms`); `endpointPairIsoTwoPoints`,
`categoricalEquivalences_of_trivialKanFibrations` and `groupoidPairConeIndex_edge_aug`
(`Chapter6/TruncatedToposSiteRecognition`); `isLimitDiagram_iff_of_iso`
(`Chapter4/PushoutPasting`); and the definition of `nerveProdComparison`
(`Chapter4/NerveHomotopyTheorems`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.SliceClassification (swapFamily swapFamily_swapFamily comp_swapFamily
  swapFamily_evaluation)
open scoped Simplicial CategoryTheory.Prod

universe u w v

namespace HigherToposTheory.NToposGiraud

/-- For `n = ∞` the class `truncatedArrows X ⊤` contains every arrow. -/
theorem truncatedArrows_top {X : SSet.{u}} [X.Quasicategory] :
    truncatedArrows X ⊤ = Set.univ :=
  Set.eq_univ_of_forall fun _ m hm ↦ absurd hm (ENat.natCast_ne_top m)

/-- **HTT Proposition 6.4.4.9 (iv) for `n = ∞`.** If small colimits in `X` are universal and the
class of all morphisms is local, then every groupoid object of `X` is effective: `X` has colimit
descent (HTT Theorem 6.1.3.9 (4)) and HTT Proposition 6.1.3.19 (iv) applies. -/
theorem htt6449_iv_top {X : SSet.{u}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{w, u} X) (hU : HasSmallUniversalColimits.{u, w} X)
    (hLoc : IsLocalMorphismClass.{u, w} (truncatedArrows X ⊤)) (U : SimplicialObjectIn X)
    (hGpd : IsGroupoidObject U) : IsEffectiveGroupoid U := by
  have hp : IsCartesianFibration (arrowEndpoint X 1) := (hU (Λ[2, 0] : SSet.{u})).1
  rw [truncatedArrows_top] at hLoc
  have hArr := (TruncatedLocalClasses.isLocalArrowClass_iff hX.2 _).2 hLoc
  have hLM := (TruncatedLocalClasses.isLocalArrowClass_iff_localMorphismClasses hp hX.2 hU _).1 hArr
  have hPush := (SmallColimitDescent.isLocalMorphismClass_univ_iff_hasCartesianArrowPushouts
    hp hX.2 hU).1 hLM
  have hDesc : HasColimitDescent.{w, u} X :=
    (SmallColimitDescent.universal_and_cartesianArrowPushouts_iff_descent hp hX.2).1 ⟨hU, hPush⟩
  exact hDesc.isEffectiveGroupoid hX.2 U hGpd

/-! ### Pairing a transformation with a transformation to a constant diagram -/

section Pairing

variable {C : SSet.{u}} {A : SSet.{u}}

/-- The face of the transpose of a transformation `g : A ⟶ Fun(Δ¹, C)` at an endpoint of `Δ¹` is
the source or target diagram of `g`, as a vertex of `Fun(A, C)`. -/
theorem δ_comp_swapFamily (g : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (i : Fin 2) :
    stdSimplex.δ i ≫ swapFamily g = curry (fst A (Δ[0] : SSet.{u}) ≫ g ≫ arrowEndpoint C (1 - i)) :=
  TruncatedCoproductMorphisms.transpose_at_face g i

/-- A vertex of `Fun(A, C)` given by a diagram `f : A ⟶ C` evaluates to `f` at every vertex. -/
theorem evalAtVertex_app_curry (f : A ⟶ C) (a : A _⦋0⦌) :
    (evalAtVertex a C).app (op ⦋0⦌) (SSet.yonedaEquiv (curry (fst A (Δ[0] : SSet.{u}) ≫ f))) =
      f.app (op ⦋0⦌) a := by
  rw [← SSet.yonedaEquiv_comp, comp_evalAtVertex, uncurry_curry, lift_fst_assoc,
    SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

/-- **HTT Proposition 2.4.1.7 for a triangle of transformations.** Let `σ` be a `2`-simplex of
`Fun(A, C)` with edges `γ`, `π` and `α`, where `π` is Cartesian. Then the square of `γ` over an edge
of `A` is a pullback square exactly when the square of `α` is. -/
theorem isCartesianEdge_comp_iff_of_simplex [C.Quasicategory] (σ : (Δ[2] : SSet.{u}) ⟶ (ihom A).obj C)
    {γ π α : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (h₂ : stdSimplex.δ 2 ≫ σ = swapFamily γ) (h₀ : stdSimplex.δ 0 ≫ σ = swapFamily π)
    (h₁ : stdSimplex.δ 1 ≫ σ = swapFamily α) (hπ : IsCartesianTransformation π)
    (e : (Δ[1] : SSet.{u}) ⟶ A) :
    IsCartesianEdge (arrowEndpoint C 1) (e ≫ γ) ↔
      IsCartesianEdge (arrowEndpoint C 1) (e ≫ α) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  have key (g : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
      IsCartesianEdge (arrowEndpoint C 1) (e ≫ g) ↔
        IsCartesianEdge (arrowEndpoint C 1) (swapFamily g ≫ (pre e).app C) := by
    rw [← isCartesianEdge_arrowTranspose_iff (swapFamily g ≫ (pre e).app C)]
    have h : arrowTranspose (swapFamily g ≫ (pre e).app C) = e ≫ g := by
      change swapFamily (swapFamily g ≫ (pre e).app C) = e ≫ g
      rw [← comp_swapFamily, swapFamily_swapFamily]
    rw [h]
  rw [key γ, key α, ← h₂, ← h₁]
  have hσ := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1)
    (σ ≫ (pre e).app C) (by
      rw [← Category.assoc, h₀]
      exact (key π).1 ((isCartesianTransformation_iff_cartesianEdges π).1 hπ e))
  simpa only [Category.assoc] using hσ

/-- **The pairing of the shift argument.** Let `C` have pullbacks and a final object `t`, and let
`α : P ⟶ Q` and `β : P ⟶ x₀` be transformations of diagrams `A ⟶ C` with the same source, where
`x₀` is a constant diagram. Then there are a diagram `W = Q × x₀` with Cartesian projection
`π : W ⟶ Q` and second projection `ρ : W ⟶ x₀`, and a transformation `γ : P ⟶ W`, with
`2`-simplices `σ` and `τ` of `Fun(A, C)` exhibiting `π ∘ γ = α` and `ρ ∘ γ = β`. The square `S`
exhibits `W` as the pullback of `Q ⟶ t ⟵ x₀` in `Fun(A, C)`. -/
theorem exists_pairing [C.Quasicategory] (hp : IsCartesianFibration (arrowEndpoint C 1)) {t : C _⦋0⦌}
    (ht : IsFinal C t) (α β : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hαβ : α ≫ arrowEndpoint C 0 = β ≫ arrowEndpoint C 0) (x₀ : C _⦋0⦌)
    (hβ : β ≫ arrowEndpoint C 1 = SSet.const x₀) :
    ∃ (γ π ρ : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (σ τ : (Δ[2] : SSet.{u}) ⟶ (ihom A).obj C)
      (S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom A).obj C),
      stdSimplex.δ 2 ≫ σ = swapFamily γ ∧ stdSimplex.δ 0 ≫ σ = swapFamily π ∧
      stdSimplex.δ 1 ≫ σ = swapFamily α ∧ stdSimplex.δ 2 ≫ τ = swapFamily γ ∧
      stdSimplex.δ 0 ≫ τ = swapFamily ρ ∧ stdSimplex.δ 1 ≫ τ = swapFamily β ∧
      IsPullbackSquare S ∧
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S = swapFamily π ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S = swapFamily ρ ∧
      S.app (op ⦋0⦌) (squareShapeVertex 1 1) =
        SSet.yonedaEquiv (curry (fst A (Δ[0] : SSet.{u}) ≫ SSet.const t)) ∧
      IsCartesianTransformation π := by
  let D := (ihom A).obj C
  have : D.Quasicategory := functorSimplicialSet_quasicategory A C
  have hpD : IsCartesianFibration (arrowEndpoint D 1) :=
    SliceClassification.isCartesianFibration_arrowEndpoint_functor hp A
  let T : D _⦋0⦌ := SSet.yonedaEquiv (curry (fst A (Δ[0] : SSet.{u}) ≫ SSet.const t))
  have hT : IsFinal D T := SliceClassification.isFinal_functor_of_pointwise fun a ↦ by
    rw [evalAtVertex_app_curry]
    simpa using ht
  let fα : D _⦋1⦌ := SSet.yonedaEquiv (swapFamily α)
  let fβ : D _⦋1⦌ := SSet.yonedaEquiv (swapFamily β)
  have hface (g : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (i : Fin 2) :
      D.δ i (SSet.yonedaEquiv (swapFamily g)) =
        SSet.yonedaEquiv (curry (fst A (Δ[0] : SSet.{u}) ≫ g ≫ arrowEndpoint C (1 - i))) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, δ_comp_swapFamily]
  have hsrc : D.δ 1 fβ = D.δ 1 fα := by
    simp only [fα, fβ, hface, show (1 - 1 : Fin 2) = 0 from rfl, hαβ]
  let αE : Edge (D.δ 1 fα) (D.δ 0 fα) := Edge.mk' fα
  let βE : Edge (D.δ 1 fα) (D.δ 0 fβ) := Edge.mk fβ hsrc rfl
  obtain ⟨b, hb₁, hb₀⟩ := hT.exists_hom (D.δ 0 fα)
  obtain ⟨c, hc₁, hc₀⟩ := hT.exists_hom (D.δ 0 fβ)
  let bE : Edge (D.δ 0 fα) T := Edge.mk b hb₁ hb₀
  let tE : Edge (D.δ 0 fβ) T := Edge.mk c hc₁ hc₀
  obtain ⟨W, πE, ρE, S, hS, hSq⟩ := exists_isPullbackSquare_isSquareWithSides hpD bE tE
  have hcomm : homMk αE ≫ homMk bE = homMk βE ≫ homMk tE := by
    obtain ⟨hTerm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hT)).isTerminal_homotopyCategory
    exact hTerm.hom_ext _ _
  obtain ⟨χ, hχ₁, hχ₂⟩ := hS.exists_hom hSq.left hSq.top hSq.bottom hSq.right
    (homMk αE) (homMk βE) hcomm
  obtain ⟨γE, rfl⟩ := SliceClassification.exists_homMk_eq χ
  obtain ⟨cσ⟩ := compStruct_of_homMk_comp_eq hχ₁
  obtain ⟨cτ⟩ := compStruct_of_homMk_comp_eq hχ₂
  have hδ (x : D _⦋2⦌) (i : Fin 3) (f : D _⦋1⦌) (he : D.δ i x = f) :
      stdSimplex.δ i ≫ SSet.yonedaEquiv.symm x = SSet.yonedaEquiv.symm f := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, he]
  have hπS : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S =
      SSet.yonedaEquiv.symm πE.edge := hSq.left.symm
  refine ⟨swapFamily (SSet.yonedaEquiv.symm γE.edge), swapFamily (SSet.yonedaEquiv.symm πE.edge),
    swapFamily (SSet.yonedaEquiv.symm ρE.edge), SSet.yonedaEquiv.symm cσ.simplex,
    SSet.yonedaEquiv.symm cτ.simplex, S, ?_, ?_, ?_, ?_, ?_, ?_, hS, ?_, ?_, ?_, ?_⟩
  · rw [swapFamily_swapFamily]; exact hδ cσ.simplex 2 γE.edge cσ.d₂
  · rw [swapFamily_swapFamily]; exact hδ cσ.simplex 0 πE.edge cσ.d₀
  · exact (hδ cσ.simplex 1 αE.edge cσ.d₁).trans (Equiv.symm_apply_apply _ _)
  · rw [swapFamily_swapFamily]; exact hδ cτ.simplex 2 γE.edge cτ.d₂
  · rw [swapFamily_swapFamily]; exact hδ cτ.simplex 0 ρE.edge cτ.d₀
  · exact (hδ cτ.simplex 1 βE.edge cτ.d₁).trans (Equiv.symm_apply_apply _ _)
  · rw [swapFamily_swapFamily]; exact hπS
  · rw [swapFamily_swapFamily]; exact hSq.top.symm
  · exact hSq.corners.2.2.2
  · -- the projection `π` is Cartesian: the cube lemma
    refine (isCartesianTransformation_iff_cartesianEdges _).2 fun e ↦ ?_
    have hconst (f : A ⟶ C) {Y : SSet.{u}} :
        uncurry (SSet.const (SSet.yonedaEquiv (curry (fst A (Δ[0] : SSet.{u}) ≫ f))) :
          Y ⟶ (ihom A).obj C) = fst A Y ≫ f := by
      rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from Y), ← SSet.yonedaEquiv_symm_zero,
        Equiv.symm_apply_apply, uncurry_natural_left, uncurry_curry, whiskerLeft_fst_assoc]
    have hsq (i j : Fin 2) : (lift (SSet.const (stdSimplex.obj₀Equiv.symm i))
        (SSet.const (stdSimplex.obj₀Equiv.symm j)) : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) =
        SSet.const (squareShapeVertex i j) :=
      CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, SSet.const_comp]; rfl)
        (by rw [lift_snd, SSet.const_comp]; rfl)
    have hc01 : S.app (op ⦋0⦌) (squareShapeVertex 0 1) =
        SSet.yonedaEquiv (curry (fst A (Δ[0] : SSet.{u}) ≫ SSet.const x₀)) := by
      rw [hSq.corners.2.2.1, hface β 0]
      change SSet.yonedaEquiv (curry (fst A (Δ[0] : SSet.{u}) ≫ β ≫ arrowEndpoint C 1)) = _
      rw [hβ]
    have hc11 := hSq.corners.2.2.2
    let perm : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ A ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
      lift (snd _ _ ≫ snd _ _ ≫ e) (lift (snd _ _ ≫ fst _ _) (fst _ _))
    let s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C := curry (perm ≫ uncurry S)
    have hvert (i : Fin 2) {y : C _⦋0⦌}
        (hy : S.app (op ⦋0⦌) (squareShapeVertex i 1) =
          SSet.yonedaEquiv (curry (fst A (Δ[0] : SSet.{u}) ≫ SSet.const y))) :
        leftCylinderEndpoint i (Δ[1] : SSet.{u}) ≫ s ≫ arrowEndpoint C 1 = SSet.const y := by
      have h₁ : leftCylinderEndpoint i (Δ[1] : SSet.{u}) ≫ leftCylinderEndpoint 1 _ ≫ perm =
          lift e (𝟙 _) ≫ (A ◁ (lift (SSet.const (stdSimplex.obj₀Equiv.symm i))
            (SSet.const (stdSimplex.obj₀Equiv.symm 1)))) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [perm, leftCylinderEndpoint]
        · apply CartesianMonoidalCategory.hom_ext <;> simp [perm, leftCylinderEndpoint]
      rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint, ← Category.assoc,
        ← Category.assoc, Category.assoc _ _ perm, h₁, Category.assoc, ← uncurry_natural_left,
        hsq, SSet.const_comp, hy, hconst, lift_fst_assoc, SSet.comp_const]
    have hsrc0 : IsPullbackSquare (s ≫ arrowEndpoint C 0) := by
      refine isPullbackSquare_source_of_isCartesianEdge_sides (fun b ↦ ?_) ?_
      · rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare]
        have heq : uncurry (lift (𝟙 (Δ[1] : SSet.{u}))
            (SSet.const (stdSimplex.obj₀Equiv.symm b)) ≫ s) =
            (β_ _ _).hom ≫ (S ≫ evalAtVertex (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm b)) C) := by
          rw [uncurry_natural_left, uncurry_curry, comp_evalAtVertex, ← Category.assoc,
            ← Category.assoc]
          congr 1
          apply CartesianMonoidalCategory.hom_ext
          · simp [perm, SSet.comp_const, SSet.const_comp]
          · apply CartesianMonoidalCategory.hom_ext <;> simp [perm]
        rw [heq, isPullbackSquare_swap]
        exact SliceClassification.isPullbackSquare_evaluation hp hS _
      · refine UniversalToposSheafMorphisms.isPullbackSquare_of_isIso_vertical _ ?_ ?_
        · rw [hvert 0 hc01]
          exact UniversalToposSheafMorphisms.isEquivalenceEdge_const _
        · rw [hvert 1 hc11]
          exact UniversalToposSheafMorphisms.isEquivalenceEdge_const _
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare]
    have heq : uncurry (e ≫ swapFamily (SSet.yonedaEquiv.symm πE.edge)) = s ≫ arrowEndpoint C 0 := by
      rw [← hπS, LeanFormalizations.Quasicategories.curry_arrowEndpoint, uncurry_natural_left]
      change (_ ◁ e) ≫ uncurry (curry ((β_ _ _).hom ≫ uncurry (lift (𝟙 _)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S))) = _
      rw [uncurry_curry, uncurry_natural_left, ← Category.assoc, ← Category.assoc,
        ← Category.assoc]
      congr 1
    rw [heq]
    exact hsrc0

end Pairing

/-! ### Truncation of the comparison map of an efficient groupoid -/

set_option backward.isDefEq.respectTransparency false in
/-- **Efficiency through a pullback over a final object.** Let `U` be an `n`-efficient groupoid
object of `C` and let `sP` be a pullback square exhibiting `P` as the product `U₀ × U₀` over a final
object `t`, with projections `p₁, p₂ : P ⟶ U₀`. An edge `g : U₁ ⟶ P` whose composites with `p₁` and
`p₂` are the two face maps `U₁ ⟶ U₀` in the homotopy category is `(n - 2)`-truncated. -/
theorem isTruncatedMorphism_of_isNEfficientGroupoid {C : SSet.{u}} [C.Quasicategory] {n : ℕ}
    {U : SimplicialObjectIn C} (hU : IsNEfficientGroupoid n U) {t P : C _⦋0⦌} (ht : IsFinal C t)
    {p₁ p₂ : Edge P (SSet.yonedaEquiv (U.degree 0))} {a b : Edge (SSet.yonedaEquiv (U.degree 0)) t}
    {sP : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hsP : IsPullbackSquare sP)
    (hsPs : IsSquareWithSides sP p₁ p₂ a b) (g : Edge (SSet.yonedaEquiv (U.degree 1)) P)
    {k₁ k₂ : Edge (SSet.yonedaEquiv (U.degree 1)) (SSet.yonedaEquiv (U.degree 0))}
    (hk₁ : k₁.edge = (limitConeLeg (groupoidPairCone U) (ULift.up false)).edge)
    (hk₂ : k₂.edge = (limitConeLeg (groupoidPairCone U) (ULift.up true)).edge)
    (hg₁ : homMk g ≫ homMk p₁ = homMk k₁) (hg₂ : homMk g ≫ homMk p₂ = homMk k₂) :
    IsTruncatedMorphism ((n : ℤ) - 2) g := by
  let e := SSet.yonedaEquiv (U.degree 0)
  let πt := simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
  let : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hπtCat : categoricalEquivalences πt :=
    categoricalEquivalences_of_trivialKanFibrations
      ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht)
  obtain ⟨qOver, ev₁, ev₂, hqOverLim, hqOverBase, hev₁, hev₂, hπev₁, hπev₂⟩ :=
    hsP.exists_isLimitDiagram_pair hsPs
  let qTwo : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ C := qOver ≫ πt
  have hqTwoLim : IsLimitDiagram qTwo :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences hπtCat qOver).2 hqOverLim
  let qY : simplicialLeftCone endpointPair.{u} ⟶ C :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ endpointPairIsoTwoPoints.hom) ≫ qTwo
  have hqYLim : IsLimitDiagram qY :=
    (isLimitDiagram_iff_of_iso endpointPairIsoTwoPoints qTwo).1 hqTwoLim
  have hqYBase : simplicialJoinInr (Δ[0] : SSet.{u}) endpointPair.{u} ≫ qY = SSet.const e := by
    dsimp only [qY, qTwo]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      ← Category.assoc (simplicialJoinInr _ _) qOver, hqOverBase]
    apply (cancel_epi endpointPairIsoTwoPoints.inv).1
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp, SSet.comp_const]
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc, SSet.const_comp,
        simplicialOvercategoryProjection_overcategoryVertex, SSet.comp_const]
    · rw [← Category.assoc, coprod.inr_desc, SSet.const_comp,
        simplicialOvercategoryProjection_overcategoryVertex, SSet.comp_const]
  have hApexY : limitConeApex qY = P := by
    have h1 : limitConeApex qY = πt.app (op ⦋0⦌) (limitConeApex qOver) := by
      dsimp only [limitConeApex, qY, qTwo]
      rw [← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
        SSet.yonedaEquiv_comp]
    rw [h1]
    dsimp only [limitConeApex]
    rw [← ev₁.src_eq]
    have h := congrArg (C.δ 1) hπev₁
    rw [Edge.map_edge] at h
    have hnat : C.δ 1 (πt.app (op ⦋1⦌) ev₁.edge) =
        πt.app (op ⦋0⦌)
          ((simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)).δ 1 ev₁.edge) :=
      (NatTrans.naturality_apply πt (SimplexCategory.δ (1 : Fin 2)).op ev₁.edge).symm
    rw [hnat] at h
    exact h.trans p₁.src_eq
  have hLegFalse : (limitConeLeg qY (ULift.up false : endpointPair.{u} _⦋0⦌)).edge = p₁.edge := by
    rw [← hπev₁, Edge.map_edge]
    apply SSet.yonedaEquiv.symm.injective
    rw [limitConeLeg_edge, Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp, hev₁]
    dsimp only [qY, qTwo]
    simp only [← Category.assoc]
    congr 2
    rw [Category.assoc, ← Functor.map_comp]
    congr 1
    simp only [CategoryTheory.prod_comp, Category.id_comp]
    congr 2
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    change (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)) =
      (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    congr 1; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i; fin_cases i
    rfl
  have hLegTrue : (limitConeLeg qY (ULift.up true : endpointPair.{u} _⦋0⦌)).edge = p₂.edge := by
    rw [← hπev₂, Edge.map_edge]
    apply SSet.yonedaEquiv.symm.injective
    rw [limitConeLeg_edge, Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp, hev₂]
    dsimp only [qY, qTwo]
    simp only [← Category.assoc]
    congr 2
    rw [Category.assoc, ← Functor.map_comp]
    congr 1
    simp only [CategoryTheory.prod_comp, Category.id_comp]
    congr 2
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    change (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)) =
      (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    congr 1; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i; fin_cases i
    rfl
  let f : Edge (SSet.yonedaEquiv (U.degree 1)) (limitConeApex qY) :=
    Edge.mk g.edge g.src_eq (g.tgt_eq.trans hApexY.symm)
  have hEdgeEq : ∀ {x₁ x₂ y₁ y₂ : C _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
      (u₁ : Edge x₁ y₁) (u₂ : Edge x₂ y₂), u₁.edge = u₂.edge →
      homMk u₁ = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk u₂ ≫
        eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
    rintro x₁ _ y₁ _ rfl rfl u₁ u₂ hu; simp [Edge.ext hu]
  refine (isTruncatedMorphism_iff_of_edge_eq (f := f) (f' := g) rfl).1
    ((isNEfficientGroupoid_iff_isTruncatedMorphism_of_homotopyFactors n U qY hqYBase hqYLim f
      fun b ↦ ?_).1 hU).2
  cases b with
  | false =>
    rw [hEdgeEq rfl hApexY f g rfl,
      hEdgeEq hApexY (((limitConeLeg qY _).tgt_eq.symm.trans
        ((congrArg (C.δ 0) hLegFalse).trans p₁.tgt_eq))) (limitConeLeg qY _) p₁ hLegFalse,
      hEdgeEq ((limitConeLeg (groupoidPairCone U) _).src_eq.symm.trans
          ((congrArg (C.δ 1) hk₁.symm).trans k₁.src_eq))
        ((limitConeLeg (groupoidPairCone U) _).tgt_eq.symm.trans
          ((congrArg (C.δ 0) hk₁.symm).trans k₁.tgt_eq))
        (limitConeLeg (groupoidPairCone U) _) k₁ hk₁.symm]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (homMk g), hg₁]
    simp only [eqToHom_trans]
  | true =>
    rw [hEdgeEq rfl hApexY f g rfl,
      hEdgeEq hApexY (((limitConeLeg qY _).tgt_eq.symm.trans
        ((congrArg (C.δ 0) hLegTrue).trans p₂.tgt_eq))) (limitConeLeg qY _) p₂ hLegTrue,
      hEdgeEq ((limitConeLeg (groupoidPairCone U) _).src_eq.symm.trans
          ((congrArg (C.δ 1) hk₂.symm).trans k₂.src_eq))
        ((limitConeLeg (groupoidPairCone U) _).tgt_eq.symm.trans
          ((congrArg (C.δ 0) hk₂.symm).trans k₂.tgt_eq))
        (limitConeLeg (groupoidPairCone U) _) k₂ hk₂.symm]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (homMk g), hg₂]
    simp only [eqToHom_trans]

/-! ### The contraction of `N(Δ₊)ᵒᵖ` onto `[-1]` -/

/-- The transformation from the identity of `N(Δ₊)ᵒᵖ` to the constant functor at its final object
`[-1]`. -/
def toAugmentedEmpty : 𝟭 (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ ⟶
    (Functor.const _).obj (op (AsSmall.up.obj WithInitial.star)) where
  app a := augmentedEmptyIsTerminal.from a
  naturality _ _ _ := augmentedEmptyIsTerminal.hom_ext _ _

/-- `toAugmentedEmpty` as a functor from `[1]` to endofunctors of `N(Δ₊)ᵒᵖ`. -/
def toAugmentedEmptyCurried :
    ULift.{u} (Fin 2) ⥤ ((AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ ⥤
      (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) :=
  (show Monotone (ULift.down : ULift.{u} (Fin 2) → Fin 2) from fun _ _ h ↦ h).functor ⋙
    ComposableArrows.mk₁ toAugmentedEmpty.{u}

/-- The contraction `Δ¹ ⊗ N(Δ₊)ᵒᵖ ⟶ N(Δ₊)ᵒᵖ` of `N(Δ₊)ᵒᵖ` onto its final vertex `[-1]`. -/
noncomputable def toAugmentedEmptyArrow :
    (Δ[1] : SSet.{u}) ⊗ augmentedSimplicialObjectIndex.{u} ⟶ augmentedSimplicialObjectIndex.{u} :=
  ((stdSimplex.isoNerve.{u} 1).hom ▷ augmentedSimplicialObjectIndex.{u}) ≫
    nerveProdComparison _ _ ≫ nerveMap (Functor.uncurry.obj toAugmentedEmptyCurried.{u})

theorem lift_const_comp_toAugmentedEmptyArrow (i : Fin 2) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 augmentedSimplicialObjectIndex.{u}) ≫
      toAugmentedEmptyArrow.{u} = nerveMap (toAugmentedEmptyCurried.{u}.obj (ULift.up i)) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun k ↦ ?_) (fun a ha ↦ ?_)
  · rfl
  · have h1 : ∀ g : (ULift.up i : ULift.{u} (Fin 2)) ⟶ ULift.up i,
        toAugmentedEmptyCurried.{u}.map g = 𝟙 _ := fun g ↦ by
      rw [Subsingleton.elim g (𝟙 _), CategoryTheory.Functor.map_id]
    change (toAugmentedEmptyCurried.{u}.map (_ : ULift.up i ⟶ ULift.up i)).app _ ≫
      (toAugmentedEmptyCurried.{u}.obj (ULift.up i)).map _ = _
    erw [h1, NatTrans.id_app, Category.id_comp, eqToHom_refl, eqToHom_refl, Category.id_comp,
      Category.comp_id]
    rfl

theorem nerveMap_const_augmentedEmpty :
    nerveMap ((Functor.const (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ).obj
      (op (AsSmall.up.obj WithInitial.star))) = SSet.const augmentedEmptyVertex.{u} := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ augmentedEmptyIsTerminal.hom_ext _ _)

/-- The transformation from the shift of `W` to the constant diagram at `W₀`: the edges
`W_{n+1} ⟶ W₀` induced by the last vertex `[0] ⟶ [n + 1]`. -/
noncomputable def _root_.HigherToposTheory.AugmentedSimplicialObjectIn.decalageToZero {C : SSet.{u}}
    (W : AugmentedSimplicialObjectIn C) :
    augmentedSimplicialObjectIndex.{u} ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  curry (toAugmentedEmptyArrow ≫ W.decalage)

theorem _root_.HigherToposTheory.AugmentedSimplicialObjectIn.decalageToZero_comp_arrowEndpoint_zero
    {C : SSet.{u}} (W : AugmentedSimplicialObjectIn C) :
    W.decalageToZero ≫ arrowEndpoint C 0 = W.decalage := by
  rw [AugmentedSimplicialObjectIn.decalageToZero, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  change (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ toAugmentedEmptyArrow) ≫
    W.decalage = _
  rw [lift_const_comp_toAugmentedEmptyArrow]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem _root_.HigherToposTheory.AugmentedSimplicialObjectIn.decalageToZero_comp_arrowEndpoint_one
    {C : SSet.{u}} (W : AugmentedSimplicialObjectIn C) :
    W.decalageToZero ≫ arrowEndpoint C 1 =
      SSet.const (W.decalage.app (op ⦋0⦌) augmentedEmptyVertex) := by
  rw [AugmentedSimplicialObjectIn.decalageToZero, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  change (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ toAugmentedEmptyArrow) ≫
    W.decalage = _
  rw [lift_const_comp_toAugmentedEmptyArrow]
  change nerveMap ((Functor.const _).obj _) ≫ W.decalage = _
  rw [nerveMap_const_augmentedEmpty, SSet.const_comp]
  rfl

/-- The edge `[1] ⟶ [0]` of `N(Δ₊)ᵒᵖ` given by `δ : [0] ⟶ [1]` with image `i`. -/
abbrev augmentedFaceEdge (i : Fin 2) : (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectIndex.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (AsSmall.up.map (WithInitial.incl.map
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).op : augmentedSimplicialObjectIndex.{u} _⦋1⦌)

set_option backward.isDefEq.respectTransparency false in
theorem lift_augmentedSimplexVertex_comp_augmentedShiftArrow :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (augmentedSimplexVertex.{u} 0)) ≫
      augmentedShiftArrow.{u} = augmentedFaceEdge 0 := by
  apply SSet.yonedaEquiv.injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  refine ComposableArrows.ext₁ rfl rfl ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  change (augmentedShiftProjection.{u}.app _) ≫ (𝟭 _).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  apply Quiver.Hom.unop_inj
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  ext j
  fin_cases j
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem lift_augmentedSimplexVertex_comp_toAugmentedEmptyArrow :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (augmentedSimplexVertex.{u} 0)) ≫
      toAugmentedEmptyArrow.{u} ≫ nerveMap augmentedShift.{u} = augmentedFaceEdge 1 := by
  apply SSet.yonedaEquiv.injective
  unfold augmentedFaceEdge
  erw [Equiv.apply_symm_apply]
  refine ComposableArrows.ext₁ rfl rfl ?_
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The two legs of `groupoidPairCone` of `W.forget` are `W` on the face edges `[1] ⟶ [0]`. -/
theorem limitConeLeg_groupoidPairCone_forget_edge {C : SSet.{u}} (W : AugmentedSimplicialObjectIn C)
    (b : Bool) : (limitConeLeg (groupoidPairCone W.forget) (ULift.up b)).edge =
      SSet.yonedaEquiv (augmentedFaceEdge (if b then 1 else 0) ≫ W) := by
  rw [limitConeLeg_edge]
  congr 1
  unfold augmentedFaceEdge
  rw [groupoidPairCone, AugmentedSimplicialObjectIn.forget_eq, ← groupoidPairConeIndex_edge_aug b]
  simp only [Category.assoc]

/-- The edge of a vertex `g.app a` of `Fun(Δ¹, C)` is the transpose of `g` evaluated at `a`. -/
theorem arrowVertexEdge_app_edge {C A : SSet.{u}} (g : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (a : A _⦋0⦌) : (arrowVertexEdge (g.app (op ⦋0⦌) a)).edge =
      SSet.yonedaEquiv (swapFamily g ≫ evalAtVertex a C) := by
  rw [arrowVertexEdge_edge_eq, swapFamily_evaluation]
  rfl

/-- The vertices of a `2`-simplex of `Fun(A, Fun(Δ¹, C))`-transposes: if the faces of `σ` are the
transposes of `γ`, `π` and `α`, the endpoints of these transformations match. -/
theorem endpoints_of_simplex {C A : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ (ihom A).obj C)
    {γ π α : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (h₂ : stdSimplex.δ 2 ≫ σ = swapFamily γ) (h₀ : stdSimplex.δ 0 ≫ σ = swapFamily π)
    (h₁ : stdSimplex.δ 1 ≫ σ = swapFamily α) :
    γ ≫ arrowEndpoint C 0 = α ≫ arrowEndpoint C 0 ∧
      γ ≫ arrowEndpoint C 1 = π ≫ arrowEndpoint C 0 ∧
      π ≫ arrowEndpoint C 1 = α ≫ arrowEndpoint C 1 := by
  have key {g h : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C} (i j : Fin 2)
      (hij : stdSimplex.δ i ≫ swapFamily g = stdSimplex.δ j ≫ swapFamily h) :
      g ≫ arrowEndpoint C (1 - i) = h ≫ arrowEndpoint C (1 - j) := by
    rw [δ_comp_swapFamily, δ_comp_swapFamily] at hij
    have h' := congrArg (fun k ↦ lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫ uncurry k) hij
    simpa only [uncurry_curry, lift_fst_assoc, Category.id_comp] using h'
  have v (i k : Fin 2) (j l : Fin 3) (hδ : (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.δ j =
      stdSimplex.δ k ≫ stdSimplex.δ l) :
      stdSimplex.δ i ≫ stdSimplex.δ j ≫ σ = stdSimplex.δ k ≫ stdSimplex.δ l ≫ σ := by
    rw [← Category.assoc, hδ, Category.assoc]
  refine ⟨key 1 1 ?_, key 0 1 ?_, key 0 0 ?_⟩
  · rw [← h₂, ← h₁]
    exact v 1 1 2 1 (stdSimplex.δ_comp_δ_self (i := (1 : Fin 2))).symm
  · rw [← h₂, ← h₀]
    exact v 0 1 2 0 (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (by decide))
  · rw [← h₀, ← h₁]
    exact v 0 0 0 1 (stdSimplex.δ_comp_δ_self (i := (0 : Fin 2)))

/-- The shift sends the vertex `[n]` of `N(Δ₊)ᵒᵖ` to `[n + 1]`. -/
theorem nerveMap_augmentedShift_augmentedSimplexVertex (n : ℕ) :
    (nerveMap augmentedShift.{u}).app (op ⦋0⦌) (augmentedSimplexVertex.{u} n) =
      augmentedSimplexVertex.{u} (n + 1) :=
  ComposableArrows.ext₀ rfl

/-- The shift sends the vertex `[-1]` of `N(Δ₊)ᵒᵖ` to `[0]`. -/
theorem nerveMap_augmentedShift_augmentedEmptyVertex :
    (nerveMap augmentedShift.{u}).app (op ⦋0⦌) augmentedEmptyVertex.{u} =
      augmentedSimplexVertex.{u} 0 :=
  ComposableArrows.ext₀ rfl

/-! ### Truncation of the comparison map -/

set_option backward.isDefEq.respectTransparency false in
/-- **The comparison map in degree zero is truncated.** In the shift argument, the component of
`γ : U' ⟶ W` at `[0]` is the map `U₁ ⟶ U₀ × U₀` whose projections are the two face maps; for an
`n`-efficient groupoid it is `(n - 2)`-truncated. -/
theorem isTruncatedMorphism_pairing_app_zero {C : SSet.{u}} [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1)) {n : ℕ} (V : AugmentedSimplicialObjectIn C)
    (hU : IsNEfficientGroupoid n V.forget) {t : C _⦋0⦌} (ht : IsFinal C t)
    {γ π ρ : augmentedSimplicialObjectIndex.{u} ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    {σ τ : (Δ[2] : SSet.{u}) ⟶ (ihom augmentedSimplicialObjectIndex.{u}).obj C}
    {S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom augmentedSimplicialObjectIndex.{u}).obj C}
    (hσ₂ : stdSimplex.δ 2 ≫ σ = swapFamily γ) (hσ₀ : stdSimplex.δ 0 ≫ σ = swapFamily π)
    (hσ₁ : stdSimplex.δ 1 ≫ σ = swapFamily V.decalageTransformation)
    (hτ₂ : stdSimplex.δ 2 ≫ τ = swapFamily γ) (hτ₀ : stdSimplex.δ 0 ≫ τ = swapFamily ρ)
    (hτ₁ : stdSimplex.δ 1 ≫ τ = swapFamily V.decalageToZero) (hS : IsPullbackSquare S)
    (hSπ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S = swapFamily π)
    (hSρ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S = swapFamily ρ)
    (hScorner : S.app (op ⦋0⦌) (squareShapeVertex 1 1) = SSet.yonedaEquiv
      (curry (fst augmentedSimplicialObjectIndex.{u} (Δ[0] : SSet.{u}) ≫ SSet.const t))) :
    IsTruncatedMorphism ((n : ℤ) - 2)
      (arrowVertexEdge (γ.app (op ⦋0⦌) (augmentedSimplexVertex.{u} 0))) := by
  let a₀ := augmentedSimplexVertex.{u} 0
  let ev := evalAtVertex a₀ C
  let sP := S ≫ ev
  have hsP : IsPullbackSquare sP := SliceClassification.isPullbackSquare_evaluation hp hS a₀
  obtain ⟨x, a', b', c, xa, xb, ac, bc, hsq⟩ : ∃ (x a' b' c : C _⦋0⦌) (xa : Edge x a')
      (xb : Edge x b') (ac : Edge a' c) (bc : Edge b' c), IsSquareWithSides sP xa xb ac bc := by
    let F := Edge.mk' (SSet.yonedaEquiv (curry sP))
    have h := isSquareWithSides_uncurry_edge F
    have hF : uncurry (SSet.yonedaEquiv.symm F.edge) = sP := by
      rw [SSet.Edge.mk'_edge, Equiv.symm_apply_apply, uncurry_curry]
    rw [hF] at h
    exact ⟨_, _, _, _, _, _, _, _, h⟩
  obtain ⟨hγ0, hγ1, hπ1⟩ := endpoints_of_simplex σ hσ₂ hσ₀ hσ₁
  obtain ⟨-, -, hρ1⟩ := endpoints_of_simplex τ hτ₂ hτ₀ hτ₁
  have hE := fun g ↦ arrowVertexEdge_app_edge (C := C) g a₀
  have hxa : xa.edge = (arrowVertexEdge (π.app (op ⦋0⦌) a₀)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [hsq.left, hE, Equiv.symm_apply_apply, ← hSπ, Category.assoc]
  have hxb : xb.edge = (arrowVertexEdge (ρ.app (op ⦋0⦌) a₀)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [hsq.top, hE, Equiv.symm_apply_apply, ← hSρ, Category.assoc]
  have hsrc {x₁ y₁ x₂ y₂ : C _⦋0⦌} {u₁ : Edge x₁ y₁} {u₂ : Edge x₂ y₂} (h : u₁.edge = u₂.edge) :
      x₁ = x₂ := u₁.src_eq.symm.trans ((congrArg _ h).trans u₂.src_eq)
  have htgt {x₁ y₁ x₂ y₂ : C _⦋0⦌} {u₁ : Edge x₁ y₁} {u₂ : Edge x₂ y₂} (h : u₁.edge = u₂.edge) :
      y₁ = y₂ := u₁.tgt_eq.symm.trans ((congrArg _ h).trans u₂.tgt_eq)
  let e := SSet.yonedaEquiv (V.forget.degree 0)
  have hπt : (arrowEndpoint C 1).app (op ⦋0⦌) (π.app (op ⦋0⦌) a₀) = e := by
    change (π ≫ arrowEndpoint C 1).app (op ⦋0⦌) a₀ = e
    rw [hπ1, V.decalageTransformation_comp_arrowEndpoint_one]
    rfl
  have hρt : (arrowEndpoint C 1).app (op ⦋0⦌) (ρ.app (op ⦋0⦌) a₀) = e := by
    change (ρ ≫ arrowEndpoint C 1).app (op ⦋0⦌) a₀ = e
    rw [hρ1, V.decalageToZero_comp_arrowEndpoint_one]
    simp only [SSet.const_app, Opposite.unop_op, SimplexCategory.const_eq_id, op_id,
      TypeCat.ofHom_apply, CategoryTheory.Functor.map_id_apply]
    change V.app _ ((nerveMap augmentedShift).app _ augmentedEmptyVertex) = _
    rw [nerveMap_augmentedShift_augmentedEmptyVertex]
    rfl
  have hγs : (arrowEndpoint C 0).app (op ⦋0⦌) (γ.app (op ⦋0⦌) a₀) =
      SSet.yonedaEquiv (V.forget.degree 1) := by
    change (γ ≫ arrowEndpoint C 0).app (op ⦋0⦌) a₀ = _
    rw [hγ0, V.decalageTransformation_comp_arrowEndpoint_zero]
    change V.app _ ((nerveMap augmentedShift).app _ a₀) = _
    rw [nerveMap_augmentedShift_augmentedSimplexVertex]
    rfl
  have hγt : (arrowEndpoint C 1).app (op ⦋0⦌) (γ.app (op ⦋0⦌) a₀) = x := by
    change (γ ≫ arrowEndpoint C 1).app (op ⦋0⦌) a₀ = x
    rw [hγ1]
    exact (hsrc hxa).symm
  have hαs : (arrowEndpoint C 0).app (op ⦋0⦌) (V.decalageTransformation.app (op ⦋0⦌) a₀) =
      SSet.yonedaEquiv (V.forget.degree 1) := by
    change (V.decalageTransformation ≫ arrowEndpoint C 0).app (op ⦋0⦌) a₀ = _
    rw [V.decalageTransformation_comp_arrowEndpoint_zero]
    change V.app _ ((nerveMap augmentedShift).app _ a₀) = _
    rw [nerveMap_augmentedShift_augmentedSimplexVertex]
    rfl
  have hαt : (arrowEndpoint C 1).app (op ⦋0⦌) (V.decalageTransformation.app (op ⦋0⦌) a₀) = e := by
    change (V.decalageTransformation ≫ arrowEndpoint C 1).app (op ⦋0⦌) a₀ = _
    rw [V.decalageTransformation_comp_arrowEndpoint_one]
    rfl
  have hβs : (arrowEndpoint C 0).app (op ⦋0⦌) (V.decalageToZero.app (op ⦋0⦌) a₀) =
      SSet.yonedaEquiv (V.forget.degree 1) := by
    change (V.decalageToZero ≫ arrowEndpoint C 0).app (op ⦋0⦌) a₀ = _
    rw [V.decalageToZero_comp_arrowEndpoint_zero]
    change V.app _ ((nerveMap augmentedShift).app _ a₀) = _
    rw [nerveMap_augmentedShift_augmentedSimplexVertex]
    rfl
  have hβt : (arrowEndpoint C 1).app (op ⦋0⦌) (V.decalageToZero.app (op ⦋0⦌) a₀) = e := by
    change (V.decalageToZero ≫ arrowEndpoint C 1).app (op ⦋0⦌) a₀ = _
    rw [V.decalageToZero_comp_arrowEndpoint_one]
    simp only [SSet.const_app, Opposite.unop_op, SimplexCategory.const_eq_id, op_id,
      TypeCat.ofHom_apply, CategoryTheory.Functor.map_id_apply]
    change V.app _ ((nerveMap augmentedShift).app _ augmentedEmptyVertex) = _
    rw [nerveMap_augmentedShift_augmentedEmptyVertex]
    rfl
  have hc : c = t := by
    rw [← hsq.corners.2.2.2]
    change ev.app (op ⦋0⦌) (S.app (op ⦋0⦌) (squareShapeVertex 1 1)) = t
    rw [hScorner, evalAtVertex_app_curry]
    simp only [SSet.const_app, Opposite.unop_op, SimplexCategory.const_eq_id, op_id,
      TypeCat.ofHom_apply, CategoryTheory.Functor.map_id_apply]
  let p₁ : Edge x e := Edge.ofEq xa rfl ((htgt hxa).trans hπt)
  let p₂ : Edge x e := Edge.ofEq xb rfl ((htgt hxb).trans hρt)
  let a : Edge e t := Edge.ofEq ac ((htgt hxa).trans hπt) hc
  let b : Edge e t := Edge.ofEq bc ((htgt hxb).trans hρt) hc
  have hsqs : IsSquareWithSides sP p₁ p₂ a b := hsq.of_edge_eq rfl rfl rfl rfl
  let g : Edge (SSet.yonedaEquiv (V.forget.degree 1)) x :=
    Edge.ofEq (arrowVertexEdge (γ.app (op ⦋0⦌) a₀)) hγs hγt
  let k₁ : Edge (SSet.yonedaEquiv (V.forget.degree 1)) e :=
    Edge.ofEq (arrowVertexEdge (V.decalageTransformation.app (op ⦋0⦌) a₀)) hαs hαt
  let k₂ : Edge (SSet.yonedaEquiv (V.forget.degree 1)) e :=
    Edge.ofEq (arrowVertexEdge (V.decalageToZero.app (op ⦋0⦌) a₀)) hβs hβt
  have hk₁ : k₁.edge = (limitConeLeg (groupoidPairCone V.forget) (ULift.up false)).edge := by
    change (arrowVertexEdge _).edge = _
    rw [limitConeLeg_groupoidPairCone_forget_edge, hE, swapFamily_evaluation,
      LocalEquivalences.functionSpaceVertexEquiv_symm_app, AugmentedSimplicialObjectIn.decalageTransformation,
      uncurry_curry, ← Category.assoc, lift_augmentedSimplexVertex_comp_augmentedShiftArrow]
    rfl
  have hk₂ : k₂.edge = (limitConeLeg (groupoidPairCone V.forget) (ULift.up true)).edge := by
    change (arrowVertexEdge _).edge = _
    rw [limitConeLeg_groupoidPairCone_forget_edge, hE, swapFamily_evaluation,
      LocalEquivalences.functionSpaceVertexEquiv_symm_app, AugmentedSimplicialObjectIn.decalageToZero,
      uncurry_curry, AugmentedSimplicialObjectIn.decalage, ← Category.assoc, ← Category.assoc,
      Category.assoc _ toAugmentedEmptyArrow, lift_augmentedSimplexVertex_comp_toAugmentedEmptyArrow]
    rfl
  have hface (σ' : (Δ[2] : SSet.{u}) ⟶ (ihom augmentedSimplicialObjectIndex.{u}).obj C) (i : Fin 3)
      (g' : augmentedSimplicialObjectIndex.{u} ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
      (h : stdSimplex.δ i ≫ σ' = swapFamily g') :
      C.δ i (SSet.yonedaEquiv (σ' ≫ ev)) = (arrowVertexEdge (g'.app (op ⦋0⦌) a₀)).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h, hE]
  have hg₁ : homMk g ≫ homMk p₁ = homMk k₁ := HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (SSet.yonedaEquiv (σ ≫ ev)) (hface σ 2 γ hσ₂)
      ((hface σ 0 π hσ₀).trans hxa.symm) (hface σ 1 _ hσ₁))
  have hg₂ : homMk g ≫ homMk p₂ = homMk k₂ := HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (SSet.yonedaEquiv (τ ≫ ev)) (hface τ 2 γ hτ₂)
      ((hface τ 0 ρ hτ₀).trans hxb.symm) (hface τ 1 _ hτ₁))
  exact (isTruncatedMorphism_iff_of_edge_eq (f := g)
    (f' := arrowVertexEdge (γ.app (op ⦋0⦌) a₀)) rfl).1
    (isTruncatedMorphism_of_isNEfficientGroupoid hU ht hsP hsqs g hk₁ hk₂ hg₁ hg₂)

/-- **Pulling back truncatedness along a Cartesian edge.** If a transformation `γ` is Cartesian
along an edge `a ⟶ b` and its component at `b` is `k`-truncated, so is its component at `a`. -/
theorem isTruncatedMorphism_app_of_isCartesianEdge {C A : SSet.{u}} [C.Quasicategory] {k : ℤ}
    (γ : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (e : (Δ[1] : SSet.{u}) ⟶ A)
    (he : IsCartesianEdge (arrowEndpoint C 1) (e ≫ γ)) {a b : A _⦋0⦌}
    (ha : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a)
    (hb : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b)
    (h : IsTruncatedMorphism k (arrowVertexEdge (γ.app (op ⦋0⦌) b))) :
    IsTruncatedMorphism k (arrowVertexEdge (γ.app (op ⦋0⦌) a)) := by
  subst ha hb
  let F : Edge (γ.app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
      (γ.app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
    Edge.mk (SSet.yonedaEquiv (e ≫ γ))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]; rfl)
  have hsq := isSquareWithSides_uncurry_edge F
  have hF : SSet.yonedaEquiv.symm F.edge = e ≫ γ := Equiv.symm_apply_apply _ _
  rw [hF] at hsq
  have hs := he
  rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare] at hs
  exact isTruncatedMorphism_left_of_isPullbackSquare hs hsq h

/-! ### Dropping the `n`-category hypothesis -/

/-- **HTT Proposition 6.4.4.9 (iii) without the `n`-category hypothesis.** If small colimits in
`X` are universal and the class of `(n − 2)`-truncated morphisms is local, with `1 ≤ n ≤ ∞`, then
coproducts in `X` are disjoint. The proof of `htt6449_giraud_i_ii_iii` does not use that `X` is an
`n`-category; this is that argument with the hypothesis removed. -/
theorem hasDisjointCoproducts_of_isLocalMorphismClass {n : ℕ∞} (hn : 1 ≤ n) {X : SSet.{u}}
    [X.Quasicategory] (hU : HasSmallUniversalColimits.{u, w} X)
    (hLoc : IsLocalMorphismClass.{u, w} (truncatedArrows X n)) :
    DisjointCoproductPullback.HasDisjointCoproducts X := by
  let : FunctorToTypes.Small.{w} (⊥_ SSet.{u}) := fun d ↦
    small_of_injective (f := fun _ ↦ (PUnit.unit : PUnit.{1}))
      (fun x _ _ ↦ PEmpty.elim ((initial.to ((Functor.const _).obj (PEmpty : Type u))).app d x))
  refine hasDisjointCoproducts_of_isCartesianPushoutStableArrowClass (hU (⊥_ SSet.{u}))
    hLoc.2.2 (fun x ↦ ?_) (fun f hf ↦ ?_)
  · refine mem_truncatedArrows_of (fun j _ ↦ ?_) (const_mem_truncatedEdges x)
    omega
  · refine mem_truncatedArrows_of (fun j hj ↦ ?_) hf
    subst hj
    have : 1 ≤ j := by exact_mod_cast hn
    omega

/-- `hasSmallTruncatedDescentIff_of_htt6449` without the `n`-category hypothesis, which its proof
uses only through `htt6449_giraud_i_ii_iii`. -/
theorem hasSmallTruncatedDescentIff_of_isLocalMorphismClass {n : ℕ} (hn : 1 ≤ n) {X : SSet.{u}}
    [X.Quasicategory] (hX : IsPresentableQuasicategory.{w, u} X)
    (hU : HasSmallUniversalColimits.{u, w} X)
    (hLoc : IsLocalMorphismClass.{u, w} (truncatedArrows X n)) :
    TruncatedMorphismDescent.HasSmallTruncatedDescentIff.{u, w} ((n : ℤ) - 2) X := by
  have hDis := hasDisjointCoproducts_of_isLocalMorphismClass (n := (n : ℕ∞))
    (by exact_mod_cast hn) hU hLoc
  have hArr : TruncatedMorphismDescent.IsLocalArrowClass.{u, w}
      (TruncatedMorphismDescent.truncatedMorphismClass ((n : ℤ) - 2) X) := by
    rw [← truncatedArrows_coe_eq_truncatedMorphismClass]
    exact (TruncatedLocalClasses.isLocalArrowClass_iff hX.2 _).2 hLoc
  exact ((TruncatedMorphismDescent.truncatedMorphismDescent_tfae hX.2 hU hDis
    (k := (n : ℤ) - 2) (by omega)).out 2 5).1 hArr

/-! ### HTT Proposition 6.4.4.9 (iv) -/

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 6.4.4.9 (iv), for a quasicategory with a final object.** Let `1 ≤ n < ∞`
and let `X` be a presentable `n`-category in which small colimits are universal and the class of
`(n - 2)`-truncated morphisms is local, with a final object. Then every `n`-efficient groupoid
object of `X` is effective.

This is the printed shift argument (HTT p. 653). Let `V` be a geometric realization of `U` and let
`W = V × U₀` in `Fun(N(Δ₊)ᵒᵖ, X)`. The shift `U'` of `V` maps to `V` and to the constant diagram
`U₀`, hence to `W`, by `γ`. Its restriction to `N(Δ)ᵒᵖ` is Cartesian since `U` is a groupoid, and
its components are `(n - 2)`-truncated: in degree zero this is `n`-efficiency, and the other
degrees are pullbacks of degree zero. `W` is a colimit diagram by universality and `U'` by
HTT Lemma 6.1.3.16. So `γ` is Cartesian by HTT Theorem 6.4.4.5; pasting with the Cartesian
projection `W ⟶ V` gives the square of HTT Proposition 6.1.2.11. -/
theorem htt6449_iv_of_isFinal {n : ℕ} (hn : 1 ≤ n) {X : SSet.{u}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{w, u} X) (hU : HasSmallUniversalColimits.{u, w} X)
    (hLoc : IsLocalMorphismClass.{u, w} (truncatedArrows X n)) {t : X _⦋0⦌} (ht : IsFinal X t)
    (U : SimplicialObjectIn X) (hEff : IsNEfficientGroupoid n U) : IsEffectiveGroupoid U := by
  let : FunctorToTypes.Small.{w} (simplexCategoryNerve.{u}).op :=
    small_simplexCategoryNerve_op.{w, u}
  have hp : IsCartesianFibration (arrowEndpoint X 1) := (hU (Λ[2, 0] : SSet.{u})).1
  obtain ⟨q, hq, hcolim⟩ := hX.2 U
  let V := (augmentedSimplicialObjectConeEquiv X).symm q
  have hqV : augmentedSimplicialObjectConeEquiv X V = q := Equiv.apply_symm_apply _ _
  have hV : IsGeometricRealization U V := by
    refine ⟨?_, hqV.symm ▸ hcolim⟩
    rw [← augmentedSimplicialObjectConeEquiv_inl, hqV]
    exact hq
  refine ⟨V, hV, ?_⟩
  rw [← hV.1] at hEff
  have hGpd : IsGroupoidObject V.forget := hEff.isGroupoidObject
  obtain ⟨γ, π, ρ, σ, τ, S, hσ₂, hσ₀, hσ₁, hτ₂, hτ₀, hτ₁, hS, hSπ, hSρ, hScorner, hπ⟩ :=
    exists_pairing hp ht V.decalageTransformation V.decalageToZero
      (by rw [V.decalageTransformation_comp_arrowEndpoint_zero,
        V.decalageToZero_comp_arrowEndpoint_zero]) _ V.decalageToZero_comp_arrowEndpoint_one
  obtain ⟨hγ0, hγ1, hπ1⟩ := endpoints_of_simplex σ hσ₂ hσ₀ hσ₁
  have hγα := isCartesianEdge_comp_iff_of_simplex σ hσ₂ hσ₀ hσ₁ hπ
  have hαK : IsCartesianTransformation
      (simplicialObjectAugmentationInclusion ≫ V.decalageTransformation) := by
    rw [V.decalageTransformation_restrict]
    exact SimplicialObjectIn.isCartesianTransformation_terminalShift hGpd
  have hγK : IsCartesianTransformation (simplicialObjectAugmentationInclusion ≫ γ) := by
    refine (isCartesianTransformation_iff_cartesianEdges _).2 fun e ↦ ?_
    have h := (isCartesianTransformation_iff_cartesianEdges _).1 hαK e
    rw [← Category.assoc] at h ⊢
    exact (hγα _).2 h
  have hzero := isTruncatedMorphism_pairing_app_zero hp V hEff ht hσ₂ hσ₀ hσ₁ hτ₂ hτ₀ hτ₁ hS hSπ
    hSρ hScorner
  let αc := simplicialObjectAugmentationIso.hom ≫ γ
  have hW : IsColimitDiagram (αc ≫ arrowEndpoint X 1) := by
    have hcart := (hasUniversalColimitsOfShape_iff_cartesianTransformation hp
      (exists_isInfinityColimit_of_admitsSmallColimits hX.2 (simplexCategoryNerve.{u}).op)).1
      (hU (simplexCategoryNerve.{u}).op)
      (simplicialObjectAugmentationIso.hom ≫ π) (hπ.precomp _) (by
        rw [Category.assoc, hπ1, V.decalageTransformation_comp_arrowEndpoint_one,
          ← augmentedSimplicialObjectConeEquiv_apply]
        exact hV.2)
    rwa [Category.assoc, ← hγ1, ← Category.assoc] at hcart
  have hres : IsCartesianTransformation (simplicialRightConeDiagram.app _ ≫ αc) := by
    change IsCartesianTransformation
      (simplicialJoinInl _ _ ≫ simplicialObjectAugmentationIso.hom ≫ γ)
    rw [simplicialObjectAugmentationIso_inl_assoc]
    exact hγK
  have htrunc : ∀ x, IsTruncatedMorphism ((n : ℤ) - 2)
      (arrowVertexEdge ((simplicialRightConeDiagram.app _ ≫ αc).app (op ⦋0⦌) x)) := by
    intro x
    change IsTruncatedMorphism _ (arrowVertexEdge
      ((simplicialJoinInl _ _ ≫ simplicialObjectAugmentationIso.hom ≫ γ).app (op ⦋0⦌) x))
    rw [simplicialObjectAugmentationIso_inl_assoc]
    let y := (nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋0⦌) x
    let f : y.obj 0 ⟶ op (AsSmall.up.obj ⦋0⦌) :=
      (AsSmall.up.map (SimplexCategory.const ⦋0⦌ (AsSmall.down.obj (y.obj 0).unop) 0)).op
    let e : (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectIndex.{u} :=
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ≫
        nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op
    have heK : e = (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ≫
        (nerveOpIso (AsSmall.{u} SimplexCategory)).hom) ≫
          simplicialObjectAugmentationInclusion := by
      rw [simplicialObjectAugmentationInclusion_eq]
      simp only [e, Category.assoc, Iso.hom_inv_id_assoc]
    have hcart : IsCartesianEdge (arrowEndpoint X 1) (e ≫ γ) := by
      rw [heK, Category.assoc]
      exact (isCartesianTransformation_iff_cartesianEdges _).1 hγK _
    refine isTruncatedMorphism_app_of_isCartesianEdge γ e hcart ?_ ?_ hzero
    · rw [simplicialObjectAugmentationInclusion_eq]
      apply ComposableArrows.ext₀
      rfl
    · apply ComposableArrows.ext₀
      rfl
  have hsrc : IsColimitDiagram (αc ≫ arrowEndpoint X 0) := by
    rw [Category.assoc, hγ0, V.decalageTransformation_comp_arrowEndpoint_zero,
      ← augmentedSimplicialObjectConeEquiv_apply]
    exact V.isGeometricRealization_decalage.2
  have hαc := (hasSmallTruncatedDescentIff_of_isLocalMorphismClass hn hX hU hLoc
    (simplexCategoryNerve.{u}).op αc hW hres htrunc).1 hsrc |>.1
  have he := (isCartesianTransformation_iff_cartesianEdges αc).1 hαc (augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋0⦌))) ≫
    simplicialObjectAugmentationIso.inv)
  have hEdge : (augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋0⦌))) ≫
      simplicialObjectAugmentationIso.inv) ≫ αc =
        augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋0⦌))) ≫ γ := by
    change (_ ≫ simplicialObjectAugmentationIso.inv) ≫ simplicialObjectAugmentationIso.hom ≫ _ = _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
  rw [hEdge, hγα] at he
  exact (isCechNerve_iff V).2 ⟨hGpd, (V.isCartesianEdge_decalage_augmentation_iff).1 he⟩


/-- **HTT Proposition 6.4.4.9 (iv)** for `1 ≤ n < ∞`. Let `X` be presentable, with universal
small colimits, in which the class of `(n − 2)`-truncated morphisms is local. Then every
`n`-efficient groupoid object of `X` is effective. The printed hypothesis that `X` is an
`n`-category is not needed. The final object used by the shift argument comes from
presentability, at the universes of `IsPresentableQuasicategory.exists_final`; in other universes
see `htt6449_iv_of_isFinal`. -/
theorem htt6449_iv {n : ℕ} (hn : 1 ≤ n) {X : SSet.{max (w + 1) v}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{w, max (w + 1) v} X)
    (hU : HasSmallUniversalColimits.{max (w + 1) v, w} X)
    (hLoc : IsLocalMorphismClass.{max (w + 1) v, w} (truncatedArrows X n))
    (U : SimplicialObjectIn X) (hEff : IsNEfficientGroupoid n U) : IsEffectiveGroupoid U := by
  obtain ⟨t, ht⟩ := IsPresentableQuasicategory.exists_final hX
  exact htt6449_iv_of_isFinal hn hX hU hLoc ht U hEff

end HigherToposTheory.NToposGiraud

namespace HigherToposTheory

open NToposGiraud

/-- **HTT Proposition 6.4.4.9.** Let `1 ≤ n ≤ ∞` and let `X` be a presentable `n`-category in
which small colimits are universal and the class of `(n − 2)`-truncated morphisms is local. Then
`X` satisfies the `n`-categorical Giraud axioms: (i) `X` is a presentable `n`-category, (ii) small
colimits in `X` are universal, (iii) coproducts in `X` are disjoint, and (iv) every `n`-efficient
groupoid object of `X` is effective (for `n = ∞`, every groupoid object). Axioms (i)–(iii) are
`htt6449_giraud_i_ii_iii`; axiom (iv) is `htt6449_iv` and, for `n = ∞`, `htt6449_iv_top`. -/
theorem htt6449 {n : ℕ∞} (hn : 1 ≤ n) {X : SSet.{max (w + 1) v}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{w, max (w + 1) v} X) (hN : IsExtendedNCategory n X)
    (hU : HasSmallUniversalColimits.{max (w + 1) v, w} X)
    (hLoc : IsLocalMorphismClass.{max (w + 1) v, w} (truncatedArrows X n)) :
    ((IsPresentableQuasicategory.{w, max (w + 1) v} X ∧ IsExtendedNCategory n X) ∧
      HasSmallUniversalColimits.{max (w + 1) v, w} X ∧
        DisjointCoproductPullback.HasDisjointCoproducts X) ∧
      ∀ U : SimplicialObjectIn X, IsEfficientGroupoid n U → IsEffectiveGroupoid U := by
  refine ⟨htt6449_giraud_i_ii_iii hn hX hN hU hLoc, fun U hEff ↦ ?_⟩
  induction n using ENat.recTopCoe with
  | top => exact htt6449_iv_top hX hU hLoc U hEff
  | coe k =>
    exact htt6449_iv (by exact_mod_cast hn) hX hU hLoc U ((isEfficientGroupoid_coe k U).1 hEff)

/-- **HTT Theorem 6.4.1.5, (4) ⇒ (6)**, for `1 ≤ n < ∞`. Let `X` be presentable, with universal
small colimits, equivalent to an `n`-category, and such that the class of `(n − 2)`-truncated
morphisms is local. Then `X` satisfies the `n`-categorical Giraud axioms in the form of the
hypotheses of `htt6415_six_imp_one`: (i) `X` is presentable and equivalent to an `n`-category,
(ii) small colimits in `X` are universal, (iii) coproducts in `X` are disjoint, and (iv) every
`n`-efficient groupoid object of `X` is effective.

The printed proof cites HTT Proposition 6.4.4.9, which is stated for `n`-categories. Its proof
does not use that hypothesis (`hasDisjointCoproducts_of_isLocalMorphismClass`, `htt6449_iv`), so
it applies to `X` directly. The case `n = 0` is HTT §6.4.2 and is not covered here. -/
theorem htt6415_four_imp_six {X : SSet.{u + 1}} [X.Quasicategory] {n : ℕ} (hn : 1 ≤ n)
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hN : ∃ (D : SSet.{u + 1}) (f : D ⟶ X),
      IsNCategory (n : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f)
    (hLoc : IsLocalMorphismClass.{u + 1, u} (truncatedArrows X n)) :
    (IsPresentableQuasicategory.{u, u + 1} X ∧ ∃ (D : SSet.{u + 1}) (f : D ⟶ X),
        IsNCategory (n : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f) ∧
      HasSmallUniversalColimits.{u + 1, u} X ∧ DisjointCoproductPullback.HasDisjointCoproducts X ∧
        ∀ U : SimplicialObjectIn X, IsNEfficientGroupoid n U → IsEffectiveGroupoid U :=
  ⟨⟨hPres, hN⟩, hUniv,
    hasDisjointCoproducts_of_isLocalMorphismClass (n := (n : ℕ∞)) (by exact_mod_cast hn) hUniv
      hLoc,
    fun U hU ↦ htt6449_iv.{u, u} hn hPres hUniv hLoc U hU⟩

end HigherToposTheory

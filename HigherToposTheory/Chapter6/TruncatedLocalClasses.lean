module

public import HigherToposTheory.Chapter6.LocalMorphismClasses.Compatibility
public import HigherToposTheory.Chapter6.TruncatedMorphismDescent
public import HigherToposTheory.Chapter6.TruncatedSubcategoryLocalMorphisms
public import HigherToposTheory.Chapter5.TruncationFunctorPresentability

import all HigherToposTheory.Chapter6.TruncatedCoproductMorphisms

/-!
# Comparing the local-class predicates; HTT Proposition 6.4.4.7

[HTT Definition 6.1.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=566)
(April 9, 2017, printed p. 548) defines a *local* class of morphisms, and
[HTT Lemma 6.1.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=565)
(printed p. 547) characterizes it by condition (3): stability under pullbacks, small coproducts
and pushouts along Cartesian transformations.

The Book has four encodings of this condition:

* `HigherToposTheory.IsLocalMorphismClass` (the root predicate of Definition 6.1.3.8);
* `LocalMorphismClasses.IsLocalMorphismClass` (pullbacks and colimit descent, Lemma 6.1.3.5);
* `TruncatedSubcategoryLocalMorphisms.IsLocalMorphismClass` (pushout squares tested on sources
  and targets separately);
* `TruncatedMorphismDescent.IsLocalArrowClass` (the predicate used by Theorem 6.4.4.5).

This file proves that they agree. The first and the last two agree in any quasicategory with
`w`-small colimits. All four agree when, in addition, the quasicategory has pullbacks and
universal `w`-small colimits, through
`LocalMorphismClasses.isLocalMorphismClass_iff_coproductAndPushoutDescent`.

It then restates
[HTT Proposition 6.4.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=670)
(printed p. 652) with the root predicate of Definition 6.1.3.8:

> Let `𝒴` be an `∞`-topos and let `𝒳 = τ≤n 𝒴`, `0 ≤ n ≤ ∞`. Then the class of
> `(n - 2)`-truncated morphisms in `𝒳` is local.

For finite `n` this is `proposition_6_4_4_7_isLocalMorphismClass`. For `n = ∞` we have
`τ≤∞ 𝒴 = 𝒴`, and every morphism is `(∞ - 2)`-truncated. This case is
`proposition_6_4_4_7_top_isLocalMorphismClass`. Both are deduced from the locality results of
`TruncatedSubcategoryLocalMorphisms`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped CategoryTheory.Prod Simplicial

universe u w

namespace HigherToposTheory.TruncatedLocalClasses

noncomputable section

open TruncatedCoproductMorphisms

/-! ### Coproduct clauses -/

/-- The coproduct clause written with `CoproductArrow` (shared by
`TruncatedSubcategoryLocalMorphisms.IsLocalMorphismClass` and
`TruncatedMorphismDescent.IsCoproductStableArrowClass`) is
`LocalMorphismClasses.IsStableUnderSmallCoproducts`. -/
theorem isCoproductStableArrowClass_iff_isStableUnderSmallCoproducts {X : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    TruncatedMorphismDescent.IsCoproductStableArrowClass.{u, w} S ↔
      LocalMorphismClasses.IsStableUnderSmallCoproducts.{u, w} S := by
  have hApex (I : Type u) (q : simplicialRightCone (nerve (Discrete I)) ⟶
      (ihom (Δ[1] : SSet.{u})).obj X) :
      apexVertex q = q.app (op ⦋0⦌) (simplicialRightConeVertex (nerve (Discrete I))) := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app (nerve (Discrete I)) ≫ q) = _
    rw [SSet.yonedaEquiv_comp]; rfl
  have hMemIff (I : Type u) (q : simplicialRightCone (nerve (Discrete I)) ⟶
      (ihom (Δ[1] : SSet.{u})).obj X) (i : I) :
      arrowVertexEquiv X (summandVertex q i) ∈ S ↔
        arrowVertexEquiv X ((simplicialRightConeDiagram.app (nerve (Discrete I)) ≫ q).app
          (op ⦋0⦌) (nerveVertex (Discrete.mk i))) ∈ S :=
    Iff.of_eq (congrArg (fun v ↦ arrowVertexEquiv X v ∈ S) (summandVertex_eq q i))
  constructor
  · intro h I _ q h₀ h₁ hMem
    exact (congrArg (fun v ↦ arrowVertexEquiv X v ∈ S) (hApex I q)).mp
      (h I q h₀ h₁ fun i ↦ (hMemIff I q i).2 (hMem i))
  · intro h I _ q h₀ h₁ hMem
    exact (congrArg (fun v ↦ arrowVertexEquiv X v ∈ S) (hApex I q)).mpr
      (h I q h₀ h₁ fun i ↦ (hMemIff I q i).1 (hMem i))

/-! ### Pushout clauses -/

/-- In a quasicategory with pushouts, a square in `Fun(Δ¹, X)` is a pushout square if and only if
its source and target squares are. -/
private theorem isPushoutSquare_iff {X : SSet.{u}} [X.Quasicategory]
    (hColim : AdmitsSmallColimits.{w} X)
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    IsPushoutSquare s ↔
      IsPushoutSquare (s ≫ arrowEndpoint X 0) ∧ IsPushoutSquare (s ≫ arrowEndpoint X 1) := by
  refine isPushoutSquare_arrow_iff (fun d ↦ ?_) s
  let : FunctorToTypes.Small.{w} (Λ[2, 0] : SSet.{u}) := fun a ↦
    small_of_injective (f := fun v : (Λ[2, 0] : SSet.{u}).obj a ↦ SSet.stdSimplex.objEquiv v.val)
      (fun _ _ h ↦ Subtype.ext (SSet.stdSimplex.objEquiv.injective h))
  exact hColim d

/-- The pushout clause of `TruncatedSubcategoryLocalMorphisms.IsLocalMorphismClass`, which tests
pushout squares on sources and targets, is `LocalMorphismClasses.IsStableUnderCartesianArrowPushouts`
in a quasicategory with `w`-small colimits. -/
private theorem truncatedSubcategory_pushout_iff {X : SSet.{u}} [X.Quasicategory]
    (hColim : AdmitsSmallColimits.{w} X) (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    (∀ q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      IsPushoutSquare (q ≫ arrowEndpoint X 0) →
      IsPushoutSquare (q ≫ arrowEndpoint X 1) →
      IsCartesianEdge (arrowEndpoint X 1)
        (TruncatedSubcategoryLocalMorphisms.squareHorizontal 0 ≫ q) →
      IsCartesianEdge (arrowEndpoint X 1)
        (TruncatedSubcategoryLocalMorphisms.squareVertical 0 ≫ q) →
      arrowVertexEquiv X
        (q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) ∈ S →
      arrowVertexEquiv X
        (q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)) ∈ S →
      arrowVertexEquiv X
        (q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)) ∈ S →
      IsCartesianEdge (arrowEndpoint X 1)
        (TruncatedSubcategoryLocalMorphisms.squareHorizontal 1 ≫ q) ∧
      IsCartesianEdge (arrowEndpoint X 1)
        (TruncatedSubcategoryLocalMorphisms.squareVertical 1 ≫ q) ∧
      arrowVertexEquiv X
        (q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)) ∈ S) ↔
      LocalMorphismClasses.IsStableUnderCartesianArrowPushouts S := by
  constructor
  · intro h σ hσ hN hW h00 h10 h01
    obtain ⟨hσ0, hσ1⟩ := (isPushoutSquare_iff hColim σ).1 hσ
    exact h σ hσ0 hσ1 hN hW h00 h10 h01
  · intro h σ hσ0 hσ1 hN hW h00 h10 h01
    exact h σ ((isPushoutSquare_iff hColim σ).2 ⟨hσ0, hσ1⟩) hN hW h00 h10 h01

/-- The pushout clause of `TruncatedMorphismDescent.IsLocalArrowClass` is
`LocalMorphismClasses.IsStableUnderCartesianArrowPushouts`, on any simplicial set. -/
private theorem truncatedMorphismDescent_pushout_iff {X : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    (∀ s : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      IsPushoutSquare s →
      IsCartesianEdge (arrowEndpoint X 1) (TruncatedMorphismDescent.squareTop ≫ s) →
      IsCartesianEdge (arrowEndpoint X 1) (TruncatedMorphismDescent.squareLeft ≫ s) →
      arrowVertexEquiv X (s.app (op ⦋0⦌) (TruncatedMorphismDescent.squareCorner 0 0)) ∈ S →
      arrowVertexEquiv X (s.app (op ⦋0⦌) (TruncatedMorphismDescent.squareCorner 1 0)) ∈ S →
      arrowVertexEquiv X (s.app (op ⦋0⦌) (TruncatedMorphismDescent.squareCorner 0 1)) ∈ S →
      IsCartesianEdge (arrowEndpoint X 1) (TruncatedMorphismDescent.squareRight ≫ s) ∧
        IsCartesianEdge (arrowEndpoint X 1) (TruncatedMorphismDescent.squareBottom ≫ s) ∧
        arrowVertexEquiv X (s.app (op ⦋0⦌) (TruncatedMorphismDescent.squareCorner 1 1)) ∈ S) ↔
      LocalMorphismClasses.IsStableUnderCartesianArrowPushouts S := by
  constructor
  · intro h σ hσ hN hW h00 h10 h01
    obtain ⟨hE, hS, h11⟩ := h σ hσ hN hW h00 h10 h01
    exact ⟨hS, hE, h11⟩
  · intro h σ hσ hN hW h00 h10 h01
    obtain ⟨hS, hE, h11⟩ := h σ hσ hN hW h00 h10 h01
    exact ⟨hE, hS, h11⟩

/-! ### The local-class predicates -/

/-- `TruncatedSubcategoryLocalMorphisms.IsLocalMorphismClass` is pullback stability together with
condition (3) of HTT Lemma 6.1.3.7, in a quasicategory with `w`-small colimits. -/
theorem truncatedSubcategory_isLocalMorphismClass_iff_coproductAndPushoutDescent
    {X : SSet.{u}} [X.Quasicategory] (hColim : AdmitsSmallColimits.{w} X)
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    TruncatedSubcategoryLocalMorphisms.IsLocalMorphismClass.{w, u} S ↔
      IsPullbackStableArrowClass S ∧
        LocalMorphismClasses.IsCoproductAndPushoutDescentArrowClass.{u, w} S :=
  and_congr_right fun _ ↦ and_congr
    (isCoproductStableArrowClass_iff_isStableUnderSmallCoproducts.{u, w} S)
    (truncatedSubcategory_pushout_iff hColim S)

/-- `TruncatedMorphismDescent.IsLocalArrowClass` is pullback stability together with condition (3)
of HTT Lemma 6.1.3.7, on any simplicial set. -/
theorem isLocalArrowClass_iff_coproductAndPushoutDescent {X : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    TruncatedMorphismDescent.IsLocalArrowClass.{u, w} S ↔
      IsPullbackStableArrowClass S ∧
        LocalMorphismClasses.IsCoproductAndPushoutDescentArrowClass.{u, w} S :=
  and_congr_right fun _ ↦ and_congr
    (isCoproductStableArrowClass_iff_isStableUnderSmallCoproducts.{u, w} S)
    (truncatedMorphismDescent_pushout_iff S)

/-- **HTT Definition 6.1.3.8.** In a quasicategory with `w`-small colimits,
`TruncatedSubcategoryLocalMorphisms.IsLocalMorphismClass` is the root predicate
`HigherToposTheory.IsLocalMorphismClass`. -/
theorem truncatedSubcategory_isLocalMorphismClass_iff {X : SSet.{u}} [X.Quasicategory]
    (hColim : AdmitsSmallColimits.{w} X) (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    TruncatedSubcategoryLocalMorphisms.IsLocalMorphismClass.{w, u} S ↔
      HigherToposTheory.IsLocalMorphismClass.{u, w} S :=
  (truncatedSubcategory_isLocalMorphismClass_iff_coproductAndPushoutDescent hColim S).trans
    (LocalMorphismClasses.rootIsLocalMorphismClass_iff_coproductAndPushoutDescent hColim S).symm

/-- **HTT Definition 6.1.3.8.** In a quasicategory with `w`-small colimits,
`TruncatedMorphismDescent.IsLocalArrowClass` is the root predicate
`HigherToposTheory.IsLocalMorphismClass`. -/
theorem isLocalArrowClass_iff {X : SSet.{u}} [X.Quasicategory]
    (hColim : AdmitsSmallColimits.{w} X) (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    TruncatedMorphismDescent.IsLocalArrowClass.{u, w} S ↔
      HigherToposTheory.IsLocalMorphismClass.{u, w} S :=
  (isLocalArrowClass_iff_coproductAndPushoutDescent S).trans
    (LocalMorphismClasses.rootIsLocalMorphismClass_iff_coproductAndPushoutDescent hColim S).symm

/-- In a quasicategory with `w`-small colimits, `TruncatedMorphismDescent.IsLocalArrowClass` is
`TruncatedSubcategoryLocalMorphisms.IsLocalMorphismClass`. -/
theorem isLocalArrowClass_iff_truncatedSubcategory {X : SSet.{u}} [X.Quasicategory]
    (hColim : AdmitsSmallColimits.{w} X) (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    TruncatedMorphismDescent.IsLocalArrowClass.{u, w} S ↔
      TruncatedSubcategoryLocalMorphisms.IsLocalMorphismClass.{w, u} S :=
  (isLocalArrowClass_iff hColim S).trans (truncatedSubcategory_isLocalMorphismClass_iff hColim S).symm

/-- **HTT Lemma 6.1.3.7, (2) ⇔ (3).** In a quasicategory with pullbacks and universal `w`-small
colimits, `TruncatedSubcategoryLocalMorphisms.IsLocalMorphismClass` is the colimit-descent
predicate `LocalMorphismClasses.IsLocalMorphismClass`. -/
theorem truncatedSubcategory_isLocalMorphismClass_iff_localMorphismClasses {X : SSet.{u}}
    [X.Quasicategory] (hPb : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : AdmitsSmallColimits.{w} X) (hUniv : HasSmallUniversalColimits.{u, w} X)
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    TruncatedSubcategoryLocalMorphisms.IsLocalMorphismClass.{w, u} S ↔
      LocalMorphismClasses.IsLocalMorphismClass.{u, w} S :=
  (truncatedSubcategory_isLocalMorphismClass_iff_coproductAndPushoutDescent hColim S).trans
    (LocalMorphismClasses.isLocalMorphismClass_iff_coproductAndPushoutDescent hPb hColim hUniv S).symm

/-- **HTT Lemma 6.1.3.7, (2) ⇔ (3).** In a quasicategory with pullbacks and universal `w`-small
colimits, `TruncatedMorphismDescent.IsLocalArrowClass` is the colimit-descent predicate
`LocalMorphismClasses.IsLocalMorphismClass`. -/
theorem isLocalArrowClass_iff_localMorphismClasses {X : SSet.{u}} [X.Quasicategory]
    (hPb : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : AdmitsSmallColimits.{w} X) (hUniv : HasSmallUniversalColimits.{u, w} X)
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    TruncatedMorphismDescent.IsLocalArrowClass.{u, w} S ↔
      LocalMorphismClasses.IsLocalMorphismClass.{u, w} S :=
  (isLocalArrowClass_iff_coproductAndPushoutDescent S).trans
    (LocalMorphismClasses.isLocalMorphismClass_iff_coproductAndPushoutDescent hPb hColim hUniv S).symm

/-! ### HTT Proposition 6.4.4.7 -/

/-- **HTT Proposition 6.4.4.7** (finite `n`). Let `𝒴` be an `∞`-topos and `𝒳 = τ≤n 𝒴`. Then
the class of `(n - 2)`-truncated morphisms in `𝒳` is local (Definition 6.1.3.8). -/
theorem proposition_6_4_4_7_isLocalMorphismClass {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (n : ℕ) :
    let : (truncatedObjects (n : ℤ) Y : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    HigherToposTheory.IsLocalMorphismClass.{u + 1, u}
      (truncatedEdges (truncatedObjects (n : ℤ) Y : SSet.{u + 1}) ((n : ℤ) - 2)) :=
  let : (truncatedObjects (n : ℤ) Y : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  (truncatedSubcategory_isLocalMorphismClass_iff
    (hY.admitsSmallColimits_truncatedObjects (by omega)) _).1
    (TruncatedSubcategoryLocalMorphisms.proposition_6_4_4_7 hY n)

/-- **HTT Proposition 6.4.4.7** (`n = ∞`). In an `∞`-topos `𝒴 = τ≤∞ 𝒴` the class of all
morphisms is local (Definition 6.1.3.8). -/
theorem proposition_6_4_4_7_top_isLocalMorphismClass {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) :
    HigherToposTheory.IsLocalMorphismClass.{u + 1, u}
      (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ Y)) :=
  (truncatedSubcategory_isLocalMorphismClass_iff hY.admitsSmallColimits _).1
    (TruncatedSubcategoryLocalMorphisms.proposition_6_4_4_7_top hY)

/-- The `n`-topos form of HTT Proposition 6.4.4.7: for an `∞`-topos `𝒴` and `n : ℕ`, the class
of `(n - 2)`-truncated morphisms in the `n`-topos `τ≤(n - 1) 𝒴` is local (Definition 6.1.3.8). -/
theorem proposition_6_4_4_7_nTopos_isLocalMorphismClass {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (n : ℕ) :
    let : (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    HigherToposTheory.IsLocalMorphismClass.{u + 1, u}
      (truncatedEdges (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}) ((n : ℤ) - 2)) :=
  let : (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  (truncatedSubcategory_isLocalMorphismClass_iff
    (hY.admitsSmallColimits_truncatedObjects (by omega)) _).1
    (TruncatedSubcategoryLocalMorphisms.proposition_6_4_4_7_nTopos hY n)

end

end HigherToposTheory.TruncatedLocalClasses

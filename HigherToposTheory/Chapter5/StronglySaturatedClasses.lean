module

public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.StronglySaturatedClosure
public import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
public import HigherToposTheory.Chapter5.YonedaColimitGeneration

import HigherToposTheory.Chapter6.SquareShapeCharts
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter6.SquareShapeCharts

/-!
# Strongly saturated classes of morphisms

[HTT Definition 5.5.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=494)
(April 9, 2017, printed pp. 476–477) defines a *strongly saturated* class `S` of morphisms in an
∞-category `C` (admitting small colimits) by three literal conditions:

1. **Stability under pushouts (`IsStableUnderPushouts`)**: for every pushout square
   `σ : Δ¹ ⊗ Δ¹ ⟶ C` (`IsPushoutSquare σ`), if its top morphism `squareTopEdge σ` belongs to `S`,
   then so does its bottom morphism `squareBottomEdge σ` (equivalently, by square transposition,
   if its left morphism belongs to `S`, then so does its right morphism).
2. **Stability under small colimits (`IsStableUnderSmallColimits (arrowObjectProperty S)`)**: the
   full subcategory `arrowFullSubcategory S` of `Fun(Δ¹, C)` spanned by `S` is stable under
   `w`-small colimits (HTT Definition 5.1.5.7).
3. **Two-out-of-three (`HasTwoOfThree`)**: for every 2-simplex `σ : Δ² ⟶ C`, if any two of its
   three boundary edges `δ₂ ≫ σ`, `δ₀ ≫ σ`, and `δ₁ ≫ σ` belong to `S`, then so does the third.

This module proves that the literal 3-clause definition `IsStronglySaturatedClass.{u, w} S` is
unconditionally equivalent to `LocalEquivalences.IsStronglySaturated.{u, w} S` (without adding
extra hypotheses), connecting Definition 5.5.4.5 directly to Remarks 5.5.4.6–5.5.4.7, Example
5.5.4.9, and Lemma 5.5.4.11 already formalized in the Book.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u w

namespace HigherToposTheory.StronglySaturatedClasses

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Boundary edges of a commutative square `Δ¹ ⊗ Δ¹ ⟶ C` -/

/-- The top horizontal edge `(0, 0) → (1, 0)` of a square `σ : Δ¹ ⊗ Δ¹ ⟶ C`. -/
@[expose] def squareTopEdge {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (Δ[1] : SSet.{u}) ⟶ C :=
  CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
    (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ σ

/-- The bottom horizontal edge `(0, 1) → (1, 1)` of a square `σ : Δ¹ ⊗ Δ¹ ⟶ C`. -/
@[expose] def squareBottomEdge {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (Δ[1] : SSet.{u}) ⟶ C :=
  CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
    (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ σ

/-- The left vertical edge `(0, 0) → (0, 1)` of a square `σ : Δ¹ ⊗ Δ¹ ⟶ C`. -/
@[expose] def squareLeftEdge {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (Δ[1] : SSet.{u}) ⟶ C :=
  CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (𝟙 (Δ[1] : SSet.{u})) ≫ σ

/-- The right vertical edge `(1, 0) → (1, 1)` of a square `σ : Δ¹ ⊗ Δ¹ ⟶ C`. -/
@[expose] def squareRightEdge {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (Δ[1] : SSet.{u}) ⟶ C :=
  CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1))
    (𝟙 (Δ[1] : SSet.{u})) ≫ σ

@[simp]
theorem squareTopEdge_braiding {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    squareTopEdge ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ) = squareLeftEdge σ := by
  dsimp only [squareTopEdge, squareLeftEdge]
  rw [← Category.assoc]
  rfl

@[simp]
theorem squareBottomEdge_braiding {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    squareBottomEdge ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ) = squareRightEdge σ := by
  dsimp only [squareBottomEdge, squareRightEdge]
  rw [← Category.assoc]
  rfl

/-! ### The three clauses of HTT Definition 5.5.4.5 -/

/-- **HTT Definition 5.5.4.5 (1).** A collection of morphisms `S` of `C` is stable under pushouts
if for every pushout square `σ : Δ¹ ⊗ Δ¹ ⟶ C`, whenever the top edge belongs to `S`, so does the
bottom edge. -/
@[expose] def IsStableUnderPushouts {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) : Prop :=
  ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
    IsPushoutSquare σ → squareTopEdge σ ∈ S → squareBottomEdge σ ∈ S

/-- The object property on `h(Fun(Δ¹, C))` selecting the morphisms in `S`. -/
@[expose] def arrowObjectProperty {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj C).HomotopyCategory :=
  fun x ↦ edgeOfArrowVertex (SSet.HomotopyCategory.objEquiv x) ∈ S

/-- The full subcategory of `Fun(Δ¹, C)` spanned by a class of morphisms `S`. -/
@[expose] def arrowFullSubcategory {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex :=
  fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj C) (arrowObjectProperty S)

@[simp]
theorem mem_arrowFullSubcategory_obj_zero {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C))
    (x : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    x ∈ (arrowFullSubcategory S).obj (op ⦋0⦌) ↔ edgeOfArrowVertex x ∈ S := by
  unfold arrowFullSubcategory arrowObjectProperty
  rw [mem_fullSubcategory_obj_zero]
  change edgeOfArrowVertex (SSet.HomotopyCategory.objEquiv
    (SSet.HomotopyCategory.objEquiv.symm x)) ∈ S ↔ _
  rw [Equiv.apply_symm_apply]

/-- **HTT Definition 5.5.4.5 (3).** A collection of morphisms `S` of `C` satisfies the
two-out-of-three property if for every 2-simplex `σ : Δ² ⟶ C`, whenever any two of its three
boundary edges `f = δ₂ ≫ σ`, `g = δ₀ ≫ σ`, and `h = δ₁ ≫ σ` belong to `S`, so does the third. -/
@[expose] def HasTwoOfThree {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) : Prop :=
  ∀ σ : (Δ[2] : SSet.{u}) ⟶ C,
    (stdSimplex.δ (2 : Fin 3) ≫ σ ∈ S → stdSimplex.δ (0 : Fin 3) ≫ σ ∈ S →
      stdSimplex.δ (1 : Fin 3) ≫ σ ∈ S) ∧
    (stdSimplex.δ (2 : Fin 3) ≫ σ ∈ S → stdSimplex.δ (1 : Fin 3) ≫ σ ∈ S →
      stdSimplex.δ (0 : Fin 3) ≫ σ ∈ S) ∧
    (stdSimplex.δ (0 : Fin 3) ≫ σ ∈ S → stdSimplex.δ (1 : Fin 3) ≫ σ ∈ S →
      stdSimplex.δ (2 : Fin 3) ≫ σ ∈ S)

/-- **HTT Definition 5.5.4.5.** Let `C` be an ∞-category admitting `w`-small colimits and let `S`
be a collection of morphisms of `C`. We say that `S` is *strongly saturated* if:
1. `S` is stable under pushouts in `C` (`IsStableUnderPushouts S`),
2. the full subcategory of `Fun(Δ¹, C)` spanned by `S` is stable under `w`-small colimits
   (`IsStableUnderSmallColimits.{w, u} (arrowObjectProperty S)`), and
3. `S` satisfies the two-out-of-three property on every 2-simplex of `C` (`HasTwoOfThree S`).

The universe `w` of small indexing shapes is independent of the ambient universe `u`. -/
structure IsStronglySaturatedClass {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) : Prop where
  stableUnderPushouts : IsStableUnderPushouts S
  stableUnderSmallColimits : IsStableUnderSmallColimits.{w, u} (arrowObjectProperty S)
  twoOfThree : HasTwoOfThree S

/-! ### Comparison of pushout square charts and transposition symmetry -/

private theorem spanCoconeTriangle_inl (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) :
    stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫ spanCoconeTriangle leg =
      leg ≫ LeanFormalizations.Quasicategories.simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] := by
  unfold spanCoconeTriangle
  rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact LeanFormalizations.Quasicategories.simplicialJoinInl_naturality leg (𝟙 Δ[0])

private theorem spanCoconeTriangle_inr (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) :
    stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫ spanCoconeTriangle leg =
      LeanFormalizations.Quasicategories.simplicialJoinInr (Λ[2, 0] : SSet.{u}) Δ[0] := by
  unfold spanCoconeTriangle
  rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality leg (𝟙 Δ[0])).trans
    (Category.id_comp _)

private theorem cospanConeTriangle_inl (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) :
    stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫ cospanConeTriangle leg =
      LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] (Λ[2, 2] : SSet.{u}) := by
  unfold cospanConeTriangle
  rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality (𝟙 Δ[0]) leg).trans
    (Category.id_comp _)

private theorem cospanConeTriangle_inr (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) :
    stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫ cospanConeTriangle leg =
      leg ≫ LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] (Λ[2, 2] : SSet.{u}) := by
  unfold cospanConeTriangle
  rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 Δ[0]) leg

private theorem fiberCofiberSquareShapeIso_hom_comp_horn20RightConeIsoSquare :
    fiberCofiberSquareShapeIso.{u}.hom ≫ horn20RightConeIsoSquare.hom =
      horn22LeftConeIsoSquare.hom := by
  apply (cancel_mono squareIsoNerve.{u}.hom).1
  rw [Category.assoc]
  apply isPushout_cospanCone.hom_ext
  · rw [← Category.assoc, fiberCofiberSquareShapeIso_first_triangle]
    apply nerve_poset_hom_ext
    intro v
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have hSpanInl :
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫
            spanCoconeTriangle SSet.horn₂₀.ι₀₁ ≫ horn20RightConeIsoSquare.hom ≫
              squareIsoNerve.hom =
          SSet.horn₂₀.ι₀₁ ≫ horn20IsoNerveSpan.hom ≫
            nerveMap
              { obj := fun p : SpanPoset.{u} ↦ ⟨p.down.1⟩
                map := fun {x y} h ↦ homOfLE (show (⟨x.down.1⟩ : SquarePoset.{u}) ≤ ⟨y.down.1⟩ from
                  have hxy : x ≤ y := leOfHom h
                  hxy) } := by
      rw [← Category.assoc, spanCoconeTriangle_inl, Category.assoc]
      exact congrArg (SSet.horn₂₀.ι₀₁ ≫ ·) horn20RightConeIsoSquare_hom_inl.{u}
    have hSpanInr :
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫
            spanCoconeTriangle SSet.horn₂₀.ι₀₁ ≫ horn20RightConeIsoSquare.hom ≫
              squareIsoNerve.hom =
          SSet.const ((Functor.const _).obj (⟨(1, 1)⟩ : SquarePoset.{u})) := by
      rw [← Category.assoc, spanCoconeTriangle_inr]
      exact horn20RightConeIsoSquare_hom_inr.{u}
    have hCospanInl :
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫
            cospanConeTriangle SSet.horn₂₂.ι₀₂ ≫ horn22LeftConeIsoSquare.hom ≫
              squareIsoNerve.hom =
          stdZeroIsoNerveDiscretePUnit.hom ≫
            nerveMap (Join.inclLeft (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
            joinCospanNerveIsoSquare.hom := by
      rw [← Category.assoc, cospanConeTriangle_inl]
      exact simplicialJoinInl_horn22LeftConeIsoSquare.{u}
    have hCospanInr :
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
            cospanConeTriangle SSet.horn₂₂.ι₀₂ ≫ horn22LeftConeIsoSquare.hom ≫
              squareIsoNerve.hom =
          SSet.horn₂₂.ι₀₂ ≫ horn22IsoNerveCospan.hom ≫
            nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
            joinCospanNerveIsoSquare.hom := by
      rw [← Category.assoc, cospanConeTriangle_inr, Category.assoc]
      exact congrArg (SSet.horn₂₂.ι₀₂ ≫ ·) simplicialJoinInr_horn22LeftConeIsoSquare.{u}
    refine ComposableArrows.ext₀ ?_
    fin_cases k
    · have h1 := congrArg (fun f ↦ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0) hSpanInl
      have h2 := congrArg (fun f ↦ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0) hCospanInl
      exact h1.trans h2.symm
    · have h1 := congrArg (fun f ↦ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).obj 0) hSpanInl
      have h2 := congrArg (fun f ↦ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0) hCospanInr
      exact h1.trans h2.symm
    · have h1 := congrArg (fun f ↦ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0) hSpanInr
      have h2 := congrArg (fun f ↦ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).obj 0) hCospanInr
      exact h1.trans h2.symm
  · rw [← Category.assoc, fiberCofiberSquareShapeIso_second_triangle]
    apply nerve_poset_hom_ext
    intro v
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have hSpanInl :
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫
            spanCoconeTriangle SSet.horn₂₀.ι₀₂ ≫ horn20RightConeIsoSquare.hom ≫
              squareIsoNerve.hom =
          SSet.horn₂₀.ι₀₂ ≫ horn20IsoNerveSpan.hom ≫
            nerveMap
              { obj := fun p : SpanPoset.{u} ↦ ⟨p.down.1⟩
                map := fun {x y} h ↦ homOfLE (show (⟨x.down.1⟩ : SquarePoset.{u}) ≤ ⟨y.down.1⟩ from
                  have hxy : x ≤ y := leOfHom h
                  hxy) } := by
      rw [← Category.assoc, spanCoconeTriangle_inl, Category.assoc]
      exact congrArg (SSet.horn₂₀.ι₀₂ ≫ ·) horn20RightConeIsoSquare_hom_inl.{u}
    have hSpanInr :
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫
            spanCoconeTriangle SSet.horn₂₀.ι₀₂ ≫ horn20RightConeIsoSquare.hom ≫
              squareIsoNerve.hom =
          SSet.const ((Functor.const _).obj (⟨(1, 1)⟩ : SquarePoset.{u})) := by
      rw [← Category.assoc, spanCoconeTriangle_inr]
      exact horn20RightConeIsoSquare_hom_inr.{u}
    have hCospanInl :
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫
            cospanConeTriangle SSet.horn₂₂.ι₁₂ ≫ horn22LeftConeIsoSquare.hom ≫
              squareIsoNerve.hom =
          stdZeroIsoNerveDiscretePUnit.hom ≫
            nerveMap (Join.inclLeft (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
            joinCospanNerveIsoSquare.hom := by
      rw [← Category.assoc, cospanConeTriangle_inl]
      exact simplicialJoinInl_horn22LeftConeIsoSquare.{u}
    have hCospanInr :
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
            cospanConeTriangle SSet.horn₂₂.ι₁₂ ≫ horn22LeftConeIsoSquare.hom ≫
              squareIsoNerve.hom =
          SSet.horn₂₂.ι₁₂ ≫ horn22IsoNerveCospan.hom ≫
            nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
            joinCospanNerveIsoSquare.hom := by
      rw [← Category.assoc, cospanConeTriangle_inr, Category.assoc]
      exact congrArg (SSet.horn₂₂.ι₁₂ ≫ ·) simplicialJoinInr_horn22LeftConeIsoSquare.{u}
    refine ComposableArrows.ext₀ ?_
    fin_cases k
    · have h1 := congrArg (fun f ↦ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0) hSpanInl
      have h2 := congrArg (fun f ↦ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0) hCospanInl
      exact h1.trans h2.symm
    · have h1 := congrArg (fun f ↦ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).obj 0) hSpanInl
      have h2 := congrArg (fun f ↦ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0) hCospanInr
      exact h1.trans h2.symm
    · have h1 := congrArg (fun f ↦ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0) hSpanInr
      have h2 := congrArg (fun f ↦ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).obj 0) hCospanInr
      exact h1.trans h2.symm

/-- The coherent pushout square of an edge `s` of `Fun(Δ¹, C)` coincides literally with the
transport of its uncurried square `uncurry s : Δ¹ ⊗ Δ¹ ⟶ C` along `horn20RightConeIsoSquare`. -/
theorem arrowCoherentPushoutSquare_eq_horn20RightConeIsoSquare {C : SSet.{u}}
    (s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    arrowCoherentPushoutSquare s = horn20RightConeIsoSquare.hom ≫ uncurry s := by
  have hshape :
      fiberCofiberSquareShapeIso.{u}.inv ≫ horn22LeftConeIsoSquare.hom =
        horn20RightConeIsoSquare.hom := by
    rw [Iso.inv_comp_eq]
    exact fiberCofiberSquareShapeIso_hom_comp_horn20RightConeIsoSquare.symm
  rw [arrowCoherentPushoutSquare, arrowCoherentSquare_eq]
  change fiberCofiberSquareShapeIso.inv ≫
      (cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫ uncurry s = _
  rw [← horn22LeftConeIsoSquare_hom_eq, ← Category.assoc, hshape]

/-- An edge `s` of `Fun(Δ¹, C)` defines a pushout square in the sense of `arrowCoherentPushoutSquare`
if and only if its uncurried square `uncurry s : Δ¹ ⊗ Δ¹ ⟶ C` satisfies `IsPushoutSquare`. -/
theorem isColimitDiagram_arrowCoherentPushoutSquare_iff {C : SSet.{u}}
    (s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    IsColimitDiagram (arrowCoherentPushoutSquare s) ↔ IsPushoutSquare (uncurry s) := by
  rw [arrowCoherentPushoutSquare_eq_horn20RightConeIsoSquare, IsPushoutSquare]

private theorem edgeOfArrowVertex_curry_app {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (i : Fin 2) :
    edgeOfArrowVertex ((curry σ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
      CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
        (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ σ := by
  rw [edgeOfArrowVertex, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry,
    ← Category.assoc, SSet.yonedaEquiv_symm_zero]
  rfl

private def spanPosetSwap : SpanPoset.{u} ≃o SpanPoset.{u} where
  toFun p := ⟨⟨(p.down.1.2, p.down.1.1), by
    rcases p with ⟨⟨⟨a, b⟩, h⟩⟩
    dsimp only
    fin_cases a <;> fin_cases b
    · exact by decide
    · exact by decide
    · exact by decide
    · exact absurd rfl h⟩⟩
  invFun p := ⟨⟨(p.down.1.2, p.down.1.1), by
    rcases p with ⟨⟨⟨a, b⟩, h⟩⟩
    dsimp only
    fin_cases a <;> fin_cases b
    · exact by decide
    · exact by decide
    · exact by decide
    · exact absurd rfl h⟩⟩
  left_inv p := by rcases p with ⟨⟨⟨a, b⟩, h⟩⟩; rfl
  right_inv p := by rcases p with ⟨⟨⟨a, b⟩, h⟩⟩; rfl
  map_rel_iff' {p q} := by
    rcases p with ⟨⟨⟨a, b⟩, hp⟩⟩
    rcases q with ⟨⟨⟨c, d⟩, hq⟩⟩
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩

private def swapHorn20 : (horn 2 (0 : Fin 3) : SSet.{u}) ≅ (horn 2 (0 : Fin 3) : SSet.{u}) :=
  horn20IsoNerveSpan ≪≫ nerveIsoOfOrderIso spanPosetSwap ≪≫ horn20IsoNerveSpan.symm

private theorem swapHorn20_horn20RightConeIsoSquare :
    HigherToposTheory.simplicialJoinBifunctor.map (swapHorn20.{u}.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        horn20RightConeIsoSquare.hom =
      horn20RightConeIsoSquare.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
  apply (cancel_mono squareIsoNerve.{u}.hom).1
  apply nerve_poset_join_hom_ext
  · intro x
    have hEqL :
        HigherToposTheory.simplicialJoinInl (horn 2 (0 : Fin 3) : SSet.{u}) (Δ[0] : SSet.{u}) ≫
            (HigherToposTheory.simplicialJoinBifunctor.map
                (swapHorn20.{u}.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
              horn20RightConeIsoSquare.hom) ≫ squareIsoNerve.hom =
          swapHorn20.{u}.hom ≫ horn20IsoNerveSpan.hom ≫
            nerveMap
              { obj := fun p : SpanPoset.{u} ↦ ⟨p.down.1⟩
                map := fun {x y} h ↦ homOfLE (show (⟨x.down.1⟩ : SquarePoset.{u}) ≤ ⟨y.down.1⟩ from
                  have hxy : x ≤ y := leOfHom h
                  hxy) } := by
      rw [← Category.assoc, ← Category.assoc, HigherToposTheory.simplicialJoinInl_naturality,
        Category.assoc, Category.assoc]
      exact congrArg (swapHorn20.{u}.hom ≫ ·) horn20RightConeIsoSquare_hom_inl.{u}
    have hL := congrArg (fun f ↦ f.app (op ⦋0⦌) x) hEqL
    have hEqR :
        HigherToposTheory.simplicialJoinInl (horn 2 (0 : Fin 3) : SSet.{u}) (Δ[0] : SSet.{u}) ≫
            (horn20RightConeIsoSquare.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫
              squareIsoNerve.hom =
          (horn20IsoNerveSpan.hom ≫
            nerveMap
              { obj := fun p : SpanPoset.{u} ↦ ⟨p.down.1⟩
                map := fun {x y} h ↦ homOfLE (show (⟨x.down.1⟩ : SquarePoset.{u}) ≤ ⟨y.down.1⟩ from
                  have hxy : x ≤ y := leOfHom h
                  hxy) }) ≫
            squareIsoNerve.inv ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ squareIsoNerve.hom := by
      rw [← horn20RightConeIsoSquare_hom_inl.{u}]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have hR := congrArg (fun f ↦ f.app (op ⦋0⦌) x) hEqR
    refine hL.trans (Eq.trans ?_ hR.symm)
    refine ComposableArrows.ext₀ ?_
    obtain ⟨x, hx⟩ := x
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases k <;> rfl
  · intro y
    have hEqL :
        HigherToposTheory.simplicialJoinInr (horn 2 (0 : Fin 3) : SSet.{u}) (Δ[0] : SSet.{u}) ≫
            (HigherToposTheory.simplicialJoinBifunctor.map
                (swapHorn20.{u}.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
              horn20RightConeIsoSquare.hom) ≫ squareIsoNerve.hom =
          SSet.const ((Functor.const _).obj (⟨(1, 1)⟩ : SquarePoset.{u})) := by
      rw [← Category.assoc, ← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality,
        Category.id_comp, Category.assoc]
      exact horn20RightConeIsoSquare_hom_inr.{u}
    have hL := congrArg (fun f ↦ f.app (op ⦋0⦌) y) hEqL
    have hEqR :
        HigherToposTheory.simplicialJoinInr (horn 2 (0 : Fin 3) : SSet.{u}) (Δ[0] : SSet.{u}) ≫
            (horn20RightConeIsoSquare.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫
              squareIsoNerve.hom =
          SSet.const ((Functor.const _).obj (⟨(1, 1)⟩ : SquarePoset.{u})) ≫
            squareIsoNerve.inv ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ squareIsoNerve.hom := by
      rw [← horn20RightConeIsoSquare_hom_inr.{u}]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have hR := congrArg (fun f ↦ f.app (op ⦋0⦌) y) hEqR
    refine hL.trans (Eq.trans ?_ hR.symm)
    refine ComposableArrows.ext₀ ?_
    rfl

/-- Transposing a square `σ : Δ¹ ⊗ Δ¹ ⟶ C` preserves the pushout-square condition. -/
theorem isPushoutSquare_braiding_iff {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ) ↔ IsPushoutSquare σ := by
  rw [IsPushoutSquare, IsPushoutSquare, ← Category.assoc, ← swapHorn20_horn20RightConeIsoSquare,
    Category.assoc]
  exact (isColimitDiagram_iff_of_iso swapHorn20 (horn20RightConeIsoSquare.hom ≫ σ)).symm

/-- Pushout stability along top/bottom edges is equivalent to pushout stability along left/right
edges. -/
theorem isStableUnderPushouts_iff_left_right {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    IsStableUnderPushouts S ↔
      ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
        IsPushoutSquare σ → squareLeftEdge σ ∈ S → squareRightEdge σ ∈ S := by
  constructor
  · intro h σ hσ hleft
    have h' := h ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ)
      ((isPushoutSquare_braiding_iff σ).2 hσ) (by simpa using hleft)
    simpa using h'
  · intro h σ hσ htop
    have h' := h ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ)
      ((isPushoutSquare_braiding_iff σ).2 hσ) (by
        rw [← squareTopEdge_braiding, ← Category.assoc, SymmetricCategory.symmetry,
          Category.id_comp]
        exact htop)
    rwa [← squareBottomEdge_braiding, ← Category.assoc, SymmetricCategory.symmetry,
      Category.id_comp] at h'

/-- Clause (1) of HTT Definition 5.5.4.5 agrees with the `pushout` field of
`LocalEquivalences.IsStronglySaturated`. -/
theorem isStableUnderPushouts_iff_arrowCoherentPushoutSquare {C : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    IsStableUnderPushouts S ↔
      ∀ {s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C},
        IsColimitDiagram (arrowCoherentPushoutSquare s) →
        edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∈ S →
        edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ∈ S := by
  constructor
  · intro h s hs h0
    have hσ := (isColimitDiagram_arrowCoherentPushoutSquare_iff s).1 hs
    have htop : squareTopEdge (uncurry s) ∈ S := by
      dsimp only [squareTopEdge]
      rw [← edgeOfArrowVertex_curry_app (uncurry s) 0, curry_uncurry]
      exact h0
    have hbot := h (uncurry s) hσ htop
    dsimp only [squareBottomEdge] at hbot
    rwa [← edgeOfArrowVertex_curry_app (uncurry s) 1, curry_uncurry] at hbot
  · intro h σ hσ htop
    have hs : IsColimitDiagram (arrowCoherentPushoutSquare (curry σ)) :=
      (isColimitDiagram_arrowCoherentPushoutSquare_iff (curry σ)).2 (by rwa [uncurry_curry])
    have h0 : edgeOfArrowVertex ((curry σ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∈ S := by
      rw [edgeOfArrowVertex_curry_app]
      exact htop
    have h1 := h hs h0
    rw [edgeOfArrowVertex_curry_app] at h1
    exact h1

/-! ### Comparison of Clause (2) (full-subcategory colimit stability) -/

/-- Clause (2) of HTT Definition 5.5.4.5 — stability of the full subcategory of `Fun(Δ¹, C)`
spanned by `S` under `w`-small colimits — agrees unconditionally with the `colimit` field of
`LocalEquivalences.IsStronglySaturated`. -/
theorem isStableUnderSmallColimits_arrowObjectProperty_iff {C : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    IsStableUnderSmallColimits.{w, u} (arrowObjectProperty S) ↔
      ∀ {K : SSet.{u}} {q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C},
        FunctorToTypes.Small.{w} K →
        IsColimitDiagram q →
        (∀ x : K _⦋0⦌,
          edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x) ∈ S) →
        edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S := by
  constructor
  · intro h K q hK hq hBase
    let : FunctorToTypes.Small.{w} K := hK
    have hrange :
        SSet.Subcomplex.range (simplicialRightConeDiagram.app K ≫ q) ≤
          fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj C) (arrowObjectProperty S) :=
      range_le_fullSubcategory_of_vertices (arrowObjectProperty S)
        (simplicialRightConeDiagram.app K ≫ q) (fun x ↦ by
          change edgeOfArrowVertex (SSet.HomotopyCategory.objEquiv
            (SSet.HomotopyCategory.objEquiv.symm _)) ∈ S
          rw [Equiv.apply_symm_apply]
          exact hBase x)
    let p : K ⟶ (fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj C) (arrowObjectProperty S) :
        SSet.{u}) :=
      SSet.Subcomplex.lift (simplicialRightConeDiagram.app K ≫ q) hrange
    have hp : simplicialRightConeDiagram.app K ≫ q =
        p ≫ (fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj C) (arrowObjectProperty S)).ι :=
      (SSet.Subcomplex.lift_ι _ _).symm
    have hApex := h.mem_apex p q hp hq
    change edgeOfArrowVertex (SSet.HomotopyCategory.objEquiv
      (SSet.HomotopyCategory.objEquiv.symm _)) ∈ S at hApex
    rwa [Equiv.apply_symm_apply] at hApex
  · intro h K hK p c hp hc
    have hBase : ∀ x : K _⦋0⦌,
        edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) x) ∈ S := by
      intro x
      rw [hp]
      exact (mem_arrowFullSubcategory_obj_zero S _).1 ((p.app (op ⦋0⦌) x).property)
    have hApex : edgeOfArrowVertex (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S :=
      h hK hc hBase
    have hrange :
        SSet.Subcomplex.range c ≤
          fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj C) (arrowObjectProperty S) := by
      apply simplicialJoin_range_le_fullSubcategory (arrowObjectProperty S) c
      · change SSet.Subcomplex.range (simplicialRightConeDiagram.app K ≫ c) ≤
          fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj C) (arrowObjectProperty S)
        rw [hp]
        rintro d _ ⟨x, rfl⟩
        exact (p.app d x).property
      · apply range_le_fullSubcategory_of_vertices (arrowObjectProperty S)
        intro v
        have hv : v = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
          apply stdSimplex.objEquiv.injective
          ext i
          exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
        subst hv
        change edgeOfArrowVertex (SSet.HomotopyCategory.objEquiv
          (SSet.HomotopyCategory.objEquiv.symm _)) ∈ S
        rw [Equiv.apply_symm_apply]
        exact hApex
    refine ⟨SSet.Subcomplex.lift c hrange,
      (cancel_mono (fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj C)
        (arrowObjectProperty S)).ι).1 ?_,
      SSet.Subcomplex.lift_ι c hrange⟩
    rw [Category.assoc, SSet.Subcomplex.lift_ι, hp]

/-! ### Exact equivalence with `LocalEquivalences.IsStronglySaturated` -/

/-- **Equivalence between literal HTT Definition 5.5.4.5 and `LocalEquivalences.IsStronglySaturated`.**
This equivalence holds unconditionally for every simplicial set `C` and every smallness universe `w`. -/
theorem isStronglySaturatedClass_iff_localEquivalences {C : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    IsStronglySaturatedClass.{u, w} S ↔ LocalEquivalences.IsStronglySaturated.{u, w} S := by
  constructor
  · intro h
    exact
      { pushout := (isStableUnderPushouts_iff_arrowCoherentPushoutSquare S).1 h.stableUnderPushouts
        colimit :=
          (isStableUnderSmallColimits_arrowObjectProperty_iff.{u, w} S).1
            h.stableUnderSmallColimits
        twoOfThree := h.twoOfThree }
  · intro h
    exact
      { stableUnderPushouts :=
          (isStableUnderPushouts_iff_arrowCoherentPushoutSquare S).2 h.pushout
        stableUnderSmallColimits :=
          (isStableUnderSmallColimits_arrowObjectProperty_iff.{u, w} S).2 h.colimit
        twoOfThree := h.twoOfThree }

/-! ### Direct bridges to HTT 5.5.4.6, 5.5.4.7, 5.5.4.9, and 5.5.4.11 -/

/-- The class of all morphisms of `C` is strongly saturated. -/
theorem isStronglySaturatedClass_univ (C : SSet.{u}) :
    IsStronglySaturatedClass.{u, w} (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ C)) :=
  (isStronglySaturatedClass_iff_localEquivalences _).2
    { pushout := fun _ _ ↦ trivial
      colimit := fun _ _ _ ↦ trivial
      twoOfThree := fun _ ↦ ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩ }

/-- **HTT Remark 5.5.4.6 (equivalences).** In an ∞-category admitting `w`-small colimits, every
strongly saturated class contains all equivalences. -/
theorem IsStronglySaturatedClass.mem_of_isEquivalenceEdge {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsStronglySaturatedClass.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C)
    {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : IsEquivalenceEdge f) : f ∈ S :=
  ((isStronglySaturatedClass_iff_localEquivalences S).1 hS).mem_of_isEquivalenceEdge
    (hasInitialObject_of_admitsSmallColimits hC) hf

/-- **HTT Remark 5.5.4.6 (homotopy invariance).** Homotopic morphisms with the same endpoints
belong to a strongly saturated class together. -/
theorem IsStronglySaturatedClass.mem_iff_of_homMk_eq {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsStronglySaturatedClass.{u, w} S)
    {x y : C _⦋0⦌} {f g : SSet.Edge x y}
    (h : HomotopyCategory.homMk f = HomotopyCategory.homMk g) :
    SSet.yonedaEquiv.symm f.edge ∈ S ↔ SSet.yonedaEquiv.symm g.edge ∈ S :=
  ((isStronglySaturatedClass_iff_localEquivalences S).1 hS).mem_iff_of_homMk_eq h

/-- **HTT Remark 5.5.4.6 (retracts).** A strongly saturated class is closed under retracts in the
homotopy category of `Fun(Δ¹, C)`. -/
theorem IsStronglySaturatedClass.mem_of_isEdgeRetract {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsStronglySaturatedClass.{u, w} S)
    {f g : (Δ[1] : SSet.{u}) ⟶ C} (h : IsEdgeRetract f g) (hg : g ∈ S) : f ∈ S :=
  ((isStronglySaturatedClass_iff_localEquivalences S).1 hS).mem_of_isEdgeRetract h hg

/-- **HTT Remark 5.5.4.7 (intersections).** Any intersection of strongly saturated classes is
strongly saturated. -/
theorem isStronglySaturatedClass_sInter {C : SSet.{u}}
    (classes : Set (Set ((Δ[1] : SSet.{u}) ⟶ C)))
    (h : ∀ S ∈ classes, IsStronglySaturatedClass.{u, w} S) :
    IsStronglySaturatedClass.{u, w} (⋂₀ classes) :=
  (isStronglySaturatedClass_iff_localEquivalences _).2
    (isStronglySaturated_sInter classes fun S hS ↦
      (isStronglySaturatedClass_iff_localEquivalences S).1 (h S hS))

/-- **HTT Remark 5.5.4.7 (closure).** `stronglySaturatedClosure.{u, w} S` is the least strongly
saturated class containing `S`. -/
theorem isLeast_stronglySaturatedClosure_class {C : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    IsLeast {T | IsStronglySaturatedClass.{u, w} T ∧ S ⊆ T}
      (stronglySaturatedClosure.{u, w} S) := by
  simpa only [isStronglySaturatedClass_iff_localEquivalences] using
    isLeast_stronglySaturatedClosure.{u, w} S

/-- **HTT Example 5.5.4.9.** In an ∞-category admitting `w`-small colimits, the equivalences form
the smallest strongly saturated class. -/
theorem isLeast_isStronglySaturatedClass_equivalences {C : SSet.{u}} [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) :
    IsLeast {S | IsStronglySaturatedClass.{u, w} (C := C) S} {f | IsEquivalenceEdge f} := by
  simpa only [isStronglySaturatedClass_iff_localEquivalences] using
    LocalEquivalences.isLeast_isStronglySaturated_equivalences.{u, w} hC

/-- **HTT Lemma 5.5.4.11.** In an ∞-category admitting `w`-small colimits, the class of
`S₀`-equivalences is strongly saturated. -/
theorem isStronglySaturatedClass_isLocalEquivalence {C : SSet.{u}} [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C)
    (S₀ : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    IsStronglySaturatedClass.{u, w} {f | LocalEquivalences.IsLocalEquivalence S₀ f} :=
  (isStronglySaturatedClass_iff_localEquivalences _).2
    (LocalEquivalences.isStronglySaturated_isLocalEquivalence
      (fun _ hK p ↦ let := hK; hC p) S₀)

end

end HigherToposTheory.StronglySaturatedClasses

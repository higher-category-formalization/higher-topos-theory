module

public import HigherToposTheory.Chapter7.ProductFiniteLimits
public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

import all HigherToposTheory.Chapter5.AdjointFunctorPairings
import HigherToposTheory.Chapter6.GeometricMorphismComposition

/-!
# The comparison functor in the proof of HTT Lemma 7.3.3.5

[HTT Lemma 7.3.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=783)
(printed p. 765) reduces the product decomposition of `P(C × D)` in `RTop` to the
assertion that restriction induces an equivalence of ∞-categories
`[C × D, X] → [C, X] × [D, X]`. Here `[Y, X]` denotes the full subcategory of
`Fun(Y, X)` spanned by the left exact functors, and the restriction is along the
slices `C ≃ C × {1_D} ⊆ C × D` and `D ≃ {1_C} × D ⊆ C × D` at final objects.

This file constructs that comparison functor at full source scope:

* `leftExactFunctors Y X` is `[Y, X]`, the full simplicial subcategory of
  `functorSimplicialSet Y X` on the left exact functors;
* `productSliceLeft C d` and `productSliceRight c D` are the slice inclusions, and
  they are left exact when the fixed vertex is final
  (`isLeftExact_productSliceLeft`, `isLeftExact_productSliceRight`);
* `productLeftExactRestriction` is the restriction functor
  `[C × D, X] → [C, X] × [D, X]`, with its effect on vertices recorded by
  `productLeftExactRestriction_fst_vertex` and `productLeftExactRestriction_snd_vertex`.

`ProductLeftExactInverse` proves that this functor is a categorical equivalence
(`categoricalEquivalences_productLeftExactRestriction`). The passage from it to geometric
morphisms into `P(C × D)` (Propositions 5.2.6.2 and 6.2.3.20) is not formalized here.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The notation `[Y, X]` of the proof of HTT Lemma 7.3.3.5: the full subcategory of
`Fun(Y, X)` spanned by the left exact functors `Y → X`. -/
abbrev leftExactFunctors (Y X : SSet.{u}) : (functorSimplicialSet Y X).Subcomplex :=
  fullSubcategory _ fun x ↦
    IsLeftExact (functorSimplicialSetVertexEquiv Y X (SSet.HomotopyCategory.objEquiv x))

theorem mem_leftExactFunctors_iff {Y X : SSet.{u}} (x : (functorSimplicialSet Y X) _⦋0⦌) :
    x ∈ (leftExactFunctors Y X).obj (op ⦋0⦌) ↔
      IsLeftExact (functorSimplicialSetVertexEquiv Y X x) := by
  rw [leftExactFunctors, mem_fullSubcategory_obj_zero]
  rfl

/-- `[Y, X]` is an ∞-category whenever `X` is. -/
theorem quasicategory_leftExactFunctors (Y X : SSet.{u}) [X.Quasicategory] :
    (leftExactFunctors Y X : SSet.{u}).Quasicategory := by
  let := functorSimplicialSet_quasicategory Y X
  exact PointwiseKanExtension.quasicategory_fullSubcategory _

/-- The slice inclusion `C ≃ C × {d} ⊆ C × D`. -/
abbrev productSliceLeft (C : SSet.{u}) {D : SSet.{u}} (d : D _⦋0⦌) : C ⟶ C ⊗ D :=
  lift (𝟙 C) (SSet.const d)

/-- The slice inclusion `D ≃ {c} × D ⊆ C × D`. -/
abbrev productSliceRight {C : SSet.{u}} (c : C _⦋0⦌) (D : SSet.{u}) : D ⟶ C ⊗ D :=
  lift (SSet.const c) (𝟙 D)

private theorem quasicategory_tensor' (A B : SSet.{u}) [A.Quasicategory] [B.Quasicategory] :
    (A ⊗ B).Quasicategory :=
  SSet.quasicategory_of_innerFibration (snd A B)

private theorem isLimitDiagram_const_of_isFinal {K D : SSet.{u}}
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ D} {d : D _⦋0⦌} (hd : IsFinal D d)
    (hq : q = SSet.const d) : IsLimitDiagram q := by
  subst hq
  exact isLimitDiagram_of_all_isFinal _ fun _ ↦ by simpa using hd

/-- The slice inclusion at a final object of the second factor is left exact. -/
theorem isLeftExact_productSliceLeft {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {d : D _⦋0⦌} (hd : IsFinal D d) :
    IsLeftExact (productSliceLeft C d) := by
  let := quasicategory_tensor' C D
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams hC]
  intro K _ q hq
  rw [isLimitDiagram_prod_iff]
  refine ⟨?_, isLimitDiagram_const_of_isFinal hd ?_⟩
  · simpa only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id] using hq
  · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.comp_const]

/-- The slice inclusion at a final object of the first factor is left exact. -/
theorem isLeftExact_productSliceRight {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) {c : C _⦋0⦌} (hc : IsFinal C c) :
    IsLeftExact (productSliceRight c D) := by
  let := quasicategory_tensor' C D
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams hD]
  intro K _ q hq
  rw [isLimitDiagram_prod_iff]
  refine ⟨isLimitDiagram_const_of_isFinal hc ?_, ?_⟩
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
  · simpa only [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id] using hq

/-- Precomposition with a left exact functor carries `[B, X]` into `[A, X]`. -/
def leftExactFunctorsPrecomp {A B : SSet.{u}} (X : SSet.{u}) (i : A ⟶ B)
    (hi : IsLeftExact i) :
    (leftExactFunctors B X : SSet.{u}) ⟶ (leftExactFunctors A X : SSet.{u}) :=
  SSet.Subcomplex.lift ((leftExactFunctors B X).ι ≫ (MonoidalClosed.pre i).app X)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      have h := functorSimplicialSetVertexEquiv_pre (X := X) i x.val
      have hx : IsLeftExact (functorSimplicialSetVertexEquiv B X x.val) :=
        (mem_leftExactFunctors_iff x.val).1 x.property
      exact h.symm ▸ HigherToposTheory.IsKappaLeftExact.comp hi hx)

theorem leftExactFunctorsPrecomp_ι {A B : SSet.{u}} (X : SSet.{u}) (i : A ⟶ B)
    (hi : IsLeftExact i) :
    leftExactFunctorsPrecomp X i hi ≫ (leftExactFunctors A X).ι =
      (leftExactFunctors B X).ι ≫ (MonoidalClosed.pre i).app X :=
  SSet.Subcomplex.lift_ι _ _

/-- On vertices, `leftExactFunctorsPrecomp` is precomposition. -/
theorem leftExactFunctorsPrecomp_vertex {A B : SSet.{u}} (X : SSet.{u}) (i : A ⟶ B)
    (hi : IsLeftExact i) (F : (leftExactFunctors B X : SSet.{u}) _⦋0⦌) :
    functorSimplicialSetVertexEquiv A X
        ((leftExactFunctorsPrecomp X i hi).app (op ⦋0⦌) F).val =
      i ≫ functorSimplicialSetVertexEquiv B X F.val :=
  functorSimplicialSetVertexEquiv_pre (X := X) i F.val

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
  (hC : AdmitsFiniteColimits C.op) (hD : AdmitsFiniteColimits D.op)
  {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀) {d₀ : D _⦋0⦌} (hd₀ : IsFinal D d₀) (X : SSet.{u})

/-- **The comparison functor in the proof of HTT Lemma 7.3.3.5.** For ∞-categories `C`
and `D` admitting finite limits with final objects `1_C = c₀` and `1_D = d₀`, restriction
along the slices `C × {1_D}` and `{1_C} × D` gives
`[C × D, X] → [C, X] × [D, X]`. -/
def productLeftExactRestriction :
    (leftExactFunctors (C ⊗ D) X : SSet.{u}) ⟶
      (leftExactFunctors C X : SSet.{u}) ⊗ (leftExactFunctors D X : SSet.{u}) :=
  lift (leftExactFunctorsPrecomp X (productSliceLeft C d₀) (isLeftExact_productSliceLeft hC hd₀))
    (leftExactFunctorsPrecomp X (productSliceRight c₀ D) (isLeftExact_productSliceRight hD hc₀))

/-- The first component of the comparison functor restricts to `C × {1_D}`. -/
theorem productLeftExactRestriction_fst_vertex
    (F : (leftExactFunctors (C ⊗ D) X : SSet.{u}) _⦋0⦌) :
    functorSimplicialSetVertexEquiv C X
        (((productLeftExactRestriction hC hD hc₀ hd₀ X).app (op ⦋0⦌) F).1).val =
      productSliceLeft C d₀ ≫ functorSimplicialSetVertexEquiv (C ⊗ D) X F.val :=
  leftExactFunctorsPrecomp_vertex X _ (isLeftExact_productSliceLeft hC hd₀) F

/-- The second component of the comparison functor restricts to `{1_C} × D`. -/
theorem productLeftExactRestriction_snd_vertex
    (F : (leftExactFunctors (C ⊗ D) X : SSet.{u}) _⦋0⦌) :
    functorSimplicialSetVertexEquiv D X
        (((productLeftExactRestriction hC hD hc₀ hd₀ X).app (op ⦋0⦌) F).2).val =
      productSliceRight c₀ D ≫ functorSimplicialSetVertexEquiv (C ⊗ D) X F.val :=
  leftExactFunctorsPrecomp_vertex X _ (isLeftExact_productSliceRight hD hc₀) F

end

end HigherToposTheory

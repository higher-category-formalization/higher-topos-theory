module

public import HigherToposTheory.Chapter2.OvercategoryChange

import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# Right mapping simplicial sets

HTT Proposition 1.2.2.3 (April 9, 2017, printed p. 27, PDF p. 45)
states that the right mapping simplicial set of any two vertices of a
quasicategory is Kan. Its simplices are ambient simplices with constant
first block and a prescribed last vertex. The Book strict overcategory
fiber gives this same description by the ordered-sum comparison, including
the action of every simplex operator.

Keima Akasaka's companion
[right mapping spaces](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/RightMappingSpaces.lean)
and [Kan theorem](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/MappingSpacesKan.lean)
use the companion slice. Here the proof uses the Book's actual
overcategory projection and Kan-base lifting theorem.
-/

public section

open CategoryTheory Limits SSet HigherToposTheory HomotopicalAlgebra
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

private theorem standardPoint_kanComplex : (Δ[0] : SSet.{u}).KanComplex := by
  apply (kanComplex_iff_hornFilling _).2
  intro n i f
  exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- Every strict vertex fiber of the overcategory of a diagram in a quasicategory is Kan. -/
theorem kanComplex_simplicialOvercategoryFiber {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) : (simplicialOvercategoryFiber p x).KanComplex := by
  let : (Δ[0] : SSet.{u}).KanComplex := standardPoint_kanComplex
  let π := simplicialOvercategoryProjection p
  have hp : IsRightFibration (pullback.snd π x) := by
    intro n i hi
    let j := (horn (n + 1) i).ι
    let : HasLiftingProperty j π := isRightFibration_simplicialOvercategoryProjection p n i hi
    exact (IsPullback.of_hasPullback π x).hasLiftingProperty j
  let : Fibration (pullback.snd π x) :=
    fibration_of_isRightFibration_of_kanComplex _ hp
  exact isFibrant_of_fibration (pullback.snd π x)

noncomputable section

/-- Probes of a strict overcategory fiber are join extensions with both legs fixed. -/
def simplicialOvercategoryFiberHomEquiv {K C : SSet.{u}} (p : K ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) (T : SSet.{u}) :
    (T ⟶ simplicialOvercategoryFiber p x) ≃
      { a : simplicialJoin T K ⟶ C //
        simplicialJoinInl T K ≫ a = stdSimplex.isTerminalObj₀.from T ≫ x ∧
        simplicialJoinInr T K ≫ a = p } := by
  let q := simplicialOvercategoryProjection p
  let e := simplicialOvercategoryHomEquiv p T
  refine
    { toFun := fun f ↦ ⟨(e (f ≫ pullback.fst q x)).val, ?_, (e _).property⟩
      invFun := fun a ↦ pullback.lift (e.symm ⟨a.val, a.property.2⟩)
        (stdSimplex.isTerminalObj₀.from T) ?_
      left_inv := ?_
      right_inv := ?_ }
  · rw [← simplicialOvercategoryProjection_homEquiv, Category.assoc, pullback.condition,
      ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (f ≫ pullback.snd q x)
        (stdSimplex.isTerminalObj₀.from T)]
  · rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact a.property.1
  · intro f
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Equiv.symm_apply_apply]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro a
    apply Subtype.ext
    dsimp only
    rw [pullback.lift_fst, Equiv.apply_symm_apply]

/-- The representing join of a strict-fiber probe is the join of its
projection to the overcategory. -/
theorem simplicialOvercategoryFiberHomEquiv_val {K C : SSet.{u}} (p : K ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) (T : SSet.{u}) (f : T ⟶ simplicialOvercategoryFiber p x) :
    (simplicialOvercategoryFiberHomEquiv p x T f).val =
      (simplicialOvercategoryHomEquiv p T (f ≫ pullback.fst _ _)).val := by
  rfl

/-- Precomposition of a probe acts by the join map on its free factor. -/
theorem simplicialOvercategoryFiberHomEquiv_naturality {K C T U : SSet.{u}} (p : K ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) (k : U ⟶ T) (f : T ⟶ simplicialOvercategoryFiber p x) :
    (simplicialOvercategoryFiberHomEquiv p x U (k ≫ f)).val =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 K) ≫ (simplicialOvercategoryFiberHomEquiv p x T f).val := by
  change (simplicialOvercategoryHomEquiv p U ((k ≫ f) ≫ pullback.fst _ _)).val =
    simplicialJoinBifunctor.map (k ×ₘ 𝟙 K) ≫
      (simplicialOvercategoryHomEquiv p T (f ≫ pullback.fst _ _)).val
  rw [Category.assoc, simplicialOvercategoryHomEquiv_naturality]

/-- The right mapping simplicial set is the fiber at the source of the overcategory of the target. -/
abbrev rightMappingSpace {C : SSet.{u}} (x y : C _⦋0⦌) : SSet.{u} :=
  simplicialOvercategoryFiber (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) (SSet.const x)

/-- An n-simplex of the right mapping space is an ambient (n + 1)-simplex
constant at the source on the first block and at the target on the last vertex. -/
def rightMappingSpaceStdSimplexEquiv {C : SSet.{u}} (x y : C _⦋0⦌) (n : ℕ) :
    ((Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y) ≃
      { a : (Δ[n + 1] : SSet.{u}) ⟶ C //
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) ≫ a = SSet.const x ∧
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌) ≫ a = SSet.const y } := by
  let e := simplicialJoinStdIso.{u} n 0
  refine (simplicialOvercategoryFiberHomEquiv (SSet.const y) (SSet.const x) Δ[n]).trans ?_
  refine (e.homCongr (Iso.refl C)).subtypeEquiv ?_
  intro f
  change (simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫ f =
    stdSimplex.isTerminalObj₀.from Δ[n] ≫ SSet.const x ∧
    simplicialJoinInr Δ[n] Δ[0] ≫ f = SSet.const y) ↔
    (stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) ≫ (e.inv ≫ f ≫ 𝟙 C) = SSet.const x ∧
    stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌) ≫ (e.inv ≫ f ≫ 𝟙 C) = SSet.const y)
  rw [← simplicialJoinStdIso_inl, ← simplicialJoinStdIso_inr]
  simp only [e, Category.comp_id, Category.assoc, Iso.hom_inv_id_assoc, SSet.comp_const]

/-- The simplex in the ambient nerve is the join extension expressed in
standard-simplex coordinates. -/
theorem rightMappingSpaceStdSimplexEquiv_val {C : SSet.{u}} (x y : C _⦋0⦌) (n : ℕ)
    (f : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y) :
    (rightMappingSpaceStdSimplexEquiv x y n f).val =
      (simplicialJoinStdIso n 0).inv ≫
        (simplicialOvercategoryFiberHomEquiv (SSet.const y) (SSet.const x) Δ[n] f).val := by
  change (simplicialJoinStdIso n 0).inv ≫
    (simplicialOvercategoryFiberHomEquiv (SSet.const y) (SSet.const x) Δ[n] f).val ≫ 𝟙 C = _
  rw [Category.comp_id]

/-- A simplex operator acts on the first block and fixes the last vertex. -/
theorem rightMappingSpaceStdSimplexEquiv_naturality {C : SSet.{u}} (x y : C _⦋0⦌)
    {m n : ℕ} (d : ⦋m⦌ ⟶ ⦋n⦌) (f : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y) :
    (rightMappingSpaceStdSimplexEquiv x y m (stdSimplex.map d ≫ f)).val =
      stdSimplex.map (AugmentedSimplexCategory.tensorHomOf d (𝟙 ⦋0⦌)) ≫
        (rightMappingSpaceStdSimplexEquiv x y n f).val := by
  let j := stdSimplex.map (AugmentedSimplexCategory.tensorHomOf d (𝟙 ⦋0⦌))
  let J := simplicialJoinBifunctor.map (stdSimplex.map d ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  let eₘ := simplicialJoinStdIso.{u} m 0
  let eₙ := simplicialJoinStdIso.{u} n 0
  let gₘ := (simplicialOvercategoryFiberHomEquiv (SSet.const y) (SSet.const x) Δ[m]
    (stdSimplex.map d ≫ f)).val
  let gₙ := (simplicialOvercategoryFiberHomEquiv (SSet.const y) (SSet.const x) Δ[n] f).val
  have hg : gₘ = J ≫ gₙ :=
    simplicialOvercategoryFiberHomEquiv_naturality (SSet.const y) (SSet.const x) (stdSimplex.map d) f
  have h : J ≫ eₙ.hom = eₘ.hom ≫ j := by
    have h := simplicialJoinStdIso_naturality.{u} d (𝟙 ⦋0⦌)
    have hId : stdSimplex.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u}) := stdSimplex.map_id _
    rw [hId] at h
    exact h
  change eₘ.inv ≫ gₘ ≫ 𝟙 C = j ≫ eₙ.inv ≫ gₙ ≫ 𝟙 C
  apply (cancel_epi eₘ.hom).1
  rw [Iso.hom_inv_id_assoc, hg, ← Category.assoc, ← h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The right mapping space of any two vertices of a quasicategory is Kan
(HTT Proposition 1.2.2.3). -/
theorem rightMappingSpace_kanComplex {C : SSet.{u}} [C.Quasicategory] (x y : C _⦋0⦌) :
    (rightMappingSpace x y).KanComplex :=
  kanComplex_simplicialOvercategoryFiber (SSet.const y) (SSet.const x)

end

end HigherToposTheory

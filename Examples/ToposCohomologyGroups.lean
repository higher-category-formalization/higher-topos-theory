module

import HigherToposTheory.Chapter7.ToposCohomologyGroups
import all Examples.EilenbergMacLaneObjects
import all Examples.GeometricMorphismHomotopyDimension

/-!
# Examples for HTT Definitions 7.2.2.14 & 7.2.2.18 (Cohomology Groups and Cohomological Dimension)

1. **Degree-`0` cohomology of `spaces` (non-vacuous positive witness):** for a nontrivial abelian
   group such as `ℤˣ` (the order-2 group `{±1}`) or `Multiplicative ℤ`,
   `H^0(spaces; A) ≃ A` has distinct elements and is not subsingleton; moreover the functor
   `emCohomologyGroupFunctor` produces a nontrivial object in `CommGrpCat`.
2. **Degree-`1` cohomology of `spaces` with coefficients in `B(ℤ/2)` (positive higher-degree
   witness):** `pointedB2` is a degree-`1` Eilenberg–MacLane object whose underlying space `B(ℤ/2)`
   is not final (`¬ IsFinal spaces xB2`), yet `H^1(spaces; B(ℤ/2))` is a singleton
   (`Nonempty` and `Subsingleton`).
3. **Exact cohomological dimension of `spaces` (positive + negative witness):** `spaces.{0}` has
   cohomological dimension (and strong cohomological dimension) `≤ 0` and **not** `≤ -1`.
4. **Trivial `∞`-topos `Δ[0]` (boundary `≤ -1` witness):** `Δ[0]` has both strong and abelian
   cohomological dimension `≤ -1`.
5. **Final-object independence & degree-`0` Eilenberg–MacLane realization:** cohomology sets and
   cohomological dimension bounds are independent of the choice of final object, and every
   `A : CommGrp (Disc spaces)` yields a degree-`0` Eilenberg–MacLane object.
-/

open CategoryTheory Limits HigherToposTheory HigherToposTheory.ToposCohomologyGroups Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowVertexOfEdge)
open HigherToposTheory.Examples.EilenbergMacLaneObjects
  (xB2 pointedB2 isEilenbergMacLaneObject_pointedB2 not_isFinal_xB2)
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (trivialTopos isFinal_point)
open scoped Simplicial

namespace HigherToposTheory.Examples.ToposCohomologyGroups

noncomputable section

private abbrev xPt : spaces.{0} _⦋0⦌ := spaces.ofKan onePointSpace.{0}

private theorem isFinal_xPt : IsFinal spaces.{0} xPt := isFinal_onePointSpace.{0}

/-- **Example 1 (non-vacuous degree-`0` cohomology of `spaces`):**
`H^0(spaces.{0}; discreteKan ℤˣ)` is in bijection with `ℤˣ`, hence has two distinct cohomology
classes and is not subsingleton. -/
example :
    ∃ x y : cohomologySet xPt (spaces.ofKan (discreteKan ℤˣ)), x ≠ y := by
  let e := cohomologySet_spaces_discreteKan_equiv ℤˣ isFinal_xPt
  refine ⟨e.symm 1, e.symm (-1), ?_⟩
  intro h
  have h1 : (1 : ℤˣ) = (-1 : ℤˣ) := e.symm.injective h
  exact (by decide : (1 : ℤˣ) ≠ -1) h1

/-- **Example 2 (nontrivial abelian cohomology group in `CommGrpCat` via
`emCohomologyGroupFunctor`):** applying `emCohomologyGroupFunctor` in degree `0` to the
Eilenberg–MacLane object `discreteCommGrpToEMZero (Multiplicative ℤ)` yields a nontrivial
commutative group in `CommGrpCat.{1}` (with at least two distinct elements). -/
example :
    letI : HasFiniteProducts
        (eilenbergMacLaneObjects spaces.{0} 0 : SSet.{1}).HomotopyCategory :=
      hasFiniteProducts_homotopyCategory_eilenbergMacLaneObjects isInfinityTopos_spaces 0
    letI : CartesianMonoidalCategory
        (eilenbergMacLaneObjects spaces.{0} 0 : SSet.{1}).HomotopyCategory :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    letI : BraidedCategory
        (eilenbergMacLaneObjects spaces.{0} 0 : SSet.{1}).HomotopyCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let K := discreteCommGrpToEMZero (Multiplicative ℤ)
    let H := (emCohomologyGroupFunctor isInfinityTopos_spaces xPt 0).obj K.1
    ∃ a b : H, a ≠ b := by
  let : HasFiniteProducts
      (eilenbergMacLaneObjects spaces.{0} 0 : SSet.{1}).HomotopyCategory :=
    hasFiniteProducts_homotopyCategory_eilenbergMacLaneObjects isInfinityTopos_spaces 0
  let : CartesianMonoidalCategory
      (eilenbergMacLaneObjects spaces.{0} 0 : SSet.{1}).HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : BraidedCategory
      (eilenbergMacLaneObjects spaces.{0} 0 : SSet.{1}).HomotopyCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let K := discreteCommGrpToEMZero (Multiplicative ℤ)
  have hEq : HomotopyCategory.objEquiv
      ((emTargetFunctor spaces.{0} 0).obj K.1.X) =
      spaces.ofKan (discreteKan (Multiplicative ℤ)) := K.2
  let e : cohomologySet xPt (HomotopyCategory.objEquiv ((emTargetFunctor spaces.{0} 0).obj K.1.X)) ≃
      Multiplicative ℤ :=
    (Equiv.cast (congrArg (cohomologySet xPt) hEq)).trans
      (cohomologySet_spaces_discreteKan_equiv (Multiplicative ℤ) isFinal_xPt)
  refine ⟨e.symm (Multiplicative.ofAdd (0 : ℤ)), e.symm (Multiplicative.ofAdd (1 : ℤ)), ?_⟩
  intro h
  have h01 : Multiplicative.ofAdd (0 : ℤ) = Multiplicative.ofAdd (1 : ℤ) := e.symm.injective h
  exact zero_ne_one (congrArg (fun x : Multiplicative ℤ ↦ Multiplicative.toAdd x) h01)

/-- **Example 3 (positive degree-`1` vanishing on a non-contractible `K(ℤ/2, 1)`):**
`pointedB2` is an Eilenberg–MacLane object of degree `1` in `spaces.{0}` whose underlying space
`B(ℤ/2)` is not final, yet `H^1(spaces.{0}; B(ℤ/2))` is nonempty and subsingleton. -/
example :
    IsEilenbergMacLaneObject 1 pointedB2 ∧
    ¬ IsFinal spaces.{0} (emTarget pointedB2) ∧
    Nonempty (emCohomologySet xPt pointedB2) ∧
    Subsingleton (emCohomologySet xPt pointedB2) := by
  have hTarget : emTarget pointedB2 = xB2 :=
    LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one _
  refine ⟨isEilenbergMacLaneObject_pointedB2, hTarget ▸ not_isFinal_xB2,
    nonempty_emCohomologySet isFinal_xPt isEilenbergMacLaneObject_pointedB2, ?_⟩
  exact hasStrongCohomologicalDimLE_zero_spaces isFinal_xPt 1 (by decide) pointedB2
    isEilenbergMacLaneObject_pointedB2

/-- **Example 4 (exact cohomological dimension `0` of `spaces.{0}`, HTT Definition 7.2.2.18):**
`spaces.{0}` has both strong and abelian cohomological dimension `≤ 0`, and neither `≤ -1`. -/
example :
    HasCohomologicalDimLE spaces.{0} isInfinityTopos_spaces xPt 0 ∧
    ¬ HasCohomologicalDimLE spaces.{0} isInfinityTopos_spaces xPt ⊥ ∧
    HasStrongCohomologicalDimLE spaces.{0} xPt 0 ∧
    ¬ HasStrongCohomologicalDimLE spaces.{0} xPt ⊥ :=
  ⟨hasCohomologicalDimLE_zero_spaces isFinal_xPt,
    not_hasCohomologicalDimLE_bot_spaces isFinal_xPt,
    hasStrongCohomologicalDimLE_zero_spaces isFinal_xPt,
    not_hasStrongCohomologicalDimLE_bot_spaces isFinal_xPt⟩

/-- **Example 5 (trivial `∞`-topos `Δ[0]` has cohomological dimension `≤ -1`):**
Every cohomology group of `Δ[0]` vanishes in all degrees `k ≥ 0`, both in the strong sense and
for abelian Eilenberg–MacLane objects. -/
example :
    HasStrongCohomologicalDimLE (Δ[0] : SSet.{1}) (stdSimplex.obj₀Equiv.symm 0) ⊥ ∧
    HasCohomologicalDimLE (Δ[0] : SSet.{1}) trivialTopos (stdSimplex.obj₀Equiv.symm 0) ⊥ := by
  have hdim : HasHomotopyDimensionLE (Δ[0] : SSet.{1}) (stdSimplex.obj₀Equiv.symm 0) ⊥ := by
    intro x _ _
    obtain ⟨p, h₁, h₀⟩ := (isFinal_point x).exists_hom (stdSimplex.obj₀Equiv.symm 0)
    exact ⟨Edge.mk p h₁ h₀⟩
  have hstrong : HasStrongCohomologicalDimLE (Δ[0] : SSet.{1}) (stdSimplex.obj₀Equiv.symm 0) ⊥ :=
    hasStrongCohomologicalDimLE_of_hasHomotopyDimensionLE trivialTopos
      (isFinal_point (stdSimplex.obj₀Equiv.symm 0)) hdim
  exact ⟨hstrong, hstrong.hasCohomologicalDimLE trivialTopos⟩

/-- **Example 6 (final-object independence and unconditional degree-`0` Eilenberg–MacLane
realization):** any two final vertices of `spaces.{0}` have canonically equivalent cohomology sets
and identical cohomological dimension bounds, and every commutative group object in
`Disc spaces.{0}` admits a degree-`0` Eilenberg–MacLane presentation. -/
example {t₁ t₂ : spaces.{0} _⦋0⦌} (ht₁ : IsFinal spaces.{0} t₁) (ht₂ : IsFinal spaces.{0} t₂) :
    Nonempty (cohomologySet t₁ xB2 ≃ cohomologySet t₂ xB2) ∧
    (HasCohomologicalDimLE spaces.{0} isInfinityTopos_spaces t₁ 0 ↔
      HasCohomologicalDimLE spaces.{0} isInfinityTopos_spaces t₂ 0) ∧
    (letI : HasFiniteProducts (discreteObjectsCategory spaces.{0}) :=
        hasFiniteProducts_discreteObjectsCategory isInfinityTopos_spaces;
      letI : CartesianMonoidalCategory (discreteObjectsCategory spaces.{0}) :=
        CartesianMonoidalCategory.ofHasFiniteProducts;
      letI : BraidedCategory (discreteObjectsCategory spaces.{0}) :=
        BraidedCategory.ofCartesianMonoidalCategory;
      ∀ A : CommGrp (discreteObjectsCategory spaces.{0}),
        ∃ p : Edge t₁ (HomotopyCategory.objEquiv A.X).val,
          IsEilenbergMacLaneObject 0 (arrowVertexOfEdge p)) :=
  ⟨⟨cohomologySetEquivOfFinal ht₁ ht₂ xB2⟩,
    hasCohomologicalDimLE_iff_of_isFinal isInfinityTopos_spaces ht₁ ht₂ 0,
    isEilenbergMacLaneObject_zero_of_commGrp isInfinityTopos_spaces ht₁⟩

end

end HigherToposTheory.Examples.ToposCohomologyGroups

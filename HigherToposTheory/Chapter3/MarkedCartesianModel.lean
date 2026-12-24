module

public import HigherToposTheory.Chapter3.CartesianFibrantCharacterization
public import HigherToposTheory.Chapter1.ProperModelCategories
public import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
public import Mathlib.AlgebraicTopology.ModelCategory.Basic

import all HigherToposTheory.Chapter3.AccessibleCategoricalTests
import all HigherToposTheory.Chapter1.AccessibleSmithRecognition
import all HigherToposTheory.Chapter1.CardinalAccessibleSurjectivity
import all HigherToposTheory.Chapter3.CartesianModelRecognition
import all HigherToposTheory.Chapter3.MarkedDerivedUnit
import all HigherToposTheory.Chapter3.MarkedPresentability
import all HigherToposTheory.Chapter1.AccessibleGeometricEquivalences
import HigherToposTheory.Chapter1.PresentableArrowCategories

/-!
# The Cartesian model structure on marked simplicial sets

HTT Proposition 3.1.3.7 gives a left proper combinatorial model structure
over a fixed simplicial set. The finite Cartesian replacement reduces the
weak class to categorical equivalences on its strict vertex fibers. Small
categorical lifting tests establish accessibility of that class, so the
accessible form of Smith recognition applies to the existing cofibrations.

[April 9, 2017 source, PDF pp. 175–176](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=175)
-/

open CategoryTheory Limits MorphismProperty Opposite HomotopicalAlgebra SSet
open scoped Simplicial Cardinal

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local instance : Fact (Cardinal.aleph.{u} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {S : SSet.{u}}

private abbrev markedTest (s : (Δ[0] : SSet.{u}) ⟶ S) :
    Arrow (MarkedSSetOver S) ⥤ Arrow SSet.{u} :=
  (finiteReplacementVertexFiber s).mapArrow ⋙ categoricalTestFactor

private instance (s : (Δ[0] : SSet.{u}) ⟶ S) :
    (finiteReplacementVertexFiber s).mapArrow.IsCardinalAccessible (Cardinal.aleph.{u} 1) where
  preservesColimitOfShape J _ _ := by
    let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J (Cardinal.aleph.{u} 1)
    let : PreservesColimitsOfShape J (finiteReplacementVertexFiber s) :=
      preservesColimitsOfShape_finiteReplacementVertexFiber s
    exact preservesColimitsOfShape_mapArrow _

private instance (n : ℕ) : (boundaryLifts.{u} n).IsCardinalAccessible (Cardinal.aleph.{u} 1) where
  preservesColimitOfShape J _ _ := by
    let : IsCardinalPresentable (Δ[n] : SSet.{u}) (Cardinal.aleph.{u} 1) :=
      isCardinalPresentable_of_le (κ := Cardinal.aleph0.{u}) _ Cardinal.aleph0_lt_aleph_one.le
    let : PreservesColimitsOfShape J (coyoneda.obj (op (Δ[n] : SSet.{u}))) :=
      preservesColimitsOfShape_of_isCardinalPresentable _ (Cardinal.aleph.{u} 1) J
    dsimp only [boundaryLifts]
    infer_instance

private instance (n : ℕ) : (boundarySquares.{u} n).IsCardinalAccessible (Cardinal.aleph.{u} 1) where
  preservesColimitOfShape J _ _ := by
    let : IsCardinalPresentable (boundarySquare.{u} n) (Cardinal.aleph.{u} 1) :=
      isCardinalPresentable_of_le (κ := Cardinal.aleph0.{u}) _ Cardinal.aleph0_lt_aleph_one.le
    exact preservesColimitsOfShape_of_isCardinalPresentable _ (Cardinal.aleph.{u} 1) J

/-- The actual Cartesian weak class is an accessible full subcategory of
the marked slice's arrow category. -/
theorem isAccessibleSubcategory_cartesianEquivalences (S : SSet.{u}) :
    IsAccessibleSubcategory.{u} (fun A : Arrow (MarkedSSetOver S) ↦ IsCartesianEquivalence A.hom) := by
  let : IsCardinalLocallyPresentable (MarkedSSetOver S) (Cardinal.aleph.{u} 1) :=
    isCardinalLocallyPresentable_over (sharp.obj S)
  let V := (Δ[0] : SSet.{u}) ⟶ S
  let F (j : V × ℕ) := markedTest j.1 ⋙ boundaryLifts j.2
  let G (j : V × ℕ) := markedTest j.1 ⋙ boundarySquares j.2
  let α (j : V × ℕ) : F j ⟶ G j :=
    Functor.whiskerLeft (markedTest j.1) (boundaryLiftToSquare j.2)
  let (j : V × ℕ) : (F j).IsCardinalAccessible (Cardinal.aleph.{u} 1) := by
    dsimp only [F, markedTest]
    infer_instance
  let (j : V × ℕ) : (G j).IsCardinalAccessible (Cardinal.aleph.{u} 1) := by
    dsimp only [G, markedTest]
    infer_instance
  have heq : (fun A : Arrow (MarkedSSetOver S) ↦ IsCartesianEquivalence A.hom) =
      (fun A : Arrow (MarkedSSetOver S) ↦ ∀ j, Function.Surjective ((α j).app A)) := by
    funext A
    apply propext
    rw [cartesianEquivalence_iff_finiteReplacementVertexFiber]
    have h (s : V) :
        SSet.categoricalEquivalences ((finiteReplacementVertexFiber s).map A.hom) ↔
          ∀ n, Function.Surjective ((α (s, n)).app A) := by
      change SSet.categoricalEquivalences ((finiteReplacementVertexFiber s).mapArrow.obj A).hom ↔ _
      rw [categoricalEquivalences_iff_categoricalTestFactor_rlp, SSet.rlp_monomorphisms]
      change trivialKanFibrations ((markedTest s).obj A).hom ↔ _
      exact (trivialKanFibrations_iff _).trans
        ⟨fun h n ↦ (boundaryLiftToSquare_surjective_iff n _).2 (h n),
          fun h n ↦ (boundaryLiftToSquare_surjective_iff n _).1 (h n)⟩
    exact ⟨fun hA j ↦ (h j.1).1 (hA j.1) j.2,
      fun hA s ↦ (h s).2 (fun n ↦ hA (s, n))⟩
  rw [heq]
  exact isAccessibleSubcategory_of_cardinalFilteredColimitSurjectivity F G α
    (ρ := Cardinal.aleph.{u} 1)

/-- The actual Cartesian model category on marked simplicial sets over the
fixed simplicial base, with the three source classes. -/
public theorem exists_cartesianModelCategory (S : SSet.{u}) :
    ∃ M : ModelCategory (MarkedSSetOver S), letI := M
      IsLeftProper (MarkedSSetOver S) ∧
      HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S ∧
      weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S ∧
      fibrations (MarkedSSetOver S) = (cofibrationsOver S ⊓ cartesianEquivalences S).rlp ∧
      ∃ (J : MorphismProperty (MarkedSSetOver S)) (_ : IsSmall.{u} J),
        trivialCofibrations (MarkedSSetOver S) = weakSaturation.{u} J := by
  let : IsLocallyPresentable.{u} (MarkedSSetOver S) := isLocallyPresentable_over (sharp.obj S)
  let I := sliceCofibrationGenerators S
  let W := cartesianEquivalences S
  let : W.HasTwoOutOfThreeProperty := inferInstanceAs (cartesianEquivalences S).HasTwoOutOfThreeProperty
  have hC : weakSaturation.{u} I = cofibrationsOver S := weakSaturation_sliceCofibrationGenerators S
  let : IsWeaklySaturated.{u} (weakSaturation.{u} I ⊓ W) := by
    rw [hC, inf_comm]
    exact isWeaklySaturated_cartesianEquivalences_cofibrations S
  have hP : W.IsStableUnderCobaseChangeAgainst (weakSaturation.{u} I) := by
    rw [hC]
    constructor
    intro A B i hi
    constructor
    intro _ _ _ k j sq hj
    exact isCartesianEquivalence_of_isPushout_of_cofibration sq hi hj
  have hIR : I.rlp ≤ W := by
    rw [rlp_sliceCofibrationGenerators]
    exact fun _ _ f h ↦ isCartesianEquivalence_of_rlp_cofibrationsOver f h
  have hW : IsAccessibleSubcategory.{u} (fun A : Arrow (MarkedSSetOver S) ↦ W A.hom) :=
    isAccessibleSubcategory_cartesianEquivalences S
  rw [← hC]
  exact exists_leftProper_combinatorialModelCategory_of_accessible W I hW hP hIR

end

end HigherToposTheory.MarkedSSet

module

import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.SubcategoryLimitTransfer
import HigherToposTheory.Chapter7.CompactHausdorffProperGlobalSections
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChangeComplete
import HigherToposTheory.Chapter7.ProperFilteredColimits
import HigherToposTheory.Chapter7.ProperGeometricMorphisms

/-!
# Examples and Negative Controls for HTT Remark 7.3.1.5 (`ProperFilteredColimits`)

This file exercises the exported theorems of
`HigherToposTheory.Chapter7.ProperFilteredColimits` at symbolic universe `u` on genuine ∞-topoi
and geometric morphisms in `rTop.{u}` using narrow imports only (no `import HigherToposTheory`,
no `import all`):

1. **Positive non-identity, non-equivalence proper geometric morphism
   (`Γ : Shv(ULift Bool) ⟶ 𝒮`)**:
   - Using `CompactHausdorffProperGlobalSections.isProperGeometricMorphism_sheafGlobalSections`
     on the compact Hausdorff two-point space `ULift.{u + 1} Bool`, instantiates:
     - `isKappaContinuousOfSize_of_isProperGeometricMorphism` (global sections commutes with all
       `u`-small filtered colimits),
     - `preservesColimitsOfShape_of_isProperGeometricMorphism` on the non-discrete filtered
       quasicategory `Δ[1]` and on the infinite directed join-lattice
       `ulift (nerve (Finset (ULift.{u} ℕ)))`,
     - `exists_cartesianFilteredBaseChangeRectangle_finset` on `ULift.{u} ℕ` (producing a genuine
       `IsCartesianRectangle` in `rTop.{u}` whose left square is unconditionally left adjointable),
     - `exists_leftAdjointableFilteredBaseChangeRectangle_of_isProper` on `Δ[1]`.
2. **Positive moving witness for `admitsFiniteColimits_nerve_finset` and
   `isPullbackSquare_presheafToposProduct_spaces`**:
   - Instantiates `admitsFiniteColimits_nerve_finset (ULift.{u} ℕ)` (an infinite non-discrete
     poset), `evalAtVertex_naturality`, and `isPullbackSquare_presheafToposProduct_spaces` on the
     non-discrete category `C = (nerve (Finset (ULift.{u} Bool))).op` with final vertex `∅` and
     the non-trivial ∞-topos `X = Shv(ULift Bool)`.
3. **Negative control on `sierpinskiOpenInclusion.{u} : 𝒮 ⟶ Fun(Δ¹, 𝒮)` (HTT Remark 7.3.1.5 /
   Martini–Wolf Warning 3.1.3)**:
   - Demonstrates that `exists_cartesianFilteredBaseChangeRectangle_finset` holds unconditionally
     even for the **non-proper** geometric morphism `sierpinskiOpenInclusion.{u}` (producing an
     actual Cartesian rectangle in `rTop.{u}` for `Finset (ULift.{u} Bool)`), while
     `isKappaContinuousOfSize_sierpinskiOpenInclusion` and
     `not_isProperGeometricMorphism_sierpinskiOpenInclusion` witness that preserving all small
     filtered colimits does **not** imply `IsProperGeometricMorphism`.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.FilteredDiagonalBaseChange
open HigherToposTheory.FilteredDiagonalBaseChangeComplete
open HigherToposTheory.ProperFilteredColimits
open HigherToposTheory.PresheafToposProducts
open HigherToposTheory.CompactHausdorffProperGlobalSections
open HigherToposTheory.SheafToposProducts
open HigherToposTheory.CellLikePullback
open scoped Simplicial

namespace HigherToposTheory.Examples.ProperFilteredColimits

noncomputable section

universe u

/-! ### Part 1: Non-identity proper geometric morphism `Γ : Shv(ULift Bool) ⟶ 𝒮` -/

/-- The global sections geometric morphism `Γ : Shv(ULift Bool) ⟶ 𝒮` is a genuine non-identity,
non-equivalence proper geometric morphism at symbolic universe `u`, and therefore commutes with all
`u`-small filtered colimits (`isKappaContinuousOfSize_of_isProperGeometricMorphism`). -/
example :
    IsKappaContinuousOfSize
      (sheafGlobalSectionsGeometricMorphism (ULift.{u + 1} Bool) isInfinityTopos_spaces.{u}).pushforward
      Cardinal.aleph0.{u} :=
  isKappaContinuousOfSize_of_isProperGeometricMorphism
    (sheafGlobalSectionsGeometricMorphism (ULift.{u + 1} Bool) isInfinityTopos_spaces.{u})
    (isProperGeometricMorphism_sheafGlobalSections (ULift.{u + 1} Bool))

/-- Pointwise shape preservation on the non-discrete filtered quasicategory `Δ[1]` for
`Γ : Shv(ULift Bool) ⟶ 𝒮`. -/
example :
    haveI : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 1}) := fun _ ↦ inferInstance
    let p := sheafGlobalSectionsGeometricMorphism (ULift.{u + 1} Bool) isInfinityTopos_spaces.{u}
    let : (sheavesOfSpace (ULift.{u + 1} Bool) spaces.{u} : SSet.{u + 1}).Quasicategory :=
      p.sourceTopos.quasicategory
    let : spaces.{u}.Quasicategory := p.targetTopos.quasicategory
    PreservesColimitsOfShape (Δ[1] : SSet.{u + 1}) p.pushforward := by
  let : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 1}) := fun _ ↦ inferInstance
  exact preservesColimitsOfShape_of_isProperGeometricMorphism
    (sheafGlobalSectionsGeometricMorphism (ULift.{u + 1} Bool) isInfinityTopos_spaces.{u})
    (isProperGeometricMorphism_sheafGlobalSections (ULift.{u + 1} Bool))
    (Δ[1] : SSet.{u + 1}) isFiltered_stdSimplex_one.{u}

/-- Pointwise shape preservation on the infinite directed poset
`J = ulift (nerve (Finset (ULift ℕ)))` for `Γ : Shv(ULift Bool) ⟶ 𝒮`. -/
example :
    let J := (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Finset (ULift.{u} ℕ)))
    haveI : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
    let p := sheafGlobalSectionsGeometricMorphism (ULift.{u + 1} Bool) isInfinityTopos_spaces.{u}
    let : (sheavesOfSpace (ULift.{u + 1} Bool) spaces.{u} : SSet.{u + 1}).Quasicategory :=
      p.sourceTopos.quasicategory
    let : spaces.{u}.Quasicategory := p.targetTopos.quasicategory
    PreservesColimitsOfShape J p.pushforward := by
  let J := (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Finset (ULift.{u} ℕ)))
  let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
  exact preservesColimitsOfShape_of_isProperGeometricMorphism
    (sheafGlobalSectionsGeometricMorphism (ULift.{u + 1} Bool) isInfinityTopos_spaces.{u})
    (isProperGeometricMorphism_sheafGlobalSections (ULift.{u + 1} Bool))
    J (isFiltered_ulift_nerve_finset (ULift.{u} ℕ))

/-- Unconditional Cartesian base-change rectangle in `rTop.{u}` on `Γ : Shv(ULift Bool) ⟶ 𝒮`
and the infinite directed shape `J = ulift (nerve (Finset (ULift ℕ)))`, together with
unconditional left adjointability of its left square. -/
example :
    let p := sheafGlobalSectionsGeometricMorphism (ULift.{u + 1} Bool) isInfinityTopos_spaces.{u}
    ∃ R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      rectangleRightEdge R = geometricMorphismEdge p ∧
      IsCartesianRectangle R ∧
      IsLeftAdjointableToposSquare (leftSquareInclusion ≫ R) := by
  let p := sheafGlobalSectionsGeometricMorphism (ULift.{u + 1} Bool) isInfinityTopos_spaces.{u}
  have hp : IsProperGeometricMorphism p :=
    isProperGeometricMorphism_sheafGlobalSections (ULift.{u + 1} Bool)
  obtain ⟨R, -, -, -, -, -, -, hRR, hCart, -⟩ :=
    exists_cartesianFilteredBaseChangeRectangle_finset (ULift.{u} ℕ) p
  exact ⟨R, hRR, hCart, hp R hCart hRR⟩

/-- Unconditional left-adjointable base-change rectangle in `rTop.{u}` on `Γ : Shv(ULift Bool) ⟶ 𝒮`
and the non-discrete filtered quasicategory `J = Δ[1]`. -/
example :
    haveI : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 1}) := fun _ ↦ inferInstance
    let p := sheafGlobalSectionsGeometricMorphism (ULift.{u + 1} Bool) isInfinityTopos_spaces.{u}
    ∃ R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      rectangleRightEdge R = geometricMorphismEdge p ∧
      IsPullbackSquare (outerSquareInclusion ≫ R) ∧
      IsLeftAdjointableToposSquare (leftSquareInclusion ≫ R) := by
  let : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 1}) := fun _ ↦ inferInstance
  let p := sheafGlobalSectionsGeometricMorphism (ULift.{u + 1} Bool) isInfinityTopos_spaces.{u}
  obtain ⟨R, -, -, -, -, -, -, hRR, hOuter, hAdj⟩ :=
    exists_leftAdjointableFilteredBaseChangeRectangle_of_isProper p
      (isProperGeometricMorphism_sheafGlobalSections (ULift.{u + 1} Bool))
      (Δ[1] : SSet.{u + 1}) isFiltered_stdSimplex_one.{u}
  exact ⟨R, hRR, hOuter, hAdj⟩

/-! ### Part 2: Finite-colimit `Finset` witness and literal `RTop` pullback for HTT Lemma 7.3.3.8 -/

/-- `nerve (Finset (ULift ℕ))` admits all finite colimits, and `evalAtVertex_naturality` commutes
evaluation at `∅` with postcomposition by `Γ : Shv(ULift Bool) ⟶ 𝒮`. -/
example :
    AdmitsFiniteColimits (nerve (Finset (ULift.{u} ℕ))) ∧
    let J := (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Finset (ULift.{u} ℕ)))
    let k₀ : J _⦋0⦌ := ULift.up (nerveEquiv.symm (∅ : Finset (ULift.{u} ℕ)))
    let p := sheafGlobalSectionsGeometricMorphism (ULift.{u + 1} Bool) isInfinityTopos_spaces.{u}
    (ihom J).map p.pushforward ≫ evalAtVertex k₀ spaces.{u} =
      evalAtVertex k₀ (sheavesOfSpace (ULift.{u + 1} Bool) spaces.{u} : SSet.{u + 1}) ≫
        p.pushforward := by
  refine ⟨admitsFiniteColimits_nerve_finset (ULift.{u} ℕ), ?_⟩
  intro J k₀ p
  exact evalAtVertex_naturality (K := J) k₀ p.pushforward

/-- Literal `RTop` pullback square for HTT Lemma 7.3.3.8 on the non-discrete finite-limit category
`C = (nerve (Finset (ULift Bool))).op` (with final vertex `∅`) and the non-trivial ∞-topos
`X = Shv(ULift Bool)`. -/
example :
    let A : SSet.{u} := nerve (Finset (ULift.{u} Bool))
    let C : SSet.{u} := A.op
    letI : C.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    letI : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    let eOp : C.op ≅ A := SSet.opEquivalence.counitIso.app A
    let a₀ : A _⦋0⦌ := nerveEquiv.symm (∅ : Finset (ULift.{u} Bool))
    let c₀ : C _⦋0⦌ := SSet.opObjEquiv.symm a₀
    let ha₀ : LeanFormalizations.Quasicategories.IsInitial A a₀ :=
      (isInitial_nerve_iff_nonempty_isInitial (∅ : Finset (ULift.{u} Bool))).2
        ⟨IsInitial.ofUniqueHom (fun Y ↦ homOfLE (Finset.empty_subset Y))
          (fun _ _ ↦ Subsingleton.elim _ _)⟩
    let hc₀ : LeanFormalizations.Quasicategories.IsFinal C c₀ :=
      (isFinal_iff_isInitial_op c₀).2
        ((isInitial_iff_of_iso eOp (SSet.opObjEquiv.symm c₀)).2
          (show LeanFormalizations.Quasicategories.IsInitial A
            (eOp.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm c₀)) from ha₀))
    let π := sheafGlobalSectionsGeometricMorphism (ULift.{u + 1} Bool) isInfinityTopos_spaces.{u}
    let hX := π.sourceTopos
    let hPCX := isInfinityTopos_presheavesWith hX C
    let hPC := isInfinityTopos_presheavesWith isInfinityTopos_spaces.{u} C
    let hP := isGeometricMorphism_of_geometricMorphism (presheavesPostcompGeometricMorphism C π)
    let hevX := isGeometricMorphism_of_geometricMorphism (evalAtFinalGeometricMorphism C hc₀ hX)
    let hevS := isGeometricMorphism_of_geometricMorphism
      (evalAtFinalGeometricMorphism C hc₀ isInfinityTopos_spaces.{u})
    let hπ := isGeometricMorphism_of_geometricMorphism π
    IsPullbackSquare (rTopSquare (A := RTopStrict.of hPCX) (B := RTopStrict.of hPC)
      (C := RTopStrict.of hX) (D := RTopStrict.of isInfinityTopos_spaces.{u})
      hP hevX hevS hπ (evalAtVertex_naturality _ π.pushforward)) := by
  intro A C eOp a₀ c₀ ha₀ hc₀ π
  let : C.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have hA : AdmitsFiniteColimits A := admitsFiniteColimits_nerve_finset (ULift.{u} Bool)
  have hC : AdmitsFiniteColimits C.op := fun K _ d ↦ by
    obtain ⟨c, hc_d, hc⟩ := hA K (d ≫ eOp.hom)
    refine ⟨c ≫ eOp.inv, by rw [← Category.assoc, hc_d, Category.assoc, eOp.hom_inv_id,
      Category.comp_id], ?_⟩
    exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso eOp.inv) c).2 hc
  exact isPullbackSquare_presheafToposProduct_spaces hC hc₀ π

/-! ### Part 3: Negative control — Cartesian rectangle without properness, converse fails -/

/-- Negative control (HTT Remark 7.3.1.5 / Martini–Wolf Warning 3.1.3):
On the non-proper open inclusion `sierpinskiOpenInclusion.{u} : 𝒮 ⟶ Fun(Δ¹, 𝒮)`:
1. The base-change rectangle for `Finset (ULift Bool)` is still unconditionally Cartesian in
   `rTop.{u}` (Cartesianness of the right square does not require properness).
2. `sierpinskiOpenInclusion.{u}.pushforward` commutes with all `u`-small filtered colimits
   (`IsKappaContinuousOfSize`), yet `¬ IsProperGeometricMorphism sierpinskiOpenInclusion.{u}`.
Thus preserving all small filtered colimits does not imply properness. -/
example :
    (∃ R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      rectangleRightEdge R = geometricMorphismEdge sierpinskiOpenInclusion.{u} ∧
      IsCartesianRectangle R) ∧
    IsKappaContinuousOfSize sierpinskiOpenInclusion.{u}.pushforward Cardinal.aleph0.{u} ∧
    ¬ IsProperGeometricMorphism sierpinskiOpenInclusion.{u} := by
  obtain ⟨R, -, -, -, -, -, -, hRR, hCart, -⟩ :=
    exists_cartesianFilteredBaseChangeRectangle_finset (ULift.{u} Bool) sierpinskiOpenInclusion.{u}
  exact ⟨⟨R, hRR, hCart⟩, isKappaContinuousOfSize_sierpinskiOpenInclusion.{u},
    not_isProperGeometricMorphism_sierpinskiOpenInclusion.{u}⟩

end

end HigherToposTheory.Examples.ProperFilteredColimits

module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter6.EtaleGeometricMorphisms
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.LTopUniversalColimitLegs

/-!
# Examples and Negative Controls for `LTopUniversalColimitLegs` (toward HTT Remark 6.3.5.24)

This file uses narrow imports only (never `import HigherToposTheory`) and exercises the exported
declarations of `HigherToposTheory.Chapter6.LTopUniversalColimitLegs` at a symbolic universe `u`:

1. **Unconditional descent & large inverse-image colimit preservation on moving ∞-topoi**:
   - `example_descent_and_inverseImage_colimits`: applies
     `hasSmallColimitDescent_of_isInfinityTopos` to `spaces.{u}`,
     `hasSmallColimitDescent_largeSheaves` and `hasSmallColimitDescent_largeSheaves_small` to both
     `spaces.{u}` and the non-trivial étale slice `𝒮_{/twoPoints}`, and
     `preservesSmallColimits_largeGeometricMorphism_inverseImage` / `_small` to the genuine
     non-identity slice geometric morphism `π : 𝒮_{/twoPoints} ⟶ 𝒮`.

2. **Unconditional concrete colimit-leg universality on mounted `lTopSheaves.{u}`**:
   - `example_constFinal_colimitLeg_unconditional`: on the terminal sheaf
     `constFinalLTopSheaf.{u} ∈ lTopSheaves.{u}` and the weakly contractible shape `K = Δ[0]`,
     the constant cone `p : (Δ[0])▷ ⟶ lTopSheaves.{u}` has colimit restrictions
     `p ≫ lTopSheafRestriction hZ` in `largeSheaves Z` for EVERY ∞-topos `Z` unconditionally (via
     `isColimitDiagram_const_of_isWeaklyContractible`). We invoke
     `isUniversalLTopSheafMorphism_colimitLeg_of_restrictions_colimit`,
     `isUniversalLTopSheafMorphism_colimitLeg_of_restrictions_colimit_small`,
     `isCartesianTransformation_lTopBaseChange_of_universalEdges`,
     `isPullbackSquare_inducedLTopSquare_colimitLeg`,
     `isUniversalAt_lTopBaseChangeTransformation_iff`, and
     `isUniversal_lTopBaseChangeFamily_iff` unconditionally on mounted `lTopSheaves.{u}`, as well
     as `isUniversalLTopSheafMorphism_colimitLeg` and `isUniversalLTopSheafMorphism_colimitLeg_small`.

3. **Negative control — non-universal edge over a colimit-descent ∞-topos**:
   - `example_negative_control_nonuniversal_transition_edge`: on `Fun(Δ¹, spaces.{u})` with
     `θ.target = spaces.{u}` (which unconditionally satisfies `HasSmallColimitDescent.{u}` via
     `hasSmallColimitDescent_of_isInfinityTopos`), the arrow square with source edge
     `∅ ⟶ 1` (`eEmpty ⟶ eOne`) and target edge `id_1` fails `IsUniversalAt θ` — confirming that
     universal-edge hypotheses are nontrivial even when the target ∞-topos has full small colimit
     descent.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.RepresentableToposSheaves
open HigherToposTheory.LTopUniversalColimitLegs
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.LTopUniversalColimitLegs

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Part 1: Unconditional colimit descent and large inverse-image colimit preservation -/

/-- Unconditional colimit descent (`6.1.3.9` + `6.3.5.17`) and large inverse-image colimit
preservation (`6.3.5.18`) on `spaces.{u}` and the non-identity slice geometric morphism
`π : 𝒮_{/twoPoints} ⟶ 𝒮`. -/
theorem example_descent_and_inverseImage_colimits :
    let twoPts : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan (ULift.{u} Bool))
    ∃ π : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const twoPts : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
        spaces.{u},
      HasSmallColimitDescent.{u} spaces.{u} ∧
      HasSmallColimitDescent.{u + 1} (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) ∧
      HasSmallColimitDescent.{u} (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) ∧
      HasSmallColimitDescent.{u + 1}
        (largeSheaves.{u} (simplicialOvercategory
          (SSet.const twoPts : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) : SSet.{u + 2}) ∧
      PresheafAmbient.PreservesSmallColimits.{u + 1}
        (largeGeometricMorphism.{u} π).inverseImage ∧
      PresheafAmbient.PreservesSmallColimits.{u}
        (largeGeometricMorphism.{u} π).inverseImage := by
  intro twoPts
  obtain ⟨π, -, -⟩ := isInfinityTopos_spaces.{u}.exists_isEtale_slice twoPts
  exact ⟨π,
    hasSmallColimitDescent_of_isInfinityTopos isInfinityTopos_spaces.{u},
    hasSmallColimitDescent_largeSheaves.{u} isInfinityTopos_spaces.{u},
    hasSmallColimitDescent_largeSheaves_small.{u} isInfinityTopos_spaces.{u},
    hasSmallColimitDescent_largeSheaves.{u} π.sourceTopos,
    preservesSmallColimits_largeGeometricMorphism_inverseImage.{u} π,
    preservesSmallColimits_largeGeometricMorphism_inverseImage_small.{u} π⟩

/-! ### Part 2: Unconditional concrete colimit-leg universality on mounted `lTopSheaves.{u}` -/

/-- Constant functor `LTop.{u} ⟶ spaces.{u + 1}` at the terminal space `onePointSpace`. -/
private def constFinalLTopFunctor : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  SSet.const (spaces.ofKan onePointSpace.{u + 1})

private theorem isLTopSheaf_constFinal : IsLTopSheaf.{u} constFinalLTopFunctor.{u} := by
  intro i K _ q hq
  dsimp only [restrictToTopos]
  have hcomp : etaleSliceFamily.{u} i ≫ constFinalLTopFunctor.{u} =
      SSet.const (spaces.ofKan onePointSpace.{u + 1}) :=
    SSet.comp_const _ _
  rw [hcomp]
  exact preservesSmallLimits_const_of_isFinal.{u, u + 2}
    (isFinal_onePointSpace.{u + 1}) q hq

/-- The terminal sheaf as an object of `lTopSheaves.{u} = Shv̂(LTopᵒᵖ)`. -/
def constFinalLTopSheaf : (lTopSheaves.{u} : SSet.{u + 2}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1} constFinalLTopFunctor.{u},
    (mem_lTopSheaves_obj_zero.{u} _).2 (by
      rw [Equiv.symm_apply_apply]
      exact isLTopSheaf_constFinal.{u})⟩

/-- Unconditional mounted-`lTopSheaves.{u}` colimit-leg witness on the weakly contractible shape
`K = Δ[0]`: exercises `isUniversalLTopSheafMorphism_colimitLeg_of_restrictions_colimit`,
`isUniversalLTopSheafMorphism_colimitLeg_of_restrictions_colimit_small`,
`isCartesianTransformation_lTopBaseChange_of_universalEdges`,
`isPullbackSquare_inducedLTopSquare_colimitLeg`, `isUniversalAt_lTopBaseChangeTransformation_iff`,
and `isUniversal_lTopBaseChangeFamily_iff` without any external hypothesis. -/
theorem example_constFinal_colimitLeg_unconditional :
    let K : SSet.{u + 2} := Δ[0]
    let p : simplicialRightCone K ⟶ (lTopSheaves.{u} : SSet.{u + 2}) :=
      SSet.const constFinalLTopSheaf.{u}
    let v₀ : K _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let twoPts : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan (ULift.{u} Bool))
    ∃ π : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const twoPts : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
        spaces.{u},
      IsUniversalLTopSheafMorphism.{u} (colimitLeg p v₀) ∧
      IsUniversal lTopBaseChangeFamily.{u} (colimitLeg p v₀) ∧
      IsCartesianTransformation (p ≫ (lTopBaseChangeTransformation.{u} π).comparison) ∧
      IsPullbackSquare (inducedLTopSquare.{u} π (colimitLeg p v₀)) := by
  intro K p v₀ twoPts
  obtain ⟨π, -, -⟩ := isInfinityTopos_spaces.{u}.exists_isEtale_slice twoPts
  have hWeak : IsWeaklyContractible K := isWeaklyContractible_stdSimplex ⦋0⦌
  have hRestr : ∀ {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z),
      IsColimitDiagram (p ≫ lTopSheafRestriction.{u} hZ) := by
    intro Z hZ
    have : (largeSheaves.{u} Z : SSet.{u + 2}).Quasicategory :=
      (isInfinityTopos_largeSheaves.{u} hZ).quasicategory_ambient
    have hComp : p ≫ lTopSheafRestriction.{u} hZ =
        SSet.const ((lTopSheafRestriction.{u} hZ).app (op ⦋0⦌) constFinalLTopSheaf.{u}) :=
      SSet.const_comp _ _
    rw [hComp]
    exact isColimitDiagram_const_of_isWeaklyContractible hWeak _
  have hEdges : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ K,
      IsUniversalLTopSheafMorphism.{u} (e ≫ simplicialRightConeDiagram.app K ≫ p) := by
    intro e
    have hConst : e ≫ simplicialRightConeDiagram.app K ≫ p =
        SSet.const constFinalLTopSheaf.{u} := by
      rw [SSet.comp_const, SSet.comp_const]
    rw [hConst]
    exact isUniversalLTopSheafMorphism_const.{u} constFinalLTopSheaf.{u}
  have hLeg : IsUniversalLTopSheafMorphism.{u} (colimitLeg p v₀) :=
    isUniversalLTopSheafMorphism_colimitLeg_of_restrictions_colimit_small p hRestr hEdges v₀
  have _ : IsUniversalLTopSheafMorphism.{u} (colimitLeg p v₀) :=
    isUniversalLTopSheafMorphism_colimitLeg_of_restrictions_colimit p hRestr hEdges v₀
  have hCart : IsCartesianTransformation (p ≫ (lTopBaseChangeTransformation.{u} π).comparison) :=
    isCartesianTransformation_lTopBaseChange_of_universalEdges π p
      (hRestr π.targetTopos) (hRestr π.sourceTopos)
      (fun e ↦ (isUniversalLTopSheafMorphism_iff _).1 (hEdges e) _ _ π)
  have hPb : IsPullbackSquare (inducedLTopSquare.{u} π (colimitLeg p v₀)) :=
    isPullbackSquare_inducedLTopSquare_colimitLeg π p
      (hRestr π.targetTopos) (hRestr π.sourceTopos)
      (fun e ↦ (isUniversalLTopSheafMorphism_iff _).1 (hEdges e) _ _ π) v₀
  exact ⟨π, hLeg, (isUniversal_lTopBaseChangeFamily_iff _).2 hLeg, hCart, hPb⟩

/-- Exercising the conditional HTT Remark 6.3.5.24 interface (`isUniversalLTopSheafMorphism_colimitLeg`
and `isUniversalLTopSheafMorphism_colimitLeg_small`) parametrized strictly by `6.3.5.21`'s
colimit-preservation of `lTopSheafRestriction`. -/
theorem example_colimitLeg_from_restriction_preservation
    (hRestr : ∀ {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z),
      PresheafAmbient.PreservesSmallColimits.{u + 1} (lTopSheafRestriction.{u} hZ))
    (hRestrSmall : ∀ {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z),
      PresheafAmbient.PreservesSmallColimits.{u} (lTopSheafRestriction.{u} hZ)) :
    let K : SSet.{u + 2} := Δ[0]
    let p : simplicialRightCone K ⟶ (lTopSheaves.{u} : SSet.{u + 2}) :=
      SSet.const constFinalLTopSheaf.{u}
    let v₀ : K _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    IsUniversalLTopSheafMorphism.{u} (colimitLeg p v₀) := by
  intro K p v₀
  have hp : IsColimitDiagram p :=
    isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋0⦌) _
  have hEdges : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ K,
      IsUniversalLTopSheafMorphism.{u} (e ≫ simplicialRightConeDiagram.app K ≫ p) := by
    intro e
    have hConst : e ≫ simplicialRightConeDiagram.app K ≫ p =
        SSet.const constFinalLTopSheaf.{u} := by
      rw [SSet.comp_const, SSet.comp_const]
    rw [hConst]
    exact isUniversalLTopSheafMorphism_const.{u} constFinalLTopSheaf.{u}
  have _ := isUniversalLTopSheafMorphism_colimitLeg_small hRestrSmall p hp hEdges v₀
  exact isUniversalLTopSheafMorphism_colimitLeg hRestr p hp hEdges v₀

/-! ### Part 3: Negative control — non-universal edge over a colimit-descent ∞-topos -/

/-- Object assignment of the non-pullback square in `Type u` sending `(0, 0) ↦ PEmpty` and all
other corners to `PUnit`. -/
private def nonPullbackSquareObj (a b : Fin 2) : Type u :=
  match a, b with
  | 0, 0 => PEmpty.{u + 1}
  | _, _ => PUnit.{u + 1}

/-- Morphism assignment of the non-pullback square in `Type u`. -/
private def nonPullbackSquareMap {a b c d : Fin 2} (hab : a ≤ c) (hbd : b ≤ d) :
    nonPullbackSquareObj.{u} a b ⟶ nonPullbackSquareObj.{u} c d :=
  match a, b, c, d with
  | 0, 0, 0, 0 => 𝟙 PEmpty.{u + 1}
  | 0, 0, 0, 1 => TypeCat.ofHom PEmpty.elim
  | 0, 0, 1, 0 => TypeCat.ofHom PEmpty.elim
  | 0, 0, 1, 1 => TypeCat.ofHom PEmpty.elim
  | 0, 1, 0, 0 => False.elim (by revert hbd; decide)
  | 1, 0, 0, 0 => False.elim (by revert hab; decide)
  | 1, 1, 0, 0 => False.elim (by revert hab; decide)
  | 0, 1, 0, 1 => 𝟙 PUnit.{u + 1}
  | 0, 1, 1, 0 => 𝟙 PUnit.{u + 1}
  | 0, 1, 1, 1 => 𝟙 PUnit.{u + 1}
  | 1, 0, 0, 1 => 𝟙 PUnit.{u + 1}
  | 1, 0, 1, 0 => 𝟙 PUnit.{u + 1}
  | 1, 0, 1, 1 => 𝟙 PUnit.{u + 1}
  | 1, 1, 0, 1 => 𝟙 PUnit.{u + 1}
  | 1, 1, 1, 0 => 𝟙 PUnit.{u + 1}
  | 1, 1, 1, 1 => 𝟙 PUnit.{u + 1}

private theorem nonPullbackSquareMap_id (a b : Fin 2) :
    nonPullbackSquareMap.{u} (le_refl a) (le_refl b) = 𝟙 (nonPullbackSquareObj.{u} a b) := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem nonPullbackSquareMap_comp {a b c d e f : Fin 2}
    (h1 : a ≤ c) (h2 : b ≤ d) (h3 : c ≤ e) (h4 : d ≤ f) :
    nonPullbackSquareMap.{u} (h1.trans h3) (h2.trans h4) =
      nonPullbackSquareMap.{u} h1 h2 ≫ nonPullbackSquareMap.{u} h3 h4 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    first | rfl | (ext x; exact PEmpty.elim x)

/-- The simplicial square `Δ[1] ⊗ Δ[1] ⟶ nerve (Type u)` with source edge `PEmpty ⟶ PUnit` and
target edge `id_PUnit`. -/
private def nonPullbackSquareNerve :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ nerve.{u, u + 1} (Type u) where
  app d := TypeCat.ofHom fun p ↦
    { obj := fun i ↦ nonPullbackSquareObj.{u} (stdSimplex.asOrderHom p.1 i)
        (stdSimplex.asOrderHom p.2 i)
      map := fun {i j} hij ↦
        nonPullbackSquareMap
          ((stdSimplex.asOrderHom p.1).monotone (leOfHom hij))
          ((stdSimplex.asOrderHom p.2).monotone (leOfHom hij))
      map_id := fun i ↦ nonPullbackSquareMap_id _ _
      map_comp := fun {i j k} hij hjk ↦
        nonPullbackSquareMap_comp
          ((stdSimplex.asOrderHom p.1).monotone (leOfHom hij))
          ((stdSimplex.asOrderHom p.2).monotone (leOfHom hij))
          ((stdSimplex.asOrderHom p.1).monotone (leOfHom hjk))
          ((stdSimplex.asOrderHom p.2).monotone (leOfHom hjk)) }
  naturality _ _ _ := by
    ext p
    refine ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ ?_)
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    rfl

/-- **Negative control (non-universal edge over a colimit-descent ∞-topos)**:
on `Fun(Δ¹, spaces.{u})` with `θ.target = spaces.{u}` (which satisfies `HasSmallColimitDescent.{u}`
via `hasSmallColimitDescent_of_isInfinityTopos`), the arrow edge `α` sending `0 ↦ (∅ ⟶ 1)` and
`1 ↦ (1 ⟶ 1)` fails `IsUniversalAt θ` because its source edge `∅ ⟶ 1` is not an equivalence while
its target edge `id_1` is. -/
theorem example_negative_control_nonuniversal_transition_edge :
    let eEmpty : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan PEmpty.{u + 1})
    let eOne : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan PUnit.{u + 1})
    let E : SSet.{u + 1} := (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}
    let θ : BaseChangeTransformation E :=
      { target := spaces.{u}
        quasicategory := isInfinityTopos_spaces.{u}.quasicategory_ambient
        comparison := 𝟙 E }
    ∃ α : (Δ[1] : SSet.{u + 1}) ⟶ E,
      HasSmallColimitDescent.{u} θ.target ∧
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ α ≫ θ.sourceFunctor) = eEmpty ∧
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ α ≫ θ.sourceFunctor) = eOne ∧
      α ≫ θ.targetFunctor = SSet.const eOne ∧
      ¬ IsUniversalAt θ α := by
  intro eEmpty eOne E θ
  let emptyToOne : PEmpty.{u + 1} ⟶ PUnit.{u + 1} := TypeCat.ofHom PEmpty.elim
  let sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u} :=
    nonPullbackSquareNerve.{u} ≫ discreteSpaces.{u}
  let α : (Δ[1] : SSet.{u + 1}) ⟶ E := curry sq
  have hSrcEdge : α ≫ θ.sourceFunctor =
      SSet.yonedaEquiv.symm
        (discreteSpaces.{u}.app (op ⦋1⦌) (ComposableArrows.mk₁ emptyToOne)) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    dsimp only [θ, BaseChangeTransformation.sourceFunctor, α, sq]
    rw [Category.id_comp, curry_arrowEndpoint]
    have hEq : leftCylinderEndpoint (0 : Fin 2) (Δ[1] : SSet.{u + 1}) ≫
        nonPullbackSquareNerve.{u} =
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁ emptyToOne) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      refine ComposableArrows.ext₁ rfl rfl ?_
      ext x; exact PEmpty.elim x
    rw [← Category.assoc, hEq, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hTgtEdge : α ≫ θ.targetFunctor = SSet.const eOne := by
    apply SSet.yonedaEquiv.injective
    dsimp only [θ, BaseChangeTransformation.targetFunctor, α, sq]
    rw [Category.id_comp, curry_arrowEndpoint]
    have hEq : leftCylinderEndpoint (1 : Fin 2) (Δ[1] : SSet.{u + 1}) ≫
        nonPullbackSquareNerve.{u} =
        SSet.const (ComposableArrows.mk₀ PUnit.{u + 1}) := by
      apply SSet.yonedaEquiv.injective
      refine ComposableArrows.ext₁ rfl rfl ?_
      ext _; rfl
    rw [← Category.assoc, hEq, SSet.const_comp]
    rfl
  have hSrc : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ α ≫ θ.sourceFunctor) = eEmpty := by
    rw [hSrcEdge]
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ _) = eEmpty
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    have hNat := ConcreteCategory.congr_hom
      (discreteSpaces.{u}.naturality (SimplexCategory.δ (1 : Fin 2)).op)
      (ComposableArrows.mk₁ emptyToOne)
    have h0 : (nerve (Type u)).map (SimplexCategory.δ (1 : Fin 2)).op
        (ComposableArrows.mk₁ emptyToOne) = nerveEquiv.symm PEmpty.{u + 1} :=
      ComposableArrows.ext₀ rfl
    exact hNat.symm.trans ((congrArg (discreteSpaces.{u}.app (op ⦋0⦌)) h0).trans
      (discreteSpaces_vertex PEmpty.{u + 1}))
  have hTgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ α ≫ θ.sourceFunctor) = eOne := by
    rw [hSrcEdge]
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ _) = eOne
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    have hNat := ConcreteCategory.congr_hom
      (discreteSpaces.{u}.naturality (SimplexCategory.δ (0 : Fin 2)).op)
      (ComposableArrows.mk₁ emptyToOne)
    have h0 : (nerve (Type u)).map (SimplexCategory.δ (0 : Fin 2)).op
        (ComposableArrows.mk₁ emptyToOne) = nerveEquiv.symm PUnit.{u + 1} :=
      ComposableArrows.ext₀ rfl
    exact hNat.symm.trans ((congrArg (discreteSpaces.{u}.app (op ⦋0⦌)) h0).trans
      (discreteSpaces_vertex PUnit.{u + 1}))
  refine ⟨α, hasSmallColimitDescent_of_isInfinityTopos isInfinityTopos_spaces.{u},
    hSrc, hTgt, hTgtEdge, fun hUniv ↦ ?_⟩
  rw [isUniversalAt_iff_isCartesianEdge] at hUniv
  have : E.Quasicategory := functorSimplicialSet_quasicategory _ _
  have : InnerFibration (arrowEndpoint spaces.{u} 1) := arrowTarget_innerFibration
  have hTgtIso : IsIso (homMk ((Edge.mk' (SSet.yonedaEquiv (α ≫ θ.comparison))).map
      (arrowEndpoint spaces.{u} 1))) := by
    have hEq : ((Edge.mk' (SSet.yonedaEquiv (α ≫ θ.comparison))).map
        (arrowEndpoint spaces.{u} 1)).edge = (Edge.id eOne).edge := by
      rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc]
      change SSet.yonedaEquiv (α ≫ θ.targetFunctor) = (Edge.id eOne).edge
      rw [hTgtEdge]
      have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
        ext i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      change spaces.{u}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op eOne =
        spaces.{u}.map (SimplexCategory.σ (0 : Fin 1)).op eOne
      rw [hσ]
    exact isIso_homMk_of_edge_eq _ _ hEq.symm (by rw [HomotopyCategory.homMk_id]; infer_instance)
  have hEdgeIso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (α ≫ θ.comparison)))) :=
    (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint spaces.{u} 1) _).2
      ⟨by rw [Edge.mk'_edge, Equiv.symm_apply_apply]; exact hUniv, hTgtIso⟩
  let eα : Edge eEmpty eOne := Edge.mk (SSet.yonedaEquiv (α ≫ θ.sourceFunctor))
    (by
      rw [← hSrc]
      exact SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 : Fin 2)) (α ≫ θ.sourceFunctor))
    (by
      rw [← hTgt]
      exact SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2)) (α ≫ θ.sourceFunctor))
  have hαIso : IsIso (homMk eα) := by
    have hMapIso : IsIso (homMk ((Edge.mk' (SSet.yonedaEquiv (α ≫ θ.comparison))).map
        (arrowEndpoint spaces.{u} 0))) :=
      Functor.map_isIso (mapHomotopyCategory (arrowEndpoint spaces.{u} 0))
        (homMk (Edge.mk' (SSet.yonedaEquiv (α ≫ θ.comparison))))
    have hEq : ((Edge.mk' (SSet.yonedaEquiv (α ≫ θ.comparison))).map
        (arrowEndpoint spaces.{u} 0)).edge = eα.edge := by
      rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc]
      rfl
    exact isIso_homMk_of_edge_eq _ _ hEq hMapIso
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct eα).1 hαIso
  have hZero : (spaces.vertexEquiv eOne).obj _⦋0⦌ → (spaces.vertexEquiv eEmpty).obj _⦋0⦌ :=
    (spacesHom inv.inv).hom.app (op ⦋0⦌)
  have pt : (spaces.vertexEquiv eOne).obj _⦋0⦌ :=
    cast (congrArg (fun K : KanCat.{u} ↦ K.obj _⦋0⦌)
      (spaces.vertexEquiv_ofKan (discreteKan PUnit.{u + 1})).symm)
      (PUnit.unit : (discreteKan PUnit.{u + 1}).obj _⦋0⦌)
  have emptyPt : (discreteKan PEmpty.{u + 1}).obj _⦋0⦌ :=
    cast (congrArg (fun K : KanCat.{u} ↦ K.obj _⦋0⦌)
      (spaces.vertexEquiv_ofKan (discreteKan PEmpty.{u + 1}))) (hZero pt)
  exact PEmpty.elim emptyPt

end

end HigherToposTheory.Examples.LTopUniversalColimitLegs

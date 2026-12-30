module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceFixedFiberGraph
import HigherToposTheory.Chapter7.ToposShape.ActualSliceClassifierTerminal
import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeFixedFiber
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CylinderPostcomposition
import all Examples.CofilteredSliceConeComparison

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.ActualSliceFixedFiberGraph

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The graph triangle on the strict mapping fiber restricts to the actual
point-to-two-point inclusion. -/
theorem exists_actualSliceGraphTriangle_finiteInclusion :
    let C := spaces.{0}
    let I := (Δ[1] : SSet.{1})
    let A := (Δ[0] : SSet.{1})
    let K := spaces.ofKan (discreteKan (Fin 1))
    let L := spaces.ofKan (discreteKan (Fin 2))
    let e : I ⟶ C := SSet.yonedaEquiv.symm
      Examples.CofilteredSliceConeComparison.finiteInclusion.edge
    let F := fixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let i : F ⟶ (ihom I).obj C := pullback.fst _ _
    ∃ (l : I ⟶ (ihom (C ⊗ C)).obj ((ihom I).obj C))
      (x y : F _⦋0⦌) (g : A ⟶ cylinderMappingFiber x y),
      HigherToposTheory.IsCartesianEdge ((ihom (C ⊗ C)).map (targetEval C)) l ∧
      WeakExponentialLimit.ComposesOver
        (cylinderFamilyPrism g ≫ i ≫ arrowEndpoint C 0)
        (snd A I ≫ lift (SSet.const (K, L)) (𝟙 I) ≫ uncurry l ≫ arrowEndpoint C 0)
        (snd A I ≫ e) := by
  intro C I A K L e F i
  let T := cylinderMappingFiber K L
  obtain ⟨j, l, t, hj, _, hl, hcart, h₀, _, hInput, hVert, hStart, _, _⟩ :=
    exists_actualSliceGraphSections.{0}
  obtain ⟨x, g, _, _, hg⟩ :=
    exists_actualSliceFixedPair_mappingFiber K L j l hj hl t h₀ hVert hStart hInput
  let E := (ihom I).obj C
  let a : A ⟶ E := curry (fst I A ≫ e)
  have ha₀ : a ≫ arrowEndpoint C 0 = SSet.const K := by
    rw [show a = curry (fst I A ≫ e) from rfl, curry_arrowEndpoint, leftCylinderEndpoint, lift_fst_assoc]
    simpa only [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_symm_zero] using
      Examples.CofilteredSliceConeComparison.finiteInclusion.δ_one_yonedaEquiv_symm
  have ha₁ : a ≫ arrowEndpoint C 1 = SSet.const L := by
    rw [show a = curry (fst I A ≫ e) from rfl, curry_arrowEndpoint, leftCylinderEndpoint, lift_fst_assoc]
    simpa only [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_symm_zero] using
      Examples.CofilteredSliceConeComparison.finiteInclusion.δ_zero_yonedaEquiv_symm
  have hPair : a ≫ arrowEndpoints C = SSet.const (K, L) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [arrowEndpoints, Category.assoc, lift_fst, SSet.const_comp]
      exact ha₀
    · rw [arrowEndpoints, Category.assoc, lift_snd, SSet.const_comp]
      exact ha₁
  let v : A ⟶ T := pullback.lift a (𝟙 A) (by simpa using hPair)
  have hv : cylinderFamilyPrism v = snd A I ≫ e := by
    rw [cylinderFamilyPrism, cylinderMappingFiberHomEquiv_uncurry, pullback.lift_fst, uncurry_curry,
      braiding_hom_fst_assoc]
  refine ⟨l, x, _, v ≫ g, hcart, ?_⟩
  have h := hg.whisker v (𝟙 C)
  have h₁ : (v ▷ I) ≫ (cylinderFamilyPrism g ≫ i ≫ arrowEndpoint C 0) ≫ 𝟙 C =
      cylinderFamilyPrism (v ≫ g) ≫ i ≫ arrowEndpoint C 0 := by
    have hp : (v ▷ I) ≫ cylinderFamilyPrism g = cylinderFamilyPrism (v ≫ g) :=
      WeakExponentialLimit.prism_pre g v
    rw [Category.comp_id, ← Category.assoc (v ▷ I), hp]
  have h₂ : (v ▷ I) ≫ (snd T I ≫ lift (SSet.const (K, L)) (𝟙 I) ≫
      uncurry l ≫ arrowEndpoint C 0) ≫ 𝟙 C =
      snd A I ≫ lift (SSet.const (K, L)) (𝟙 I) ≫ uncurry l ≫ arrowEndpoint C 0 := by
    simp only [Category.comp_id, whiskerRight_snd_assoc]
  have h₃ : (v ▷ I) ≫ cylinderFamilyPrism (𝟙 T) ≫ 𝟙 C = snd A I ≫ e := by
    rw [Category.comp_id]
    exact (WeakExponentialLimit.prism_pre (𝟙 T) v).trans
      ((congrArg cylinderFamilyPrism (Category.comp_id v)).trans hv)
  rw [h₁, h₂, h₃] at h
  exact h

/-- The same classifier supplies the equivalence of the literal map at the
terminal slice and the strict opposite chart at the finite two-point space. -/
theorem actualSliceTerminal_and_oppositeChart_finite :
    ∃ ψ : sliceClassifierSpaces.{0}.op ⟶ (LTop.{0} : SSet.{2}),
      let K := spaces.ofKan (discreteKan (Fin 2))
      let x := (actualSliceOppositeBase ψ).app (Opposite.op ⦋0⦌) (ULift.up K)
      let P := fixedTargetArrowFiber (SSet.const K : Δ[0] ⟶ spaces.{0})
      RightFibrationPointwiseEquivalence (actualSliceClassifierSliceMap ψ (spaces.ofKan onePointSpace.{0})) ∧
      ∃ c : SSet.uliftFunctor.{2, 1}.obj P.op ⟶
        pullback lTopMarkedFibration.{0}.hom.hom (SSet.const x : Δ[0] ⟶ _),
        categoricalEquivalences c := by
  obtain ⟨ψ, hψ⟩ := exists_spacesSliceLTopClassifier.{0}
  exact ⟨ψ, rightFibrationPointwiseEquivalence_actualSliceClassifierSliceMap_of_isFinal hψ
    isFinal_onePointSpace, exists_categoricalEquivalence_actualSliceOppositeFixedFiber hψ _⟩

end Examples.ActualSliceFixedFiberGraph

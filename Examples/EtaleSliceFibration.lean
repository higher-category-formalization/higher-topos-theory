module

import all Examples.AlgebraicGeometricMorphisms
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter6.AlgebraicGeometricMorphisms
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.SpacesConnectivity

/-!
# Positive and negative witnesses for étale geometric morphisms and the slice fibration

This file provides concrete witnesses for `HigherToposTheory.Chapter6.EtaleSliceFibration`
(HTT Remarks 6.3.5.3 and 6.3.5.10):

1. **Positive witness (`X = 𝒮`, slice over the 2-point space `twoPoints`)**:
   `targetEval spaces.{u}` is a Cartesian (and coCartesian) fibration whose strict fiber over
   `twoPoints` is an ∞-topos equivalent to `𝒮_{/twoPoints}`, and the slice geometric morphism
   `𝒮_{/twoPoints} ⟶ 𝒮` is étale in both left- and right-adjoint orientations.
2. **Positive witness (pullback along a non-equivalence)**:
   the point inclusion `inclusion b : point ⟶ twoPoints` is not an equivalence in `spaces.{u}`,
   and its Cartesian pullback `𝒮_{/twoPoints} ⟶ 𝒮_{/point}` is an étale geometric morphism in
   both orientations, commuting with the slice inverse images from `𝒮`.
3. **Positive witness (final object)**:
   over the final object `point` of `𝒮`, `𝒮_{/point} ⟶ 𝒮` is a trivial Kan fibration inducing
   an étale equivalence `𝒮_{/point} ≃ 𝒮` and an isomorphism in `HomotopyLTopEt`.
4. **Negative witness (a genuine non-étale geometric morphism of ∞-topoi)**:
   the geometric morphism `π : 𝒮^{Δ¹} ⟶ 𝒮^{Δ⁰}` (whose inverse image sends a space to its
   identity arrow) is not algebraic, hence not étale in either the left-adjoint or right-adjoint
   orientation, showing that `HomotopyLTopEt ⊂ HomotopyLTop` and `HomotopyRTopEt ⊂ HomotopyRTop`
   are strict subcategories.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.EtaleSliceFibration Opposite SSet
open HigherToposTheory.Examples.AlgebraicGeometricMorphisms
  (point inclusion exists_not_isAlgebraic Diagrams constant)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.EtaleSliceFibration

noncomputable section

/-- The discrete space with two points in `spaces.{u}`. -/
abbrev twoPointSpace : spaces.{u} _⦋0⦌ :=
  HigherToposTheory.Examples.AlgebraicGeometricMorphisms.twoPoints.{u}

/-! ### 1. Positive witness: `spaces` and its slice over the 2-point space -/

theorem isCartesianFibration_targetEval_spaces :
    IsCartesianFibration (targetEval spaces.{u}) :=
  isCartesianFibration_targetEval isInfinityTopos_spaces

theorem isCocartesianFibration_targetEval_spaces :
    IsCocartesianFibration (targetEval spaces.{u}) :=
  isCocartesianFibration_targetEval isInfinityTopos_spaces

theorem isInfinityTopos_targetEvalFiber_twoPoints :
    IsInfinityTopos.{u, u + 1}
      (fixedTargetArrowFiber (SSet.const twoPointSpace.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) :=
  isInfinityTopos_targetEvalFiber isInfinityTopos_spaces twoPointSpace.{u}

theorem categoricalEquivalences_targetEvalFiber_twoPoints :
    categoricalEquivalences
      (overcategoryToFixedTargetArrowFiber
        (SSet.const twoPointSpace.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) :=
  categoricalEquivalences_targetEvalFiber_comparison isInfinityTopos_spaces twoPointSpace.{u}

/-- The slice geometric morphism `𝒮_{/twoPoints} ⟶ 𝒮` is étale in both left- and right-adjoint
orientations (HTT Remark 6.3.5.3). -/
theorem exists_etale_slice_twoPoints :
    ∃ π : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const twoPointSpace.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
        spaces.{u},
      IsEtaleLeftGeometricMorphism.{u, u + 1} π.inverseImage ∧
      IsEtaleRightGeometricMorphism.{u, u + 1} π.pushforward ∧
      (LeftGeometricMorphism.ofGeometricMorphism π).IsEtale := by
  obtain ⟨π, -, hEt⟩ := isInfinityTopos_spaces.exists_isEtale_slice twoPointSpace.{u}
  have hL : IsEtaleLeftGeometricMorphism.{u, u + 1} π.inverseImage := ⟨π, rfl, hEt⟩
  have hR : IsEtaleRightGeometricMorphism.{u, u + 1} π.pushforward :=
    (isEtaleLeftGeometricMorphism_iff_isEtaleRightGeometricMorphism π.adjunction).1 hL
  exact ⟨π, hL, hR, hEt⟩

/-! ### 2. Positive witness: pullback along a non-equivalence `point ⟶ twoPoints` -/

/-- The inclusion of one point into the 2-point space is not an equivalence in `spaces`. -/
theorem not_isIso_inclusion (b : Bool) : ¬ IsIso (homMk (inclusion.{u} b)) := by
  intro hIso
  have hπ₀ : IsIso (spacesπ₀.map (homMk (inclusion.{u} b))) := inferInstance
  let f : spacesπ₀.obj (HomotopyCategory.mk point.{u}) ⟶
      spacesπ₀.obj (HomotopyCategory.mk twoPointSpace.{u}) :=
    spacesπ₀.map (homMk (inclusion.{u} b))
  let g : spacesπ₀.obj (HomotopyCategory.mk twoPointSpace.{u}) ⟶
      spacesπ₀.obj (HomotopyCategory.mk point.{u}) :=
    inv f
  let y : spacesπ₀.obj (HomotopyCategory.mk twoPointSpace.{u}) :=
    (π₀DiscreteKanEquiv (ULift.{u} Bool)).symm ⟨!b⟩
  have hfg : f (g y) = y := ConcreteCategory.congr_hom (IsIso.inv_hom_id f) y
  have hf_val : ∀ x, π₀DiscreteKanEquiv (ULift.{u} Bool) (f x) = ⟨b⟩ := fun x ↦ by
    dsimp only [f]
    refine (congrArg (π₀DiscreteKanEquiv (ULift.{u} Bool))
      (spacesπ₀_map_homMk (inclusion.{u} b) x)).trans ?_
    refine Eq.trans ?_ (π₀DiscreteKanEquiv_toDiscreteKan
      (X := onePointSpace.{u}) (fun _ ↦ (⟨b⟩ : ULift.{u} Bool)) x)
    exact congrArg (fun k : onePointSpace.{u} ⟶ discreteKan (ULift.{u} Bool) ↦
      π₀DiscreteKanEquiv (ULift.{u} Bool) (mapπ₀ k.hom x)) (spacesHom_spacesEdgeOfHom _)
  have hEq : (⟨b⟩ : ULift.{u} Bool) = ⟨!b⟩ := by
    calc (⟨b⟩ : ULift.{u} Bool)
        = π₀DiscreteKanEquiv (ULift.{u} Bool) (f (g y)) := (hf_val (g y)).symm
      _ = π₀DiscreteKanEquiv (ULift.{u} Bool) y := congrArg _ hfg
      _ = ⟨!b⟩ := Equiv.apply_symm_apply _ _
  have hBool : b = !b := congrArg ULift.down hEq
  cases b <;> cases hBool

/-- Pullback along the non-equivalence `inclusion b : point ⟶ twoPoints` is an étale geometric
morphism `𝒮_{/twoPoints} ⟶ 𝒮_{/point}` in both orientations. -/
theorem exists_etalePullback_along_nonEquivalence (b : Bool) :
    let α : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.yonedaEquiv.symm (inclusion.{u} b).edge
    ¬ IsIso (homMk (inclusion.{u} b)) ∧
    ∃ φ : LeftGeometricMorphism.{u, u + 1}
        (simplicialOvercategory (edgeEndpointPoint α 1))
        (simplicialOvercategory (edgeEndpointPoint α 0)),
      (slicePullbackCorrespondence α).IsAssociatedRight φ.inverseImage ∧
      φ.IsEtale ∧
      IsEtaleLeftGeometricMorphism.{u, u + 1} φ.inverseImage ∧
      IsEtaleRightGeometricMorphism.{u, u + 1} φ.pushforward := by
  have := isInfinityTopos_spaces.{u}.quasicategory_ambient
  let α : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.yonedaEquiv.symm (inclusion.{u} b).edge
  obtain ⟨φ, hAssoc, hEt⟩ :=
    exists_etaleLeftGeometricMorphism_slicePullback isInfinityTopos_spaces.{u} α
  have hL : IsEtaleLeftGeometricMorphism.{u, u + 1} φ.inverseImage :=
    ⟨φ.toGeometricMorphism, rfl, hEt⟩
  have hR : IsEtaleRightGeometricMorphism.{u, u + 1} φ.pushforward :=
    (isEtaleLeftGeometricMorphism_iff_isEtaleRightGeometricMorphism φ.adjunction).1 hL
  exact ⟨not_isIso_inclusion b, φ, hAssoc, hEt, hL, hR⟩

/-! ### 3. Positive witness: final object `point` of `spaces` -/

theorem exists_etaleEquivalence_spaces_point :
    ∃ φ : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const point.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
        spaces.{u},
      φ.pushforward =
        simplicialOvercategoryProjection
          (SSet.const point.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) ∧
      trivialKanFibrations φ.pushforward ∧
      categoricalEquivalences φ.inverseImage ∧
      φ.IsEtale := by
  obtain ⟨φ, hpush, htriv, hinv, -, hEt⟩ :=
    exists_etaleEquivalence_sliceOverFinal isInfinityTopos_spaces.{u} isFinal_onePointSpace.{u}
  exact ⟨φ, hpush, htriv, hinv, hEt⟩

theorem nonempty_sliceHomotopyFunctor_spaces_pointIso :
    Nonempty
      ((sliceHomotopyFunctor isInfinityTopos_spaces.{u}).obj
          (op (HomotopyCategory.mk point.{u})) ≅
        ⟨⟨⟨spaces.{u}, isInfinityTopos_spaces.{u}⟩⟩⟩) :=
  nonempty_sliceHomotopyFunctor_finalIso isInfinityTopos_spaces.{u} isFinal_onePointSpace.{u}

/-- The Proposition 5.2.6.2 antiequivalence on `𝒮` restricts strictly along the inclusions to the
étale hom-∞-categories, retaining vertexwise adjunctions. -/
theorem exists_etaleAdjointFunctorEquivalence_spaces :
    ∃ (F : (HigherToposTheory.AdjointFunctorCategories.FunLeft spaces.{u} spaces.{u} :
          SSet.{u + 1}) ⟶
        (HigherToposTheory.AdjointFunctorCategories.FunRight spaces.{u} spaces.{u} :
          SSet.{u + 1}).op)
      (F_et : (etaleLeftGeometricSubcomplex spaces.{u} spaces.{u} : SSet.{u + 1}) ⟶
        (etaleRightGeometricSubcomplex spaces.{u} spaces.{u} : SSet.{u + 1}).op),
      categoricalEquivalences F ∧
      categoricalEquivalences F_et ∧
      F_et ≫ opFunctor.map (etaleRightGeometricSubcomplex spaces.{u} spaces.{u}).ι =
        (etaleLeftGeometricSubcomplex spaces.{u} spaces.{u}).ι ≫ F ∧
      ∀ v : (etaleLeftGeometricSubcomplex spaces.{u} spaces.{u} : SSet.{u + 1}) _⦋0⦌,
        IsQuasicategoryLeftAdjoint
          (functorSimplicialSetVertexEquiv spaces.{u} spaces.{u} v.val.val)
          (functorSimplicialSetVertexEquiv spaces.{u} spaces.{u}
            (SSet.opObjEquiv (F_et.app (op ⦋0⦌) v)).val.val) :=
  exists_etaleAdjointFunctorEquivalence isInfinityTopos_spaces.{u} isInfinityTopos_spaces.{u}

/-! ### 4. Negative witness: a non-étale geometric morphism `𝒮^{Δ¹} ⟶ 𝒮^{Δ⁰}` -/

/-- The geometric morphism `π : 𝒮^{Δ¹} ⟶ 𝒮^{Δ⁰}` with inverse image `K ↦ (id : K ⟶ K)` is a
genuine geometric morphism of ∞-topoi which is NOT étale in either orientation, witnessing that
`HomotopyLTopEt ⊂ HomotopyLTop` and `HomotopyRTopEt ⊂ HomotopyRTop` are strict subcategories. -/
theorem exists_nonEtale_geometricMorphism :
    ∃ π : GeometricMorphism.{u, u + 1} (Diagrams.{u} 1) (Diagrams.{u} 0),
      π.inverseImage = constant.{u} ∧
      IsLeftGeometricMorphism.{u, u + 1} π.inverseImage ∧
      IsRightGeometricMorphism.{u, u + 1} π.pushforward ∧
      ¬ π.IsEtale ∧
      ¬ (LeftGeometricMorphism.ofGeometricMorphism π).IsEtale ∧
      ¬ IsEtaleLeftGeometricMorphism.{u, u + 1} π.inverseImage ∧
      ¬ IsEtaleRightGeometricMorphism.{u, u + 1} π.pushforward := by
  obtain ⟨π, hInv, hNotAlg⟩ := exists_not_isAlgebraic.{u}
  have hNotEt : ¬ π.IsEtale := fun hEt ↦ hNotAlg hEt.isAlgebraic
  have hNotL : ¬ IsEtaleLeftGeometricMorphism.{u, u + 1} π.inverseImage := by
    rintro ⟨ψ, hψ, hψEt⟩
    exact hNotEt (show IsEtaleInverseImage π.inverseImage from hψ ▸ hψEt)
  have hNotR : ¬ IsEtaleRightGeometricMorphism.{u, u + 1} π.pushforward := fun hR ↦
    hNotL ((isEtaleLeftGeometricMorphism_iff_isEtaleRightGeometricMorphism π.adjunction).2 hR)
  exact ⟨π, hInv, ⟨π, rfl⟩, ⟨π, rfl⟩, hNotEt, hNotEt, hNotL, hNotR⟩

end

end HigherToposTheory.Examples.EtaleSliceFibration

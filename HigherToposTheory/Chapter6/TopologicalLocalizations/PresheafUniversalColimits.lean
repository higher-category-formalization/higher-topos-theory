module

public import HigherToposTheory.Chapter5.PresheafLimitsColimits
public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter6.MonomorphismCriteria
public import HigherToposTheory.Chapter6.SpacesUniversalColimits
public import HigherToposTheory.Chapter6.SpacesPullbacks

import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Universal colimits and pointwise monomorphisms in presheaves

Small colimits in `presheaves C = Fun(Cᵒᵖ, spaces)` are universal
(`printedPresheaves_hasSmallUniversalColimits`), deduced pointwise from universal
small colimits in `spaces` (`spaces_hasSmallUniversalColimits_original`, HTT
Lemma 6.1.3.14(1)). Likewise, monomorphisms in `presheaves C` are detected
pointwise by evaluation at vertices of `C` (`isMonomorphism_presheaves_iff_eval`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem small_cospanShape : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{u + 1}) := by
  intro d
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ((Λ[2, 2] : SSet.{u + 1}).obj d)
  exact Small.mk' (e.trans (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n).symm)

/-- The arrow target projection of `presheaves C` is a Cartesian fibration
(equivalently, `presheaves C` admits all pullbacks). -/
theorem presheaves_arrowTarget_isCartesianFibration (C : SSet.{u}) :
    IsCartesianFibration (arrowEndpoint (presheaves C) 1) := by
  apply isCartesianFibration_arrowTarget_iff_cospanLimits.2
  intro p
  let : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{u + 1}) := small_cospanShape.{u}
  obtain ⟨q, hq, hlim⟩ := (exists_limitAndColimitDiagrams_presheaves p).1
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩
  refine ⟨c, (isInfinityLimit_iff_isLimitDiagram p c).2 ?_⟩
  simpa only [c, Equiv.apply_symm_apply] using hlim

/-- Evaluation detects and preserves small limit cones in `presheaves C`. -/
theorem isLimitDiagram_presheaves_iff {K : SSet.{u + 1}} {C : SSet.{u}}
    [FunctorToTypes.Small.{u} K] (c : simplicialLeftCone K ⟶ presheaves C) :
    IsLimitDiagram c ↔
      ∀ s : (SSet.uliftFunctor.{u + 1, u}.obj C.op) _⦋0⦌,
        IsLimitDiagram (c ≫ evalAtVertex s spaces.{u}) :=
  isLimitDiagram_functor_iff c fun s ↦ by
    obtain ⟨c', hc', _, hlim⟩ := exists_limitDiagram_spaces (K := K)
      ((simplicialLeftConeDiagram.app K ≫ c) ≫ evalAtVertex s spaces.{u})
    exact ⟨c', hc', hlim⟩

/-- Evaluation at a vertex preserves pullback squares in `presheaves C`. -/
theorem evalAtVertex_preservesPullbacks {C : SSet.{u}}
    (s : (SSet.uliftFunctor.{u + 1, u}.obj C.op) _⦋0⦌)
    {c : simplicialLeftCone (Λ[2, 2] : SSet.{u + 1}) ⟶ presheaves C}
    (hc : IsLimitDiagram c) :
    IsLimitDiagram (c ≫ evalAtVertex s spaces.{u}) := by
  let : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{u + 1}) := small_cospanShape.{u}
  exact (isLimitDiagram_presheaves_iff c).1 hc s

private theorem evalAtVertex_arrowEndpoint {S D : SSet.{u}} (s : S _⦋0⦌) (i : Fin 2) :
    (ihom (Δ[1] : SSet.{u})).map (evalAtVertex s D) ≫ arrowEndpoint D i =
      arrowEndpoint ((ihom S).obj D) i ≫ evalAtVertex s D :=
  LeanFormalizations.Quasicategories.arrowEndpoint_postcomp i (evalAtVertex s D)

/-- **Small colimits in `presheaves C` are universal.** For every small simplicial
set `C`, `presheaves C` has universal colimits of all degreewise `u`-small shapes
in `SSet.{u + 1}`. -/
theorem printedPresheaves_hasSmallUniversalColimits (C : SSet.{u}) :
    HasSmallUniversalColimits.{u + 1, u} (presheaves C) := by
  have hp : IsCartesianFibration (arrowEndpoint (presheaves C) 1) :=
    presheaves_arrowTarget_isCartesianFibration C
  have hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ presheaves C),
      ∃ c, IsInfinityColimit d c := fun K _ d ↦ by
    obtain ⟨q, hq, hcol⟩ := (exists_limitAndColimitDiagrams_presheaves d).2
    let c := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩
    refine ⟨c, (isInfinityColimit_iff_isColimitDiagram d c).2 ?_⟩
    simpa only [c, Equiv.apply_symm_apply] using hcol
  have hSpacesColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ spaces.{u}),
      ∃ c, IsInfinityColimit d c := fun K _ d ↦ by
    obtain ⟨q, hq, hcol⟩ := exists_colimitDiagram_spaces d
    let c := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩
    refine ⟨c, (isInfinityColimit_iff_isColimitDiagram d c).2 ?_⟩
    simpa only [c, Equiv.apply_symm_apply] using hcol
  have hSpacesCrit := ((hasSmallUniversalColimits_tfae
    spaces_arrowTarget_isCartesianFibration hSpacesColim).out 1 5).1
    spaces_hasSmallUniversalColimits_original
  refine ((hasSmallUniversalColimits_tfae hp hColim).out 1 5).2 ?_
  intro K _ α hCart hTgt
  apply (isColimitDiagram_functorSpaces_iff (α ≫ arrowEndpoint (presheaves C) 0)).2
  intro s
  have hCartEval : IsCartesianTransformation (α ≫ (ihom (Δ[1] : SSet.{u + 1})).map
      (evalAtVertex s spaces.{u})) :=
    hCart.postcomp_of_preservesPullbacks fun c hc ↦ evalAtVertex_preservesPullbacks s hc
  have hTgtEval : IsColimitDiagram
      ((α ≫ (ihom (Δ[1] : SSet.{u + 1})).map (evalAtVertex s spaces.{u})) ≫
        arrowEndpoint spaces.{u} 1) := by
    rw [Category.assoc, evalAtVertex_arrowEndpoint, ← Category.assoc]
    exact (isColimitDiagram_functorSpaces_iff _).1 hTgt s
  have hSrcEval := hSpacesCrit K _ hCartEval hTgtEval
  rwa [Category.assoc, evalAtVertex_arrowEndpoint, ← Category.assoc] at hSrcEval

/-- An edge in `presheaves C` is a monomorphism if and only if its evaluation at
every vertex of `C` is a monomorphism in `spaces`. -/
theorem isMonomorphism_presheaves_iff_eval {C : SSet.{u}}
    (f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C) :
    IsMonomorphism (Edge.mk' (SSet.yonedaEquiv f)) ↔
      ∀ s : (SSet.uliftFunctor.{u + 1, u}.obj C.op) _⦋0⦌,
        IsMonomorphism (Edge.mk' (SSet.yonedaEquiv (f ≫ evalAtVertex s spaces.{u}))) := by
  let : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{u + 1}) := small_cospanShape.{u}
  have hMono (X : SSet.{u + 1}) [X.Quasicategory]
      (hX : IsCartesianFibration (arrowEndpoint X 1)) (g : (Δ[1] : SSet.{u + 1}) ⟶ X) :
      IsMonomorphism (Edge.mk' (SSet.yonedaEquiv g)) ↔
        IsLimitDiagram (arrowCoherentSquare (minSquare g)) := by
    rw [isMonomorphism_iff_isCartesianEdge_minSquare hX (Edge.mk' (SSet.yonedaEquiv g)),
      SSet.Edge.mk'_edge, SSet.yonedaEquiv.symm_apply_apply]
    exact isCartesianEdge_arrowTarget_iff_isLimitDiagram (minSquare g)
  rw [hMono (presheaves C) (presheaves_arrowTarget_isCartesianFibration C) f,
    isLimitDiagram_presheaves_iff]
  refine forall_congr' fun s ↦ ?_
  rw [hMono spaces.{u} spaces_arrowTarget_isCartesianFibration (f ≫ evalAtVertex s spaces.{u})]
  have hEq : arrowCoherentSquare (minSquare f) ≫ evalAtVertex s spaces.{u} =
      arrowCoherentSquare (minSquare (f ≫ evalAtVertex s spaces.{u})) := by
    simp only [arrowCoherentSquare_eq, minSquare, uncurry_curry, Category.assoc]
  rw [hEq]

end

end HigherToposTheory

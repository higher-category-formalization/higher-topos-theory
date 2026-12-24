module

public import HigherToposTheory.Chapter6.YonedaPullbackDetection
public import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import HigherToposTheory.Chapter5.TruncatedMorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-! The second application of Yoneda density in the proof of HTT Proposition 6.1.5.2. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint)
open scoped Simplicial

universe u v

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in
theorem pullbackSquare_vertex {C : SSet.{v}}
    (e : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C) (i j : Fin 2) :
    SSet.yonedaEquiv (edgeEndpointPoint (e ≫ arrowEndpoint C i) j) =
      (uncurry e).app (op ⦋0⦌) (squareShapeVertex i j) := by
  have h := curry_arrowEndpoint i (uncurry e)
  rw [curry_uncurry] at h
  rw [h]
  change SSet.yonedaEquiv (SSet.const
    (((LeanFormalizations.Quasicategories.leftCylinderEndpoint i (Δ[1] : SSet.{v}) ≫
      uncurry e).app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm j))) = _
  rw [SSet.yonedaEquiv_const]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem pullbackOtherLegSource_eq {C : SSet.{v}}
    (e : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C) :
    pullbackOtherLegSource e = (uncurry e).app (op ⦋0⦌) (squareShapeVertex 0 1) := by
  change SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e ≫ arrowEndpoint C 0) = _
  rw [← pullbackSquare_vertex e 0 1, edgeEndpointPoint_one]

set_option backward.isDefEq.respectTransparency false in
theorem pullbackSquare_vertex_transpose {C : SSet.{v}}
    (e : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C) (i j : Fin 2) :
    (uncurry (arrowTranspose e)).app (op ⦋0⦌) (squareShapeVertex i j) =
      (uncurry e).app (op ⦋0⦌) (squareShapeVertex j i) := by
  rw [arrowTranspose, uncurry_curry]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem pullbackImage_transpose {C D : SSet.{v}} (F : C ⟶ D)
    (e : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C) :
    IsLimitDiagram (arrowCoherentSquare (arrowTranspose e) ≫ F) ↔
      IsLimitDiagram (arrowCoherentSquare e ≫ F) := by
  have h : arrowTranspose (e ≫ (ihom (Δ[1] : SSet.{v})).map F) =
      arrowTranspose e ≫ (ihom (Δ[1] : SSet.{v})).map F := by
    simp only [arrowTranspose, ← curry_natural_right, uncurry_natural_right, Category.assoc]
  rw [← arrowCoherentSquare_ihom_map, ← arrowCoherentSquare_ihom_map, ← h]
  exact isLimitDiagram_arrowCoherentSquare_transpose _

/-- Left exactness at the corner preserves the actual Cartesian square. -/
theorem IsLeftExactAt.isLimitDiagram_arrowCoherentSquare {C D : SSet.{v}} [C.Quasicategory]
    {F : C ⟶ D} (e : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C)
    (hF : IsLeftExactAt F (SSet.yonedaEquiv (edgeEndpointPoint (e ≫ arrowEndpoint C 1) 1)))
    (he : IsCartesianEdge (arrowEndpoint C 1) e) : IsLimitDiagram (arrowCoherentSquare e ≫ F) := by
  have h := (isLeftExactAt_iff_isPullbackSquare _ _).1 hF (uncurry e)
    ((isCartesianEdge_arrowTarget_iff_isPullbackSquare e).1 he) (pullbackSquare_vertex e 1 1).symm
  rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare, Category.assoc]
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- To be left exact at a presheaf, it suffices to preserve the supplied
pullbacks there in which both legs into the presheaf have representable
domains. The condition uses the original Yoneda map on both legs. -/
theorem isLeftExactAt_of_smallDensityCones {B C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (j : B ⟶ C) (hJ : HasSmallDensityCones.{u,v} j)
    (hColC : PresheafAmbient.AdmitsSmallColimits.{u,v} C)
    (F : C ⟶ D) (hF : PresheafAmbient.PreservesSmallColimits.{u,v} F)
    (hC : HasSmallUniversalColimits.{v,u} (C))
    (hD : HasSmallUniversalColimits.{v,u} D)
    (z : (C) _⦋0⦌)
    (hRep : ∀ s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C,
      IsPullbackSquare s → s.app (op ⦋0⦌) (squareShapeVertex 1 1) = z →
      s.app (op ⦋0⦌) (squareShapeVertex 0 1) ∈ Set.range (j.app (op ⦋0⦌)) →
      s.app (op ⦋0⦌) (squareShapeVertex 1 0) ∈ Set.range (j.app (op ⦋0⦌)) →
      IsPullbackSquare (s ≫ F)) : IsLeftExactAt F z := by
  rw [isLeftExactAt_iff_isPullbackSquare]
  intro s hs hz
  let e := curry s
  let f := e ≫ arrowEndpoint C 1
  have hf : SSet.yonedaEquiv (edgeEndpointPoint f 1) = z := by
    rw [pullbackSquare_vertex, show uncurry e = s from uncurry_curry s, hz]
  have hc := (isCartesianEdge_arrowTarget_iff_isPullbackSquare e).2 (by rwa [uncurry_curry])
  have hPres := isLimitDiagram_pullbackAlong_of_smallDensityCones j hJ hColC F hF hC hD f ?_ e rfl hc
  · rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare, uncurry_curry, Category.assoc] at hPres
    exact hPres
  intro b hb hCart hOther
  let b' := arrowTranspose b
  let f' := b' ≫ arrowEndpoint C 1
  have hf' (i : Fin 2) :
      SSet.yonedaEquiv (edgeEndpointPoint f' i) =
        (uncurry b).app (op ⦋0⦌) (squareShapeVertex i 1) := by
    rw [pullbackSquare_vertex b' 1 i, pullbackSquare_vertex_transpose]
  have hz' : SSet.yonedaEquiv (edgeEndpointPoint f' 1) = z := by
    rw [hf', ← pullbackSquare_vertex b 1 1, hb, hf]
  have hOther' : SSet.yonedaEquiv (edgeEndpointPoint f' 0) ∈
      Set.range (j.app (op ⦋0⦌)) := by
    rwa [hf', ← pullbackOtherLegSource_eq b]
  have hc' : IsCartesianEdge (arrowEndpoint C 1) b' :=
    (isCartesianEdge_arrowTarget_iff_isLimitDiagram b').2
      ((isLimitDiagram_arrowCoherentSquare_transpose b).2
        ((isCartesianEdge_arrowTarget_iff_isLimitDiagram b).1 hCart))
  apply (pullbackImage_transpose F b).1
  refine isLimitDiagram_pullbackAlong_of_smallDensityCones j hJ hColC F hF hC hD f' ?_ b' rfl hc'
  intro a ha hCartA hOtherA
  have hApex : (uncurry a).app (op ⦋0⦌) (squareShapeVertex 1 1) = z := by
    rw [← pullbackSquare_vertex a 1 1, ha, hz']
  have hLeft : (uncurry a).app (op ⦋0⦌) (squareShapeVertex 0 1) ∈
      Set.range (j.app (op ⦋0⦌)) :=
    pullbackOtherLegSource_eq a ▸ hOtherA
  have hRight : (uncurry a).app (op ⦋0⦌) (squareShapeVertex 1 0) ∈
      Set.range (j.app (op ⦋0⦌)) := by
    rwa [← pullbackSquare_vertex a 1 0, ha]
  have hImage := hRep _ ((isCartesianEdge_arrowTarget_iff_isPullbackSquare a).1 hCartA)
    hApex hLeft hRight
  rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare, Category.assoc]
  exact hImage

set_option backward.isDefEq.respectTransparency false in
/-- To be left exact at a presheaf, it suffices to preserve the supplied
pullbacks there in which both legs into the presheaf have representable
domains. The condition uses the original Yoneda map on both legs. -/
theorem isLeftExactAt_of_printedYoneda {A : SSet.{u}} {D : SSet.{u+1}} [D.Quasicategory]
    (F : printedPresheaves A ⟶ D) (hF : PresheafAmbient.PreservesSmallColimits.{u,u+1} F)
    (hC : HasSmallUniversalColimits.{u+1,u} (printedPresheaves A))
    (hD : HasSmallUniversalColimits.{u+1,u} D)
    (z : (printedPresheaves A) _⦋0⦌)
    (hRep : ∀ s : (Δ[1] : SSet.{u+1}) ⊗ Δ[1] ⟶ printedPresheaves A,
      IsPullbackSquare s → s.app (op ⦋0⦌) (squareShapeVertex 1 1) = z →
      s.app (op ⦋0⦌) (squareShapeVertex 0 1) ∈ Set.range ((printedYonedaEmbedding A).app (op ⦋0⦌)) →
      s.app (op ⦋0⦌) (squareShapeVertex 1 0) ∈ Set.range ((printedYonedaEmbedding A).app (op ⦋0⦌)) →
      IsPullbackSquare (s ≫ F)) : IsLeftExactAt F z :=
  isLeftExactAt_of_smallDensityCones (printedYonedaEmbedding A)
    (hasSmallDensityCones_printedYoneda A) (fun d ↦ exists_colimitDiagram_functorSpaces d)
    F hF hC hD z hRep

/-- The final-object cone on the original empty diagram remains limiting at
the representable object and at its image under the supplied functor. -/
theorem isLimitDiagram_printedYoneda_final_cone {A : SSet.{u}} [A.Quasicategory]
    {D : SSet.{u+1}} (F : printedPresheaves A ⟶ D)
    (hF : IsLeftExact (printedYonedaEmbedding A ≫ F))
    (q : simplicialLeftCone (⊥_ SSet.{u+1}) ⟶ (SSet.uliftFunctor.{u+1,u}).obj A)
    (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ printedYonedaEmbedding A) ∧
      IsLimitDiagram (q ≫ printedYonedaEmbedding A ≫ F) :=
  ⟨isLimitDiagram_printedYoneda_of_lifted q hq, hF.isLimitDiagram_postcomp inferInstance hq⟩

end HigherToposTheory

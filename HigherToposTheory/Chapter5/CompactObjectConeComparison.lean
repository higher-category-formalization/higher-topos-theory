module

public import HigherToposTheory.Chapter5.AdjointCompactObjects

/-!
# The native geometric test for compact objects

The printed covariant Yoneda test and the total-space test for the point
undercategory use the same original filtered colimit cone. The space-valued
test of the reviewed HTT 5.3.4.15 proof was formed by evaluating
`printedCovariantYonedaRestriction` at the vertex named by a point map.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- The comparison map of the left fibration over the supplied cone,
restricted along the original inclusion of the indexing diagram. -/
abbrev undercategoryConeComparison {A K C : SSet.{u}} (p : A ⟶ C)
    (c : simplicialRightCone K ⟶ C) :=
  pullback.fst (pullback.snd (simplicialUndercategoryProjection p) c)
    (simplicialRightConeDiagram.app K)

/-- The two space-valued tests agree on the nose on the original lifted cone. -/
theorem compactTestCone_eq_printedCorepresentable {K C : SSet.{u}}
    (x : (Δ[0] : SSet.{u}) ⟶ C) (c : simplicialRightCone K ⟶ C) :
    compactTestCone (SSet.yonedaEquiv x) c =
      ((uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map c) ≫
        printedCovariantYonedaRestriction (SSet.yonedaEquiv x) :=
  (Category.assoc _ _ _).symm

/-- The geometric comparison uses the original point map and the original cocone. -/
theorem isColimitDiagram_compactTestCone_iff_of_pointMap {K C : SSet.{u}} [C.Quasicategory]
    (x : (Δ[0] : SSet.{u}) ⟶ C) (c : simplicialRightCone K ⟶ C) :
    IsColimitDiagram (compactTestCone (SSet.yonedaEquiv x) c) ↔
      simplicialGeometricWeakEquivalences (undercategoryConeComparison x c) := by
  have hx : SSet.const (SSet.yonedaEquiv x) = x :=
    (SSet.yonedaEquiv_symm_zero _).symm.trans (SSet.yonedaEquiv.symm_apply_apply x)
  have h := isColimitDiagram_compactTestCone_iff (SSet.yonedaEquiv x) c
  change IsColimitDiagram (compactTestCone (SSet.yonedaEquiv x) c) ↔
    simplicialGeometricWeakEquivalences
      (undercategoryConeComparison (SSet.const (SSet.yonedaEquiv x)) c) at h
  rwa [hx] at h

/-- Compactness of a point amounts to the geometric comparison on every
small filtered colimit cone, with existence in the specified shape universe. -/
theorem isKappaCompactObject_iff_undercategoryConeComparison
    {C : SSet.{u}} {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u,v,w} C κ)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    IsKappaCompactObject.{u,v,w} κ (SSet.yonedaEquiv x) ↔
      ∀ {K : SSet.{u}} [FunctorToTypes.Small.{w} K], IsKappaFiltered K κ →
        ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c →
          simplicialGeometricWeakEquivalences (undercategoryConeComparison x c) := by
  let : C.Quasicategory := hC.quasicategory
  constructor
  · intro h K _ hK c hc
    exact (isColimitDiagram_compactTestCone_iff_of_pointMap x c).1 (h.2 hK c hc)
  · intro h
    refine ⟨hC, ?_⟩
    intro K _ hK c hc
    exact (isColimitDiagram_compactTestCone_iff_of_pointMap x c).2 (h hK c hc)

end
end HigherToposTheory

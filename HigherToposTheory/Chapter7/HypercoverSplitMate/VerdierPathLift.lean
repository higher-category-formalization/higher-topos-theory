module

public import HigherToposTheory.Chapter5.HomotopyGroupsUniverseLift
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
public import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-! Compatibility of the two path evaluations with the Book universe lift. -/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (uliftStdIso)
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The Book function-space comparison with the canonical larger interval. -/
def liftVerdierPathComplex (Y : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj ((ihom (Δ[1] : SSet.{u})).obj Y) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj ((SSet.uliftFunctor.{u + 1, u}).obj Y) :=
  simplicialULiftExpComparison _ _ ≫ (pre (uliftStdIso.{u, u + 1} ⦋1⦌).inv).app _

set_option maxHeartbeats 600000 in
/-- Endpoint evaluation in the lifted path complex is the lift of the
original evaluation. -/
theorem liftVerdierPathComplex_eval (Y : SSet.{u}) (i : Fin 2) :
    liftVerdierPathComplex Y ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i)
      ((SSet.uliftFunctor.{u + 1, u}).obj Y) =
        (SSet.uliftFunctor.{u + 1, u}).map (evalAtVertex (stdSimplex.obj₀Equiv.symm i) Y) := by
  rw [liftVerdierPathComplex, Category.assoc, pre_app_comp_evalAtVertex]
  let p : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
  change simplicialULiftExpComparison _ _ ≫ evalAtVertex (ULift.up p)
    ((SSet.uliftFunctor.{u + 1, u}).obj Y) = _
  rw [comp_evalAtVertex, simplicialULiftExpComparison, uncurry_curry]
  have hv : evalAtVertex p Y =
      lift (SSet.const p) (𝟙 ((ihom (Δ[1] : SSet.{u})).obj Y)) ≫ ((ihom.ev Δ[1]).app Y) := by
    simpa only [Category.id_comp, uncurry_id_eq_ev] using
      (comp_evalAtVertex p (𝟙 ((ihom (Δ[1] : SSet.{u})).obj Y)))
  change _ = (SSet.uliftFunctor.{u + 1, u}).map (evalAtVertex p Y)
  rw [hv, Functor.map_comp, ← Category.assoc]
  apply congrArg (· ≫ (SSet.uliftFunctor.{u + 1, u}).map ((ihom.ev Δ[1]).app Y))
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  change (Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) _ _).app n
    ⟨ULift.up ((SSet.const p).app n a.down), a⟩ = ULift.up ((SSet.const p).app n a.down, a.down)
  exact liftedProduct_apply _ _

/-- The chart lifts the very path supplied to the strict interval cotensor. -/
theorem liftVerdierPathComplex_vertex {Y : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ Y) :
    (liftVerdierPathComplex Y).app (op ⦋0⦌) (ULift.up (functionSpaceVertexEquiv _ _ f)) =
      functionSpaceVertexEquiv _ _ ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map f) := by
  rw [liftVerdierPathComplex, NatTrans.comp_app, types_comp_apply,
    simplicialULiftExpComparison_vertex, functionSpaceVertexEquiv_pre]

/-- The interval comparison sends the cotensor point of the actual edge to
the cotensor point of its lifted edge. -/
theorem liftVerdierPathComplex_edge {Y : SSet.{u}} {x y : Y _⦋0⦌} (e : Edge x y) :
    (liftVerdierPathComplex Y).app (op ⦋0⦌) (ULift.up
      (SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        SSet.yonedaEquiv.symm e.edge)))) =
      SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
        SSet.yonedaEquiv.symm (edgeULiftUp.{u + 1} e).edge)) := by
  rw [← functionSpaceVertexEquiv_curry_fst, ← functionSpaceVertexEquiv_curry_fst,
    liftVerdierPathComplex_vertex]
  congr 1

end

end HigherToposTheory.HoyoisEquivalenceRecognition

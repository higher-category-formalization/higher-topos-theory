module

import HigherToposTheory.Chapter2.HausdorffGeometricRealization

/-!
# The Hausdorff realization of the interval and a real-valued singular edge
-/

open CategoryTheory Opposite Convexity HigherToposTheory
open scoped Simplicial Topology

namespace HigherToposTheoryExamples.HausdorffGeometricRealization

noncomputable section

private abbrev firstCoface : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (0 : Fin 2)

-- The coface omitting vertex zero takes the point to vertex one of the actual interval.
example :
    (cghSimplexForgetIso.hom.app ⦋1⦌
      (cghForgetToTop.map (cghSimplex.map firstCoface)
        (cghSimplexForgetIso.inv.app ⦋0⦌ (ULift.up (StdSimplex.single (0 : Fin 1)))))).down =
      StdSimplex.single (1 : Fin 2) := by
  change ⦋1⦌.toTopHomeo
    (SSet.toTop.map (SSet.stdSimplex.map firstCoface)
      (⦋0⦌.toTopHomeo.symm (StdSimplex.single (0 : Fin 1)))) = _
  rw [SimplexCategory.toTopHomeo_naturality_apply, Homeomorph.apply_symm_apply,
    StdSimplex.map_single]
  rfl

private def line : CompactlyGeneratedHausdorff.{0} :=
  ⟨⟨CompactlyGenerated.of ℝ, isWeakHausdorff_of_t2 ℝ⟩, inferInstanceAs (T2Space ℝ)⟩

private def lastCoordinate : SimplexCategory.toTop.obj ⦋1⦌ ⟶ cghForgetToTop.obj line :=
  TopCat.ofHom ⟨fun x ↦ x.down.weights 1,
    (StdSimplex.continuous_weights_apply ℝ (1 : Fin 2)).comp continuous_uliftDown⟩

private def singularEdge : (cghSingular.obj line).obj (op ⦋1⦌) :=
  ULift.up (cghForgetToTopFullyFaithful.preimage
    (cghSimplexForgetIso.hom.app ⦋1⦌ ≫ lastCoordinate))

-- The singular edge in the real line is the barycentric coordinate, with distinct endpoints.
example :
    let f : SimplexCategory.toTop.obj ⦋1⦌ ⟶ cghForgetToTop.obj line :=
      (((cghSingularIso.hom.app line).app (op ⦋1⦌)) singularEdge).down
    f (ULift.up (StdSimplex.single (0 : Fin 2))) = (0 : ℝ) ∧
      f (ULift.up (StdSimplex.single (1 : Fin 2))) = (1 : ℝ) := by
  have h : (((cghSingularIso.hom.app line).app (op ⦋1⦌)) singularEdge).down =
      lastCoordinate := by
    rw [cghSingularIso_hom_app_app_down]
    change cghSimplexForgetIso.inv.app ⦋1⦌ ≫ cghForgetToTop.map
      (cghForgetToTopFullyFaithful.preimage (cghSimplexForgetIso.hom.app ⦋1⦌ ≫ lastCoordinate)) = _
    rw [cghForgetToTopFullyFaithful.map_preimage]
    exact (cghSimplexForgetIso.app ⦋1⦌).inv_hom_id_assoc lastCoordinate
  dsimp only
  rw [h]
  change (StdSimplex.single (R := ℝ) (0 : Fin 2)).weights 1 = 0 ∧
    (StdSimplex.single (R := ℝ) (1 : Fin 2)).weights 1 = 1
  simp

end

end HigherToposTheoryExamples.HausdorffGeometricRealization

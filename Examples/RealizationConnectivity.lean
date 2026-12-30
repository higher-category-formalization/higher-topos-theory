module

import HigherToposTheory.Chapter6.RealizationConnectivityModel
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter1.GeometricKanComparison
import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

open CategoryTheory Opposite SSet MonoidalCategory MorphismProperty HigherToposTheory
open HigherToposTheory.BisimplicialDiagonal
open scoped Simplicial

namespace HigherToposTheory.RealizationConnectivity

noncomputable section

private abbrev intervalBoundary : SSet.{0} := ∂Δ[1]
private abbrev boundaryRows : Diagram.{0} :=
  intervalBoundary ⋙ Functor.const SimplexCategoryᵒᵖ
private abbrev intervalRows : Diagram.{0} :=
  (Δ[1] : SSet.{0}) ⋙ Functor.const SimplexCategoryᵒᵖ

private abbrev boundaryRowsMap : boundaryRows ⟶ intervalRows :=
  Functor.whiskerRight (boundary.{0} 1).ι (Functor.const SimplexCategoryᵒᵖ)

private abbrev intervalEdge : (diagonal.obj intervalRows) _⦋1⦌ :=
  stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

/-- The actual boundary comparison in zero outer degree is invertible. -/
theorem boundaryRowsMap_zero_isIso : IsIso (boundaryRowsMap.app (op ⦋0⦌)) := by
  let g : (intervalBoundary.obj (op ⦋0⦌)) ⟶ ((Δ[1] : SSet.{0}).obj (op ⦋0⦌)) :=
    (boundary.{0} 1).ι.app (op ⦋0⦌)
  have hg : IsIso g := by
    apply (isIso_iff_bijective g).2
    exact ⟨Subtype.val_injective, fun v ↦ ⟨⟨v, by rw [boundary_obj_eq_univ 0 1 (by decide)]; trivial⟩, rfl⟩⟩
  change IsIso ((Functor.const SimplexCategoryᵒᵖ).map g)
  infer_instance

/-- The two nonidentity outer faces of the new interval edge remain distinct
after applying the original diagonal operators. -/
theorem boundaryRows_new_edge_has_distinct_faces :
    (diagonal.obj intervalRows).δ (0 : Fin 2) intervalEdge ≠
      (diagonal.obj intervalRows).δ (1 : Fin 2) intervalEdge := by
  intro h
  change (Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
    (Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) at h
  rw [stdSimplex.map_objEquiv_symm, stdSimplex.map_objEquiv_symm, Category.comp_id, Category.comp_id] at h
  exact (by decide : (SimplexCategory.δ (0 : Fin 2)) ≠ SimplexCategory.δ 1)
    (stdSimplex.objEquiv.symm.injective h)

/-- The new edge does not come from the source of the actual comparison. -/
theorem boundaryRows_new_edge_not_in_image :
    intervalEdge ∉ Set.range ((diagonal.map boundaryRowsMap).app (op ⦋1⦌)) := by
  rintro ⟨a, ha⟩
  have hv : (a.val : (Δ[1] : SSet.{0}) _⦋1⦌) ∈ (boundary.{0} 1).obj (op ⦋1⦌) := a.property
  change a.val = intervalEdge at ha
  rw [ha] at hv
  exact stdSimplex.notMem_boundary.{0} 1 hv

open CartesianMonoidalCategory (fst snd lift)

local instance : simplicialGeometricWeakEquivalences.{0}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

local instance : simplicialGeometricWeakEquivalences.{0}.ContainsIdentities := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private abbrev movingProduct : Diagram.{0} :=
  intervalRows ⋙ (curriedTensor SSet.{0}).flip.obj Δ[1]

private def movingProjection : movingProduct ⟶ intervalRows where
  app d := fst (intervalRows.obj d) Δ[1]
  naturality {_ _} a := by
    change (intervalRows.map a ▷ (Δ[1] : SSet.{0})) ≫ fst _ _ = fst _ _ ≫ intervalRows.map a
    exact CartesianMonoidalCategory.whiskerRight_fst _ _

private theorem endpointProjection_weak (X : SSet.{0}) :
    simplicialGeometricWeakEquivalences (fst X Δ[1]) := by
  have h₀ : IsIso (fst X (Δ[0] : SSet.{0})) := by
    refine ⟨⟨lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X), ?_, ?_⟩⟩
    · apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact CartesianMonoidalCategory.lift_fst _ _
  let j := X ◁ stdSimplex.δ.{0} (1 : Fin 2)
  have hj : simplicialGeometricWeakEquivalences j :=
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).1
      (LeanFormalizations.CompleteSegalSpaces.anodyneExtensions_initialVertexStdSimplexOne.whiskerLeft X)).2
  apply simplicialGeometricWeakEquivalences.of_precomp j _ hj
  change simplicialGeometricWeakEquivalences
    ((X ◁ stdSimplex.δ.{0} (1 : Fin 2)) ≫ fst X Δ[1])
  rw [CartesianMonoidalCategory.whiskerLeft_fst]
  exact simplicialGeometricWeakEquivalences.of_isIso _

/-- A moving transformation with a genuine weak equivalence in its zero row.
The inner interval projection identifies two distinct zero simplices. -/
theorem movingProjection_zero_weak_nonIso :
    simplicialGeometricWeakEquivalences (movingProjection.app (op ⦋0⦌)) ∧
      ¬ IsIso (movingProjection.app (op ⦋0⦌)) := by
  refine ⟨endpointProjection_weak _, ?_⟩
  intro h
  let : IsIso (movingProjection.app (op ⦋0⦌)) := h
  let k := (movingProjection.app (op ⦋0⦌)).app (op ⦋0⦌)
  have hk : Function.Injective k := ((isIso_iff_bijective k).1 inferInstance).injective
  let a := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
  let b := stdSimplex.obj₀Equiv.symm (1 : Fin 2)
  have e : (a, a) = (a, b) := hk rfl
  exact (by decide : (0 : Fin 2) ≠ 1)
    (stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.snd e))

end

end HigherToposTheory.RealizationConnectivity

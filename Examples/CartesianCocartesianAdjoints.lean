module

import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import LeanFormalizations.Quasicategories.CocartesianComposition
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import all HigherToposTheory.Chapter5.QuasicategoryAdjunction
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
Witnesses for HTT Corollary 5.2.2.5.

* The map from a quasicategory `C` to the point is both a Cartesian and a coCartesian
  fibration. For every edge of the point, the corollary makes the base change an adjunction
  between the two strict fibers.
* The inclusion `{0} ⊆ Δ¹` is a Cartesian fibration that is not a coCartesian fibration. The
  corollary then yields an edge of `Δ¹` whose correspondence is not an adjunction. The edge
  functor there goes from the empty fiber over `1` to the point and has no left adjoint,
  as checked below at the nondegenerate edge.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open HigherToposTheory
open scoped Simplicial

universe u

noncomputable section

namespace CartesianCocartesianAdjointsExamples

/-! ### A Cartesian and coCartesian fibration -/

example (C : SSet.{u}) [C.Quasicategory] (f : (Δ[1] : SSet.{u}) ⟶ Δ[0]) :
    ∃ M : QuasicategoryAdjunction _ _, M.toIntervalCorrespondence =
      IntervalCorrespondence.ofEdge (stdSimplex.isTerminalObj₀.from C) f :=
  (IsCartesianFibration.isCocartesianFibration_iff_forall_exists_quasicategoryAdjunction
    (MarkedSSet.isCartesianFibration_toPoint C)).1 ((isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _
        stdSimplex.isTerminalObj₀)) f

/-! ### The inclusion of the initial vertex -/

private abbrev vertexZero : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)

private theorem δ_zero_ne_δ_one :
    (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≠ stdSimplex.δ 1 := by
  intro h
  rw [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const] at h
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
  exact absurd (stdSimplex.obj₀Equiv.symm.injective h') (by decide)

/-- Each edge of `Δ¹` ending at `0` is degenerate, so its degenerate lift is Cartesian. -/
private theorem isCartesianFibration_vertexZero : IsCartesianFibration vertexZero.{u} := by
  have : InnerFibration vertexZero.{u} :=
    (innerFibration_iff_quasicategory_of_iso_nerve.{u, u} (stdSimplex.isoNerve 1) _).2
      inferInstance
  refine ⟨this, fun f y hy ↦
    ⟨SSet.const (SSet.yonedaEquiv y), ?_, ?_, isPCartesianEdge_const _ _⟩⟩
  · rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  · rw [stdSimplex.isTerminalObj₀.hom_ext y (𝟙 _), Category.id_comp] at hy
    rcases IntervalCorrespondence.intervalEdge_eq_id_or_const f with rfl | ⟨i, rfl⟩
    · rw [Category.comp_id] at hy
      exact absurd hy.symm δ_zero_ne_δ_one
    · rw [SSet.comp_const] at hy
      rw [hy, SSet.comp_const]

/-- No edge of the point lies over the edge `0 ⟶ 1`. -/
private theorem not_isCocartesianFibration_vertexZero :
    ¬ IsCocartesianFibration vertexZero.{u} := by
  rw [isCocartesianFibration_iff_exists_isCocartesianEdge]
  rintro ⟨-, h⟩
  obtain ⟨e, -, he, -⟩ := h (𝟙 _) (𝟙 _) (by rw [Category.id_comp, Category.comp_id])
  have h₀ : stdSimplex.δ (0 : Fin 2) ≫ e = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  apply δ_zero_ne_δ_one.{u}
  calc stdSimplex.δ (0 : Fin 2) = stdSimplex.δ 0 ≫ e ≫ vertexZero := by
        rw [he, Category.comp_id]
    _ = stdSimplex.δ 1 := by rw [← Category.assoc, h₀, Category.id_comp]

/-- The printed-proof form of condition (2) fails for the Cartesian fibration `{0} ⊆ Δ¹`: some
edge correspondence underlies no adjunction. -/
example : ∃ f : (Δ[1] : SSet.{u}) ⟶ Δ[1],
    ¬ ∃ M : QuasicategoryAdjunction _ _,
      M.toIntervalCorrespondence = IntervalCorrespondence.ofEdge vertexZero f :=
  not_forall.1 fun h ↦ not_isCocartesianFibration_vertexZero
    ((IsCartesianFibration.isCocartesianFibration_iff_forall_exists_quasicategoryAdjunction
      isCartesianFibration_vertexZero).2 h)

/-! ### The literal conclusion for associated edge functors -/

private abbrev I : SSet.{0} := Δ[1]
private abbrev forward : I ⟶ I := 𝟙 I
private abbrev productProjection : I ⊗ I ⟶ I := snd _ _
private abbrev toPoint : I ⟶ (Δ[0] : SSet.{0}) := stdSimplex.isTerminalObj₀.from _

-- Both factors and the base have a nondegenerate edge. The identity edge of
-- the base has an actual associated right functor with a left adjoint.
example : ∃ g, (IntervalCorrespondence.ofEdge productProjection forward).IsAssociatedRight g ∧
    ∃ f, IsQuasicategoryLeftAdjoint f g := by
  have pb : IsPullback (fst I I) productProjection toPoint toPoint :=
    IsPullback.of_is_product' (tensorProductIsBinaryProduct I I) stdSimplex.isTerminalObj₀
  have hc : IsCocartesianFibration productProjection := (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback pb
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _ stdSimplex.isTerminalObj₀))
  have hp := isCartesianFibration_of_isPullback pb (MarkedSSet.isCartesianFibration_toPoint I)
  exact (hp.isCocartesianFibration_iff_forall_exists_associatedRight_hasLeftAdjoint.1 hc) forward

-- On the original nondegenerate edge of the base, the pullback of the
-- inclusion of vertex zero has an associated right functor but no left adjoint.
example : ∃ g, (IntervalCorrespondence.ofEdge vertexZero.{0} forward).IsAssociatedRight g ∧
    ¬ ∃ f, IsQuasicategoryLeftAdjoint f g := by
  let M := IntervalCorrespondence.ofEdge vertexZero.{0} forward
  have hp := isCartesianFibration_vertexZero.{0}
  let : InnerFibration vertexZero.{0} := hp.innerFibration
  let : (pullback vertexZero.{0} (SSet.const (forward.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ I)).Quasicategory :=
    inferInstance
  let : (pullback vertexZero.{0} (SSet.const (forward.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ I)).Quasicategory :=
    inferInstance
  let : IsIso M.source := inferInstanceAs (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso vertexZero forward 0).inv)
  have hM := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback vertexZero forward) hp
  obtain ⟨g, hg⟩ := M.exists_isAssociatedRight hM
  refine ⟨g, hg, fun ha ↦ ?_⟩
  have hc := (M.isCocartesianFibration_iff_exists_leftAdjoint hM hg).2 ha
  have h : inv (pullback.fst vertexZero forward) ≫ pullback.snd vertexZero forward = vertexZero.{0} := by
    rw [← Category.comp_id (pullback.snd vertexZero forward), ← pullback.condition,
      IsIso.inv_hom_id_assoc]
  apply not_isCocartesianFibration_vertexZero.{0}
  apply (isCocartesianFibration_iff_shared _).2
  rw [← h]
  exact LeanFormalizations.Quasicategories.cocartesianFibrations_comp _ _
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isIso _)
    ((isCocartesianFibration_iff_shared _).1 hc)

end CartesianCocartesianAdjointsExamples

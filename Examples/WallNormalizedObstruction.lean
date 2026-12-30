module

import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.WallCoverHomotopyEquivalence
import HigherToposTheory.Chapter5.WallNormalizedObstruction
import LeanFormalizations.Quasicategories.BasedKanMappingLoops
import LeanFormalizations.Quasicategories.CodiscreteNerveProjection
import Mathlib.Data.ZMod.Defs

/-!
The nerve of the codiscrete groupoid on two objects admits a finite point model.
The point inclusion misses the other vertex. For the two-sheeted cover, the
normalized chains of the point model compute the class at cutoffs 1 and 2.
The edge joining the two vertices gives a second finite model and witnesses vanishing.
Projection from the square of the Boolean nerve gives a nonconstant weak equivalence
between compact Kan complexes along which the same classifier pulls back.
-/

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Opposite
open LeanFormalizations.Quasicategories
open scoped MonoidalCategory Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.WallNormalizedObstruction

private abbrev X : SSet := nerve (Codiscrete Bool)

private def vertex (b : Bool) : X _⦋0⦌ := Codiscrete.equivFun.symm (fun _ ↦ b)

private def j : (Δ[0] : SSet) ⟶ X := SSet.const (vertex false)

private abbrev G := Multiplicative (ZMod 2)

private def α : X ⟶ BG G := SSet.const (ComposableArrows.mk₀ (SingleObj.star G))

private def target : KanCat :=
  ⟨X, (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _
      (SSet.rlp_terminal_from_nerveCodiscrete Bool)))⟩

private theorem weakEquivalence_j : simplicialGeometricWeakEquivalences j := by
  let : X.KanComplex := target.property
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse
    (homotopyInverse_of_terminal_point (vertex false)
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (SSet.rlp_terminal_from_nerveCodiscrete Bool)))

private theorem compact_target : IsCompactObject.{1, 0} (spaces.ofKan target) :=
  isCompactObject_spaces_of_finite target j weakEquivalence_j

private def intervalMap : (Δ[1] : SSet) ⟶ X :=
  SSet.yonedaEquiv.symm (Codiscrete.equivFun.symm ![false, true])

private theorem weakEquivalence_intervalMap : simplicialGeometricWeakEquivalences intervalMap := by
  let i : (Δ[0] : SSet) ⟶ Δ[1] := SSet.stdSimplex.δ 1
  have hi : IsWeakHomotopyEquivalence (SSet.toTop.map i).hom :=
    simplicialGeometricWeakEquivalences_stdSimplex i
  have hcomp : i ≫ intervalMap = j := by
    rw [show i = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) from
      SSet.stdSimplex.δ_one_eq_const, SSet.const_comp]
    rfl
  change IsWeakHomotopyEquivalence (SSet.toTop.map intervalMap).hom
  apply (hi.comp_right_iff (SSet.toTop.map intervalMap).hom).1
  rw [← TopCat.hom_comp, ← Functor.map_comp, hcomp]
  exact weakEquivalence_j

example : vertex true ∉ Set.range (j.app (op ⦋0⦌)) ∧
    wallEulerChar (coverNormalizedChainComplex (j ≫ α)) 1 =
      normalizedCoverWallObstruction target compact_target α ∧
    wallEulerChar (coverNormalizedChainComplex (j ≫ α)) 2 =
      normalizedCoverWallObstruction target compact_target α := by
  let : X.KanComplex := target.property
  have hmap : QuasiIso (coverNormalizedChainComplexMap j α) :=
    quasiIso_coverNormalizedChainComplexMap_of_geometric weakEquivalence_j α
  have hbound := coverNormalizedChainComplex_subsingleton_of_hasDimensionLT (j ≫ α) 1
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    have h : vertex false = vertex true := by simpa [j, SSet.const] using hx
    have he := congrArg (fun v ↦ Codiscrete.equivFun v 0) h
    simp [vertex] at he
  · exact wallEulerChar_eq_normalizedCoverWallObstruction target compact_target α 1 hbound
      (coverNormalizedChainComplexMap j α) hmap
  · exact wallEulerChar_eq_normalizedCoverWallObstruction target compact_target α 2
      (fun n hn ↦ hbound n ((by decide : 1 ≤ 2).trans hn)) (coverNormalizedChainComplexMap j α) hmap

example : intervalMap.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = vertex false ∧
    intervalMap.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = vertex true ∧
    intervalMap.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) ≠
      intervalMap.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) ∧
    normalizedCoverWallObstruction target compact_target α = 0 := by
  refine ⟨rfl, rfl, ?_, normalizedCoverWallObstruction_eq_zero_of_finite_weakEquivalence
    target compact_target α intervalMap weakEquivalence_intervalMap⟩
  intro h
  have he := congrArg (fun v ↦ Codiscrete.equivFun v 0) h
  exact Bool.false_ne_true he

private def project : X ⊗ X ⟶ X := fst X X

private theorem project_trivial : SSet.modelCategoryQuillen.I.rlp project :=
  SSet.trivialKanFibration_fst_nerveCodiscrete X Bool

private theorem weakEquivalence_project : simplicialGeometricWeakEquivalences project :=
  simplicialGeometricWeakEquivalences_of_trivialKanFibrations project_trivial

private def source : KanCat := by
  let : X.KanComplex := target.property
  let : Fibration project := (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ (by
      rw [SSet.rlp_monomorphisms]
      exact project_trivial))
  exact ⟨X ⊗ X, isFibrant_of_fibration project⟩

private theorem compact_source : IsCompactObject.{1, 0} (spaces.ofKan source) := by
  let i : (Δ[0] : SSet) ⟶ X ⊗ X := SSet.const (vertex false, vertex false)
  apply isCompactObject_spaces_of_finite source i
  change IsWeakHomotopyEquivalence (SSet.toTop.map i).hom
  have hreal : IsWeakHomotopyEquivalence (SSet.toTop.map project).hom := weakEquivalence_project
  apply (hreal.comp_left_iff (SSet.toTop.map i).hom).1
  rw [← TopCat.hom_comp, ← Functor.map_comp]
  exact weakEquivalence_j

example : project.app (op ⦋0⦌) (vertex false, vertex false) = vertex false ∧
    project.app (op ⦋0⦌) (vertex true, vertex false) = vertex true ∧
    vertex false ≠ vertex true ∧ ¬ IsIso project ∧
    normalizedCoverWallObstruction source compact_source (project ≫ α) =
      normalizedCoverWallObstruction target compact_target α := by
  have hne : vertex false ≠ vertex true := by
    intro h
    have he := congrArg (fun v ↦ Codiscrete.equivFun v 0) h
    simp [vertex] at he
  refine ⟨rfl, rfl, hne, ?_, normalizedCoverWallObstruction_eq_of_geometricWeakEquivalence
    source target compact_source compact_target project weakEquivalence_project α⟩
  intro h
  let : IsIso project := h
  have hIso : IsIso (project.app (op ⦋0⦌)) := NatIso.isIso_app_of_isIso project _
  have hinj := ((isIso_iff_bijective _).1 hIso).injective
  have hsame : project.app (op ⦋0⦌) (vertex false, vertex false) =
      project.app (op ⦋0⦌) (vertex false, vertex true) := rfl
  exact hne (congrArg Prod.snd (hinj hsame))

end HigherToposTheory.Examples.WallNormalizedObstruction

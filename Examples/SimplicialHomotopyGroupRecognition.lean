module

import HigherToposTheory.Foundations.SimplicialHomotopyGroupRecognition
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsEquivalences
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter1.HomotopyRightKanReplacement
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import LeanFormalizations.Quasicategories.CodiscreteNerveProjection
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.FinalObjects

/-! The mapping-path target can reach a vertex outside the image of the original map. -/

open CategoryTheory Limits MorphismProperty Opposite SSet HigherToposTheory HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHomotopyGroupRecognitionExamples

private abbrev E := nerve (Codiscrete Bool)
private abbrev f := HomotopyRightKanReplacement.endpoint false
private def v : E _⦋0⦌ := nerveEquiv.symm (Codiscrete.mk true)

private instance : Fibration (terminal.from E) := (SSet.modelCategoryQuillen.fibration_iff _).2
  fun _ _ i hi ↦ SSet.rlp_terminal_from_nerveCodiscrete Bool i
    (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi)

private theorem surjective_components : Function.Surjective (mapπ₀ f) := by
  intro c
  obtain ⟨y, rfl⟩ := π₀.mk_surjective c
  let x : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine ⟨π₀.mk x, ?_⟩
  rw [mapπ₀_mk]
  exact π₀.sound ((nerve.edgeMk (Codiscrete.iso (nerveEquiv (f.app _ x)) (nerveEquiv y)).hom).ofEq
    (nerveEquiv.symm_apply_apply _) (nerveEquiv.symm_apply_apply _))

example : (∀ x, f.app (op ⦋0⦌) x ≠ v) ∧
    ∃ l : (Δ[0] : SSet.{0}) ⟶ SimplicialMappingPath.obj f,
      l ≫ SimplicialMappingPath.target f = SSet.const v := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have h := congrArg (fun z : E _⦋0⦌ ↦ (nerveEquiv z).as) hx
    simp [v] at h
  · let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
    let : E.KanComplex := inferInstance
    have h := SimplicialMappingPath.boundaryZero_target_of_surjective_mapπ₀ f surjective_components
    have hi : Limits.IsInitial (∂Δ[0] : SSet.{0}) := by
      rw [boundary_zero]
      exact Subcomplex.isInitialBot
    let sq : CommSq (hi.to (SimplicialMappingPath.obj f)) (SSet.boundary 0).ι
        (SimplicialMappingPath.target f) (SSet.const v) := ⟨hi.hom_ext _ _⟩
    obtain ⟨l⟩ := (h.sq_hasLift sq).exists_lift
    exact ⟨l.l, l.fac_right⟩

example : ∃ l : (Δ[1] : SSet.{0}) ⟶ E,
    stdSimplex.δ 1 ≫ l = SSet.const (nerveEquiv.symm (Codiscrete.mk false)) ∧
    stdSimplex.δ 0 ≫ l = SSet.const v := by
  let p := terminal.from E
  let : Fibration p := inferInstanceAs (Fibration (terminal.from E))
  let : E.KanComplex := inferInstance
  let : (⊤_ SSet.{0}).KanComplex :=
    (isFibrant_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 inferInstance
  have hr : (monomorphisms SSet.{0}).rlp p := SSet.rlp_terminal_from_nerveCodiscrete Bool
  have hw := (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration p).1 hr
  have h₀ := bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory p
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map p).1 hw)
  have ht : trivialKanFibrations p := (trivialKanFibrations_eq_rlp_monomorphisms ▸ hr)
  have h := SimplicialHomotopyGroup.rlp_monomorphisms_of_bijective_homotopyGroups p h₀
    (fun _ _ ↦ SimplicialHomotopyGroup.map_bijective_of_trivialKanFibrations ht _ rfl)
  let x : E _⦋0⦌ := nerveEquiv.symm (Codiscrete.mk false)
  let a := boundaryOneOfVertices x v
  let sq : CommSq a (SSet.boundary 1).ι p (terminal.from _) := ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((h _ inferInstance).sq_hasLift sq).exists_lift
  have hl (i : Fin 2) : stdSimplex.δ i ≫ l.l = boundary.ι i ≫ a := by
    rw [← boundary.ι_ι, Category.assoc, l.fac_left]
  refine ⟨l.l, (hl 1).trans ?_, (hl 0).trans ?_⟩
  · simpa only [a, Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const,
      show (1 : Fin 2) ≠ 0 by decide,
      ite_false] using boundaryOneOfVertices_face (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm v) 1
  · simpa only [a, Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const,
      ite_eq_left (show (0 : Fin 2) = 0 from rfl), ite_true] using
        boundaryOneOfVertices_face (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm v) 0

example : simplicialGeometricWeakEquivalences f := by
  let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  let : E.KanComplex := inferInstance
  let : (⊤_ SSet.{0}).KanComplex :=
    (isFibrant_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 inferInstance
  apply simplicialGeometricWeakEquivalences_of_bijective_homotopyGroups f
  · refine ⟨fun c d _ ↦ ?_, surjective_components⟩
    obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    obtain ⟨y, rfl⟩ := π₀.mk_surjective d
    exact congrArg π₀.mk (stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))
  · intro x n
    let p := terminal.from E
    have hp : trivialKanFibrations p :=
      trivialKanFibrations_eq_rlp_monomorphisms.symm ▸ SSet.rlp_terminal_from_nerveCodiscrete Bool
    let e := stdSimplex.isTerminalObj₀.uniqueUpToIso (terminalIsTerminal (C := SSet.{0}))
    have he : f ≫ p = e.hom := terminalIsTerminal.hom_ext _ _
    have hfp : trivialKanFibrations (f ≫ p) := by
      rw [he]
      exact trivialKanFibrations.of_isIso _
    open SimplicialHomotopyGroup in
    have hc : map (n := n + 1) (x := x) (f ≫ p) _ rfl =
        map p _ rfl ∘ map f _ rfl := funext (map_comp _ _ rfl _ _ rfl)
    open SimplicialHomotopyGroup in
    exact ((map_bijective_of_trivialKanFibrations (n := n) hp _ rfl).of_comp_iff' _).1
      (hc ▸ map_bijective_of_trivialKanFibrations hfp _ rfl)

end SimplicialHomotopyGroupRecognitionExamples

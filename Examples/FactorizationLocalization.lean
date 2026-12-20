module

import HigherToposTheory.Chapter5.FactorizationLocalization
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence

/-!
In the product of two walking arrows, project to the second coordinate. The diagonal
factors first in the second coordinate, then in the first coordinate. Both factors are
nonconstant, and the diagonal is outside the right class.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev C := I ⊗ I
private instance : I.Quasicategory := by
  let e := stdSimplex.isoNerve.{0} 1
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  exact quasicategory_of_innerFibration e.hom

private abbrev p : C ⟶ I := snd I I

private abbrev vertex (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private theorem productPullback :
    IsPullback (fst I I) p (terminal.from I) (terminal.from I) :=
  IsPullback.of_isLimit_binaryFan_of_isTerminal
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct I I) terminalIsTerminal

private theorem projectionCocartesian : HigherToposTheory.IsCocartesianFibration p :=
  (isCocartesianFibration_iff_shared _).2
    (cocartesianFibrations_of_isPullback productPullback
      (cocartesianFibrations_of_isTerminal _ terminalIsTerminal))

private def h : I ⟶ C := lift (𝟙 I) (𝟙 I)
private def f : I ⟶ C := lift (SSet.const (vertex 0)) (𝟙 I)
private def g : I ⟶ C := lift (𝟙 I) (SSet.const (vertex 1))
private def σ : (Δ[2] : SSet.{0}) ⟶ C :=
  lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2))

private theorem faces :
    stdSimplex.δ (1 : Fin 3) ≫ σ = h ∧
      stdSimplex.δ (2 : Fin 3) ≫ σ = f ∧ stdSimplex.δ (0 : Fin 3) ≫ σ = g := by
  refine ⟨?_, ?_, ?_⟩ <;> apply CartesianMonoidalCategory.hom_ext <;>
    simp only [h, f, g, σ, Category.assoc, lift_fst, lift_snd] <;>
    apply SSet.yonedaEquiv.injective <;>
    apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl

private theorem f_cocartesian : HigherToposTheory.IsCocartesianEdge p f := by
  apply (isCocartesianEdge_iff_shared _ _).2
  apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback productPullback
  rw [f, lift_fst]
  let q : I ⟶ (⊤_ SSet.{0}) := terminal.from I
  let : InnerFibration q := (quasicategory_iff_innerFibration I).1 inferInstance
  let : Quasicategory (⊤_ SSet.{0}) :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  exact LeanFormalizations.Quasicategories.isCocartesianEdge_const q (vertex 0)

private theorem interval_not_equivalence : ¬ IsEquivalenceEdge (𝟙 I) := by
  intro hi
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hi
  have hm := stdSimplex.monotone_apply inv.inv.edge (show (0 : Fin 2) ≤ 1 by decide)
  have hs := congrArg (fun x : I _⦋0⦌ ↦ x (0 : Fin 1)) inv.inv.src_eq
  have ht := congrArg (fun x : I _⦋0⦌ ↦ x (0 : Fin 1)) inv.inv.tgt_eq
  change inv.inv.edge 0 = 1 at hs
  change inv.inv.edge 1 = 0 at ht
  change inv.inv.edge 0 ≤ inv.inv.edge 1 at hm
  rw [hs, ht] at hm
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hm

private abbrev SL : Set (I ⟶ C) := Set.ofPred (HigherToposTheory.IsCocartesianEdge p)

private abbrev SR : Set (I ⟶ C) := Set.ofPred fun e ↦ IsEquivalenceEdge (e ≫ p)

/-- The actual localization square from the diagonal to the horizontal arrow at height one.
The diagonal lies outside the right class. The source component projects to the
walking arrow in the base, and the target component is constant. -/
example : IsFactorizationSystem SL SR ∧
    IsReflectiveSubcategory (rightClassArrowObjects SR) ∧
    ¬ rightClassArrowObjects SR (HomotopyCategory.mk (arrowVertex h)) ∧
    ∃ α : I ⟶ (ihom I).obj C,
      edgeSource α = arrowVertex h ∧ edgeTarget α = arrowVertex g ∧
      rightClassArrowObjects SR (HomotopyCategory.mk (edgeTarget α)) ∧
      α ≫ arrowEndpoint C 0 = f ∧ HigherToposTheory.IsCocartesianEdge p (α ≫ arrowEndpoint C 0) ∧
      α ≫ arrowEndpoint C 0 ≫ p = 𝟙 I ∧ IsEquivalenceEdge (α ≫ arrowEndpoint C 1) ∧
      IsLocalizationMorphism (rightClassArrowObjects SR) α := by
  let : C.Quasicategory := quasicategory_tensorSquare I
  let F : IsFactorizationSystem SL SR := projectionCocartesian.factorizationSystem
  refine ⟨F, F.rightClassLocalization.1, ?_⟩
  have hg : g ∈ SR := by
    change IsEquivalenceEdge (g ≫ p)
    rw [g, lift_snd]
    exact isEquivalenceEdge_const _
  constructor
  · rw [rightClassArrowObjects_mk_arrowVertex]
    change ¬ IsEquivalenceEdge (h ≫ p)
    rw [h, lift_snd]
    exact interval_not_equivalence
  · obtain ⟨α, hs, ht, h₀, h₁⟩ := exists_factorizationSquare σ
    rw [faces.1] at hs h₁
    rw [faces.2.1] at h₀
    rw [faces.2.2] at ht
    have htarget : rightClassArrowObjects SR (HomotopyCategory.mk (edgeTarget α)) := by
      rw [ht, rightClassArrowObjects_mk_arrowVertex]
      exact hg
    have hsource : HigherToposTheory.IsCocartesianEdge p (α ≫ arrowEndpoint C 0) := by
      rw [h₀]
      exact f_cocartesian
    have hequiv : IsEquivalenceEdge (α ≫ arrowEndpoint C 1) := by
      rw [h₁]
      exact isEquivalenceEdge_const _
    refine ⟨α, hs, ht, htarget, h₀, hsource, ?_, hequiv,
      (F.rightClassLocalization.2 α).2 ⟨htarget, hsource, hequiv⟩⟩
    · rw [← Category.assoc, h₀, f, lift_snd]

end

end HigherToposTheory.Examples

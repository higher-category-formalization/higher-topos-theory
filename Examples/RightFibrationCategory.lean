module

import HigherToposTheory.Chapter2.RightFibrationCategory
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter3.LeftFibrationsOverRightCones

/-!
# Discriminating examples for `RFib(S)` (HTT Notation 2.2.3.8)

Over the walking arrow `S = Δ[1]`:
1. The initial-vertex inclusion `δ¹ : Δ[0] ⟶ Δ[1]` (classifying vertex `0`) is
   a right fibration and belongs to `RFib Δ[1]`, whereas the terminal-vertex
   inclusion `δ⁰ : Δ[0] ⟶ Δ[1]` (classifying vertex `1`) fails the right-horn
   lifting test on `Λ[1, 1] ⊆ Δ[1]` and does not belong to `RFib Δ[1]`.
   In the contravariant model structure on `Over Δ[1]`, `RFib.mem_overMk_iff_isFibrant`
   matches this exact separation with contravariant fibrancy.
2. Pulling back `initObj : RFib Δ[1]` along the two vertex inclusions via
   `RFib.pullback` produces a nonempty Kan fiber over `0` and an empty fiber
   over `1`, confirming non-trivial base change on genuinely varying fibers.
3. The simplicial mapping space `(initObj ⟶[SSet] twoSheets)` into the
   two-sheet product right fibration `Δ[1] ⊗ const Bool ⟶ Δ[1]` is a Kan complex
   with two distinct `0`-simplices, and `SimplicialNerve (RFib Δ[1])` is a
   quasicategory.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.RightFibrationCategory

noncomputable section

private abbrev I : SSet.{0} := Δ[1]

private abbrev initialVertex : (Δ[0] : SSet.{0}) ⟶ I :=
  stdSimplex.δ (1 : Fin 2)

private abbrev terminalVertex : (Δ[0] : SSet.{0}) ⟶ I :=
  stdSimplex.δ (0 : Fin 2)

private theorem not_isRightFibration_terminalVertex : ¬ IsRightFibration terminalVertex := by
  intro hp
  let top : (Λ[1, 1] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have htop : top ≫ terminalVertex = (horn 1 (1 : Fin 2)).ι ≫ 𝟙 I := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rw [Category.comp_id]
    change (top ≫ stdSimplex.δ (0 : Fin 2)).app d x = x.1
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    apply stdSimplex.objEquiv.injective
    ext i
    have hnot : (0 : Fin 2) ∉ Set.range (stdSimplex.asOrderHom x.1) := by
      intro hmem
      apply x.2
      ext j
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      fin_cases j
      · exact Or.inl hmem
      · exact Or.inr rfl
    have h1 : stdSimplex.asOrderHom x.1 i = 1 := by
      rcases Fin.eq_zero_or_eq_succ (stdSimplex.asOrderHom x.1 i) with h0 | ⟨k, hk⟩
      · exact (hnot ⟨i, h0⟩).elim
      · exact hk.trans (congrArg Fin.succ (Subsingleton.elim k 0))
    exact congrArg Fin.val h1.symm
  let sq : CommSq top (horn 1 (1 : Fin 2)).ι terminalVertex (𝟙 I) := ⟨htop⟩
  obtain ⟨L⟩ := (hp 0 1 (by decide) |>.sq_hasLift sq).exists_lift
  have h : L.l ≫ stdSimplex.δ (0 : Fin 2) = 𝟙 I := L.fac_right
  rw [stdSimplex.δ_zero_eq_const, SSet.comp_const] at h
  have hv := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
  have h10 : (1 : Fin 2) = 0 := congrArg (fun a : I _⦋0⦌ ↦ a 0) hv
  exact (by decide : (1 : Fin 2) ≠ 0) h10

private def initObj : RFib I :=
  RFib.ofRightFibrations initialVertex rightFibrations_initialEndpoint

private abbrev D : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool

private def twoSheets : RFib I :=
  RFib.ofRightFibrations (fst I D)
    (rightFibrations.of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct I D) terminalIsTerminal).flip
      ((rightFibrations_terminal_iff_kanComplex D).2 (kanComplex_const Bool)))

private def initToSheet (b : Bool) : initObj ⟶ twoSheets :=
  ObjectProperty.homMk
    (Over.homMk (lift initialVertex (SSet.const b))
      (CartesianMonoidalCategory.lift_fst _ _))

private theorem initToSheet_ne : initToSheet false ≠ initToSheet true := by
  intro h
  have hs := congrArg (fun u : initObj ⟶ twoSheets ↦ u.hom.left ≫ snd I D) h
  change lift initialVertex (SSet.const false) ≫ snd I D =
    lift initialVertex (SSet.const true) ≫ snd I D at hs
  rw [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd] at hs
  have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm 0)
  exact Bool.noConfusion hv

/-- Positive and negative membership witnesses in `RFib Δ[1]`, matching
contravariant fibrancy, non-trivial base change via `RFib.pullback`, a
non-subsingleton Kan mapping space, and quasicategory structure on
`SimplicialNerve (RFib Δ[1])`. -/
example :
    rightFibrationProperty I (Over.mk initialVertex) ∧
    ¬ rightFibrationProperty I (Over.mk terminalVertex) ∧
    (∃ M : ModelCategory (Over I), letI := M
      fibrations (Over I) = contravariantHFibrations I ∧
      IsFibrant (Over.mk initialVertex) ∧
      ¬ IsFibrant (Over.mk terminalVertex)) ∧
    Nonempty (((RFib.pullback initialVertex).obj initObj).obj.left _⦋0⦌) ∧
    IsEmpty (((RFib.pullback terminalVertex).obj initObj).obj.left _⦋0⦌) ∧
    (initObj ⟶[SSet.{0}] twoSheets).KanComplex ∧
    (∃ x y : (initObj ⟶[SSet.{0}] twoSheets) _⦋0⦌, x ≠ y) ∧
    (SimplicialNerve (RFib I)).Quasicategory := by
  refine ⟨rightFibrations_initialEndpoint, ?_, ?_, ?_, ?_, inferInstance, ?_, inferInstance⟩
  · intro h
    exact not_isRightFibration_terminalVertex ((RFib.mem_overMk_iff terminalVertex).1 h)
  · obtain ⟨M, _, _, hF⟩ := exists_contravariantModelCategory I
    let := M
    refine ⟨M, hF, (RFib.mem_overMk_iff_isFibrant hF initialVertex).1 rightFibrations_initialEndpoint,
      ?_⟩
    intro hfib
    exact not_isRightFibration_terminalVertex
      ((RFib.mem_overMk_iff terminalVertex).1
        ((RFib.mem_overMk_iff_isFibrant hF terminalVertex).2 hfib))
  · let pt : (Δ[0] : SSet.{0}) ⟶ ((RFib.pullback initialVertex).obj initObj).obj.left :=
      Limits.pullback.lift (𝟙 (Δ[0] : SSet.{0})) (𝟙 (Δ[0] : SSet.{0})) rfl
    exact ⟨pt.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)⟩
  · refine ⟨fun x ↦ ?_⟩
    have hc := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (Limits.pullback.condition (f := initialVertex) (g := terminalVertex)) (op ⦋0⦌)) x
    change (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ I).app (op ⦋0⦌)
        ((Limits.pullback.fst initialVertex terminalVertex).app (op ⦋0⦌) x) =
      (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ I).app (op ⦋0⦌)
        ((Limits.pullback.snd initialVertex terminalVertex).app (op ⦋0⦌) x) at hc
    rw [stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const] at hc
    have h01 : (0 : Fin 2) = 1 := congrArg (fun a : I _⦋0⦌ ↦ a 0) hc
    exact (by decide : (0 : Fin 2) ≠ 1) h01
  · refine ⟨SimplicialCategory.homEquiv' initObj twoSheets (initToSheet false),
      SimplicialCategory.homEquiv' initObj twoSheets (initToSheet true), ?_⟩
    intro h
    exact initToSheet_ne ((SimplicialCategory.homEquiv' initObj twoSheets).injective h)

end

end HigherToposTheory.Examples.RightFibrationCategory

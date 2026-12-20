module

import HigherToposTheory.Chapter5.InitialSections
import HigherToposTheory.Chapter3.MarkedCartesianFibrations

/-!
The section through the initial endpoint of the walking-arrow fiber is
initial over the inner two-dimensional horn. Its defining projection has
two distinct vertices over the same base vertex.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory
open LeanFormalizations.Quasicategories (IsInitial IsFinal sectionSpace)
open scoped Simplicial

noncomputable section

private abbrev Base := (Λ[2, 1] : SSet.{0})
private abbrev Fiber := (Δ[1] : SSet.{0})
private abbrev q : Base ⊗ Fiber ⟶ Base := fst _ _
private abbrev endpoint (i : Fin 2) : Fiber _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private theorem qCartesian : IsCartesianFibration q :=
  isCartesianFibration_of_isPullback
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct Base Fiber)
      stdSimplex.isTerminalObj₀).flip (MarkedSSet.isCartesianFibration_toPoint _)

private def fiberIso (s : Base _⦋0⦌) :
    pullback q (SSet.const s : (Δ[0] : SSet.{0}) ⟶ Base) ≅ Fiber where
  hom := pullback.fst _ _ ≫ snd Base Fiber
  inv := pullback.lift (lift (SSet.const s) (𝟙 Fiber))
    (stdSimplex.isTerminalObj₀.from Fiber) (by rw [CartesianMonoidalCategory.lift_fst, SSet.comp_const])
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const, pullback.condition,
          SSet.comp_const]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    rw [← Category.assoc, pullback.lift_fst, CartesianMonoidalCategory.lift_snd]

private abbrev p : Base ⟶ Base ⊗ Fiber := lift (𝟙 Base) (SSet.const (endpoint 0))

private theorem hp : p ≫ q = 𝟙 Base := CartesianMonoidalCategory.lift_fst _ _

private theorem initialEvaluation (s : Base _⦋0⦌) :
    IsInitial _ ((strictFiberSectionEvaluation q s).app (op ⦋0⦌) (sectionVertex q p hp)) := by
  have hs : q.app (op ⦋0⦌) (p.app (op ⦋0⦌) s) = s :=
    ConcreteCategory.congr_hom (congr_app hp (op ⦋0⦌)) s
  rw [strictFiberSectionEvaluation_sectionVertex q p hp s hs]
  let x := strictFiberVertex q (p.app (op ⦋0⦌) s) hs
  have hx : (fiberIso s).hom.app (op ⦋0⦌) x = endpoint 0 := by
    change (snd Base Fiber).app (op ⦋0⦌)
      ((pullback.fst q (SSet.const s : (Δ[0] : SSet.{0}) ⟶ Base)).app (op ⦋0⦌) x) = _
    rw [strictFiberVertex_fst]
    rfl
  have hLift : (fiberIso s).inv.app (op ⦋0⦌) (endpoint 0) = x := by
    rw [← hx]
    change ((fiberIso s).hom ≫ (fiberIso s).inv).app (op ⦋0⦌) x = x
    rw [Iso.hom_inv_id]
    rfl
  change IsInitial _ x
  rw [← hLift]
  exact IsFinal.map_iso ((SimplicialMap.isHInitial_iff_isInitial _).1 isHInitial_stdSimplex_zero)
    (SSet.opFunctor.mapIso (fiberIso s).symm)

example : IsInitial (sectionSpace q (𝟙 Base)) (sectionVertex q p hp) :=
  qCartesian.isInitial_section_of_strictFiber _ initialEvaluation

example : categoricalEquivalences (ParametrizedFatUndercategory.relativeSectionProjection
    (X := Over.mk q) (SSet.const (sectionVertex q p hp))) :=
  ParametrizedFatUndercategory.categoricalEquivalences_relativeSectionProjection
    qCartesian _ initialEvaluation

example : ¬ Mono q := by
  intro h
  let s : Base _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm 0, by
    change _ ∈ (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋0⦌)
    rw [horn_obj_zero]
    trivial⟩
  have hMono := (NatTrans.mono_iff_mono_app q).1 h (op ⦋0⦌)
  have hEq : ((s, endpoint 0) : (Base ⊗ Fiber) _⦋0⦌) = (s, endpoint 1) :=
    (mono_iff_injective (q.app (op ⦋0⦌))).1 hMono rfl
  have he := congrArg (fun x : (Base ⊗ Fiber) _⦋0⦌ ↦ stdSimplex.obj₀Equiv x.2) hEq
  change stdSimplex.obj₀Equiv (endpoint 0) = stdSimplex.obj₀Equiv (endpoint 1) at he
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
  exact (by decide : (0 : Fin 2) ≠ 1) he

module

import HigherToposTheory.Chapter3.LeftCofinalCartesianBaseChange
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.CofinalKanComplex
import LeanFormalizations.Quasicategories.CofinalComposition

open CategoryTheory Limits SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace LeftCofinalCartesianBaseChangeExamples

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev J : SSet.{0} := coherentIso
private abbrev P : SSet.{0} := Δ[0]
private abbrev initialVertex : P ⟶ I := stdSimplex.δ (1 : Fin 2)
private abbrev t : I ⟶ P := stdSimplex.isTerminalObj₀.from I
private abbrev collapse : J ⟶ P := stdSimplex.isTerminalObj₀.from J
private abbrev q : J ⟶ I := collapse ≫ initialVertex
private abbrev p : pullback t t ⟶ I := pullback.snd t t
private abbrev square := IsPullback.of_hasPullback p q

private theorem hp : IsCartesianFibration p :=
  isCartesianFibration_of_isPullback (IsPullback.of_hasPullback t t) (isCartesianFibration_toPoint I)

private def initialPair : P ⟶ pullback t t := pullback.lift initialVertex initialVertex rfl

private def liftVertex (a : P ⟶ J) : P ⟶ pullback p q :=
  pullback.lift initialPair a (by
    rw [initialPair, pullback.lift_snd, q, ← Category.assoc]
    rw [show a ≫ collapse = 𝟙 P from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp])

-- A product family with interval fibers, restricted along the map from the walking
-- isomorphism to the initial vertex. The actual projection identifies two vertices.
example : ¬ Mono (pullback.fst p q) ∧ absoluteCartesianEquivalences (naturalBaseChangeMap square hp) := by
  refine ⟨?_, absoluteCartesianEquivalences_naturalBaseChangeMap_of_isLeftCofinal square hp ?_⟩
  · intro hMono
    let a : P ⟶ J := SSet.const coherentIso.x₀
    let b : P ⟶ J := SSet.const coherentIso.x₁
    have h : liftVertex a = liftVertex b := (cancel_mono (pullback.fst p q)).1
      ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm)
    have hab : a = b := by
      simpa only [liftVertex, pullback.lift_snd] using congrArg (· ≫ pullback.snd p q) h
    apply coherentIso_x₀_ne_x₁
    simpa only [a, b, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hab
  · exact ((isLeftCofinal_terminal_iff_isWeaklyContractible J).2
      coherentIso_isWeaklyContractible).comp isLeftCofinal_initialEndpoint

end

end LeftCofinalCartesianBaseChangeExamples

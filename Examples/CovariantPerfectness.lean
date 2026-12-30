module

import HigherToposTheory.Chapter2.CovariantPerfectness
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter2.HomotopicMorphisms
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
The first arrow is an identity over the interval. At the next stage the
target collapses the walking isomorphism in every fiber, so the transition
is nonmonic. The actual colimit arrow is a covariant equivalence.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet HigherToposTheory
open scoped Simplicial

namespace CovariantPerfectnessExamples

noncomputable section

private abbrev base : SSet.{0} := Δ[1]
private abbrev I : SSet.{0} := coherentIso
private abbrev source : Over base := Over.mk (prod.snd : I ⨯ base ⟶ base)
private abbrev target : Over base := Over.mk (𝟙 base)

private def collapse : source ⟶ target :=
  Over.homMk prod.snd (Category.comp_id _)

private theorem collapseCovariant : covariantHEquivalences base collapse := by
  apply covariantHEquivalences_of_rlp_monomorphisms
  change (monomorphisms SSet).rlp (prod.snd : I ⨯ base ⟶ base)
  exact (monomorphisms SSet).rlp.of_isPullback
    (IsPullback.of_isLimit_binaryFan_of_isTerminal (limit.isLimit (pair I base)) terminalIsTerminal)
    coherentIso.rlp_terminal_from

-- The collapse is not monic, so it is not left anodyne and Lemma 2.1.4.6 does not apply.
-- The comparison of the two classes places it in the shared-test variant.
example : covariantEquivalences base collapse := by
  rw [← covariantHEquivalences_eq_covariantEquivalences]
  exact collapseCovariant

private def stage (n : ℕ) : Arrow (Over base) :=
  match n with
  | 0 => Arrow.mk (𝟙 source)
  | .succ _ => Arrow.mk collapse

private def step (n : ℕ) : stage n ⟶ stage (n + 1) :=
  match n with
  | 0 => Arrow.homMk (𝟙 source) collapse rfl
  | .succ _ => 𝟙 _

private def diagram : ℕ ⥤ Arrow (Over base) := Functor.ofSequence step

example : ¬ Mono ((diagram.map (homOfLE (by decide : 0 ≤ 1))).right).left := by
  rw [diagram, Functor.ofSequence_map_homOfLE_succ]
  change ¬ Mono (prod.snd : I ⨯ base ⟶ base)
  intro h
  let a : base ⟶ I ⨯ base := prod.lift (SSet.const coherentIso.x₀) (𝟙 base)
  let b : base ⟶ I ⨯ base := prod.lift (SSet.const coherentIso.x₁) (𝟙 base)
  have hab : a = b := (cancel_mono prod.snd).1 (by simp [a, b])
  have hconst : (SSet.const coherentIso.x₀ : base ⟶ I) = SSet.const coherentIso.x₁ := by
    simpa only [a, b, prod.lift_fst] using congrArg (· ≫ prod.fst) hab
  exact coherentIso_x₀_ne_x₁ (congrArg (fun f ↦ f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    hconst)

example : covariantHEquivalences base (colimit diagram).hom := by
  apply covariantHEquivalences_of_isColimit_of_filtered (colimit.isColimit diagram)
  intro n
  cases n with
  | zero =>
      change covariantHEquivalences base (𝟙 source)
      rw [covariantHEquivalences_eq_inverseImage]
      exact (SSet.categoricalEquivalences.inverseImage _).id_mem _
  | succ _ => exact collapseCovariant

-- The small generator in perfectness presents this actual nonmonic slice
-- arrow by a directed diagram of covariant equivalences.
example : ∃ (Q : ObjectProperty (Arrow (Over base))) (_ : ObjectProperty.Small.{0} Q)
    (J : Type) (_ : PartialOrder J) (_ : IsFiltered J),
    (∀ A, Q A → covariantHEquivalences base A.hom) ∧
      Q.colimitsOfShape J (Arrow.mk collapse) := by
  obtain ⟨Q, hQ, hW, hGen⟩ := (isPerfectMorphismClass_covariantHEquivalences base).smallGenerator
  obtain ⟨J, hJ, hFiltered, hPresent⟩ := hGen (Arrow.mk collapse) collapseCovariant
  exact ⟨Q, hQ, J, hJ, hFiltered, hW, hPresent⟩

end

end CovariantPerfectnessExamples

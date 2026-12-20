module

import HigherToposTheory.Chapter1.ReedyOpposite
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

/-! The rising arrow of the two-object chain becomes a left arrow in the opposite. -/

namespace HigherToposTheory.Examples

open CategoryTheory Opposite

private def chainLeft : MorphismProperty (Fin 2) := fun X Y _ ↦ X = Y

private theorem chainLift {A B X Y : Fin 2} {i : A ⟶ B} (hi : chainLeft i) (p : X ⟶ Y) :
    HasUniqueLiftingProperty i p := by
  change A = B at hi
  subst B
  apply hasUniqueLiftingProperty_iff.mpr
  intro f g _
  exact ⟨f, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    fun _ _ ↦ Subsingleton.elim _ _⟩

private def reedyChain : ReedyCategory (Fin 2) where
  left := chainLeft
  right := ⊤
  factorizationSystem :=
    { hasFactorization := ⟨fun f ↦ ⟨⟨_, 𝟙 _, f, Category.id_comp _, rfl, trivial⟩⟩⟩
      left_iff := fun i ↦ by
        constructor
        · intro hi X Y p _
          exact chainLift hi p
        · intro hi
          have sq : CommSq (𝟙 _) i i (𝟙 _) := ⟨by simp⟩
          obtain ⟨d, _, _⟩ := hasUniqueLiftingProperty_iff.mp (hi i trivial) sq
          exact le_antisymm (leOfHom i) (leOfHom d)
      right_iff := fun p ↦ ⟨fun _ _ _ _ hi ↦ chainLift hi p, fun _ ↦ trivial⟩ }
  iso_eqToHom f _ := ⟨le_antisymm (leOfHom f) (leOfHom (inv f)), Subsingleton.elim _ _⟩
  wellFounded_step := Subrelation.wf (fun h ↦ by
    obtain ⟨hne, ⟨f, _⟩ | ⟨g, hg⟩⟩ := reedyStep_iff.mp h
    · exact lt_of_le_of_ne (leOfHom f) hne
    · exact (hne hg.symm).elim) wellFounded_lt

private def up : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- The opposite arrow switches class and still gives a strict step from `0` to `1`. -/
example : reedyChain.op.left up.op ∧ ¬ reedyChain.op.right up.op ∧
    reedyStep reedyChain.op.left reedyChain.op.right (op 0) (op 1) ∧
    ¬ reedyStep reedyChain.op.left reedyChain.op.right (op 1) (op 0) := by
  have hne : op (0 : Fin 2) ≠ op 1 := fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (congrArg unop h)
  have hl : reedyChain.op.left up.op := trivial
  have hr : ¬ reedyChain.op.right up.op := by
    change ¬ ((0 : Fin 2) = 1)
    decide
  have h : reedyStep reedyChain.op.left reedyChain.op.right (op 0) (op 1) :=
    reedyStep_iff.mpr ⟨hne, Or.inr ⟨up.op, hl⟩⟩
  exact ⟨hl, hr, h, reedyChain.op.wellFounded_step.asymmetric _ _ h⟩

/-- The nonidentity rising arrow supplies the diagonal after applying `unop` to its opposite. -/
example : ∃! d : op (1 : Fin 2) ⟶ op 0,
    (𝟙 _) ≫ d = up.op ∧ d ≫ (𝟙 _) = up.op := by
  have hi : reedyChain.op.left (𝟙 (op 1)) := trivial
  have hp : reedyChain.op.right (𝟙 (op 0)) := rfl
  have h := (reedyChain.op.factorizationSystem.left_iff _).mp hi _ hp
  exact hasUniqueLiftingProperty_iff.mp h (by constructor; simp)

end HigherToposTheory.Examples

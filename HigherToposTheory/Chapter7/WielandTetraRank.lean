module

public import HigherToposTheory.Chapter7.WielandTetraParity
public import HigherToposTheory.Chapter7.WielandTetraRelations

/-!
# Degree-three cocycles on the degree-two mod-two Eilenberg–MacLane space

Only the two alternating tetrahedra can support a nonzero value, and their
values agree. This bounds the source of the unary suspension considered
for HTT Warning 7.2.2.31 already at the level of representatives.
-/

@[expose] public noncomputable section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower

private def AlternatingBits (x : (EM 2) _⦋3⦌) : Prop :=
  tetraBits x = ![1, 0, 1, 0] ∨ tetraBits x = ![0, 1, 0, 1]

private lemma tetra_support (x : (EM 2) _⦋3⦌) :
    AlternatingBits x ∨ ∀ f : EM 2 ⟶ EM 3, emEval f x = 0 := by
  rcases tetra_cases x with h | h | h | h | h | h | h
  · exact .inr fun f => tetra_degenerate f x (.inl h)
  · exact .inr fun f => tetra_degenerate f x (.inr (.inl h))
  · exact .inr fun f => tetra_degenerate f x (.inr (.inr (.inl h)))
  · exact .inr fun f => tetra_degenerate f x (.inr (.inr (.inr h)))
  · exact .inr fun f => tetra_outer_zero f x (.inl h)
  · exact .inr fun f => tetra_outer_zero f x (.inr h)
  · exact .inl h

private lemma tetra_eval_one (f : EM 2 ⟶ EM 3) (hf : f ≠ emZero 3)
    (x : (EM 2) _⦋3⦌) (hx : AlternatingBits x) : emEval f x = 1 := by
  have binary : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  apply (binary _).resolve_left
  intro hz
  apply hf
  apply emEval_ext
  intro y
  rw [emEval_emZero]
  rcases tetra_support y with hy | hy
  · rw [← hz]
    rcases hy with hy | hy <;> rcases hx with hx | hx
    · exact congrArg (emEval f) (tetra_ext (hy.trans hx.symm))
    · exact tetra_alt_eq f y x hy hx
    · exact (tetra_alt_eq f x y hx hy).symm
    · exact congrArg (emEval f) (tetra_ext (hy.trans hx.symm))
  · exact hy f

/-- Any nonzero degree-three cocycle on `EM 2` is the unique nonzero one. -/
theorem tetra_alternative (f g : EM 2 ⟶ EM 3) (hg : g ≠ emZero 3) :
    f = emZero 3 ∨ f = g := by
  by_cases hf : f = emZero 3
  · exact .inl hf
  right
  apply emEval_ext
  intro x
  rcases tetra_support x with h | h
  · exact (tetra_eval_one f hf x h).trans (tetra_eval_one g hg x h).symm
  · exact (h f).trans (h g).symm

end HigherToposTheory.WielandTower

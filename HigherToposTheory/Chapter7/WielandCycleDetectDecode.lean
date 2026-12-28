module

public import HigherToposTheory.Chapter7.WielandCycleDetectImage
public import HigherToposTheory.Chapter7.WielandPointRepresentative

/-!
# Pointed classes from simplex evaluations

In positive degree the evaluation vector determines the entire cocycle map,
and its value at any chosen vertex is automatically zero.
-/

public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CycleDetect

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {n k : ℕ}

private def representative (v : coords X k) : X ⟶ EM k :=
  ((mem_iff v.val).mp v.property).choose

private lemma eval_representative (v : coords X k) : emEval (representative v) = v.val :=
  ((mem_iff v.val).mp v.property).choose_spec.symm

private lemma pointed (x : X _⦋0⦌) (f : X ⟶ EM (n + 1)) :
    f.app _ x = zeroVertex (ZMod 2) (n + 1) :=
  @Subsingleton.elim _ (subsingleton_cocycles_obj (Nat.zero_lt_succ n)) _ _

/-- Recover the pointed cohomology class from the simplex evaluations of a cocycle. -/
def decode (x : X _⦋0⦌) (n : ℕ) : coords X (n + 1) →ₗ[ZMod 2] PointH x (n + 1) where
  toFun v := pointRep x (representative v) (pointed x _)
  map_add' v w := by
    have h : representative (v + w) = emAdd (representative v) (representative w) := by
      apply emEval_ext
      intro i
      rw [emEval_emAdd, eval_representative, eval_representative, eval_representative]
      rfl
    rw [h]
    exact pointRep_add x _ _ _ _ _
  map_smul' a v := by
    rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl
    · have h : representative (0 : coords X (n + 1)) = emZero (n + 1) := by
        apply emEval_ext
        intro i
        rw [eval_representative, emEval_emZero]
        rfl
      simp only [RingHom.id_apply, zero_smul, h]
      exact pointRep_zero x _
    · simp only [RingHom.id_apply, one_smul]

/-- Decoding the evaluation vector of a pointed map gives its original class. -/
theorem decode_vec (x : X _⦋0⦌) (f : X ⟶ EM (n + 1))
    (hf : f.app _ x = zeroVertex (ZMod 2) (n + 1)) :
    decode x n (vec f) = pointRep x f hf := by
  have h : representative (vec f) = f :=
    emEval_ext (congrFun ((eval_representative (vec f)).trans (vec_val f)))
  change pointRep x (representative (vec f)) (pointed x _) = _
  rw [h]

end HigherToposTheory.WielandTower.CycleDetect

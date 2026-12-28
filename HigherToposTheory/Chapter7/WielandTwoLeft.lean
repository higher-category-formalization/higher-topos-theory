module

public import HigherToposTheory.Chapter7.WielandTwoCuts
public import HigherToposTheory.Chapter7.WielandTwoTop

/-!
# The double second square on a six-simplex

Each four-face in the outer square contributes two triangles sharing its middle vertex.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

private lemma top_two_face {m : SimplexCategory} {c : (⦋2⦌ ⟶ m) → ZMod 2}
    {β : ⦋6⦌ ⟶ m} {S : Finset (Fin 7)} {hS : S.card = 5}
    {i j k l n : ℕ} (h : i < j ∧ j < k ∧ k < l ∧ l < n ∧ n ≤ 6)
    (hs : ∀ x : Fin 5, (![⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩,
      ⟨l, by omega⟩, ⟨n, by omega⟩] : Fin 5 → Fin 7) x ∈ S) :
    steenrodSqFun 2 2 c (faceOfFinset S hS ≫ β) =
      triVal c β i j k * triVal c β k l n := by
  let f : Fin 5 → Fin 7 := ![⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩,
    ⟨l, by omega⟩, ⟨n, by omega⟩]
  have he : f = S.orderEmbOfFin hS := by
    apply Finset.orderEmbOfFin_unique hS hs
    exact Fin.strictMono_iff_lt_succ.mpr fun x => by
      fin_cases x <;> simp [Fin.lt_def] <;> omega
  rw [top_two]
  unfold triVal
  rw [dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_left (by omega),
    dite_eq_left (by omega), ← Category.assoc, ← Category.assoc]
  congr 3 <;> ext x <;> change (S.orderEmbOfFin hS _).val = _ <;>
    rw [← he] <;> fin_cases x <;> rfl

/-- Evaluate the double second square on an arbitrary degree-two cochain. -/
theorem two_left {m : SimplexCategory} (c : (⦋2⦌ ⟶ m) → ZMod 2) (β : ⦋6⦌ ⟶ m) :
    steenrodSqFun 2 4 (steenrodSqFun 2 2 c) β = twoLeft (triVal c β) := by
  rw [outer_two]
  simp only [twoLeft, mul_assoc (_ * _)]
  repeat' refine congrArg₂ HAdd.hAdd ?_ ?_
  all_goals refine congrArg₂ HMul.hMul ?_ ?_
  all_goals refine top_two_face ?_ ?_ <;> decide

end HigherToposTheory.WielandTower

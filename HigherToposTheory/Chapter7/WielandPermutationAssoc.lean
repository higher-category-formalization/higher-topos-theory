module

public import HigherToposTheory.Chapter7.WielandPermutationElem

/-!
# Reassociating homogeneous tensors

The middle transposition regroups four factors to bring the two middle
factors together. These formulas track the elements through both regroupings.
-/

public section

open CategoryTheory MonoidalCategory CategoryTheory.Limits SSet HomologicalComplex
open scoped TensorProduct

namespace HigherToposTheory.WielandTower.FourOp.Permutation

open Swap

variable {A B C : Target}

/-- The associator regroups a pure tensor in the total complex. -/
lemma assocPair (x : Elem A) (y : Elem B) (z : Elem C) :
    push (α_ A B C).hom (pair (pair x y) z) = pair x (pair y z) := by
  obtain ⟨i, x⟩ := x
  obtain ⟨j, y⟩ := y
  obtain ⟨k, z⟩ := z
  have e := ι_mapBifunctorAssociatorX_hom (curriedAssociatorNatIso V) A B C c c c
    i j k (i + j + k) rfl
  rw [mapBifunctor₁₂.ι_eq F F A B C c c i j k (i + j) (i + j + k) rfl rfl,
    mapBifunctor₂₃.ι_eq F F A B C c c c i j k (j + k) (i + j + k) rfl
      (Nat.add_assoc i j k).symm] at e
  have d := ConcreteCategory.congr_hom e ((x ⊗ₜ[ZMod 2] y) ⊗ₜ[ZMod 2] z)
  -- The component formula uses the source degree for both inclusions.
  have regroup (n : ℕ) (h : i + (j + k) = n) :
      (⟨n, ιTensorObj A (B ⊗ C) i (j + k) n h
        (x ⊗ₜ[ZMod 2] (ιTensorObj B C j k _ rfl (y ⊗ₜ[ZMod 2] z)))⟩ : Elem (A ⊗ B ⊗ C)) =
      pair ⟨i, x⟩ (pair ⟨j, y⟩ ⟨k, z⟩) := by
    subst n
    rfl
  exact (congrArg (Sigma.mk (β := fun n => ((A ⊗ B ⊗ C).X n : Type)) (i + j + k)) d).trans
    (regroup _ (Nat.add_assoc i j k).symm)

/-- The inverse associator restores the left pair. -/
lemma unassocPair (x : Elem A) (y : Elem B) (z : Elem C) :
    push (α_ A B C).inv (pair x (pair y z)) = pair (pair x y) z := by
  rw [← assocPair, ← comp, Iso.hom_inv_id, pushId]

end HigherToposTheory.WielandTower.FourOp.Permutation

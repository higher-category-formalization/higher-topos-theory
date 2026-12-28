module

public import HigherToposTheory.Chapter7.WielandPointNatural

/-!
# The image bound for one nonzero pointed class

In the comparison tower for HTT Warning 7.2.2.31, a target with a single
nonzero class has two values in its supporting degree and one elsewhere.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ImageBound

variable {Z V W : SSet.{0}} {z : Z _⦋0⦌} {v : V _⦋0⦌} {w : W _⦋0⦌}

private theorem single_equiv (i : Σ k, PointH z k) (hi : i.2 ≠ 0)
    (hu : ∀ j : Σ k, PointH z k, j.2 ≠ 0 → j = i) :
    Nonempty (Bool ≃ PointH z i.1) := by
  let f : Bool → PointH z i.1 := fun b => if b then i.2 else 0
  refine ⟨Equiv.ofBijective f ⟨Bool.injective_iff.mpr hi.symm, ?_⟩⟩
  intro a
  by_cases ha : a = 0
  · exact ⟨false, ha.symm⟩
  · exact ⟨true, (eq_of_heq (Sigma.mk.inj (hu ⟨i.1, a⟩ ha)).2).symm⟩

/-- A unique nonzero pointed class across all degrees gives degreewise finiteness. -/
theorem finite_single (i : Σ k, PointH z k) (hi : i.2 ≠ 0)
    (hu : ∀ j : Σ k, PointH z k, j.2 ≠ 0 → j = i) :
    ∀ k, Finite (PointH z k) := by
  intro k
  by_cases hk : k = i.1
  · subst k
    obtain ⟨e⟩ := single_equiv i hi hu
    exact Finite.of_equiv Bool e
  · have hz (a : PointH z k) : a = 0 := by
      by_contra ha
      exact hk (congrArg Sigma.fst (hu ⟨k, a⟩ ha))
    have : Subsingleton (PointH z k) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    infer_instance

end HigherToposTheory.WielandTower.ImageBound

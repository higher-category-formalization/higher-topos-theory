module

public import HigherToposTheory.Chapter7.WielandTupleAdem
public import HigherToposTheory.Chapter7.WielandWordReduction
public import Mathlib.Algebra.Module.Prod
import all HigherToposTheory.Chapter7.WielandWordTransfer

/-!
# Detecting paired sums of admissible words

For the smaller-index Adem induction related to HTT Warning 7.2.2.31, the
tuple action detects cancellation even when the first coordinate comes
from a square action for which the Adem relations are still being proved.
-/

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- In a sum of paired word values, vanishing of the tuple component forces
the other component to vanish for any assignment of values to words. -/
public theorem paired_detection (n D : ℕ) (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
    (v : List ℕ → V) (x : V)
    (h : (x, (0 : Level n D → ZMod 2)) ∈ Submodule.span (ZMod 2)
      {p | ∃ w : List ℕ, Admissible w ∧ Fits n w ∧ n + w.sum = D ∧
        p = (v w, word n D w ⟨tupleAction n, tuple_adem n⟩ (fun _ => 1))}) :
    x = 0 := by
  let I := {w : List ℕ // Admissible w ∧ Fits n w ∧ n + w.sum = D}
  let pair : I → V × (Level n D → ZMod 2) := fun w =>
    (v w.val, word n D w.val ⟨tupleAction n, tuple_adem n⟩ (fun _ => 1))
  have hpair : (x, 0) ∈ Submodule.span (ZMod 2) (Set.range pair) := by
    refine Submodule.span_mono ?_ h
    rintro _ ⟨w, ha, hf, hd, rfl⟩
    exact ⟨⟨w, ha, hf, hd⟩, rfl⟩
  refine congrArg Prod.fst (eq_zero_of_triangular_tests pair hpair ?_)
  intro i
  obtain ⟨u, hu, hp⟩ := exists_profile i.property.1 i.property.2.1
  let y : Level n D := ⟨u, hu.trans i.property.2.2⟩
  let f : V × (Level n D → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun p => p.2 y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨f, rfl, ?_, ?_⟩
  · exact word_apply_eq_one_of_profile_eq (tuple_adem n) (positive_of_admissible i.property.1)
      i.property.2.2 y hp
  intro j hij
  exact word_apply_eq_zero_of_profile_lt (tuple_adem n) (positive_of_admissible j.property.1)
    j.property.2.2 y (hp.trans_lt (show i.val < j.val from hij))

end HigherToposTheory.WielandTower

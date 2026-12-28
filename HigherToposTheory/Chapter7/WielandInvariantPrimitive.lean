module

public import HigherToposTheory.Chapter7.WielandCoboundarySurjective
public import HigherToposTheory.Chapter7.WielandSurjectiveDescent
public import HigherToposTheory.Chapter7.WielandTranslationInvariant

/-!
# Descent of an invariant primitive

Translation invariance makes the primitive constant on the fibers of the
universal coboundary. Surjectivity then lets us check both equations after
pullback to the cochain space.
-/

@[expose] public noncomputable section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- A pointed primitive invariant under cocycle translations descends to a
pointed primitive of the original operation. -/
theorem descend_invariant_primitive {n k : ℕ} {f : EM (n + 1) ⟶ EM (k + 1)}
    (a : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k)
    (ha : coZero (X := cochains (ZMod 2) n) n ≫ a = coZero k)
    (hb : a ≫ coboundaryToCocycles (ZMod 2) k = coboundaryToCocycles (ZMod 2) n ≫ f)
    (hi : ∀ (T : SSet.{0}) (x : T ⟶ cochains (ZMod 2) n) (c : T ⟶ EM n),
      coSum x (c ≫ (cocycles (ZMod 2) n).ι) ≫ a = x ≫ a) :
    ∃ b : EM (n + 1) ⟶ cochains (ZMod 2) k,
      emZero (X := EM (n + 1)) (n + 1) ≫ b = coZero k ∧
      b ≫ coboundaryToCocycles (ZMod 2) k = f := by
  obtain ⟨b, h⟩ := descend_surjective (coboundaryToCocycles (ZMod 2) n)
    (coboundary_surjective n) a (invariant_equal_boundaries a hi)
  have := coboundary_epi n
  refine ⟨b, ?_, ?_⟩
  · apply (cancel_epi (coboundaryToCocycles (ZMod 2) n)).1
    rw [← Category.assoc, comp_emZero, ← coZero_comp_coboundary, Category.assoc, h]
    exact ha
  · apply (cancel_epi (coboundaryToCocycles (ZMod 2) n)).1
    rw [← Category.assoc, h, hb]

end HigherToposTheory.WielandTower

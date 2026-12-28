module

public import HigherToposTheory.Chapter7.WielandDoubleTest
public import HigherToposTheory.Chapter7.WielandDoubleSquare
public import HigherToposTheory.Chapter7.WielandDoubleValueSquare
import HigherToposTheory.Chapter7.WielandRelativeComposition

/-!
# Testing Steenrod squares on double loops

For HTT Warning 7.2.2.31, the double-loop test uses the same representative
as the pointed realization, including the transport of the output degree.
-/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution ClassifyingSteenrod SimplicialSteenrod

/-- The specified square preserves the test relative to both interval boundaries. -/
theorem DoubleTest.sq_map {ι : Type} {d : ι → ℕ} {t k : ℕ} {v : (freeOn d).grade k}
    {q : gem (fun j => d j - t) ⟶ EM (k - t)} (h : DoubleTest d t k v q)
    (i : ℕ) (hk : t ≤ k) (he : k - t + i = k + i - t) :
    DoubleTest d t (k + i) ((freeOn d).sq i k v)
      (q ≫ steenrodSq i (k - t) ≫ eqToHom (congrArg EM he)) := by
  intro a
  let b := doubleValue d t (k + i) ((freeOn d).sq i k v) a
  let b' : {z : ZMod 2 // k - t + i - 1 - 1 = 0 → z = 0} :=
    ⟨b.val, fun e => b.property (by rw [Nat.sub_add_comm hk]; exact e)⟩
  rw [← doubleLoopCoordinate_eqToHom he b' b rfl, ← Category.assoc, ← Category.assoc]
  apply RelCylinder.postcomp
  exact ((h a).postcomp _).trans_kan
    (doubleLoopCoordinate_steenrodSq i (k - t) _ b' (doubleValue_sq d t k i v a))

/-- An input below the shift gives the zero test even when its square crosses the shift. -/
theorem doubleTest_low_sq {ι : Type} (d : ι → ℕ) (t k i : ℕ) (v : (freeOn d).grade k)
    (hk : k < t) :
    DoubleTest d t (k + i) ((freeOn d).sq i k v) (emZero (k + i - t)) := by
  intro a
  have hz : doubleValue d t (k + i) ((freeOn d).sq i k v) a = ⟨0, fun _ => rfl⟩ :=
    Subtype.ext (doubleValue_sq_low d t k i v a hk)
  rw [comp_emZero, hz, doubleLoopCoordinate_zero]
  exact RelCylinder.refl _ _

end HigherToposTheory.WielandTower

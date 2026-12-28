module

public import HigherToposTheory.Chapter7.WielandCorrectedSquares
import HigherToposTheory.Chapter7.WielandCyclicSquare
import HigherToposTheory.Chapter7.WielandRelativeComposition

/-!
# Squaring a specified contraction on the mapping fiber

For HTT Warning 7.2.2.31, the lower coordinate may already have been chosen
as part of an additive family. Squaring its comparison cylinder keeps that
choice available for comparison with a representative of the upper square.
-/

public section

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Postcomposing the contraction with the shifted square preserves both
endpoints and stationarity. The square of the given lower coordinate realizes
the resulting correction on the entire mapping fiber. -/
theorem correctedPath_square {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (hf : f.app _ x = y) {n : ℕ}
    (g : Y ⟶ EM (n + 1)) (hg : g.app _ y = zeroVertex (ZMod 2) (n + 1))
    (K : X ⊗ Δ[1] ⟶ EM (n + 1)) (h₀ : ι₀ ≫ K = f ≫ g) (h₁ : ι₁ ≫ K = emZero _)
    (hx : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) ≫ K = emZero _)
    (c : fiberOf f y (pathStart Y) (pathEnd Y) ⟶ EM n)
    (hc : c.app _ (fiberPoint f x y hf) = zeroVertex (ZMod 2) n)
    (H : RelCylinder (loopSides (fiberPoint f x y hf)) (correctedPath f y g K)
      (loopCoboundary c)) (i : ℕ) :
    (g ≫ shiftedSq i n).app _ y = zeroVertex (ZMod 2) (n + i + 1) ∧
    ι₀ ≫ K ≫ shiftedSq i n = f ≫ g ≫ shiftedSq i n ∧
    ι₁ ≫ K ≫ shiftedSq i n = emZero _ ∧
    lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) ≫ K ≫ shiftedSq i n = emZero _ ∧
    (c ≫ steenrodSq i n).app _ (fiberPoint f x y hf) = zeroVertex (ZMod 2) (n + i) ∧
    RelCylinder (loopSides (fiberPoint f x y hf))
      (correctedPath f y (g ≫ shiftedSq i n) (K ≫ shiftedSq i n))
      (loopCoboundary (c ≫ steenrodSq i n)) := by
  have hz : (shiftedSq i n).app _ (zeroVertex (ZMod 2) (n + 1)) =
      zeroVertex (ZMod 2) (n + i + 1) :=
    @Subsingleton.elim _ (subsingleton_cocycles_obj (by omega)) _ _
  refine ⟨(congrArg ((shiftedSq i n).app _) hg).trans hz, ?_, ?_, ?_,
    (congrArg ((steenrodSq i n).app _) hc).trans (steenrodSq_point i n), ?_⟩
  · rw [← Category.assoc, h₀, Category.assoc]
  · rw [← Category.assoc, h₁, emZero, SSet.const_comp, hz, emZero]
  · rw [← Category.assoc, hx, emZero, SSet.const_comp, hz, emZero]
  · have he := fiber_paths_agree f x y hf g hg K h₀ h₁ hx
    simp only [correctedPath, ← Category.assoc (fiberEval f y),
      ← Category.assoc (fiberProj f y (pathStart Y) (pathEnd Y) ▷ Δ[1])]
    exact (shiftedSq_add_of_eq _ i n _ _ he).symm_trans_kan
      ((H.postcomp (shiftedSq i n)).trans_kan (loopCoboundary_shiftedSq i _ c hc))

end HigherToposTheory.WielandTower

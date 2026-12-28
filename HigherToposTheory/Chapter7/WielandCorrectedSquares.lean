module

public import HigherToposTheory.Chapter7.WielandFiberPathAgreement
public import HigherToposTheory.Chapter7.WielandSquareFamily
import HigherToposTheory.Chapter7.WielandSquareDesuspension

/-!
# Squaring a corrected mapping fiber coordinate

For HTT Warning 7.2.2.31, fix a contraction of a single upper coordinate.
Squaring both the coordinate and the contraction gives a compatible family
on the whole mapping fiber. Comparing different presentations of an element
of the syzygy requires additional coherence.
-/

@[expose] public noncomputable section

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X Y : SSet.{0}} (f : X ⟶ Y) (y : Y _⦋0⦌)

/-- The correction remembers the specified path, including its values outside
the loop fiber. -/
def correctedPath {m : ℕ} (g : Y ⟶ EM m) (K : X ⊗ Δ[1] ⟶ EM m) :
    fiberOf f y (pathStart Y) (pathEnd Y) ⊗ Δ[1] ⟶ EM m :=
  emAdd (fiberEval f y ≫ g) (fiberProj f y (pathStart Y) (pathEnd Y) ▷ Δ[1] ≫ K)

/-- A single lower coordinate works for all squares. Any pointed desuspension
of the squared correction agrees with the corresponding square of that
coordinate up to pointed homotopy. -/
theorem exists_corrected_squares (x : X _⦋0⦌) (hf : f.app _ x = y) {n : ℕ}
    (g : Y ⟶ EM (n + 1)) (hg : g.app _ y = zeroVertex (ZMod 2) (n + 1))
    (K : X ⊗ Δ[1] ⟶ EM (n + 1)) (h₀ : ι₀ ≫ K = f ≫ g) (h₁ : ι₁ ≫ K = emZero _)
    (hx : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) ≫ K = emZero _) :
    let v := fiberPoint f x y hf
    ∃ c : fiberOf f y (pathStart Y) (pathEnd Y) ⟶ EM n,
      c.app _ v = zeroVertex (ZMod 2) n ∧
      loopInclusion f x y hf ▷ Δ[1] ≫ correctedPath f y g K = loopEval y ≫ g ∧
      RelCylinder (loopSides v) (correctedPath f y g K) (loopCoboundary c) ∧
      ∀ i : ℕ, let J := correctedPath f y (g ≫ shiftedSq i n) (K ≫ shiftedSq i n)
               RelCylinder (loopSides v) J (loopCoboundary (c ≫ steenrodSq i n)) ∧
               ∀ b : fiberOf f y (pathStart Y) (pathEnd Y) ⟶ EM (n + i),
                 b.app _ v = zeroVertex (ZMod 2) (n + i) →
                 RelCylinder (loopSides v) J (loopCoboundary b) →
                 RelCylinder (.ofSimplex v) b (c ≫ steenrodSq i n) := by
  have he := fiber_paths_agree f x y hf g hg K h₀ h₁ hx
  obtain ⟨c, hc, h, hs⟩ := exists_square_desuspensions _ n _ _ he
  refine ⟨c, hc, fiber_corrected_restriction f x y hf g K hx, h, fun i => ?_⟩
  dsimp only [correctedPath]
  simp only [← Category.assoc (fiberEval f y),
    ← Category.assoc (fiberProj f y (pathStart Y) (pathEnd Y) ▷ Δ[1])]
  refine ⟨hs i, fun b hb hJ => ?_⟩
  exact desuspend_square _ i n _ _ c b hc hb h hJ (shiftedSq_add_of_eq _ i n _ _ he)

end HigherToposTheory.WielandTower

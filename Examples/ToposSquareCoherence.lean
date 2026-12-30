module

import HigherToposTheory.Chapter7.ToposSquareCoherence
import HigherToposTheory.Chapter7.CompactHausdorffProperGlobalSections

/-!
# Examples for the Vertical Prism Coherence in `rTop`

1. **Coherence of every prism.** For a prism `P : Δ[1] ⊗ Δ[2] ⟶ rTop.{u}`, the comparison
   isomorphism of the outer square is the vertical pasting of those of the upper and lower squares
   (`IsCoherentToposPrism P`), with no hypothesis on `P`.
2. **Vertical pasting of left adjointable squares.** In any prism in `rTop.{u}`, left
   adjointability of the upper and lower squares gives left adjointability of the outer square,
   without assuming the prism coherence.
3. **Grids.** The left prism of a grid `G : Δ[2] ⊗ Δ[2] ⟶ rTop.{u}` is coherent, so the left square
   of the outer rectangle of `G` is left adjointable once the left squares of the upper and lower
   rectangles are.
4. **HTT Proposition 7.3.1.6(4) with only the grid input.** The composite of a proper geometric
   morphism with an identity is proper, given only the grid input.
5. **Concrete prisms.** For the global sections geometric morphism `Γ : Shv(2^ℕ) ⟶ 𝒮` of the
   Cantor space, the prism whose horizontal edges are all `Γ` and the prism whose upper vertical
   edges are `Γ` (with a degenerate lower edge) are coherent. Their upper squares have `Γ` as top or
   left edge, so these prisms are not constant.
6. **A concrete grid.** The left square of the outer rectangle of the grid with horizontal edges `Γ`
   is left adjointable once those of its upper and lower rectangles are.
-/

open CategoryTheory MonoidalCategory HigherToposTheory HigherToposTheory.ProperGeometricMorphisms
  HigherToposTheory.ToposSquareCoherence
open scoped Simplicial

namespace ToposSquareCoherenceExamples

noncomputable section

universe u

/-- Every prism in `rTop.{u}` is coherent. -/
example (P : (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u}) : IsCoherentToposPrism P :=
  isCoherentToposPrism P

/-- Vertical pasting of left adjointable squares in `rTop.{u}`, with no coherence hypothesis. -/
example (P : (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u})
    (hTop : IsLeftAdjointableToposSquare (prismTopSquare P))
    (hBottom : IsLeftAdjointableToposSquare (prismBottomSquare P)) :
    IsLeftAdjointableToposSquare (prismOuterSquare P) :=
  isLeftAdjointableToposSquare_prismOuterSquare P (isCoherentToposPrism P) hTop hBottom

/-- In a grid, the left square of the outer rectangle is left adjointable once the left squares of
the upper and lower rectangles are. -/
example (G : (Δ[2] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u})
    (hTop : IsLeftAdjointableToposSquare (leftSquareInclusion ≫ gridTopRectangle G))
    (hBottom : IsLeftAdjointableToposSquare (leftSquareInclusion ≫ gridBottomRectangle G)) :
    IsLeftAdjointableToposSquare (leftSquareInclusion ≫ gridOuterRectangle G) := by
  rw [leftSquareInclusion_comp_gridTopRectangle] at hTop
  rw [leftSquareInclusion_comp_gridBottomRectangle] at hBottom
  rw [leftSquareInclusion_comp_gridOuterRectangle]
  exact isLeftAdjointableToposSquare_prismOuterSquare _ (toposPrismCoherence _) hTop hBottom

/-- HTT Proposition 7.3.1.6(4) for a composite with an identity, from properness of the factor and
the grid input only. -/
example {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsProperGeometricMorphism p)
    (hGrid : HasCompositionGrids p (identityGeometricMorphism p.targetTopos)) :
    IsProperGeometricMorphism (p.comp (identityGeometricMorphism p.targetTopos)) :=
  isProperGeometricMorphism_comp_of_hasCompositionGrids hp
    (isProperGeometricMorphism_id p.targetTopos) hGrid

/-! ### Concrete prisms built from a global sections geometric morphism -/

/-- The Cantor space `ℕ → Bool`, lifted to `Type 1`. -/
abbrev CantorSpace : Type 1 := ULift.{1} (ℕ → Bool)

/-- The global sections geometric morphism `Γ : Shv(2^ℕ) ⟶ 𝒮`. -/
abbrev cantorΓ :
    GeometricMorphism.{0, 1} (sheavesOfSpace CantorSpace spaces.{0} : SSet.{1}) spaces.{0} :=
  SheafToposProducts.sheafGlobalSectionsGeometricMorphism CantorSpace isInfinityTopos_spaces.{0}

/-- The prism `Δ[1] ⊗ Δ[2] ⟶ Δ[1] ⟶ rTop` whose horizontal edges are all `Γ`. -/
abbrev horizontalΓPrism : (Δ[1] : SSet.{2}) ⊗ Δ[2] ⟶ rTop.{0} :=
  CartesianMonoidalCategory.fst _ _ ≫ geometricMorphismEdge cantorΓ

/-- The prism `Δ[1] ⊗ Δ[2] ⟶ Δ[2] ⟶ Δ[1] ⟶ rTop` whose vertical edges `0 ⟶ 1` are `Γ` and whose
vertical edges `1 ⟶ 2` are degenerate. -/
abbrev verticalΓPrism : (Δ[1] : SSet.{2}) ⊗ Δ[2] ⟶ rTop.{0} :=
  CartesianMonoidalCategory.snd _ _ ≫ SSet.stdSimplex.σ (1 : Fin 2) ≫ geometricMorphismEdge cantorΓ

/-- The prism with horizontal edges `Γ` is coherent. -/
example : IsCoherentToposPrism horizontalΓPrism := isCoherentToposPrism _

/-- The prism with upper vertical edges `Γ` is coherent. -/
example : IsCoherentToposPrism verticalΓPrism := toposPrismCoherence _

/-- The top edge of the upper square of `horizontalΓPrism` is `Γ`. -/
example : squareTopEdge (prismTopSquare horizontalΓPrism) = geometricMorphismEdge cantorΓ := by
  simp [squareTopEdge, prismTopSquare, horizontalΓPrism]

/-- The left edge of the upper square of `verticalΓPrism` is `Γ`. -/
example : squareLeftEdge (prismTopSquare verticalΓPrism) = geometricMorphismEdge cantorΓ := by
  rw [squareLeftEdge, prismTopSquare, verticalΓPrism]
  have h : LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (Δ[1] : SSet.{2}) ≫ ((Δ[1] : SSet.{2}) ◁
      SSet.stdSimplex.δ (2 : Fin 3)) ≫ CartesianMonoidalCategory.snd _ _ ≫ SSet.stdSimplex.σ (1 : Fin 2) =
      𝟙 _ := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl
  rw [reassoc_of% h]

/-- The grid `Δ[2] ⊗ Δ[2] ⟶ Δ[2] ⟶ Δ[1] ⟶ rTop` with horizontal edges `Γ` (and degenerate
horizontal edges `1 ⟶ 2`): vertical pasting of left adjointable squares through its coherent left
prism. -/
example
    (hTop : IsLeftAdjointableToposSquare (leftSquareInclusion ≫ gridTopRectangle
      (CartesianMonoidalCategory.fst _ _ ≫ SSet.stdSimplex.σ (1 : Fin 2) ≫
        geometricMorphismEdge cantorΓ : (Δ[2] : SSet.{2}) ⊗ Δ[2] ⟶ rTop.{0})))
    (hBottom : IsLeftAdjointableToposSquare (leftSquareInclusion ≫ gridBottomRectangle
      (CartesianMonoidalCategory.fst _ _ ≫ SSet.stdSimplex.σ (1 : Fin 2) ≫
        geometricMorphismEdge cantorΓ : (Δ[2] : SSet.{2}) ⊗ Δ[2] ⟶ rTop.{0}))) :
    IsLeftAdjointableToposSquare (leftSquareInclusion ≫ gridOuterRectangle
      (CartesianMonoidalCategory.fst _ _ ≫ SSet.stdSimplex.σ (1 : Fin 2) ≫
        geometricMorphismEdge cantorΓ : (Δ[2] : SSet.{2}) ⊗ Δ[2] ⟶ rTop.{0})) := by
  rw [leftSquareInclusion_comp_gridTopRectangle] at hTop
  rw [leftSquareInclusion_comp_gridBottomRectangle] at hBottom
  rw [leftSquareInclusion_comp_gridOuterRectangle]
  exact isLeftAdjointableToposSquare_prismOuterSquare _ (isCoherentToposPrism _) hTop hBottom

end

end ToposSquareCoherenceExamples

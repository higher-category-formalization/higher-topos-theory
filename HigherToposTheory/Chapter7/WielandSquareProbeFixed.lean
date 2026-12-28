module

public import HigherToposTheory.Chapter7.WielandSquareProbeSphere
public import HigherToposTheory.Chapter7.WielandSquareProbeMissing
import HigherToposTheory.Chapter7.WielandSquareProbeCollapse

/-!
# Degeneracy of fixed shuffle faces

For the product test in HTT Warning 7.2.2.31, a fixed face misses a vertex
in one projection. That coordinate is constant by sphericity, so it suffices
to collapse a repeated vertex of the other projection.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.SquareProbe

variable {X Y : SSet.{0}}

/-- Every fixed face of the shuffle pairing is fixed by a noninjective endomorphism. -/
theorem fixed {x : X _⦋0⦌} {y : Y _⦋0⦌} {u : X _⦋2⦌} {v : Y _⦋2⦌}
    (hu : Spherical x u) (hv : Spherical y v) (i : Fin 6 × Fin 5) (hi : flip i = i) :
    ∃ θ : ⦋3⦌ ⟶ ⦋3⦌, ¬ Function.Injective θ.toOrderHom ∧
      (X ⊗ Y).map θ.op ((X ⊗ Y).δ i.2 (shuffle u v i.1)) =
        (X ⊗ Y).δ i.2 (shuffle u v i.1) := by
  have face : (X ⊗ Y).δ i.2 (shuffle u v i.1) =
      (X.map (SimplexCategory.δ i.2 ≫ L i.1).op u,
       Y.map (SimplexCategory.δ i.2 ≫ R i.1).op v) := by
    rw [op_comp, op_comp, X.map_comp, Y.map_comp]
    rfl
  rw [face]
  have stable {Z : SSet.{0}} (z : Z _⦋2⦌) {p : ⦋3⦌ ⟶ ⦋2⦌} {θ : ⦋3⦌ ⟶ ⦋3⦌}
      (he : θ ≫ p = p) : Z.map θ.op (Z.map p.op z) = Z.map p.op z := by
    rw [← types_comp_apply, ← Z.map_comp, ← op_comp, he]
  rcases missing i hi with hx | hy
  · obtain ⟨θ, hn, he⟩ := collapse (SimplexCategory.δ i.2 ≫ R i.1)
    exact ⟨θ, hn, Prod.ext (spherical_map hu _ hx θ) (stable v he)⟩
  · obtain ⟨θ, hn, he⟩ := collapse (SimplexCategory.δ i.2 ≫ L i.1)
    exact ⟨θ, hn, Prod.ext (stable u he) (spherical_map hv _ hy θ)⟩

end HigherToposTheory.WielandTower.SquareProbe

module

public import HigherToposTheory.Chapter7.WielandGridFacesData
public import HigherToposTheory.Chapter7.WielandGridPathSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

public section

open CategoryTheory MonoidalCategory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridFaces

open GridPath

variable {p q : ℕ}

/-- Deleting the marked vertex preserves the left projection and skips
the omitted vertex of the right simplex. -/
theorem projection {a : Grid p (q + 1)} {i} {b : Grid p q} {k} (h : Fits a i b k) :
    SimplexCategory.δ i ≫ left (p := p) a = left b ∧
    SimplexCategory.δ i ≫ right (p := p) a = right b ≫ SimplexCategory.δ k := by
  constructor
  · ext j : 3
    exact h.2.1 j
  · ext j : 3
    exact h.2.2 j

/-- The marked face of a shuffle is the shorter shuffle with the corresponding
face of the right simplex. -/
theorem face {X Y : SSet.{0}} (u : X _⦋p⦌) (v : Y _⦋q + 1⦌)
    {a : Grid p (q + 1)} {i} {b : Grid p q} {k} (h : Fits a i b k) :
    (X ⊗ Y).δ i (X.map (left a).op u, Y.map (right a).op v) =
      (X.map (left b).op u, Y.map (right b).op (Y.δ k v)) := by
  obtain ⟨hl, hr⟩ := projection h
  apply Prod.ext
  · exact (X.map_comp_apply (left a).op (SimplexCategory.δ i).op u).symm.trans
      (congrArg (fun f => X.map f.op u) hl)
  · exact (Y.map_comp_apply (right a).op (SimplexCategory.δ i).op v).symm.trans
      ((congrArg (fun f => Y.map f.op v) hr).trans
        (Y.map_comp_apply (SimplexCategory.δ k).op (right b).op v))

end HigherToposTheory.WielandTower.GridFaces

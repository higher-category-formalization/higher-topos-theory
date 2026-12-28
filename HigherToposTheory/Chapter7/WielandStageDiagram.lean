module

public import HigherToposTheory.Chapter7.WielandGeometricStage
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# The inverse diagram of geometric stages

The projections of successive mapping fibers define an inverse sequence.
Its distinguished vertices satisfy the compatibility needed to lift them to the limit.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

variable {M : UnstableModule} {t : ℕ} (S : ∀ s, GeometricStage M t s)
    (L : ∀ s, StageLink (S s) (S (s + 1)))

/-- The inverse sequence with the chosen stage projections as transition maps. -/
def stageDiagram : ℕᵒᵖ ⥤ SSet.{0} :=
  Functor.ofOpSequence (X := fun s => (S s).X) (fun s => (L s).p)

theorem stageDiagram_map (s : ℕ) :
    (stageDiagram S L).map (homOfLE (Nat.le_succ s)).op = (L s).p :=
  Functor.ofOpSequence_map_homOfLE_succ (X := fun i => (S i).X) (fun i => (L i).p) s

theorem stageDiagram_point (s : ℕ) :
    ((stageDiagram S L).map (homOfLE (Nat.le_succ s)).op).app _ (S (s + 1)).x = (S s).x := by
  rw [stageDiagram_map]
  exact (L s).point

end HigherToposTheory.WielandTower

module

public import HigherToposTheory.Chapter1.StrictRightMappingComposition

/-! # Regression checks for the equivariance obstruction -/
public section
open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial
open HigherToposTheory.StrictCompositeObstruction
open LeanFormalizations.Quasicategories

/-- The reversed edge is not flipped, even though it has the same two vertex
colors as the forbidden output: the order matters. -/
example : flip.app _ (edge 2 0) = edge 2 0 := by
  apply Prod.ext
  · rfl
  · funext e
    change (if (if _ then (2 : Fin 3) else 0) = 0 ∧ (if _ then (2 : Fin 3) else 0) = 2
      then !false else false) = false
    have h := e.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
    change e.toOrderHom 0 ≤ e.toOrderHom 1 at h
    change (if (if e.toOrderHom 0 = 0 then (2 : Fin 3) else 0) = 0 ∧
      (if e.toOrderHom 1 = 0 then (2 : Fin 3) else 0) = 2 then !false else false) = false
    generalize e.toOrderHom 0 = a at *
    generalize e.toOrderHom 1 = b at *
    fin_cases a <;> fin_cases b <;> first | decide | exact (False.elim ((by decide : ¬(1 : Fin 2) ≤ 0) h))

/-- Genuine compositions remain available when no natural choice is demanded. -/
example : Nonempty (SSet.Edge.CompStruct (coloredEdge 0 1) (coloredEdge 1 2)
    (coloredEdge 0 2)) := ⟨filledTriangle⟩

/-- Even a simplicial map is ruled out when the one automorphism square is imposed.
A constant simplicial map alone is not a counterexample to the obstruction. -/
example (c : rightMappingSpace (point 0) (point 1) ⊗ rightMappingSpace (point 1) (point 2) ⟶
    rightMappingSpace (point 0) (point 2)) : c ≫ actR 0 2 ≠ (actR 0 1 ⊗ₘ actR 1 2) ≫ c :=
  no_right_mapping_space_map c

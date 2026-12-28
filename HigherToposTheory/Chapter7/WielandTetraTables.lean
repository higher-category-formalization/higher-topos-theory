module

public import HigherToposTheory.Chapter7.WielandTetraBits

/-!
# Four-simplices for the tetrahedron relations

For HTT Warning 7.2.2.31, prescribe the six edges away from vertex zero
and take their coboundary. Each triangle then records the sum of its edges.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

private def edgeLabel (a b c d e f : ZMod 2) (i j : Fin 5) : ZMod 2 :=
  match i.val, j.val with
  | 1, 2 => a
  | 1, 3 => b
  | 1, 4 => c
  | 2, 3 => d
  | 2, 4 => e
  | 3, 4 => f
  | _, _ => 0

private theorem realizeTable (a b c d e f : ZMod 2) (rows : Fin 5 → Fin 4 → ZMod 2)
    (h : ∀ (i : Fin 5) (j : Fin 4),
      let v := fun k : Fin 3 => i.succAbove (j.succAbove k)
      let w := edgeLabel a b c d e f
      w (v 1) (v 2) + w (v 0) (v 2) + w (v 0) (v 1) = rows i j) :
    ∃ y : (EM 2) _⦋4⦌, ∀ i : Fin 5, tetraBits (tetraFace y i) = rows i := by
  let w := edgeLabel a b c d e f
  have diag : ∀ i, w i i = 0 := by
    intro i
    fin_cases i <;> rfl
  let l : (cochains (ZMod 2) 1) _⦋4⦌ :=
    ⟨fun θ => w (θ.toOrderHom 0) (θ.toOrderHom 1), by
      intro θ hn
      have he : θ.toOrderHom 0 = θ.toOrderHom 1 := by
        by_contra hne
        apply hn
        rw [SimplexCategory.mono_iff_injective]
        intro x y hxy
        fin_cases x <;> fin_cases y
        · rfl
        · exact (hne hxy).elim
        · exact (hne hxy.symm).elim
        · rfl
      exact (congrArg (w (θ.toOrderHom 0)) he.symm).trans (diag _)⟩
  refine ⟨(coboundaryToCocycles (ZMod 2) 1).app _ l, fun i => ?_⟩
  funext j
  change cobdry l.val (SimplexCategory.δ j ≫ SimplexCategory.δ i) = rows i j
  rw [cobdry_zmod2_apply, Fin.sum_univ_three]
  exact h i j

/-- The outer relation pairs the two alternating faces and the two full faces. -/
theorem tetra_table_outer :
    ∃ y : (EM 2) _⦋4⦌, ∀ i : Fin 5, tetraBits (tetraFace y i) =
      ![![1,1,1,1], ![1,0,1,0], ![1,0,1,0], ![1,1,1,1], ![1,0,0,1]] i := by
  apply realizeTable 1 0 1 0 1 0
  decide +kernel

/-- All five tetrahedra have all four triangle values equal to one. -/
theorem tetra_table_full :
    ∃ y : (EM 2) _⦋4⦌, ∀ i : Fin 5, tetraBits (tetraFace y i) =
      ![![1,1,1,1], ![1,1,1,1], ![1,1,1,1], ![1,1,1,1], ![1,1,1,1]] i := by
  apply realizeTable 1 1 1 1 1 1
  decide +kernel

/-- The two alternating patterns occur on opposite sides of the zero row. -/
theorem tetra_table_alt :
    ∃ y : (EM 2) _⦋4⦌, ∀ i : Fin 5, tetraBits (tetraFace y i) =
      ![![1,0,0,1], ![1,0,1,0], ![0,0,0,0], ![0,1,0,1], ![1,0,0,1]] i := by
  apply realizeTable 1 0 0 0 1 0
  decide +kernel

end HigherToposTheory.WielandTower

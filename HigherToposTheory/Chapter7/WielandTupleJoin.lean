module

public import HigherToposTheory.Chapter7.WielandTupleSquares

/-!
# Joining ordered height tuples

For the tensor calculation in the Wieland example, the first block carries
the polynomial labels and the second carries the Brown–Gitler labels.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

variable {a b D l : ℕ}

theorem mass_append (u : Fin a → ℕ) (v : Fin b → ℕ) :
    mass (Fin.append u v) = mass u + mass v := by
  unfold mass
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- Join two blocks of labels, adding their degrees. -/
def joinLevel (u : Level a D) (v : Level b l) : Level (a + b) (D + l) :=
  ⟨Fin.append u.val v.val, by rw [mass_append, u.property, v.property]⟩

/-- A square can reach a joined tuple exactly when it can reach both blocks. -/
theorem reaches_append_iff {u u' : Fin a → ℕ} {v v' : Fin b → ℕ} :
    Reaches (Fin.append u v) (Fin.append u' v') ↔ Reaches u u' ∧ Reaches v v' := by
  unfold Reaches
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right]

theorem joinLevel_injective :
    Function.Injective (fun p : Level a D × Level b l => joinLevel p.1 p.2) := by
  intro p q h
  have e : (p.1.val, p.2.val) = (q.1.val, q.2.val) :=
    (Fin.appendEquiv a b).injective (congrArg Subtype.val h)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

/-- Splitting at a prescribed label count determines the two block degrees. -/
theorem exists_append_mass (v : Fin (a + b) → ℕ) :
    ∃ u : Fin a → ℕ, ∃ w : Fin b → ℕ, Fin.append u w = v ∧ mass u + mass w = mass v := by
  obtain ⟨⟨u, w⟩, h⟩ := (Fin.appendEquiv a b).surjective v
  exact ⟨u, w, h, (mass_append u w).symm.trans (congrArg mass h)⟩

end HigherToposTheory.WielandUnstableSquares

module

public import HigherToposTheory.Chapter7.WielandReaderCycle
public import HigherToposTheory.Chapter7.WielandBinaryDifferential

/-!
# A common primitive for the two shuffle rows

Evaluating the chain prism on simplex generators gives a coboundary formula
before summing over a cycle. The same prism works for every closed input form.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis ShuffleWeight.Sum
open SimplicialEilenbergMacLane SimplicialSteenrod

variable {B : Nested complex} {m : SimplexCategory} {k n : ℕ}

/-- Evaluate the shifted operation in the total degree of the two rows. -/
noncomputable def prismForm (z : Obj (k+1)) (u : Form m n) (i : ℕ) : Form m i :=
  z.val m i ≫ ((T m).XIsoOfEq (show k+1+i = k+(i+1) by omega)).hom ≫ fourth u (k+(i+1))

/-- A single prism compares the two weighted rows on every simplex generator. -/
theorem OnCuts.rows_cobdry (hB : OnCuts B) (hf : Faces B) (p q : ℕ) :
    ∃ z : Obj (p+q+1), ∀ (m : SimplexCategory) (i n : ℕ) (u : Form m n),
      (K.obj m).d (n+1) n ≫ u = 0 → ∀ β : ⦋i+1⦌ ⟶ m,
      rowValue u β p q = cobdry (readLeaf (prismForm z u i)) β + rowValue u β q p := by
  obtain ⟨z, hz⟩ := hB.fixedPrism hf (show p ≤ p+q by omega)
  refine ⟨z, ?_⟩
  intro m i n u hu β
  have eval (a b : ℕ) : rowValue u β a b =
      ((prescribed B (a+b) a (1 : ZMod 2)).val m (i+1) ≫ fourth u (a+b+(i+1))) (leaf β) :=
    (hB.identical_cells (inDegree (X := K.obj m) u) β a b).symm
  have e := hz m i n u hu
  rw [show p+q-p = q by omega] at e
  rw [eval, eval, Nat.add_comm q p, ← readD]
  exact ConcreteCategory.congr_hom e (leaf β)

/-- The expanded rows differ by the sum over all faces, including both endpoints. -/
theorem OnCuts.fullRows_faces (hB : OnCuts B) (hf : Faces B) (p q : ℕ) :
    ∃ z : Obj (p+q+1), ∀ (m : SimplexCategory) (n b : ℕ) (u : Form m n),
      (K.obj m).d (n+1) n ≫ u = 0 → ∀ (h : p+q+b+2 = 3*n) (β : ⦋n+b+2⦌ ⟶ m),
      FourFace.fullRow h (fun l => u (leaf l)) β =
        (∑ j : Fin (n+b+3), prismForm z u (n+b+1) (leaf (SimplexCategory.δ j ≫ β))) +
        FourFace.fullRow (j := q) (l := p) (b := b) (by omega) (fun l => u (leaf l)) β := by
  obtain ⟨z, hz⟩ := hB.rows_cobdry hf p q
  refine ⟨z, ?_⟩
  intro m n b u hu h β
  have e := hz m (n+b+1) n u hu β
  rw [hB.rowValue_eq u h, hB.rowValue_eq u (p := q) (q := p) (b := b) (by omega),
    cobdry_zmod2_apply] at e
  exact e

end HigherToposTheory.WielandTower.FourOp.Specialize

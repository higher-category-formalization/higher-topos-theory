module

public import HigherToposTheory.Chapter7.WielandPermutationExt
public import HigherToposTheory.Chapter7.WielandPermutationClosure

/-!
# Permuting the four outputs of a simplex

The permutation of homogeneous tensors commutes with applying the same
simplex map in all four slots. This gives the components and naturality
needed to act on operations by postcomposition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet

namespace HigherToposTheory.WielandTower.FourOp.Permutation

open Exchange

/-- Permute the four normalized chain factors of a standard simplex. -/
noncomputable def output (g : S) (m : SimplexCategory) : T m ⟶ T m := perm (K.obj m) g

/-- The identity permutation fixes every output. -/
theorem oneOut (m : SimplexCategory) : output 1 m = 𝟙 _ :=
  Does.unique (spec 1) (fun _ => rfl)

/-- Left translation by `g * h` applies `h` first and then `g`. -/
theorem mulOut (g h : S) (m : SimplexCategory) :
    output (g * h) m = output h m ≫ output g m :=
  Does.unique (spec (g * h)) (compose (spec g) (spec h))

/-- Permuting outputs commutes with every simplex operator. -/
theorem natOut (g : S) {m l : SimplexCategory} (f : m ⟶ l) :
    Tmap f ≫ output g l = output g m ≫ Tmap f := by
  have mapQuad (x : Fin 4 → Elem (K.obj m)) :
      push (Tmap f) (quad x) = quad (fun i => push (K.map f) (x i)) := by
    unfold Tmap quad
    rw [mapPair, mapPair, mapPair]
  apply fourExt
  intro x
  unfold output
  rw [comp, comp, mapQuad, spec, spec, mapQuad]

end HigherToposTheory.WielandTower.FourOp.Permutation

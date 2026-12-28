module

public import HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Faces for the Alexander–Whitney differential

The differential of a product of degrees `p` and `q` is evaluated on a
`(p + q + 1)`-simplex. Keep this vertex numbering when taking the front
and back faces for the term in which the first factor is differentiated.
-/

@[expose] public section

open CategoryTheory HigherToposTheory.SimplicialSteenrod
open scoped Simplicial

namespace HigherToposTheory.WielandTower

/-- The first `p + 2` vertices, ending at the shared vertex `p + 1`. -/
def awFront (p q : ℕ) : ⦋p + 1⦌ ⟶ ⦋p + q + 1⦌ :=
  SimplexCategory.mkHom ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ h⟩

/-- The last `q + 1` vertices, starting at the shared vertex `p + 1`. -/
def awBack (p q : ℕ) : ⦋q⦌ ⟶ ⦋p + q + 1⦌ :=
  SimplexCategory.mkHom ⟨fun j ↦ ⟨p + 1 + j.val, by omega⟩,
    fun _ _ h ↦ Nat.add_le_add_left h (p + 1)⟩

/-- A vertex deleted before the shared vertex. -/
def awLeftIndex (p q : ℕ) (i : Fin (p + 1)) : Fin (p + q + 2) :=
  ⟨i.val, by omega⟩

/-- A vertex deleted at or after the shared vertex. -/
def awRightIndex (p q : ℕ) (j : Fin (q + 1)) : Fin (p + q + 2) :=
  ⟨p + 1 + j.val, by omega⟩

lemma awFront_eq (p q : ℕ) :
    awFront p q = frontFace (p + 1) q ≫ eqToHom (by congr 1; omega) := by
  apply SimplexCategory.Hom.ext
  rw [SimplexCategory.comp_toOrderHom, SimplexCategory.eqToHom_toOrderHom]
  rfl

lemma awBack_eq (p q : ℕ) :
    awBack p q = backFace (p + 1) q ≫ eqToHom (by congr 1; omega) := by
  apply SimplexCategory.Hom.ext
  rw [SimplexCategory.comp_toOrderHom, SimplexCategory.eqToHom_toOrderHom]
  rfl

end HigherToposTheory.WielandTower

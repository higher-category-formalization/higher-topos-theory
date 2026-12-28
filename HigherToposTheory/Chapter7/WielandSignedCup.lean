module

public import HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Signed overlap products

Each pair of faces contributes the sign of the shuffle of their exclusive
vertices. The two boundary terms below use the orders internal to the faces.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

/-- Count the second block's vertices before each vertex of the first block. -/
def crossings {α : Type*} [LinearOrder α] (X Y : Finset α) : ℕ :=
  ∑ x ∈ X, (Y.filter (· < x)).card

/-- Sign of the shuffle after omitting the overlap. -/
def faceSign {α : Type*} [LinearOrder α] (E O : Finset α) : ℤ :=
  (-1 : ℤ) ^ crossings (E \ O) (O \ E)

/-- The signed cup product reduces to the simplicial cup formula modulo two. -/
def signedCup {p q k N : ℕ} (hN : p + q = N + k) {m : SimplexCategory}
    (a : (⦋p⦌ ⟶ m) → ℤ) (b : (⦋q⦌ ⟶ m) → ℤ) (β : ⦋N⦌ ⟶ m) : ℤ :=
  ∑ I : Finset (Fin (N + 1)),
    if h : I.card = k + 1 ∧ (evenFaceSet I).card = p + 1 then
      faceSign (evenFaceSet I) (oddFaceSet I) *
        (a (faceOfFinset (evenFaceSet I) h.2 ≫ β) *
         b (faceOfFinset (oddFaceSet I) (card_oddFaceSet_of_card_evenFaceSet hN h.1 h.2) ≫ β))
    else 0

variable {n k N : ℕ} (hN : n + n = N + k) {m : SimplexCategory}
  (a : (⦋n⦌ ⟶ m) → ℤ) (β : ⦋N + 1⦌ ⟶ m)

/-- Boundary term from deleting a vertex of the even face. -/
def signedA (I : Finset (Fin (N + 2))) (v : Fin (N + 2)) : ℤ :=
  if h : (I.card = k + 1 ∧ (evenFaceSet I).card = n + 2) ∧ v ∈ evenFaceSet I then
    (faceSign (evenFaceSet I) (oddFaceSet I) * (-1 : ℤ) ^ rankBefore (evenFaceSet I) v) *
      (a (faceOfFinset ((evenFaceSet I).erase v)
        (by rw [Finset.card_erase_of_mem h.2, h.1.2]; omega) ≫ β) *
       a (faceOfFinset (oddFaceSet I)
        (card_oddFaceSet_of_card_evenFaceSet (p := n+1) (q := n) (k := k) (N := N+1)
          (by omega) h.1.1 h.1.2) ≫ β))
  else 0

/-- Boundary term from deleting a vertex of the odd face with the degree sign. -/
def signedB (I : Finset (Fin (N + 2))) (v : Fin (N + 2)) : ℤ :=
  if h : (I.card = k + 1 ∧ (evenFaceSet I).card = n + 1) ∧ v ∈ oddFaceSet I then
    have hO := card_oddFaceSet_of_card_evenFaceSet (p := n) (q := n+1) (k := k) (N := N+1)
      (by omega) h.1.1 h.1.2
    ((-1 : ℤ) ^ (n-k) * faceSign (evenFaceSet I) (oddFaceSet I) *
      (-1 : ℤ) ^ rankBefore (oddFaceSet I) v) *
      (a (faceOfFinset (evenFaceSet I) h.1.2 ≫ β) *
       a (faceOfFinset ((oddFaceSet I).erase v)
         (by rw [Finset.card_erase_of_mem h.2, hO]; omega) ≫ β))
  else 0

end HigherToposTheory.WielandTower

module

public import HigherToposTheory.Chapter7.WielandFourBase

/-!
# Reading a cochain on a lifted face

The increasing enumeration of a lifted face is the composite of the
two increasing enumerations. This identifies each factor of a four-face
summand with the corresponding factor of the inner cup product.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourFace

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {n p N : ℕ} {m : SimplexCategory}

/-- Lifting a face preserves its number of vertices. -/
theorem liftFace_card (S : Face N) (h : S.card = p+1) (U : Face p) :
    (liftFace S h U).card = U.card :=
  Finset.card_map (S.orderEmbOfFin h).toEmbedding

/-- Reading a lifted face agrees with restricting first to the outer face
and then to the inner face. -/
theorem readLeaf (a : Co n m) (β : ⦋N⦌ ⟶ m)
    (S : Face N) (h : S.card = p+1) (U : Face p) (hu : U.card = n+1) :
    leaf a β (liftFace S h U) = a (faceOfFinset U hu ≫ faceOfFinset S h ≫ β) := by
  have hc := (liftFace_card S h U).trans hu
  have he : (U.orderEmbOfFin hu).trans (S.orderEmbOfFin h) =
      (liftFace S h U).orderEmbOfFin hc := by
    apply Finset.orderEmbOfFin_unique'
    exact fun i => Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem U hu i, rfl⟩
  have hf : faceOfFinset U hu ≫ faceOfFinset S h = faceOfFinset (liftFace S h U) hc := by
    ext i
    exact congrArg (fun e : Fin (n+1) ↪o Fin (N+1) => (e i).val) he
  rw [leaf, dite_eq_left hc, ← hf, Category.assoc]

end HigherToposTheory.WielandTower.FourFace

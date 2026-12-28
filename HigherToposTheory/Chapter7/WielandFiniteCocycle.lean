module

public import HigherToposTheory.Foundations.SimplicialEilenbergMacLane

/-!
# Degreewise finiteness of simplicial Eilenberg–MacLane spaces

In a product of these spaces, only factors of degree at most the simplex
dimension can contribute a choice of simplex.
-/

public section

open CategoryTheory
open HigherToposTheory.SimplicialEilenbergMacLane

namespace HigherToposTheory.WielandTower

/-- A cocycle is determined by its values on the finitely many simplex maps. -/
theorem finite_cocycles (A : Type) [AddCommGroup A] [Finite A] (m : ℕ)
    (k : SimplexCategoryᵒᵖ) : Finite ((cocycles A m : SSet.{0}).obj k) :=
  Finite.of_injective (fun c ↦ c.1.1) (fun _ _ h ↦ Subtype.ext (Subtype.ext h))

/-- Below degree `m`, any two simplices of `K(A, m)` agree. -/
theorem subsingleton_cocycles (A : Type) [AddCommGroup A] (m : ℕ)
    (k : SimplexCategoryᵒᵖ) (h : k.unop.len < m) :
    Subsingleton ((cocycles A m : SSet.{0}).obj k) :=
  subsingleton_cocycles_obj (A := A) h

end HigherToposTheory.WielandTower

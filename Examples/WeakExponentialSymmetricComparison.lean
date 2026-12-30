module

import HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricComparison

/-!
Two lifts of the opposed original product through the right endpoint of the
paired adjunctions of `C.op` are joined, on the entire original parameter,
by a single paired family over `C ⊗ coherentIso`. Its unit family restricts
to the unit families of both lifts.
-/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory SSet
open HigherToposTheory HigherToposTheory.AdjointFunctorCategories
open HigherToposTheory.WeakExponentialLimit
open scoped Simplicial

universe u

variable {C : SSet.{u}} [C.Quasicategory] {mul : C ⊗ C ⟶ C} (P : ProductAdjointFamily mul)

local instance : C.op.Quasicategory := quasicategory_op

example (q q' : C ⟶ Paired C.op C.op)
    (hq : q ≫ rightEndpoint C.op C.op = P.opposedProductRight)
    (hq' : q' ≫ rightEndpoint C.op C.op = P.opposedProductRight) :
    ∃ G : C ⊗ coherentIso.{u} ⟶ Paired C.op C.op,
      coherentEndpoint C coherentIso.x₀ ≫ G = q ∧ coherentEndpoint C coherentIso.x₁ ≫ G = q' ∧
        (familyOfPairedMap G).restrict (coherentEndpoint C coherentIso.x₀) = familyOfPairedMap q ∧
        (familyOfPairedMap G).restrict (coherentEndpoint C coherentIso.x₁) = familyOfPairedMap q' := by
  let H := fst C coherentIso.{u} ≫ P.opposedProductRight
  have hH (x : coherentIso.{u} _⦋0⦌) : coherentEndpoint C x ≫ H = P.opposedProductRight := by
    simp only [H, coherentEndpoint, ← Category.assoc, lift_fst, Category.id_comp]
  obtain ⟨G, -, hG₀, hG₁⟩ :=
    exists_pairedHomotopy_of_rightHomotopy q q' H ((hH _).trans hq.symm) ((hH _).trans hq'.symm)
  exact ⟨G, hG₀, hG₁, by rw [familyOfPairedMap_restrict, hG₀],
    by rw [familyOfPairedMap_restrict, hG₁]⟩

/-- The opposed product endpoint has the literal opposed product as its
right family on the entire parameter. -/
example : rightFamily P.opposedProductRight = opposedProduct mul :=
  P.rightFamily_opposedProductRight

module

import HigherToposTheory.Chapter5.ProductJoinPushout

/-!
With `K = Δ¹` and `A = B = Δ⁰`, the two vertices over the right join point
are distinct in `K × (A ⋆ B)`. The original collapse sends both to the right
join point, and the map out of the actual pushout has that same value.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open HigherToposTheory
open scoped Simplicial

namespace ProductJoinPushoutExample

noncomputable section

private abbrev K : SSet := Δ[1]
private abbrev P : SSet := Δ[0]

private def rightVertex (i : Fin 2) : P ⟶ K ⊗ P :=
  lift (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) (𝟙 P)

private def beforeCollapse (i : Fin 2) : P ⟶ K ⊗ simplicialJoin P P :=
  rightVertex i ≫ (K ◁ simplicialJoinInr P P)

example : beforeCollapse 0 ≠ beforeCollapse 1 := by
  intro h
  have h' := congrArg (· ≫ fst K (simplicialJoin P P)) h
  simp only [beforeCollapse, Category.assoc, whiskerLeft_fst, rightVertex, lift_fst] at h'
  have he := congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0)
    (SSet.stdSimplex.map_injective h')
  exact (by decide : (0 : Fin 2) ≠ 1) he

private theorem collapse_rightVertex (i : Fin 2) :
    beforeCollapse i ≫ productJoinCollapse K P P = simplicialJoinInr (K ⊗ P) P := by
  rw [beforeCollapse, Category.assoc, productJoinCollapse_inr, rightVertex, lift_snd_assoc,
    Category.id_comp]

example (i : Fin 2) :
    beforeCollapse i ≫ productJoinCollapse K P P = simplicialJoinInr (K ⊗ P) P :=
  collapse_rightVertex i

example (i : Fin 2) :
    beforeCollapse i ≫ pushout.inl (K ◁ simplicialJoinInr P P) (snd K P) ≫
      productJoinPushoutComparison K P P = simplicialJoinInr (K ⊗ P) P := by
  rw [inl_productJoinPushoutComparison, collapse_rightVertex]

example :
    SSet.categoricalEquivalences (productJoinPushoutComparison K P P) :=
  categoricalEquivalences_productJoinPushoutComparison K P P

end

end ProductJoinPushoutExample

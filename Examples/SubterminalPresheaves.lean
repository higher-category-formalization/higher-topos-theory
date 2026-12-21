import HigherToposTheory.Chapter6.SubterminalPresheaves

/-!
The proper sieve on Δ[2] spanned by the first two vertices contains its
nonconstant first edge. Its characteristic presheaf has the point at
each of those vertices and the empty space at the third.
-/

open CategoryTheory Opposite SSet HigherToposTheory HigherToposTheory.presheaves
open scoped Simplicial

namespace HigherToposTheory.Examples.SubterminalPresheaves

noncomputable section

private abbrev C := (Δ[2] : SSet.{0})
private local instance : C.Quasicategory := quasicategory_stdSimplex 2

private abbrev vertex (i : Fin 3) : C _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private def χ : C ⟶ (Δ[1] : SSet.{0}) :=
  stdSimplex.map (SimplexCategory.Hom.mk
    ⟨fun i ↦ if i = 2 then 1 else 0, by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | decide
        | exact ((by decide : ¬ (2 : Fin 3) ≤ 0) hij).elim
        | exact ((by decide : ¬ (2 : Fin 3) ≤ 1) hij).elim⟩)

private def sieve : InfinitySieve C := (InfinitySieve.charMapEquiv C).symm χ

private theorem support_iff (i : Fin 3) :
    sieve.obj (HomotopyCategory.mk (vertex i)) ↔ i ≠ 2 := by
  change stdSimplex.obj₀Equiv (χ.app (op ⦋0⦌) (vertex i)) = 0 ↔ i ≠ 2
  fin_cases i <;> decide

private def firstEdge : (Δ[1] : SSet.{0}) ⟶ C := stdSimplex.δ (2 : Fin 3)

theorem moving_supported_edge :
    edgeVertex firstEdge 0 ≠ edgeVertex firstEdge 1 ∧
      sieve.obj (HomotopyCategory.mk (edgeVertex firstEdge 0)) ∧
      sieve.obj (HomotopyCategory.mk (edgeVertex firstEdge 1)) ∧
      ¬ sieve.obj (HomotopyCategory.mk (vertex 2)) := by
  change vertex 0 ≠ vertex 1 ∧
    sieve.obj (HomotopyCategory.mk (vertex 0)) ∧
    sieve.obj (HomotopyCategory.mk (vertex 1)) ∧ _
  exact ⟨fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective h),
    (support_iff 0).2 (by decide), (support_iff 1).2 (by decide),
    fun h ↦ (support_iff 2).1 h rfl⟩

theorem characteristic_presheaf_values :
    kanValue (ofSieve sieve) (vertex 0) = onePointSpace ∧
      kanValue (ofSieve sieve) (vertex 1) = onePointSpace ∧
      kanValue (ofSieve sieve) (vertex 2) = emptySpace := by
  rw [kanValue_ofSieve, kanValue_ofSieve, kanValue_ofSieve,
    ite_eq_left ((support_iff 0).2 (by decide)), ite_eq_left ((support_iff 1).2 (by decide)),
    ite_eq_right (fun h ↦ (support_iff 2).1 h rfl)]
  exact ⟨rfl, rfl, rfl⟩

theorem actual_support_of_characteristic_presheaf (i : Fin 3) :
    Nonempty ((kanValue (ofSieve sieve) (vertex i)).obj _⦋0⦌) ↔ i ≠ 2 := by
  rw [← supportSieve_obj_mk, supportSieve_ofSieve]
  exact support_iff i

private abbrev classify := subterminalPresheafClassesEquivSieve C

theorem characteristic_presheaf_and_support :
    classify.symm sieve =
      subterminalPresheafClass (ofSieve sieve) (ofSieve_isTruncatedObject sieve) ∧
      classify (subterminalPresheafClass (ofSieve sieve) (ofSieve_isTruncatedObject sieve)) = sieve ∧
      classify.symm (supportSieve (ofSieve sieve)) =
        subterminalPresheafClass (ofSieve sieve) (ofSieve_isTruncatedObject sieve) := by
  refine ⟨subterminalPresheafClassesEquivSieve_symm_apply _, ?_, ?_⟩
  · rw [← subterminalPresheafClassesEquivSieve_symm_apply]
    exact classify.apply_symm_apply sieve
  · rw [← subterminalPresheafClassesEquivSieve_apply _ (ofSieve_isTruncatedObject sieve)]
    exact classify.symm_apply_apply _

end

end HigherToposTheory.Examples.SubterminalPresheaves

import HigherToposTheory

/-! The two endpoints of the actual Book projection in HTT 1.2.12.3. -/

open CategoryTheory Limits HigherToposTheory SSet
open scoped Simplicial
open LeanFormalizations

universe u

namespace StrongFinalityTests

example {C : SSet.{u}} (y : C _⦋0⦌) :
    Quasicategories.IsFinal C y ↔
      ∀ n : ℕ, HasLiftingProperty (boundary n).ι
        (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) :=
  (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection y).trans
    (trivialKanFibrations_iff _)

private abbrev vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private abbrev point (i : Fin 2) := (SSet.const (vertex.{u} i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])

example (n : ℕ) :
    HasLiftingProperty (boundary n).ι (simplicialOvercategoryProjection (point.{u} 1)) :=
  (trivialKanFibrations_iff _).mp
    ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).mp
      Quasicategories.isFinal_stdSimplexOne_one) n

-- Even the empty boundary cannot lift over vertex 1 for the slice at 0.
-- A putative lift would give a descending edge of the ordered simplex.
example : ¬ HasLiftingProperty (boundary 0).ι
    (simplicialOvercategoryProjection (point.{u} 0)) := by
  intro h
  have init : IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  let sq : CommSq (init.to _) (boundary 0).ι
      (simplicialOvercategoryProjection (point.{u} 0)) (point 1) := ⟨init.hom_ext _ _⟩
  obtain ⟨l⟩ := (h.sq_hasLift sq).exists_lift
  let q := Quasicategories.leftJoinExtensionsProjection (point.{u} 0)
  let v : (Δ[0] : SSet.{u}) ⟶ Quasicategories.rightMappingSpace (vertex 1) (vertex 0) :=
    (Quasicategories.homFiberAtVertexEquiv q (vertex 1)).symm
      ⟨l.l ≫ (simplicialOvercategoryIsoShared (point 0)).hom, by
        rw [Category.assoc, simplicialOvercategoryIsoShared_projection]
        exact l.fac_right⟩
  obtain ⟨edge, src, tgt⟩ := Quasicategories.rightMappingSpaceVertexEquiv _ _ (yonedaEquiv v)
  let e : (Δ[1] : SSet.{u}) _⦋1⦌ := edge
  have hs : e 0 = 1 := congrArg (fun z : Δ[1] _⦋0⦌ => z 0) src
  have ht : e 1 = 0 := congrArg (fun z : Δ[1] _⦋0⦌ => z 0) tgt
  have le : e 0 ≤ e 1 := stdSimplex.monotone_apply e (by decide : (0 : Fin 2) ≤ 1)
  rw [hs, ht] at le
  exact absurd le (by decide)

#print axioms HigherToposTheory.isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection

end StrongFinalityTests

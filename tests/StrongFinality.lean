import HigherToposTheory

/-! The Book projection and its strict fibers in HTT 1.2.12.3–4. -/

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

private theorem noDescendingVertex
    (v : (Quasicategories.rightMappingSpace (vertex.{u} 1) (vertex 0)) _⦋0⦌) : False := by
  obtain ⟨edge, src, tgt⟩ := Quasicategories.rightMappingSpaceVertexEquiv _ _ v
  let e : (Δ[1] : SSet.{u}) _⦋1⦌ := edge
  have hs : e 0 = 1 := congrArg (fun z : Δ[1] _⦋0⦌ => z 0) src
  have ht : e 1 = 0 := congrArg (fun z : Δ[1] _⦋0⦌ => z 0) tgt
  have le : e 0 ≤ e 1 := stdSimplex.monotone_apply e (by decide : (0 : Fin 2) ≤ 1)
  rw [hs, ht] at le
  exact absurd le (by decide)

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
  exact noDescendingVertex (yonedaEquiv v)

-- HTT 1.2.12.4 in both directions at the public import.
example {C : SSet.{u}} [C.Quasicategory] (y : C _⦋0⦌)
    (h : Quasicategories.IsFinal C y) (x : C _⦋0⦌) :
    trivialKanFibrations (terminal.from (rightMappingSpace x y)) :=
  (trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace y).mp
    ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection y).mp h) x

example {C : SSet.{u}} [C.Quasicategory] (y : C _⦋0⦌)
    (h : ∀ x : C _⦋0⦌, trivialKanFibrations (terminal.from (rightMappingSpace x y))) :
    Quasicategories.IsFinal C y :=
  (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection y).mpr
    ((trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace y).mpr h)

-- Transfer horn fillers along the standard simplex / nerve isomorphism
-- as in LeanFormalizations.Quasicategories.RightMappingSpaceFinality.
local instance : SSet.Quasicategory (Δ[1] : SSet.{u}) := by
  let e := SSet.stdSimplex.isoNerve.{u} 1
  constructor
  intro n i f hi hn
  obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling hi hn (f ≫ e.hom)
  exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg]; simp⟩

example (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    trivialKanFibrations (terminal.from (rightMappingSpace x (vertex 1))) :=
  (trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace _).mp
    ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).mp
      Quasicategories.isFinal_stdSimplexOne_one) x

-- The empty boundary at the terminal point would lift to a vertex in
-- the actual Book fiber from 1 to 0.
example : ¬ ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌,
    trivialKanFibrations (terminal.from (rightMappingSpace x (vertex 0))) := by
  intro h
  let M := rightMappingSpace (vertex.{u} 1) (vertex 0)
  have init : IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  let sq : CommSq (init.to M) (boundary 0).ι (terminal.from M) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  obtain ⟨l⟩ := (((trivialKanFibrations_iff _).mp (h (vertex 1)) 0).sq_hasLift sq).exists_lift
  exact noDescendingVertex (yonedaEquiv (l.l ≫ (rightMappingSpaceIso _ _).hom))

#print axioms HigherToposTheory.trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace
#print axioms HigherToposTheory.isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection

end StrongFinalityTests

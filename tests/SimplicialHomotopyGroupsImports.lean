module

import HigherToposTheory.Foundations.SimplicialHomotopyGroups
import HigherToposTheory.Foundations.HomotopyAdditionTheorem
import HigherToposTheory.Foundations.SimplicialHomotopyInvariance
import HigherToposTheory.Foundations.SimplicialHomotopyFibration
import HigherToposTheory.Foundations.SimplicialHomotopyExactSequence

/-!
Narrow-import witnesses for the simplicial homotopy groups of Kan complexes: the group and
abelian group structures are found by instance search through the module import, and the
public names stay available.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

universe u

namespace SimplicialHomotopyGroupsImportTests

noncomputable section

/-- `π₁` of a Kan complex is a group. -/
example (X : SSet.{u}) [KanComplex X] (x : X _⦋0⦌) :
    Group (SimplicialHomotopyGroup X 1 x) := inferInstance

/-- `π₃` of a Kan complex is an abelian group. -/
example (X : SSet.{u}) [KanComplex X] (x : X _⦋0⦌) :
    CommGroup (SimplicialHomotopyGroup X 3 x) := inferInstance

example : List Lean.Name :=
  [``SimplicialHomotopyGroup, ``SimplicialHomotopyGroup.mk, ``SimplicialHomotopyGroup.mk_eq_mk_iff,
    ``SimplicialHomotopyGroup.mk_mul_mk_eq_iff, ``SimplicialHomotopyGroup.mk_mul_mk_of_mulStruct,
    ``SimplicialHomotopyGroup.instGroup, ``SimplicialHomotopyGroup.instCommGroup,
    ``SimplicialHomotopyGroup.map, ``SimplicialHomotopyGroup.map_id,
    ``SimplicialHomotopyGroup.map_comp, ``SimplicialHomotopyGroup.mapMonoidHom,
    ``SimplicialHomotopyGroup.Window.exists_fill,
    ``SimplicialHomotopyGroup.mk_eq_mk_of_mulStruct₀_of_mulStruct₁,
    ``SimplicialHomotopyGroup.mk_mul_mk_eq_of_window,
    ``SimplicialHomotopyGroup.homotopyAddition_two,
    ``SimplicialHomotopyGroup.homotopyAddition_three,
    ``SimplicialHomotopyGroup.homotopyAddition,
    ``SimplicialHomotopyGroup.exists_of_homotopyAddition,
    ``SimplicialHomotopyGroup.homotopyAddition_iff,
    ``SimplicialHomotopyGroup.Realizes.of_table,
    ``SimplicialHomotopyGroup.HomotopyAddition.Window.fill,
    ``SimplicialHomotopyGroup.HomotopyAddition.Window.push,
    ``SimplicialHomotopyGroup.HomotopyAddition.mk_mul_mk_of_mulStruct_at,
    ``SimplicialHomotopyGroup.mk_eq_mk_of_relStruct_at,
    ``SimplicialHomotopyGroup.mk_eq_mk_of_homotopy,
    ``SimplicialHomotopyGroup.ofHomotopyClass_surjective,
    ``SimplicialHomotopyGroup.map_eq_map_of_homotopy,
    ``SimplicialHomotopyGroup.map_bijective_of_homotopyEquiv,
    ``SimplicialHomotopyGroup.fiber, ``SimplicialHomotopyGroup.instKanComplexFiber,
    ``SimplicialHomotopyGroup.exists_map_fiber_iff,
    ``SimplicialHomotopyGroup.kanComplex_of_fibration,
    ``SimplicialHomotopyGroup.BoundaryLift, ``SimplicialHomotopyGroup.BoundaryLift.nonempty,
    ``SimplicialHomotopyGroup.BoundaryLift.mk_face_eq, ``SimplicialHomotopyGroup.boundaryMap,
    ``SimplicialHomotopyGroup.boundaryMap_mk, ``SimplicialHomotopyGroup.boundaryMap_mul,
    ``SimplicialHomotopyGroup.boundaryMonoidHom,
    ``SimplicialHomotopyGroup.nonempty_relStruct_of_mk_eq,
    ``SimplicialHomotopyGroup.exists_δ_zero_of_mk_eq_one,
    ``SimplicialHomotopyGroup.exists_map_fiber_iff',
    ``SimplicialHomotopyGroup.map_fiber_ι_eq_one_iff,
    ``SimplicialHomotopyGroup.boundaryMap_eq_one_iff]

open SSet.modelCategoryQuillen in
/-- The boundary map `π₂(B, b) → π₁(p⁻¹(b), e)` of a Kan fibration is a group homomorphism. -/
example {E B : SSet.{u}} (p : E ⟶ B) [HomotopicalAlgebra.Fibration p] [KanComplex B]
    (e : E _⦋0⦌) :
    SimplicialHomotopyGroup B 2 (p.app _ e) →*
      SimplicialHomotopyGroup (SimplicialHomotopyGroup.fiber p (p.app _ e) : SSet.{u}) 1
        (SimplicialHomotopyGroup.fiberPt (p := p) rfl) :=
  SimplicialHomotopyGroup.boundaryMonoidHom rfl

open SSet.modelCategoryQuillen in
/-- The fiber of a Kan fibration is a Kan complex, so its `π₁` is a group. -/
example {E B : SSet.{u}} (p : E ⟶ B) [HomotopicalAlgebra.Fibration p] (b : B _⦋0⦌)
    (x : (SimplicialHomotopyGroup.fiber p b : SSet.{u}) _⦋0⦌) :
    Group (SimplicialHomotopyGroup (SimplicialHomotopyGroup.fiber p b : SSet.{u}) 1 x) :=
  inferInstance

/-- A homotopy `Δ[2] ⊗ Δ[1] ⟶ X` relative to `∂Δ[2]` identifies classes in `π₂`. -/
example (X : SSet.{u}) [KanComplex X] (x : X _⦋0⦌) (p q : X.PtSimplex 2 x)
    (H : RelativeMorphism.Homotopy p q) :
    SimplicialHomotopyGroup.mk p = SimplicialHomotopyGroup.mk q :=
  SimplicialHomotopyGroup.mk_eq_mk_of_homotopy H

/-- The homotopy addition theorem in dimension `4`: a `5`-simplex with pointed faces. -/
example (X : SSet.{u}) [KanComplex X] (x : X _⦋0⦌) (σ : Δ[5] ⟶ X)
    (a : Fin 6 → X.PtSimplex 4 x) (h : ∀ i, stdSimplex.δ i ≫ σ = (a i).map) :
    ∏ i, SimplicialHomotopyGroup.mk (a i) ^ ((-1 : ℤ) ^ (i : ℕ)) = 1 :=
  SimplicialHomotopyGroup.homotopyAddition σ a h

/-- Its converse: a sphere `∂Δ[3] → X` of pointed `2`-simplices whose alternating sum of
classes vanishes extends to a `3`-simplex. -/
example (X : SSet.{u}) [KanComplex X] (x : X _⦋0⦌) (a : Fin 4 → X.PtSimplex 2 x)
    (h : ∏ i, SimplicialHomotopyGroup.mk (a i) ^ ((-1 : ℤ) ^ (i : ℕ)) = 1) :
    ∃ σ : Δ[3] ⟶ X, ∀ i, stdSimplex.δ i ≫ σ = (a i).map :=
  SimplicialHomotopyGroup.exists_of_homotopyAddition a h

open SSet.modelCategoryQuillen in
/-- The `π₀` tail of the long exact sequence: a vertex of the fiber becomes connected to `e` in
`E` iff it is hit by the boundary map from `π₁(B)`. -/
example {E B : SSet.{u}} (p : E ⟶ B) [HomotopicalAlgebra.Fibration p] [KanComplex B]
    (e : E _⦋0⦌)
    (s : SimplicialHomotopyGroup (SimplicialHomotopyGroup.fiber p (p.app _ e) : SSet.{u}) 0
      (SimplicialHomotopyGroup.fiberPt (p := p) rfl)) :
    SimplicialHomotopyGroup.map (SimplicialHomotopyGroup.fiber p (p.app _ e)).ι e
        (SimplicialHomotopyGroup.fiber_ι_app_fiberPt rfl) s = 1 ↔
      ∃ g : SimplicialHomotopyGroup B 1 (p.app _ e),
        SimplicialHomotopyGroup.boundaryMap rfl g = s :=
  SimplicialHomotopyGroup.map_fiber_ι_eq_one_iff rfl s

end

end SimplicialHomotopyGroupsImportTests

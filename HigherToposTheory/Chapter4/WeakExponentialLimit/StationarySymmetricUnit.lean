module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.StationaryUnitReadback
public import HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricUnitCounit

/-!
# The symmetric unit for the prescribed opposite exponential

relative to the vertices. This keeps the actual transposes at identities
while producing a transformation on the entire quasicategory with the
specified source and target functors.
quasicategory with the specified source and target functors.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit.ProductAdjointFamily

variable {C : SSet.{u}} [C.Quasicategory] {mul : C ⊗ C ⟶ C}

local instance : C.op.Quasicategory := quasicategory_op

/-- The global unit has the exact identity labels of the descended end.
At each object the original evaluation transposes to the identity, and its
transport along the given interchange transposes to the unit component.
The entire twisted cylinder is compared to the end over the original base. -/
theorem exists_stationary_symmetricUnit (F : ProductAdjointFamily mul) (x : C _⦋0⦌)
    (c : CartesianProductInterchange mul) :
    let R := F.exponential x
    let L := oppositeExponential R
    ∃ η : AdjunctionUnitTransformation L R, η.IsUnit ∧
      (∀ a, F.SymmetricUnitTriangles x c a (η.component a).edge) ∧
      ∃ (t : Δ[0] ⟶ comparisonEnd (𝟙 C) (L ≫ R))
        (s : twistedArrow C ⟶ twistedArrow C)
        (hz : s ≫ twistedArrowSource C = twistedArrowSource C ≫ 𝟙 C)
        (he : s ≫ twistedArrowTarget C = twistedArrowTarget C ≫ opFunctor.map (L ≫ R)),
        (∀ a, (η.component a).edge = MappingEnd.edgeAt t (Edge.id a).edge) ∧
        mappingEndPoint s hz he = t ∧ ∃ H, IsCutNormalization s H ∧
          twistedCylinder η.h = ι₀ ≫ H ∧
          twistedArrowMap (C.skeleton 1).ι ▷ Δ[1] ≫ H =
            fst _ _ ≫ twistedArrowMap (C.skeleton 1).ι ≫ s := by
  intro R L
  obtain ⟨t, ht⟩ := F.exists_symmetricUnitEnd_triangles x c
  obtain ⟨η, hu, hη, s, hz, he, hs⟩ := exists_stationary_unit L R t
    (fun a ↦ F.pointwise_of_symmetricUnitTriangles x c a _ (ht a))
  refine ⟨η, hu, fun a ↦ ?_, t, s, hz, he, hη, hs⟩
  rw [hη]
  exact ht a

/-- Contravariant exponentiation is adjoint to its own opposite, with no
restriction on the ambient quasicategory beyond the supplied family and
coherent interchange. -/
theorem symmetricAdjunction (F : ProductAdjointFamily mul) (x : C _⦋0⦌)
    (c : CartesianProductInterchange mul) :
    IsQuasicategoryLeftAdjoint (oppositeExponential (F.exponential x)) (F.exponential x) := by
  obtain ⟨η, hu, _⟩ := F.exists_stationary_symmetricUnit x c
  exact (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η, hu⟩

end HigherToposTheory.WeakExponentialLimit.ProductAdjointFamily

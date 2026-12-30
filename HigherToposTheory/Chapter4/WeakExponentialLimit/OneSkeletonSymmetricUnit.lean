module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.OneSkeletonUnit
public import HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricUnitCounit

/-!
# Agreement with the prescribed opposite exponential on the one-skeleton

Apply the relative unit construction to the descended symmetric end. Keep
both transposition triangles at each label, so the unit of the extending
adjunction still compares to the original paired units via interchange.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit.ProductAdjointFamily

variable {C : SSet.{u}} [C.Quasicategory] {mul : C ⊗ C ⟶ C}

local instance : C.op.Quasicategory := quasicategory_op
local notation "tw" => Functor.whiskerLeft twistedArrowOrdinal.op

/-- The extending left adjoint agrees with the specified opposite exponential
on every edge. The restriction of its actual unit cylinder realizes a single
normalization of the descended end, stationary on all vertices. -/
theorem exists_oneSkeleton_symmetricUnit (F : ProductAdjointFamily mul) (x : C _⦋0⦌)
    (c : CartesianProductInterchange mul) :
    let R := F.exponential x
    let L := oppositeExponential R
    let j := (C.skeleton 2).ι
    ∃ (G : C ⟶ C.op) (η : AdjunctionUnitTransformation G R),
      IsQuasicategoryLeftAdjoint G R ∧ η.IsUnit ∧ j ≫ G = j ≫ L ∧
      (∀ a, F.SymmetricUnitTriangles x c a (η.component a).edge) ∧
      ∃ (t : Δ[0] ⟶ comparisonEnd (𝟙 C) (L ≫ R))
        (s : twistedArrow C ⟶ twistedArrow C)
        (hz : s ≫ twistedArrowSource C = twistedArrowSource C ≫ 𝟙 C)
        (he : s ≫ twistedArrowTarget C = twistedArrowTarget C ≫ opFunctor.map (L ≫ R)),
        (∀ a, (η.component a).edge = MappingEnd.edgeAt t (Edge.id a).edge) ∧
        mappingEndPoint s hz he = t ∧ ∃ H, IsCutNormalization (tw j ≫ s) H ∧
          twistedCylinder (j ▷ Δ[1] ≫ η.h) = ι₀ ≫ H ∧
          tw (Subcomplex.homOfLE (C.skeleton.monotone (Nat.le_succ 1))) ▷ Δ[1] ≫ H =
            fst (twistedArrow (C.skeleton 1)) _ ≫ tw (C.skeleton 1).ι ≫ s := by
  intro R L j
  -- Use the pointwise proof before forgetting the two original triangles.
  obtain ⟨t, ht⟩ := F.exists_symmetricUnitEnd_triangles x c
  obtain ⟨G, η, ha, hu, hj, hη, s, hz, he, hs⟩ := exists_oneSkeleton_unit L R t
    (fun a ↦ F.pointwise_of_symmetricUnitTriangles x c a _ (ht a))
  refine ⟨G, η, ha, hu, hj, fun a ↦ ?_, t, s, hz, he, hη, hs⟩
  rw [hη]
  exact ht a

end HigherToposTheory.WeakExponentialLimit.ProductAdjointFamily

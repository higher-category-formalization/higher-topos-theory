module

public import HigherToposTheory.Chapter1.SimplicialJoin

/-!
# Left and right cones

HTT Notation 1.2.8.4 forms the left cone by joining a point before the
diagram and the right cone by joining a point after it. Inclusion of
the point factor gives the distinguished vertex. The two inclusions
make both the diagram and its cone point natural in the diagram.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The left cone functor joins a point before each diagram. -/
noncomputable def simplicialLeftConeFunctor : SSet.{u} ⥤ SSet.{u} :=
  ((Functor.const SSet.{u}).obj (Δ[0] : SSet.{u})).prod' (𝟭 SSet.{u}) ⋙ simplicialJoinBifunctor

/-- The right cone functor joins a point after each diagram. -/
noncomputable def simplicialRightConeFunctor : SSet.{u} ⥤ SSet.{u} :=
  (𝟭 SSet.{u}).prod' ((Functor.const SSet.{u}).obj (Δ[0] : SSet.{u})) ⋙ simplicialJoinBifunctor

/-- The left cone of a simplicial set (HTT Notation 1.2.8.4). -/
noncomputable abbrev simplicialLeftCone (K : SSet.{u}) := simplicialLeftConeFunctor.obj K

/-- The right cone of a simplicial set (HTT Notation 1.2.8.4). -/
noncomputable abbrev simplicialRightCone (K : SSet.{u}) := simplicialRightConeFunctor.obj K

/-- The diagram is the second factor of the left cone. -/
noncomputable def simplicialLeftConeDiagram : 𝟭 SSet.{u} ⟶ simplicialLeftConeFunctor where
  app K := simplicialJoinInr Δ[0] K
  naturality _ _ f := (simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) f).symm

/-- The diagram is the first factor of the right cone. -/
noncomputable def simplicialRightConeDiagram : 𝟭 SSet.{u} ⟶ simplicialRightConeFunctor where
  app K := simplicialJoinInl K Δ[0]
  naturality _ _ f := (simplicialJoinInl_naturality f (𝟙 (Δ[0] : SSet.{u}))).symm

/-- The cone point is the first factor of the left cone. -/
noncomputable def simplicialLeftConePoint :
    (Functor.const SSet.{u}).obj (Δ[0] : SSet.{u}) ⟶ simplicialLeftConeFunctor where
  app K := simplicialJoinInl Δ[0] K
  naturality _ _ f := (simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u})) f).symm

/-- The cone point is the last factor of the right cone. -/
noncomputable def simplicialRightConePoint :
    (Functor.const SSet.{u}).obj (Δ[0] : SSet.{u}) ⟶ simplicialRightConeFunctor where
  app K := simplicialJoinInr K Δ[0]
  naturality _ _ f := (simplicialJoinInr_naturality f (𝟙 (Δ[0] : SSet.{u}))).symm

/-- The distinguished vertex of the left cone. -/
noncomputable def simplicialLeftConeVertex (K : SSet.{u}) : (simplicialLeftCone K) _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialLeftConePoint.app K)

/-- The distinguished vertex of the right cone. -/
noncomputable def simplicialRightConeVertex (K : SSet.{u}) : (simplicialRightCone K) _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialRightConePoint.app K)

/-- The induced map of left cones preserves the distinguished vertex. -/
theorem simplicialLeftConeVertex_map {K L : SSet.{u}} (f : K ⟶ L) :
    (simplicialLeftConeFunctor.map f).app (op ⦋0⦌) (simplicialLeftConeVertex K) =
      simplicialLeftConeVertex L := by
  have h := (simplicialLeftConePoint.naturality f).symm
  change _ = 𝟙 (Δ[0] : SSet.{u}) ≫ simplicialLeftConePoint.app L at h
  unfold simplicialLeftConeVertex
  rw [← SSet.yonedaEquiv_comp, h, Category.id_comp]

/-- The induced map of right cones preserves the distinguished vertex. -/
theorem simplicialRightConeVertex_map {K L : SSet.{u}} (f : K ⟶ L) :
    (simplicialRightConeFunctor.map f).app (op ⦋0⦌) (simplicialRightConeVertex K) =
      simplicialRightConeVertex L := by
  have h := (simplicialRightConePoint.naturality f).symm
  change _ = 𝟙 (Δ[0] : SSet.{u}) ≫ simplicialRightConePoint.app L at h
  unfold simplicialRightConeVertex
  rw [← SSet.yonedaEquiv_comp, h, Category.id_comp]

end HigherToposTheory

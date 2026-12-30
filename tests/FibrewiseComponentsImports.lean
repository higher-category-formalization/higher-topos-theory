module

import HigherToposTheory.Chapter6.SpacesRelativeZeroTruncation

/-!
The modules on fibrewise path components give their public names, and the instances on the
projection and the quotient map are available after importing them.
-/

open CategoryTheory HigherToposTheory SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

example : List Lean.Name :=
  [``SameFibreComponent, ``SameFibreComponent.tgt, ``SameFibreComponent.src, ``fibrewiseComponents,
    ``fibrewiseComponentsMap, ``fibrewiseComponentsProj, ``fibrewiseComponentsMap_proj,
    ``fibrewiseComponentsMap_app_zero_eq_iff, ``fibrewiseComponents_hom_ext,
    ``fibration_fibrewiseComponentsProj, ``hasLiftingProperty_boundary_fibrewiseComponentsProj,
    ``kanComplex_fibrewiseComponents, ``spacesCompStruct,
    ``isNConnective_spacesEdgeOfHom_kanFibrewiseComponentsMap,
    ``isTruncatedMorphism_spacesEdgeOfHom_kanFibrewiseComponentsProj,
    ``exists_isLocalizationMorphism_kanFibrewiseComponents, ``simplicialFibre,
    ``fibreComponentsInclusion, ``isPullback_fibreComponentsInclusion,
    ``fibrewiseComponentsFibreIso, ``fibrewiseComponents_stdSimplex_hom_ext,
    ``fibrewiseComponentsProj_horn_lift_unique,
    ``exists_isRelativeSphereHomotopyGroup_zero_kanFibrewiseComponents]

/-- The fibrewise path components of a Kan fibration over a Kan complex form a Kan complex, and
the projection has no higher homotopy in its fibres. -/
example {X Y : SSet.{u}} [X.KanComplex] (p : Y ⟶ X) [Fibration p] :
    (fibrewiseComponents p).KanComplex ∧
      ∀ n : ℕ, HasLiftingProperty (boundary.{u} (n + 2)).ι (fibrewiseComponentsProj p) :=
  ⟨inferInstance, fun _ ↦ inferInstance⟩

/-- Two points of `Y` lie in the same fibre component when they are joined by an edge over a
degenerate edge of `X`. -/
example {X Y : SSet.{u}} (p : Y ⟶ X) (e : Y _⦋1⦌) (he : p.app _ e = X.σ 0 (p.app _ (Y.δ 1 e))) :
    (fibrewiseComponentsMap p).app _ (Y.δ 1 e) = (fibrewiseComponentsMap p).app _ (Y.δ 0 e) :=
  (fibrewiseComponentsMap_app_zero_eq_iff _ _).2 (.rel _ _ ⟨e, rfl, rfl, he⟩)

/-- The fibre of the projection over any vertex is discrete, for an arbitrary map `p`. -/
example {X Y : SSet.{u}} (p : Y ⟶ X) (z : X _⦋0⦌) :
    Nonempty (Limits.pullback (fibrewiseComponentsProj p) (SSet.const z : Δ[0] ⟶ X) ≅
      (SimplicialObject.const (Type u)).obj (π₀ (simplicialFibre p z))) :=
  ⟨fibrewiseComponentsFibreIso z⟩

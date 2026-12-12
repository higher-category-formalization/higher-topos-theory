module

public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import LeanFormalizations.Quasicategories.RightMappingSpaceFinal

/-!
# Strong finality of a vertex

HTT Definition 1.2.12.3 (April 9, 2017, printed p. 45, PDF p. 63).
The common boundary-filling predicate applies to every simplicial set.
The comparison of overcategories over the base lets us use the shared
lifting criterion for the Book projection.
-/

public section

open CategoryTheory MorphismProperty
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- A vertex is strongly final exactly when the projection from the Book
overcategory of that point lifts against all boundary inclusions. -/
theorem isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection
    {C : SSet.{u}} (y : C _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsFinal C y ↔
      trivialKanFibrations (simplicialOvercategoryProjection
        (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) := by
  let p := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  let q := LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p
  let e : Arrow.mk (simplicialOvercategoryProjection p) ≅ Arrow.mk q :=
    Arrow.isoMk (simplicialOvercategoryIsoShared p) (Iso.refl C) (by
      change (simplicialOvercategoryIsoShared p).hom ≫ q =
        simplicialOvercategoryProjection p ≫ 𝟙 C
      rw [Category.comp_id]
      exact simplicialOvercategoryIsoShared_projection p)
  rw [LeanFormalizations.Quasicategories.isFinal_iff_rlp_leftJoinExtensionsProjection,
    SSet.rlp_monomorphisms]
  exact (trivialKanFibrations.arrow_mk_iso_iff e).symm

end HigherToposTheory

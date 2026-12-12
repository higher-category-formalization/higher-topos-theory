module

public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter2.RightMappingComparison
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import LeanFormalizations.Quasicategories.RightMappingSpaceFinal
import LeanFormalizations.Quasicategories.RightMappingSpaceFinality

/-!
# Strong finality of a vertex

HTT Definition 1.2.12.3 and Proposition 1.2.12.4 (April 9, 2017, printed p. 45, PDF p. 63).
The common boundary-filling predicate applies to every simplicial set.
The comparison of overcategories over the base lets us use the shared
lifting criterion for the Book projection.
-/

public section

open CategoryTheory Limits MorphismProperty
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

/-- HTT Proposition 1.2.12.4. A point of a quasicategory is strongly
final exactly when each right mapping space into it is contractible Kan,
expressed by boundary lifting for the terminal map of the Book fiber. -/
theorem trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace
    {C : SSet.{u}} [C.Quasicategory] (y : C _⦋0⦌) :
    trivialKanFibrations (simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) ↔
      ∀ x : C _⦋0⦌, trivialKanFibrations (terminal.from (rightMappingSpace x y)) := by
  rw [← isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection,
    LeanFormalizations.Quasicategories.isFinal_iff_rlp_monomorphisms_rightMappingSpace,
    SSet.rlp_monomorphisms]
  refine forall_congr' fun x ↦ ?_
  let e : Arrow.mk (terminal.from (rightMappingSpace x y)) ≅
      Arrow.mk (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace x y)) :=
    Arrow.isoMk (rightMappingSpaceIso x y) (Iso.refl _) (terminal.hom_ext _ _)
  exact (trivialKanFibrations.arrow_mk_iso_iff e).symm

end HigherToposTheory

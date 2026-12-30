module

public import HigherToposTheory.Chapter2.InfinityColimits

/-!
# Changing vertices of simplicial undercategories

A vertex of a simplicial undercategory is a right cone. Restricting the diagram
and changing the ambient simplicial set act on the cone by precomposition on
the left factor of the join and by postcomposition.
-/

public section

open CategoryTheory Opposite
open LeanFormalizations.Quasicategories (simplicialJoinBifunctor
  simplicialJoinInl_naturality simplicialJoinInr_naturality)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The map of simplicial joins induced by a map on the left factor. -/
abbrev joinMapLeft {A B Y : SSet.{u}} (f : A ⟶ B) :
    simplicialJoin A Y ⟶ simplicialJoin B Y :=
  simplicialJoinBifunctor.map (f ×ₘ 𝟙 Y)

/-- The induced join map restricts to the given map on the left inclusion. -/
theorem simplicialJoinInl_joinMapLeft {A B Y : SSet.{u}} (f : A ⟶ B) :
    simplicialJoinInl A Y ≫ joinMapLeft (Y := Y) f = f ≫ simplicialJoinInl B Y :=
  simplicialJoinInl_naturality f (𝟙 Y)

/-- The induced join map preserves the right inclusion. -/
theorem simplicialJoinInr_joinMapLeft {A B Y : SSet.{u}} (f : A ⟶ B) :
    simplicialJoinInr A Y ≫ joinMapLeft (Y := Y) f = simplicialJoinInr B Y :=
  (simplicialJoinInr_naturality f (𝟙 Y)).trans (Category.id_comp _)

/-- The left-factor join map of the identity is the identity. -/
theorem joinMapLeft_id (A Y : SSet.{u}) :
    joinMapLeft (Y := Y) (𝟙 A) = 𝟙 (simplicialJoin A Y) :=
  CategoryTheory.Functor.map_id simplicialJoinBifunctor (A, Y)

/-- The left-factor join map preserves composition. -/
theorem joinMapLeft_comp {A B D Y : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) :
    joinMapLeft (Y := Y) (f ≫ g) = joinMapLeft (Y := Y) f ≫ joinMapLeft (Y := Y) g := by
  have h : (f ≫ g) ×ₘ 𝟙 Y = (f ×ₘ 𝟙 Y) ≫ (g ×ₘ 𝟙 Y) := by
    ext <;> simp
  rw [joinMapLeft, h, CategoryTheory.Functor.map_comp]

/-- Changing an undercategory vertex restricts its cone along `k` and postcomposes it with `f`. -/
theorem simplicialUndercategoryVertexEquiv_change
    {K' K C D : SSet.{u}} {p : K ⟶ C} {r : K' ⟶ D} (k : K' ⟶ K) (f : C ⟶ D)
    (h : k ≫ p ≫ f = r) (c : (simplicialUndercategory p) _⦋0⦌) :
    (simplicialUndercategoryVertexEquiv r
      ((simplicialUndercategoryChange p k f h).app (op ⦋0⦌) c)).val =
      joinMapLeft (Y := (Δ[0] : SSet.{u})) k ≫ ((simplicialUndercategoryVertexEquiv p c).val ≫ f) := by
  simp only [simplicialUndercategoryVertexEquiv_apply_val]
  rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryHomEquiv_change]

end
end HigherToposTheory

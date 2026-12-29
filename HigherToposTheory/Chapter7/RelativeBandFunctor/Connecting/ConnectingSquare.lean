module

import HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.RelativeHomotopySlicePullback

section
open CategoryTheory Limits MonoidalCategory SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

open RelativeHomotopyBoundary

/-- Transport the specified pullback squares to the endpoints of a typed edge. -/
theorem typedSquarePullback {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {x y : C _⦋0⦌} (f : Edge x y)
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F) :
    ∃ P : SlicePullback (pointClass x) (pointClass y) (SSet.yonedaEquiv.symm f.edge),
      P.functor = typedSlicePullback f F ∧
      P.square = (eqToHom (congrArg simplicialOvercategory (endpoint_one f).symm) ▷ (Δ[1] : SSet.{u})) ≫
        (Exists.choose hF).hom ≫ pullback.fst (arrowEndpoint C 1) (SSet.yonedaEquiv.symm f.edge) := by
  let e := SSet.yonedaEquiv.symm f.edge
  have aux {a b : (Δ[0] : SSet.{u}) ⟶ C} (h₀ : edgeEndpointPoint e 0 = a)
      (h₁ : edgeEndpointPoint e 1 = b) :
      ∃ P : SlicePullback a b e, P.functor = eqToHom (congrArg simplicialOvercategory h₁.symm) ≫
        F ≫ eqToHom (congrArg simplicialOvercategory h₀) ∧
        P.square = (eqToHom (congrArg simplicialOvercategory h₁.symm) ▷ (Δ[1] : SSet.{u})) ≫
          (Exists.choose hF).hom ≫ pullback.fst (arrowEndpoint C 1) e := by
    subst a b
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, id_whiskerRight]
    exact fixedSquarePullback hC e F hF
  exact aux (endpoint_zero f) (endpoint_one f)

end HigherToposTheory
end

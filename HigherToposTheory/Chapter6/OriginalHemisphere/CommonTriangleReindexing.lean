module

import all HigherToposTheory.Chapter6.SpacesDescent.SliceTriangleComposition
import all HigherToposTheory.Chapter6.RelativeHomotopySlicePullback

open CategoryTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

local notation "E[" f "]" => SSet.yonedaEquiv.symm (Edge.edge f)
local notation "Sl[" e "," i "]" => simplicialOvercategory (edgeEndpointPoint e i)

/-- Use a supplied triangle to compare three associated slice pullback
functors after naming their endpoints by the vertices of that triangle. -/
theorem typedSlicePullback_comp {C : SSet.{u}} [C.Quasicategory]
    {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) (hp : IsCartesianFibration (arrowEndpoint C 1))
    (F : Sl[E[f], 1] ⟶ Sl[E[f], 0]) (G : Sl[E[g], 1] ⟶ Sl[E[g], 0])
    (H : Sl[E[h], 1] ⟶ Sl[E[h], 0])
    (hF : (slicePullbackCorrespondence E[f]).IsAssociatedRight F)
    (hG : (slicePullbackCorrespondence E[g]).IsAssociatedRight G)
    (hH : (slicePullbackCorrespondence E[h]).IsAssociatedRight H) :
    AreHomotopic (typedSlicePullback h H)
      (typedSlicePullback g G ≫ typedSlicePullback f F) := by
  let T := SSet.yonedaEquiv.symm σ.simplex
  have hf : stdSimplex.δ (2 : Fin 3) ≫ T = E[f] := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₂]
  have hg : stdSimplex.δ (0 : Fin 3) ≫ T = E[g] := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₀]
  have hh : stdSimplex.δ (1 : Fin 3) ≫ T = E[h] := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₁]
  have hc {e₂ e₀ e₁ : (Δ[1] : SSet.{u}) ⟶ C}
      (h₂ : stdSimplex.δ (2 : Fin 3) ≫ T = e₂)
      (h₀ : stdSimplex.δ (0 : Fin 3) ≫ T = e₀)
      (h₁ : stdSimplex.δ (1 : Fin 3) ≫ T = e₁)
      (F' : Sl[e₂, 1] ⟶ Sl[e₂, 0]) (G' : Sl[e₀, 1] ⟶ Sl[e₀, 0])
      (H' : Sl[e₁, 1] ⟶ Sl[e₁, 0])
      (hF' : (slicePullbackCorrespondence e₂).IsAssociatedRight F')
      (hG' : (slicePullbackCorrespondence e₀).IsAssociatedRight G')
      (hH' : (slicePullbackCorrespondence e₁).IsAssociatedRight H')
      (ht : edgeEndpointPoint e₁ 1 = edgeEndpointPoint e₀ 1)
      (hm : edgeEndpointPoint e₀ 0 = edgeEndpointPoint e₂ 1)
      (hs : edgeEndpointPoint e₂ 0 = edgeEndpointPoint e₁ 0) :
      AreHomotopic H' (eqToHom (congrArg simplicialOvercategory ht) ≫ G' ≫
        eqToHom (congrArg simplicialOvercategory hm) ≫ F' ≫
        eqToHom (congrArg simplicialOvercategory hs)) := by
    subst e₂ e₀ e₁
    exact sliceReindexing_comp_triangle T hp F' G' H' hF' hG' hH' ht hm hs
  have ht := (endpoint_one h).trans (endpoint_one g).symm
  have hm := (endpoint_zero g).trans (endpoint_one f).symm
  have hs := (endpoint_zero f).trans (endpoint_zero h).symm
  have he := ((hc hf hg hh F G H hF hG hH ht hm hs).comp_left
    (eqToHom (congrArg simplicialOvercategory (endpoint_one h).symm))).comp_right
    (eqToHom (congrArg simplicialOvercategory (endpoint_zero h)))
  simpa only [typedSlicePullback, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp] using he

end
end HigherToposTheory.RelativeHomotopyBoundary

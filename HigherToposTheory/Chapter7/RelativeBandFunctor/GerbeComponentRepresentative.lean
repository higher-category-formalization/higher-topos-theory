module

import all HigherToposTheory.Chapter7.RelativeBandFunctor

/-! # Detecting the component represented by a coherent gerbe edge -/

open CategoryTheory Opposite SSet
open HigherToposTheory.BandedGerbeMappingSpaces HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

private theorem leftMappingSpaceComponentsEquiv_unbanded_of_ambient
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} {f g : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌} (s : Edge f g)
    (c : π₀ (leftMappingSpace f g))
    (h : mapπ₀ (leftMappingSpaceMap (unbandedGerbesIncl X n) f g) c =
      (leftMappingSpaceComponentsEquiv _ _).symm (homMk (s.map (unbandedGerbesIncl X n)))) :
    letI : InnerFibration (unbandedGerbesTarget X n) :=
      ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
        (isRightFibration_unbandedGerbesTarget hX n)).1.innerFibration
    letI : (unbandedGerbes X n : SSet.{u + 1}).Quasicategory :=
      quasicategory_of_innerFibration (unbandedGerbesTarget X n)
    leftMappingSpaceComponentsEquiv f g c = homMk s := by
  let : InnerFibration (unbandedGerbesTarget X n) :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
      (isRightFibration_unbandedGerbesTarget hX n)).1.innerFibration
  let : (unbandedGerbes X n : SSet.{u + 1}).Quasicategory :=
    quasicategory_of_innerFibration (unbandedGerbesTarget X n)
  let E := leftMappingSpaceComponentsEquiv f g
  let d := E.symm (homMk s)
  have hd : mapπ₀ (leftMappingSpaceMap (unbandedGerbesIncl X n) f g) d =
      (leftMappingSpaceComponentsEquiv _ _).symm (homMk (s.map (unbandedGerbesIncl X n))) := by
    apply (leftMappingSpaceComponentsEquiv _ _).injective
    rw [leftMappingSpaceComponentsEquiv_naturality, Equiv.apply_symm_apply]
    rw [Equiv.apply_symm_apply, SSet.mapHomotopyCategory_map_homMk]
  have hc := h.trans hd.symm
  let e := leftMappingSpaceUnbandedGerbesIso hX n f g
  rw [← leftMappingSpaceUnbandedGerbesIso_hom_ι hX n f g, mapπ₀_comp_apply, mapπ₀_comp_apply] at hc
  have hEq := componentSubcomplex_mapπ₀_injective _ hc
  have hLift := congrArg (mapπ₀ e.inv) hEq
  rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply, e.hom_inv_id, mapπ₀_id_apply, mapπ₀_id_apply] at hLift
  exact (congrArg E hLift).trans (E.apply_symm_apply _)

end HigherToposTheory.RelativeBandFunctor

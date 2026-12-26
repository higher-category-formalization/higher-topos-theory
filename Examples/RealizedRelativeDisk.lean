module

import HigherToposTheory.Chapter5.RealizedRelativeDisk

/-!
# A coface as a relative disk

The realized edge opposite vertex zero, together with its vertices, maps into the
realized triangle and its boundary. Its relative homology class and boundary
are compared using this specific pair of maps.
-/

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

private noncomputable def realizedEdge :
    RealizedRelativeDisk (realizedPairArrow (simplexDiskPair.{u} 2)) 1 :=
  Arrow.homMk (SSet.toTop.map ((SSet.boundary.{u} 1).ι ≫ SSet.boundary.ι (0 : Fin 3)))
    (SSet.toTop.map (stdSimplex.δ (0 : Fin 3))) (by
      let i := (SSet.boundary.{u} 1).ι
      let j : (Δ[1] : SSet.{u}) ⟶ (SSet.boundary.{u} 2 : SSet.{u}) := SSet.boundary.ι 0
      let k := (SSet.boundary.{u} 2).ι
      let δ := stdSimplex.{u}.δ (0 : Fin 3)
      change SSet.toTop.map (i ≫ j) ≫ SSet.toTop.map k =
        SSet.toTop.map i ≫ SSet.toTop.map δ
      calc
        _ = SSet.toTop.map ((i ≫ j) ≫ k) := (SSet.toTop.map_comp (i ≫ j) k).symm
        _ = SSet.toTop.map (i ≫ δ) := SSet.toTop.congr_map
          ((Category.assoc i j k).trans (congrArg (i ≫ ·) (SSet.boundary.ι_ι _)))
        _ = _ := SSet.toTop.map_comp i δ)

example (R : AddCommGrpCat.{u}) :
    SSetPair.homologyMap realizedEdge.adjoint R 1 ≫
        (realizationSingularPair.obj (simplexDiskPair.{u} 2)).homologyδ R 1 0 =
      (simplexDiskPair.{u} 1).homologyδ R 1 0 ≫
        SSet.homologyMap (sSetTopAdj.homEquiv _ _ realizedEdge.left) R 0 :=
  realizedEdge.homologyMap_boundary R

end HigherToposTheory

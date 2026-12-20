module

import HigherToposTheory.Chapter3.MarkedStraighteningCofibrations
import HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

namespace MarkedStraighteningCofibrationsExamples

noncomputable section

private abbrev interval : SSet.{0} := Δ[1]
private abbrev triangle : SSet.{0} := Δ[2]
private abbrev face : interval ⟶ triangle := stdSimplex.δ (1 : Fin 3)
private abbrev flatInterval := MarkedSSetOver.mk (MarkedSSet.flat.obj interval) (𝟙 interval)
private abbrev markedInterval := MarkedSSetOver.mk (MarkedSSet.sharp.obj interval) (𝟙 interval)
private abbrev boundaryInterval :=
  MarkedSSetOver.mk (MarkedSSet.flat.obj ((SSet.boundary 1 : interval.Subcomplex) : SSet.{0}))
    (SSet.boundary 1).ι

private def attachEdge : boundaryInterval ⟶ flatInterval :=
  Over.homMk (MarkedSSet.flat.map (SSet.boundary 1).ι)
    (MarkedSSet.hom_ext (Category.comp_id _))

private def markEdge : flatInterval ⟶ markedInterval :=
  Over.homMk (MarkedSSet.flatToSharp.app interval) (MarkedSSet.hom_ext (Category.id_comp _))

/-- The generator used here adds the nondegenerate edge of the interval to the marks. -/
example :
    𝟙 interval ∉ flatInterval.left.marked ∧ 𝟙 interval ∈ markedInterval.left.marked := by
  refine ⟨?_, MarkedSSet.mem_sharp_marked _ _⟩
  rintro ⟨v, hv⟩
  have hd : (stdSimplex.δ 0 : (Δ[0] : SSet.{0}) ⟶ interval) = stdSimplex.δ 1 := by
    simpa only [hv, Category.comp_id] using
      ((SSet.comp_const (stdSimplex.δ (0 : Fin 2)) v).trans
        (SSet.comp_const (stdSimplex.δ (1 : Fin 2)) v).symm)
  exact (by decide : (1 : Fin 2) ≠ 0)
    (congrArg (fun f ↦ (SSet.yonedaEquiv f : interval _⦋0⦌) 0) hd)

/-- Attaching the interval to its boundary and then marking its edge gives a projective
cofibration after straightening over the long edge of a triangle. -/
example :
    let base := coherentRealization.obj triangle
    let changeBase := Over.map (MarkedSSet.sharp.map face)
    MarkedSimplicialPresheafDiagram.projectiveCofibrations base
      ((coherentMarkedStraighteningFunctor (𝟙 base)).map (changeBase.map (attachEdge ≫ markEdge))) := by
  dsimp only
  let base := coherentRealization.obj triangle
  let e := coherentMarkedStraighteningSourceChange face (𝟙 base)
  let i := attachEdge ≫ markEdge
  have hi : MarkedSSet.cofibrationsOver interval i :=
    (MarkedSSet.cofibrations_iff _).2 (by
      change Mono ((SSet.boundary 1).ι ≫ 𝟙 interval)
      rw [Category.comp_id]
      infer_instance)
  let eq := Arrow.isoMk' _ _ (e.app boundaryInterval) (e.app markedInterval)
    (e.hom.naturality i).symm
  exact ((MarkedSimplicialPresheafDiagram.projectiveCofibrations base).arrow_mk_iso_iff eq).2
    (coherentMarkedStraightening_map_projectiveCofibration
      (coherentRealization.map face ≫ 𝟙 base) i hi)

end

end MarkedStraighteningCofibrationsExamples

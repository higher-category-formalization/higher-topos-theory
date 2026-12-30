module

import HigherToposTheory.Chapter4.CatInfinityMarkedSimplicialModel

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory SSet
open HigherToposTheory HigherToposTheory.CatInfinityMarkedModel HigherToposTheory.MarkedSSet
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev interval : SSet.{0} := Δ[1]
private abbrev point : SSet.{0} := Δ[0]
private abbrev value : MarkedSSet.{0} := sharp.obj point
private abbrev zeroVertex : point ⟶ interval := stdSimplex.δ (1 : Fin 2)
private abbrev oneVertex : point ⟶ interval := stdSimplex.δ (0 : Fin 2)

private abbrev tensorAdj := absoluteTensorHomAdjunction.adj value

private def representedEndpoint (v : point ⟶ interval) :
    sharp.obj point ⊗ value ⟶ sharp.obj interval :=
  let Y : MarkedSSet.{0} := sharp.obj interval ⊗ value
  let f : sharp.obj point ⊗ value ⟶ Y :=
    (tensorAdj.homEquiv point Y).symm (v ≫ tensorAdj.unit.app interval)
  f ≫ fst (sharp.obj interval) value

private theorem representedEndpoint_eq (v : point ⟶ interval) :
    representedEndpoint v = fst (sharp.obj point) value ≫ sharp.map v := by
  let Y : MarkedSSet.{0} := sharp.obj interval ⊗ value
  have h := tensorAdj.homEquiv_naturality_left_symm (Y := Y) v (tensorAdj.unit.app interval)
  have hUnit : (tensorAdj.homEquiv interval Y).symm (tensorAdj.unit.app interval) = 𝟙 Y :=
    tensorAdj.homEquiv_symm_unit interval
  have hMap : (tensorAdj.homEquiv point Y).symm (v ≫ tensorAdj.unit.app interval) =
      sharp.map v ▷ value :=
    h.trans ((congrArg ((absoluteTensor.obj value).map v ≫ ·) hUnit).trans (Category.comp_id _))
  exact (congrArg (· ≫ fst (sharp.obj interval) value) hMap).trans
    (whiskerRight_fst (sharp.map v) value)

/-- The original tensor unit represents two different marked maps on the
two endpoints of the simplicial parameter. -/
example : representedEndpoint zeroVertex ≠ representedEndpoint oneVertex := by
  intro h
  rw [representedEndpoint_eq, representedEndpoint_eq] at h
  let diag := lift (𝟙 (sharp.obj point)) (𝟙 value)
  have h' := congrArg (diag ≫ ·) h
  rw [← Category.assoc, ← Category.assoc, lift_fst, Category.id_comp, Category.id_comp] at h'
  have hv := congrArg
    (fun f : sharp.obj point ⟶ sharp.obj interval ↦ (SSet.yonedaEquiv f.hom) (0 : Fin 1)) h'
  change (0 : Fin 2) = 1 at hv
  exact (by decide : (0 : Fin 2) ≠ 1) hv

private abbrev markedBoundary : flat.obj (boundary.{0} 1 : SSet.{0}) ⟶ flat.obj interval :=
  flat.map (boundary.{0} 1).ι

private abbrev hornInclusion : (Λ[1, 0] : SSet.{0}) ⟶ interval := (horn 1 0).ι

/-- A nonidentity marked boundary and simplicial horn give a trivial
cofibration for the actual absolute tensor. -/
example :
    ∃ M : ModelCategory MarkedSSet.{0}, letI : ModelCategory SharpEnrichment.{0} := M
      trivialCofibrations SharpEnrichment.{0}
        (Functor.PushoutObjObj.ofHasPushout absoluteTensor markedBoundary hornInclusion).ι := by
  obtain ⟨M, hC, hW, _, _, _⟩ := exists_absoluteMarkedModelCategory.{0}
  let : ModelCategory SharpEnrichment.{0} := M
  have hi : Cofibration markedBoundary := (cofibration_iff markedBoundary).2 (by
    rw [hC]
    exact (cofibrations_iff markedBoundary).2 (inferInstanceAs (Mono (boundary.{0} 1).ι)))
  exact ⟨M, (absoluteTensorPushoutProduct_axiom hC hW markedBoundary hornInclusion hi inferInstance).2
    (Or.inr (anodyneExtensions.horn_ι 0))⟩

end

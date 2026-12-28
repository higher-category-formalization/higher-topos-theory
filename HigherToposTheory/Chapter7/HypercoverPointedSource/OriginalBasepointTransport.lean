module

public import HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalBasepointCone
import HigherToposTheory.Chapter7.SpacesConnectivity
import all HigherToposTheory.Chapter5.FilteredRelativeClasses
import all HigherToposTheory.Chapter6.MapsToDiscreteObjects
import all HigherToposTheory.Chapter1.SimplicialCones

/-! Transport a literal point through the actual evaluated cone. -/

@[expose] public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HypercoverInitiality

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {P : Type u} [PartialOrder P] {i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op} {Y : KanCat.{u}}

noncomputable section

/-- The Kan complex at a vertex of the original bounded mapping diagram. -/
abbrev originalStage (Y : KanCat.{u}) (v : (BoundedMappingIndex J X) _⦋0⦌) : KanCat.{u} :=
  spaces.vertexEquiv ((colimitConeDiagram (originalEvaluationCone J X Y)).app (op ⦋0⦌) v)

/-- The original evaluation apex, before any strict replacement. -/
abbrev originalApex (J : GrothendieckTopology C) (X : C) (Y : KanCat.{u}) : KanCat.{u} :=
  spaces.vertexEquiv (colimitConeApex (originalEvaluationCone J X Y))

/-- The literal image of the supplied point under the original coherent leg. -/
def originalApexPoint {v : (BoundedMappingIndex J X) _⦋0⦌}
    (x : (originalStage Y v).obj _⦋0⦌) : (originalApex J X Y).obj _⦋0⦌ :=
  (spacesHom (colimitConeLeg (originalEvaluationCone J X Y) v)).hom.app (op ⦋0⦌) x

/-- This is the original evaluation of the bounded mapping functor. -/
theorem originalEvaluationCone_apex :
    colimitConeApex (originalEvaluationCone J X Y) =
      (boundedMappingFunctor J X).app (op ⦋0⦌) (spaces.ofKan Y) :=
  boundedMappingCone_eval_apex J X (spaces.ofKan Y)

set_option backward.isDefEq.respectTransparency false in
private theorem underlyingHomotopyInverse {a b : spaces.{u} _⦋0⦌}
    (e : Edge a b) (he : IsIso (homMk e)) :
    HasSimplicialHomotopyInverse (spacesHom e).hom := by
  obtain ⟨A, rfl⟩ := spaces.vertexEquiv.symm.surjective a
  obtain ⟨B, rfl⟩ := spaces.vertexEquiv.symm.surjective b
  apply hasSimplicialHomotopyInverse_of_isIso_homMk
  exact isIso_homMk_of_edge_eq e _ (congrArg Edge.edge (spacesEdgeOfHom_spacesHom e)).symm he

/-- The chosen point at a strict stage and the two paths obtained from the
same cone comparison. The apex path has the original leg's literal value as endpoint. -/
structure OriginalPointTrace (R : BoundedKanEvaluation i Y)
    {v : (BoundedMappingIndex J X) _⦋0⦌} (x : (originalStage Y v).obj _⦋0⦌) where
  stage : P
  refinement : Edge v (originalIndexVertex (i := i) stage)
  point : (R.diagram.obj stage) _⦋0⦌
  stageComparison : R.diagram.obj stage ⟶ (originalStage Y (originalIndexVertex (i := i) stage)).obj
  apexComparison : colimit R.diagram ⟶ (originalApex J X Y).obj
  stageEquivalence : HasSimplicialHomotopyInverse stageComparison
  apexEquivalence : HasSimplicialHomotopyInverse apexComparison
  stagePath : Edge (stageComparison.app (op ⦋0⦌) point)
    ((spacesHom (refinement.map (colimitConeDiagram (originalEvaluationCone J X Y)))).hom.app (op ⦋0⦌) x)
  apexPath : Edge ((colimit.ι R.diagram stage ≫ apexComparison).app (op ⦋0⦌) point)
    (originalApexPoint x)

set_option backward.isDefEq.respectTransparency false in
/-- Transport the specified point to the strict rectification chosen by `R`. -/
theorem exists_originalPointTrace (R : BoundedKanEvaluation i Y) (hi : IsCofinal i)
    {v : (BoundedMappingIndex J X) _⦋0⦌} (x : (originalStage Y v).obj _⦋0⦌) :
    Nonempty (OriginalPointTrace R x) := by
  let q := originalEvaluationCone J X Y
  obtain ⟨j, ⟨e₀⟩⟩ := exists_boundedStage_under hi v
  let e : Edge v (originalIndexVertex (i := i) j) := e₀
  obtain ⟨s, t, hs, ht, hSquare⟩ := exists_boundedEvaluation_legComparison R j
  let r := e.map (colimitConeDiagram q)
  let y := (spacesHom r).hom.app (op ⦋0⦌) x
  have hsInv := underlyingHomotopyInverse s hs
  have htInv := underlyingHomotopyInverse t ht
  let : (originalStage Y (originalIndexVertex (i := i) j)).obj.KanComplex :=
    (originalStage Y (originalIndexVertex (i := i) j)).property
  let : (originalApex J X Y).obj.KanComplex := (originalApex J X Y).property
  obtain ⟨c, hc⟩ := (bijective_mapπ₀_of_homotopyInverse hsInv).2 (π₀.mk y)
  obtain ⟨p, rfl⟩ := π₀.mk_surjective c
  have hStage : π₀.mk ((spacesHom s).hom.app (op ⦋0⦌) p) = π₀.mk y :=
    (mapπ₀_mk _ _).symm.trans hc
  obtain ⟨ep⟩ := FilteredRelativeProbes.edge_of_component_eq hStage
  have hApex := congrArg (fun f ↦ spacesπ₀.map f (π₀.mk p)) hSquare
  simp only [spacesπ₀.map_comp_apply, strictLeg, spacesπ₀_map_homMk,
    spacesHom_spacesEdgeOfHom, hc] at hApex
  have hOrig := congrArg (fun f ↦ spacesπ₀.map f (π₀.mk x))
    (homMk_map_comp_homMk_colimitConeLeg q e)
  simp only [spacesπ₀.map_comp_apply, spacesπ₀_map_homMk] at hOrig
  have hPath : π₀.mk ((colimit.ι R.diagram j ≫ (spacesHom t).hom).app (op ⦋0⦌) p) =
      π₀.mk (originalApexPoint x) := by
    rw [← mapπ₀_mk, mapπ₀_comp_apply]
    refine hApex.trans ?_
    change mapπ₀ (spacesHom (colimitConeLeg q (originalIndexVertex (i := i) j))).hom
      (π₀.mk ((spacesHom r).hom.app (op ⦋0⦌) x)) =
        π₀.mk ((spacesHom (colimitConeLeg q v)).hom.app (op ⦋0⦌) x)
    rw [← mapπ₀_mk (spacesHom r).hom x]
    exact hOrig.trans (mapπ₀_mk _ _)
  obtain ⟨ea⟩ := FilteredRelativeProbes.edge_of_component_eq hPath
  exact ⟨⟨j, e, p, (spacesHom s).hom, (spacesHom t).hom, hsInv, htInv, ep, ea⟩⟩

end

end HigherToposTheory.HypercoverInitiality

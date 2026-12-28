module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter7.CoherentHypercoverIndex
import all HigherToposTheory.Chapter7.VerdierMarkedIndex
import all HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.SimplicialNerve.Quasicategory

/-! The strict Verdier comparison supplies a native incoming triangle
over the exact edges represented by the original strict maps. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex CoherentHypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

private abbrev originalComponent {b c : Index (ObjectClass.split J X)} (r : b ⟶ c) :=
  VerdierClasses.componentMap (A := HypercoverIndex.ObjectClass.split J X) r

private theorem completedComponent_map {b c : Index (ObjectClass.split J X)} (r : b ⟶ c) :
    (componentFunctor (HypercoverExInfinity.unit (D := Index (ObjectClass.split J X)))).map (originalComponent r) =
      (simplicialHomClassFunctor (KanIndex (ObjectClass.split J X))).map r := by
  change (componentFunctor (HypercoverExInfinity.unit (D := Index (ObjectClass.split J X)))).map
      (homMk (vertexEquiv b c r)) = homMk ((eHomEquiv SSet.{u} (C := KanIndex (ObjectClass.split J X)) r).app _ PUnit.unit)
  rw [componentFunctor_map_homMk, HypercoverExInfinity.completedPoint]
  rfl

/-- A strict refinement admits a coherent incoming triangle from a strict
acyclic mark. Its two sides and its diagonal are the exact completed
edges represented by the original maps. -/
theorem exists_originalMarkedIncomingTriangle {a b : Index (ObjectClass.split J X)} (f : b ⟶ a) :
    ∃ (k : MarkedSource a) (r : k.obj.left ⟶ b), Nonempty (Edge.CompStruct
      (simplicialNerveEdge (C := KanIndex (ObjectClass.split J X)) r) (simplicialNerveEdge (C := KanIndex (ObjectClass.split J X)) f)
      (simplicialNerveEdge (C := KanIndex (ObjectClass.split J X)) k.obj.hom)) := by
  let A := HypercoverIndex.ObjectClass.split J X
  let d : VerdierClasses.OverV (A := A) a := Over.mk (originalComponent f)
  let F := VerdierClasses.markedToComponents (A := A) a
  let : IsConnected (CostructuredArrow F d) := (VerdierClasses.markedToComponents_initial (A := A) a).out d
  obtain ⟨q⟩ := (inferInstance : Nonempty (CostructuredArrow F d))
  let k : MarkedSource a := q.left
  obtain ⟨r, hr⟩ := VerdierClasses.componentMap_surjective (A := A) k.obj.left b q.hom.left
  have h : originalComponent r ≫ originalComponent f = originalComponent k.obj.hom :=
    congrArg (· ≫ originalComponent f) hr |>.trans (Over.w q.hom)
  let U := componentFunctor (HypercoverExInfinity.unit (D := Index (ObjectClass.split J X)))
  have h' := congrArg (fun k => U.map k) h
  rw [U.map_comp, completedComponent_map, completedComponent_map, completedComponent_map] at h'
  let E := nerveHomotopyCategoryToComponents (KanIndex (ObjectClass.split J X))
  have he := E.map_injective
    (show E.map (HomotopyCategory.homMk (simplicialNerveEdge r) ≫
        HomotopyCategory.homMk (simplicialNerveEdge f)) =
      E.map (HomotopyCategory.homMk (simplicialNerveEdge k.obj.hom)) by
      rw [E.map_comp, nerveHomotopyCategoryToComponents_map_edge,
        nerveHomotopyCategoryToComponents_map_edge, nerveHomotopyCategoryToComponents_map_edge]
      exact h')
  let : ∀ (x y : KanIndex (ObjectClass.split J X)), (x ⟶[SSet.{u}] y).KanComplex := HypercoverExInfinity.kan_hom
  let : (SimplicialNerve (KanIndex (ObjectClass.split J X))).Quasicategory := SimplicialNerve.quasicategory _
  exact ⟨k, r, ArrowHomotopyComparison.compStruct_of_homMk_comp_eq he⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition

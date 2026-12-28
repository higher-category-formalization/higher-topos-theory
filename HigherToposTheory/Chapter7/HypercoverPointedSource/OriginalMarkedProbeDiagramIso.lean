module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceStageGroups
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedSphereSourceCocone

/-! Compare the original raw sphere diagram and the compact probe over
the same strict marked refinements. -/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex VerdierClasses SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) {a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (v : a.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj)

private local instance probeRawKan (j : Marked (A := HypercoverIndex.ObjectClass.split J X) a) :
    (simplicialPresheafMappingSpace j.obj.left.obj.left ((Functor.const Cᵒᵖ).obj K.obj)).KanComplex :=
  let := K.property
  HypercoverColimit.kanComplex_constColimitMappingSpace j.obj.left.obj.left K.obj

abbrev ProbeLift := CategoryTheory.uliftFunctor.{u + 2, u + 1}
abbrev liftedRawDiagram (n : ℕ) :=
  (markedSource (A := HypercoverIndex.ObjectClass.split J X) a (n + 1) v ⋙ CategoryTheory.uliftFunctor.{u + 1, u}) ⋙ ProbeLift.{u}

def originalProbeStageCompare (n : ℕ) (P : OriginalMarkedProbeComparison K v n) (j : Marked (A := HypercoverIndex.ObjectClass.split J X) a) :
    (liftedRawDiagram K v n).obj (op j) ≃ P.diagram.obj (op j) :=
  Equiv.ulift.trans (Equiv.ulift.trans ((sphereClassesEquivHomotopyGroup (mark j).hom.left v).trans
    ((originalProbeStageChartGroup K (originalProbeMarkedMap K v j) n).trans (P.stage j).symm)))

theorem originalProbeStageCompare_apply (n : ℕ) (P : OriginalMarkedProbeComparison K v n) (j : Marked (A := HypercoverIndex.ObjectClass.split J X) a)
    (c : (liftedRawDiagram K v n).obj (op j)) :
    P.stage j (originalProbeStageCompare K v n P j c) =
      originalProbeStageChartGroup K (originalProbeMarkedMap K v j) n
        (sphereClassesEquivHomotopyGroup (mark j).hom.left v c.down.down) := by
  unfold originalProbeStageCompare
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

def originalProbeDiagramIso (n : ℕ) (P : OriginalMarkedProbeComparison K v n) :
    liftedRawDiagram K v n ≅ P.diagram :=
  NatIso.ofComponents (fun j => (originalProbeStageCompare K v n P j.unop).toIso) (by
    intro j k f
    apply ConcreteCategory.hom_ext
    intro c
    apply (P.stage k.unop).injective
    let d := sphereClassesEquivHomotopyGroup (mark j.unop).hom.left v c.down.down
    let d' := sphereClassesEquivHomotopyGroup (mark k.unop).hom.left v ((markedSource (A := HypercoverIndex.ObjectClass.split J X) a (n + 1) v).map f c.down.down)
    let E := originalProbeStageChartGroup K (originalProbeMarkedMap K v k.unop) n
    let g := (originalProbeRefinement K f.unop.hom.left).hom
    let h := originalProbeMarkedRefinement_point K v f.unop
    change P.stage k.unop (originalProbeStageCompare K v n P k.unop ((liftedRawDiagram K v n).map f c)) =
      P.stage k.unop (P.diagram.map f (originalProbeStageCompare K v n P j.unop c))
    calc
      _ = E d' := originalProbeStageCompare_apply K v n P k.unop _
      _ = map g _ h (originalProbeStageChartGroup K (originalProbeMarkedMap K v j.unop) n d) :=
        (congrArg E (rawSphereCoordinate_natural K v n f.unop c.down.down)).trans
          (originalProbeStageChartGroup_refinement K v n f.unop d).symm
      _ = _ := (congrArg (map g _ h) (originalProbeStageCompare_apply K v n P j.unop c).symm).trans
        (originalProbeComparison_refinement K v n P f.unop _).symm)

end
end HigherToposTheory.HoyoisEquivalenceRecognition

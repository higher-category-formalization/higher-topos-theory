module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceStageGroups
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeApexLeg
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeDiagramIso
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-! Recognize the exact original raw sphere cocone using the colimiting
compact probe and the common path supplied by the original marks. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HypercoverIndex VerdierClasses SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) {a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (v : a.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj)

private abbrev Y := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj

variable {z : (Y (J := J) (X := X) K) _⦋0⦌}

/-- A colimiting probe with the exact native source tracks gives the
ordinary colimit of the original transported raw sphere cocone. -/
def isColimit_originalMarkedRawSphereCocone_of_probe (n : ℕ) (paths : MarkedRawSourcePaths K v (z := z))
    (P : OriginalMarkedProbeComparison K v n) :
    IsColimit (originalMarkedRawSphereCocone K v n paths) := by
  let : (Y (J := J) (X := X) K).KanComplex := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).property
  refine Classical.choice ?_
  obtain ⟨t, ht⟩ := exists_originalMarkedProbeAnchorPath K v paths
  let R := ProbeLift.{u}.mapCocone (originalMarkedRawSphereCocone K v n paths)
  let E := originalProbeDiagramIso K v n P
  let Q := (Cocone.precompose E.hom).obj P.cone
  let T := P.apex.trans (edgeGroupTransport n t)
  let i : R.pt ≅ Q.pt := (Equiv.ulift.trans T.symm).toIso
  have iso : R ≅ Q := by
    refine Cocone.ext i (fun j => ?_)
    apply ConcreteCategory.hom_ext
    intro c
    apply T.injective
    let b := originalProbeStageCompare K v n P j.unop c
    let : K.obj.KanComplex := K.property
    let : (simplicialPresheafMappingSpace j.unop.obj.left.obj.left
        ((Functor.const Cᵒᵖ).obj K.obj)).KanComplex :=
      HypercoverColimit.kanComplex_constColimitMappingSpace j.unop.obj.left.obj.left K.obj
    let d := sphereClassesEquivHomotopyGroup (mark j.unop).hom.left v c.down.down
    have hc := originalProbeStageCompare_apply K v n P j.unop c
    have h := originalProbeComparison_leg_at_apex K v paths n P t ht j.unop b d hc
    let z' := (originalMarkedRawSphereCocone K v n paths).ι.app j c.down
    change T (T.symm z') = T (P.cone.ι.app j b)
    exact (T.apply_symm_apply z').trans h.symm
  exact ⟨isColimitOfReflects ProbeLift.{u}
    (((IsColimit.precomposeHomEquiv E P.cone).symm P.colimit).ofIsoColimit iso.symm)⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition

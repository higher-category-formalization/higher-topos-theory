module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictKanFiber
import all HigherToposTheory.Chapter1.EnrichedDiagramHomotopyEvaluation

/-! A strict based Kan map gives an arrow in the exact strict slice,
with its literal map as the underlying enriched component. -/

open CategoryTheory EnrichedOrdinaryCategory Opposite MonoidalCategory Limits SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open BifibrantSliceNerve EnrichedFunctorCategory

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

private abbrev liftKanMap {Y Z : KanCat.{u}} (f : Y ⟶ Z) :=
  transportComponent L (A := (KanCat.{u})ᵒᵖ) f.op

private theorem liftKanMap_comp {X Y Z : KanCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    liftKanMap g ≫ liftKanMap f = liftKanMap (f ≫ g) := by
  apply (eHomEquiv SSet.{u+1}).injective
  change ForgetEnrichment.homTo SSet.{u+1} (liftKanMap g ≫ liftKanMap f) =
    ForgetEnrichment.homTo SSet.{u+1} (liftKanMap (f ≫ g))
  rw [point_comp_whiskerLeft, show eHomWhiskerLeft SSet.{u+1}
    (ForgetEnrichment.of SSet.{u+1} (show KOp.{u} from op Z)) (liftKanMap f) =
      L.map (eHomWhiskerLeft SSet.{u} (op Z) f.op) from whiskerLeft_transport L (op Z) f.op]
  rw [liftKanMap, liftKanMap, transportComponent, transportComponent, ForgetEnrichment.homTo_homOf,
    ForgetEnrichment.homTo_homOf, Category.assoc, ← L.map_comp]
  exact congrArg (fun q => Functor.LaxMonoidal.ε L ≫ L.map q)
    (eHomEquiv_comp_eHomWhiskerLeft (V := SSet.{u}) g.op f.op).symm

private abbrev StrictKanOver :=
  Over (ForgetEnrichment.of SSet.{u+1} kPoint.{u})

/-- A Kan map with the exact basepoint equality is a morphism between
the original strict comparison vertices in opposite variance. -/
def originalStrictPointedMap {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌)
    (f : Y ⟶ Z) (hf : f.hom.app (op ⦋0⦌) y = z) :
    (show StrictKanOver.{u} from originallyPointed (Y := Z) z) ⟶
      (show StrictKanOver.{u} from originallyPointed (Y := Y) y) := by
  refine Over.homMk (U := (show StrictKanOver.{u} from originallyPointed z))
    (V := (show StrictKanOver.{u} from originallyPointed y)) (liftKanMap f) ?_
  change liftKanMap f ≫ liftKanMap (pointHom (Y := Y) y) = liftKanMap (pointHom (Y := Z) z)
  rw [liftKanMap_comp]
  apply congrArg liftKanMap
  apply ObjectProperty.hom_ext
  exact (SSet.const_comp y f.hom).trans (congrArg SSet.const hf)

/-- The enrichment point of the same strict arrow projects to the
literal map, including the universe lift. -/
theorem originalStrictPointedMap_fst {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌)
    (f : Y ⟶ Z) (hf : f.hom.app (op ⦋0⦌) y = z) :
    (strictFibers kPoint.{u}).point (originalStrictPointedMap y z f hf) ≫
        pullback.fst (strictRestriction y z) (strictTargetPoint z) =
      (Functor.Monoidal.εIso L).hom ≫ L.map (eHomEquiv SSet.{u} (C := KanCat.{u}ᵒᵖ) f.op) := by
  let F := strictFibers kPoint.{u}
  have h := F.point_ι (originalStrictPointedMap y z f hf)
  refine h.trans ?_
  change ForgetEnrichment.homTo SSet.{u+1} (liftKanMap f) = _
  exact ForgetEnrichment.homTo_homOf _ _

end
end HigherToposTheory.HoyoisEquivalenceRecognition

module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.PrismWhiskerEvaluation
import HigherToposTheory.Chapter1.CoherentRealizationUniverseLift
import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter6.AdjunctionUniverseLift

/-! Whiskering and evaluation descend from the actual lifted enrichment
to the original Kan mapping sets, preserving the whole path simplex. -/

open CategoryTheory EnrichedCategory Opposite SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CategoryTheory.Functor.LaxMonoidal
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition


universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev L := SSet.uliftFunctor.{u + 1, u}
private abbrev D := TransportEnrichment L.{u} KanCat.{u}

private abbrev liftHomInterval {H : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ H) :
    (Δ[1] : SSet.{u + 1}) ⟶ L.obj H :=
  (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map f

private abbrev downHomInterval {H : SSet.{u}} (f : (Δ[1] : SSet.{u + 1}) ⟶ L.obj H) :
    (Δ[1] : SSet.{u}) ⟶ H :=
  SSet.yonedaEquiv.symm (SSet.yonedaEquiv f).down

private theorem yonedaEquiv_liftHomInterval {H : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ H) :
    SSet.yonedaEquiv (liftHomInterval f) = ULift.up (SSet.yonedaEquiv f) := rfl

private theorem liftHomInterval_down {H : SSet.{u}} (f : (Δ[1] : SSet.{u + 1}) ⟶ L.obj H) :
    liftHomInterval (downHomInterval f) = f := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_liftHomInterval, Equiv.apply_symm_apply]
  rfl

private theorem liftHomInterval_compFamilies {A B C : KanCat.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ ((ihom A.obj).obj B.obj))
    (g : (Δ[1] : SSet.{u}) ⟶ ((ihom B.obj).obj C.obj)) :
    lift (liftHomInterval f) (liftHomInterval g) ≫
      eComp SSet.{u + 1} (C := D) A B C =
      liftHomInterval (lift f g ≫ MonoidalClosed.comp A.obj B.obj C.obj) := by
  apply SSet.yonedaEquiv.injective
  let m := MonoidalClosed.comp A.obj B.obj C.obj
  with_unfolding_all
    change (μ L _ _ ≫ L.map m).app (op ⦋1⦌)
      (ULift.up (SSet.yonedaEquiv f), ULift.up (SSet.yonedaEquiv g)) =
        ULift.up (m.app (op ⦋1⦌) (SSet.yonedaEquiv f, SSet.yonedaEquiv g))
  exact uliftFunctor_transport_comp_app _ _ _ _

/-- The lifted whisker by a fixed target map, evaluated at a point,
is the lift of the actual postcomposed native path. -/
private theorem liftedWhisker_post {A B C : KanCat.{u}} (p : A.obj _⦋0⦌)
    (f : (Δ[1] : SSet.{u + 1}) ⟶ L.obj ((ihom A.obj).obj B.obj)) (g : B ⟶ C) :
    lift f (liftHomInterval (curry (fst B.obj (Δ[1] : SSet.{u}) ≫ g.hom))) ≫
      eComp SSet.{u + 1} (C := D) A B C ≫ L.map (evalAtVertex p C.obj) =
        liftHomInterval (downHomInterval f ≫ evalAtVertex p B.obj ≫ g.hom) := by
  have hc := liftHomInterval_compFamilies (A := A) (B := B) (C := C)
    (downHomInterval f) (curry (fst B.obj (Δ[1] : SSet.{u}) ≫ g.hom))
  rw [liftHomInterval_down] at hc
  rw [← Category.assoc, hc]
  simpa only [liftHomInterval, Category.assoc, ← L.map_comp] using
    congrArg liftHomInterval (evaluation_compFamily_post p (downHomInterval f) g.hom)

/-- The lifted whisker by a fixed source map evaluates at the literal
image of the point in the original Kan enrichment. -/
private theorem liftedWhisker_pre {A B C : KanCat.{u}} (p : A.obj _⦋0⦌) (f : A ⟶ B)
    (g : (Δ[1] : SSet.{u + 1}) ⟶ L.obj ((ihom B.obj).obj C.obj)) :
    lift (liftHomInterval (curry (fst A.obj (Δ[1] : SSet.{u}) ≫ f.hom))) g ≫
      eComp SSet.{u + 1} (C := D) A B C ≫ L.map (evalAtVertex p C.obj) =
        liftHomInterval (downHomInterval g ≫ evalAtVertex (f.hom.app (op ⦋0⦌) p) C.obj) := by
  have hc := liftHomInterval_compFamilies (A := A) (B := B) (C := C)
    (curry (fst A.obj (Δ[1] : SSet.{u}) ≫ f.hom)) (downHomInterval g)
  rw [liftHomInterval_down] at hc
  rw [← Category.assoc, hc]
  simpa only [liftHomInterval, Category.assoc, ← L.map_comp] using
    congrArg liftHomInterval (evaluation_compFamily_pre p f.hom (downHomInterval g))

end

end HigherToposTheory.HoyoisEquivalenceRecognition

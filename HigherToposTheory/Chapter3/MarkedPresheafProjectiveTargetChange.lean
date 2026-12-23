module

public import HigherToposTheory.Chapter3.MarkedPresheafProjectiveModel
public import HigherToposTheory.Chapter3.MarkedPresheafFullyFaithfulExtension
import all HigherToposTheory.Chapter3.MarkedPresheafFullyFaithfulExtension
import all HigherToposTheory.Chapter3.MarkedEvaluationFree
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
import Mathlib.CategoryTheory.Adjunction.Mates

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory
  HomotopicalAlgebra MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)

private abbrev freeThenExtendAdjunction (b : B) :=
  (freeMarkedEvaluationAdjunction b).comp (extendAdjunction i)

/-- The actual enriched extension of a free marked diagram is the free
marked diagram at the new label. -/
def extendFreeMarkedEvaluationIso (b : B) :
    freeMarkedEvaluation b ⋙ extend i ≅ freeMarkedEvaluation (i.obj b) :=
  (conjugateIsoEquiv (freeMarkedEvaluationAdjunction (i.obj b))
    (freeThenExtendAdjunction i b)).symm (restrictionValueNatIso i b).symm

private def extendFreeUnit {b : B} (M : MarkedSSet.{u}) :
    (freeMarkedEvaluation b).obj M ⟶ (restrict i).obj ((freeMarkedEvaluation (i.obj b)).obj M) :=
  (extendAdjunction i).unit.app _ ≫ (restrict i).map ((extendFreeMarkedEvaluationIso i b).hom.app M)

private theorem extendFreeUnit_eq {b : B} (M : MarkedSSet.{u}) :
    extendFreeUnit i M = freeLift (b := b)
      (F := (restrict i).obj ((freeMarkedEvaluation (i.obj b)).obj M))
      (freeUnit (i.obj b) M) := by
  let a := freeMarkedEvaluationAdjunction b
  let d := freeMarkedEvaluationAdjunction (i.obj b)
  let e := restrictionValueNatIso i b
  let c := freeThenExtendAdjunction i b
  let α := extendFreeMarkedEvaluationIso i b
  let U := (freeMarkedEvaluation (i.obj b)).obj M
  have q : d.unit.app M ≫ e.inv.app U =
      c.unit.app M ≫ (restrict i ⋙ evaluate b).map (α.hom.app M) :=
    unit_conjugateEquiv_symm d c e.inv M
  have hu {C : SmallSimplicialCategory.{u}} (x : C) : (freeMarkedEvaluationAdjunction x).unit.app M = freeUnit x M := by
    change freeUnit x M ≫ component (𝟙 (freeMarkedDiagram x M)) x = _
    have hid : component (𝟙 (freeMarkedDiagram x M)) x = 𝟙 (freeValue x x M) :=
      (evaluate x).map_id (freeMarkedDiagram x M)
    exact (congrArg (freeUnit x M ≫ ·) hid).trans (Category.comp_id _)
  have h := Adjunction.comp_unit_app a (extendAdjunction i) M
  change c.unit.app M = a.unit.app M ≫ (evaluate b).map
    ((extendAdjunction i).unit.app ((freeMarkedEvaluation b).obj M)) at h
  have hUnit : d.unit.app M ≫ e.inv.app U = freeUnit (i.obj b) M := by
    change d.unit.app M ≫ 𝟙 _ = _
    exact (Category.comp_id _).trans (hu (i.obj b))
  have ha : (a.homEquiv M ((restrict i).obj U)) (extendFreeUnit i M) =
      freeUnit (i.obj b) M := by
    rw [Adjunction.homEquiv_unit]
    change a.unit.app M ≫ (evaluate b).map
      ((extendAdjunction i).unit.app _ ≫ (restrict i).map (α.hom.app M)) = _
    rw [Functor.map_comp, ← Category.assoc]
    exact (congrArg (· ≫ (restrict i ⋙ evaluate b).map (α.hom.app M)) h.symm).trans
      (q.symm.trans hUnit)
  exact (a.homEquiv M ((restrict i).obj U)).injective
    (ha.trans ((freeHomEquiv b M ((restrict i).obj U)).apply_symm_apply _).symm)

private theorem extendFreeUnit_component {b : B} (M : MarkedSSet.{u}) (x : B) :
    component (extendFreeUnit i (b := b) M) x =
      (MarkedSSet.sharp.map (i.map x b)) ▷ M := by
  rw [extendFreeUnit_eq i M, freeLift_component]
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨g, v⟩
  have hc := ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{u} (i.obj x) (i.obj b)) n)
    ((i.map x b).app n g)
  change (eComp SSet.{u} (i.obj x) (i.obj b) (i.obj b)).app n
    ⟨(i.map x b).app n g, (eId SSet.{u} (i.obj b)).app n PUnit.unit⟩ =
      (i.map x b).app n g at hc
  let F := (freeMarkedEvaluation (i.obj b)).obj M
  have hRestrict := SimplicialPresheafDiagram.restrict_action i F.diagram x b
  have hFree := congrArg MarkedSSet.Hom.hom (freeMarkedDiagram_action (i.obj b) (i.obj x) (i.obj b) M)
  change F.diagram.presheaf.action (i.obj x) (i.obj b) =
    (freeAction (i.obj b) (i.obj x) (i.obj b) M).hom at hFree
  change (((SimplicialPresheafDiagram.restrict i).obj F.diagram).presheaf.action x b).app n
      ⟨g, ((eId SSet.{u} (i.obj b)).app n PUnit.unit, v)⟩ = ⟨(i.map x b).app n g, v⟩
  rw [hRestrict, SimplicialPresheafDiagram.restrictionAction, hFree]
  exact Prod.ext hc rfl

/-- The original enriched extension unit on a free marked diagram is tested
at each label by the map of the corresponding sharply marked Hom. -/
theorem projectiveWeakEquivalences_extendUnit_free
    (h : ∀ x y : B, MarkedSSet.absoluteCartesianEquivalences (MarkedSSet.sharp.map (i.map x y)))
    (b : B) (M : MarkedSSet.{u}) :
    projectiveWeakEquivalences B ((extendAdjunction i).unit.app ((freeMarkedEvaluation b).obj M)) := by
  intro x
  let W := MarkedSSet.absoluteCartesianEquivalences.{u}
  let m := (extendAdjunction i).unit.app ((freeMarkedEvaluation b).obj M)
  let E := evaluate x
  let r := (restrict i).map ((extendFreeMarkedEvaluationIso i b).hom.app M)
  have hr : W (E.map r) := MarkedSSet.isCartesianEquivalence_of_isIso (MarkedSSet.overPointFunctor.map (E.map r))
  have hp : W (E.map (m ≫ r)) := by
    change W (component (extendFreeUnit i (b := b) M) x)
    rw [extendFreeUnit_component]
    have hd : (MarkedSSet.sharp.map (i.map x b) ▷ M) ≫ (β_ _ _).hom =
        (β_ _ _).hom ≫ M ◁ MarkedSSet.sharp.map (i.map x b) :=
      BraidedCategory.braiding_naturality_left _ _
    have hSrc : W ((β_ (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] b)) M).hom) :=
      MarkedSSet.isCartesianEquivalence_of_isIso (MarkedSSet.overPointFunctor.map _)
    have hTgt : W ((β_ (MarkedSSet.sharp.obj (i.obj x ⟶[SSet.{u}] i.obj b)) M).hom) :=
      MarkedSSet.isCartesianEquivalence_of_isIso (MarkedSSet.overPointFunctor.map _)
    exact W.of_postcomp _ _ hTgt (hd.symm ▸ W.comp_mem _ _ hSrc (absolute_whiskerLeft M (h x b)))
  rw [Functor.map_comp] at hp
  exact W.of_postcomp _ _ hr hp

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram

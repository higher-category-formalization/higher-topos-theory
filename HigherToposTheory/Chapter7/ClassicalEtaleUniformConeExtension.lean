module

import all HigherToposTheory.Chapter5.FixedShapeLimitCompletion
import all HigherToposTheory.Chapter5.FunctorFactorizationSystem
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedPointedSourceChart

/-! Lift one coefficient-parametrized edge to the stipulated colimit cones. -/

open CategoryTheory CategoryTheory.Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- The colimit completion used by `exists_boundedSourceConeComparison`
lifts a single base edge over the entire coefficient diagram. Both families
of cones are kept fixed. -/
private theorem exists_spaceColimitConeFamilyComparison {I B : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} I]
    {q r : B ⟶ (ihom (simplicialRightCone I)).obj spaces.{u}}
    (hq : ∀ b : B _⦋0⦌, IsColimitDiagram
      ((functionSpaceVertexEquiv _ _).symm (q.app (op ⦋0⦌) b)))
    (hr : ∀ b : B _⦋0⦌, IsColimitDiagram
      ((functionSpaceVertexEquiv _ _).symm (r.app (op ⦋0⦌) b)))
    (e : let p := (MonoidalClosed.pre (simplicialRightConeDiagram.app I)).app spaces.{u}
      Edge (functionSpaceVertexEquiv _ _ (q ≫ p)) (functionSpaceVertexEquiv _ _ (r ≫ p)))
    (he : IsIso (homMk e)) :
    ∃ t : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ r),
      IsIso (homMk t) ∧
        ((ihom B).map ((MonoidalClosed.pre (simplicialRightConeDiagram.app I)).app spaces.{u})).app
          (op ⦋1⦌) t.edge = e.edge := by
  let S := spaces.{u}
  let D := colimitCones I S
  let p := (MonoidalClosed.pre (simplicialRightConeDiagram.app I)).app S
  let ρ := completeColimitRestriction I S
  obtain ⟨_, _, _, _, hρ⟩ := exists_colimitCompletion (K := I) (C := S)
    (fun f ↦ exists_colimitDiagram_spaces f)
  let v : B ⟶ D.toSSet :=
    Subcomplex.lift q (range_le_fullSubcategory_of_vertices _ _ hq)
  let w : B ⟶ D.toSSet :=
    Subcomplex.lift r (range_le_fullSubcategory_of_vertices _ _ hr)
  have hv : v ≫ D.ι = q := Subcomplex.lift_ι _ _
  have hw : w ≫ D.ι = r := Subcomplex.lift_ι _ _
  have hvρ : v ≫ ρ = q ≫ p := by
    change v ≫ D.ι ≫ p = q ≫ p
    rw [← Category.assoc, hv]
  have hwρ : w ≫ ρ = r ≫ p := by
    change w ≫ D.ι ≫ p = r ≫ p
    rw [← Category.assoc, hw]
  let a := functionSpaceVertexEquiv _ _ v
  let b := functionSpaceVertexEquiv _ _ w
  have ha := (functionSpaceVertexEquiv_post v ρ).trans (congrArg (functionSpaceVertexEquiv _ _) hvρ)
  have hb := (functionSpaceVertexEquiv_post w ρ).trans (congrArg (functionSpaceVertexEquiv _ _) hwρ)
  let m := (ihom B).map ρ
  have hm : trivialKanFibrations m := trivialKanFibrations_ihom_map hρ
  obtain ⟨t, ht⟩ := exists_edge_lift_of_trivialKanFibrations hm a b (e.ofEq ha.symm hb.symm)
  let : (mapHomotopyCategory m).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (categoricalEquivalences_of_trivialKanFibrations' hm)
  have hIso : IsIso ((mapHomotopyCategory m).map (homMk t)) := by
    rw [mapHomotopyCategory_map_homMk]
    exact isIso_homMk_of_edge_eq e (t.map m) ht.symm he
  have htIso : IsIso (homMk t) := isIso_of_reflects_iso _ (mapHomotopyCategory m)
  let i := (ihom B).map D.ι
  have hi := (functionSpaceVertexEquiv_post v D.ι).trans (congrArg (functionSpaceVertexEquiv _ _) hv)
  have hj := (functionSpaceVertexEquiv_post w D.ι).trans (congrArg (functionSpaceVertexEquiv _ _) hw)
  refine ⟨(t.map i).ofEq hi hj, ?_, ?_⟩
  · have hti : IsIso (homMk (t.map i)) := by
      rw [← mapHomotopyCategory_map_homMk]
      exact (mapHomotopyCategory i).map_isIso (homMk t)
    exact isIso_homMk_of_edge_eq (t.map i) _ rfl hti
  · change (i ≫ (ihom B).map p).app (op ⦋1⦌) t.edge = e.edge
    rw [← Functor.map_comp]
    exact ht

end

end HigherToposTheory.HoyoisEquivalenceRecognition

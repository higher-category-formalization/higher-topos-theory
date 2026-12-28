module

public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.CompletedComponentIndex
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.CompletedComponentIndex
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.OriginalRefinementComponents
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import LeanFormalizations.Quasicategories.HomotopyPullbackFullness

/-! Read the ordinary index comparison on the actual vertices and edges,
using a representative of each component class. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisDegreeZero

open HoyoisLocalizedComparison CoherentHypercoverIndex HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

private abbrev E := simplicialNerveOppositeIso (KanIndex (ObjectClass.split J X))

private abbrev toCompleted :
    (comparisonIndex J X).HomotopyCategory ⥤ ComponentCategory.{u} ((KanIndex (ObjectClass.split J X))ᵒᵖ) :=
  mapHomotopyCategory (E (J := J) (X := X)).hom ⋙
    nerveHomotopyCategoryToComponents ((KanIndex (ObjectClass.split J X))ᵒᵖ)

private instance : (toCompleted (J := J) (X := X)).IsEquivalence := by
  let : (mapHomotopyCategory (E (J := J) (X := X)).hom).IsEquivalence :=
    (Cat.equivOfIso (SSet.hoFunctor.mapIso (E (J := J) (X := X)))).isEquivalence_functor
  infer_instance

private abbrev fromOriginal :
    (ComponentCategory.{u} (Index (ObjectClass.split J X)))ᵒᵖ ⥤ ComponentCategory.{u} ((KanIndex (ObjectClass.split J X))ᵒᵖ) :=
  (oppositeComponentEquiv (J := J) (X := X)).inverse ⋙
    (completedOpComponentsEquivalence (J := J) (X := X)).functor

/-- The actual vertex of the opposite coherent nerve belonging to a split hypercover. -/
public def refinementStage (a : Index (ObjectClass.split J X)) : (comparisonIndex J X) _⦋0⦌ :=
  (E (J := J) (X := X)).inv.app (op ⦋0⦌)
    ((simplicialNerveVertexEquiv ((KanIndex (ObjectClass.split J X))ᵒᵖ)).symm (op (complete a)))

private theorem stage_toCompleted (a : Index (ObjectClass.split J X)) :
    (toCompleted (J := J) (X := X)).obj (HomotopyCategory.mk (refinementStage a)) =
      (fromOriginal (J := J) (X := X)).obj (op (of.{u} a)) := by
  change of (simplicialNerveVertexEquiv ((KanIndex (ObjectClass.split J X))ᵒᵖ)
    ((E (J := J) (X := X)).hom.app (op ⦋0⦌) (refinementStage a))) = _
  rw [show (E (J := J) (X := X)).hom.app (op ⦋0⦌) (refinementStage a) =
    (simplicialNerveVertexEquiv ((KanIndex (ObjectClass.split J X))ᵒᵖ)).symm (op (complete a)) from
      Iso.inv_hom_id_app_apply _ _ _, Equiv.apply_symm_apply]
  rfl

private theorem transportId {D : Type*} [Category* D] {a b : D} (h : a = b) :
    eqToHom h ≫ 𝟙 b ≫ eqToHom h.symm = 𝟙 a := by
  subst b
  simp

private theorem transportCancel {D : Type*} [Category* D] {a b c d : D}
    (h : a = b) (k : c = d) (f : b ⟶ d) :
    (eqToHom h ≫ f ≫ eqToHom k.symm) ≫ eqToHom k = eqToHom h ≫ f := by
  subst b d
  simp

/-- The original component category, mapped into the homotopy category of
the completed nerve with the specified original vertices. -/
public def literalComponentStageFunctor :
    (ComponentCategory.{u} (Index (ObjectClass.split J X)))ᵒᵖ ⥤ (comparisonIndex J X).HomotopyCategory := by
  let F := toCompleted (J := J) (X := X)
  let : F.IsEquivalence := inferInstanceAs (toCompleted (J := J) (X := X)).IsEquivalence
  let G := fromOriginal (J := J) (X := X)
  refine { obj a := HomotopyCategory.mk (refinementStage (show Index (ObjectClass.split J X) from a.unop))
           map {a b} f := F.preimage (eqToHom (stage_toCompleted a.unop) ≫ G.map f ≫
             eqToHom (stage_toCompleted b.unop).symm)
           map_id := ?_
           map_comp := ?_ }
  · intro a
    apply F.map_injective
    rw [Functor.map_preimage, F.map_id]
    refine (congrArg (fun g => eqToHom (stage_toCompleted a.unop) ≫ g ≫
      eqToHom (stage_toCompleted a.unop).symm) (G.map_id a)).trans ?_
    exact transportId (stage_toCompleted a.unop)
  · intro a b c f g
    apply F.map_injective
    simp only [Functor.map_preimage, Functor.map_comp, Category.assoc,
      eqToHom_refl, Category.id_comp]

/-- The comparison is a categorical equivalence because its composite with the
completed-nerve equivalence is the original completion on component classes. -/
public instance literalComponentStageFunctor_isEquivalence : (literalComponentStageFunctor (J := J) (X := X)).IsEquivalence := by
  let F := toCompleted (J := J) (X := X)
  let : F.IsEquivalence := inferInstanceAs (toCompleted (J := J) (X := X)).IsEquivalence
  let G := fromOriginal (J := J) (X := X)
  let H := literalComponentStageFunctor (J := J) (X := X)
  let e : H ⋙ F ≅ G := NatIso.ofComponents (fun a => eqToIso (stage_toCompleted a.unop)) (by
    intro a b f
    change F.map (F.preimage _) ≫ _ = _
    rw [Functor.map_preimage]
    exact transportCancel (stage_toCompleted a.unop) (stage_toCompleted b.unop) (G.map f))
  let : (H ⋙ F).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_right H F

/-- The actual edge of the original strict refinement in the completed opposite nerve. -/
public def literalRefinementEdge {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    Edge (refinementStage b) (refinementStage a) :=
  (simplicialNerveEdge (show op (complete b) ⟶ op (complete a) from Quiver.Hom.op r)).map
    (E (J := J) (X := X)).inv


/-- The stage functor sends the ordinary class of the strict refinement to
the class of its actual completed nerve edge. -/
theorem literalComponentStageFunctor_refinement {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    literalComponentStageFunctor.map (Quiver.Hom.op (homMk (x := a) (y := b) (vertexEquiv a b r))) =
      HomotopyCategory.homMk (literalRefinementEdge r) := by
  apply (toCompleted (J := J) (X := X)).map_injective
  let e := E (J := J) (X := X)
  let f : op (complete b) ⟶ op (complete a) := Quiver.Hom.op r
  let G := fromOriginal (J := J) (X := X)
  let F := toCompleted (J := J) (X := X)
  let : F.IsEquivalence := inferInstanceAs (toCompleted (J := J) (X := X)).IsEquivalence
  let H := nerveHomotopyCategoryToComponents ((KanIndex (ObjectClass.split J X))ᵒᵖ)
  let d := simplicialNerveEdge f
  have hs : simplicialNerveVertex (op (complete b)) = e.hom.app (op ⦋0⦌) (refinementStage b) :=
    (Iso.inv_hom_id_app_apply e (op ⦋0⦌) (simplicialNerveVertex (op (complete b)))).symm
  have ht : simplicialNerveVertex (op (complete a)) = e.hom.app (op ⦋0⦌) (refinementStage a) :=
    (Iso.inv_hom_id_app_apply e (op ⦋0⦌) (simplicialNerveVertex (op (complete a)))).symm
  have he : (d.map e.inv).map e.hom = d.ofEq hs ht := by
    apply Edge.ext
    rw [Edge.map_edge, Edge.map_edge, Iso.inv_hom_id_app_apply]
    rfl
  have hh := congrArg H.map (homMk_ofEq d hs ht)
  rw [H.map_comp, H.map_comp, eqToHom_map, eqToHom_map, nerveHomotopyCategoryToComponents_map_edge] at hh
  have hr : G.map (Quiver.Hom.op (homMk (x := a) (y := b) (vertexEquiv a b r))) =
      (simplicialHomClassFunctor ((KanIndex (ObjectClass.split J X))ᵒᵖ)).map f :=
    (completedOpComponentsEquivalence_refinement r).trans (by
      apply congrArg homMk
      change completedVertex a b r =
        (eHomEquiv SSet.{u} (C := KanIndex (ObjectClass.split J X)) (X := complete a) (Y := complete b) r).app _ PUnit.unit
      rw [completedVertex_eq_unit, HypercoverExInfinity.completedPoint]
      rfl)
  change F.map (F.preimage (eqToHom (stage_toCompleted b) ≫ G.map _ ≫
      eqToHom (stage_toCompleted a).symm)) =
    H.map ((mapHomotopyCategory e.hom).map (HomotopyCategory.homMk (d.map e.inv)))
  rw [Functor.map_preimage, mapHomotopyCategory_map_homMk, he, hr]
  apply eq_of_heq
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact (comp_eqToHom_heq _ _).symm.trans ((heq_of_eq hh.symm).trans (eqToHom_comp_heq _ _))


end

end HigherToposTheory.HoyoisDegreeZero

module

public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.IndAmbientCones

/-!
# Small limits in the original presheaf quasicategory

Taking opposites reduces pointwise small limits to the existing pointwise
colimit theorem. The cone returns to the original diagram at a fixed
presheaf-value universe and with an independent ambient universe.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (fullyFaithfulSSetULift quasicategory_op quasicategory_ulift_iff)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in
private theorem exists_limitDiagram_of_opposite {K D : SSet.{v}} (d : K ⟶ D)
    (h : ∃ c : simplicialRightCone K.op ⟶ D.op,
      simplicialRightConeDiagram.app K.op ≫ c = opFunctor.map d ∧ IsColimitDiagram c) :
    ∃ q : simplicialLeftCone K ⟶ D, simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q := by
  obtain ⟨c, hc, hcolim⟩ := h
  let ff := opEquivalence.{v}.fullyFaithfulFunctor
  let q : simplicialLeftCone K ⟶ D := ff.preimage ((simplicialLeftConeOpIso K).hom ≫ c)
  have hq : opFunctor.map q = (simplicialLeftConeOpIso K).hom ≫ c := ff.map_preimage _
  have hOpp : oppositeLimitConeDiagram q = c := by
    rw [oppositeLimitConeDiagram, hq, Iso.inv_hom_id_assoc]
  refine ⟨q, ff.map_injective ?_, (isLimitDiagram_iff_isColimitDiagram_opposite q).2 (hOpp.symm ▸ hcolim)⟩
  change opFunctor.map (simplicialLeftConeDiagram.app K ≫ q) = opFunctor.map d
  rw [Functor.map_comp, ← simplicialLeftConeOpIso_inv_diagram, Category.assoc]
  change simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram q = opFunctor.map d
  rwa [hOpp]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_colimitDiagram_opSpaces {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (d : K ⟶ spaces.{u}.op) :
    ∃ c : simplicialRightCone K ⟶ spaces.{u}.op,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c := by
  let ff := opEquivalence.{u + 1}.fullyFaithfulFunctor
  let b : K.op ⟶ spaces.{u} := ff.preimage ((opFunctorCompOpFunctorIso.app K).hom ≫ d)
  have hb : opFunctor.map b = (opFunctorCompOpFunctorIso.app K).hom ≫ d := ff.map_preimage _
  let : FunctorToTypes.Small.{u} K.op := fun n ↦
    small_of_injective (opObjEquiv (X := K) (n := n)).injective
  obtain ⟨q, hq, _, hlim⟩ := exists_limitDiagram_spaces b
  let e := (opFunctorCompOpFunctorIso.app K).symm
  let c := oppositeLimitConeDiagram q
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  refine ⟨simplicialRightConeFunctor.map e.hom ≫ c, ?_,
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) c).1
      ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hlim)⟩
  have hc : simplicialRightConeDiagram.app K.op.op ≫ c = e.inv ≫ d := by
    dsimp only [c, oppositeLimitConeDiagram]
    rw [← Category.assoc, simplicialLeftConeOpIso_inv_diagram, ← Functor.map_comp, hq, hb]
    rfl
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
    Category.assoc]
  change e.hom ≫ (simplicialRightConeDiagram.app K.op.op ≫ c) = d
  rw [hc, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_colimitDiagram_opFunctorSpaces {K S : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (d : K ⟶ ((ihom S).obj spaces.{u}).op) :
    ∃ c : simplicialRightCone K ⟶ ((ihom S).obj spaces.{u}).op,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c := by
  let e := functorOppositeIso S spaces.{u}
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  let : ((ihom S).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory S spaces.{u}
  let : ((ihom S).obj spaces.{u}).op.Quasicategory := quasicategory_op
  let : ((ihom S.op).obj spaces.{u}.op).Quasicategory :=
    functorSimplicialSet_quasicategory S.op spaces.{u}.op
  obtain ⟨c, hc, hcolim⟩ := exists_colimitDiagram_functorSimplicialSet (d ≫ e.hom)
    (fun s ↦ exists_colimitDiagram_opSpaces ((d ≫ e.hom) ≫ evalAtVertex s spaces.{u}.op))
  exact ⟨c ≫ e.inv,
    by rw [← Category.assoc, hc, Category.assoc, Iso.hom_inv_id, Category.comp_id],
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c).2 hcolim⟩

set_option backward.isDefEq.respectTransparency false in
/-- Degreewise-small colimits survive enlargement of the ambient simplicial universe. -/
theorem PresheafAmbient.AdmitsSmallColimits.ulift {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D) :
    PresheafAmbient.AdmitsSmallColimits.{u} (IndAmbient.lift.{u + 1, w}.obj D) := by
  intro K hK d
  let : FunctorToTypes.Small.{u + 1} K := fun n ↦
    Small.mk' ((equivShrink.{u} (K.obj n)).trans Equiv.ulift.{u + 1}.symm)
  let J := FunctorToTypes.shrink.{u + 1} K
  let e := IndAmbient.shrinkLiftIso.{u + 1, w} K
  let : FunctorToTypes.Small.{u} J := fun n ↦
    small_of_injective ((e.app n).toEquiv.injective.comp ULift.up_injective)
  let ff := fullyFaithfulSSetULift.{u + 1, w}
  let b := ff.preimage (e.hom ≫ d)
  have hb : IndAmbient.lift.{u + 1, w}.map b = e.hom ≫ d := ff.map_preimage _
  obtain ⟨c, hc, hcolim⟩ := hD b
  let q := IndAmbient.liftCone.{u + 1, w} c
  let : (IndAmbient.lift.{u + 1, w}.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  refine ⟨simplicialRightConeFunctor.map e.inv ≫ q, ?_,
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) q).1
      ((IndAmbient.isColimitDiagram_liftCone_iff c).2 hcolim)⟩
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
    Category.assoc, show q = IndAmbient.liftCone c from rfl,
    IndAmbient.liftCone_diagram, hc, hb, Iso.inv_hom_id_assoc]

/-- The original small-space presheaves have limits of every degreewise-small
shape in the common ambient simplicial universe. -/
theorem PresheafAmbient.exists_limitDiagram (A : SSet.{u}) {K : SSet.{max (u + 1) w}}
    [FunctorToTypes.Small.{u} K] (d : K ⟶ PresheafAmbient.presheaves.{u, w} A) :
    ∃ q : simplicialLeftCone K ⟶ PresheafAmbient.presheaves.{u, w} A,
      simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q := by
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves A).op.Quasicategory := quasicategory_op
  have h : PresheafAmbient.AdmitsSmallColimits.{u} (printedPresheaves A).op :=
    fun {_} _ d ↦ exists_colimitDiagram_opFunctorSpaces d
  apply exists_limitDiagram_of_opposite d
  let : FunctorToTypes.Small.{u} K.op := fun n ↦
    small_of_injective (opObjEquiv (X := K) (n := n)).injective
  exact h.ulift (opFunctor.map d)

end HigherToposTheory

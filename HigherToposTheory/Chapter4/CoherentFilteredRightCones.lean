module

public import HigherToposTheory.Chapter3.CoherentUnstraighteningPullback
public import HigherToposTheory.Chapter4.StrictFilteredRightCones
import all HigherToposTheory.Chapter4.StrictFilteredRightCones
import LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences

/-!
# The restriction inclusion for a strict Kan cocone

The opposite of the coherent unstraightening of the extended cocone
lies over the actual simplicial right cone. The literal base inclusion
is the map tested for geometric weak equivalence in condition (3) of
[HTT Proposition 3.3.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=237).
For a filtered index this condition is equivalent to the ordinary
colimit comparison being a geometric weak equivalence.
-/

public section

open CategoryTheory Limits SSet
open HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : Type u} [SmallCategory C] {F : C ⥤ SSet.{u}}

private abbrev coherentRightConeBaseIso (C : Type u) [SmallCategory C] :
    (nerve (OrdinaryRightCone C)).op.op ≅ simplicialRightCone (nerve C) :=
  (opFunctorCompOpFunctorIso.app (nerve (OrdinaryRightCone C))) ≪≫ OrdinaryRightCone.nerveIso C

/-- The opposite coherent unstraightening of the extended cocone, projected
to the actual simplicial right cone. -/
def coherentUnstraighteningRightConeProjection (c : Cocone F) :
    (ordinaryOppositeUnstraightening (coconeExtendToRightCone c)).left.op ⟶ simplicialRightCone (nerve C) :=
  opFunctor.map (ordinaryOppositeUnstraightening (coconeExtendToRightCone c)).hom ≫
    (coherentRightConeBaseIso C).hom

/-- The map into the opposite coherent unstraightening induced by inclusion
of the original indexing category. -/
def coherentUnstraighteningRightConeReindex (c : Cocone F) :
    (ordinaryOppositeUnstraightening F).left.op ⟶
      (ordinaryOppositeUnstraightening (coconeExtendToRightCone c)).left.op :=
  opFunctor.map (ordinaryOppositeUnstraighteningReindex (OrdinaryRightCone.incl C) (coconeExtendToRightCone c))

private theorem coherentRightConeBaseIso_naturality (C : Type u) [SmallCategory C] :
    opFunctor.map (opFunctor.map (nerveMap (OrdinaryRightCone.incl C))) ≫ (coherentRightConeBaseIso C).hom =
      (opFunctorCompOpFunctorIso.app (nerve C)).hom ≫ simplicialRightConeDiagram.app (nerve C) := by
  rw [Iso.trans_hom, ← Category.assoc, Iso.app_hom, ← Functor.comp_map, opFunctorCompOpFunctorIso.hom.naturality,
    Category.assoc]
  exact congrArg ((opFunctorCompOpFunctorIso.app (nerve C)).hom ≫ ·) (OrdinaryRightCone.nerveIso_hom_base C)

/-- The actual restriction of the left-facing coherent unstraightening
over the simplicial right cone is given by ordinary reindexing. -/
theorem isPullback_coherentUnstraighteningRightConeBase (c : Cocone F) :
    IsPullback (coherentUnstraighteningRightConeReindex c)
      (opFunctor.map (ordinaryOppositeUnstraightening F).hom ≫ (opFunctorCompOpFunctorIso.app (nerve C)).hom)
      (coherentUnstraighteningRightConeProjection c) (simplicialRightConeDiagram.app (nerve C)) := by
  let : PreservesLimits opFunctor.{u} := SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  have h := (isPullback_ordinaryOppositeUnstraighteningReindex (OrdinaryRightCone.incl C)
    (coconeExtendToRightCone c)).map opFunctor
  let p := opFunctor.map (ordinaryOppositeUnstraightening (coconeExtendToRightCone c)).hom
  let e := coherentRightConeBaseIso C
  have he : IsPullback (𝟙 _) p (coherentUnstraighteningRightConeProjection c) e.hom :=
    IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans rfl⟩
  have h' := h.paste_horiz he
  have hb : IsPullback
      (opFunctor.map (opFunctor.map (nerveMap (OrdinaryRightCone.incl C))) ≫ e.hom)
      (opFunctorCompOpFunctorIso.app (nerve C)).hom (𝟙 _) (simplicialRightConeDiagram.app (nerve C)) :=
    IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans (coherentRightConeBaseIso_naturality C)⟩
  simpa only [coherentUnstraighteningRightConeReindex, coconeExtendToRightCone_restrict, Category.comp_id]
    using h'.paste_vert hb

/-- For Kan-valued cocones the coherent right-cone projection is a left fibration. -/
theorem leftFibrations_coherentUnstraighteningRightConeProjection (c : Cocone F)
    (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    leftFibrations (coherentUnstraighteningRightConeProjection c) :=
  leftFibrations.comp_mem _ _
    ((rightFibrations_iff_op_leftFibrations _).1
      (relativeNerveToCoherentUnstraightening_rightFibrations _ (coconeExtendToRightCone_kanComplex c hF hc)).2)
    (leftFibrations.of_isIso _)

set_option backward.isDefEq.respectTransparency false in
/-- For a strict Kan cocone over an ordinary filtered category, the literal
coherent base pullback inclusion is a geometric weak equivalence precisely
when the ordinary colimit comparison is one. -/
theorem simplicialGeometricWeakEquivalences_coherentUnstraighteningRightConeBase_iff_colimit_desc
    [CategoryTheory.IsFiltered C] (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    simplicialGeometricWeakEquivalences (pullback.fst (coherentUnstraighteningRightConeProjection c)
      (simplicialRightConeDiagram.app (nerve C))) ↔
      simplicialGeometricWeakEquivalences (colimit.desc F c) := by
  rw [← MorphismProperty.cancel_left_of_respectsIso simplicialGeometricWeakEquivalences
      (isPullback_coherentUnstraighteningRightConeBase c).isoPullback.hom,
    (isPullback_coherentUnstraighteningRightConeBase c).isoPullback_hom_fst,
    coherentUnstraighteningRightConeReindex, simplicialGeometricWeakEquivalences_opFunctor_map_iff,
    geometricWeakEquivalence_ordinaryOppositeUnstraighteningReindex_iff _ _
      (coconeExtendToRightCone_kanComplex c hF hc),
    simplicialGeometricWeakEquivalences_opFunctor_map_iff]
  change simplicialGeometricWeakEquivalences (relativeNerveRightConeInclusion c) ↔ _
  rw [← relativeNerveRightConeBaseIso_hom_fst,
    MorphismProperty.cancel_left_of_respectsIso simplicialGeometricWeakEquivalences,
    simplicialGeometricWeakEquivalences_relativeNerveRightConeBase_iff c hF hc,
    ← relativeNerveCoconeMap_colimit_desc, simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map, Functor.map_comp]
  let : IsIso (toKanHomotopyCategory.map (relativeNerveCoconeMap (colimit.cocone F).ι)) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_relativeNerveCoconeMap_of_isColimit (colimit.isColimit F))
  exact isIso_comp_left_iff _ _

/-- The canonical filtered colimit of a strict Kan diagram satisfies the
geometric weak equivalence condition on the literal coherent pullback. -/
theorem simplicialGeometricWeakEquivalences_coherentUnstraighteningRightConeBase_colimit
    [CategoryTheory.IsFiltered C] (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    simplicialGeometricWeakEquivalences (pullback.fst (coherentUnstraighteningRightConeProjection (colimit.cocone F))
      (simplicialRightConeDiagram.app (nerve C))) := by
  apply (simplicialGeometricWeakEquivalences_coherentUnstraighteningRightConeBase_iff_colimit_desc
    (colimit.cocone F) hF (kanComplex_colimit_of_filtered F hF)).2
  have h : colimit.desc F (colimit.cocone F) = 𝟙 _ :=
    colimit.hom_ext (fun j ↦ (colimit.ι_desc _ _).trans (Category.comp_id _).symm)
  rw [h]
  exact simplicialGeometricWeakEquivalences.of_isIso _

end

end HigherToposTheory

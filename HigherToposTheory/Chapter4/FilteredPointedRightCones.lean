module

public import HigherToposTheory.Chapter3.PointedSpacesComparisonIso
public import HigherToposTheory.Chapter4.CoherentFilteredRightCones
public import HigherToposTheory.Chapter4.GeometricUniverseLift
public import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
public import LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences
import all HigherToposTheory.Chapter4.CoherentFilteredRightCones
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# The geometric criterion on the strict pointed-spaces pullback

Extend the strict Kan cocone to the ordinary right cone and take its
actual spaces-valued nerve in the larger object universe. The
pointed-spaces pullback of this map carries the literal geometric
test of condition (3) of [HTT Proposition 3.3.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=237).
For a filtered index, this test is equivalent to geometric weak
equivalence of the ordinary colimit comparison.
-/

public section

open CategoryTheory Limits SSet
open HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Join

universe u

namespace HigherToposTheory

noncomputable section

variable {C : Type u} [SmallCategory C] {F : C ⥤ SSet.{u}}

private abbrev L := SSet.uliftFunctor.{u + 1, u}

private abbrev liftedOrdinaryRightConeIso (C : Type u) [SmallCategory C] :
    L.obj (nerve (OrdinaryRightCone C)) ≅ simplicialRightCone (L.obj (nerve C)) :=
  L.mapIso (OrdinaryRightCone.nerveIso C) ≪≫ uliftJoinStdIso.{u, u + 1} (nerve C) ⦋0⦌

set_option backward.isDefEq.respectTransparency false in
private theorem liftedOrdinaryRightConeIso_base (C : Type u) [SmallCategory C] :
    L.map (nerveMap (OrdinaryRightCone.incl C)) ≫ (liftedOrdinaryRightConeIso C).hom =
      simplicialRightConeDiagram.app (L.obj (nerve C)) := by
  rw [liftedOrdinaryRightConeIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, ← Functor.map_comp,
    OrdinaryRightCone.nerveIso_hom_base]
  exact uliftJoinStdIso_inl _ _

/-- The actual spaces-valued cocone of a strict Kan-valued cocone, over
the simplicial right cone on the lifted indexing nerve. -/
def strictKanCoconeNerve (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) ⟶ spaces.{u} :=
  (liftedOrdinaryRightConeIso C).inv ≫
    strictKanDiagramNerve (coconeExtendToRightCone c) (coconeExtendToRightCone_kanComplex c hF hc)

@[reassoc]
theorem strictKanCoconeNerve_base (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) ≫ strictKanCoconeNerve c hF hc =
      strictKanDiagramNerve F hF := by
  rw [strictKanCoconeNerve, ← liftedOrdinaryRightConeIso_base, Category.assoc, Iso.hom_inv_id_assoc,
    strictKanDiagramNerve_restrict]
  rfl

private theorem coconeExtendToRightCone_op (c : Cocone F) :
    coconeExtendToRightCone (opFunctor.mapCocone c) = coconeExtendToRightCone c ⋙ opFunctor := by
  let h (a : OrdinaryRightCone C) :
      (coconeExtendToRightCone (opFunctor.mapCocone c)).obj a = (coconeExtendToRightCone c ⋙ opFunctor).obj a := by
    cases a <;> rfl
  refine CategoryTheory.Functor.ext h ?_
  intro a b f
  cases a <;> cases b
  case right.left => cases f
  all_goals rfl

private theorem kanComplex_op_of_kan (X : SSet.{u}) (h : X.KanComplex) : X.op.KanComplex := by
  let : X.KanComplex := h
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private def normalizedPointedComparison {D : Type u} [SmallCategory D]
    (G G' : D ⥤ SSet.{u}) (hG : ∀ a, (G.obj a).KanComplex) (hG' : G' = G ⋙ opFunctor) :
    L.obj (ordinaryOppositeUnstraightening G').left.op ≅
      pullback pointedSpacesProjection (strictKanDiagramNerve G hG) := by
  subst G'
  let : IsIso (strictKanDiagramPointedLeftComparison G hG) := isIso_strictKanDiagramPointedLeftComparison G hG
  exact asIso (strictKanDiagramPointedLeftComparison G hG)

set_option backward.isDefEq.respectTransparency false in
private theorem normalizedPointedComparison_projection {D : Type u} [SmallCategory D]
    (G G' : D ⥤ SSet.{u}) (hG : ∀ a, (G.obj a).KanComplex) (hG' : G' = G ⋙ opFunctor) :
    (normalizedPointedComparison G G' hG hG').hom ≫
      pullback.snd pointedSpacesProjection (strictKanDiagramNerve G hG) =
      L.map (opFunctor.map (ordinaryOppositeUnstraightening G').hom) ≫
        (opFunctorCompOpFunctorIso.app (L.obj (nerve D))).hom := by
  subst G'
  exact strictKanDiagramPointedLeftComparison_projection G hG

private abbrev normalizedConeComparison (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :=
  normalizedPointedComparison (coconeExtendToRightCone c) (coconeExtendToRightCone (opFunctor.mapCocone c))
    (coconeExtendToRightCone_kanComplex c hF hc) (coconeExtendToRightCone_op c)

set_option backward.isDefEq.respectTransparency false in
private theorem normalizedConeComparison_projection (c : Cocone F)
    (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    (normalizedConeComparison c hF hc).hom ≫
      pullback.snd pointedSpacesProjection
        (strictKanDiagramNerve (coconeExtendToRightCone c) (coconeExtendToRightCone_kanComplex c hF hc)) ≫
      (liftedOrdinaryRightConeIso C).hom =
    L.map (coherentUnstraighteningRightConeProjection (opFunctor.mapCocone c)) ≫
      (uliftJoinStdIso.{u, u + 1} (nerve C) ⦋0⦌).hom := by
  rw [← Category.assoc, normalizedConeComparison, normalizedPointedComparison_projection,
    coherentUnstraighteningRightConeProjection, coherentRightConeBaseIso, liftedOrdinaryRightConeIso,
    Iso.trans_hom, Iso.trans_hom, Functor.map_comp, Functor.map_comp, Functor.mapIso_hom]
  simp only [Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_liftedCoherentCone (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    IsPullback
      ((normalizedConeComparison c hF hc).hom ≫ pullback.fst pointedSpacesProjection
        (strictKanDiagramNerve (coconeExtendToRightCone c) (coconeExtendToRightCone_kanComplex c hF hc)))
      (L.map (coherentUnstraighteningRightConeProjection (opFunctor.mapCocone c)) ≫
        (uliftJoinStdIso.{u, u + 1} (nerve C) ⦋0⦌).hom)
      pointedSpacesProjection (strictKanCoconeNerve c hF hc) := by
  let G := coconeExtendToRightCone c
  let f := strictKanDiagramNerve G (coconeExtendToRightCone_kanComplex c hF hc)
  let e := liftedOrdinaryRightConeIso C
  let i := uliftJoinStdIso.{u, u + 1} (nerve C) ⦋0⦌
  let v := normalizedConeComparison c hF hc
  refine (IsPullback.of_hasPullback pointedSpacesProjection f).of_iso v.symm (Iso.refl _) e (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Iso.symm_hom, Category.comp_id, Iso.inv_hom_id_assoc]
  · rw [Iso.symm_hom]
    apply (cancel_epi v.hom).1
    rw [Iso.hom_inv_id_assoc, normalizedConeComparison_projection]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Iso.hom_inv_id_assoc _ _).symm

/-- The pullback of pointed spaces along the actual strict spaces-valued
cocone, over the large simplicial right cone. -/
abbrev strictKanCoconePointedProjection (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :=
  pullback.snd pointedSpacesProjection (strictKanCoconeNerve c hF hc)

/-- The actual pointed-spaces pullback is the lifted coherent right-cone
fibration of the objectwise opposite strict cocone. -/
def strictKanCoconePointedIso (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    (SSet.uliftFunctor.{u + 1, u}).obj
      (ordinaryOppositeUnstraightening (coconeExtendToRightCone (opFunctor.mapCocone c))).left.op ≅
        pullback pointedSpacesProjection (strictKanCoconeNerve c hF hc) :=
  (isPullback_liftedCoherentCone c hF hc).isoPullback

@[reassoc]
theorem strictKanCoconePointedIso_projection (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    (strictKanCoconePointedIso c hF hc).hom ≫ strictKanCoconePointedProjection c hF hc =
      (SSet.uliftFunctor.{u + 1, u}).map (coherentUnstraighteningRightConeProjection (opFunctor.mapCocone c)) ≫
        (uliftJoinStdIso.{u, u + 1} (nerve C) ⦋0⦌).hom :=
  (isPullback_liftedCoherentCone c hF hc).isoPullback_hom_snd

set_option backward.isDefEq.respectTransparency false in
theorem leftFibrations_strictKanCoconePointedProjection (c : Cocone F)
    (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    leftFibrations (strictKanCoconePointedProjection c hF hc) :=
  leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection (strictKanCoconeNerve c hF hc))
    leftFibrations_pointedSpacesProjection

set_option backward.isDefEq.respectTransparency false in
private theorem geometricWeakEquivalences_opCocone_colimit_desc_iff (c : Cocone F) :
    simplicialGeometricWeakEquivalences (colimit.desc (F ⋙ opFunctor) (opFunctor.mapCocone c)) ↔
      simplicialGeometricWeakEquivalences (colimit.desc F c) := by
  let : PreservesColimits opFunctor.{u} := SSet.opEquivalence.toAdjunction.leftAdjoint_preservesColimits
  rw [← preservesColimitIso_inv_comp_desc (G := opFunctor) (F := F) c,
    MorphismProperty.cancel_left_of_respectsIso simplicialGeometricWeakEquivalences,
    simplicialGeometricWeakEquivalences_opFunctor_map_iff]

set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_strictKanCoconePointedBase (c : Cocone F)
    (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    IsPullback
      (L.map (pullback.fst (coherentUnstraighteningRightConeProjection (opFunctor.mapCocone c))
        (simplicialRightConeDiagram.app (nerve C))) ≫ (strictKanCoconePointedIso c hF hc).hom)
      (L.map (pullback.snd (coherentUnstraighteningRightConeProjection (opFunctor.mapCocone c))
        (simplicialRightConeDiagram.app (nerve C))))
      (strictKanCoconePointedProjection c hF hc) (simplicialRightConeDiagram.app (L.obj (nerve C))) := by
  let : PreservesLimitsOfShape WalkingCospan L.{u} := by
    unfold L SSet.uliftFunctor
    infer_instance
  let e := strictKanCoconePointedIso c hF hc
  let i := uliftJoinStdIso.{u, u + 1} (nerve C) ⦋0⦌
  refine ((IsPullback.of_hasPullback (coherentUnstraighteningRightConeProjection (opFunctor.mapCocone c))
    (simplicialRightConeDiagram.app (nerve C))).map L.{u}).of_iso (Iso.refl _) e (Iso.refl _) i ?_ ?_ ?_ ?_
  · exact (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (strictKanCoconePointedIso_projection c hF hc).symm
  · exact (uliftJoinStdIso_inl _ _).trans (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
/-- For an ordinary filtered index, the literal base inclusion of the
pointed-spaces pullback is a geometric weak equivalence exactly when the
ordinary colimit maps by a geometric weak equivalence to the cocone vertex. -/
theorem simplicialGeometricWeakEquivalences_strictKanCoconePointedBase_iff_colimit_desc
    [CategoryTheory.IsFiltered C] (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    simplicialGeometricWeakEquivalences (pullback.fst (strictKanCoconePointedProjection c hF hc)
      (simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)))) ↔
      simplicialGeometricWeakEquivalences (colimit.desc F c) := by
  let e := (isPullback_strictKanCoconePointedBase c hF hc).isoPullback
  rw [← MorphismProperty.cancel_left_of_respectsIso simplicialGeometricWeakEquivalences e.hom,
    (isPullback_strictKanCoconePointedBase c hF hc).isoPullback_hom_fst,
    MorphismProperty.cancel_right_of_respectsIso simplicialGeometricWeakEquivalences,
    simplicialGeometricWeakEquivalences_uliftFunctor_map_iff,
    simplicialGeometricWeakEquivalences_coherentUnstraighteningRightConeBase_iff_colimit_desc
      (opFunctor.mapCocone c) (fun a ↦ kanComplex_op_of_kan _ (hF a)) (kanComplex_op_of_kan _ hc)]
  exact geometricWeakEquivalences_opCocone_colimit_desc_iff c

/-- The ordinary filtered colimit cocone satisfies condition (3) on the
actual pointed-spaces pullback in HTT Proposition 3.3.4.5. -/
theorem simplicialGeometricWeakEquivalences_strictKanCoconePointedBase_colimit
    [CategoryTheory.IsFiltered C] (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    simplicialGeometricWeakEquivalences (pullback.fst
      (strictKanCoconePointedProjection (colimit.cocone F) hF (kanComplex_colimit_of_filtered F hF))
      (simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)))) := by
  apply (simplicialGeometricWeakEquivalences_strictKanCoconePointedBase_iff_colimit_desc
    (colimit.cocone F) hF (kanComplex_colimit_of_filtered F hF)).2
  have h : colimit.desc F (colimit.cocone F) = 𝟙 _ :=
    colimit.hom_ext (fun j ↦ (colimit.ι_desc _ _).trans (Category.comp_id _).symm)
  rw [h]
  exact simplicialGeometricWeakEquivalences.of_isIso _

end

end HigherToposTheory

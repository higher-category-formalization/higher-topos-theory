module

public import HigherToposTheory.Chapter3.AmbientMarkedEvaluation
public import HigherToposTheory.Chapter3.UniversalRightFibrationFinality
public import HigherToposTheory.Chapter3.MarkedCoherentUnstraightening
public import Mathlib.CategoryTheory.Comma.Over.Pullback
import all HigherToposTheory.Chapter3.CoherentPointedSpacesClassifier
import HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Restriction of the ambient universal Cartesian diagram

[HTT Remark 3.3.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=229)
computes the pullback of the ambient universal projection by restricting
the diagram before marked unstraightening. We apply that comparison to the
actual marked evaluation diagram and the full marked Kan inclusion.
This identifies the strict pullback used in
[HTT Proposition 3.3.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=230)
with the right fibration whose distinguished vertex is final.
-/

public section

open CategoryTheory Limits SSet Opposite MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Marked coherent unstraightening commutes with pullback of the base and
restriction of the enriched diagram along a commuting square of labels. -/
def coherentMarkedUnstraighteningPullbackIso {T S : SSet.{u}} {B D : SmallSimplicialCategory.{u}}
    (p : T ⟶ S) (i : B ⟶ D) (φ : coherentRealization.obj T ⟶ B)
    (ψ : coherentRealization.obj S ⟶ D) (h : coherentRealization.map p ≫ ψ = φ ≫ i) :
    coherentMarkedUnstraighteningFunctor ψ ⋙ Over.pullback (MarkedSSet.sharp.map p) ≅
      MarkedSimplicialPresheafDiagram.restrict i ⋙ coherentMarkedUnstraighteningFunctor φ := by
  let e : Over.map (MarkedSSet.sharp.map p) ⋙ coherentMarkedStraighteningFunctor ψ ≅
      coherentMarkedStraighteningFunctor φ ⋙ MarkedSimplicialPresheafDiagram.extend i :=
    coherentMarkedStraighteningSourceChange p ψ ≪≫
      eqToIso (congrArg coherentMarkedStraighteningFunctor h) ≪≫
      coherentMarkedStraighteningTargetChange φ i
  exact Adjunction.rightAdjointUniq
    (((Over.mapPullbackAdj (MarkedSSet.sharp.map p)).comp
      (coherentMarkedStraighteningAdjunction ψ)).ofNatIsoLeft e)
    ((coherentMarkedStraighteningAdjunction φ).comp
      (MarkedSimplicialPresheafDiagram.extendAdjunction i))

/-- The nerve of the ambient opposite simplicial category in the same universe
as the Book's spaces. -/
abbrev ambientOppositeCatInfinity : SSet.{u + 1} :=
  simplicialNerveFunctor.obj ambientOppositeQuasicategories.{u}

private abbrev spacesLabel := coherentOppositeSpacesLabel (𝟙 spaces.{u}.op)

/-- The map from the original opposite of spaces induced by the marked
simplicial Kan inclusion. -/
def spacesOppositeToAmbient : spaces.{u}.op ⟶ ambientOppositeCatInfinity.{u} :=
  coherentRealizationAdjunction.homEquiv _ _ (spacesLabel.{u} ≫ markedKanInclusion)

/-- The base map is the nerve of the full simplicial inclusion, expressed
over the Book's original opposite of spaces. -/
theorem spacesOppositeToAmbient_eq :
    spacesOppositeToAmbient.{u} =
      (simplicialNerveOppositeIso KanCat.{u}).hom ≫
        (simplicialNerveEnrichmentULiftIso.{u, u + 1} (KanCat.{u}ᵒᵖ)).inv ≫
        simplicialNerveFunctor.map markedKanInclusion := by
  unfold spacesOppositeToAmbient
  rw [Adjunction.homEquiv_naturality_right]
  unfold spacesLabel coherentOppositeSpacesLabel
  rw [Equiv.apply_symm_apply, Category.id_comp, Category.assoc]

/-- The marked projection defining the universal Cartesian fibration in
HTT §3.3.2, obtained by unstraightening the ambient inclusion diagram. -/
abbrev ambientMarkedUniversalProjection : MarkedSSetOver ambientOppositeCatInfinity.{u} :=
  (coherentMarkedUnstraighteningFunctor
    (coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u})).obj
      ambientMarkedEvaluation.{u}

/-- The underlying ambient projection of HTT §3.3.2. -/
abbrev ambientUniversalProjection : Over ambientOppositeCatInfinity.{u} :=
  (MarkedSSet.forgetOver _).obj ambientMarkedUniversalProjection.{u}

/-- The marked comparison of Remark 3.3.2.1 at the actual inclusion of
opposite Kan complexes. -/
def ambientMarkedUniversalRestrictionIso :
    (Over.pullback (MarkedSSet.sharp.map spacesOppositeToAmbient.{u})).obj
        ambientMarkedUniversalProjection.{u} ≅
      (MarkedSSet.sharpOver spaces.{u}.op).obj universalRightFibration.{u} := by
  let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u}
  have h : coherentRealization.map spacesOppositeToAmbient ≫ ψ =
      spacesLabel.{u} ≫ markedKanInclusion :=
    ((coherentRealizationAdjunction.homEquiv_counit _ _ spacesOppositeToAmbient).symm.trans
      ((coherentRealizationAdjunction.homEquiv _ _).symm_apply_apply _))
  exact (coherentMarkedUnstraighteningPullbackIso _ _ spacesLabel ψ h).app
      ambientMarkedEvaluation ≪≫
    (coherentMarkedUnstraighteningFunctor spacesLabel).mapIso restrictAmbientMarkedEvaluationIso ≪≫
    (sharpCoherentUnstraighteningIso spacesLabel (coherentMarkedStraighteningAdjunction spacesLabel)).app _

/-- The strict simplicial pullback of the ambient projection. -/
abbrev ambientUniversalRestriction : Over spaces.{u}.op :=
  Over.mk (pullback.snd ambientUniversalProjection.{u}.hom spacesOppositeToAmbient.{u})

/-- The literal pullback in HTT §3.3.2 is isomorphic over the opposite of
spaces to the Book's universal right fibration. -/
def ambientUniversalRestrictionIso :
    ambientUniversalRestriction.{u} ≅ universalRightFibration.{u} := by
  let f := ambientMarkedUniversalProjection.{u}.hom
  let p := MarkedSSet.sharp.map spacesOppositeToAmbient.{u}
  let e := (IsPullback.of_hasPullback f p).map MarkedSSet.forget
  let cmp := (MarkedSSet.forgetOver spaces.{u}.op).mapIso ambientMarkedUniversalRestrictionIso.{u}
  let unmark := asIso ((MarkedSSet.sharpOverAdjunction spaces.{u}.op).counit.app
    universalRightFibration.{u})
  exact (Over.isoMk e.isoPullback e.isoPullback_hom_snd).symm ≪≫ cmp ≪≫ unmark

/-- The strict ambient pullback is a right fibration. -/
theorem rightFibrations_ambientUniversalRestriction :
    rightFibrations ambientUniversalRestriction.{u}.hom := by
  let e := ambientUniversalRestrictionIso.{u}
  let a : Arrow.mk ambientUniversalRestriction.{u}.hom ≅ Arrow.mk universalRightFibration.{u}.hom :=
    Arrow.isoMk ((Over.forget _).mapIso e) (Iso.refl _) (by
      change e.hom.left ≫ universalRightFibration.{u}.hom =
        ambientUniversalRestriction.{u}.hom ≫ 𝟙 _
      rw [Category.comp_id]
      exact Over.w e.hom)
  exact (rightFibrations.arrow_mk_iso_iff a).2 rightFibrations_universalRightFibration

/-- The vertex of the strict ambient pullback over the one-point Kan complex. -/
abbrev ambientUniversalRestrictionPoint : ambientUniversalRestriction.{u}.left _⦋0⦌ :=
  ambientUniversalRestrictionIso.{u}.inv.left.app _ universalRightFibrationPoint.{u}

set_option maxHeartbeats 650000 in
/-- The designated vertex lies over the original one-point Kan complex. -/
theorem ambientUniversalRestrictionPoint_projection :
    ambientUniversalRestriction.{u}.hom.app (op ⦋0⦌) ambientUniversalRestrictionPoint.{u} =
      universalRightFibrationBasePoint.{u} := by
  let e := ambientUniversalRestrictionIso.{u}
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w e.inv) (op ⦋0⦌))
    universalRightFibrationPoint.{u}
  change ambientUniversalRestriction.{u}.hom.app (op ⦋0⦌) ambientUniversalRestrictionPoint.{u} =
    universalRightFibration.{u}.hom.app (op ⦋0⦌) universalRightFibrationPoint.{u} at h
  exact h.trans universalRightFibrationPoint_projection

/-- It is the only vertex of the literal pullback over the one-point Kan complex. -/
theorem ambientUniversalRestrictionPoint_unique (z : ambientUniversalRestriction.{u}.left _⦋0⦌)
    (hz : ambientUniversalRestriction.{u}.hom.app (op ⦋0⦌) z = universalRightFibrationBasePoint.{u}) :
    z = ambientUniversalRestrictionPoint.{u} := by
  let e := (Over.forget _).mapIso ambientUniversalRestrictionIso.{u}
  apply (e.app (op ⦋0⦌)).toEquiv.injective
  change e.hom.app (op ⦋0⦌) z =
    (e.app (op ⦋0⦌)).toEquiv ((e.app (op ⦋0⦌)).toEquiv.symm universalRightFibrationPoint.{u})
  rw [Equiv.apply_symm_apply]
  apply universalRightFibrationPoint_unique
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (Over.w ambientUniversalRestrictionIso.{u}.hom) (op ⦋0⦌)) z
  change universalRightFibration.{u}.hom.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) z) =
    ambientUniversalRestriction.{u}.hom.app (op ⦋0⦌) z at h
  exact h.trans hz

/-- HTT Proposition 3.3.2.6 on the literal ambient pullback. -/
theorem isFinal_ambientUniversalRestrictionPoint :
    IsFinal ambientUniversalRestriction.{u}.left ambientUniversalRestrictionPoint.{u} :=
  IsFinal.map_iso isFinal_universalRightFibrationPoint
    ((Over.forget _).mapIso ambientUniversalRestrictionIso.symm)

end

end HigherToposTheory

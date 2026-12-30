module

public import HigherToposTheory.Chapter3.MarkedStraighteningQuillenAdjunction
public import HigherToposTheory.Chapter3.MarkedPresheafChangeOfLabelQuillen
public import HigherToposTheory.Chapter2.JoyalBergnerComparison
import HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties
import all HigherToposTheory.Chapter3.MarkedStraighteningFiniteSkeletalAssembly
import all HigherToposTheory.Chapter3.MarkedStraighteningSkeletalLocalCriteria
import all HigherToposTheory.Chapter3.MarkedPresentability
import all HigherToposTheory.Chapter3.MarkedCofibrationGenerators
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Original marked straightening along an arbitrary label

HTT Theorem 3.2.0.1 uses the literal marked straightening and unstraightening
along a coherent-realization label. The criterion for the identity label
passes to a simplicial equivalence by extension and restriction.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
  (φ : coherentRealization.obj S ⟶ B)

local notation "Dg" => MarkedSimplicialPresheafDiagram

/-- The marked straightening functor at the given label is the actual
identity-label functor followed by enriched extension. -/
def coherentMarkedStraighteningIdentityLabelFactorization :
    coherentMarkedStraighteningFunctor φ ≅
      coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj S)) ⋙ extend φ :=
  eqToIso (congrArg coherentMarkedStraighteningFunctor (Category.id_comp φ).symm) ≪≫
    coherentMarkedStraighteningTargetChange (𝟙 (coherentRealization.obj S)) φ

variable [sliceModel : ModelCategory (MarkedSSetOver S)] [ModelCategory (Dg (coherentRealization.obj S))] [ModelCategory (Dg B)]
  (hCS : @cofibrations (MarkedSSetOver S) _ sliceModel.categoryWithCofibrations =
    cofibrationsOver S)
  (hWS : @weakEquivalences (MarkedSSetOver S) _ sliceModel.categoryWithWeakEquivalences =
    cartesianEquivalences S)
  (hCR : HomotopicalAlgebra.cofibrations (Dg (coherentRealization.obj S)) = MarkedSimplicialPresheafDiagram.projectiveCofibrations (coherentRealization.obj S))
  (hCB : HomotopicalAlgebra.cofibrations (Dg B) = MarkedSimplicialPresheafDiagram.projectiveCofibrations B)
  (hFR : fibrations (Dg (coherentRealization.obj S)) = MarkedSimplicialPresheafDiagram.projectiveFibrations (coherentRealization.obj S))
  (hFB : fibrations (Dg B) = MarkedSimplicialPresheafDiagram.projectiveFibrations B)
  (hWR : weakEquivalences (Dg (coherentRealization.obj S)) = MarkedSimplicialPresheafDiagram.projectiveWeakEquivalences (coherentRealization.obj S))
  (hWB : weakEquivalences (Dg B) = MarkedSimplicialPresheafDiagram.projectiveWeakEquivalences B)

include hWR hWB

/-- If the original identity-label adjunction satisfies the criterion,
the original labeled adjunction satisfies it for every simplicial
equivalence of labels. -/
theorem coherentMarkedStraightening_criterion_of_geometricEquivalence
    (hIdentity : (coherentMarkedStraightening_isQuillenAdjunction (𝟙 (coherentRealization.obj S)) hCS hWS hCR hFR).WeakEquivalenceCriterion)
    (hφ : SimplicialFunctor.IsGeometricEquivalence φ) :
    (coherentMarkedStraightening_isQuillenAdjunction φ hCS hWS hCB hFB).WeakEquivalenceCriterion := by
  obtain ⟨N, _, hW, _⟩ := exists_originalAbsoluteModel.{u}
  let := N
  let : IsLocallyPresentable.{u} MarkedSSet.{u} := MarkedSSet.isLocallyPresentable
  let : absoluteCartesianEquivalences.{u}.IsStableUnderRetracts := by
    rw [← hW]
    infer_instance
  let := markedCofibrationGenerators_isSmall.{u}
  have hI : MarkedSSet.cofibrationGenerators.{u}.rlp = MarkedSSet.cofibrations.rlp := by
    rw [← MarkedSSet.weakSaturation_cofibrationGenerators, rlp_weakSaturation]
  obtain ⟨hHom, hObj⟩ := (JoyalBergner.bergnerWeakEquivalences_iff φ).2 hφ
  let qChange := markedExtension_isQuillenAdjunction φ hCR hCB hFR hFB
  have hChange : qChange.WeakEquivalenceCriterion :=
    qChange.left_isEquivalence_iff_criterion.1
      (markedExtension_leftDerived_isEquivalence φ hCR hCB hFR hFB hWR hWB
        MarkedSSet.cofibrationGenerators hI hHom hObj)
  let : CategoryWithWeakEquivalences (MarkedSSetOver S) := sliceModel.categoryWithWeakEquivalences
  let : CategoryWithCofibrations (MarkedSSetOver S) := sliceModel.categoryWithCofibrations
  intro X Y _ _ f
  let adj := coherentMarkedStraighteningAdjunction φ
  let adj₀ := coherentMarkedStraighteningAdjunction (S := S) (𝟙 (coherentRealization.obj S))
  let changeLabel := extendAdjunction φ
  let F := coherentMarkedStraighteningFunctor (S := S) (𝟙 (coherentRealization.obj S))
  let G := restrict φ
  let : F.IsLeftAdjoint := adj₀.isLeftAdjoint
  let : G.IsRightAdjoint := changeLabel.isRightAdjoint
  let : IsCofibrant (F.obj X) :=
    (isCofibrant_iff_of_isInitial (F.map (initial.to X)) (initialIsInitial.isInitialObj F)).2
      ((cofibration_iff _).2
        ((coherentMarkedStraightening_isQuillenAdjunction (𝟙 (coherentRealization.obj S)) hCS hWS hCR hFR).map_cofibration
          _ (mem_cofibrations _)))
  let : IsFibrant (G.obj Y) :=
    (isFibrant_iff_of_isTerminal (G.map (terminal.from Y)) (terminalIsTerminal.isTerminalObj G)).2
      ((fibration_iff _).2
        (hFR.symm ▸ projectiveFibrations_restrict φ _ (hFB ▸ mem_fibrations _)))
  let a := (adj.homEquiv X Y).symm f
  let factor := coherentMarkedStraighteningIdentityLabelFactorization φ
  let b := factor.inv.app X ≫ a
  let c := changeLabel.homEquiv (F.obj X) Y b
  let g := adj₀.homEquiv X (G.obj Y) c
  let composite := (adj₀.comp changeLabel).ofNatIsoLeft factor.symm
  let e := composite.rightAdjointUniq adj
  have hc : composite.homEquiv X Y a = g := by
    rw [Adjunction.homEquiv_ofNatIsoLeft_apply, Adjunction.comp_homEquiv]
    rfl
  have hg : g ≫ e.hom.app Y = f := by
    rw [← hc, Adjunction.homEquiv_unit, Category.assoc, e.hom.naturality a,
      ← Category.assoc, Adjunction.unit_rightAdjointUniq_hom_app, ← Adjunction.homEquiv_unit]
    exact Equiv.apply_symm_apply (adj.homEquiv X Y) f
  have ha : WeakEquivalence a ↔ WeakEquivalence b :=
    (weakEquivalence_precomp_iff (factor.inv.app X) a).symm
  have hb : WeakEquivalence c ↔ WeakEquivalence b := by
    have h := hChange (F.obj X) Y c
    change WeakEquivalence c ↔ WeakEquivalence ((changeLabel.homEquiv (F.obj X) Y).symm c) at h
    simpa only [c, Equiv.symm_apply_apply] using h
  have hd : WeakEquivalence g ↔ WeakEquivalence c := by
    have h := hIdentity X (G.obj Y) g
    change WeakEquivalence g ↔ WeakEquivalence ((adj₀.homEquiv X (G.obj Y)).symm g) at h
    simpa only [g, Equiv.symm_apply_apply] using h
  have he : WeakEquivalence f ↔ WeakEquivalence g := by
    have : WeakEquivalence (e.hom.app Y) := (weakEquivalence_iff _).2
      (hWS.symm ▸ isCartesianEquivalence_of_isIso (e.hom.app Y))
    rw [← hg]
    exact weakEquivalence_postcomp_iff g (e.hom.app Y)
  exact he.trans (hd.trans (hb.trans ha.symm))

/-- For a simplicial equivalence of labels, the left derived functor of the
actual marked straightening adjunction is an equivalence. -/
theorem coherentMarkedStraightening_leftDerived_isEquivalence_of_geometricEquivalence
    (hIdentity : (coherentMarkedStraightening_isQuillenAdjunction (𝟙 (coherentRealization.obj S)) hCS hWS hCR hFR).WeakEquivalenceCriterion)
    (hφ : SimplicialFunctor.IsGeometricEquivalence φ) :
    (coherentMarkedStraightening_isQuillenAdjunction φ hCS hWS hCB hFB).leftDerived.IsEquivalence :=
  (coherentMarkedStraightening_isQuillenAdjunction φ hCS hWS hCB hFB).left_isEquivalence_iff_criterion.2
    (coherentMarkedStraightening_criterion_of_geometricEquivalence φ hCS hWS hCR hCB hFR hFB
      hWR hWB hIdentity hφ)

end
end HigherToposTheory

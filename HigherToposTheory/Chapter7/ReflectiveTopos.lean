module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter6.GeometricMorphismComposition

import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import HigherToposTheory.Chapter3.CovariantMappingSimplexApproximation
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter7.ConeLimitObjects

/-!
# ∞-topoi from left exact reflections of presheaf categories

[HTT Definition 6.1.0.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=547) asks for an
accessible left exact localization of an ∞-category of presheaves of spaces. We give a form of it
for ∞-categories which are described up to equivalence only: `isInfinityTopos_of_reflection`. Let
`W` be a left exact reflective full subcategory of the presheaves which is closed under `κ`-filtered
colimits. If there is a trivial Kan fibration `W ⟶ X`, then `X` is an ∞-topos.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- An equivalence of quasicategories is left exact. -/
theorem isLeftExact_of_isCategoricalEquivalence {A B : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] {F : A ⟶ B} (hF : SimplicialMap.IsCategoricalEquivalence F) :
    IsLeftExact F := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op _ _).2 (isKappaRightExact_of_isCategoricalEquivalence
    Cardinal.isRegular_aleph0
      (.of_categoricalEquivalences _ ((SSet.categoricalEquivalences_op_iff F).2
        hF.categoricalEquivalences)))

/-- Let `E` be isomorphic to the presheaves of spaces on a small quasicategory `C`, let `W` be a
full subcategory of `E` with a left exact reflection `L`, and let `s : W ⟶ X` be a trivial Kan
fibration. If `W` is closed under `κ`-filtered colimits in `E`, then `X` is an ∞-topos. -/
theorem isInfinityTopos_of_reflection {C : SSet.{u}} [C.Quasicategory] {E X : SSet.{u + 1}}
    [E.Quasicategory] [X.Quasicategory] (e : PresheafAmbient.presheaves.{u, u + 1} C ≅ E)
    {W : ObjectProperty E.HomotopyCategory} {L : E ⟶ (fullSubcategory E W : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory E W).ι) (hlex : IsLeftExact L)
    {s : (fullSubcategory E W : SSet.{u + 1}) ⟶ X} (hs : trivialKanFibrations s)
    (hE : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} E)
    (hW : ∀ {x y : E.HomotopyCategory}, (x ≅ y) → W x → W y) {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hWκ : ∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
      ∀ q : simplicialRightCone K ⟶ E, IsColimitDiagram q →
        (∀ k : K _⦋0⦌, W (SSet.HomotopyCategory.mk
          ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) →
        W (SSet.HomotopyCategory.mk (colimitConeApex q))) :
    IsInfinityTopos.{u, u + 1} X := by
  let : (fullSubcategory E W : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hs' : SimplicialMap.IsCategoricalEquivalence s :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences s).2
      (categoricalEquivalence_of_rlp_monomorphisms (by rwa [SSet.rlp_monomorphisms]))
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialKanFibrations hs
  have he := SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom
  have he' := SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv
  have hadj := isQuasicategoryLeftAdjoint_comp _ _ _ _
    (isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_trivial_section
      (trivialKanFibrations.of_isIso e.hom) e.inv e.inv_hom_id) hL)
    (isQuasicategoryLeftAdjoint_trivial_section hs σ hσ)
  obtain ⟨hff, -⟩ := isFullyFaithful_and_essentialImageProperty_of_section hW hs hσ
  refine ⟨C, inferInstance, _, _, hadj, ?_, ?_, κ, ?_⟩
  · rw [← Category.assoc]
    exact hff.comp ((SimplicialMap.isGeometricEquivalence_iff _).1 he').1
  · exact IsKappaLeftExact.comp (IsKappaLeftExact.comp
      (isLeftExact_of_isCategoricalEquivalence he) hlex)
      (isLeftExact_of_isCategoricalEquivalence hs')
  · refine ⟨inferInstance, inferInstance, hκ, fun {K} _ _ d ↦ ?_, fun {K} _ hK c hc ↦ ?_⟩
    · obtain ⟨q, hq, hcolim⟩ := hE (d ≫ e.hom)
      refine ⟨q ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence he' q).2 hcolim⟩
      rw [← Category.assoc, hq, Category.assoc, e.hom_inv_id, Category.comp_id]
    · have h₁ := hadj.isColimitDiagram_comp c hc
      have h₂ := isColimitDiagram_comp_section hs hσ (fun d ↦ ?_) _ h₁
      · have h₃ := (isColimitDiagram_comp_iff_of_isCategoricalEquivalence he' _).2 h₂
        refine Eq.mp (congrArg IsColimitDiagram ?_) h₃
        rfl
      · obtain ⟨q, hq, hcolim⟩ := hE (d ≫ (fullSubcategory E W).ι)
        refine ⟨q, hq, hcolim, hWκ hK q hcolim fun k ↦ ?_⟩
        have h := ConcreteCategory.congr_hom (congr_app hq (op ⦋0⦌)) k
        exact (congrArg (fun z ↦ W (HomotopyCategory.mk z)) h).mpr
          ((mem_fullSubcategory_obj_zero W _).1 (d.app (op ⦋0⦌) k).2)

end

end HigherToposTheory

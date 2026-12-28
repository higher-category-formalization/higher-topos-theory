module

public import HigherToposTheory.Chapter7.SmallEtaleAffineDerivedNerve
import HigherToposTheory.Chapter5.ModelNerveHomotopyCategory
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter7.HypercoverLocalizationCylinder

/-! Essential surjectivity of the actual affine derived right Kan extension. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalModelStructure HigherToposTheory.StrictHypercoverMapping
open HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
open scoped Simplicial
attribute [local instance] diagramSimplicialEnrichment HigherToposTheory.kanQuillenModelCategory

namespace HigherToposTheory.SmallEtaleLimitSite

universe u

variable (X : Scheme.{u})

set_option backward.isDefEq.respectTransparency false in
private theorem hullNerveIsoOfWeakEquivalence {P Q : (Site X)ᵒᵖ ⥤ SSet.{u}}
    (hP : BifibrantFor (hullModels X).M P) (hQ : BifibrantFor (hullModels X).M Q)
    (f : P ⟶ Q) (hf : letI := (hullModels X).M; WeakEquivalence f) :
    Nonempty (HomotopyCategory.mk (strictBifibrantVertex _ P hP) ≅
      HomotopyCategory.mk (strictBifibrantVertex _ Q hQ)) := by
  let := (hullModels X).M
  let U := (Site X)ᵒᵖ ⥤ SSet.{u}
  let : ModelCategory (ForgetEnrichment SSet.{u} U) := underlyingModel U
  let hU := underlying_isSimplicialModelCategory (hullLocalSimplicial X)
  let e := fullSubcategoryNerveIso (bifibrant_second_iff (Site X) (hullModels X).M)
  let L := mapHomotopyCategory e.hom ⋙ bifibrantNerveToLocalization hU
  let : (mapHomotopyCategory e.hom).IsEquivalence :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences e.hom).2
      (categoricalEquivalences.of_isIso _)).isEquivalence_mapHomotopyCategory
  let : (bifibrantNerveToLocalization hU).IsEquivalence := inferInstance
  let : L.IsEquivalence := inferInstanceAs ((mapHomotopyCategory e.hom ⋙ bifibrantNerveToLocalization hU).IsEquivalence)
  let f' := (ForgetEnrichment.equiv SSet.{u} (D := U)).inverse.map f
  have hf' : weakEquivalences (ForgetEnrichment SSet.{u} U) f' := by
    change weakEquivalences U ((eHomEquiv SSet.{u}).symm (eHomEquiv SSet.{u} f))
    rw [Equiv.symm_apply_apply]
    exact (weakEquivalence_iff _).1 hf
  exact ⟨L.preimageIso (Localization.isoOfHom (weakEquivalences (ForgetEnrichment SSet.{u} U)).Q _ f' hf')⟩

set_option backward.isDefEq.respectTransparency false in
/-- The chosen local-model Quillen equivalence induces a categorical equivalence of the
actual coherent nerves, by the original right Kan extension. -/
theorem affineRanLocalNerve_categoricalEquivalence :
    categoricalEquivalences (affineRanLocalNerve X) := by
  let := (hullModels X).M
  let := (affineModels X).M
  let : (bifibrantNerve (hullModels X).M).Quasicategory :=
    bifibrantNerve_localModel_quasicategory _ _ (hullModels X).hMcof (hullModels X).hMw
  let : (bifibrantNerve (affineModels X).M).Quasicategory :=
    bifibrantNerve_localModel_quasicategory _ _ (affineModels X).hMcof (affineModels X).hMw
  refine categoricalEquivalences_of_isFullyFaithful (affineRanLocalNerve_fullyFaithful X) ⟨?_⟩
  intro y
  induction y using HomotopyCategory.rec with
  | mk y =>
    obtain ⟨p, rfl⟩ := (simplicialNerveVertexEquiv
      (ForgetEnrichment SSet.{u} (BifibrantSubcategory (hullModels X).M))).symm.surjective y
    let P := (ForgetEnrichment.to SSet.{u} p).val
    let hP := (ForgetEnrichment.to SSet.{u} p).property
    let : IsCofibrant P := hP.1
    let d := (affineModels X).dM
    let Q := (fibrantReplacement d).obj ((restrictAffinePresheaves X).obj P)
    let hQ : BifibrantFor (affineModels X).M Q :=
      ⟨isCofibrant_of_injectiveCofibrations _ (affineModels X).hMcof _,
        fibrantReplacement_isFibrant d _⟩
    let : IsFibrant Q := hQ.2
    let η := (fibrantReplacementUnit d).app ((restrictAffinePresheaves X).obj P)
    let f := (restrictAffineAdjunction X).homEquiv P Q η
    have hf : WeakEquivalence f := by
      apply (restrictAffineAdjunction_weakEquivalenceCriterion X P Q f).2
      rw [Equiv.symm_apply_apply]
      exact fibrantReplacementUnit_weakEquivalence d _
    obtain ⟨e⟩ := hullNerveIsoOfWeakEquivalence X hP (affineRanLocal_bifibrant X Q hQ) f hf
    refine ⟨HomotopyCategory.mk (strictBifibrantVertex _ Q hQ), ⟨?_⟩⟩
    have hp' : strictBifibrantVertex (hullModels X).M P hP =
        (simplicialNerveVertexEquiv _).symm p := by
      unfold strictBifibrantVertex
      rfl
    have hq' : (affineRanLocalNerve X).app (op ⦋0⦌)
        (strictBifibrantVertex (affineModels X).M Q hQ) =
        strictBifibrantVertex (hullModels X).M ((extendAffinePresheaves X).obj Q)
          (affineRanLocal_bifibrant X Q hQ) := by
      apply (simplicialNerveVertexEquiv
        (ForgetEnrichment SSet.{u} (BifibrantSubcategory (hullModels X).M))).injective
      rfl
    change HomotopyCategory.mk ((affineRanLocalNerve X).app (op ⦋0⦌)
        (strictBifibrantVertex _ Q hQ)) ≅
      HomotopyCategory.mk ((simplicialNerveVertexEquiv _).symm p)
    rw [hq', ← hp']
    exact e.symm

end HigherToposTheory.SmallEtaleLimitSite

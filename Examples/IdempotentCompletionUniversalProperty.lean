module

import HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty
import HigherToposTheory.Chapter1.GeometricFunctorInvariance
import all Examples.IdempotentCompleteSlices
import all Examples.IdempotentCompletionCofinality

/-!
The proper walking-retraction inclusion omits `Y`, and the original
idempotent edge remains nonidentity after restriction of the identity
functor. This tests both the full display and the original nerve map.
-/

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.WalkingRetract
open LeanFormalizations.Quasicategories (Idem WalkingIdempotentEnd)
open IdempotentCompletionCofinalityExample (P retractDense)
open HigherToposTheory.Examples (idemPlus_extend)
open scoped Simplicial

namespace IdempotentCompletionUniversalPropertyExample

private abbrev i₀ := (fullSubcategory IdemPlus.{0} P).ι

private noncomputable def displayIso : (Idem : SSet.{0}) ≅ (fullSubcategory IdemPlus.{0} P : SSet.{0}) :=
  asIso (Subcomplex.toRange idemToIdemPlus.{0}) ≪≫
    Subcomplex.eqToIso range_idemToIdemPlus_eq_fullSubcategory

private theorem displayIso_ι : displayIso.hom ≫ i₀ = idemToIdemPlus.{0} :=
  Subcomplex.toRange_ι _

private theorem omitted : nerveVertex Y ∉ Set.range (i₀.app (op ⦋0⦌)) := by
  rintro ⟨a, ha⟩
  have hx := (mem_fullSubcategory_obj_zero P _).1 a.property
  have h : nerveVertex Y = (nerveVertex X : IdemPlus.{0} _⦋0⦌) :=
    ha.symm.trans (congrArg HomotopyCategory.objEquiv hx)
  exact X_ne_Y (congrArg nerveEquiv h).symm

private def ε : (Idem : SSet.{0}) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _)
    (ULift.up WalkingIdempotentEnd.idempotent)

private theorem epsilon_image :
    idemToIdemPlus.{0}.app (op ⦋1⦌) ε = ComposableArrows.mk₁ e := by
  rw [ε, idemToIdemPlus, nerveMap_app_mk₁, idemInclusion_map_idempotent]
  rfl

private theorem original_fullyFaithful : SimplicialMap.IsFullyFaithful idemToIdemPlus.{0} := by
  rw [← displayIso_ι]
  exact ((SimplicialMap.precomp_geometricEquivalence_iff displayIso.hom i₀
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1).2
    (isFullyFaithful_fullSubcategory_ι P)

private theorem original_retractDense (y : IdemPlus.{0} _⦋0⦌) :
    ∃ x : (Idem : SSet.{0}) _⦋0⦌, Nonempty
      (Retract (HomotopyCategory.mk y)
        (HomotopyCategory.mk (idemToIdemPlus.{0}.app (op ⦋0⦌) x))) := by
  obtain ⟨x, h⟩ := retractDense y
  refine ⟨displayIso.inv.app (op ⦋0⦌) x, ?_⟩
  have hx := ConcreteCategory.congr_hom (congr_app displayIso.inv_hom_id (op ⦋0⦌)) x
  have ht := ConcreteCategory.congr_hom (congr_app displayIso_ι (op ⦋0⦌))
    (displayIso.inv.app (op ⦋0⦌) x)
  change displayIso.hom.app (op ⦋0⦌) (displayIso.inv.app (op ⦋0⦌) x) = x at hx
  change i₀.app (op ⦋0⦌) (displayIso.hom.app (op ⦋0⦌) (displayIso.inv.app (op ⦋0⦌) x)) = _ at ht
  rw [hx] at ht
  exact ht ▸ h

example : nerveVertex Y ∉ Set.range (i₀.app (op ⦋0⦌)) ∧
    trivialKanFibrations ((pre i₀).app IdemPlus.{0}) ∧
    ∃ F : IdemPlus.{0} ⟶ IdemPlus.{0}, i₀ ≫ F = i₀ ∧
      F.app (op ⦋1⦌) (ComposableArrows.mk₁ e) = ComposableArrows.mk₁ e := by
  refine ⟨omitted, trivialKanFibrations_pre_idempotentCompletion P idemPlus_extend
    idemPlus_extend retractDense, ?_⟩
  obtain ⟨F, hF⟩ := exists_extension_of_idempotentCompletion P idemPlus_extend retractDense i₀
  refine ⟨F, hF, ?_⟩
  have h := congrArg (displayIso.hom ≫ ·) hF
  rw [← Category.assoc, displayIso_ι] at h
  have he := ConcreteCategory.congr_hom (congr_app h (op ⦋1⦌)) ε
  change F.app (op ⦋1⦌) (idemToIdemPlus.app (op ⦋1⦌) ε) =
    idemToIdemPlus.app (op ⦋1⦌) ε at he
  simpa only [epsilon_image] using he

example :
    SimplicialMap.IsCategoricalEquivalence ((pre idemToIdemPlus.{0}).app IdemPlus.{0}) ∧
    ((pre idemToIdemPlus.{0}).app IdemPlus.{0}).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ _ (𝟙 IdemPlus.{0})) =
        functionSpaceVertexEquiv _ _ idemToIdemPlus.{0} ∧
    idemToIdemPlus.{0}.app (op ⦋1⦌) ε ≠ ComposableArrows.mk₁ (𝟙 X) := by
  refine ⟨isCategoricalEquivalence_pre_idempotentCompletion idemToIdemPlus
    original_fullyFaithful idemPlus_extend idemPlus_extend original_retractDense, ?_, ?_⟩
  · rw [functionSpaceVertexEquiv_pre, Category.comp_id]
  · rw [epsilon_image]
    intro h
    apply e_ne_id
    have he := CategoryTheory.Functor.congr_hom h (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    change e = 𝟙 X ≫ 𝟙 X ≫ 𝟙 X at he
    simpa only [Category.id_comp] using he

end IdempotentCompletionUniversalPropertyExample

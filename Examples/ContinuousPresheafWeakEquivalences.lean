module

import HigherToposTheory.Chapter3.EnrichedModel.ContinuousPresheafWeakEquivalences
import HigherToposTheory.Chapter3.SquareZeroCofibrancyModel
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-! A product of two noninvertible weak equivalences in the generated model. -/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.PresentableUniverseCore
open HigherToposTheory.PresentableUniverseCartesian
open HigherToposTheory.SquareZeroCofibrancy
open scoped HigherToposTheory.SquareZeroCofibrancy

namespace HigherToposTheory.Examples.ContinuousPresheafWeakEquivalences

noncomputable section

private abbrev κ := Cardinal.aleph0.{0}
local instance : Fact κ.IsRegular := Cardinal.fact_isRegular_aleph0

private abbrev Enlarged := (isContinuous.{0, 1} (Type 0) κ).FullSubcategory
local instance : IsLocallyPresentable.{1} Enlarged :=
  isLocallyPresentable_continuousPresheaves.{0, 0} (Type 0) κ
local instance : CartesianMonoidalCategory Enlarged :=
  cartesianMonoidalCategory_continuousPresheaves.{0, 0} (Type 0) κ
local instance : BraidedCategory Enlarged :=
  braidedCategory_continuousPresheaves.{0, 0} (Type 0) κ

private abbrev J : Type 0 ⥤ Enlarged := toContinuousPresheaves (Type 0) κ
private abbrev core := sharedSmallCore.{0, 0} (Type 0) κ
private abbrev G (_ : Bool) : MorphismProperty (Type 0) :=
  ofHoms (fun _ : Unit ↦ typeGenerator.{0})

private theorem hG (b : Bool) : Small.{0} (G b).toSet := inferInstance

private theorem hleft (b : Bool) (g : (G b).toSet) : IsCardinalPresentable g.1.left κ := by
  obtain ⟨_, h⟩ := (ofHoms_iff _ g.1.hom).1 g.2
  have hDom := congrArg Arrow.left h
  change g.1.left = PEmpty at hDom
  rw [hDom]
  exact (Types.isCardinalPresentable_iff _).2 (hasCardinalLT_of_finite _ _ le_rfl)

private theorem hright (b : Bool) (g : (G b).toSet) : IsCardinalPresentable g.1.right κ := by
  obtain ⟨_, h⟩ := (ofHoms_iff _ g.1.hom).1 g.2
  have hCod := congrArg Arrow.right h
  change g.1.right = PUnit at hCod
  rw [hCod]
  exact (Types.isCardinalPresentable_iff _).2 (hasCardinalLT_of_finite _ _ le_rfl)

private theorem hI : (G true).rlp = trivialFibrations (Type 0) := by
  rw [typeGenerator_rlp, trivialFibrations, type_weakEquivalences, inf_top_eq]

private def collapse : Bool ⟶ PUnit := ↾fun _ ↦ PUnit.unit

/-- Collapsing the two Boolean factors to points gives a weak equivalence but
still identifies distinct points in the enlarged category. -/
example :
    letI := core.imageModelStructure κ le_rfl G hG hleft hright hI typeGenerator_rlp
    WeakEquivalence (J.map collapse ⊗ₘ J.map collapse) ∧
      ¬ IsIso (J.map collapse ⊗ₘ J.map collapse) := by
  let := core.imageModelStructure κ le_rfl G hG hleft hright hI typeGenerator_rlp
  let : (weakEquivalences (Type 0)).IsMonoidal := by
    rw [type_weakEquivalences]
    exact ⟨fun _ _ _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩
  have hOld : (weakEquivalences (Type 0)).IsStableUnderFilteredColimits.{0, 0} := by
    rw [type_weakEquivalences]
    exact ⟨fun _ ↦ ⟨fun _ _ _ _ _ _ _ _ _ _ ↦ trivial⟩⟩
  have hTensor (X : Type 0) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    (Types.tensorProductAdjunction X).leftAdjoint_preservesColimits
  let : (weakEquivalences Enlarged).IsMonoidal :=
    imageModelStructure_weakEquivalences_isMonoidal.{0, 1, 0} κ hOld hTensor
      κ le_rfl G hG hleft hright hI typeGenerator_rlp
  have hCollapse : weakEquivalences Enlarged (J.map collapse) :=
    (core.imageModelStructure_map_iff κ le_rfl G hG hleft hright hI typeGenerator_rlp collapse).1.2
      (by rw [type_weakEquivalences]; trivial)
  refine ⟨(weakEquivalence_iff _).2 ((weakEquivalences Enlarged).tensorHom_mem _ _
    hCollapse hCollapse), fun h ↦ ?_⟩
  let e := Arrow.isoMk' (J.map collapse ⊗ₘ J.map collapse) (J.map (collapse ⊗ₘ collapse))
    (Functor.Monoidal.μIso J Bool Bool) (Functor.Monoidal.μIso J PUnit PUnit)
    (Functor.LaxMonoidal.μ_natural J collapse collapse).symm
  have : IsIso (J.map (collapse ⊗ₘ collapse)) :=
    ((isomorphisms Enlarged).arrow_mk_iso_iff e).1 h
  let := (fullyFaithful_toContinuousPresheaves.{0, 1} (Type 0) κ).full
  let := (fullyFaithful_toContinuousPresheaves.{0, 1} (Type 0) κ).faithful
  have hi := isIso_of_reflects_iso (collapse ⊗ₘ collapse) J
  have hEq : ((false, false) : Bool × Bool) = (true, false) :=
    ((isIso_iff_bijective _).1 hi).1 rfl
  exact Bool.false_ne_true (congrArg Prod.fst hEq)

end

end HigherToposTheory.Examples.ContinuousPresheafWeakEquivalences

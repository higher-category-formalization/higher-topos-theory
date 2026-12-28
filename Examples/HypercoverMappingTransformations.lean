module

import HigherToposTheory.Chapter7.HypercoverMappingTransformations
import all HigherToposTheory.Chapter7.RelativeNerveMappingSections
import Examples.HypercoverFiniteRefinement
import LeanFormalizations.Quasicategories.ExInfinityUnitMonomorphism
import Mathlib.CategoryTheory.CodiscreteCategory

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (exInfinity exInfinityUnit mono_exInfinityUnit_app)
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisLocalizedComparison

open HypercoverFiniteRefinement HypercoverIndex CoherentHypercoverIndex

noncomputable section

private abbrev Site := Codiscrete Bool
private abbrev base : Site := ⟨false⟩
private abbrev J : GrothendieckTopology Site := ⊥
private abbrev H := ObjectClass.split J base
private abbrev K : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool
private abbrev P : Siteᵒᵖ ⥤ SSet.{0} := (Functor.const Siteᵒᵖ).obj K

private def cover : Index H :=
  ofAugmentation H (𝟙 (representableSSet base))
    (HypercoverFiniteRefinementExample.Split.id_isSplitHypercover base J)

private abbrev W := cover.obj.left

private def flip : P ⟶ P :=
  (Functor.const Siteᵒᵖ).map ((Functor.const SimplexCategoryᵒᵖ).map (TypeCat.ofHom Bool.not))

private def mark : (simplicialPresheafMappingSpace W P) _⦋0⦌ :=
  presheafTensorFst W Δ[0] ≫
    { app := fun _ => SSet.const false
      naturality := by
        intro A B f
        rw [SSet.comp_const]
        rfl }

private def readMark (f : simplicialPresheafMappingSpace W P ⟶ simplicialPresheafMappingSpace W P) :
    Bool :=
  (((f.app (op ⦋0⦌) mark).app (op base)).app (op ⦋0⦌))
    (𝟙 base, SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0})))

/-- Boolean negation moves the literal marked vertex at the completed original split cover. -/
theorem coefficientTransformation_moves :
    (coefficientTransformation (A := H) flip).app (op (complete cover)) ≠
      (coefficientTransformation (A := H) (𝟙 P)).app (op (complete cover)) := by
  intro h
  rw [coefficientTransformation_app, coefficientTransformation_app] at h
  have hf := congrArg (fun f => f.hom) ((eHomEquiv SSet.{0}).injective h)
  change exInfinity.map (simplicialPresheafMappingPostcomp W flip) =
    exInfinity.map (simplicialPresheafMappingPostcomp W (𝟙 P)) at hf
  let := mono_exInfinityUnit_app (simplicialPresheafMappingSpace W P)
  have hs : simplicialPresheafMappingPostcomp W flip =
      simplicialPresheafMappingPostcomp W (𝟙 P) :=
    (cancel_mono (exInfinityUnit.app (simplicialPresheafMappingSpace W P))).mp
      ((exInfinityUnit.naturality _).trans ((congrArg (exInfinityUnit.app _ ≫ ·) hf).trans
        (exInfinityUnit.naturality _).symm))
  exact Bool.noConfusion (congrArg readMark hs)

end

end HigherToposTheory.HoyoisLocalizedComparison

module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter7.ToposShape.UniversalClassifierIdentityCoeff
import LeanFormalizations.Quasicategories.FinalObjects

open CategoryTheory HigherToposTheory HigherToposTheory.ToposShape Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace Examples.LTopCoefficients

noncomputable section

private def pointCoefficient : SmallQuasicategory.{0} := ⟨Δ[0], quasicategory_stdSimplex 0⟩

private def intervalCoefficient : SmallQuasicategory.{0} := ⟨Δ[1], quasicategory_stdSimplex 1⟩

/-- The identity elements of the point and interval coefficients are final and
project to different vertices of the classifier. -/
theorem distinct_classifier_identity_coefficients :
    (classifierCoefficientOver (𝟙 catInfinity.{0}.op) pointCoefficient).hom.app (op ⦋0⦌)
      (universalClassifierIdVertex pointCoefficient) ≠
    (classifierCoefficientOver (𝟙 catInfinity.{0}.op) intervalCoefficient).hom.app (op ⦋0⦌)
      (universalClassifierIdVertex intervalCoefficient) ∧
    IsFinal _ (universalClassifierIdVertex pointCoefficient) ∧
    IsFinal _ (universalClassifierIdVertex intervalCoefficient) := by
  refine ⟨?_, isFinal_universalClassifierIdVertex _, isFinal_universalClassifierIdVertex _⟩
  rw [universalClassifierIdVertex_proj, universalClassifierIdVertex_proj]
  intro h
  have hc := catInfinity.vertexEquiv.symm.injective (opObjEquiv.symm.injective h)
  have hshape : (Δ[0] : SSet.{0}) = (Δ[1] : SSet.{0}) := congrArg Subtype.val hc
  have hs : Subsingleton ((Δ[0] : SSet.{0}) _⦋0⦌) :=
    ⟨fun a b ↦ by
      apply stdSimplex.obj₀Equiv.injective
      apply Fin.ext
      have ha := (stdSimplex.obj₀Equiv a).isLt
      have hb := (stdSimplex.obj₀Equiv b).isLt
      omega⟩
  rw [hshape] at hs
  exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective
    (hs.allEq (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1)))

end

end Examples.LTopCoefficients

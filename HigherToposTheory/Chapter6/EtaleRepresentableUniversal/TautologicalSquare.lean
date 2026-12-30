module

import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionComparison
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionReflection
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionCylinder
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TautologicalRestriction
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TwoCylinderCoherence
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers

section
/-! HTT Remark 6.3.5.26, p. 630. The final-object test for the tautological
transformation in the representable base-change argument. -/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.SliceClassification
open HigherToposTheory.SiteSheaves (uliftEdge)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal

set_option backward.isDefEq.respectTransparency false

/-- Evaluate the literal restriction of H, keeping the edge in the first coordinate. -/
private theorem restrictedEval26 {Z : SSet.{u + 1}} [Z.Quasicategory]
    (hZ : IsInfinityTopos.{u, u + 1} Z) {X t : Z _⦋0⦌} (f : Z.Edge X t)
    (H : SSet.Homotopy (smallToLargeSheaves.{u} Z) (sliceRepresentableSheafFunctor hZ))
    (W : Z _⦋0⦌) :
    evaluatedTaut26 hZ f (natTransEdge
      (homotopyPrecomp (SSet.yonedaEquiv.symm (uliftEdge f).edge) H)) W =
      tautEvalSquare26 hZ W f H := by
  unfold evaluatedTaut26
  rw [show (natTransEdge _).edge = SSet.yonedaEquiv (curry
    (homotopyPrecomp (SSet.yonedaEquiv.symm (uliftEdge f).edge) H).h) from rfl,
    Equiv.symm_apply_apply, uncurry_curry]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem finalTautTest26 : FinalTautTest26.{u} := by
  intro Z hZ
  let : Z.Quasicategory := hZ.quasicategory
  obtain ⟨t, ht⟩ := hZ.connectivityAmbient.exists_isFinal
  obtain ⟨H, hH, bij⟩ := existsTautEvalBij26 hZ
  refine ⟨t, ht, ?_⟩
  intro X f
  let d := SSet.yonedaEquiv.symm (uliftEdge f).edge
  refine actionReflect26 hZ f (natTransEdge (homotopyPrecomp d H)) ?_ ?_
  · rw [← hH]
    exact (natTransWhiskerLeft_natTransHom d rfl rfl H (homotopyPrecomp d H) rfl).symm
  · intro W
    rw [restrictedEval26]
    exact bij ht W f

/-- Only the residual slice charts remain for the two conclusions of the converse. -/
private theorem bothOfResidualCharts26
    (inputs : ∀ (X : LTopStrict.{u}) (U : X.val.1 _⦋0⦌)
      (π : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1)) X.val.1),
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1))
        π.inverseImage →
      ∀ (P Q : SSet.{u + 1}) (f : GeometricMorphism.{u, u + 1} Q P),
        ResidualCharts26 (X := X) (Y := LTopStrict.of π.sourceTopos)
          (.of_geometricMorphism π) f)
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hα : IsRepresentableByEtaleMorphism α) :
    IsUniversalLTopSheafMorphism α ∧
    ∀ (Z : LTopStrict.{u}) (y : (spaces.vertexEquiv _).obj _⦋0⦌),
      HasEssentiallySmallFiberAt
        (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv
          (α ≫ lTopSheaves.{u}.ι ≫ evalAtVertex (lTopVertex Z) spaces.{u + 1})))).hom y :=
  bothOfFinalTaut26 finalTautTest26 inputs hα

end HigherToposTheory.EtaleRepresentableUniversal

end

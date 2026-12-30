module

import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ChartPasting
import all HigherToposTheory.Chapter6.LTopSheafSlicePullbackCharts
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.GeometricCharts
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ChartPoints
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ChartBaseChange
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TautologicalSquare
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.SlicePullback
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.SliceCharts
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionPath
public import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIsoCore
import HigherToposTheory.Chapter6.ToposAdjointFunctors
public import HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms

section
universe u
namespace HigherToposTheory.EtaleRepresentableUniversal

private theorem terminalApply26 : TerminalComparison26.{u} := by
  intro W Z f e ht
  exact LTopSheafSlicePullbackCharts.isPushoutSquare_etaleSliceComparison_of_isFinal f e ht

end HigherToposTheory.EtaleRepresentableUniversal

end

section
/-! HTT Remark 6.3.5.26, p. 630. Use the point of the representable test
as the inverse image for the slice chart in the converse. -/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u v

namespace HigherToposTheory.EtaleRepresentableUniversal

/-- **HTT Remark 6.3.5.26.** A morphism represented by an étale geometric morphism
is universal and has essentially small homotopy fibers at each test ∞-topos. -/
public theorem universal_and_smallFibers_of_representableByEtaleMorphism
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hα : IsRepresentableByEtaleMorphism α) :
    IsUniversalLTopSheafMorphism α ∧
    ∀ (Z : LTopStrict.{u}) (y : (spaces.vertexEquiv _).obj _⦋0⦌),
      HasEssentiallySmallFiberAt
        (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv
          (α ≫ lTopSheaves.{u}.ι ≫ evalAtVertex (lTopVertex Z) spaces.{u + 1})))).hom y :=
  bothOfTerminalComparison26 terminalApply26 hα

end HigherToposTheory.EtaleRepresentableUniversal

end

module

import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ChartPoints
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ChartBaseChange
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ChartPasting
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TautologicalSquare
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.SlicePullback
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.SliceCharts
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionPath
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIsoCore
import HigherToposTheory.Chapter6.ToposAdjointFunctors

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

set_option backward.isDefEq.respectTransparency false

private theorem mapPointTarget26 {A B : SSet.{v}} (F : A ⟶ B)
    {a b c : A _⦋0⦌} (e : A.Edge a b) (h : b = c) :
    (mapHomotopyCategory F).map (homMk (e.ofEq rfl h)) =
      homMk (e.map F) ≫ eqToHom (congrArg HomotopyCategory.mk (congrArg (F.app (op ⦋0⦌)) h)) := by
  subst c
  rw [SSet.mapHomotopyCategory_map_homMk, eqToHom_refl, Category.comp_id]
  rfl

variable {P Q : SSet.{u + 1}} (X : LTopStrict.{u}) (U : X.val.1 _⦋0⦌)
  (π : GeometricMorphism.{u, u + 1} (sl26 U) X.val.1)
  (f : GeometricMorphism.{u, u + 1} Q P)

private theorem slicePoints26 : SlicePoints26 X U π f.targetTopos := by
  let : P.Quasicategory := f.targetTopos.quasicategory
  intro V x hx g
  obtain ⟨γ, hγ⟩ := slicePoint26 X U π f V x hx g
  let Y := etaleSliceObj f.targetTopos V
  have hi := mem_inverseImageFunctors.mp γ.1.2
  obtain ⟨r, hr⟩ := X.property.exists_rightAdjoint Y.property hi.1
  let φ : GeometricMorphism.{u, u + 1} Y.val.1 X.val.1 :=
    ⟨Y.property, X.property, r, _, hr, hi.2⟩
  let e := opEdge ((coreEdge26 (X := X) (Y := Y) γ).ofEq
    rfl (lTopVertex_etaleSliceObj f.targetTopos V))
  let p := lTopEdge (X := X) (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)
  have ht : SSet.opObjEquiv.symm (lTopVertex X) =
      (opEdgeMap (SSet.yonedaEquiv.symm p.edge)).app (op ⦋0⦌) ((stdSimplex.obj₀Equiv (n := 1)).symm 1) := by
    rw [presheaves.opEdgeMap_edge]
    exact (one26 (opEdge p)).symm
  refine ⟨φ, Subtype.ext (hx.trans (smallToLargeSheaves_app_val V).symm),
    e.ofEq rfl ht, rfl, ?_⟩
  rw [mapPointTarget26]
  exact hγ

/-- Both conclusions of the converse for the given étale-representable arrow,
pending only the comparison on edges with final target. -/
private theorem bothOfTerminalComparison26 (comparison : TerminalComparison26.{u})
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hα : IsRepresentableByEtaleMorphism α) :
    IsUniversalLTopSheafMorphism α ∧
    ∀ (Z : LTopStrict.{u}) (y : (spaces.vertexEquiv _).obj _⦋0⦌),
      HasEssentiallySmallFiberAt
        (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv
          (α ≫ lTopSheaves.{u}.ι ≫ evalAtVertex (lTopVertex Z) spaces.{u + 1})))).hom y := by
  refine bothOfSlicePoints26 finalTautTest26 ?_ hα
  intro X U π _ P Q f
  refine ⟨slicePoints26 X U π f, ?_⟩
  intro V γ T a _ d H hH _
  exact residualCartesian26 f comparison d (X := X) (Y := LTopStrict.of π.sourceTopos)
    (.of_geometricMorphism π) H hH

end HigherToposTheory.EtaleRepresentableUniversal

end

module

public import HigherToposTheory.Chapter7.DisjointEtaleChartValueLiftPoints
public import HigherToposTheory.Chapter5.AdjointMappingSpaceOppositeEvaluation
public import HigherToposTheory.Chapter7.ToposShape.RepresentableProSpaces
import HigherToposTheory.Chapter7.TensoringCorepresentedAdjunction
import HigherToposTheory.Chapter7.YonedaPathComponents
import all HigherToposTheory.Chapter7.DisjointEtaleChartMappingClass

/-! Compare the actual small Yoneda values of the chart point with the
singular model used by the original chart section adjunction. -/

public noncomputable section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "H" => SimplicialGeometricHomotopyCategory

/-- The literal small Yoneda functor evaluated at a chart source vertex. -/
abbrev chartSmallYonedaModel (x : spaces.{u} _⦋0⦌) : spaces.{u} ⟶ spaces.{u} :=
  (functionSpaceVertexEquiv _ _).symm
    (ToposShape.spacesCorepresentableFamily.app (op ⦋0⦌) (SSet.opObjEquiv.symm x))

private abbrev largeTestIndex := (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}

private abbrev chartSmallYonedaLift (x : spaces.{u} _⦋0⦌) : largeTestIndex.{u} ⟶ spaces.{u + 1} :=
  (SSet.uliftFunctor.{u + 2, u + 1}).map (chartSmallYonedaModel x) ≫ spacesValueUniverseLift.{u}

private abbrev oppositeSingularKan (x y : spaces.{u} _⦋0⦌) : KanCat.{u + 1} :=
  ⟨printedYonedaObject (SSet.opObjEquiv.symm y) ⟶[SSet.{u + 1}]
      printedYonedaObject (SSet.opObjEquiv.symm x),
    realizationSingularCategory_kanComplex spaces.{u}.op _ _⟩

private theorem chartSmallYonedaLift_corepresented (x : spaces.{u} _⦋0⦌) :
    AreHomotopic (chartSmallYonedaLift x) (printedCovariantYonedaRestriction x) := by
  have h := ToposShape.spacesCorepresentableFamily_corepresented (SSet.opObjEquiv.symm x)
  rw [Equiv.apply_symm_apply] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem printedCovariantYonedaVertex_eq (x y : spaces.{u} _⦋0⦌) :
    (printedCovariantYonedaRestriction x).app (op ⦋0⦌) (ULift.up y) =
      spaces.ofKan (oppositeSingularKan x y) := by
  apply spaces.vertexEquiv.injective
  rw [spaces.vertexEquiv_ofKan]
  apply (show Function.Injective (fun Z : KanCat.{u + 1} ↦ Z.obj) from by
    rintro ⟨X, hX⟩ ⟨Y, hY⟩ h
    cases h
    rfl)
  rw [printedCovariantYonedaRestriction_eq_map_printedYonedaPresheaf]
  exact printedYonedaPresheaf_vertex (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm y)

set_option backward.isDefEq.respectTransparency false in
private def chartSmallYonedaAtIso (x y : spaces.{u} _⦋0⦌) :
    chartValueLiftFunctor.{u}.obj (HomotopyCategory.mk ((chartSmallYonedaModel x).app (op ⦋0⦌) y)) ≅
      HomotopyCategory.mk (spaces.ofKan (oppositeSingularKan x y)) := by
  let k : largeTestIndex.{u} _⦋0⦌ := ULift.up y
  let E := evalAtVertex k spaces.{u + 1}
  let V := functorSimplicialSetVertexEquiv largeTestIndex.{u} spaces.{u + 1}
  have h (f : largeTestIndex.{u} ⟶ spaces.{u + 1}) :
      E.app (op ⦋0⦌) (V.symm f) = f.app (op ⦋0⦌) k := by
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact evalAtVertex_app_functionSpaceVertexEquiv f k
  let e := (chartSmallYonedaLift_corepresented x).some
  exact eqToIso (congrArg HomotopyCategory.mk (h (chartSmallYonedaLift x)).symm) ≪≫
    (mapHomotopyCategory E).mapIso e ≪≫
    eqToIso (congrArg HomotopyCategory.mk ((h _).trans (printedCovariantYonedaVertex_eq x y)))

private def chartSmallYonedaOppositePointEquiv (x y : spaces.{u} _⦋0⦌) :
    (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶
        HomotopyCategory.mk ((chartSmallYonedaModel x).app (op ⦋0⦌) y)) ≃
      (𝟙_ H ⟶ (Q).obj (oppositeSingularKan x y).obj) :=
  (chartLiftedPointEquiv ((chartSmallYonedaModel x).app (op ⦋0⦌) y)).trans
    (((Iso.refl _).homCongr (chartSmallYonedaAtIso x y)).trans
      (spacesπ₀CorepresentableBy.homEquiv.trans (geometricPointEquiv _)))

/-- Use a single coherent comparison with the printed opposite model and the
edge-preserving transport to the direct singular model of the chart. -/
def chartSmallYonedaToSingularPoints (x y : spaces.{u} _⦋0⦌) :
    (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶
        HomotopyCategory.mk ((chartSmallYonedaModel x).app (op ⦋0⦌) y)) ≃
      (𝟙_ H ⟶ (Q).obj (chartSingularMappingKan x y).obj) :=
  (chartSmallYonedaOppositePointEquiv x y).trans
    ((Iso.refl _).homCongr (singularMappingSpaceOppositeIso x y))

/-- The class represented by the reversed edge, read in the actual small
Yoneda family using the specified coherent comparison. -/
def chartSmallYonedaEdgeClass {x y : spaces.{u} _⦋0⦌} (e : Edge x y) :
    HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶
      HomotopyCategory.mk ((chartSmallYonedaModel x).app (op ⦋0⦌) y) :=
  (chartSmallYonedaOppositePointEquiv x y).symm (singularMappingEdgeClass (opEdge e))

/-- The original representative is preserved when its small Yoneda point
passes to the direct singular model. -/
theorem chartSmallYonedaToSingularPoints_edge {x y : spaces.{u} _⦋0⦌} (e : Edge x y) :
    chartSmallYonedaToSingularPoints x y (chartSmallYonedaEdgeClass e) =
      singularMappingEdgeClass e := by
  simp only [chartSmallYonedaToSingularPoints, chartSmallYonedaEdgeClass, Equiv.trans_apply,
    Equiv.apply_symm_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp]
  exact singularMappingSpaceOppositeIso_edge e

/-- The comparison identifies the original small corepresented point with
the same arrow under the ordinary singular readback. -/
theorem chartSmallYonedaToSingularPoints_class {x y : spaces.{u} _⦋0⦌} (e : Edge x y) :
    singularMappingPointEquiv x y
      (chartSmallYonedaToSingularPoints x y (chartSmallYonedaEdgeClass e)) = homMk e := by
  rw [chartSmallYonedaToSingularPoints_edge, singularMappingPointEquiv_edge]

/-- Read classes in the original small Yoneda value as arrows from its
corepresenting chart vertex. -/
def chartSmallYonedaClassEquiv (x y : spaces.{u} _⦋0⦌) :
    (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶
        HomotopyCategory.mk ((chartSmallYonedaModel x).app (op ⦋0⦌) y)) ≃
      (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :=
  (chartSmallYonedaToSingularPoints x y).trans (singularMappingPointEquiv x y)

/-- The small-family class obtained from a representative depends only on
its homotopy class, with the same value on the original edge. -/
theorem chartSmallYonedaClassEquiv_symm_edge {x y : spaces.{u} _⦋0⦌} (e : Edge x y) :
    (chartSmallYonedaClassEquiv x y).symm (homMk e) = chartSmallYonedaEdgeClass e :=
  (chartSmallYonedaClassEquiv x y).symm_apply_eq.mpr (chartSmallYonedaToSingularPoints_class e).symm

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

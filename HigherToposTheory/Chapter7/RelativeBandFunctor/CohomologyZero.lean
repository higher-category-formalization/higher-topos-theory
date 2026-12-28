module

public import HigherToposTheory.Chapter7.AbelianSheafCohomology
import all HigherToposTheory.Chapter7.AbelianSheafCohomology
import all HigherToposTheory.Chapter7.ToposCohomologyGroups
import all HigherToposTheory.Chapter7.CohomologyProductFunctoriality

/-!
# The zero class of abelian sheaf cohomology

For HTT Remark 7.2.2.28, identify the unit from Remark 7.2.2.16 with the
pointing of the specified Eilenberg–Mac Lane object.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.CohomologyProductFunctoriality
open HigherToposTheory.ToposCohomologyGroups
open scoped Simplicial

universe u

namespace HigherToposTheory.AbelianSheafCohomology

variable {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]
  (t : X _⦋0⦌) (n : ℕ) (A : CommGrp (discreteObjectsCategory X))

private theorem map_from_unit
    (f : 𝟙_ (CommGrp (discreteObjectsCategory X)) ⟶ A)
    (c : abelianCohomologySet hX t n (𝟙_ _))
    (g : HomotopyCategory.mk t ⟶ HomotopyCategory.mk (emSource (abelianEMObject hX n A).val)) :
    letI := hX.connectivityAmbient.quasicategory
    abelianCohomologySetEquivHom hX t n A ((abelianCohomologySetFunctor hX t n).map f c) =
      g ≫ homMk (arrowVertexEdge (abelianEMObject hX n A).val) := by
  let := hX.connectivityAmbient.quasicategory
  let B := 𝟙_ (CommGrp (discreteObjectsCategory X))
  let K := abelianClassifyingMap hX n
  let P := (abelianEMObject hX n B).val
  let Q := (abelianEMObject hX n A).val
  let G := abelianEMTargetFunctor hX n
  have : PreservesFiniteProducts G := preservesFiniteProducts_abelianEMTargetFunctor hX n
  let hB : IsTerminal (HomotopyCategory.mk (abelianEMTarget hX n B)) :=
    IsTerminal.isTerminalObj G B CartesianMonoidalCategory.isTerminalTensorUnit
  let s := (isTerminalOfIsFinal (isEilenbergMacLaneObject_iff.mp
    (isEilenbergMacLaneObject_abelianEMObject hX n B)).1).from (HomotopyCategory.mk t)
  let e := (CohomologyProductFunctoriality.nerveEdge f).map (K ≫ (eilenbergMacLaneObjects X n).ι)
  have sq : homMk (evaluatedEdge P) ≫ G.map f =
      (mapHomotopyCategory (arrowEndpoint X 0)).map (homMk e) ≫ homMk (evaluatedEdge Q) := by
    have hm : G.map f = (mapHomotopyCategory (arrowEndpoint X 1)).map (homMk e) := by
      unfold G abelianEMTargetFunctor
      rw [homotopyCategoryFunctor_map, mapHomotopyCategory_map_homMk]
      rfl
    rw [hm]
    exact (evaluatedEdge_naturality (homMk e)).symm
  have he : arrowVertexEdge Q = evaluatedEdge Q :=
    Edge.ext ((arrowVertexEdge_edge_eq Q).trans (evaluatedEdge_edge_uncurry Q).symm)
  change rightMappingComponentsEquiv t (abelianEMTarget hX n A)
    ((rightMappingComponentsEquiv t (abelianEMTarget hX n A)).symm
      (rightMappingComponentsEquiv t (abelianEMTarget hX n B) c ≫ G.map f)) =
    g ≫ homMk (arrowVertexEdge Q)
  erw [Equiv.apply_symm_apply, hB.hom_ext (rightMappingComponentsEquiv t (abelianEMTarget hX n B) c)
      (s ≫ homMk (evaluatedEdge P)),
    Category.assoc, sq, ← Category.assoc, he]
  exact congrArg (· ≫ homMk (evaluatedEdge Q))
    ((isTerminalOfIsFinal (isEilenbergMacLaneObject_iff.mp
      (isEilenbergMacLaneObject_abelianEMObject hX n A)).1).hom_ext _ _)

/-- The canonical group unit is represented by the EM pointing precomposed with
any map to its final source. In particular, the domain need not itself be final. -/
theorem abelianCohomologySetEquivHom_one
    (g : HomotopyCategory.mk t ⟶ HomotopyCategory.mk (emSource (abelianEMObject hX n A).val)) :
    letI := hX.connectivityAmbient.quasicategory
    letI := abelianCohomologyCommGroup hX t n A
    abelianCohomologySetEquivHom hX t n A 1 =
      g ≫ homMk (arrowVertexEdge (abelianEMObject hX n A).val) := by
  let := hX.connectivityAmbient.quasicategory
  let F := abelianCohomologySetFunctor hX t n
  have : PreservesFiniteProducts F := preservesFiniteProducts_abelianCohomologySetFunctor hX t n
  let : BraidedCategory (CommGrp (discreteObjectsCategory X)) := .ofCartesianMonoidalCategory
  refine (congrArg (abelianCohomologySetEquivHom hX t n A)
    (commGroupOfPreservesFiniteProducts_one F (commGrpToCommGrpCommGrp.obj A))).trans ?_
  exact map_from_unit hX t n A _ _ g

/-- Additive form of the pointing formula for the canonical cohomology group. -/
theorem abelianCohomologySetEquivHom_zero
    (g : HomotopyCategory.mk t ⟶ HomotopyCategory.mk (emSource (abelianEMObject hX n A).val)) :
    letI := hX.connectivityAmbient.quasicategory
    letI := abelianCohomologyAddCommGroup hX t n A
    abelianCohomologySetEquivHom hX t n A (Additive.toMul (0 : Additive
      (abelianCohomologySet hX t n A))) =
      g ≫ homMk (arrowVertexEdge (abelianEMObject hX n A).val) :=
  abelianCohomologySetEquivHom_one hX t n A g

/-- A class vanishes precisely when its image factors through the specified EM arrow. -/
theorem abelianCohomology_eq_one_iff_factors (c : abelianCohomologySet hX t n A) :
    letI := hX.connectivityAmbient.quasicategory
    letI := abelianCohomologyCommGroup hX t n A
    c = 1 ↔ ∃ g : HomotopyCategory.mk t ⟶ HomotopyCategory.mk (emSource (abelianEMObject hX n A).val),
      abelianCohomologySetEquivHom hX t n A c =
        g ≫ homMk (arrowVertexEdge (abelianEMObject hX n A).val) := by
  let := hX.connectivityAmbient.quasicategory
  constructor
  · rintro rfl
    let g := (isTerminalOfIsFinal (isEilenbergMacLaneObject_iff.mp
      (isEilenbergMacLaneObject_abelianEMObject hX n A)).1).from (HomotopyCategory.mk t)
    exact ⟨g, abelianCohomologySetEquivHom_one hX t n A g⟩
  · rintro ⟨g, hg⟩
    exact (abelianCohomologySetEquivHom hX t n A).injective
      (hg.trans (abelianCohomologySetEquivHom_one hX t n A g).symm)

end HigherToposTheory.AbelianSheafCohomology

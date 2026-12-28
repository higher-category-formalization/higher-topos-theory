module

public import HigherToposTheory.Chapter7.DisjointEtaleDiscreteCocone
public import HigherToposTheory.Chapter7.ToposShape.RepresentableProSpaces
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter6.LeftFibrationUniqueness
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter7.TensoringCorepresentedAdjunction
import HigherToposTheory.Chapter7.ToposShape.ProSpaceMorphisms

/-! Corepresenting the actual diagonal-product sections by the discrete space
of geometric summands, and transporting this shape to the bounded apex. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories
open HigherToposTheory.FilteredDiagonalBaseChange HigherToposTheory.ToposShape

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

set_option backward.isDefEq.respectTransparency false

private instance (I : Type u) : FunctorToTypes.Small.{u} (chartIndex I) :=
  fun _ ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} _))

private theorem diagonal_point (I : Type u) :
    (diagonalFunctor (chartIndex I) spaces.{u}).app (op ⦋0⦌)
      (spaces.ofKan onePointSpace.{u}) =
    functionSpaceVertexEquiv _ _ (SSet.const (spaces.ofKan onePointSpace.{u})) := by
  rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  apply (functorSimplicialSetVertexEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  exact diagonalFunctor_vertex _ _ _

private theorem colimit_diagonal_point_iso (I : Type u) :
    Nonempty (HomotopyCategory.mk
      (((diagonalFunctor (chartIndex I) spaces.{u}) ≫
        spaceColimitFunctor (chartIndex I)).app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})) ≅
      HomotopyCategory.mk (spaces.ofKan (discreteKan I))) := by
  let b : chartIndex I ⟶ spaces.{u} := SSet.const (spaces.ofKan onePointSpace.{u})
  obtain ⟨hbase, hcolim, hapex⟩ := spaceColimitFunctor_vertex b
  change Nonempty (HomotopyCategory.mk ((spaceColimitFunctor (chartIndex I)).app _
    ((diagonalFunctor (chartIndex I) spaces.{u}).app _ _)) ≅ _)
  rw [diagonal_point, hapex, ← chartDiscreteCoproduct_apex]
  exact hcolim.nonempty_apex_iso (chartDiscreteCoproduct_isColimit I)
    ((hbase.trans (chartDiscreteCoproduct_diagram I).symm) ▸ AreHomotopic.refl _)

/-- The diagonal followed by the actual chart product is corepresented by
the discrete Kan complex indexed by the geometric summands. -/
theorem chartSections_corepresented (I : Type u) :
    IsCorepresentedInSmallSpaces (spaces.ofKan (discreteKan I))
      ((chartSections I).inverseImage ≫ (chartSections I).pushforward) := by
  let J := chartIndex I
  let q := chartSections I
  let δ := diagonalFunctor J spaces.{u}
  let L := spaceColimitFunctor J
  let R := q.pushforward
  let p := spaces.ofKan onePointSpace.{u}
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let : ((ihom J).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hL : IsQuasicategoryLeftAdjoint L δ := by
    have h := colimitFunctorFromSection_isQuasicategoryLeftAdjoint J
      isInfinityTopos_spaces.admitsSmallColimits
      (spaceColimitDiagramSection J) (spaceColimitDiagramSection_restriction J)
    rw [colimitFunctorFromSection_spaceColimitDiagramSection] at h
    exact h
  have hR : IsQuasicategoryLeftAdjoint δ R := q.adjunction
  have h := isQuasicategoryLeftAdjoint_comp δ L R δ hR hL
  have hh := h.areHomotopic_printedCovariantYonedaRestriction p
  have hp := areHomotopic_printedCovariantYonedaRestriction_point.{u}.comp_left (U.map (δ ≫ R))
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hp
  obtain ⟨e⟩ := colimit_diagonal_point_iso I
  exact hp.symm.trans (hh.symm.trans (areHomotopic_printedCovariantYonedaRestriction_of_iso e))

/-- Comparison of shape vertices obtained from the equivalence of the actual
space-valued functors. -/
def chartDiscreteIsoShape (I : Type u) :
    HomotopyCategory.mk (spacesToProSpaces.app (op ⦋0⦌) (spaces.ofKan (discreteKan I))) ≅
      HomotopyCategory.mk (toposShape (chartSections I)) := by
  let a := spaces.ofKan (discreteKan I)
  let F := (chartSections I).inverseImage ≫ (chartSections I).pushforward
  let hF : IsProSpace F := isProSpace_shapeFunctor (chartSections I)
  have hG := ToposShape.spacesCorepresentableFamily_corepresented (opObjEquiv.symm a)
  rw [Equiv.apply_symm_apply] at hG
  have hFG : AreHomotopic F ((functionSpaceVertexEquiv _ _).symm
      (ToposShape.spacesCorepresentableFamily.app (op ⦋0⦌) (opObjEquiv.symm a))) := by
    have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}).Quasicategory :=
      (quasicategory_ulift_iff _).2 inferInstance
    apply AreHomotopic.of_uliftFunctor_map
    apply AreHomotopic.of_comp_isFullyFaithful spacesValueUniverseLift_isFullyFaithful
    exact (chartSections_corepresented I).trans hG.symm
  change HomotopyCategory.mk (spacesToProSpaces.app (op ⦋0⦌) a) ≅
    HomotopyCategory.mk (proVertex F hF)
  rw [ToposShape.spacesToProSpaces_vertex]
  exact ((nonempty_proVertex_iso_iff hF (isProSpace_of_corepresentedInSmallSpaces
    (ToposShape.spacesCorepresentableFamily_corepresented (opObjEquiv.symm a)))).2 hFG).some

/-- The finite discrete corepresentable computes the named original bounded
hypercover pro-space through the actual chart shape comparison. -/
def chartDiscreteIsoBounded {I : Type u} [Finite I]
    (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)] :
    HomotopyCategory.mk (spacesToProSpaces.app (op ⦋0⦌) (spaces.ofKan (discreteKan I))) ≅
      HomotopyCategory.mk (boundedProVertex (smallAffineTopology K) (smallAffineTerminal K)) :=
  chartDiscreteIsoShape I ≪≫ chartShapeIsoBounded K

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

module

public import Examples.RealizationConnectivitySpaces
public import HigherToposTheory.Chapter6.ConnectivityLocalization
public import HigherToposTheory.Chapter5.Presheaves
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter5.PresheafSequentialColimits

/-!
# Transport of moving realization maps to presheaves on a point

Use the inverse of the point isomorphism, with its actual inverse as right
adjoint. In particular the degree-zero example is not a weak equivalence.
-/

public section

open CategoryTheory Opposite SSet CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder)
open HigherToposTheory.BisimplicialDiagonal HigherToposTheory.RealizationConnectivity
open scoped Simplicial

universe u

namespace HigherToposTheory.SpacesSliceMapping.VertexExample

noncomputable section

private theorem adjoint_iso {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (e : C ≅ D) : IsQuasicategoryLeftAdjoint e.hom e.inv := by
  have ff : SimplicialMap.IsFullyFaithful e.inv :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1
  let η : AdjunctionUnitTransformation e.hom e.inv :=
    simplicialHomotopyOfCylinder (fst C Δ[1]) (by simp) (by simp)
  refine (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
    ⟨η, (unit_iff_isIso_preHom ff η).2 ?_⟩
  intro x y
  have hi {T : C ⟶ C} (hT : T = 𝟙 C) (α : LocalizationUnit T)
      (h : α.h = fst C Δ[1]) : IsIso (eEdge (α.app x)) := by
    subst T
    have he : α.app x = Edge.id x := by
      apply Edge.ext
      apply SSet.yonedaEquiv.symm.injective
      rw [LocalizationUnit.app, simplicialHomotopy_component_yoneda, h, lift_fst]
      rw [Edge.id_edge, ← SSet.stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
        SSet.comp_const]
    rw [he, isIso_eEdge_iff, HomotopyCategory.homMk_id]
    infer_instance
  have := hi e.hom_inv_id η rfl
  exact isIso_preHom (eEdge (LocalizationUnit.app η x)) _

private theorem point_lex : IsLeftExact presheaves.pointIso.{u}.inv := by
  apply (isKappaLeftExact_iff_op _ _).2
  let := quasicategory_op (X := spaces.{u})
  let := quasicategory_op (X := presheaves (Δ[0] : SSet.{u}))
  apply (isRightExact_iff_preservesFiniteColimits presheaves.finiteColimits_opSpaces _).2
  intro K _ q hq
  exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _) q).2 hq

/-- The original inclusion, transported into the functor quasicategory. -/
theorem point_inclusion_connective :
    IsNConnective 0 ((RealizationConnectivity.realizationEdge
      (diagramMap coherentIso.{u})).map presheaves.pointIso.inv) :=
  realization_inclusion_connective.map_of_leftExact_leftAdjoint point_lex
    (adjoint_iso presheaves.pointIso.symm) (fun _ h ↦ presheaves.finiteLimits_spaces h)

attribute [local instance] coherentIso_kanComplex realizationRowsKan

/-- Transport the moving transposition in every degree. The required
sphere limits are now supplied by the spaces computation. -/
theorem point_swap_connective (n : ℕ) :
    IsNConnective (((n : WithTop ℕ) : WithBot (WithTop ℕ)))
      ((spacesEdge (realizationMap swapRows.{u})).map presheaves.pointIso.inv) :=
  (realization_swap_connective n).map_of_leftExact_leftAdjoint point_lex
    (adjoint_iso presheaves.pointIso.symm) (fun _ h ↦ presheaves.finiteLimits_spaces h)

end

end HigherToposTheory.SpacesSliceMapping.VertexExample

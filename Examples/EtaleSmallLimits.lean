module

import HigherToposTheory.Chapter6.EtaleSmallLimits
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import HigherToposTheory.Chapter6.EtalePropositionComplete
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter7.SpacesConnectivity

/-!
# Conditions (1) and (3) of HTT Proposition 6.3.5.11 without (2)

For the geometric morphism from arrows of spaces to spaces, inverse image
takes a space to its identity arrow. The left adjoint evaluates at the target.
We test the actual adjunct squares and use the map from the empty-to-point
arrow to the identity of the point to detect failure of conservativity.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.SliceClassification
open HigherToposTheory.FilteredDiagonalBaseChange
open SSet.HomotopyCategory (homMk homMk_comp_homMk homMk_id)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace HigherToposTheory.EtaleSmallLimitsExample

universe u

private theorem pullback_iff_cartesian {C : SSet.{u}} [C.Quasicategory]
    {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (e : Edge v w) :
    IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm e.edge)) ↔
      cartesianMorphisms (arrowEndpoint C 1) (homMk e) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  rw [cartesianMorphisms_homMk_iff, isCartesianEdge_arrowTarget_iff_isPullbackSquare]

/-- Evaluation at the target preserves pointwise pullbacks. Under adjunction
the evaluated square differs from the adjunct only by an isomorphism on the
source arrow, since the diagonal is fully faithful. -/
private theorem target_adjunct_pullbacks {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (η : AdjunctionUnitTransformation (arrowEndpoint C 1) (constantArrowFunctor C))
    (hη : η.IsUnit) : η.AdjunctSquaresPreservePullbacks := by
  intro w d σ τ hστ hσ
  let F := (ihom (Δ[1] : SSet.{u})).map (arrowEndpoint C 1)
  let G := (ihom (Δ[1] : SSet.{u})).map (constantArrowFunctor C)
  have hG : SimplicialMap.IsFullyFaithful G := by
    apply isFullyFaithful_ihom_map
    have h := isQuasicategoryLeftAdjoint_constantArrowFunctor_arrowEndpoint_zero C
    apply h.isFullyFaithful_iff_areHomotopic_id.mpr
    rw [constantArrowFunctor_arrowEndpoint]
    exact AreHomotopic.refl _
  obtain ⟨ff⟩ := hG.ordinary
  let := ff.full
  let := ff.faithful
  obtain ⟨adj, hadj⟩ := η.exists_adjunction_postcompose hη Δ[1]
  let unit := (η.postcompose Δ[1]).component w
  have hUnit : IsIso (homMk (unit.map F)) := by
    rw [← mapHomotopyCategory_map_homMk, ← hadj w]
    let ε := adj.counit.app ((mapHomotopyCategory F).obj (HomotopyCategory.mk w))
    have h : (mapHomotopyCategory F).map (adj.unit.app (HomotopyCategory.mk w)) = inv ε :=
      (cancel_mono ε).mp ((adj.left_triangle_components _).trans (IsIso.inv_hom_id ε).symm)
    rw [h]
    infer_instance
  have hEval : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm (σ.map F).edge)) := by
    change IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm (F.app _ σ.edge)))
    rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_right]
    exact isPullbackSquare_evaluation hC hσ (stdSimplex.obj₀Equiv.symm 1)
  obtain ⟨t⟩ := hστ
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  have hCart := (pullback_iff_cartesian _).mp hEval
  rw [← homMk_comp_homMk (t.map F)] at hCart
  have hτ := (pullback_iff_cartesian _).mpr
    ((cartesianMorphisms_isIso_comp_iff (homMk (unit.map F)) (homMk ((τ.map G).map F))).mp hCart)
  have hGF : G ≫ F = 𝟙 _ := by
    rw [← Functor.map_comp, constantArrowFunctor_arrowEndpoint]
    exact (ihom (Δ[1] : SSet.{u})).map_id C
  have he : ((τ.map G).map F).edge = τ.edge := by
    change (G ≫ F).app _ τ.edge = _
    rw [hGF]
    rfl
  rwa [he] at hτ

/-- The square from an arrow to the identity of its target detects every
noninvertible arrow at the source and is invertible at the target. -/
private theorem target_not_conservative {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (e : Edge x y) (he : ¬ IsIso (homMk e)) :
    ¬ (mapHomotopyCategory (arrowEndpoint C 1)).ReflectsIsomorphisms := by
  intro h
  let v := arrowVertexOfEdge e
  let w := arrowVertexOfEdge (Edge.id y)
  have hv : ¬ IsIso (arrowClass v) := by
    change ¬ IsIso (homMk (evaluatedEdge (arrowVertexOfEdge e)))
    rw [homMk_evaluatedEdge_arrowVertexOfEdge, isIso_comp_left_iff, isIso_comp_right_iff]
    exact he
  have hw : IsIso (arrowClass w) := by
    change IsIso (homMk (evaluatedEdge (arrowVertexOfEdge (Edge.id y))))
    rw [homMk_evaluatedEdge_arrowVertexOfEdge, homMk_id]
    infer_instance
  let t := eqToHom (congrArg HomotopyCategory.mk
    ((arrowVertexOfEdge_endpoint_one e).trans (arrowVertexOfEdge_endpoint_one (Edge.id y)).symm))
  obtain ⟨φ, _, hφ⟩ := exists_arrowHom (v := v) (w := w)
    (arrowClass v ≫ t ≫ inv (arrowClass w)) t (by
      rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id])
  have : IsIso (targetMap φ) := hφ ▸ inferInstanceAs (IsIso t)
  have : IsIso φ := isIso_of_reflects_iso φ (mapHomotopyCategory (arrowEndpoint C 1))
  have : IsIso (sourceMap φ) := Functor.map_isIso (mapHomotopyCategory (arrowEndpoint C 0)) φ
  apply hv
  rw [← isIso_comp_right_iff (arrowClass v) (targetMap φ), ← sourceMap_comp_arrowClass]
  infer_instance

private theorem target_evaluation_not_conservative :
    ¬ (mapHomotopyCategory (arrowEndpoint spaces.{0} 1)).ReflectsIsomorphisms := by
  let X := discreteKanFunctor.obj (PEmpty.{1} : Type 0)
  let Y := discreteKanFunctor.obj (PUnit.{1} : Type 0)
  let f : (PEmpty.{1} : Type 0) ⟶ (PUnit.{1} : Type 0) := TypeCat.ofHom PEmpty.elim
  let e : Edge (spaces.ofKan X) (spaces.ofKan Y) := spacesEdgeOfHom (discreteKanFunctor.map f)
  apply target_not_conservative e
  intro h
  obtain ⟨g, _⟩ := exists_edge_of_homotopyCategory_hom (inv (homMk e))
  let φ : Y ⟶ X := eqToHom (spaces.vertexEquiv.apply_symm_apply Y).symm ≫
    spacesHom g ≫ eqToHom (spaces.vertexEquiv.apply_symm_apply X)
  exact PEmpty.elim (φ.hom.app (op ⦋0⦌) PUnit.unit)

local instance : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) :=
  LocalMorphismClasses.small_of_finite _

/-- The genuine geometric morphism with constant-arrow inverse image. -/
def π := limitGeometricMorphism isInfinityTopos_spaces.{0} (Δ[1] : SSet.{1})

/-- Small limits and the actual adjunct pullback condition hold, but target
evaluation fails to reflect equivalences and the morphism is not étale. -/
theorem conditions_one_and_three_without_two :
    PreservesSmallLimits.{0} π.inverseImage ∧
      ∃ η : AdjunctionUnitTransformation (arrowEndpoint spaces.{0} 1) π.inverseImage,
        η.IsUnit ∧ η.AdjunctSquaresPreservePullbacks ∧
        ¬ (mapHomotopyCategory (arrowEndpoint spaces.{0} 1)).ReflectsIsomorphisms ∧
        ¬ π.IsEtale := by
  have h := isQuasicategoryLeftAdjoint_arrowEndpoint_one_constantArrowFunctor spaces.{0}
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).mp h
  refine ⟨π.exists_leftAdjoint_iff_preservesSmallLimits.mp ⟨_, h⟩, η, hη,
    target_adjunct_pullbacks π.targetTopos.connectivityAmbient.isCartesianFibration η hη,
    target_evaluation_not_conservative, ?_⟩
  intro he
  exact target_evaluation_not_conservative
    ((π.isEtale_iff_preservesSmallLimits.mp he).2 _ η hη).1

end HigherToposTheory.EtaleSmallLimitsExample

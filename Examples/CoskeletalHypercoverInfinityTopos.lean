module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.InfinityTopos
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.DegreeZero
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.NestedAdjunction
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.RetainedDegree
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Induction
import HigherToposTheory.Chapter6.InfinitySubobjects
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter6.InfinityToposCountableLimits
import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
import HigherToposTheory.Chapter6.SliceTopoi
import all HigherToposTheory.Chapter6.SimplicialCoskeleton
import all Examples.InfinityToposCountableLimits
import all Examples.TruncatedMorphisms

/-!
# A moving zero-coskeletal hypercover (HTT 6.5.3.9)

In the presheaf ∞-topos on a point, take the actual zero-coskeleton of the
discrete two-point presheaf. Its matching map in degree zero splits, and the
higher matching maps are equivalences. Not all structure maps can be
equivalences: otherwise the realization would identify degree zero with a
final object.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open HigherToposTheory.CoskeletalHypercoverEffectivity
open InfinityToposCountableLimitsExamples
open scoped Simplicial

namespace CoskeletalHypercoverExamples

noncomputable section

private abbrev X := InfinityToposCountableLimitsExamples.P
private abbrev J := (simplexCategoryNerve.{1}).op
private def eval : X ≅ spaces.{0} := uliftFunctorSelfIso _ ≪≫ presheaves.pointIso
private def two : X _⦋0⦌ := eval.inv.app (op ⦋0⦌) (spaces.ofKan (discreteKan (ULift.{0} Bool)))
private def D : SimplicialObjectIn X := SSet.const two
private abbrev R := point_topos.matchingAdjunction
private def U : SimplicialObjectIn X := (R (0 : ℕ)).cosk D

private theorem degree_zero : SSet.yonedaEquiv (D.degree 0) = two := by
  rw [SimplicialObjectIn.yonedaEquiv_degree]
  rfl

/-- The constant map at `false`, transported to the point presheaf category. -/
private def toTwo (x : X _⦋0⦌) : X.Edge x two := by
  let A := spaces.vertexEquiv (eval.hom.app (op ⦋0⦌) x)
  have : A.obj.KanComplex := A.property
  let f : A.obj ⟶ (discreteKan (ULift.{0} Bool)).obj := SSet.const (ULift.up false)
  refine ((spacesEdge f).map eval.inv).ofEq ?_ rfl
  change eval.inv.app _ (spaces.ofKan (spaces.vertexEquiv _)) = _
  rw [spaces.ofKan_vertexEquiv, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    Iso.hom_inv_id]
  rfl

private theorem not_final_zero : ¬ SimplicialMap.IsHFinal (SSet.yonedaEquiv (U.degree 0)) := by
  intro h
  let e := (R (0 : ℕ)).component D 0
  have : IsIso (HomotopyCategory.homMk e) :=
    CoskeletalHypercoverEffectivity.isIso_homMk_of_edge_eq _ e
      ((R (0 : ℕ)).raisedComponent_edge D 0)
      (isIso_raisedComponent_of_lt_succ _ D (Nat.zero_lt_succ 0))
  have hD := (SimplicialMap.isHFinal_iff_of_homotopyCategoryIso
    (asIso (HomotopyCategory.homMk e))).2 h
  rw [degree_zero] at hD
  apply TruncatedMorphismsExamples.not_isTruncatedObject_neg_one_bool_in_spaces.{0}
  apply (isTruncatedObject_iff_of_categoricalEquivalence
    (categoricalEquivalences.of_isIso eval.inv) _).1
  exact ((isTruncatedObject_neg_two_iff_isHFinal two).2 hD).mono (by decide)

private theorem cover : IsHypercover R U := by
  intro n
  cases n with
  | succ k =>
    exact isEffectiveEpimorphism_matchingMap_cosk_high
      point_topos.admitsCountableLimits R D (Nat.zero_le k)
  | zero =>
    let t := SSet.yonedaEquiv (((R (matchingCutoff 0)).cosk U).degree 0)
    obtain ⟨ht⟩ := (SimplicialMap.isHFinal_of_isFinal
      (matchingTarget_zero_isFinal R U)).isTerminal_homotopyCategory
    let a : X.Edge t (SSet.yonedaEquiv (D.degree 0)) := (toTwo t).ofEq rfl degree_zero.symm
    obtain ⟨s, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
      (HomotopyCategory.homMk a ≫ HomotopyCategory.homMk ((R (0 : ℕ)).component D 0))
    have hid : IsEffectiveEpimorphism (Edge.id t) :=
      isEffectiveEpimorphism_of_isIso _ (by rw [HomotopyCategory.homMk_id]; infer_instance)
    let : FunctorToTypes.Small.{0} (simplexCategoryNerve.{1}).op :=
      small_of_countablySmall SimplicialCoskeleton.countablySmall_simplexCategoryNerve_op
    exact isEffectiveEpimorphism_of_comp (point_topos.hasSmallUniversalColimits_anyUniverse _)
      (exists_isInfinityColimit_of_admitsCountableColimits
        fun hK d ↦ letI := small_of_countablySmall.{0} hK; point_topos.admitsSmallColimits d)
      (f := s) (g := matchingMap R U 0) (h := Edge.id t) (ht.hom_ext _ _) hid

private theorem weaklyContractible : IsWeaklyContractible J := by
  apply (isWeaklyContractible_op_iff _).2
  have h : Limits.IsTerminal (AsSmall.up.obj ⦋0⦌ : AsSmall.{1} SimplexCategory) :=
    Limits.IsTerminal.ofUniqueHom
      (fun y ↦ AsSmall.up.map (SimplexCategory.isTerminalZero.from (AsSmall.down.obj y)))
      (fun _ _ ↦ congrArg AsSmall.up.map (SimplexCategory.isTerminalZero.hom_ext _ _))
  exact isWeaklyContractible_nerve_of_isTerminal h

/-- The augmentation would be an equivalence if all the structure maps were. -/
private theorem moving (V : AugmentedSimplicialObjectIn X) (hV : IsGeometricRealization U V)
    (hFinal : SimplicialMap.IsHFinal (SSet.yonedaEquiv V.augmentationVertex)) :
    ∃ e : J _⦋1⦌, ¬ IsIso (HomotopyCategory.homMk (Edge.mk' (U.app (op ⦋1⦌) e))) := by
  by_contra! h
  have hIso := (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible
    weaklyContractible U h (augmentedSimplicialObjectConeEquiv X V)
      ((augmentedSimplicialObjectConeEquiv_inl V).trans hV.1)).1 hV.2
    (simplicialObjectAugmentationIso.inv.app (op ⦋1⦌) augmentationEdge)
  change IsIso (HomotopyCategory.homMk (Edge.mk'
    ((simplicialObjectAugmentationIso.inv ≫ simplicialObjectAugmentationIso.hom ≫ V).app
      (op ⦋1⦌) augmentationEdge))) at hIso
  rw [Iso.inv_hom_id_assoc] at hIso
  apply not_final_zero
  rw [← hV.1, AugmentedSimplicialObjectIn.forget_degree]
  change SimplicialMap.IsHFinal (SSet.yonedaEquiv (SSet.const (augmentedSimplexVertex 0) ≫ V))
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, ← augmentationEdge_δ_one]
  change SimplicialMap.IsHFinal (SSet.yonedaEquiv (SSet.const augmentedEmptyVertex ≫ V)) at hFinal
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, ← augmentationEdge_δ_zero] at hFinal
  let a := (Edge.mk' augmentationEdge).map V
  have : IsIso (HomotopyCategory.homMk a) :=
    CoskeletalHypercoverEffectivity.isIso_homMk_of_edge_eq
      (Edge.mk' (V.app (op ⦋1⦌) augmentationEdge)) a rfl hIso
  exact (SimplicialMap.isHFinal_iff_of_homotopyCategoryIso
    (asIso (HomotopyCategory.homMk a))).2 hFinal

/-- The zero-coskeleton of the two-point presheaf has a noninvertible
structure map and a geometric realization with final apex. -/
public theorem moving_hypercover :
    let X := PresheafAmbient.presheaves.{0, 1} Δ[0]
    ∃ (hX : IsInfinityTopos.{0, 1} X) (W : SimplicialObjectIn X),
      SemiSimplexCoskeletal.IsCoskeletal 0 ((nerveOpIso (AsSmall.{1} SimplexCategory)).hom ≫ W) ∧
      (letI := hX.quasicategory; IsHypercover hX.matchingAdjunction W) ∧
      (∃ e : (simplexCategoryNerve.{1}).op _⦋1⦌,
        ¬ IsIso (HomotopyCategory.homMk (Edge.mk' (W.app (op ⦋1⦌) e)))) ∧
      ∃ V : AugmentedSimplicialObjectIn X, IsGeometricRealization W V ∧
        SimplicialMap.IsHFinal (SSet.yonedaEquiv V.augmentationVertex) := by
  have hU := matchingAdjunction_cosk_isCoskeletal 0 (R (0 : ℕ)) D
  obtain ⟨V, hV, hF⟩ := exists_finalGeometricRealization point_topos 0 U hU cover
  exact ⟨point_topos, U, hU, cover, moving V hV hF, V, hV, hF⟩

/-- The same zero-coskeleton is a hypercovering in the sense of Definition 6.5.3.2, with a
noninvertible structure map, and HTT Lemma 6.5.3.9 makes it effective. -/
public theorem moving_effectiveHypercovering :
    let X := PresheafAmbient.presheaves.{0, 1} Δ[0]
    ∃ (_ : IsInfinityTopos.{0, 1} X) (W : SimplicialObjectIn X),
      SemiSimplexCoskeletal.IsCoskeletal 0 ((nerveOpIso (AsSmall.{1} SimplexCategory)).hom ≫ W) ∧
      IsHypercovering W ∧
      (∃ e : (simplexCategoryNerve.{1}).op _⦋1⦌,
        ¬ IsIso (HomotopyCategory.homMk (Edge.mk' (W.app (op ⦋1⦌) e)))) ∧
      IsEffectiveHypercovering W := by
  let := point_topos.quasicategory
  have hU := matchingAdjunction_cosk_isCoskeletal 0 (R (0 : ℕ)) D
  have hCover : IsHypercovering U := (isHypercover_iff_isHypercovering _ U).1 cover
  have hEff := point_topos.isEffectiveHypercovering_of_isCoskeletal 0 U hU hCover
  obtain ⟨V, hV, hF⟩ := exists_finalGeometricRealization point_topos 0 U hU cover
  exact ⟨point_topos, U, hU, hCover, moving V hV hF, hEff⟩

end

end CoskeletalHypercoverExamples

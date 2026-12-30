module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Hypercover
public import HigherToposTheory.Chapter6.CechMonomorphism

import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.SimplicialCoskeleton
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Hypercover
import HigherToposTheory.Chapter2.NCategories

/-!
# The degree-zero matching map and its augmentation

The empty cutoff gives a final matching object. The augmentation is chosen
to extend the original degree-zero matching edge while preserving the
underlying simplicial diagram on the nose.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

open PointwiseKanExtension SimplicialCoskeleton

noncomputable section

private theorem isFinal_leftCone_of_isInitial {K X : SSet.{u}} (hK : Limits.IsInitial K)
    (c : simplicialLeftCone K ⟶ X) (hc : IsLimitDiagram c) :
    IsFinal X (SSet.yonedaEquiv (simplicialJoinInl Δ[0] K ≫ c)) := by
  let d := simplicialJoinInr Δ[0] K ≫ c
  let e := simplicialOvercategoryHomEquiv d (Δ[0] : SSet.{u})
  let a := e.symm ⟨c, rfl⟩
  have hd : SSet.yonedaEquiv a = (simplicialOvercategoryVertexEquiv d).symm ⟨c, rfl⟩ := by
    exact (simplicialOvercategoryVertexEquiv_symm_apply d ⟨c, rfl⟩).symm
  have ha : IsFinal (simplicialOvercategory d) (SSet.yonedaEquiv a) := hd.symm ▸ hc
  let : IsIso (simplicialOvercategoryProjection d) := isIso_simplicialOvercategoryProjection_of_isInitial hK d
  have he := ha.map_iso (asIso (simplicialOvercategoryProjection d))
  change IsFinal X ((simplicialOvercategoryProjection d).app (op ⦋0⦌) (SSet.yonedaEquiv a)) at he
  rwa [← SSet.yonedaEquiv_comp, simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply] at he

private theorem isInitial_bottomRightComma (x : (simplexCategoryNerve.{u}).op _⦋0⦌) :
    Nonempty (Limits.IsInitial (rightCommaLink (diagramDegreeAtMost ⊥) x)) := by
  apply nonempty_isInitial_iff_isEmpty.mpr
  refine ⟨fun a ↦ ?_⟩
  let b := (coLinkProjection (inclusion ⊥) (SSet.yonedaEquiv.symm x)).app (op ⦋0⦌) a
  have h := b.property (𝟙 ⦋0⦌)
  unfold diagramDegreeAtMost PointwiseKanExtension.oppositeObjectProperty at h
  change degreeAtMost ⊥ _ at h
  exact (not_le_of_gt (WithBot.bot_lt_coe _)) h

/-- The actual target of the degree-zero matching edge is final. -/
theorem matchingTarget_zero_isFinal {X : SSet.{u}} [X.Quasicategory]
    (R : ∀ k, MatchingAdjunction k X) (U : SimplicialObjectIn X) :
    IsFinal X (SSet.yonedaEquiv (((R (matchingCutoff 0)).cosk U).degree 0)) := by
  let x := simplexDegreeVertex.{u} 0
  let V := (R ⊥).cosk U
  let c := inducedRightCommaCone (diagramDegreeAtMost ⊥) V x
  obtain ⟨hK⟩ := isInitial_bottomRightComma x
  have hc := (R ⊥).right.pointwise (functionSpaceVertexEquiv _ X (inclusion ⊥ ≫ U)) x
  have hy := isFinal_leftCone_of_isInitial hK c hc
  rw [SimplicialObjectIn.yonedaEquiv_degree]
  change IsFinal X (V.app (op ⦋0⦌) x)
  simpa only [c, Category.assoc, coLinkEvaluation_inl_assoc, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply] using hy

/-- An edge from the actual degree zero to a final object extends to an
augmentation of the same underlying simplicial object, with the given
edge recovered as an equality of simplices. -/
theorem exists_augmentation_fixed_at_zero {X : SSet.{u}} (U : SimplicialObjectIn X)
    {t : X _⦋0⦌} (ht : IsFinal X t)
    (f : X.Edge (SSet.yonedaEquiv (U.degree 0)) t) :
    ∃ V : AugmentedSimplicialObjectIn X, V.forget = U ∧
      V.app (op ⦋1⦌) augmentationEdge = f.edge := by
  let K := (simplexCategoryNerve.{u}).op
  let j : (Δ[0] : SSet.{u}) ⟶ K := SSet.const (CechTruncation.degreeVertex 0)
  let σ : (Δ[0] : SSet.{u}) ⟶ X := SSet.const t
  let p := simplicialOvercategoryProjection σ
  let a := SSet.yonedaEquiv.symm (overcategoryVertex f)
  have hp : (monomorphisms SSet.{u}).rlp p := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
  have hLeft : (simplicialJoinInl Δ[0] Δ[0]) ≫ (simplicialJoinStdIso.{u} 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
    rw [simplicialJoinStdIso_inl]
    congr 1
    ext i
    fin_cases i
    rfl
  have hPoint : j ≫ U = SSet.yonedaEquiv.symm (SSet.yonedaEquiv (U.degree 0)) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SimplicialObjectIn.yonedaEquiv_degree, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]
    congr 1
    apply SSet.opObjEquiv.injective
    apply ComposableArrows.ext₀
    exact nerveOpIso_hom_app_obj _ _ 0
  have hEq : (simplicialOvercategoryHomEquiv σ Δ[0] a).val =
      (simplicialJoinStdIso.{u} 0 0).hom ≫ SSet.yonedaEquiv.symm f.edge :=
    (simplicialOvercategoryVertexEquiv_apply_val σ (overcategoryVertex f)).symm.trans
      (simplicialOvercategoryVertexEquiv_overcategoryVertex f)
  have ha : a ≫ p = j ≫ U := by
    rw [simplicialOvercategoryProjection_homEquiv, hEq, ← Category.assoc, hLeft,
      f.δ_one_yonedaEquiv_symm, hPoint, SSet.yonedaEquiv_symm_zero]
  let : Mono j := ⟨fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let sq : CommSq a j p U := ⟨ha⟩
  obtain ⟨l⟩ := ((hp j inferInstance).sq_hasLift sq).exists_lift
  let c := (simplicialOvercategoryHomEquiv σ K l.l).val
  let V := simplicialObjectAugmentationIso.inv ≫ c
  have hC : simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c =
      (simplicialJoinStdIso.{u} 0 0).hom ≫ SSet.yonedaEquiv.symm f.edge := by
    rw [← hEq, ← simplicialOvercategoryHomEquiv_naturality, l.fac_left]
  have hV : simplicialObjectAugmentationIso.hom ≫ V = c := by simp [V]
  refine ⟨V, ?_, ?_⟩
  · rw [AugmentedSimplicialObjectIn.forget_eq, ← simplicialObjectAugmentationIso_inl,
      Category.assoc, hV, ← simplicialOvercategoryProjection_homEquiv]
    exact l.fac_right
  · have hEdge : augmentationEdgeMap ≫ V = SSet.yonedaEquiv.symm f.edge := by
      rw [← CechTruncation.joinEdge_degreeVertex_zero_augmentation, Category.assoc, Category.assoc, hV]
      change (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c = _
      rw [hC, Iso.inv_hom_id_assoc]
    rw [augmentationEdgeMap_comp] at hEdge
    exact SSet.yonedaEquiv.symm.injective hEdge

end

end HigherToposTheory.CoskeletalHypercoverEffectivity

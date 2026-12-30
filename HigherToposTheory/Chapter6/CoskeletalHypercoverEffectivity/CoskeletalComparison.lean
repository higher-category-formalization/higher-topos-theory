module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.DegreeZeroComparison
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Retraction

import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.DegreeZeroComparison
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.SemiRestriction
import all HigherToposTheory.Chapter6.SimplicialCoskeleton
import all HigherToposTheory.Chapter6.SemiSimplexCoskeletal
import all HigherToposTheory.Chapter6.OrdinarySimplicialObjects

/-!
# The ordinary and simplicial-nerve coskeletality predicates

Both tests use the original comma cone. The comparison changes the
presentation of the ambient simplex nerve and its full degree bound.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

open SemiSimplexCoskeletal PointwiseKanExtension SimplicialCoskeleton

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem rightKan_precomp_iso_iff {A B X : SSet.{u}} [X.Quasicategory]
    (e : A ≅ B) (P : ObjectProperty B.HomotopyCategory) (F : B ⟶ X) :
    IsPointwiseRightKan (P.inverseImage (mapHomotopyCategory e.hom)) (e.hom ≫ F) ↔
      IsPointwiseRightKan P F := by
  let : X.op.Quasicategory := quasicategory_op
  rw [rightKan_iff_leftKan_op, rightKan_iff_leftKan_op, CategoryTheory.Functor.map_comp]
  have hP : oppositeObjectProperty (P.inverseImage (mapHomotopyCategory e.hom)) =
      (oppositeObjectProperty P).inverseImage (mapHomotopyCategory (SSet.opFunctor.map e.hom)) := by
    funext z
    obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    change P ((mapHomotopyCategory e.hom).obj (HomotopyCategory.mk (SSet.opObjEquiv z))) =
      oppositeObjectProperty P ((mapHomotopyCategory (SSet.opFunctor.map e.hom)).obj
        (HomotopyCategory.mk z))
    rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk]
    change P (HomotopyCategory.mk (e.hom.app (op ⦋0⦌) (SSet.opObjEquiv z))) =
      P (HomotopyCategory.mk (SSet.opObjEquiv (SSet.opObjEquiv.symm
        (e.hom.app (op ⦋0⦌) (SSet.opObjEquiv z)))))
    rw [Equiv.apply_symm_apply]
  rw [hP]
  exact leftKan_precomp_iso_iff (SSet.opFunctor.mapIso e) _ _

private abbrev literalBound (n : ℕ) : ObjectProperty SimplexIndex.{u}.HomotopyCategory :=
  fun a ↦ (AsSmall.down.obj ((HomotopyCategory.objEquiv a).obj 0).unop).len ≤ n

private abbrev prefixFunctor (n : ℕ) := (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion n)).op

private instance (n : ℕ) : (prefixFunctor.{u} n).Full := by
  let : (AsSmall.down : AsSmall.{u} (SimplexCategory.Truncated n) ⥤ _).IsEquivalence :=
    (AsSmall.equiv (C := SimplexCategory.Truncated n)).isEquivalence_inverse
  let : (AsSmall.up : SimplexCategory ⥤ AsSmall.{u} SimplexCategory).IsEquivalence :=
    (AsSmall.equiv (C := SimplexCategory)).isEquivalence_functor
  let : (SimplexCategory.Truncated.inclusion n).Full := inferInstanceAs (ObjectProperty.ι _).Full
  dsimp only [prefixFunctor, raisedFunctor]
  infer_instance

private instance (n : ℕ) : (prefixFunctor.{u} n).Faithful := by
  let : (AsSmall.down : AsSmall.{u} (SimplexCategory.Truncated n) ⥤ _).IsEquivalence :=
    (AsSmall.equiv (C := SimplexCategory.Truncated n)).isEquivalence_inverse
  let : (AsSmall.up : SimplexCategory ⥤ AsSmall.{u} SimplexCategory).IsEquivalence :=
    (AsSmall.equiv (C := SimplexCategory)).isEquivalence_functor
  let : (SimplexCategory.Truncated.inclusion n).Faithful := inferInstanceAs (ObjectProperty.ι _).Faithful
  dsimp only [prefixFunctor, raisedFunctor]
  infer_instance

private theorem prefixRange_simplex (n : ℕ) :
    Subcomplex.range (nerveMap (prefixFunctor.{u} n)) = fullSubcategory _ (literalBound n) := by
  apply le_antisymm
  · apply range_le_fullSubcategory_of_vertices
    intro x
    exact (AsSmall.down.obj (x.obj 0).unop).property
  · rintro ⟨⟨k⟩⟩ x hx
    have h (j : Fin (k + 1)) : ∃ a, (prefixFunctor.{u} n).obj a = x.obj j :=
      ⟨op ⟨⟨AsSmall.down.obj (x.obj j).unop, hx (SimplexCategory.const ⦋0⦌ ⦋k⦌ j)⟩⟩, rfl⟩
    exact lift_chain (prefixFunctor n) x h

private def prefixIso_simplex (n : ℕ) :
    nerve (AsSmall.{u} (SimplexCategory.Truncated n))ᵒᵖ ≅
      (fullSubcategory SimplexIndex.{u} (literalBound n) : SSet.{u}) := by
  let F := prefixFunctor.{u} n
  let : Mono (nerveMap F) := nerveMap_mono_of_injective F (by
    intro a b h
    apply Opposite.unop_injective
    apply ULift.ext
    apply ObjectProperty.FullSubcategory.ext
    exact congrArg (fun t ↦ (AsSmall.down.obj t.unop : SimplexCategory)) h)
  exact asIso (Subcomplex.toRange (nerveMap F)) ≪≫ Subcomplex.eqToIso (prefixRange_simplex n)

private theorem prefixIso_simplex_ι (n : ℕ) :
    (prefixIso_simplex n).hom ≫ (fullSubcategory SimplexIndex.{u} (literalBound n)).ι =
      nerveMap (prefixFunctor n) := by
  simp only [prefixIso_simplex, Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom,
    Subcomplex.homOfLE_ι]
  exact Subcomplex.toRange_ι _

private theorem isCoskeletal_iff_pointwise_literal {X : SSet.{u}} {n : ℕ} (U : SimplexIndex.{u} ⟶ X) :
    IsCoskeletal n U ↔ IsPointwiseRightKan (literalBound n) U := by
  change IsRightKanFrom (SimplexCategory.Truncated.inclusion n) U ↔ _
  unfold IsRightKanFrom IsPointwiseRightKan
  have h (b : SimplexCategory) :
      IsLimitDiagram (simplicialRightCommaCone (SimplexCategory.Truncated.inclusion n) b ≫ U) ↔
      IsLimitDiagram (inducedRightCommaCone (literalBound n) U (nerveVertex (op ⟨b⟩))) := by
    let F := prefixFunctor.{u} n
    let i := (fullSubcategory _ (literalBound n)).ι
    let σ : (Δ[0] : SSet.{u}) ⟶ SimplexIndex.{u} := SSet.const (nerveVertex (op ⟨b⟩))
    let p := simplicialUndercategoryProjection σ
    let e := exchangedPullbackIso (nerveMap F) i p (prefixIso_simplex n) (prefixIso_simplex_ι n)
    have he : e.hom ≫ pullback.fst p i = pullback.snd (nerveMap F) p := by
      unfold e exchangedPullbackIso
      rw [pullback.lift_fst]
    unfold inducedRightCommaCone rightCommaLink
    rw [show SSet.yonedaEquiv.symm (nerveVertex (op ⟨b⟩) : SimplexIndex.{u} _⦋0⦌) = σ from
      SSet.yonedaEquiv_symm_zero _]
    have hh : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ coLinkEvaluation i σ =
        simplicialRightCommaCone (SimplexCategory.Truncated.inclusion n) b := by
      rw [coLinkEvaluation, ← simplicialUndercategoryHomEquiv_naturality, he, simplicialRightCommaCone]
      rfl
    have hIso := isLimitDiagram_precomp_iso_iff e (coLinkEvaluation i σ ≫ U)
    rw [← Category.assoc, hh] at hIso
    exact hIso
  refine ⟨fun H x ↦ ?_, fun H b ↦ (h b).2 (H _)⟩
  obtain ⟨⟨⟨b⟩⟩, rfl⟩ := nerveVertex_surjective x
  exact (h b).1 (H b)

private theorem diagramBound_on_literal (n : ℕ) :
    (diagramDegreeAtMost (n : ℕ)).inverseImage
        (mapHomotopyCategory (nerveOpIso (AsSmall.{u} SimplexCategory)).hom) = literalBound n := by
  funext a
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective a
  apply propext
  change diagramDegreeAtMost (n : ℕ)
    ((mapHomotopyCategory (nerveOpIso (AsSmall.{u} SimplexCategory)).hom).obj
      (HomotopyCategory.mk x)) ↔ _
  rw [mapHomotopyCategory_obj_mk]
  change (((AsSmall.down.obj (nerveEquiv
      (SSet.opObjEquiv ((nerveOpIso _).hom.app (op ⦋0⦌) x)))).len : WithBot ℕ) ≤ (n : ℕ)) ↔
      (AsSmall.down.obj (x.obj 0).unop).len ≤ n
  have h : (nerveEquiv (SSet.opObjEquiv ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app
      (op ⦋0⦌) x))) = (x.obj 0).unop := nerveOpIso_hom_app_obj _ _ _
  rw [h]
  exact WithBot.coe_le_coe

/-- The Book's coskeletal predicate on the literal opposite nerve is
equivalent to the pointwise condition used by the actual coskeleton. -/
theorem isCoskeletal_iff_pointwiseRightKan {X : SSet.{u}} (n : ℕ) (U : SimplicialObjectIn X)
    [X.Quasicategory] :
    IsCoskeletal n ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫ U) ↔
      IsPointwiseRightKan (diagramDegreeAtMost (n : ℕ)) U := by
  rw [isCoskeletal_iff_pointwise_literal, ← diagramBound_on_literal]
  exact rightKan_precomp_iso_iff (nerveOpIso _) _ _

/-- The actual right extension is coskeletal in its original degree. -/
theorem matchingAdjunction_cosk_isCoskeletal {X : SSet.{u}} [X.Quasicategory]
    (n : ℕ) (R : MatchingAdjunction (n : ℕ) X) (U : SimplicialObjectIn X) :
    IsCoskeletal n ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫ R.cosk U) := by
  apply (isCoskeletal_iff_pointwiseRightKan _ _).2
  exact R.right.pointwise (functionSpaceVertexEquiv _ X (inclusion _ ≫ U))

end

end HigherToposTheory.CoskeletalHypercoverEffectivity

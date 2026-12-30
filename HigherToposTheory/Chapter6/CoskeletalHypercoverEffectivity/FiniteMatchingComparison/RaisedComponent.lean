module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Induction
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.EffectiveSteps
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.LowerDegree
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.UnitNormalization
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Induction
import all HigherToposTheory.Chapter4.LimitConeMorphisms
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.UnitIdentification
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# The original unit is an effective epimorphism in every degree

HTT 6.5.3.9: if `U•` is an `(n + 1)`-coskeletal hypercovering and `f• : U• → cosk_n U•` is
the adjunction map, then each `fₘ` is an effective epimorphism.

The actual unit of the truncation adjunction is rectified to an edge `t` which is the
identity on the `n`-truncation, with class `[η] ≫ v` for an automorphism `v`
(`exists_unitRepresentative_fixed_on_truncation`). Its cylinder satisfies the hypotheses
of `isEffectiveEpimorphism_cylinderEdgeAt`, whose unit at `[n + 1]` is the matching map of
the hypercover. Composing with `v` does not change effectiveness
(`effectiveEpimorphism_iff_of_unitNormalization`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.CoskeletalHypercoverEffectivity
open HigherToposTheory.SimplicialCoskeleton HigherToposTheory.SemiSimplexCoskeletal
open scoped Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "I" => (Δ[1] : SSet)

/-- The literal `n`-truncation of the simplex index lands, after the comparison with the
original opposite simplex nerve, in the actual truncated index. -/
theorem range_literalTruncation_le (n : ℕ) :
    Subcomplex.range (nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion n)).op ≫
      (nerveOpIso (AsSmall.{u} SimplexCategory)).hom) ≤
      fullSubcategory _ (diagramDegreeAtMost.{u} (n : ℕ)) := by
  apply range_le_fullSubcategory_of_vertices
  intro x
  have h : (nerveEquiv (SSet.opObjEquiv ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app
      (op ⦋0⦌) ((nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion n)).op).app
        (op ⦋0⦌) x)))) =
      (((nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion n)).op).app
        (op ⦋0⦌) x).obj 0).unop := nerveOpIso_hom_app_obj _ _ _
  change (((AsSmall.down.obj (nerveEquiv (SSet.opObjEquiv ((nerveOpIso _).hom.app (op ⦋0⦌)
    ((nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion n)).op).app
        (op ⦋0⦌) x))))).len : WithBot ℕ) ≤ (n : ℕ))
  rw [h]
  exact WithBot.coe_le_coe.mpr (AsSmall.down.obj (x.obj 0).unop).property

/-- On the literal truncation, a simplicial object and its actual right extension from the
truncation agree. -/
theorem literalTruncation_comp_diagram {X : SSet.{u}} {n : ℕ} (R : RightExtension (n : ℕ) X)
    (U : SimplicialObjectIn X) :
    nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion n)).op ≫
      (nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫ R.diagram (inclusion (n : ℕ) ≫ U) =
    nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion n)).op ≫
      (nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫ U := by
  have hj := Subcomplex.lift_ι _ (range_literalTruncation_le.{u} n)
  rw [← Category.assoc, ← hj, Category.assoc, RightExtension.inclusion_diagram, ← Category.assoc,
    hj, Category.assoc]

/-- The evaluated original unit and the rectified unit representative give the same
effective-epimorphism test in every degree. -/
theorem isEffectiveEpimorphism_map_evalAtVertex_iff {J X : SSet.{u}} [X.Quasicategory]
    {U V V' : ((ihom J).obj X) _⦋0⦌}
    (f : ((ihom J).obj X).Edge U V) (g : ((ihom J).obj X).Edge U V')
    (v : HomotopyCategory.mk V ⟶ HomotopyCategory.mk V') [IsIso v]
    (h : HomotopyCategory.homMk g = HomotopyCategory.homMk f ≫ v) (x : J _⦋0⦌) :
    IsEffectiveEpimorphism (f.map (evalAtVertex x X)) ↔
      IsEffectiveEpimorphism (g.map (evalAtVertex x X)) := by
  let F := mapHomotopyCategory (evalAtVertex x X)
  obtain ⟨w, hw⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (F.map v)
  apply effectiveEpimorphism_iff_of_unitNormalization w
  · rw [hw]
    change F.map (HomotopyCategory.homMk f) ≫ F.map v = F.map (HomotopyCategory.homMk g)
    rw [h, F.map_comp]
  · rw [hw]
    infer_instance

end

end HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

open FiniteMatchingComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "I" => (Δ[1] : SSet)

/-- **HTT 6.5.3.9, applied to the original coskeleton unit.** If `U` is `(n + 1)`-coskeletal
and a hypercover, then the evaluated original unit `U ⟶ cosk_n U` is an effective
epimorphism in every degree. -/
theorem isEffectiveEpimorphism_raisedComponent {X : SSet.{u}} [X.Quasicategory]
    (hUniv : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op X)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ X, ∃ c, IsInfinityColimit d c)
    (hCech : ∀ {a b : X _⦋0⦌} (e : SSet.Edge a b),
      ∃ W : AugmentedSimplicialObjectIn X, IsCechNerveOf W e)
    (hPush : ∀ d : (Λ[2, 0] : SSet.{u}) ⟶ X.op,
      ∃ q : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ X.op,
        simplicialRightConeDiagram.app _ ≫ q = d ∧ IsColimitDiagram q)
    (R : ∀ k, MatchingAdjunction k X) (n : ℕ) (U : SimplicialObjectIn X)
    (hU : IsPointwiseRightKan (diagramDegreeAtMost ((n + 1 : ℕ) : WithBot ℕ)) U)
    (hCover : IsHypercover R U) (m : ℕ) :
    IsEffectiveEpimorphism ((R (n : ℕ)).raisedComponent U m) := by
  let Rn := R (n : ℕ)
  let e : SimplexIndex.{u} ⟶ (simplexCategoryNerve.{u}).op :=
    (nerveOpIso (AsSmall.{u} SimplexCategory)).hom
  let i := nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion n)).op
  let U₀ := functionSpaceVertexEquiv _ X U
  obtain ⟨hUV, t, v, hv, ht, hClass⟩ := exists_unitRepresentative_fixed_on_truncation
    (inclusion (n : ℕ)) Rn.right.restriction_eq Rn.unit Rn.isUnit U₀
  have hV₀ : (restriction (n : ℕ) X ≫ Rn.right.extension).app (op ⦋0⦌) U₀ =
      functionSpaceVertexEquiv _ X (Rn.cosk U) := by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
      functionSpaceVertexEquiv_pre, MatchingAdjunction.cosk, RightExtension.diagram,
      Equiv.apply_symm_apply]
  let t' : ((ihom _).obj X).Edge U₀ (functionSpaceVertexEquiv _ X (Rn.cosk U)) := t.ofEq rfl hV₀
  let T : SimplexIndex.{u} ⊗ I ⟶ X := (e ▷ I) ≫ uncurry (SSet.yonedaEquiv.symm t.edge)
  have hEnd : SSet.ι₀ ≫ uncurry (SSet.yonedaEquiv.symm t.edge) = U ∧
      SSet.ι₁ ≫ uncurry (SSet.yonedaEquiv.symm t.edge) = Rn.cosk U :=
    cylinder_uncurry_edge_endpoints t'
  have hT₀ : coneEndMap SimplexIndex.{u} 0 ≫ T = e ≫ U := by
    change SSet.ι₀ ≫ (e ▷ I) ≫ _ = _
    rw [SSet.ι₀_comp_assoc, hEnd.1]
  have hT₁ : coneEndMap SimplexIndex.{u} 1 ≫ T = e ≫ Rn.cosk U := by
    change SSet.ι₁ ≫ (e ▷ I) ≫ _ = _
    rw [SSet.ι₁_comp_assoc, hEnd.2]
  have hT : (i ▷ I) ≫ T = fst _ I ≫ i ≫ e ≫ U := by
    have hj := Subcomplex.lift_ι _ (range_literalTruncation_le.{u} n)
    have hfix := uncurry_of_edge_fixed_on_restriction (inclusion (n : ℕ)) U t
      (congrArg SSet.Edge.edge ht)
    change (i ▷ I) ≫ (e ▷ I) ≫ _ = _
    rw [← Category.assoc, ← comp_whiskerRight, ← hj, comp_whiskerRight, Category.assoc, hfix,
      whiskerRight_fst_assoc, ← Category.assoc (Subcomplex.lift _ _), hj, Category.assoc]
  have hU' : IsCoskeletal (n + 1) (e ≫ U) := (isCoskeletal_iff_pointwiseRightKan (n + 1) U).2 hU
  have hV' : IsCoskeletal n (e ≫ Rn.cosk U) := matchingAdjunction_cosk_isCoskeletal n Rn U
  have hLower : ∀ l, sliceDiagram n l (e ≫ U) = sliceDiagram n l (e ≫ Rn.cosk U) :=
    sliceDiagram_eq_of_truncatedRestriction (literalTruncation_comp_diagram Rn.right U).symm
  have ha (d : ℕ) : e.app (op ⦋0⦌)
      (nerveVertex (op (AsSmall.up.obj ⦋d⦌) : (AsSmall.{u} SimplexCategory)ᵒᵖ)) =
      simplexDegreeVertex d := by
    apply SSet.opObjEquiv.injective
    apply ComposableArrows.ext₀
    exact nerveOpIso_hom_app_obj _ _ 0
  have hCyl (d : ℕ) :
      cylinderEdgeAt T n d = (t.map (evalAtVertex (simplexDegreeVertex d) X)).edge := by
    rw [cylinderEdgeAt, sliceApexVertex_eq_const, SSet.comp_const]
    change SSet.yonedaEquiv (lift (SSet.const _) (𝟙 I) ≫ (e ▷ I) ≫ _) = _
    rw [lift_whiskerRight_assoc, SSet.const_comp, ha, ← comp_evalAtVertex, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    rfl
  have hComp (d : ℕ) :
      ((Rn.unit.component U₀).map (evalAtVertex (simplexDegreeVertex d) X)).edge =
        (Rn.raisedComponent U d).edge := by
    rw [MatchingAdjunction.raisedComponent_edge]
    change _ = (diagramEvaluation (SSet.const (simplexDegreeVertex d)) X).app (op ⦋1⦌)
      (Rn.unit.component U₀).edge
    rw [diagramEvaluation_const_eq_evalAtVertex]
    rfl
  have hKey (d : ℕ) := isEffectiveEpimorphism_map_evalAtVertex_iff (Rn.unit.component U₀) t v
    hClass (simplexDegreeVertex d)
  have hUnit {a b : X _⦋0⦌} (f : SSet.Edge a b) (hf : f.edge = cylinderEdgeAt T n (n + 1)) :
      IsEffectiveEpimorphism f := by
    have h₁ : IsEffectiveEpimorphism (Rn.raisedComponent U (n + 1)) :=
      isEffectiveEpimorphism_of_edge_eq (MatchingAdjunction.raisedComponent_edge _ _ _).symm
        (hCover (n + 1))
    exact isEffectiveEpimorphism_of_edge_eq ((hCyl (n + 1)).symm.trans hf.symm)
      ((hKey _).1 (isEffectiveEpimorphism_of_edge_eq (hComp _).symm h₁))
  exact isEffectiveEpimorphism_of_edge_eq (hComp m) ((hKey m).2
    (isEffectiveEpimorphism_cylinderEdgeAt hUniv hColim hCech hPush hU' hV' hLower T hT hT₀ hT₁
      hUnit m _ (hCyl m).symm))

end

end HigherToposTheory.CoskeletalHypercoverEffectivity

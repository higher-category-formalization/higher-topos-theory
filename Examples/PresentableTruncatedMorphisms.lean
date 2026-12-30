module

import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.PresentableTruncatedMorphisms
import HigherToposTheory.Chapter7.SkyscraperSheaves
import all Examples.TruncatedMorphisms

/-!
# Strongly reflective subcategories of truncated morphisms (HTT Lemma 6.5.2.6)

Concrete moving witnesses for **HTT Lemma 6.5.2.6** (`PresentableTruncatedMorphisms`):

1. **Non-topos presentable ∞-category `Δ[1] ≅ ulift (nerve (ULift (Fin 2)))`**:
   the 2-element complete lattice `{0 < 1}` is a presentable ∞-category (HTT Remark 5.5.2.5)
   which is not an ∞-topos (its mapping spaces are `(-1)`-truncated, and `1 ⊔ 1 = 1` is not a
   disjoint coproduct). For every `n : ℤ`, `truncatedMorphismProperty n Δ[1]` is a strongly
   reflective subcategory of `Fun(Δ¹, Δ[1])`, an accessible localization, admits an accessible
   reflector endofunctor, and consists of the `S`-local objects for a small set `S`. In
   `Fun(Δ¹, Δ[1])`, `id₁` lies in `C(-2)`, while `0 → 1` lies in `C(-1)` and not in `C(-2)`.
2. **The ∞-category of spaces `𝒮 = spaces.{0}`**:
   for every `n : ℤ`, `truncatedMorphismProperty n spaces.{0}` (and equivalently
   `rightClassArrowObjects (truncatedEdges spaces.{0} n)`) is a strongly reflective subcategory of
   `Fun(Δ¹, 𝒮)`, an accessible localization, and `S`-local for a small set `S`. In `Fun(Δ¹, 𝒮)`,
   `𝟙 Δ[0]` is `(-2)`-truncated, whereas `{0, 1} → Δ[0]` is `0`-truncated and not `(-1)`-truncated.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open HigherToposTheory.LiteralPresentableSections
open HigherToposTheory.PresentableSectionLocalization (IsStronglyReflectiveSubcategory)
open scoped Simplicial

namespace HigherToposTheory.Examples.PresentableTruncatedMorphisms

noncomputable section

private theorem isTruncatedMorphism_of_edge_eq {X : SSet.{1}} [X.Quasicategory] {n : ℤ}
    {a b a' b' : X _⦋0⦌} (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge) :
    IsTruncatedMorphism n e ↔ IsTruncatedMorphism n e' := by
  have ha : a = a' := e.src_eq.symm.trans ((congrArg (X.δ 1) h).trans e'.src_eq)
  have hb : b = b' := e.tgt_eq.symm.trans ((congrArg (X.δ 0) h).trans e'.tgt_eq)
  subst ha; subst hb
  have he : e = e' := SSet.Edge.ext h
  rw [he]

private theorem arrowVertexEdge_of_arrowVertex {X : SSet.{1}} (f : (Δ[1] : SSet.{1}) ⟶ X) :
    (arrowVertexEdge (SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{1}) (Δ[0] : SSet.{1}) ≫ f)))).edge =
      SSet.yonedaEquiv f := by
  change SSet.yonedaEquiv _ = SSet.yonedaEquiv f
  rw [Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-! ### 1. Presentable non-topos witness `Δ[1] ≅ ulift (nerve (ULift (Fin 2)))` -/

private abbrev v0 : (Δ[1] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev v1 : (Δ[1] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

/-- The walking arrow `Δ[1] ≅ ulift (nerve (ULift (Fin 2)))` is a presentable ∞-category. -/
theorem isPresentableQuasicategory_stdSimplex_one :
    IsPresentableQuasicategory.{0, 1} (Δ[1] : SSet.{1}) := by
  have : ((SSet.uliftFunctor.{1, 0}).obj (nerve (ULift.{0} (Fin 2)))).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  have hNerve : IsPresentableQuasicategory.{0, 1}
      ((SSet.uliftFunctor.{1, 0}).obj (nerve (ULift.{0} (Fin 2)))) :=
    isPresentableQuasicategory_ulift_nerve_iff_isLUB.2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩
  exact (isPresentableQuasicategory_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso (stdSimplexIsoULiftNerve.{0} 1).hom)).2 hNerve

/-- **HTT Lemma 6.5.2.6 for `Δ[1]`**: for every `n : ℤ`, the `n`-truncated morphisms of `Δ[1]`
form a strongly reflective subcategory of `Fun(Δ¹, Δ[1])`. -/
theorem isStronglyReflectiveSubcategory_stdSimplex_one_truncatedMorphisms (n : ℤ) :
    IsStronglyReflectiveSubcategory.{0, 1} (truncatedMorphismProperty n (Δ[1] : SSet.{1})) :=
  isPresentableQuasicategory_stdSimplex_one.isStronglyReflectiveSubcategory_truncatedMorphismProperty n

/-- Accessible localization and small-set locality forms on `Fun(Δ¹, Δ[1])`. -/
theorem isAccessibleLocalization_stdSimplex_one_truncatedMorphisms (n : ℤ) :
    IsAccessibleLocalization.{0} (truncatedMorphismProperty n (Δ[1] : SSet.{1})) ∧
      ∃ S : Set ((Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj (Δ[1] : SSet.{1})),
        Small.{0} S ∧
        ∀ v, truncatedMorphismProperty n (Δ[1] : SSet.{1}) (SSet.HomotopyCategory.mk v) ↔
          LocalEquivalences.IsLocal S v :=
  ⟨isPresentableQuasicategory_stdSimplex_one.isAccessibleLocalization_truncatedMorphismProperty n,
    isPresentableQuasicategory_stdSimplex_one.exists_small_isLocal_truncatedMorphismProperty n⟩

/-- Strict moving separation in `Fun(Δ¹, Δ[1])`: `id_v1` is `(-2)`-truncated, whereas the
non-identity arrow `0 → 1` is `(-1)`-truncated and not `(-2)`-truncated, so `C(-2) ⊊ C(-1)`. -/
theorem stdSimplex_one_truncatedMorphisms_separation :
    let vId : ((ihom (Δ[1] : SSet.{1})).obj (Δ[1] : SSet.{1})) _⦋0⦌ :=
      constArrowVertex v1
    let v01 : ((ihom (Δ[1] : SSet.{1})).obj (Δ[1] : SSet.{1})) _⦋0⦌ :=
      SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{1}) (Δ[0] : SSet.{1}) ≫ 𝟙 (Δ[1] : SSet.{1})))
    truncatedMorphismProperty (-2) (Δ[1] : SSet.{1}) (SSet.HomotopyCategory.mk vId) ∧
      truncatedMorphismProperty (-1) (Δ[1] : SSet.{1}) (SSet.HomotopyCategory.mk v01) ∧
      ¬ truncatedMorphismProperty (-2) (Δ[1] : SSet.{1}) (SSet.HomotopyCategory.mk v01) := by
  let e01 : Edge v0 v1 := Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{1})))
    (by
      apply stdSimplex.obj₀Equiv.injective
      exact (stdSimplex.obj₀Equiv.{1}.apply_symm_apply (0 : Fin 2)).trans
        (stdSimplex.obj₀Equiv.{1}.apply_symm_apply (0 : Fin 2)).symm)
    (by
      apply stdSimplex.obj₀Equiv.injective
      exact (stdSimplex.obj₀Equiv.{1}.apply_symm_apply (1 : Fin 2)).trans
        (stdSimplex.obj₀Equiv.{1}.apply_symm_apply (1 : Fin 2)).symm)
  refine ⟨isTruncatedMorphism_neg_two_constArrowVertex v1, ?_, ?_⟩
  · refine (isTruncatedMorphism_of_edge_eq _ e01 (arrowVertexEdge_of_arrowVertex _)).2 ?_
    exact TruncatedMorphismsExamples.e01_isMonomorphism_witnesses.1
  · intro h
    have hM : IsTruncatedMorphism (-2) e01 :=
      (isTruncatedMorphism_of_edge_eq _ e01 (arrowVertexEdge_of_arrowVertex _)).1 h
    exact TruncatedMorphismsExamples.not_isTruncatedMorphism_neg_two_e01 hM

/-! ### 2. The ∞-category of spaces `𝒮 = spaces.{0}` -/

/-- **HTT Lemma 6.5.2.6 for spaces**: for every `n : ℤ`, the `n`-truncated morphisms of `spaces`
form a strongly reflective subcategory of `Fun(Δ¹, 𝒮)` (equivalently for
`rightClassArrowObjects (truncatedEdges spaces.{0} n)`). -/
theorem isStronglyReflectiveSubcategory_spaces_truncatedMorphisms (n : ℤ) :
    IsStronglyReflectiveSubcategory.{0, 1} (truncatedMorphismProperty n spaces.{0}) ∧
      IsStronglyReflectiveSubcategory.{0, 1}
        (rightClassArrowObjects (truncatedEdges spaces.{0} n)) :=
  ⟨isPresentableQuasicategory_spaces.isStronglyReflectiveSubcategory_truncatedMorphismProperty n,
    isPresentableQuasicategory_spaces.isStronglyReflectiveSubcategory_rightClassArrowObjects_truncatedEdges n⟩

/-- Accessible reflector endofunctor for `n`-truncated maps of spaces. -/
theorem exists_accessibleTruncatedArrowReflector_spaces (n : ℤ) :
    ∃ L : (ihom (Δ[1] : SSet.{1})).obj spaces.{0} ⟶
        (fullSubcategory _ (truncatedMorphismProperty n spaces.{0}) : SSet.{1}),
      IsQuasicategoryLeftAdjoint L (fullSubcategory _ _).ι ∧
        ∃ κ : Cardinal.{0},
          IsSmallKappaContinuous.{1, 0, 0} (L ≫ (fullSubcategory _ _).ι) κ ∧
          IsKappaContinuousOfSize (L ≫ (fullSubcategory _ _).ι) κ ∧
          AccessibleFunctorsDefinition.IsAccessibleFunctor.{0} (L ≫ (fullSubcategory _ _).ι) :=
  isPresentableQuasicategory_spaces.exists_accessibleTruncatedArrowReflector n

/-- Concrete separation in `Fun(Δ¹, 𝒮)`: `𝟙 Δ[0]` is `(-2)`-truncated, whereas `{0, 1} → Δ[0]`
is `0`-truncated and not `(-1)`-truncated. -/
theorem spaces_truncatedMorphisms_separation :
    let : (Δ[0] : SSet.{0}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
    let pBool : (discreteKan (ULift.{0} Bool)).obj ⟶ (Δ[0] : SSet.{0}) :=
      SSet.const (stdSimplex.obj₀Equiv.symm 0)
    let vId : ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}) _⦋0⦌ :=
      SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{1}) (Δ[0] : SSet.{1}) ≫
        SSet.yonedaEquiv.symm (spacesEdge (𝟙 (Δ[0] : SSet.{0}))).edge))
    let vBool : ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}) _⦋0⦌ :=
      SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{1}) (Δ[0] : SSet.{1}) ≫
        SSet.yonedaEquiv.symm (spacesEdge pBool).edge))
    truncatedMorphismProperty (-2) spaces.{0} (SSet.HomotopyCategory.mk vId) ∧
      truncatedMorphismProperty 0 spaces.{0} (SSet.HomotopyCategory.mk vBool) ∧
      ¬ truncatedMorphismProperty (-1) spaces.{0} (SSet.HomotopyCategory.mk vBool) := by
  let : (Δ[0] : SSet.{0}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  let pBool : (discreteKan (ULift.{0} Bool)).obj ⟶ (Δ[0] : SSet.{0}) :=
    SSet.const (stdSimplex.obj₀Equiv.symm 0)
  refine ⟨?_, ?_, ?_⟩
  · refine (isTruncatedMorphism_of_edge_eq _ (spacesEdge (𝟙 (Δ[0] : SSet.{0}))) ?_).2
      TruncatedMorphismsExamples.isTruncatedMorphism_neg_two_spacesEdge_id_point.2
    exact (arrowVertexEdge_of_arrowVertex _).trans (Equiv.apply_symm_apply _ _)
  · refine (isTruncatedMorphism_of_edge_eq _ (spacesEdge pBool) ?_).2 ?_
    · exact (arrowVertexEdge_of_arrowVertex _).trans (Equiv.apply_symm_apply _ _)
    · exact (isTruncatedObject_source_iff_isTruncatedMorphism
        (TruncatedMorphismsExamples.isTruncatedObject_neg_two_point_in_spaces.mono (by norm_num))
          _).1 (isTruncatedObject_ofKan_discreteKan (ULift.{0} Bool))
  · intro h
    have hM : IsTruncatedMorphism (-1) (spacesEdge pBool) :=
      (isTruncatedMorphism_of_edge_eq _ _
        ((arrowVertexEdge_of_arrowVertex _).trans (Equiv.apply_symm_apply _ _))).1 h
    exact TruncatedMorphismsExamples.not_isTruncatedMorphism_neg_one_bool_to_point.2 hM

end

end HigherToposTheory.Examples.PresentableTruncatedMorphisms

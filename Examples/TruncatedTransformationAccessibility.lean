module

import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.AccessibleDiagramCategories
import HigherToposTheory.Chapter6.TruncatedTransformationAccessibility
import HigherToposTheory.Chapter7.SkyscraperSheaves
import all Examples.TruncatedMorphisms

/-!
# Accessible subcategories of objects where a natural transformation is `n`-truncated

Concrete moving witnesses for HTT Lemma 6.5.2.5 (`TruncatedTransformationAccessibility`):

1. **A moving natural transformation on the presentable ∞-category `Δ[1]`**: let
   `F = 𝟙 Δ[1]` and `G = const v1` on `Δ[1] ≅ ulift (nerve (ULift (Fin 2)))`, connected by the
   natural transformation `α : F → G` sending `(a, b) ↦ a ⊔ b`. By HTT Lemma 6.5.2.5, for every
   `n : ℤ` the full subcategory `C(n)` of vertices `c` where `α(c)` is `n`-truncated is an
   accessible subcategory of `Δ[1]`. At `v1`, `α(v1) = id_v1` is `(-2)`-truncated; at `v0`,
   `α(v0) = e01` is `(-1)`-truncated and not `(-2)`-truncated, so `C(-2) ⊊ C(-1)`.
2. **The universal arrow transformation on `Fun(Δ¹, 𝒮)`**: taking `X = spaces.{0}`,
   `C = Fun(Δ¹, spaces.{0})`, and the identity transformation `ev₀ → ev₁`, the full subcategory
   `truncatedMorphismProperty n spaces.{0}` of `n`-truncated maps of spaces is an accessible
   subcategory of `Fun(Δ¹, spaces.{0})` for every `n : ℤ`. The identity `Δ[0] → Δ[0]` lies in
   degree `-2`, while `{0, 1} → Δ[0]` lies in degree `0` and not in degree `-1`.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.Examples.TruncatedTransformationAccessibility

noncomputable section

/-! ### 1. Moving natural transformation `𝟙 Δ[1] → const v1` on `Δ[1]` -/

private abbrev v0 : (Δ[1] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev v1 : (Δ[1] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

/-- The presentable ∞-category `Δ[1] ≅ ulift (nerve (ULift (Fin 2)))`. -/
theorem isPresentableQuasicategory_stdSimplex_one :
    IsPresentableQuasicategory.{0, 1} (Δ[1] : SSet.{1}) := by
  have : ((SSet.uliftFunctor.{1, 0}).obj (nerve (ULift.{0} (Fin 2)))).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  have hNerve : IsPresentableQuasicategory.{0, 1}
      ((SSet.uliftFunctor.{1, 0}).obj (nerve (ULift.{0} (Fin 2)))) :=
    isPresentableQuasicategory_ulift_nerve_iff_isLUB.2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩
  exact (isPresentableQuasicategory_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso (stdSimplexIsoULiftNerve.{0} 1).hom)).2 hNerve

/-- The natural transformation `α : 𝟙 Δ[1] → const v1` given on simplices by pointwise maximum
`(a, b) ↦ a ⊔ b`. -/
def maxHomotopy : SSet.Homotopy (𝟙 (Δ[1] : SSet.{1})) (SSet.const (X := Δ[1]) v1) where
  h :=
    { app := fun ⟨m⟩ ↦ TypeCat.ofHom fun p ↦
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun i ↦ max (stdSimplex.asOrderHom p.1 i) (stdSimplex.asOrderHom p.2 i),
            fun _ _ hij ↦ max_le_max ((stdSimplex.asOrderHom p.1).monotone hij)
              ((stdSimplex.asOrderHom p.2).monotone hij)⟩)
      naturality := fun ⟨m⟩ ⟨n⟩ f ↦ by
        apply ConcreteCategory.hom_ext
        intro p
        apply stdSimplex.objEquiv.injective
        ext i
        rfl }
  h₀ := by
    ext ⟨m⟩ a
    apply stdSimplex.objEquiv.injective
    ext i
    show (max (stdSimplex.asOrderHom a i) (0 : Fin 2) : Fin 2).val = (stdSimplex.asOrderHom a i).val
    simp
  h₁ := by
    ext ⟨m⟩ a
    apply stdSimplex.objEquiv.injective
    ext i
    show (max (stdSimplex.asOrderHom a i) (1 : Fin 2) : Fin 2).val = (1 : Fin 2).val
    have hle : ((stdSimplex.asOrderHom a i).val) ≤ 1 := Nat.le_of_lt_succ (stdSimplex.asOrderHom a i).isLt
    simp [hle]
  rel := by
    ext ⟨m⟩ ⟨⟨_, h⟩, _⟩
    exact False.elim h

/-- The predicate of vertices `x ∈ Δ[1]` where `maxHomotopy(x)` is `n`-truncated. -/
def maxTruncatedPred (n : ℤ) : ObjectProperty (Δ[1] : SSet.{1}).HomotopyCategory :=
  fun x ↦ IsTruncatedMorphism n
    (SSet.Edge.ofSimplicialObjectHomotopy maxHomotopy.toSimplicialObjectHomotopy
      (SSet.HomotopyCategory.objEquiv x))

/-- By HTT Lemma 6.5.2.5, for every `n : ℤ`, the full subcategory of `Δ[1]` where
`maxHomotopy` is `n`-truncated is an accessible subcategory of `Δ[1]`. -/
theorem isIndAccessibleSubcategory_maxTruncatedPred (n : ℤ) :
    IsIndAccessibleSubcategory.{0} (Δ[1] : SSet.{1}) (maxTruncatedPred n) := by
  have hPres := isPresentableQuasicategory_stdSimplex_one
  have hInd : IsIndAccessible.{0} (Δ[1] : SSet.{1}) :=
    (isPresentableQuasicategory_iff_isIndAccessible.1 hPres).1
  have hAcc : AccessibleFunctorsDefinition.IsAccessible.{0} (Δ[1] : SSet.{1}) :=
    AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2 hInd
  exact hPres.isIndAccessibleSubcategory_truncatedHomotopy hInd
    (AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences
      (categoricalEquivalences.id_mem _) hAcc)
    (AccessibleFunctorsDefinition.IsAccessibleFunctor.const hAcc v1)
    maxHomotopy n fun _ ↦ Iff.rfl

private theorem maxHomotopy_edge_v1 :
    SSet.Edge.ofSimplicialObjectHomotopy maxHomotopy.toSimplicialObjectHomotopy v1 =
      SSet.Edge.id v1 := by
  ext i
  fin_cases i <;> rfl

private theorem maxHomotopy_edge_v0 :
    SSet.Edge.ofSimplicialObjectHomotopy maxHomotopy.toSimplicialObjectHomotopy v0 =
      SSet.Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{1})))
        (by
          apply stdSimplex.obj₀Equiv.injective
          exact (stdSimplex.obj₀Equiv.{1}.apply_symm_apply (0 : Fin 2)).trans
            (stdSimplex.obj₀Equiv.{1}.apply_symm_apply (0 : Fin 2)).symm)
        (by
          apply stdSimplex.obj₀Equiv.injective
          exact (stdSimplex.obj₀Equiv.{1}.apply_symm_apply (1 : Fin 2)).trans
            (stdSimplex.obj₀Equiv.{1}.apply_symm_apply (1 : Fin 2)).symm) := by
  ext i
  fin_cases i <;> rfl

/-- Strict separation `C(-2) ⊊ C(-1)` for `maxHomotopy`: `v1` lies in `C(-2)`, while `v0` lies
in `C(-1)` and not in `C(-2)`. -/
theorem maxTruncatedPred_strict_separation :
    maxTruncatedPred (-2) (SSet.HomotopyCategory.mk v1) ∧
      maxTruncatedPred (-1) (SSet.HomotopyCategory.mk v0) ∧
      ¬ maxTruncatedPred (-2) (SSet.HomotopyCategory.mk v0) := by
  refine ⟨?_, ?_, ?_⟩
  · change IsTruncatedMorphism (-2)
      (SSet.Edge.ofSimplicialObjectHomotopy maxHomotopy.toSimplicialObjectHomotopy v1)
    rw [maxHomotopy_edge_v1]
    exact TruncatedMorphismsExamples.isTruncatedMorphism_neg_two_id v1
  · change IsTruncatedMorphism (-1)
      (SSet.Edge.ofSimplicialObjectHomotopy maxHomotopy.toSimplicialObjectHomotopy v0)
    rw [maxHomotopy_edge_v0]
    exact TruncatedMorphismsExamples.e01_isMonomorphism_witnesses.1
  · change ¬ IsTruncatedMorphism (-2)
      (SSet.Edge.ofSimplicialObjectHomotopy maxHomotopy.toSimplicialObjectHomotopy v0)
    rw [maxHomotopy_edge_v0]
    exact TruncatedMorphismsExamples.not_isTruncatedMorphism_neg_two_e01

/-! ### 2. Universal arrow transformation on `Fun(Δ¹, 𝒮)` -/

/-- For every `n : ℤ`, the `n`-truncated maps of spaces form an accessible subcategory of
`Fun(Δ¹, 𝒮)`. -/
theorem isIndAccessibleSubcategory_spaces_truncatedMorphisms (n : ℤ) :
    IsIndAccessibleSubcategory.{0} ((ihom (Δ[1] : SSet.{1})).obj spaces.{0})
      (truncatedMorphismProperty n spaces.{0}) :=
  isPresentableQuasicategory_spaces.isIndAccessibleSubcategory_truncatedMorphismProperty n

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

/-- Concrete separation in `Fun(Δ¹, 𝒮)`: `𝟙 Δ[0]` is `(-2)`-truncated, whereas `{0, 1} → Δ[0]`
is `0`-truncated and not `(-1)`-truncated. -/
theorem spaces_truncatedMorphisms_witnesses :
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

end HigherToposTheory.Examples.TruncatedTransformationAccessibility

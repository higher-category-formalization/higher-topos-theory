module

public import HigherToposTheory.Chapter5.FixedShapeLimitCompletion
public import HigherToposTheory.Chapter5.LiteralAccessibleProducts
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.TruncatedMorphismReflection

import HigherToposTheory.Chapter5.AccessibleLocalizations
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PresentableSpaceCotensors
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.AccessibleDiagramCategories
import HigherToposTheory.Chapter6.AccessibleInvertedObjects
import HigherToposTheory.Chapter6.AccessibleLimitConeFunctors
import HigherToposTheory.Chapter6.AccessibleReflectivePreimages
import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.LeftExactLocalizations.UnitComparisonDescent
import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter7.ToposFilteredColimits
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import all HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty

/-!
# Accessibility of truncated natural transformations

Formalization of [HTT Lemma 6.5.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=685)
(April 9, 2017, printed p. 667):

> Let `𝒳` be a presentable ∞-category, let `𝒞` be an accessible ∞-category, and let
> `α : F → G` be a natural transformation between accessible functors `F, G : 𝒞 → 𝒳`.
> Let `𝒞(n)` be the full subcategory of `𝒞` spanned by those objects `C` such that
> `α(C) : F(C) → G(C)` is `n`-truncated. Then `𝒞(n)` is an accessible subcategory of `𝒞`
> (see Definition 5.4.7.8).

## Proof outline

1. **Finite limits commute with `τ`-filtered colimits in any presentable ∞-category `X`**:
   Present `X` as an accessible localization `L : P(A) ⟶ X ⊣ R : X ⟶ P(A)` of presheaves on a
   small ∞-category `A` (`ElementaryToposCartesianClosed.exists_presheafLocalization_of_isPresentable`,
   with `τ`-continuity of `R` from HTT Proposition 5.5.1.2). Since `R` is a fully faithful right
   adjoint preserving `τ`-filtered colimits, and filtered colimits in `P(A)` are left exact, for
   every finite simplicial set `K` the limit cones `limitConeObjects K X` are closed under small
   `τ`-filtered colimits in `Fun(K◁, X)`.
2. **Accessible self-diagonal endofunctor `Δ_X : Fun(Δ¹, X) ⟶ Fun(Δ¹, X)`**:
   Precomposing an arrow `f : Δ[1] ⟶ X` with the canonical diagonal-cone shape
   `Δ[0] ⋆ Λ[2, 2] ⟶ Δ[1]` yields `selfPullbackCone f`. Applying the unit `η` of the fixed-shape
   limit completion `r ⊣ s` on `Fun(Λ[2, 2]◁, X)` (`exists_fixedShapeLimitCompletion`) and
   evaluating at the cone apex produces an arrow `Δ_X(f) : src(f) → src(f) ×_{tgt(f)} src(f)`.
   Since the inclusion of `limitConeObjects Λ[2, 2] X` is `τ`-continuous, `Δ_X` is `τ`-continuous.
   Comparing `η` with any diagonal edge in `X_{/cospanDiag f}` via a map
   `(Δ[0] ⋆ Λ[2, 2]) ⊗ Δ[1] ⟶ Δ[1] ⋆ Λ[2, 2]` and the adjunction `Ho(r) ⊣ Ho(s)` shows that
   `Δ_X(f)` differs from a diagonal of `f` by a postcomposed equivalence, so by HTT Lemma 5.5.6.15
   `f` is `k`-truncated iff `Δ_X(f)` is `(k - 1)`-truncated (for `k ≥ -1`).
3. **Induction on `n`**:
   - For `n ≤ -2`, `n`-truncated coincides with `(-2)`-truncated (equivalences), and accessibility
     follows directly from `isIndAccessible_fullSubcategory_and_isAccessibleFunctor_ι_of_isEquivalenceEdge`.
   - For `n ≥ -1`, apply the induction hypothesis to the accessible natural transformation
     `α ≫ Δ_X : C ⟶ Fun(Δ¹, X)`.

## Main results

* `IsPresentableQuasicategory.exists_kappa_limitConeObjects_closed`: in any presentable
  ∞-category `X`, there is a small regular cardinal `τ` such that for every finite simplicial set
  `K`, the limit cones in `Fun(K◁, X)` are closed under small `τ`-filtered colimits.
* `IsPresentableQuasicategory.exists_accessibleDiagonalFunctor`: every presentable ∞-category `X`
  admits a `τ`-continuous endofunctor `Δ : Fun(Δ¹, X) ⟶ Fun(Δ¹, X)` whose value at each arrow `f`
  satisfies `IsTruncatedMorphism k f ↔ IsTruncatedMorphism (k - 1) (Δ f)` for all `k ≥ -1`.
* `IsPresentableQuasicategory.isIndAccessibleSubcategory_truncatedTransformation`:
  **HTT Lemma 6.5.2.5** for a natural transformation `α : C ⟶ Fun(Δ¹, X)` with accessible
  endpoints `F, G : C ⟶ X`.
* `isIndAccessibleSubcategory_truncatedTransformation`: literal-definition variant taking
  `IsIndAccessible X ∧ AdmitsSmallColimits X`.
* `IsPresentableQuasicategory.isIndAccessibleSubcategory_truncatedHomotopy`: variant for a
  natural transformation given as a cylinder `α : SSet.Homotopy F G`.
* `IsPresentableQuasicategory.isIndAccessibleSubcategory_truncatedMorphismProperty`: the
  `n`-truncated morphisms form an accessible subcategory of `Fun(Δ¹, X)` (the accessibility half
  of HTT Lemma 6.5.2.6).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Finite limits commute with `τ`-filtered colimits in presentable ∞-categories -/

private theorem evalAtVertex_postcomp {A C D : SSet.{u}} (v : A _⦋0⦌) (R : C ⟶ D) :
    (ihom A).map R ≫ evalAtVertex v D = evalAtVertex v C ≫ R := by
  rw [evalAtVertex, evalAtVertex, PointwiseIsomorphisms.evaluation, PointwiseIsomorphisms.evaluation]
  have h : lift (SSet.const v) (𝟙 ((ihom A).obj C)) ≫ (A ◁ (ihom A).map R) =
      lift (SSet.const v) ((ihom A).map R) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  calc
    (ihom A).map R ≫ lift (SSet.const v) (𝟙 ((ihom A).obj D)) ≫ (ihom.ev A).app D
        = lift (SSet.const v) ((ihom A).map R) ≫ (ihom.ev A).app D := by
          rw [comp_lift_assoc, SSet.comp_const, Category.comp_id]
    _ = lift (SSet.const v) (𝟙 ((ihom A).obj C)) ≫ (A ◁ (ihom A).map R) ≫ (ihom.ev A).app D := by
          rw [← Category.assoc, h]
    _ = lift (SSet.const v) (𝟙 ((ihom A).obj C)) ≫ (ihom.ev A).app C ≫ R :=
          congrArg (lift (SSet.const v) (𝟙 ((ihom A).obj C)) ≫ ·) ((ihom.ev A).naturality R)
    _ = (lift (SSet.const v) (𝟙 ((ihom A).obj C)) ≫ (ihom.ev A).app C) ≫ R := by
          rw [Category.assoc]

private theorem functionSpaceVertexEquiv_symm_postcomp {A C D : SSet.{u}} (R : C ⟶ D)
    (v : ((ihom A).obj C) _⦋0⦌) :
    (functionSpaceVertexEquiv A D).symm (((ihom A).map R).app (op ⦋0⦌) v) =
      (functionSpaceVertexEquiv A C).symm v ≫ R := by
  apply (functionSpaceVertexEquiv A D).injective
  rw [Equiv.apply_symm_apply]
  let f : A ⟶ C := (functionSpaceVertexEquiv A C).symm v
  have hv : v = functionSpaceVertexEquiv A C f := ((functionSpaceVertexEquiv A C).apply_symm_apply v).symm
  rw [hv]
  change ((ihom A).map R).app (op ⦋0⦌) (SSet.yonedaEquiv (curry (fst A Δ[0] ≫ f))) =
    SSet.yonedaEquiv (curry (fst A Δ[0] ≫ f ≫ R))
  rw [← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- In any presentable ∞-category `X`, there exists a `u`-small regular cardinal `τ` such that for
every finite simplicial set `K`, the limit cones in `Fun(K◁, X)` are closed under `u`-small
`τ`-filtered colimits. -/
theorem IsPresentableQuasicategory.exists_kappa_limitConeObjects_closed
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧
      ∀ (K : SSet.{u + 1}) [K.Finite] {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I],
        IsKappaFiltered I τ →
        ∀ c : simplicialRightCone I ⟶ (ihom (simplicialLeftCone K)).obj X,
          IsColimitDiagram c →
          (∀ i : I _⦋0⦌, limitConeObjects K X (HomotopyCategory.mk
            ((simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) i))) →
          limitConeObjects K X (HomotopyCategory.mk (colimitConeApex c)) := by
  obtain ⟨A, _, L, R, adjLR, hRFF, -⟩ :=
    ElementaryToposCartesianClosed.exists_presheafLocalization_of_isPresentable hX
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨τ, hRτ, -⟩ := exists_isSmallKappaContinuous_rightAdjoint_of_isLocalizationAdjunction
    adjLR hRFF (isIndAccessible_iff.1 (isIndAccessible_printedPresheaves A)) hX.1
  have hτReg : τ.IsRegular := hRτ.domain.isRegular
  refine ⟨τ, hτReg, fun K _ I _ hI c hc hb ↦ ?_⟩
  have hI' : IsFiltered I := by
    have hI0 : IsKappaFiltered I Cardinal.aleph0 := hI.of_le Cardinal.isRegular_aleph0 hτReg.aleph0_le
    have h := (isKappaFiltered_lift_iff.{u + 1, u, u + 1} I Cardinal.aleph0).2 hI0
    rw [Cardinal.lift_aleph0, ← Cardinal.lift_aleph0.{u, u + 1}] at h
    exact (isKappaFiltered_lift_iff.{u + 1, u + 1, u} I Cardinal.aleph0).1 h
  obtain ⟨M⟩ := hasLeftExactFilteredColimits_printedPresheaves A I hI'
  let cR : simplicialRightCone I ⟶ (ihom (simplicialLeftCone K)).obj (printedPresheaves A) :=
    c ≫ (ihom (simplicialLeftCone K)).map R
  have hcR_pt (v : (simplicialLeftCone K) _⦋0⦌) :
      IsColimitDiagram (cR ≫ evalAtVertex v (printedPresheaves A)) := by
    have heq : cR ≫ evalAtVertex v (printedPresheaves A) = (c ≫ evalAtVertex v X) ≫ R := by
      dsimp only [cR]
      rw [Category.assoc, evalAtVertex_postcomp, Category.assoc]
    rw [heq]
    have hcv : IsColimitDiagram (c ≫ evalAtVertex v X) :=
      (isColimitDiagram_functorSimplicialSet_iff c fun _ ↦ hX.2 _).1 hc v
    exact hRτ.preserves_colimit hI _ hcv
  have hid (f : simplicialLeftCone K ⟶ printedPresheaves A) :
      IsLimitDiagram (𝟙 (simplicialLeftCone K) ≫ f) ↔ IsLimitDiagram f :=
    iff_of_eq (congrArg IsLimitDiagram (Category.id_comp f))
  have hbaseR (i : I _⦋0⦌) :
      IsLimitDiagram (𝟙 (simplicialLeftCone K) ≫
        (functionSpaceVertexEquiv (simplicialLeftCone K) (printedPresheaves A)).symm
          ((simplicialRightConeDiagram.app I ≫ cR).app (op ⦋0⦌) i)) := by
    refine (hid _).2 ?_
    have hv : (simplicialRightConeDiagram.app I ≫ cR).app (op ⦋0⦌) i =
        ((ihom (simplicialLeftCone K)).map R).app (op ⦋0⦌)
          ((simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) i) := by
      dsimp only [cR]
      rw [← Category.assoc]
      rfl
    rw [hv, functionSpaceVertexEquiv_symm_postcomp]
    exact adjLR.isLimitDiagram_comp _ (hb i)
  have hapexR := (hid _).1 (M.isLimitDiagram_comp_of_pointwise_colimitDiagram
    (𝟙 (simplicialLeftCone K)) cR hcR_pt hbaseR)
  have hapexEq : colimitConeApex cR =
      ((ihom (simplicialLeftCone K)).map R).app (op ⦋0⦌) (colimitConeApex c) := rfl
  rw [hapexEq, functionSpaceVertexEquiv_symm_postcomp] at hapexR
  exact isLimitDiagram_of_fullyFaithful hRFF _ hapexR

/-! ### Section 2: Simplicial prism from `(Δ[0] ⋆ Λ[2, 2]) ⊗ Δ[1]` to `Δ[1] ⋆ Λ[2, 2]` -/

/-- The canonical diagonal-cone shape `Δ[0] ⋆ Λ[2, 2] ⟶ Δ[1]`, sending both triangles to `σ₀`. -/
private def diagConeShape : simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ Δ[1] :=
  isPushout_cospanCone.desc (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (0 : Fin 2)) rfl

private theorem uncurry_yonedaEquiv_symm_functionSpaceVertex {A X : SSet.{u}}
    (v : ((ihom A).obj X) _⦋0⦌) :
    uncurry (SSet.yonedaEquiv.symm v) = fst A Δ[0] ≫ (functionSpaceVertexEquiv A X).symm v := by
  have hw := (functionSpaceVertexEquiv A X).apply_symm_apply v
  conv_lhs => rw [← hw]
  change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry (fst A Δ[0] ≫ _)))) = _
  rw [Equiv.symm_apply_apply, uncurry_curry]

set_option backward.isDefEq.respectTransparency false in
private theorem diagConeShape_comp_eq_selfPullbackCone {X : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    diagConeShape ≫ (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) X).symm v =
      selfPullbackCone (arrowVertexEdge v) := by
  have hf : (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) X).symm v =
      SSet.yonedaEquiv.symm (arrowVertexEdge v).edge := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, arrowVertexEdge_edge_eq]
    rfl
  apply isPushout_cospanCone.hom_ext
  · rw [← Category.assoc, diagConeShape, isPushout_cospanCone.inl_desc, hf]
    exact (isPushout_cospanCone.inl_desc _ _ _).symm
  · rw [← Category.assoc, diagConeShape, isPushout_cospanCone.inr_desc, hf]
    exact (isPushout_cospanCone.inr_desc _ _ _).symm

/-- Simplicial map `Δ[p] ⊗ Δ[q] ⟶ Δ[r]` induced by a monotone map
`Fin (p + 1) × Fin (q + 1) →o Fin (r + 1)`. -/
private def prodStdSimplexMap {p q r : ℕ} (m : Fin (p + 1) × Fin (q + 1) →o Fin (r + 1)) :
    (Δ[p] : SSet.{u}) ⊗ Δ[q] ⟶ Δ[r] where
  app d := TypeCat.ofHom fun x ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ m ((stdSimplex.objEquiv x.1).toOrderHom i, (stdSimplex.objEquiv x.2).toOrderHom i),
        fun _ _ hij ↦ m.monotone ⟨(stdSimplex.objEquiv x.1).toOrderHom.monotone hij,
          (stdSimplex.objEquiv x.2).toOrderHom.monotone hij⟩⟩)
  naturality _ _ _ := by
    ext x
    apply stdSimplex.objEquiv.injective
    ext i : 3
    rfl

/-- The monotone map `Fin 3 × Fin 2 →o Fin 4` sending `(0, b) ↦ b`, `(1, _) ↦ 2`, `(2, _) ↦ 3`. -/
private def trianglePrismOrderHom : Fin 3 × Fin 2 →o Fin 4 where
  toFun p :=
    match p.1 with
    | ⟨0, _⟩ => p.2.castSucc.castSucc
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 3
  monotone' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      first | decide | (exfalso; revert ha hb; decide)

/-- The triangle prism `Δ[2] ⊗ Δ[1] ⟶ Δ[3]`. -/
private def trianglePrism : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[3] :=
  prodStdSimplexMap trianglePrismOrderHom

/-- The 3-simplex `Δ[3] ⟶ Δ[1] ⋆ Λ[2, 2]` induced by a leg `Δ[1] ⟶ Λ[2, 2]`. -/
private def cospanEdgeTriangle (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) :
    (Δ[3] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.simplicialJoin Δ[1] Λ[2, 2] :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 1).inv ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ leg)

private theorem isPushout_cospanCone_tensorRight :
    IsPushout (stdSimplex.δ (1 : Fin 3) ▷ (Δ[1] : SSet.{u}))
      (stdSimplex.δ (1 : Fin 3) ▷ (Δ[1] : SSet.{u}))
      (cospanConeTriangle SSet.horn₂₂.ι₀₂ ▷ (Δ[1] : SSet.{u}))
      (cospanConeTriangle SSet.horn₂₂.ι₁₂ ▷ (Δ[1] : SSet.{u})) :=
  (tensorRight (Δ[1] : SSet.{u})).map_isPushout isPushout_cospanCone

set_option backward.isDefEq.respectTransparency false in
private theorem trianglePrism_glue :
    (stdSimplex.δ (1 : Fin 3) ▷ (Δ[1] : SSet.{u})) ≫ trianglePrism ≫
        cospanEdgeTriangle SSet.horn₂₂.ι₀₂ =
      (stdSimplex.δ (1 : Fin 3) ▷ (Δ[1] : SSet.{u})) ≫ trianglePrism ≫
        cospanEdgeTriangle SSet.horn₂₂.ι₁₂ := by
  let m₂ : Fin 2 × Fin 2 →o Fin 3 :=
    ⟨fun p ↦ if p.1 = 0 then p.2.castSucc else 2, by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩
      fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
        first | decide | (exfalso; revert ha hb; decide)⟩
  have hfac : (stdSimplex.δ (1 : Fin 3) ▷ (Δ[1] : SSet.{u})) ≫ trianglePrism =
      prodStdSimplexMap m₂ ≫ stdSimplex.δ (2 : Fin 4) := by
    ext ⟨⟨k⟩⟩ x i
    change (trianglePrismOrderHom
      ((SimplexCategory.δ (1 : Fin 3)).toOrderHom ((stdSimplex.objEquiv x.1).toOrderHom i),
        (stdSimplex.objEquiv x.2).toOrderHom i)).val =
      ((SimplexCategory.δ (2 : Fin 4)).toOrderHom
        (m₂ ((stdSimplex.objEquiv x.1).toOrderHom i, (stdSimplex.objEquiv x.2).toOrderHom i))).val
    generalize (stdSimplex.objEquiv x.1).toOrderHom i = a
    generalize (stdSimplex.objEquiv x.2).toOrderHom i = b
    fin_cases a <;> fin_cases b <;> rfl
  have hδ₂ : stdSimplex.δ (2 : Fin 4) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 1).inv =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ stdSimplex.δ (0 : Fin 2)) := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 1).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
    have hnat : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[1] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 1).hom =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).hom ≫
          stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 2))) := by
      have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
        (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 2))
      rwa [CategoryTheory.Functor.map_id] at h
    rw [hnat, Iso.inv_hom_id_assoc]
    change stdSimplex.map (SimplexCategory.δ (2 : Fin 4)) = _
    congr 1
    ext i : 3
    fin_cases i <;> rfl
  have htri (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) :
      stdSimplex.δ (2 : Fin 4) ≫ cospanEdgeTriangle leg =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ (stdSimplex.δ (0 : Fin 2) ≫ leg)) := by
    rw [cospanEdgeTriangle, ← Category.assoc, hδ₂, Category.assoc, ← CategoryTheory.Functor.map_comp,
      prod_comp, Category.id_comp]
  rw [← Category.assoc, ← Category.assoc, hfac, Category.assoc, Category.assoc, htri, htri]
  have hpt : stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂ =
      stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₁₂ := SSet.horn₂₂.isPushout.w
  rw [hpt]

/-- The prism `(Δ[0] ⋆ Λ[2, 2]) ⊗ Δ[1] ⟶ Δ[1] ⋆ Λ[2, 2]` collapsing the base along `Δ[1]` and
mapping the cone apex onto `Δ[1]`. -/
private def cospanConePrism :
    LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶
      LeanFormalizations.Quasicategories.simplicialJoin Δ[1] Λ[2, 2] :=
  isPushout_cospanCone_tensorRight.desc
    (trianglePrism ≫ cospanEdgeTriangle SSet.horn₂₂.ι₀₂)
    (trianglePrism ≫ cospanEdgeTriangle SSet.horn₂₂.ι₁₂)
    trianglePrism_glue

private theorem cospanConePrism_triangle (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2])
    (hleg : leg = SSet.horn₂₂.ι₀₂ ∨ leg = SSet.horn₂₂.ι₁₂) :
    (cospanConeTriangle leg ▷ (Δ[1] : SSet.{u})) ≫ cospanConePrism =
      trianglePrism ≫ cospanEdgeTriangle leg := by
  rcases hleg with rfl | rfl
  · exact isPushout_cospanCone_tensorRight.inl_desc _ _ _
  · exact isPushout_cospanCone_tensorRight.inr_desc _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem ι₀_cospanConePrism :
    SSet.ι₀ ≫ cospanConePrism.{u} =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) := by
  have hleg (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2])
      (h : leg = SSet.horn₂₂.ι₀₂ ∨ leg = SSet.horn₂₂.ι₁₂) :
      cospanConeTriangle leg ≫ SSet.ι₀ ≫ cospanConePrism.{u} =
        cospanConeTriangle leg ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) := by
    have hι : cospanConeTriangle leg ≫ (SSet.ι₀ : _ ⟶ _ ⊗ Δ[1]) =
        SSet.ι₀ ≫ (cospanConeTriangle leg ▷ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
    rw [← Category.assoc, hι, Category.assoc, cospanConePrism_triangle leg h, ← Category.assoc]
    have h0 : (SSet.ι₀ : (Δ[2] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[1]) ≫ trianglePrism =
        stdSimplex.δ (1 : Fin 4) := by
      ext ⟨⟨k⟩⟩ x i
      change (trianglePrismOrderHom ((stdSimplex.objEquiv x).toOrderHom i, 0)).val =
        ((SimplexCategory.δ (1 : Fin 4)).toOrderHom ((stdSimplex.objEquiv x).toOrderHom i)).val
      generalize (stdSimplex.objEquiv x).toOrderHom i = a
      fin_cases a <;> rfl
    have hcct : cospanConeTriangle leg =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ leg) := rfl
    rw [h0, cospanEdgeTriangle, hcct, Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp,
      Category.id_comp, Category.comp_id]
    have hnat : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 1).hom =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom ≫
          stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌)) := by
      have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
        (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌)
      rwa [CategoryTheory.Functor.map_id] at h
    have hδ₁ : stdSimplex.δ (1 : Fin 4) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 1).inv =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 Δ[1]) := by
      apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 1).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hnat, Iso.inv_hom_id_assoc]
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 4)) = _
      congr 1; ext i : 3; fin_cases i <;> rfl
    rw [← Category.assoc, hδ₁, Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp,
      Category.comp_id, Category.id_comp]
  exact isPushout_cospanCone.hom_ext (hleg _ (.inl rfl)) (hleg _ (.inr rfl))

set_option backward.isDefEq.respectTransparency false in
private theorem ι₁_cospanConePrism :
    SSet.ι₁ ≫ cospanConePrism.{u} =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) := by
  have hleg (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2])
      (h : leg = SSet.horn₂₂.ι₀₂ ∨ leg = SSet.horn₂₂.ι₁₂) :
      cospanConeTriangle leg ≫ SSet.ι₁ ≫ cospanConePrism.{u} =
        cospanConeTriangle leg ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) := by
    have hι : cospanConeTriangle leg ≫ (SSet.ι₁ : _ ⟶ _ ⊗ Δ[1]) =
        SSet.ι₁ ≫ (cospanConeTriangle leg ▷ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
    rw [← Category.assoc, hι, Category.assoc, cospanConePrism_triangle leg h, ← Category.assoc]
    have h1 : (SSet.ι₁ : (Δ[2] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[1]) ≫ trianglePrism =
        stdSimplex.δ (0 : Fin 4) := by
      ext ⟨⟨k⟩⟩ x i
      change (trianglePrismOrderHom ((stdSimplex.objEquiv x).toOrderHom i, 1)).val =
        ((SimplexCategory.δ (0 : Fin 4)).toOrderHom ((stdSimplex.objEquiv x).toOrderHom i)).val
      generalize (stdSimplex.objEquiv x).toOrderHom i = a
      fin_cases a <;> rfl
    have hcct : cospanConeTriangle leg =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ leg) := rfl
    rw [h1, cospanEdgeTriangle, hcct, Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp,
      Category.id_comp, Category.comp_id]
    have hnat : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 1).hom =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom ≫
          stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌)) := by
      have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
        (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌)
      rwa [CategoryTheory.Functor.map_id] at h
    have hδ₀ : stdSimplex.δ (0 : Fin 4) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 1).inv =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[1]) := by
      apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 1).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hnat, Iso.inv_hom_id_assoc]
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 4)) = _
      congr 1; ext i : 3; fin_cases i <;> rfl
    rw [← Category.assoc, hδ₀, Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp,
      Category.comp_id, Category.id_comp]
  exact isPushout_cospanCone.hom_ext (hleg _ (.inl rfl)) (hleg _ (.inr rfl))

set_option backward.isDefEq.respectTransparency false in
private theorem inr_cospanConePrism :
    (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ▷ Δ[1]) ≫
        cospanConePrism =
      fst (Λ[2, 2] : SSet.{u}) Δ[1] ≫
        LeanFormalizations.Quasicategories.simplicialJoinInr Δ[1] Λ[2, 2] := by
  have hPush := (tensorRight (Δ[1] : SSet.{u})).map_isPushout SSet.horn₂₂.isPushout
  have hleg (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2])
      (h : leg = SSet.horn₂₂.ι₀₂ ∨ leg = SSet.horn₂₂.ι₁₂) :
      (leg ▷ (Δ[1] : SSet.{u})) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Λ[2, 2] ▷ Δ[1]) ≫
          cospanConePrism =
        (leg ▷ (Δ[1] : SSet.{u})) ≫ fst (Λ[2, 2] : SSet.{u}) Δ[1] ≫
          LeanFormalizations.Quasicategories.simplicialJoinInr Δ[1] Λ[2, 2] := by
    have htri : leg ≫ LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] =
        stdSimplex.δ (0 : Fin 3) ≫ cospanConeTriangle leg := by
      have hcct : cospanConeTriangle leg =
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ leg) := rfl
      rw [hcct, ← Category.assoc]
      have h0 : stdSimplex.δ (0 : Fin 3) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv =
          LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
        apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr, CosimplicialObject.δ]
        congr 1; ext i : 3; fin_cases i <;> rfl
      rw [h0]
      exact (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 Δ[0]) leg).symm
    rw [← Category.assoc, ← comp_whiskerRight, htri, comp_whiskerRight, Category.assoc,
      cospanConePrism_triangle leg h, ← Category.assoc]
    have hfst : (stdSimplex.δ (0 : Fin 3) ▷ (Δ[1] : SSet.{u})) ≫ trianglePrism =
        fst Δ[1] Δ[1] ≫ stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋1⦌) := by
      ext ⟨⟨k⟩⟩ x i
      change (trianglePrismOrderHom
        ((SimplexCategory.δ (0 : Fin 3)).toOrderHom ((stdSimplex.objEquiv x.1).toOrderHom i),
          (stdSimplex.objEquiv x.2).toOrderHom i)).val =
        ((AugmentedSimplexCategory.inr' ⦋1⦌ ⦋1⦌).toOrderHom ((stdSimplex.objEquiv x.1).toOrderHom i)).val
      generalize (stdSimplex.objEquiv x.1).toOrderHom i = a
      generalize (stdSimplex.objEquiv x.2).toOrderHom i = b
      fin_cases a <;> fin_cases b <;> rfl
    rw [hfst, Category.assoc, cospanEdgeTriangle]
    have hinr : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋1⦌) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 1).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInr Δ[1] Δ[1] := by
      apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 1).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    rw [← Category.assoc (stdSimplex.map _), hinr,
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      ← Category.assoc, ← whiskerRight_fst, Category.assoc]
  exact hPush.hom_ext (hleg _ (.inl rfl)) (hleg _ (.inr rfl))

set_option backward.isDefEq.respectTransparency false in
private theorem inl_cospanConePrism :
    (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ▷ Δ[1]) ≫
        cospanConePrism =
      snd Δ[0] Δ[1] ≫ LeanFormalizations.Quasicategories.simplicialJoinInl Δ[1] Λ[2, 2] := by
  have hinl : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
        cospanConeTriangle SSet.horn₂₂.ι₀₂ := by
    have hcct : cospanConeTriangle SSet.horn₂₂.ι₀₂ =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.horn₂₂.ι₀₂) := rfl
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] := by
      apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom).1
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
        CosimplicialObject.δ, CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]
      congr 1; ext i : 3; fin_cases i; rfl
    rw [hcct, ← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ (1 : Fin 2)), h0]
    exact ((LeanFormalizations.Quasicategories.simplicialJoinInl_naturality (𝟙 Δ[0])
      SSet.horn₂₂.ι₀₂).trans (Category.id_comp _)).symm
  rw [hinl, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    cospanConePrism_triangle _ (.inl rfl), ← Category.assoc, ← Category.assoc]
  have hsnd : (stdSimplex.δ (1 : Fin 2) ▷ (Δ[1] : SSet.{u})) ≫
      (stdSimplex.δ (2 : Fin 3) ▷ Δ[1]) ≫ trianglePrism =
      snd Δ[0] Δ[1] ≫ stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋1⦌) := by
    ext ⟨⟨k⟩⟩ x i
    change (trianglePrismOrderHom
      ((SimplexCategory.δ (2 : Fin 3)).toOrderHom
        ((SimplexCategory.δ (1 : Fin 2)).toOrderHom ((stdSimplex.objEquiv x.1).toOrderHom i)),
        (stdSimplex.objEquiv x.2).toOrderHom i)).val =
      ((AugmentedSimplexCategory.inl' ⦋1⦌ ⦋1⦌).toOrderHom ((stdSimplex.objEquiv x.2).toOrderHom i)).val
    generalize (stdSimplex.objEquiv x.1).toOrderHom i = a
    generalize (stdSimplex.objEquiv x.2).toOrderHom i = b
    fin_cases a; fin_cases b <;> rfl
  rw [Category.assoc (stdSimplex.δ (1 : Fin 2) ▷ Δ[1]), hsnd, Category.assoc, cospanEdgeTriangle]
  have hinl' : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋1⦌) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 1).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInl Δ[1] Δ[1] := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 1).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  rw [← Category.assoc (stdSimplex.map _), hinl',
    LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]

private def cospanConePrismBook :
    simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶
      simplicialJoin (Δ[1] : SSet.{u}) (Λ[2, 2] : SSet.{u}) :=
  cospanConePrism

private theorem inr_cospanConePrism_book :
    (simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ▷ Δ[1]) ≫ cospanConePrismBook =
      fst (Λ[2, 2] : SSet.{u}) Δ[1] ≫ simplicialJoinInr Δ[1] Λ[2, 2] :=
  inr_cospanConePrism

private theorem inl_cospanConePrism_book :
    (simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ▷ Δ[1]) ≫ cospanConePrismBook =
      snd Δ[0] Δ[1] ≫ simplicialJoinInl Δ[1] Λ[2, 2] :=
  inl_cospanConePrism

private theorem ι₀_cospanConePrism_book :
    SSet.ι₀ ≫ cospanConePrismBook.{u} =
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) :=
  ι₀_cospanConePrism

private theorem ι₁_cospanConePrism_book :
    SSet.ι₁ ≫ cospanConePrismBook.{u} =
      simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) :=
  ι₁_cospanConePrism

/-! ### Section 3: Accessible self-diagonal endofunctor of `Fun(Δ¹, X)` -/

private theorem arrowVertexEdge_edge_eq_comparisonArrowAt {A B : SSet.{u}}
    (N : A ⟶ (ihom (Δ[1] : SSet.{u})).obj B) (x : A _⦋0⦌) :
    (arrowVertexEdge (N.app (op ⦋0⦌) x)).edge = SSet.yonedaEquiv (comparisonArrowAt N x) := by
  rw [arrowVertexEdge_edge_eq]
  congr 1
  change lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      uncurry (SSet.yonedaEquiv.symm (N.app (op ⦋0⦌) x)) = comparisonArrowAt N x
  rw [comparisonArrowAt]
  have hx : SSet.yonedaEquiv.symm (N.app (op ⦋0⦌) x) = SSet.yonedaEquiv.symm x ≫ N :=
    (SSet.yonedaEquiv_symm_comp x N).symm
  rw [hx, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  have hl : lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm x) =
      IntervalCorrespondence.intervalEdge x ≫ (β_ A (Δ[1] : SSet.{u})).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [IntervalCorrespondence.intervalEdge]
    · simp [IntervalCorrespondence.intervalEdge, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [hl]

private theorem edgeOfArrowVertex_postcomp_eq {A B C : SSet.{u}}
    (N : A ⟶ (ihom (Δ[1] : SSet.{u})).obj B) (F : B ⟶ C) (x : A _⦋0⦌) :
    (arrowVertexEdge ((N ≫ (ihom (Δ[1] : SSet.{u})).map F).app (op ⦋0⦌) x)).edge =
      ((arrowVertexEdge (N.app (op ⦋0⦌) x)).map F).edge := by
  rw [arrowVertexEdge_edge_eq_comparisonArrowAt]
  have h2 : ((arrowVertexEdge (N.app (op ⦋0⦌) x)).map F).edge =
      SSet.yonedaEquiv (comparisonArrowAt N x ≫ F) := by
    rw [SSet.yonedaEquiv_comp, ← arrowVertexEdge_edge_eq_comparisonArrowAt]
    rfl
  rw [h2]
  congr 1

private theorem homMk_edge_eq_id {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : Edge x y) (hxy : y = x) (he : e.edge = (Edge.id x).edge) :
    homMk e = eqToHom (congrArg HomotopyCategory.mk hxy.symm) := by
  subst hxy
  rw [show e = Edge.id y from Edge.ext he, SSet.HomotopyCategory.homMk_id]
  rfl

private theorem isTruncatedMorphism_congr_edge {C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    {a b a' b' : C _⦋0⦌} (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge) :
    IsTruncatedMorphism k e ↔ IsTruncatedMorphism k e' := by
  obtain rfl : a = a' := e.src_eq.symm.trans (h ▸ e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans (h ▸ e'.tgt_eq)
  obtain rfl : e = e' := Edge.ext h
  rfl

private theorem isTruncatedMorphism_iff_of_homMk_comp_iso {C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    (hk : -2 ≤ k) {x y z : C _⦋0⦌} {f : Edge x y} {h : Edge x z}
    {i : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z} [hi : IsIso i]
    (hcomp : homMk f ≫ i = homMk h) :
    IsTruncatedMorphism k f ↔ IsTruncatedMorphism k h := by
  obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom i
  have hIsoG : IsIso (homMk g) := hg.symm ▸ hi
  have hTruncG : IsTruncatedMorphism k g :=
    ((isTruncatedMorphism_neg_two_iff_isIso g).2 hIsoG).mono hk
  exact isTruncatedMorphism_iff_of_homMk_comp_eq (hg.symm ▸ hcomp) hTruncG

set_option backward.isDefEq.respectTransparency false in
/-- Given a cone `w₀` representing `selfPullbackCone f` and a limit cone `w₁` over `cospanDiag f`,
construct a diagonal edge `eDiag` in `X_{/cospanDiag f}` and its transport `eCone : Edge w₀ w₁`
in `Fun(Δ[0] ⋆ Λ[2, 2], X)` lying strictly over `Edge.id (r w₀)` and projecting at the apex to
the projection of `eDiag`. -/
private theorem exists_coneEdge_of_limitCone {X : SSet.{u}} [X.Quasicategory]
    {c d : X _⦋0⦌} (f : Edge c d)
    (w₀ w₁ : ((ihom (simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}))).obj X) _⦋0⦌)
    (hw₀Cone : (functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u})) X).symm w₀ =
      selfPullbackCone f)
    (hrw₀ : (functionSpaceVertexEquiv (Λ[2, 2] : SSet.{u}) X).symm
        (((pre (simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}))).app X).app (op ⦋0⦌) w₀) =
      cospanDiag f)
    (hw₁Base : simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
      (functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u})) X).symm w₁ =
      cospanDiag f)
    (hw₁Lim : IsLimitDiagram
      ((functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u})) X).symm w₁)) :
    ∃ (vQ : (HigherToposTheory.simplicialOvercategory (cospanDiag f)) _⦋0⦌)
      (_ : IsInfinityLimit (cospanDiag f) vQ)
      (eDiag : Edge (selfPullbackVertex f) vQ)
      (eCone : Edge w₀ w₁),
      (eCone.map ((pre (simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}))).app X)).edge =
        (Edge.id (((pre (simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}))).app X).app (op ⦋0⦌) w₀)).edge ∧
      (eCone.map (evalAtVertex
          (simplicialLeftConeVertex (Λ[2, 2] : SSet.{u}) :
            (simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u})) _⦋0⦌) X)).edge =
        (eDiag.map (simplicialOvercategoryProjection (cospanDiag f))).edge := by
  let K : SSet.{u} := Λ[2, 2]
  let Cone := (ihom (simplicialJoin (Δ[0] : SSet.{u}) K)).obj X
  let r : Cone ⟶ (ihom K).obj X := (pre (simplicialJoinInr Δ[0] K)).app X
  let evApex : Cone ⟶ X :=
    PointwiseIsomorphisms.evaluation (simplicialJoin (Δ[0] : SSet.{u}) K) X
      (simplicialLeftConeVertex K : (simplicialJoin (Δ[0] : SSet.{u}) K) _⦋0⦌)
  let : (HigherToposTheory.simplicialOvercategory (cospanDiag f)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let vQ : (HigherToposTheory.simplicialOvercategory (cospanDiag f)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv (cospanDiag f)).symm
      ⟨(functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u}) K) X).symm w₁, hw₁Base⟩
  have hvQ : IsInfinityLimit (cospanDiag f) vQ :=
    (isInfinityLimit_iff_isLimitDiagram (cospanDiag f) vQ).2 (by
      simpa only [vQ, Equiv.apply_symm_apply] using hw₁Lim)
  obtain ⟨eDiagEdge, heDiagSrc, heDiagTgt⟩ := IsFinal.exists_hom hvQ (selfPullbackVertex f)
  let eDiag : Edge (selfPullbackVertex f) vQ := Edge.mk eDiagEdge heDiagSrc heDiagTgt
  let eDiagJoin : simplicialJoin (Δ[1] : SSet.{u}) K ⟶ X :=
    (simplicialOvercategoryHomEquiv (cospanDiag f) Δ[1] (SSet.yonedaEquiv.symm eDiag.edge)).val
  have heDiagJoin_base : simplicialJoinInr (Δ[1] : SSet.{u}) K ≫ eDiagJoin = cospanDiag f :=
    (simplicialOvercategoryHomEquiv (cospanDiag f) Δ[1] (SSet.yonedaEquiv.symm eDiag.edge)).property
  let eConeHom : (Δ[1] : SSet.{u}) ⟶ Cone := curry (cospanConePrismBook ≫ eDiagJoin)
  have heConeSrc : stdSimplex.δ (1 : Fin 2) ≫ eConeHom = SSet.yonedaEquiv.symm w₀ := by
    suffices h : uncurry (stdSimplex.δ (1 : Fin 2) ≫ eConeHom) = uncurry (SSet.yonedaEquiv.symm w₀) by
      simpa only [curry_uncurry] using congrArg curry h
    rw [uncurry_natural_left, uncurry_curry]
    have hδ1 : stdSimplex.δ (1 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      apply stdSimplex.ext; intro i; fin_cases i; rfl
    have h0 : (simplicialJoin (Δ[0] : SSet.{u}) K ◁ stdSimplex.δ (1 : Fin 2)) =
        fst (simplicialJoin (Δ[0] : SSet.{u}) K) Δ[0] ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀]
      · simp only [Category.assoc, lift_snd, SSet.ι₀, whiskerLeft_snd]
        rw [hδ1, SSet.comp_const, SSet.comp_const]
    have hself : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ eDiagJoin =
        selfPullbackCone f := by
      have hnat := simplicialOvercategoryHomEquiv_naturality (cospanDiag f)
        (stdSimplex.δ (1 : Fin 2)) (SSet.yonedaEquiv.symm eDiag.edge)
      rw [eDiag.δ_one_yonedaEquiv_symm] at hnat
      have hv0 : (simplicialOvercategoryHomEquiv (cospanDiag f) Δ[0]
          (SSet.yonedaEquiv.symm (selfPullbackVertex f))).val = selfPullbackCone f := by
        rw [← simplicialOvercategoryVertexEquiv_apply_val]
        exact congrArg Subtype.val ((simplicialOvercategoryVertexEquiv (cospanDiag f)).apply_symm_apply _)
      exact hnat.symm.trans hv0
    rw [h0, Category.assoc, ← Category.assoc SSet.ι₀, ι₀_cospanConePrism_book, hself,
      uncurry_yonedaEquiv_symm_functionSpaceVertex, hw₀Cone]
  have heConeTgt : stdSimplex.δ (0 : Fin 2) ≫ eConeHom = SSet.yonedaEquiv.symm w₁ := by
    suffices h : uncurry (stdSimplex.δ (0 : Fin 2) ≫ eConeHom) = uncurry (SSet.yonedaEquiv.symm w₁) by
      simpa only [curry_uncurry] using congrArg curry h
    rw [uncurry_natural_left, uncurry_curry]
    have hδ0 : stdSimplex.δ (0 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      apply stdSimplex.ext; intro i; fin_cases i; rfl
    have h1 : (simplicialJoin (Δ[0] : SSet.{u}) K ◁ stdSimplex.δ (0 : Fin 2)) =
        fst (simplicialJoin (Δ[0] : SSet.{u}) K) Δ[0] ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁]
      · simp only [Category.assoc, lift_snd, SSet.ι₁, whiskerLeft_snd]
        rw [hδ0, SSet.comp_const, SSet.comp_const]
    have hq1 : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ eDiagJoin =
        (functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u}) K) X).symm w₁ := by
      have hnat := simplicialOvercategoryHomEquiv_naturality (cospanDiag f)
        (stdSimplex.δ (0 : Fin 2)) (SSet.yonedaEquiv.symm eDiag.edge)
      rw [eDiag.δ_zero_yonedaEquiv_symm] at hnat
      have hv1 : (simplicialOvercategoryHomEquiv (cospanDiag f) Δ[0]
          (SSet.yonedaEquiv.symm vQ)).val =
          (functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u}) K) X).symm w₁ := by
        rw [← simplicialOvercategoryVertexEquiv_apply_val]
        exact congrArg Subtype.val ((simplicialOvercategoryVertexEquiv (cospanDiag f)).apply_symm_apply _)
      exact hnat.symm.trans hv1
    rw [h1, Category.assoc, ← Category.assoc SSet.ι₁, ι₁_cospanConePrism_book, hq1,
      uncurry_yonedaEquiv_symm_functionSpaceVertex]
  let eCone : Edge w₀ w₁ :=
    Edge.mk (SSet.yonedaEquiv eConeHom)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, heConeSrc, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, heConeTgt, Equiv.apply_symm_apply])
  have heCone_r : (eCone.map r).edge = (Edge.id (r.app (op ⦋0⦌) w₀)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    suffices h : uncurry (SSet.yonedaEquiv.symm (eCone.map r).edge) =
        uncurry (SSet.yonedaEquiv.symm (Edge.id (r.app (op ⦋0⦌) w₀)).edge) by
      simpa only [curry_uncurry] using congrArg curry h
    have hlhs : SSet.yonedaEquiv.symm (eCone.map r).edge = eConeHom ≫ r := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      rfl
    have hrhs : SSet.yonedaEquiv.symm (Edge.id (r.app (op ⦋0⦌) w₀)).edge =
        stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm (r.app (op ⦋0⦌) w₀) := by
      rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm]
      exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [hlhs, hrhs]
    change uncurry (eConeHom ≫ (pre (simplicialJoinInr Δ[0] K)).app X) = _
    rw [uncurry_pre_app, uncurry_curry, ← Category.assoc, inr_cospanConePrism_book,
      Category.assoc, heDiagJoin_base, uncurry_natural_left,
      uncurry_yonedaEquiv_symm_functionSpaceVertex, hrw₀, ← Category.assoc, whiskerLeft_fst]
  have heCone_ev : (eCone.map evApex).edge =
      (eDiag.map (simplicialOvercategoryProjection (cospanDiag f))).edge := by
    apply SSet.yonedaEquiv.symm.injective
    have hlhs : SSet.yonedaEquiv.symm (eCone.map evApex).edge = eConeHom ≫ evApex := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      rfl
    have hrhs : SSet.yonedaEquiv.symm (eDiag.map (simplicialOvercategoryProjection (cospanDiag f))).edge =
        SSet.yonedaEquiv.symm eDiag.edge ≫ simplicialOvercategoryProjection (cospanDiag f) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    rw [hlhs, hrhs, simplicialOvercategoryProjection_homEquiv]
    change eConeHom ≫ PointwiseIsomorphisms.evaluation (simplicialJoin (Δ[0] : SSet.{u}) K) X
      (simplicialLeftConeVertex K : (simplicialJoin (Δ[0] : SSet.{u}) K) _⦋0⦌) =
      simplicialJoinInl Δ[1] K ≫ eDiagJoin
    rw [PointwiseIsomorphisms.evaluation, comp_lift_assoc, SSet.comp_const, Category.comp_id]
    have hlift : lift (SSet.const (simplicialLeftConeVertex K : (simplicialJoin Δ[0] K) _⦋0⦌)) eConeHom =
        lift (SSet.const (simplicialLeftConeVertex K : (simplicialJoin Δ[0] K) _⦋0⦌)) (𝟙 Δ[1]) ≫
          (simplicialJoin (Δ[0] : SSet.{u}) K ◁ eConeHom) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [lift_fst, Category.assoc]
        erw [whiskerLeft_fst, lift_fst]
      · simp only [lift_snd, Category.assoc]
        erw [whiskerLeft_snd, lift_snd_assoc, Category.id_comp]
    rw [hlift, Category.assoc, ← uncurry_eq, uncurry_curry]
    have hvtx : lift (SSet.const (simplicialLeftConeVertex K : (simplicialJoin Δ[0] K) _⦋0⦌))
          (𝟙 (Δ[1] : SSet.{u})) =
        lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1]) ≫
          (simplicialJoinInl Δ[0] K ▷ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [lift_fst, Category.assoc]
        erw [whiskerRight_fst, lift_fst_assoc]
        have hpt : (simplicialLeftConeVertex K : (simplicialJoin (Δ[0] : SSet.{u}) K) _⦋0⦌) =
            (simplicialJoinInl Δ[0] K).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) := by
          unfold simplicialLeftConeVertex
          rw [← SSet.yonedaEquiv_comp, Category.id_comp]
          rfl
        have hc : SSet.const ((simplicialJoinInl Δ[0] K).app (op ⦋0⦌)
            (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) =
            (SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) : Δ[1] ⟶ Δ[0]) ≫
              simplicialJoinInl Δ[0] K := (SSet.const_comp _ _).symm
        exact (congrArg SSet.const hpt).trans (hc.trans
          (congrArg (· ≫ simplicialJoinInl Δ[0] K) (stdSimplex.isTerminalObj₀.hom_ext _ _)))
      · simp only [lift_snd, Category.assoc]
        erw [whiskerRight_snd, lift_snd]
    rw [← Category.assoc, hvtx]
    calc
      (lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1]) ≫
          (simplicialJoinInl Δ[0] K ▷ Δ[1])) ≫ cospanConePrismBook ≫ eDiagJoin
          = lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1]) ≫
              ((simplicialJoinInl Δ[0] K ▷ Δ[1]) ≫ cospanConePrismBook) ≫ eDiagJoin := by
            simp only [Category.assoc]
      _ = lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1]) ≫
            (snd Δ[0] Δ[1] ≫ simplicialJoinInl Δ[1] K) ≫ eDiagJoin := by
            rw [inl_cospanConePrism_book]
      _ = simplicialJoinInl Δ[1] K ≫ eDiagJoin := by
            rw [← Category.assoc, ← Category.assoc, lift_snd, Category.id_comp]
  exact ⟨vQ, hvQ, eDiag, eCone, heCone_r, heCone_ev⟩

set_option backward.isDefEq.respectTransparency false in
/-- Factor an edge `eCone : Edge w₀ ((r ≫ s) w₀)` whose base projection is degenerate through the
unit `η.component w₀` up to an isomorphism in the homotopy category. -/
private theorem isTruncatedMorphism_iff_unitApex {Cone Diag X : SSet.{u}}
    [Cone.Quasicategory] [Diag.Quasicategory] [X.Quasicategory]
    {r : Cone ⟶ Diag} {s : Diag ⟶ Cone}
    (η : AdjunctionUnitTransformation r s) (hη : η.IsUnit)
    (hsFF : SimplicialMap.IsFullyFaithful s)
    (evApex : Cone ⟶ X)
    {w₀ : Cone _⦋0⦌}
    (hrw₁ : r.app (op ⦋0⦌) ((r ≫ s).app (op ⦋0⦌) w₀) = r.app (op ⦋0⦌) w₀)
    (eCone : Edge w₀ ((r ≫ s).app (op ⦋0⦌) w₀))
    (heCone_r : (eCone.map r).edge = (Edge.id (r.app (op ⦋0⦌) w₀)).edge)
    {k : ℤ} (hk : -2 ≤ k) :
    IsTruncatedMorphism k ((η.component w₀).map evApex) ↔
      IsTruncatedMorphism k (eCone.map evApex) := by
  let adjHo : mapHomotopyCategory r ⊣ mapHomotopyCategory s := ordinaryAdjunction η hη
  have : IsIso adjHo.counit := by
    obtain ⟨ffS⟩ := hsFF.ordinary
    let := ffS.full
    let := ffS.faithful
    infer_instance
  let w₁ : Cone _⦋0⦌ := (r ≫ s).app (op ⦋0⦌) w₀
  let iCone : HomotopyCategory.mk w₁ ⟶ HomotopyCategory.mk w₁ :=
    (mapHomotopyCategory s).map
      (eqToHom (congrArg HomotopyCategory.mk hrw₁.symm) ≫
        adjHo.counit.app (HomotopyCategory.mk (r.app (op ⦋0⦌) w₀)))
  have : IsIso iCone := by
    dsimp only [iCone]
    infer_instance
  have hConeFactor : homMk (η.component w₀) ≫ iCone = homMk eCone := by
    have hrmap : (mapHomotopyCategory r).map (homMk eCone) =
        eqToHom (congrArg HomotopyCategory.mk hrw₁.symm) :=
      homMk_edge_eq_id (eCone.map r) hrw₁ heCone_r
    have hunit : homMk (η.component w₀) = adjHo.unit.app (HomotopyCategory.mk w₀) :=
      (ordinaryAdjunction_unit_app η hη w₀).symm
    have hheq := (adjHo.homEquiv (HomotopyCategory.mk w₀)
      (HomotopyCategory.mk (r.app (op ⦋0⦌) w₀))).apply_symm_apply
      (homMk eCone : HomotopyCategory.mk w₀ ⟶
        (mapHomotopyCategory s).obj (HomotopyCategory.mk (r.app (op ⦋0⦌) w₀)))
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit] at hheq
    rw [← hunit, hrmap] at hheq
    exact hheq
  have hEvFactor :
      homMk ((η.component w₀).map evApex) ≫ (mapHomotopyCategory evApex).map iCone =
      homMk (eCone.map evApex) := by
    have h := congrArg (mapHomotopyCategory evApex).map hConeFactor
    rw [Functor.map_comp] at h
    exact h
  have : IsIso ((mapHomotopyCategory evApex).map iCone) := inferInstance
  exact isTruncatedMorphism_iff_of_homMk_comp_iso hk hEvFactor

set_option backward.isDefEq.respectTransparency false in
/-- **Accessible self-diagonal endofunctor of `Fun(Δ¹, X)`.** For every presentable ∞-category `X`,
there exist a `u`-small regular cardinal `τ` and a `τ`-continuous endofunctor
`Δ : Fun(Δ¹, X) ⟶ Fun(Δ¹, X)` such that for every integer `k ≥ -1` and every arrow `v` of `X`,
`v` is `k`-truncated if and only if `Δ(v)` is `(k - 1)`-truncated. -/
theorem IsPresentableQuasicategory.exists_accessibleDiagonalFunctor
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X) :
    ∃ (τ : Cardinal.{u}) (Δ : (ihom (Δ[1] : SSet.{u + 1})).obj X ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X),
      IsSmallKappaContinuous.{u + 1, u, u} Δ τ ∧
      ∀ (k : ℤ), -1 ≤ k → ∀ v : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌,
        IsTruncatedMorphism k (arrowVertexEdge v) ↔
          IsTruncatedMorphism (k - 1) (arrowVertexEdge (Δ.app (op ⦋0⦌) v)) := by
  let K : SSet.{u + 1} := Λ[2, 2]
  let Cone := (ihom (simplicialJoin (Δ[0] : SSet.{u + 1}) K)).obj X
  let Diag := (ihom K).obj X
  let Arr := (ihom (Δ[1] : SSet.{u + 1})).obj X
  let : Cone.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : Diag.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : Arr.Quasicategory := functorSimplicialSet_quasicategory _ _
  let r : Cone ⟶ Diag := (pre (simplicialJoinInr Δ[0] K)).app X
  let P := limitConeObjects K X
  have hLimEx : ∀ f : K ⟶ X, ∃ c : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ X,
      simplicialJoinInr Δ[0] K ≫ c = f ∧ IsLimitDiagram c := fun f ↦ by
    obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      hX.admitsFiniteColimits_op K f
    exact ⟨(simplicialOvercategoryVertexEquiv f c).val,
      (simplicialOvercategoryVertexEquiv f c).property,
      (isInfinityLimit_iff_isLimitDiagram f c).1 hc⟩
  obtain ⟨s, q, hqs, hsr, hAdjRS, hsFF, -, -, -, hAdjRefl⟩ :=
    exists_fixedShapeLimitCompletion (K := K) (C := X) hLimEx
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation r s).1 hAdjRS
  let evApex : Cone ⟶ X :=
    evalAtVertex (simplicialLeftConeVertex K : (simplicialJoin (Δ[0] : SSet.{u + 1}) K) _⦋0⦌) X
  let preDiag : Arr ⟶ Cone := (pre diagConeShape).app X
  let Δ : Arr ⟶ Arr := preDiag ≫ unitArrowDiagram η (𝟙 Cone) ≫ (ihom (Δ[1] : SSet.{u + 1})).map evApex
  obtain ⟨τ, hτReg, hClosed⟩ := hX.exists_kappa_limitConeObjects_closed
  -- Continuity of `Δ` at `τ`.
  have hColX : HasSmallKappaFilteredColimits.{u + 1, u, u} X τ :=
    ⟨inferInstance, hτReg, fun _ d ↦ hX.2 d⟩
  have hColArr : HasSmallKappaFilteredColimits.{u + 1, u, u} Arr τ :=
    ⟨inferInstance, hτReg, fun _ d ↦ exists_colimitDiagram_functorSimplicialSet d fun _ ↦ hX.2 _⟩
  have hColCone : HasSmallKappaFilteredColimits.{u + 1, u, u} Cone τ :=
    ⟨inferInstance, hτReg, fun _ d ↦ exists_colimitDiagram_functorSimplicialSet d fun _ ↦ hX.2 _⟩
  have hContPre : IsSmallKappaContinuous.{u + 1, u, u} preDiag τ :=
    ⟨hColArr, inferInstance, fun _ c hc ↦ preservesSmallColimits_pre hX.2 diagConeShape c hc⟩
  have hContEv : IsSmallKappaContinuous.{u + 1, u, u} evApex τ :=
    ⟨hColCone, inferInstance, fun _ c hc ↦
      (isColimitDiagram_functorSimplicialSet_iff c fun _ ↦ hX.2 _).1 hc _⟩
  have hContι : IsSmallKappaContinuous.{u + 1, u, u} (fullSubcategory Cone P).ι τ :=
    isSmallKappaContinuous_fullSubcategory_ι hColCone fun hI c hc hb ↦ hClosed K hI c hc hb
  have hContRS : IsSmallKappaContinuous.{u + 1, u, u} (r ≫ s) τ := by
    have heq : r ≫ s = (r ≫ q) ≫ (fullSubcategory Cone P).ι := by
      dsimp only [Cone, P]
      rw [Category.assoc, hqs]
    rw [heq]
    exact AccessibleFunctorsDefinition.isSmallKappaContinuous_comp
      (hAdjRefl.isSmallKappaContinuous hColCone) hContι
  have hContΔ : IsSmallKappaContinuous.{u + 1, u, u} Δ τ := by
    refine isSmallKappaContinuous_of_arrowEndpoint hColX fun i ↦ ?_
    have hEnd (j : Fin 2) : (ihom (Δ[1] : SSet.{u + 1})).map evApex ≫ arrowEndpoint X j =
        arrowEndpoint Cone j ≫ evApex := by
      change (ihom (Δ[1] : SSet.{u + 1})).map evApex ≫ evalAtVertex _ X =
        evalAtVertex _ Cone ≫ evApex
      exact evalAtVertex_postcomp _ evApex
    fin_cases i
    · have h0 : Δ ≫ arrowEndpoint X 0 = preDiag ≫ evApex := by
        dsimp only [Δ]
        rw [Category.assoc, Category.assoc, hEnd 0, ← Category.assoc (unitArrowDiagram η (𝟙 Cone)),
          unitArrowDiagram_zero, Category.id_comp]
      change IsSmallKappaContinuous.{u + 1, u, u} (Δ ≫ arrowEndpoint X 0) τ
      rw [h0]
      exact AccessibleFunctorsDefinition.isSmallKappaContinuous_comp hContPre hContEv
    · have h1 : Δ ≫ arrowEndpoint X 1 = preDiag ≫ (r ≫ s) ≫ evApex := by
        dsimp only [Δ]
        rw [Category.assoc, Category.assoc, hEnd 1, ← Category.assoc (unitArrowDiagram η (𝟙 Cone)),
          unitArrowDiagram_one, Category.id_comp, Category.assoc]
      change IsSmallKappaContinuous.{u + 1, u, u} (Δ ≫ arrowEndpoint X 1) τ
      rw [h1]
      exact AccessibleFunctorsDefinition.isSmallKappaContinuous_comp hContPre
        (AccessibleFunctorsDefinition.isSmallKappaContinuous_comp hContRS hContEv)
  -- Pointwise diagonal property of `Δ`.
  refine ⟨τ, Δ, hContΔ, fun k hk v ↦ ?_⟩
  let f := arrowVertexEdge v
  let w₀ : Cone _⦋0⦌ := preDiag.app (op ⦋0⦌) v
  let w₁ : Cone _⦋0⦌ := (r ≫ s).app (op ⦋0⦌) w₀
  have hw₀Cone : (functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u + 1}) K) X).symm w₀ =
      selfPullbackCone f := by
    have hpre : w₀ = functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u + 1}) K) X
        (diagConeShape ≫ (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) X).symm v) := by
      have h1 := functionSpaceVertexEquiv_pre diagConeShape
        ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) X).symm v)
      rw [Equiv.apply_symm_apply] at h1
      exact h1
    rw [hpre, Equiv.symm_apply_apply]
    exact diagConeShape_comp_eq_selfPullbackCone v
  have hrw₀ : (functionSpaceVertexEquiv K X).symm (r.app (op ⦋0⦌) w₀) = cospanDiag f := by
    have hr' : r.app (op ⦋0⦌) w₀ = functionSpaceVertexEquiv K X
        (simplicialJoinInr Δ[0] K ≫
          (functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u + 1}) K) X).symm w₀) := by
      have h1 := functionSpaceVertexEquiv_pre (simplicialJoinInr (Δ[0] : SSet.{u + 1}) K)
        ((functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u + 1}) K) X).symm w₀)
      rw [Equiv.apply_symm_apply] at h1
      exact h1
    rw [hr', Equiv.symm_apply_apply, hw₀Cone, simplicialJoinInr_selfPullbackCone]
  have hrw₁ : r.app (op ⦋0⦌) w₁ = r.app (op ⦋0⦌) w₀ := by
    change ((r ≫ s) ≫ r).app (op ⦋0⦌) w₀ = r.app (op ⦋0⦌) w₀
    rw [Category.assoc, hsr, Category.comp_id]
  have hw₁Base : simplicialJoinInr Δ[0] K ≫
      (functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u + 1}) K) X).symm w₁ =
        cospanDiag f := by
    rw [← hrw₀, ← hrw₁]
    have hr' : r.app (op ⦋0⦌) w₁ = functionSpaceVertexEquiv K X
        (simplicialJoinInr Δ[0] K ≫
          (functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u + 1}) K) X).symm w₁) := by
      have h1 := functionSpaceVertexEquiv_pre (simplicialJoinInr (Δ[0] : SSet.{u + 1}) K)
        ((functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u + 1}) K) X).symm w₁)
      rw [Equiv.apply_symm_apply] at h1
      exact h1
    rw [hr', Equiv.symm_apply_apply]
  have hw₁Lim : IsLimitDiagram
      ((functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u + 1}) K) X).symm w₁) := by
    have hw₁Mem : w₁ ∈ (fullSubcategory Cone P).obj (op ⦋0⦌) := by
      have heq : w₁ = (fullSubcategory Cone P).ι.app (op ⦋0⦌) ((r ≫ q).app (op ⦋0⦌) w₀) := by
        change (r ≫ s).app (op ⦋0⦌) w₀ = ((r ≫ q) ≫ (fullSubcategory Cone P).ι).app (op ⦋0⦌) w₀
        dsimp only [Cone, P]
        rw [Category.assoc, hqs]
      rw [heq]
      exact ((r ≫ q).app (op ⦋0⦌) w₀).property
    exact (mem_fullSubcategory_obj_zero P w₁).1 hw₁Mem
  obtain ⟨vQ, hvQ, eDiag, eCone, heCone_r, heCone_ev⟩ :=
    exists_coneEdge_of_limitCone f w₀ w₁ hw₀Cone hrw₀ hw₁Base hw₁Lim
  have hTruncη : IsTruncatedMorphism (k - 1) ((η.component w₀).map evApex) ↔
      IsTruncatedMorphism (k - 1) (eCone.map evApex) :=
    isTruncatedMorphism_iff_unitApex η hη hsFF evApex hrw₁ eCone heCone_r (by omega)
  have hΔEdge : (arrowVertexEdge (Δ.app (op ⦋0⦌) v)).edge =
      ((η.component w₀).map evApex).edge := by
    have h1 := edgeOfArrowVertex_postcomp_eq (preDiag ≫ unitArrowDiagram η (𝟙 Cone)) evApex v
    have h2 : (arrowVertexEdge ((preDiag ≫ unitArrowDiagram η (𝟙 Cone)).app (op ⦋0⦌) v)).edge =
        (η.component w₀).edge := by
      have hcmp := arrowVertexEdge_edge_eq_comparisonArrowAt (unitArrowDiagram η (𝟙 Cone)) w₀
      change (arrowVertexEdge ((unitArrowDiagram η (𝟙 Cone)).app (op ⦋0⦌) w₀)).edge = _
      rw [hcmp, comparisonArrowAt_unit, Equiv.apply_symm_apply]
      rfl
    have h3 : ((arrowVertexEdge ((preDiag ≫ unitArrowDiagram η (𝟙 Cone)).app (op ⦋0⦌) v)).map evApex).edge =
        ((η.component w₀).map evApex).edge :=
      congrArg (evApex.app (op ⦋1⦌)) h2
    have h1' : (arrowVertexEdge (Δ.app (op ⦋0⦌) v)).edge =
        ((arrowVertexEdge ((preDiag ≫ unitArrowDiagram η (𝟙 Cone)).app (op ⦋0⦌) v)).map evApex).edge := by
      dsimp only [Δ]
      rw [← Category.assoc]
      exact h1
    exact h1'.trans h3
  rw [isTruncatedMorphism_iff_diagonal hk f hvQ eDiag,
    ← isTruncatedMorphism_congr_edge _ _ heCone_ev, ← hTruncη]
  exact (isTruncatedMorphism_congr_edge _ _ hΔEdge).symm

/-! ### Section 4: HTT Lemma 6.5.2.5 -/

private theorem isTruncatedMorphism_iff_neg_two_of_le {C : SSet.{u}} [C.Quasicategory]
    {k : ℤ} (hk : k ≤ -2) {c d : C _⦋0⦌} (f : Edge c d) :
    IsTruncatedMorphism k f ↔ IsTruncatedMorphism (-2) f := by
  refine forall_congr' fun x ↦ forall_congr' fun R ↦ forall_congr' fun y ↦ ?_
  simp only [IsHomotopyTruncated, hk, le_refl, ite_true]

private theorem isAccessibleFunctor_of_arrowEndpoints {C X : SSet.{u + 1}}
    [C.Quasicategory] [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X)
    {α : C ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hF : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (α ≫ arrowEndpoint X 0))
    (hG : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (α ≫ arrowEndpoint X 1)) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} α := by
  obtain ⟨κ₀, hκ₀, hF₀⟩ := (AccessibleFunctorsDefinition.isAccessibleFunctor_iff_exists_regular _).1 hF |>.2
  obtain ⟨κ₁, hκ₁, hG₁⟩ := (AccessibleFunctorsDefinition.isAccessibleFunctor_iff_exists_regular _).1 hG |>.2
  have hReg : (max κ₀ κ₁).IsRegular := by
    rcases max_choice κ₀ κ₁ with h | h <;> rw [h]
    exacts [hκ₀, hκ₁]
  have hColX : HasSmallKappaFilteredColimits.{u + 1, u, u} X (max κ₀ κ₁) :=
    ⟨inferInstance, hReg, fun _ d ↦ hX.2 d⟩
  refine ⟨hF.1, max κ₀ κ₁, isSmallKappaContinuous_of_arrowEndpoint hColX fun i ↦ ?_⟩
  fin_cases i
  · exact AccessibleFunctorsDefinition.isSmallKappaContinuous_of_le hF₀ hReg (le_max_left _ _)
  · exact AccessibleFunctorsDefinition.isSmallKappaContinuous_of_le hG₁ hReg (le_max_right _ _)

private theorem isIndAccessibleSubcategory_truncatedTransformation_nat
    {X C : SSet.{u + 1}} [X.Quasicategory] [C.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (hC : IsIndAccessible.{u} C) :
    ∀ (m : ℕ) (α : C ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
      (_ : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} α)
      (P : ObjectProperty C.HomotopyCategory)
      (_ : ∀ x : C _⦋0⦌, P (HomotopyCategory.mk x) ↔
        IsTruncatedMorphism ((m : ℤ) - 2) (arrowVertexEdge (α.app (op ⦋0⦌) x))),
      IsIndAccessibleSubcategory.{u} C P := by
  intro m
  induction m with
  | zero =>
    intro α hα P hP
    refine isIndAccessible_fullSubcategory_and_isAccessibleFunctor_ι_of_isEquivalenceEdge hC
      (J := PUnit.{u + 1}) (E := fun _ ↦ X)
      (fun _ ↦ (isPresentableQuasicategory_iff_isIndAccessible.1 hX).1)
      (M := fun _ ↦ α) (fun _ ↦ hα) fun x ↦ ?_
    rw [hP x]
    norm_num only [Nat.cast_zero, zero_sub]
    rw [isTruncatedMorphism_neg_two_iff_isIso]
    refine ⟨fun h _ ↦ ?_, fun h ↦ ?_⟩
    · exact isIso_homMk_of_edge_eq (arrowVertexEdge (α.app (op ⦋0⦌) x))
        (Edge.mk' (SSet.yonedaEquiv (edgeOfArrowVertex (α.app (op ⦋0⦌) x)))) rfl h
    · exact isIso_homMk_of_edge_eq
        (Edge.mk' (SSet.yonedaEquiv (edgeOfArrowVertex (α.app (op ⦋0⦌) x))))
        (arrowVertexEdge (α.app (op ⦋0⦌) x)) rfl (h PUnit.unit)
  | succ m ih =>
    intro α hα P hP
    obtain ⟨τ, Δ, hΔ, hDiag⟩ := hX.exists_accessibleDiagonalFunctor
    have hαΔ : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (α ≫ Δ) :=
      hα.comp_eventuallyContinuous ⟨τ, hΔ⟩
    refine ih (α ≫ Δ) hαΔ P fun x ↦ ?_
    rw [hP x, hDiag (((m + 1 : ℕ) : ℤ) - 2) (by omega)]
    have heq : (((m + 1 : ℕ) : ℤ) - 2) - 1 = (m : ℤ) - 2 := by push_cast; ring
    rw [heq]
    rfl

/-- **HTT Lemma 6.5.2.5.** Let `X` be a presentable ∞-category, let `C` be an accessible
∞-category, and let `α : F → G` be a natural transformation between accessible functors
`F, G : C ⟶ X` (given as a morphism `α : C ⟶ Fun(Δ¹, X)` whose source and target endpoints
`F = α ≫ arrowEndpoint X 0` and `G = α ≫ arrowEndpoint X 1` are accessible). Let `P` be the
predicate of objects `c` of `C` such that `α(c) : F(c) → G(c)` is `n`-truncated. Then the full
subcategory spanned by `P` is an accessible subcategory of `C` in the sense of HTT Definition
5.4.7.8 (`IsIndAccessibleSubcategory`). -/
theorem IsPresentableQuasicategory.isIndAccessibleSubcategory_truncatedTransformation
    {X C : SSet.{u + 1}} [X.Quasicategory] [C.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (hC : IsIndAccessible.{u} C)
    {F G : C ⟶ X}
    (hF : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F)
    (hG : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} G)
    (α : C ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hα₀ : α ≫ arrowEndpoint X 0 = F) (hα₁ : α ≫ arrowEndpoint X 1 = G)
    (n : ℤ)
    {P : ObjectProperty C.HomotopyCategory}
    (hP : ∀ x : C _⦋0⦌, P (HomotopyCategory.mk x) ↔
      IsTruncatedMorphism n (arrowVertexEdge (α.app (op ⦋0⦌) x))) :
    IsIndAccessibleSubcategory.{u} C P := by
  have hα : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} α :=
    isAccessibleFunctor_of_arrowEndpoints hX (hα₀.symm ▸ hF) (hα₁.symm ▸ hG)
  rcases le_or_gt (-2) n with hn | hn
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) - 2 = n :=
      ⟨(n + 2).toNat, by omega⟩
    exact isIndAccessibleSubcategory_truncatedTransformation_nat hX hC m α hα P fun x ↦ by
      rw [hm]; exact hP x
  · exact isIndAccessibleSubcategory_truncatedTransformation_nat hX hC 0 α hα P fun x ↦ by
      rw [hP x]
      norm_num only [Nat.cast_zero, zero_sub]
      exact isTruncatedMorphism_iff_neg_two_of_le (by omega) _

/-- **HTT Lemma 6.5.2.5** stated with literal presentability (`IsIndAccessible X ∧ AdmitsSmallColimits X`,
HTT Definition 5.5.0.1). -/
theorem isIndAccessibleSubcategory_truncatedTransformation
    {X C : SSet.{u + 1}} [X.Quasicategory] [C.Quasicategory]
    (hXAcc : IsIndAccessible.{u} X) (hXCol : AdmitsSmallColimits.{u, u + 1} X)
    (hC : IsIndAccessible.{u} C)
    {F G : C ⟶ X}
    (hF : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F)
    (hG : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} G)
    (α : C ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hα₀ : α ≫ arrowEndpoint X 0 = F) (hα₁ : α ≫ arrowEndpoint X 1 = G)
    (n : ℤ)
    {P : ObjectProperty C.HomotopyCategory}
    (hP : ∀ x : C _⦋0⦌, P (HomotopyCategory.mk x) ↔
      IsTruncatedMorphism n (arrowVertexEdge (α.app (op ⦋0⦌) x))) :
    IsIndAccessibleSubcategory.{u} C P :=
  (isPresentableQuasicategory_iff_isIndAccessible.2 ⟨hXAcc, hXCol⟩).isIndAccessibleSubcategory_truncatedTransformation
    hC hF hG α hα₀ hα₁ n hP

/-- **HTT Lemma 6.5.2.5** for a natural transformation given as a cylinder `α : SSet.Homotopy F G`
(`C ⊗ Δ[1] ⟶ X` with `ι₀ ≫ α = F` and `ι₁ ≫ α = G`). -/
theorem IsPresentableQuasicategory.isIndAccessibleSubcategory_truncatedHomotopy
    {X C : SSet.{u + 1}} [X.Quasicategory] [C.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (hC : IsIndAccessible.{u} C)
    {F G : C ⟶ X}
    (hF : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F)
    (hG : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} G)
    (α : SSet.Homotopy F G)
    (n : ℤ)
    {P : ObjectProperty C.HomotopyCategory}
    (hP : ∀ x : C _⦋0⦌, P (HomotopyCategory.mk x) ↔
      IsTruncatedMorphism n (Edge.ofSimplicialObjectHomotopy α.toSimplicialObjectHomotopy x)) :
    IsIndAccessibleSubcategory.{u} C P := by
  let α' : C ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    curry ((β_ (Δ[1] : SSet.{u + 1}) C).hom ≫ α.h)
  have hα₀ : α' ≫ arrowEndpoint X 0 = F := by
    dsimp only [α']
    rw [curry_arrowEndpoint, ← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc,
      SymmetricCategory.symmetry_assoc, α.h₀]
  have hα₁ : α' ≫ arrowEndpoint X 1 = G := by
    dsimp only [α']
    rw [curry_arrowEndpoint, ← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc,
      SymmetricCategory.symmetry_assoc, α.h₁]
  refine hX.isIndAccessibleSubcategory_truncatedTransformation hC hF hG α' hα₀ hα₁ n fun x ↦ ?_
  rw [hP x]
  refine isTruncatedMorphism_congr_edge _ _ ?_
  apply SSet.yonedaEquiv.symm.injective
  rw [simplicialHomotopy_component_yoneda, arrowVertexEdge_edge_eq_comparisonArrowAt,
    Equiv.symm_apply_apply, comparisonArrowAt]
  dsimp only [α']
  rw [uncurry_curry, SymmetricCategory.symmetry_assoc]

/-- Application to the identity transformation on `Fun(Δ¹, X)` (the accessibility half of
HTT Lemma 6.5.2.6): for any presentable ∞-category `X` and any `n : ℤ`, the full subcategory of
`Fun(Δ¹, X)` spanned by the `n`-truncated morphisms is an accessible subcategory of
`Fun(Δ¹, X)`. -/
theorem IsPresentableQuasicategory.isIndAccessibleSubcategory_truncatedMorphismProperty
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (n : ℤ) :
    IsIndAccessibleSubcategory.{u} ((ihom (Δ[1] : SSet.{u + 1})).obj X)
      (truncatedMorphismProperty n X) := by
  let Arr := (ihom (Δ[1] : SSet.{u + 1})).obj X
  let : Arr.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hArrPres : IsPresentableQuasicategory.{u, u + 1} Arr :=
    hX.finitePosetDiagrams (ULift.{u} (Fin 2)) (stdSimplexIsoULiftNerve 1)
  have hArrInd : IsIndAccessible.{u} Arr :=
    (isPresentableQuasicategory_iff_isIndAccessible.1 hArrPres).1
  have hArrAcc : AccessibleFunctorsDefinition.IsAccessible.{u} Arr :=
    AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2 hArrInd
  have hEndAcc (i : Fin 2) : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (arrowEndpoint X i) := by
    have hCol : HasSmallKappaFilteredColimits.{u + 1, u, u} Arr Cardinal.aleph0 :=
      ⟨inferInstance, Cardinal.isRegular_aleph0, fun _ d ↦ hArrPres.2 d⟩
    exact ⟨hArrAcc, Cardinal.aleph0, ⟨hCol, inferInstance, fun _ c hc ↦
      (isColimitDiagram_functorSimplicialSet_iff c fun _ ↦ hX.2 _).1 hc _⟩⟩
  exact hX.isIndAccessibleSubcategory_truncatedTransformation hArrInd (hEndAcc 0) (hEndAcc 1)
    (𝟙 Arr) (Category.id_comp _) (Category.id_comp _) n fun _ ↦ Iff.rfl

end

end HigherToposTheory

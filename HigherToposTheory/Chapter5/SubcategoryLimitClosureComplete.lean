module

public import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
public import HigherToposTheory.Chapter5.AccessibleProducts
public import HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria
public import HigherToposTheory.Chapter5.IndFreeCocompletion
public import HigherToposTheory.Chapter5.LimitClosedSectionCategories
public import HigherToposTheory.Chapter5.PrRKappaLimits
public import HigherToposTheory.Chapter6.CatInfinityStrictLimits
public import HigherToposTheory.Chapter6.LiteralAccessibility
public import HigherToposTheory.Chapter6.LTopSubcategory
public import HigherToposTheory.Chapter6.SmallLimitReduction

import HigherToposTheory.Chapter6.AccessibleDiagramCategories
import HigherToposTheory.Chapter6.LTopLimits
import HigherToposTheory.Chapter6.LTopProducts
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import all HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria
import all HigherToposTheory.Chapter5.FixedShapeTowerColimits
import all HigherToposTheory.Chapter5.LimitClosedSectionCategories
import all HigherToposTheory.Chapter6.CatInfinityStrictLimits
import all HigherToposTheory.Chapter6.LTopLimits
import all HigherToposTheory.Chapter6.LTopProducts
import all HigherToposTheory.Chapter6.LTopSubcategory
import all HigherToposTheory.Chapter6.SmallLimitReduction

/-!
# Complete subcategory limit closure for HTT Remarks 5.4.7.12 and 5.4.7.13

Continuation of `HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria` for
[HTT Proposition 5.4.7.11 and Remarks 5.4.7.12–5.4.7.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=470)
(April 9, 2017, printed pp. 452–454).

## Attribution

This module builds on the arbitrary small-limit receiver analysis and moving/negative control
designs contributed by `Yonoha` in
[Hub #3934#issuecomment-8026816055](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3934#issuecomment-8026816055).
Specifically, we implement the product/pullback-plus-ambient-cone-identification route noted in
that comment via the dual of HTT Propositions 4.4.2.6–4.4.2.7 (`Chapter6/SmallLimitReduction`)
using the ambient strict product cones (`Chapter6/CatInfinityStrictLimits`) and strict pullback
cones (`Chapter6/LTopLimits`) in `largeCatInfinity.{u}`.

## Main results

1. **General arbitrary `u`-small limit closure in `largeCatInfinity.{u}`**:
   For any replete subcategory `C : CatInfinitySubcategory.{u + 1}` satisfying `u`-small product
   and Joyal homotopy pullback stability (`SatisfiesSmallProductLimitCriterion C` and
   `C.SatisfiesHomotopyPullbackLimitCriterion`), we prove unconditionally:
   * `largeCatInfinity_admitsSmallLimitsOfSize` and `largeCatInfinityHasSmallLimits`:
     `largeCatInfinity.{u}` admits all `u`-small limits.
   * `admitsSmallLimitsOfSize_subcomplex` and `preservesSmallLimitsOfSize_subcomplex_ι`:
     `C.subcomplex ⊆ largeCatInfinity.{u}` admits all `u`-small limits and its literal inclusion
     `C.subcomplex.ι` preserves all `u`-small limits (full Hypothesis `(a)` of HTT Proposition
     5.4.7.11).
   * `isClosedUnderSmallLimitDiagrams_subcomplex`: `C.subcomplex` satisfies
     `IsClosedUnderSmallLimitDiagrams` (every ambient `u`-small limit cone of a diagram in
     `C.subcomplex` lies in `C.subcomplex`, and every overcategory edge into it from a cone in
     `C.subcomplex` has its apex edge in `C.subcomplex`).
2. **HTT Remark 5.4.7.13 (first bullet — complete and unconditional)**:
   * `colimitSubcategory_admitsSmallLimitsOfSize`, `colimitSubcategory_preservesSmallLimitsOfSize_ι`,
     `colimitSubcategory_isClosedUnderSmallLimitDiagrams`, `colimitSubcategory_remark_5_4_7_13`
     and their limit duals (`limitSubcategory_*`): complete Hypotheses `(a)`, `(b)`, and `(c)`
     for any class `𝒦 : ObjectProperty SSet.{u + 1}` (in particular any indexed family
     `indexedShapes K`).
   * `largeCatKappaFiltered_isClosedUnderSmallLimitDiagrams`: for every regular cardinal
     `κ : Cardinal.{u}`, `IsClosedUnderSmallLimitDiagrams (largeCatKappaFiltered.{u} κ)`,
     discharging the Remark 5.4.7.13 cited input of `HigherToposTheory.Chapter5.PrRKappaLimits`.
   * `colimitLimitClosedCatSubcategory` and `limitLimitClosedCatSubcategory`: complete
     `LimitClosedCatSubcategory` instances (including the tower clause via
     `FixedShapeTowerColimits.colimitDiagrams_limit_categoricalFibrationTower` and its limit dual),
     directly feeding HTT Proposition 5.4.7.11 (`locallyCocartesianSectionsStatement`).
3. **HTT Remark 5.4.7.13 (second bullet — literal `IsIndAccessible` & `IsAccessibleFunctor`)**:
   * `accessibleSubcategory.{u} : CatInfinitySubcategory.{u + 1}` formulated with literal HTT
     Definition 5.4.2.1 (`IsIndAccessible`) and Definition 5.4.2.5 (`IsAccessibleFunctor`).
   * Unconditional Hypothesis `(b)` (`isIndAccessible_arrow`,
     `accessibleSubcategory_satisfiesArrowObjectCriterion`), unconditional Hypothesis `(c)`
     (`isAccessibleFunctor_arrow_iff_endpoints`,
     `accessibleSubcategory_satisfiesArrowMorphismCriterion`), and unconditional `u`-small
     products in `accessibleSubcategory.{u}.subcomplex` (`accessibleSubcategory_admitsSmallProducts`,
     `accessibleSubcategory_preservesSmallProducts_ι`).
   * Conditional full Hypothesis `(a)` for `accessibleSubcategory.{u}` given the homotopy pullback
     hypothesis (HTT Proposition 5.4.6.6 / 5.4.7.3).
4. **HTT Remark 5.4.7.12 bridge**:
   * `satisfiesSectionLimitHypotheses_to_locallyCocartesianSections` and specializations to
     `colimitSubcategory` / `limitSubcategory`, connecting `SatisfiesSectionLimitHypotheses` to
     `locallyCocartesianSectionsStatement` (HTT Proposition 5.4.7.11).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.ColimitPreservingSubcategoryCriteria
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.SubcategoryLimitClosureComplete

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: General small-limit closure for replete subcategories of `largeCatInfinity.{u}` -/

/-- Small-product stability criterion for a replete subcategory `C` of `largeCatInfinity.{u}`:
every `u`-small family `X : I → SSet.{u + 1}` (with `I : Type (u + 1)` and `[Small.{u} I]`) of
quasicategories in `C` has its product `∏ᶜ X` in `C`, all projections `Pi.π X i` in `C`, and
morphisms from objects of `C` into `∏ᶜ X` detected coordinatewise. -/
@[expose] def SatisfiesSmallProductLimitCriterion (C : CatInfinitySubcategory.{u + 1}) : Prop :=
  ∀ (I : Type (u + 1)) [Small.{u} I] (X : I → SSet.{u + 1}) (_ : ∀ i, (X i).Quasicategory),
    (∀ i, C.obj (X i)) →
      C.obj (∏ᶜ X) ∧
      (∀ i, C.hom (Pi.π X i)) ∧
      ∀ (Z : SSet.{u + 1}) [Z.Quasicategory], C.obj Z → ∀ F : Z ⟶ ∏ᶜ X,
        C.hom F ↔ ∀ i, C.hom (F ≫ Pi.π X i)

/-- The full `SatisfiesProductLimitCriterion` implies `SatisfiesSmallProductLimitCriterion`. -/
theorem satisfiesSmallProductLimitCriterion_of_product {C : CatInfinitySubcategory.{u + 1}}
    (h : C.SatisfiesProductLimitCriterion) :
    SatisfiesSmallProductLimitCriterion.{u} C :=
  fun I _ X hQ hX ↦ h I X hQ hX

/-- Every `CatInfinitySubcategory.subcomplex` is determined by its vertices and edges. -/
theorem isVertexEdgeDetermined_subcomplex (C : CatInfinitySubcategory.{v}) :
    IsVertexEdgeDetermined C.subcomplex := by
  intro m σ _ hEdge
  exact (C.mem_subcomplex_iff_edges σ).2 fun e ↦ hEdge e

/-- Every `CatInfinitySubcategory.subcomplex` is edge-determined in the sense of
`SubcategoryLimitTransfer`. -/
theorem isEdgeDeterminedSubcomplex_subcomplex (C : CatInfinitySubcategory.{v}) :
    IsEdgeDeterminedSubcomplex C.subcomplex := by
  intro T χ h
  rintro ⟨m⟩ _ ⟨τ, rfl⟩
  apply (C.mem_subcomplex_iff_edges (χ.app (op m) τ)).2
  intro e
  have hnat : catInfinity.{v}.map e.op (χ.app (op m) τ) =
      (SSet.yonedaEquiv.symm (T.map e.op τ) ≫ χ).app (op ⦋1⦌)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    have hn := NatTrans.naturality_apply χ e.op τ
    rw [← hn]
    change χ.app (op ⦋1⦌) (T.map e.op τ) =
      χ.app (op ⦋1⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (T.map e.op τ)))
    rw [Equiv.apply_symm_apply]
  rw [hnat]
  exact h (SSet.yonedaEquiv.symm (T.map e.op τ)) (op ⦋1⦌) ⟨_, rfl⟩

/-- Characterize 1-simplices of `C.subcomplex` via `catInfinityOneSimplexFunctor`. -/
theorem mem_subcomplex_edge_iff_oneSimplex (C : CatInfinitySubcategory.{v})
    (e : (catInfinity.{v}) _⦋1⦌) :
    e ∈ C.subcomplex.obj (op ⦋1⦌) ↔
      C.obj (catInfinity.vertexEquiv ((catInfinity.{v}).δ (1 : Fin 2) e)).1 ∧
      C.obj (catInfinity.vertexEquiv ((catInfinity.{v}).δ (0 : Fin 2) e)).1 ∧
      C.hom (catInfinityOneSimplexFunctor e) :=
  C.mem_subcomplex_edge_iff (Edge.mk' e)

private theorem hom_of_eqToHom_both (C : CatInfinitySubcategory.{v})
    {X X' Y Y' : SSet.{v}} (hX : X' = X) (hY : Y = Y') {f : X ⟶ Y}
    (hf : C.hom f) : C.hom (eqToHom hX ≫ f ≫ eqToHom hY) := by
  subst hX; subst hY
  simpa using hf

private theorem hom_of_eqToHom_right (C : CatInfinitySubcategory.{v})
    {X Y Y' : SSet.{v}} (hY : Y = Y') {f : X ⟶ Y}
    (hf : C.hom (f ≫ eqToHom hY)) : C.hom f := by
  subst hY
  simpa using hf

private theorem hom_comp_iff_of_categoricalEquivalence_left (C : CatInfinitySubcategory.{v})
    {X Y Z : SSet.{v}} [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]
    (hX : C.obj X) (hY : C.obj Y) (hZ : C.obj Z)
    {e : X ⟶ Y} (he : SSet.categoricalEquivalences e) (f : Y ⟶ Z) :
    C.hom (e ≫ f) ↔ C.hom f := by
  refine ⟨fun h ↦ ?_, fun hf ↦ C.hom_comp hX hY hZ (C.hom_of_categoricalEquivalence hX hY he) hf⟩
  obtain ⟨s, hs₁, hs₂⟩ := exists_homotopyInverse he
  have hsCat : SSet.categoricalEquivalences s :=
    (categoricalEquivalences_iff_exists_inverse s).2
      ⟨e, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hs₂,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hs₁⟩
  have hHom : AreHomotopic (s ≫ e ≫ f) f := by
    have := hs₂.comp_right f
    rwa [Category.assoc, Category.id_comp] at this
  exact C.hom_of_areHomotopic hY hZ hHom
    (C.hom_comp hY hX hZ (C.hom_of_categoricalEquivalence hY hX hsCat) h)

/-- **Limit Detection in `C.subcomplex`.** A left cone `q : Δ⁰ ⋆ K ⟶ C.subcomplex` whose
underlying cone in `largeCatInfinity.{u}` is a limit diagram is a limit diagram in
`C.subcomplex`, provided that for every `Z ∈ C` and `f : Z ⟶ apex(q)` whose composites with all
cone legs lie in `C`, `f` itself lies in `C`. -/
theorem isLimitDiagram_subcomplex_of_detection (C : CatInfinitySubcategory.{u + 1})
    {K : SSet.{u + 2}} (q : simplicialLeftCone K ⟶ (C.subcomplex : SSet.{u + 2}))
    (hLim : IsLimitDiagram (q ≫ C.subcomplex.ι))
    (hDetect : ∀ (Z : SmallQuasicategory.{u + 1}), C.obj Z.1 →
      ∀ f : Z.1 ⟶ (catInfinity.vertexEquiv
          (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ C.subcomplex.ι))).1,
      (∀ k : K _⦋0⦌,
        C.hom (f ≫
          eqToHom (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1) (by
            rw [delta_yonedaEquiv, leftConeEdge, ← Category.assoc, ← Category.assoc,
              stdSimplex_δ_one_joinStdIso_inv]
            congr 1
            rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]; rfl :
            SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ C.subcomplex.ι) =
              (largeCatInfinity.{u}).δ (1 : Fin 2)
                (SSet.yonedaEquiv (leftConeEdge (q ≫ C.subcomplex.ι) k)))) ≫
          catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (q ≫ C.subcomplex.ι) k)))) →
      C.hom f) :
    IsLimitDiagram q := by
  apply isLimitDiagram_of_subcomplex_edgeDetection (isVertexEdgeDetermined_subcomplex C) q hLim
  intro z e he₁ he₀ hComp
  rw [mem_subcomplex_edge_iff_oneSimplex]
  have hSrc : (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e) =
      C.subcomplex.ι.app (op ⦋0⦌) z := by
    rw [delta_yonedaEquiv, he₁, Equiv.apply_symm_apply]
  have hTgt : (largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e) =
      SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ C.subcomplex.ι) := by
    rw [delta_yonedaEquiv, he₀]
  have hZ : C.obj (catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e))).1 := by
    rw [hSrc]
    exact (C.mem_subcomplex_vertex_iff _).1 z.property
  have hA : C.obj (catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e))).1 := by
    rw [hTgt]
    have hMem : SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ C.subcomplex.ι) ∈
        C.subcomplex.obj (op ⦋0⦌) := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q)).property
    exact (C.mem_subcomplex_vertex_iff _).1 hMem
  refine ⟨hZ, hA, ?_⟩
  let Z := catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e))
  let A := catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ C.subcomplex.ι))
  have hTgtEq : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e)) = A :=
    congrArg catInfinity.vertexEquiv hTgt
  let f : Z.1 ⟶ A.1 :=
    catInfinityOneSimplexFunctor (SSet.yonedaEquiv e) ≫ eqToHom (congrArg Subtype.val hTgtEq)
  apply hom_of_eqToHom_right C (congrArg Subtype.val hTgtEq)
  apply hDetect Z hZ f
  intro k
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := hComp k
  have hLong : C.hom (
      catInfinityOneSimplexFunctor (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))) :=
    ((mem_subcomplex_edge_iff_oneSimplex C _).1 hσ₁).2.2
  have hConeSrc : (largeCatInfinity.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv (leftConeEdge (q ≫ C.subcomplex.ι) k)) =
      SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ C.subcomplex.ι) := by
    rw [delta_yonedaEquiv, leftConeEdge, ← Category.assoc, ← Category.assoc,
      stdSimplex_δ_one_joinStdIso_inv]
    congr 1
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]; rfl
  let B := catInfinity.vertexEquiv
    ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv (leftConeEdge (q ≫ C.subcomplex.ι) k)))
  have hConeSrcEq : catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv (leftConeEdge (q ≫ C.subcomplex.ι) k))) = A :=
    congrArg catInfinity.vertexEquiv hConeSrc
  let g : A.1 ⟶ B.1 := eqToHom (congrArg Subtype.val hConeSrcEq.symm) ≫
    catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (q ≫ C.subcomplex.ι) k))
  have hLongSrc : (largeCatInfinity.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) =
      (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e) := by
    rw [delta_yonedaEquiv, delta_yonedaEquiv, ← Category.assoc, ← hσ₂, ← Category.assoc]
    congr 1; congr 1; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl
  have hLongTgt : (largeCatInfinity.{u}).δ (0 : Fin 2)
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) =
      (largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv (leftConeEdge (q ≫ C.subcomplex.ι) k)) := by
    rw [delta_yonedaEquiv, delta_yonedaEquiv, ← Category.assoc, ← hσ₀, ← Category.assoc]
    congr 1
  have hLS : catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))) = Z :=
    congrArg catInfinity.vertexEquiv hLongSrc
  have hLT : catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))) = B :=
    congrArg catInfinity.vertexEquiv hLongTgt
  have hB : C.obj B.1 := by
    have h1 := ((mem_subcomplex_edge_iff_oneSimplex C _).1 hσ₁).2.1
    rw [hLT] at h1
    exact h1
  let h : Z.1 ⟶ B.1 := eqToHom (congrArg Subtype.val hLS.symm) ≫
    catInfinityOneSimplexFunctor (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) ≫
    eqToHom (congrArg Subtype.val hLT)
  have hHom : AreHomotopic h (f ≫ g) := by
    apply areHomotopic_catInfinity_twoSimplex σ
    · rw [hσ₂]
      have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := Z) (C₁' := A) rfl rfl
        (SSet.yonedaEquiv e) rfl hTgtEq
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv e).symm.trans hEq.symm
    · rw [hσ₀]
      have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := A) (C₁' := B) rfl rfl
        (SSet.yonedaEquiv (leftConeEdge (q ≫ C.subcomplex.ι) k)) hConeSrcEq rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans hEq.symm
    · have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := Z) (C₁' := B) rfl rfl
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) hLS hLT
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans hEq.symm
  let : Z.1.Quasicategory := Z.2
  let : B.1.Quasicategory := B.2
  exact C.hom_of_areHomotopic hZ hB hHom
    (hom_of_eqToHom_both C (congrArg Subtype.val hLS.symm) (congrArg Subtype.val hLT) hLong)

private theorem ordinaryPosetDiagram_factors_subcomplex (C : CatInfinitySubcategory.{u + 1})
    {D : Type (u + 2)} [PartialOrder D]
    (F : D ⥤ ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
    (hObj : ∀ d : D, C.obj (F.obj d).1)
    (hMor : ∀ {a b : D} (h : a ≤ b),
      ∃ k : (F.obj a).1 ⟶ (F.obj b).1,
        F.map (homOfLE h) =
          (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv (F.obj a) (F.obj b) k) ∧
        C.hom k)
    {A : SSet.{u + 2}} (φ : A ⟶ nerve D) :
    ∃ ψ : A ⟶ (C.subcomplex : SSet.{u + 2}),
      ψ ≫ C.subcomplex.ι =
        φ ≫ nerveMap F ≫ ordinaryToSimplicialNerve
          (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) := by
  let q := φ ≫ nerveMap F ≫ ordinaryToSimplicialNerve
      (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
  have hVert : ∀ v : A _⦋0⦌, q.app (op ⦋0⦌) v ∈ C.subcomplex.obj (op ⦋0⦌) := by
    intro v
    rw [C.mem_subcomplex_vertex_iff]
    have hEval : catInfinity.vertexEquiv (q.app (op ⦋0⦌) v) =
        F.obj ((φ.app (op ⦋0⦌) v).obj 0) :=
      (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
    rw [hEval]; exact hObj _
  have hEdge : ∀ e : A _⦋1⦌, q.app (op ⦋1⦌) e ∈ C.subcomplex.obj (op ⦋1⦌) := by
    intro e
    let arr : ComposableArrows D 1 := φ.app (op ⦋1⦌) e
    have hSrc : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) (q.app (op ⦋1⦌) e)) =
        F.obj (arr.obj 0) := by
      have hN := NatTrans.naturality_apply (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
        (SimplexCategory.δ (1 : Fin 2)).op arr
      have hD : (largeCatInfinity.{u}).δ (1 : Fin 2) (q.app (op ⦋1⦌) e) =
          (nerveMap F ≫ ordinaryToSimplicialNerve _).app (op ⦋0⦌)
            ((nerve D).δ (1 : Fin 2) arr) := hN.symm
      rw [hD]
      exact (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
    have hTgt : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) (q.app (op ⦋1⦌) e)) =
        F.obj (arr.obj 1) := by
      have hN := NatTrans.naturality_apply (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
        (SimplexCategory.δ (0 : Fin 2)).op arr
      have hD : (largeCatInfinity.{u}).δ (0 : Fin 2) (q.app (op ⦋1⦌) e) =
          (nerveMap F ≫ ordinaryToSimplicialNerve _).app (op ⦋0⦌)
            ((nerve D).δ (0 : Fin 2) arr) := hN.symm
      rw [hD]
      exact (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
    rw [mem_subcomplex_edge_iff_oneSimplex]
    refine ⟨by rw [hSrc]; exact hObj _, by rw [hTgt]; exact hObj _, ?_⟩
    have hle : arr.obj 0 ≤ arr.obj 1 := leOfHom (arr.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    obtain ⟨k, hkMap, hkC⟩ := hMor hle
    have hArrEq : arr = ComposableArrows.mk₁ (homOfLE hle) :=
      CategoryTheory.Functor.ext (fun t ↦ by fin_cases t <;> rfl)
        (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hVal : q.app (op ⦋1⦌) e =
        SSet.yonedaEquiv ((catInfinity.edgeEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1))).symm k).val := by
      have hApp := congrArg (fun x ↦ (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app (op ⦋1⦌) x) hArrEq
      exact hApp.trans (ordinaryToSimplicialNerve_catInfinity_edge F (homOfLE hle) k hkMap)
    have hEdgeF : catInfinityOneSimplexFunctor (q.app (op ⦋1⦌) e) =
        eqToHom (congrArg Subtype.val hSrc) ≫ k ≫ eqToHom (congrArg Subtype.val hTgt.symm) := by
      have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := F.obj (arr.obj 0))
        (C₁' := F.obj (arr.obj 1)) rfl rfl (q.app (op ⦋1⦌) e) hSrc hTgt
      have hApply := congrArg (catInfinity.edgeEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1)))
        (Subtype.ext (hEq.trans (by rw [hVal, Equiv.symm_apply_apply])) :
          (catInfinity.edgeEquiv _ _).symm _ = (catInfinity.edgeEquiv _ _).symm _)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hApply
      have hCancel := congrArg (fun m ↦ eqToHom (congrArg Subtype.val hSrc) ≫ m ≫
        eqToHom (congrArg Subtype.val hTgt.symm)) hApply
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hCancel
    rw [hEdgeF]
    exact hom_of_eqToHom_both C (congrArg Subtype.val hSrc) (congrArg Subtype.val hTgt.symm) hkC
  refine ⟨Subcomplex.lift q (by
    rintro ⟨d⟩ _ ⟨x, rfl⟩
    apply isVertexEdgeDetermined_subcomplex C (q.app (op d) x)
    · intro v
      have hNat := NatTrans.naturality_apply q (SimplexCategory.const ⦋0⦌ d v).op x
      exact hNat ▸ hVert _
    · intro α
      have hNat := NatTrans.naturality_apply q α.op x
      exact hNat ▸ hEdge _), Subcomplex.lift_ι _ _⟩

/-! #### General `u`-small products in `C.subcomplex` -/

/-- For a replete subcategory `C` satisfying `SatisfiesSmallProductLimitCriterion`, the strict
product cone `largeCatInfinityProductCone F` of a `u`-small family in `C` lifts to a limit cone
in `C.subcomplex`. -/
theorem exists_isLimitDiagram_subcomplex_productCone (C : CatInfinitySubcategory.{u + 1})
    (hProd : SatisfiesSmallProductLimitCriterion.{u} C) {ι : Type u}
    (F : ULift.{u + 1} ι → SmallQuasicategory.{u + 1}) (hF : ∀ i, C.obj (F i).1) :
    ∃ q : simplicialLeftCone (nerve (Discrete (ULift.{u + 2} (ULift.{u + 1} ι)))) ⟶
        (C.subcomplex : SSet.{u + 2}),
      q ≫ C.subcomplex.ι = largeCatInfinityProductCone F ∧ IsLimitDiagram q := by
  let I := ULift.{u + 1} ι
  let J := ULift.{u + 2} I
  have : Small.{u} I := small_of_injective ULift.down_injective
  obtain ⟨hPobj, hPπ, hPdet⟩ :=
    hProd I (fun i ↦ (F i).1) (fun i ↦ (F i).2) hF
  let G := optionULiftDownFunctor I ⋙ largeCatInfinityProductFunctor F
  have hGObj (x : ProductConePoset J) : C.obj (G.obj x).1 := by
    cases x with
    | none => exact hPobj
    | some j => exact hF j.down
  have hGMor {x y : ProductConePoset J} (h : x ≤ y) : C.hom (productConeArrow F h) := by
    cases x with
    | none =>
      cases y with
      | none =>
        let : (G.obj none).1.Quasicategory := (G.obj none).2
        exact C.hom_id _ hPobj
      | some j => exact hPπ j.down
    | some j =>
      cases y with
      | none => exact (productConePoset_not_some_le_none h).elim
      | some k =>
        have hjk := productConePoset_some_eq h
        subst hjk
        let : (G.obj (some j)).1.Quasicategory := (G.obj (some j)).2
        exact C.hom_id _ (hF j.down)
  obtain ⟨qJ, hqJ⟩ := ordinaryPosetDiagram_factors_subcomplex C G hGObj
    (fun h ↦ ⟨productConeArrow F h, largeCatInfinityProductFunctor_map_eq F h, hGMor h⟩)
    (nerveLeftCone (productConeInPoset J))
  have hqJ : qJ ≫ C.subcomplex.ι = largeCatInfinityProductCone F := hqJ
  refine ⟨qJ, hqJ, ?_⟩
  let P : SmallQuasicategory.{u + 1} :=
    ⟨∏ᶜ (fun i : I ↦ (F i).1), quasicategory_pi_of_factors (fun i ↦ (F i).2)⟩
  have hPt : catInfinity.vertexEquiv (SSet.yonedaEquiv
      (simplicialLeftConePoint.app (nerve (Discrete J)) ≫ qJ ≫ C.subcomplex.ι)) = P := by
    rw [hqJ, largeCatInfinityProductCone_point, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply isLimitDiagram_subcomplex_of_detection C qJ
    (by rw [hqJ]; exact isLimitDiagram_largeCatInfinityProductCone F)
  intro Z hZ f hf
  let : Z.1.Quasicategory := Z.2
  apply hom_of_eqToHom_right C (congrArg Subtype.val hPt)
  apply (hPdet Z.1 hZ _).2
  intro i
  let k : (nerve (Discrete J)) _⦋0⦌ := nerveEquiv.symm (Discrete.mk (ULift.up i))
  have hfk := hf k
  have hEdgeEq : leftConeEdge (qJ ≫ C.subcomplex.ι) k =
      ((catInfinity.edgeEquiv P (F i)).symm (Limits.Pi.π (fun j : I ↦ (F j).1) i)).val := by
    rw [hqJ]
    exact largeCatInfinityProductCone_edge F k
  have hSrcEq : (largeCatInfinity.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv (leftConeEdge (qJ ≫ C.subcomplex.ι) k)) =
      SSet.yonedaEquiv (simplicialLeftConePoint.app (nerve (Discrete J)) ≫ qJ ≫ C.subcomplex.ι) := by
    rw [hEdgeEq, hqJ, largeCatInfinityProductCone_point]
    have h1 := ((catInfinity.edgeEquiv P (F i)).symm (Limits.Pi.π (fun j : I ↦ (F j).1) i)).property.1
    apply catInfinity.vertexEquiv.injective
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv ((catInfinity.edgeEquiv P (F i)).symm
        (Limits.Pi.π (fun j : I ↦ (F j).1) i)).val)) = P
    rw [← SSet.yonedaEquiv_naturality] at h1
    exact h1
  have hTgtEq : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2)
      (SSet.yonedaEquiv (leftConeEdge (qJ ≫ C.subcomplex.ι) k))) = F i := by
    rw [hEdgeEq]
    have h0 := ((catInfinity.edgeEquiv P (F i)).symm (Limits.Pi.π (fun j : I ↦ (F j).1) i)).property.2
    rw [← SSet.yonedaEquiv_naturality] at h0
    exact h0
  have hFComp : f ≫ eqToHom (congrArg Subtype.val hPt) ≫ Limits.Pi.π (fun j : I ↦ (F j).1) i =
      (f ≫ eqToHom (congrArg Subtype.val (congrArg catInfinity.vertexEquiv hSrcEq.symm)) ≫
        catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (qJ ≫ C.subcomplex.ι) k))) ≫
        eqToHom (congrArg Subtype.val hTgtEq) := by
    have hFun : catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (qJ ≫ C.subcomplex.ι) k)) =
        eqToHom (congrArg Subtype.val (congrArg catInfinity.vertexEquiv hSrcEq)) ≫
        eqToHom (congrArg Subtype.val hPt) ≫ Limits.Pi.π (fun j : I ↦ (F j).1) i ≫
        eqToHom (congrArg Subtype.val hTgtEq.symm) := by
      have hSymm := catInfinity_edgeEquiv_symm_eqToHom (C₀' := P) (C₁' := F i) rfl rfl
        (SSet.yonedaEquiv (leftConeEdge (qJ ≫ C.subcomplex.ι) k))
        ((congrArg catInfinity.vertexEquiv hSrcEq).trans hPt) hTgtEq
      rw [Equiv.symm_apply_apply] at hSymm
      have hInj := (catInfinity.edgeEquiv P (F i)).symm.injective (Subtype.ext (hSymm.trans hEdgeEq))
      have hRes := congrArg (fun m ↦
        eqToHom (congrArg Subtype.val (congrArg catInfinity.vertexEquiv hSrcEq)) ≫
        eqToHom (congrArg Subtype.val hPt) ≫ m ≫ eqToHom (congrArg Subtype.val hTgtEq.symm)) hInj
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hRes
    rw [hFun]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]
  rw [Category.assoc, hFComp]
  exact hom_of_eqToHom_right C (congrArg Subtype.val hTgtEq.symm)
    (by simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using hfk)

/-- Every `u`-small discrete diagram in `C.subcomplex` has a limit cone preserved by
`C.subcomplex.ι`. -/
theorem exists_preserved_smallProduct_subcomplex (C : CatInfinitySubcategory.{u + 1})
    (hProd : SatisfiesSmallProductLimitCriterion.{u} C)
    (A : Type (u + 2)) [Small.{u} A]
    (X : A → (C.subcomplex : SSet.{u + 2}) _⦋0⦌) :
    ∃ q : simplicialLeftCone (nerve (Discrete A)) ⟶ (C.subcomplex : SSet.{u + 2}),
      simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ q = discreteDiagram X ∧
        IsLimitDiagram q ∧ IsLimitDiagram (q ≫ C.subcomplex.ι) := by
  let e : A ≃ ULift.{u + 2} (ULift.{u + 1} (Shrink.{u} A)) :=
    (equivShrink.{u} A).trans (Equiv.ulift.symm.trans Equiv.ulift.symm)
  let I := ULift.{u + 1} (Shrink.{u} A)
  let J := ULift.{u + 2} I
  let eCat : Discrete A ≌ Discrete J := Discrete.equivalence e
  let eNerve : nerve (Discrete A) ≅ nerve (Discrete J) :=
    { hom := nerveMap eCat.functor
      inv := nerveMap eCat.inverse
      hom_inv_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro c
        apply nerve.ext_of_isThin (C := Discrete A)
        funext i; exact Discrete.ext (e.symm_apply_apply (c.obj i).as)
      inv_hom_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro c
        apply nerve.ext_of_isThin (C := Discrete J)
        funext i; exact Discrete.ext (e.apply_symm_apply (c.obj i).as) }
  let F : I → SmallQuasicategory.{u + 1} := fun i ↦
    catInfinity.vertexEquiv (C.subcomplex.ι.app (op ⦋0⦌) (X (e.symm (ULift.up i))))
  have hF : ∀ i, C.obj (F i).1 := fun i ↦
    (C.mem_subcomplex_vertex_iff _).1 (X (e.symm (ULift.up i))).property
  obtain ⟨qJ, hqJ, hqJlim⟩ := exists_isLimitDiagram_subcomplex_productCone C hProd F hF
  let qA : simplicialLeftCone (nerve (Discrete A)) ⟶ (C.subcomplex : SSet.{u + 2}) :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫ qJ
  have hqAIota : qA ≫ C.subcomplex.ι =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫
        largeCatInfinityProductCone F := by
    dsimp only [qA]; rw [Category.assoc, hqJ]
  have hBase : simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ qA = discreteDiagram X := by
    apply (cancel_mono C.subcomplex.ι).1
    rw [Category.assoc, hqAIota]
    change (simplicialJoinInr (Δ[0] : SSet.{u + 2}) (nerve (Discrete A)) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom)) ≫
      largeCatInfinityProductCone F = _
    rw [simplicialJoinInr_naturality, Category.assoc]
    change eNerve.hom ≫ simplicialLeftConeDiagram.app (nerve (Discrete J)) ≫
      largeCatInfinityProductCone F = _
    rw [largeCatInfinityProductCone_diagram]
    apply (cancel_epi (discreteNerveIsoCoproduct A).inv).1
    apply Sigma.hom_ext; intro a
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc (Sigma.ι _ a),
      discreteNerveIsoCoproduct_inv_comp_ι, ← Category.assoc (discreteNerveVertex A a),
      discreteNerveVertex_comp_discreteDiagram]
    have hV : discreteNerveVertex A a ≫ eNerve.hom = discreteNerveVertex J (e a) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp]; exact ComposableArrows.ext₀ rfl
    rw [hV, discreteNerveVertex_comp_discreteDiagram]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    dsimp only [F]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨qA, hBase, (isLimitDiagram_precomp_iso_iff eNerve qJ).2 hqJlim, ?_⟩
  rw [hqAIota]
  exact (isLimitDiagram_precomp_iso_iff eNerve (largeCatInfinityProductCone F)).2
    (isLimitDiagram_largeCatInfinityProductCone F)

/-- `C.subcomplex` admits all `u`-small products whenever `C` satisfies
`SatisfiesSmallProductLimitCriterion`. -/
theorem admitsSmallProducts_subcomplex (C : CatInfinitySubcategory.{u + 1})
    (hProd : SatisfiesSmallProductLimitCriterion.{u} C) :
    AdmitsSmallProducts.{u, u + 2} (C.subcomplex : SSet.{u + 2}) := fun A _ X ↦ by
  obtain ⟨q, hBase, hLim, _⟩ := exists_preserved_smallProduct_subcomplex C hProd A X
  exact ⟨q, hBase, hLim⟩

/-- The inclusion `C.subcomplex.ι : C.subcomplex ⟶ largeCatInfinity.{u}` preserves all `u`-small
products whenever `C` satisfies `SatisfiesSmallProductLimitCriterion`. -/
theorem preservesSmallProducts_subcomplex_ι (C : CatInfinitySubcategory.{u + 1})
    (hProd : SatisfiesSmallProductLimitCriterion.{u} C) :
    PreservesSmallProducts.{u, u + 2} C.subcomplex.ι := fun A _ q hq ↦ by
  let : (C.subcomplex : SSet.{u + 2}).Quasicategory := C.quasicategory_subcomplex
  let X : A → (C.subcomplex : SSet.{u + 2}) _⦋0⦌ := fun a ↦
    SSet.yonedaEquiv (discreteNerveVertex A a ≫ simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ q)
  have hBaseEq : simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ q = discreteDiagram X := by
    apply (cancel_epi (discreteNerveIsoCoproduct A).inv).1
    apply Sigma.hom_ext; intro a
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc (Sigma.ι _ a),
      discreteNerveIsoCoproduct_inv_comp_ι, discreteNerveVertex_comp_discreteDiagram]
    dsimp only [X]
    rw [Category.assoc, Equiv.symm_apply_apply]
  obtain ⟨q₁, hBase₁, hLim₁, hLim₁Iota⟩ := exists_preserved_smallProduct_subcomplex C hProd A X
  exact isLimitDiagram_postcomp_of_exists_preserved_limit C.subcomplex.ι
    (hBase₁.trans hBaseEq.symm) hLim₁ hq hLim₁Iota

/-! #### General pullbacks in `C.subcomplex` -/

private theorem isIso_subcomplex_edge_of_categoricalEquivalence (C : CatInfinitySubcategory.{u + 1})
    {A B : SmallQuasicategory.{u + 1}} (hA : C.obj A.1) (hB : C.obj B.1)
    {e : A.1 ⟶ B.1} (he : SSet.categoricalEquivalences e)
    (eC : (C.subcomplex : SSet.{u + 2}) _⦋1⦌)
    (heC : C.subcomplex.ι.app (op ⦋1⦌) eC =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm e).val) :
    IsIso (HomotopyCategory.homMk (Edge.mk' eC)) := by
  let : A.1.Quasicategory := A.2
  let : B.1.Quasicategory := B.2
  let : (C.subcomplex : SSet.{u + 2}).Quasicategory := C.quasicategory_subcomplex
  obtain ⟨s, hs₁, hs₂⟩ := exists_homotopyInverse he
  have hsCat : SSet.categoricalEquivalences s :=
    (categoricalEquivalences_iff_exists_inverse s).2
      ⟨e, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hs₂,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hs₁⟩
  obtain ⟨σ₁, hσ₁₂, hσ₁₀, hσ₁₁⟩ := exists_catInfinity_twoSimplex_of_areHomotopic hs₁.symm
  obtain ⟨σ₂, hσ₂₂, hσ₂₀, hσ₂₁⟩ := exists_catInfinity_twoSimplex_of_areHomotopic hs₂.symm
  have hMemEdge (P Q : SmallQuasicategory.{u + 1}) (hP : C.obj P.1) (hQ : C.obj Q.1)
      (k : P.1 ⟶ Q.1) (hk : C.hom k) :
      SSet.yonedaEquiv ((catInfinity.edgeEquiv P Q).symm k).val ∈ C.subcomplex.obj (op ⦋1⦌) := by
    rw [mem_subcomplex_edge_iff_oneSimplex]
    have hSrc : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2)
        (SSet.yonedaEquiv ((catInfinity.edgeEquiv P Q).symm k).val)) = P := by
      rw [delta_yonedaEquiv]; exact ((catInfinity.edgeEquiv P Q).symm k).property.1
    have hTgt : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2)
        (SSet.yonedaEquiv ((catInfinity.edgeEquiv P Q).symm k).val)) = Q := by
      rw [delta_yonedaEquiv]; exact ((catInfinity.edgeEquiv P Q).symm k).property.2
    refine ⟨by rw [hSrc]; exact hP, by rw [hTgt]; exact hQ, ?_⟩
    have hEdge := catInfinity_edgeEquiv_symm_eqToHom (C₀' := P) (C₁' := Q) rfl rfl
      (SSet.yonedaEquiv ((catInfinity.edgeEquiv P Q).symm k).val) hSrc hTgt
    have hEq := congrArg (catInfinity.edgeEquiv P Q)
      (Subtype.ext (hEdge.trans (Equiv.symm_apply_apply SSet.yonedaEquiv _)) :
        (catInfinity.edgeEquiv P Q).symm _ = (catInfinity.edgeEquiv P Q).symm k)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hEq
    have hK :
        catInfinityOneSimplexFunctor (SSet.yonedaEquiv ((catInfinity.edgeEquiv P Q).symm k).val) =
        eqToHom (congrArg Subtype.val hSrc) ≫ k ≫ eqToHom (congrArg Subtype.val hTgt.symm) := by
      have hCancel := congrArg (fun m ↦ eqToHom (congrArg Subtype.val hSrc) ≫ m ≫
        eqToHom (congrArg Subtype.val hTgt.symm)) hEq
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hCancel
    rw [hK]
    exact hom_of_eqToHom_both C (congrArg Subtype.val hSrc) (congrArg Subtype.val hTgt.symm) hk
  have hMem2 {P Q R : SmallQuasicategory.{u + 1}} (hP : C.obj P.1) (hQ : C.obj Q.1) (hR : C.obj R.1)
      {f : P.1 ⟶ Q.1} {g : Q.1 ⟶ R.1} {h : P.1 ⟶ R.1}
      (hf : C.hom f) (hg : C.hom g) (hh : C.hom h)
      (σ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
      (h2 : stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv P Q).symm f).val)
      (h0 : stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv Q R).symm g).val)
      (h1 : stdSimplex.δ (1 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv P R).symm h).val) :
      SSet.yonedaEquiv σ ∈ C.subcomplex.obj (op ⦋2⦌) := by
    have hVert2 (v : Fin 3) :
        (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ v).op (SSet.yonedaEquiv σ) ∈
          C.subcomplex.obj (op ⦋0⦌) := by
      rw [C.mem_subcomplex_vertex_iff, SSet.yonedaEquiv_naturality]
      fin_cases v
      · have hEq : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
        change C.obj (catInfinity.vertexEquiv
          (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ≫ σ))).1
        rw [hEq, Category.assoc, h2]
        have hV := ((catInfinity.edgeEquiv P Q).symm f).property.1
        erw [hV]; exact hP
      · have hEq : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
        change C.obj (catInfinity.vertexEquiv
          (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫ σ))).1
        rw [hEq, Category.assoc, h2]
        have hV := ((catInfinity.edgeEquiv P Q).symm f).property.2
        erw [hV]; exact hQ
      · have hEq : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
        change C.obj (catInfinity.vertexEquiv
          (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ σ))).1
        rw [hEq, Category.assoc, h0]
        have hV := ((catInfinity.edgeEquiv Q R).symm g).property.2
        erw [hV]; exact hR
    apply isVertexEdgeDetermined_subcomplex C (SSet.yonedaEquiv σ) hVert2
    intro α
    have hDegOrFace :
        (∃ v : Fin 3, α = SimplexCategory.const ⦋1⦌ ⦋2⦌ v) ∨
        α = SimplexCategory.δ (2 : Fin 3) ∨
        α = SimplexCategory.δ (0 : Fin 3) ∨
        α = SimplexCategory.δ (1 : Fin 3) := by
      have h01 := α.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
      generalize ha0 : α.toOrderHom 0 = a0 at h01
      generalize ha1 : α.toOrderHom 1 = a1 at h01
      fin_cases a0 <;> fin_cases a1
      · exact Or.inl ⟨0, by ext i; fin_cases i <;> simp [ha0, ha1]⟩
      · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [ha0, ha1]; rfl; rfl))
      · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [ha0, ha1]; rfl; rfl)))
      · exact absurd h01 (by decide)
      · exact Or.inl ⟨1, by ext i; fin_cases i <;> simp [ha0, ha1]⟩
      · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [ha0, ha1]; rfl; rfl)))
      · exact absurd h01 (by decide)
      · exact absurd h01 (by decide)
      · exact Or.inl ⟨2, by ext i; fin_cases i <;> simp [ha0, ha1]⟩
    rcases hDegOrFace with ⟨v, rfl⟩ | rfl | rfl | rfl
    · have hFactor : SimplexCategory.const ⦋1⦌ ⦋2⦌ v =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ v := by
        ext i; rfl
      rw [hFactor, op_comp, (largeCatInfinity.{u}).map_comp]
      exact C.subcomplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (hVert2 v)
    · rw [SSet.yonedaEquiv_naturality]
      change SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ) ∈ C.subcomplex.obj (op ⦋1⦌)
      rw [h2]; exact hMemEdge P Q hP hQ f hf
    · rw [SSet.yonedaEquiv_naturality]
      change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ) ∈ C.subcomplex.obj (op ⦋1⦌)
      rw [h0]; exact hMemEdge Q R hQ hR g hg
    · rw [SSet.yonedaEquiv_naturality]
      change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ) ∈ C.subcomplex.obj (op ⦋1⦌)
      rw [h1]; exact hMemEdge P R hP hR h hh
  let sC : (C.subcomplex : SSet.{u + 2}) _⦋1⦌ :=
    ⟨SSet.yonedaEquiv ((catInfinity.edgeEquiv B A).symm s).val,
      hMemEdge B A hB hA s (C.hom_of_categoricalEquivalence hB hA hsCat)⟩
  let σ₁C : (C.subcomplex : SSet.{u + 2}) _⦋2⦌ :=
    ⟨SSet.yonedaEquiv σ₁, hMem2 hA hB hA (C.hom_of_categoricalEquivalence hA hB he)
      (C.hom_of_categoricalEquivalence hB hA hsCat) (C.hom_id A.1 hA) σ₁ hσ₁₂ hσ₁₀ hσ₁₁⟩
  let σ₂C : (C.subcomplex : SSet.{u + 2}) _⦋2⦌ :=
    ⟨SSet.yonedaEquiv σ₂, hMem2 hB hA hB (C.hom_of_categoricalEquivalence hB hA hsCat)
      (C.hom_of_categoricalEquivalence hA hB he) (C.hom_id B.1 hB) σ₂ hσ₂₂ hσ₂₀ hσ₂₁⟩
  have hSrc (P Q : SmallQuasicategory.{u + 1}) (k : P.1 ⟶ Q.1) :
      (largeCatInfinity.{u}).δ (1 : Fin 2)
        (SSet.yonedaEquiv ((catInfinity.edgeEquiv P Q).symm k).val) =
        catInfinity.vertexEquiv.symm P := by
    rw [delta_yonedaEquiv]; apply catInfinity.vertexEquiv.injective
    rw [Equiv.apply_symm_apply]; exact ((catInfinity.edgeEquiv P Q).symm k).property.1
  have hTgt (P Q : SmallQuasicategory.{u + 1}) (k : P.1 ⟶ Q.1) :
      (largeCatInfinity.{u}).δ (0 : Fin 2)
        (SSet.yonedaEquiv ((catInfinity.edgeEquiv P Q).symm k).val) =
        catInfinity.vertexEquiv.symm Q := by
    rw [delta_yonedaEquiv]; apply catInfinity.vertexEquiv.injective
    rw [Equiv.apply_symm_apply]; exact ((catInfinity.edgeEquiv P Q).symm k).property.2
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  refine ⟨⟨Edge.mk sC
      (Subtype.ext ((hSrc B A s).trans ((hTgt A B e).symm.trans (congrArg _ heC.symm))))
      (Subtype.ext ((hTgt B A s).trans ((hSrc A B e).symm.trans (congrArg _ heC.symm)))),
    Edge.CompStruct.mk σ₁C
      (Subtype.ext (by change (largeCatInfinity.{u}).δ 2 (SSet.yonedaEquiv σ₁) = eC.1
                       rw [delta_yonedaEquiv, hσ₁₂, ← heC]; rfl))
      (Subtype.ext (by change (largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv σ₁) = sC.1
                       rw [delta_yonedaEquiv, hσ₁₀]))
      (Subtype.ext (by change (largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv σ₁) =
                         (Edge.id ((C.subcomplex : SSet.{u + 2}).δ 1 eC)).edge.1
                       rw [delta_yonedaEquiv, hσ₁₁, catInfinity_edgeEquiv_symm_id A,
                         ← edge_id_eq_yonedaEquiv_const]
                       exact congrArg (fun x ↦ (Edge.id x).edge)
                         ((hSrc A B e).symm.trans (congrArg _ heC.symm)))),
    Edge.CompStruct.mk σ₂C
      (Subtype.ext (by change (largeCatInfinity.{u}).δ 2 (SSet.yonedaEquiv σ₂) = sC.1
                       rw [delta_yonedaEquiv, hσ₂₂]))
      (Subtype.ext (by change (largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv σ₂) = eC.1
                       rw [delta_yonedaEquiv, hσ₂₀, ← heC]; rfl))
      (Subtype.ext (by change (largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv σ₂) =
                         (Edge.id ((C.subcomplex : SSet.{u + 2}).δ 0 eC)).edge.1
                       rw [delta_yonedaEquiv, hσ₂₁, catInfinity_edgeEquiv_symm_id B,
                         ← edge_id_eq_yonedaEquiv_const]
                       exact congrArg (fun x ↦ (Edge.id x).edge)
                         ((hTgt A B e).symm.trans (congrArg _ heC.symm))))⟩⟩

private theorem largeCatInfinityPullbackCone_factors_subcomplex
    (C : CatInfinitySubcategory.{u + 1})
    (hPb : C.SatisfiesHomotopyPullbackLimitCriterion)
    {X B Y : SmallQuasicategory.{u + 1}}
    (hX : C.obj X.1) (hB : C.obj B.1) (hY : C.obj Y.1)
    (p : X.1 ⟶ Y.1) (q : B.1 ⟶ Y.1)
    (hp : SSet.categoricalFibrations p) (hpC : C.hom p) (hqC : C.hom q) :
    ∃ qC : simplicialLeftCone (Λ[2, 2] : SSet.{u + 2}) ⟶ (C.subcomplex : SSet.{u + 2}),
      qC ≫ C.subcomplex.ι = largeCatInfinityPullbackCone p q hp ∧ IsLimitDiagram qC := by
  let : X.1.Quasicategory := X.2
  let : B.1.Quasicategory := B.2
  let : Y.1.Quasicategory := Y.2
  let : (pullback p q).Quasicategory := quasicategory_pullback_of_categoricalFibration p q hp
  obtain ⟨hPobj, hFstC, hSndC, hPdet⟩ :=
    hPb (isJoyalHomotopyCartesian_pullback_of_categoricalFibration p q hp) hX hB hY hpC hqC
  let F := largeCatInfinityPullbackFunctor p q hp
  have hObj (a : SquarePoset.{u + 2}) : C.obj (F.obj a).1 := by
    rcases a with ⟨⟨a₁, a₂⟩⟩
    fin_cases a₁ <;> fin_cases a₂
    · exact hPobj
    · exact hB
    · exact hX
    · exact hY
  have hMap {a b : SquarePoset.{u + 2}} (h : a ≤ b) :
      C.hom (pullbackSquareMap p q hp h) := by
    rcases a with ⟨⟨a₁, a₂⟩⟩
    rcases b with ⟨⟨b₁, b₂⟩⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      first
      | exact (not_le_squarePoset (by decide) h).elim
      | exact (by dsimp [pullbackSquareMap, pullbackSquareObj]; exact C.hom_id _ hPobj)
      | exact (by dsimp [pullbackSquareMap, pullbackSquareObj]; exact C.hom_id _ hX)
      | exact (by dsimp [pullbackSquareMap, pullbackSquareObj]; exact C.hom_id _ hB)
      | exact (by dsimp [pullbackSquareMap, pullbackSquareObj]; exact C.hom_id _ hY)
      | exact hFstC
      | exact hSndC
      | exact hpC
      | exact hqC
      | exact (by dsimp [pullbackSquareMap, pullbackSquareObj]; exact C.hom_comp hPobj hX hY hFstC hpC)
  obtain ⟨qC, hqCι⟩ := ordinaryPosetDiagram_factors_subcomplex C F hObj
    (fun h ↦ ⟨pullbackSquareMap p q hp h, rfl, hMap h⟩) squareConeChart.{u + 2}
  refine ⟨qC, hqCι, ?_⟩
  let P : SmallQuasicategory.{u + 1} := ⟨pullback p q, inferInstance⟩
  have hPt : catInfinity.vertexEquiv (SSet.yonedaEquiv
      (simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u + 2}) ≫ qC ≫ C.subcomplex.ι)) = P := by
    rw [hqCι]
    change catInfinity.vertexEquiv (SSet.yonedaEquiv
      ((simplicialLeftConePoint.app _ ≫ squareConeChart.{u + 2}) ≫
        nerveMap F ≫ ordinaryToSimplicialNerve _)) = P
    rw [squareConeChart_apex]
    exact (coherentNerveVertexEquiv_eval _).trans
      (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
  apply isLimitDiagram_subcomplex_of_detection C qC
    (by rw [hqCι]; exact isLimitDiagram_largeCatInfinityPullbackCone p q hp)
  intro Z hZ f hf
  let : Z.1.Quasicategory := Z.2
  apply hom_of_eqToHom_right C (congrArg Subtype.val hPt)
  apply (hPdet Z.1 hZ _).2
  have hConeProj (v : (Λ[2, 2] : SSet.{u + 2}) _⦋0⦌) (a : SquarePoset.{u + 2})
      (hv : (squareConeChart.{u + 2}.app (op ⦋0⦌)
        ((simplicialLeftConeDiagram.app _).app (op ⦋0⦌) v)).obj 0 = a)
      (hle : (⟨(0, 0)⟩ : SquarePoset.{u + 2}) ≤ a) :
      C.hom (f ≫ eqToHom (congrArg Subtype.val hPt) ≫ pullbackSquareMap p q hp hle) := by
    have hfv := hf v
    let rawEdge : (Δ[1] : SSet.{u + 2}) ⟶ simplicialLeftCone (Λ[2, 2] : SSet.{u + 2}) :=
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm v)
    have hEdgeArr : squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge) =
        ComposableArrows.mk₁ (homOfLE hle) := by
      refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases t
      · have hSrcEdge : stdSimplex.δ (1 : Fin 2) ≫ rawEdge =
            simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u + 2}) := by
          dsimp only [rawEdge]
          rw [← Category.assoc, stdSimplex_δ_one_joinStdIso_inv,
            simplicialJoinInl_naturality, Category.id_comp]; rfl
        have hApp0 : (squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge)).obj 0 =
            (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rawEdge ≫ squareConeChart.{u + 2})).obj 0 := by
          rw [← SSet.yonedaEquiv_comp, ← delta_yonedaEquiv]; rfl
        change (squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge)).obj 0 = _
        rw [hApp0, ← Category.assoc, hSrcEdge, squareConeChart_apex]; rfl
      · have hTgtEdge : stdSimplex.δ (0 : Fin 2) ≫ rawEdge =
            SSet.yonedaEquiv.symm v ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) := by
          dsimp only [rawEdge]
          rw [← Category.assoc, stdSimplex_δ_zero_joinStdIso_inv,
            simplicialJoinInr_naturality]; rfl
        have hApp1 : (squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge)).obj 1 =
            (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ rawEdge ≫ squareConeChart.{u + 2})).obj 0 := by
          rw [← SSet.yonedaEquiv_comp, ← delta_yonedaEquiv]; rfl
        change (squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge)).obj 1 = _
        rw [hApp1, ← Category.assoc, hTgtEdge, Category.assoc, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply]
        exact hv
    have hEdgeVal : SSet.yonedaEquiv (leftConeEdge (qC ≫ C.subcomplex.ι) v) =
        SSet.yonedaEquiv ((catInfinity.edgeEquiv P (F.obj a)).symm (pullbackSquareMap p q hp hle)).val := by
      have hFactor : leftConeEdge (qC ≫ C.subcomplex.ι) v =
          rawEdge ≫ squareConeChart.{u + 2} ≫ nerveMap F ≫ ordinaryToSimplicialNerve _ := by
        dsimp only [leftConeEdge, rawEdge]
        simp only [Category.assoc, hqCι]
        rfl
      rw [hFactor, SSet.yonedaEquiv_comp]
      change (nerveMap F ≫ ordinaryToSimplicialNerve _).app (op ⦋1⦌)
        (squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge)) = _
      have hApp := congrArg (fun x ↦ (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app (op ⦋1⦌) x) hEdgeArr
      exact hApp.trans (ordinaryToSimplicialNerve_catInfinity_edge F (homOfLE hle)
        (pullbackSquareMap p q hp hle) rfl)
    have hSrcEq : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2)
        (SSet.yonedaEquiv (leftConeEdge (qC ≫ C.subcomplex.ι) v))) = P := by
      rw [hEdgeVal, delta_yonedaEquiv]
      exact ((catInfinity.edgeEquiv P (F.obj a)).symm (pullbackSquareMap p q hp hle)).property.1
    have hTgtEq : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2)
        (SSet.yonedaEquiv (leftConeEdge (qC ≫ C.subcomplex.ι) v))) = F.obj a := by
      rw [hEdgeVal, delta_yonedaEquiv]
      exact ((catInfinity.edgeEquiv P (F.obj a)).symm (pullbackSquareMap p q hp hle)).property.2
    have hEdgeF :
        catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (qC ≫ C.subcomplex.ι) v)) =
        eqToHom (congrArg Subtype.val hSrcEq) ≫ pullbackSquareMap p q hp hle ≫
          eqToHom (congrArg Subtype.val hTgtEq.symm) := by
      have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := P) (C₁' := F.obj a) rfl rfl
        (SSet.yonedaEquiv (leftConeEdge (qC ≫ C.subcomplex.ι) v)) hSrcEq hTgtEq
      have hApply := congrArg (catInfinity.edgeEquiv P (F.obj a))
        (Subtype.ext (hEq.trans (by rw [hEdgeVal, Equiv.symm_apply_apply])) :
          (catInfinity.edgeEquiv P (F.obj a)).symm _ = (catInfinity.edgeEquiv P (F.obj a)).symm _)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hApply
      have hCancel := congrArg (fun m ↦ eqToHom (congrArg Subtype.val hSrcEq) ≫ m ≫
        eqToHom (congrArg Subtype.val hTgtEq.symm)) hApply
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hCancel
    have hComp : f ≫ eqToHom (congrArg Subtype.val hPt) ≫ pullbackSquareMap p q hp hle =
        (f ≫ eqToHom (congrArg (fun x ↦ (catInfinity.vertexEquiv x).1)
          (catInfinity.vertexEquiv.injective (hPt.trans hSrcEq.symm))) ≫
          catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (qC ≫ C.subcomplex.ι) v))) ≫
          eqToHom (congrArg Subtype.val hTgtEq) := by
      rw [hEdgeF]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [hComp]
    simpa only [eqToHom_refl, Category.id_comp] using
      hom_of_eqToHom_both C rfl (congrArg Subtype.val hTgtEq) hfv
  constructor
  · rw [Category.assoc]
    exact hConeProj ⟨stdSimplex.obj₀Equiv.symm 0, by
        rw [horn_obj]; intro h
        have h1 : (1 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom
            (stdSimplex.obj₀Equiv.symm (0 : Fin 3))) ∪ {2} := by rw [h]; trivial
        rcases h1 with ⟨i, hi⟩ | h2
        · fin_cases i; exact absurd hi (by decide)
        · exact absurd h2 (by decide)⟩
      ⟨(1, 0)⟩
      (by
        change ((simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) ≫
          squareConeChart.{u + 2}).app (op ⦋0⦌) _).obj 0 = _
        rw [squareConeChart_base]; rfl)
      (ULift.up_le.{0, u + 2}.2 (by decide))
  · rw [Category.assoc]
    exact hConeProj ⟨stdSimplex.obj₀Equiv.symm 1, by
        rw [horn_obj]; intro h
        have h0 : (0 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom
            (stdSimplex.obj₀Equiv.symm (1 : Fin 3))) ∪ {2} := by rw [h]; trivial
        rcases h0 with ⟨i, hi⟩ | h2
        · fin_cases i; exact absurd hi (by decide)
        · exact absurd h2 (by decide)⟩
      ⟨(0, 1)⟩
      (by
        change ((simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) ≫
          squareConeChart.{u + 2}).app (op ⦋0⦌) _).obj 0 = _
        rw [squareConeChart_base]; rfl)
      (ULift.up_le.{0, u + 2}.2 (by decide))

private theorem isEquivalenceCylinder_cospanCyl_subcomplex (C : CatInfinitySubcategory.{u + 1})
    {X X' B Y : SmallQuasicategory.{u + 1}}
    (hX : C.obj X.1) (hX' : C.obj X'.1) (hB : C.obj B.1) (hY : C.obj Y.1)
    (p : X.1 ⟶ Y.1) (p' : X'.1 ⟶ Y.1) (q : B.1 ⟶ Y.1) (i : X.1 ⟶ X'.1) (hi : i ≫ p' = p)
    (hiCat : SSet.categoricalEquivalences i)
    (HC : (Λ[2, 2] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ (C.subcomplex : SSet.{u + 2}))
    (hHCι : HC ≫ C.subcomplex.ι =
      horn22CylinderIsoNerve.{u + 2}.hom ≫
        nerveMap (cospanCylFunctor (X := X) (X' := X') (B := B) (Y := Y) p p' q i hi) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})) :
    IsEquivalenceCylinder HC := by
  let : (C.subcomplex : SSet.{u + 2}).Quasicategory := C.quasicategory_subcomplex
  let G := cospanCylFunctor (X := X) (X' := X') (B := B) (Y := Y) p p' q i hi
  let H₀ : (Λ[2, 2] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
    horn22CylinderIsoNerve.{u + 2}.hom ≫ nerveMap G ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
  apply (isEquivalenceCylinder_iff HC).2
  rintro ⟨x, hx⟩
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  have hCylVal (j : Fin 3) (hj : stdSimplex.obj₀Equiv.symm j ∈ (horn 2 (2 : Fin 3)).obj (op ⦋0⦌)) :
      C.subcomplex.ι.app (op ⦋1⦌) (cylinderEdge HC ⟨stdSimplex.obj₀Equiv.symm j, hj⟩) =
      cylinderEdge H₀ ⟨stdSimplex.obj₀Equiv.symm j, hj⟩ := by
    rw [← cylinderEdge_comp, hHCι]
  fin_cases k
  · change IsIso (HomotopyCategory.homMk (Edge.mk' (cylinderEdge HC ⟨stdSimplex.obj₀Equiv.symm 0, hx⟩)))
    apply isIso_subcomplex_edge_of_categoricalEquivalence C hX hX' hiCat
    rw [hCylVal 0 hx]
    dsimp only [H₀]
    rw [cylinderEdge_comp]
    let f₀ : (⟨⟨⟨(1, 0), by decide⟩⟩, 0⟩ : CospanCylPoset.{u + 2}) ⟶ ⟨⟨⟨(1, 0), by decide⟩⟩, 1⟩ :=
      homOfLE ⟨ULift.up_le.{0, u + 2}.2 (by decide), by decide⟩
    have hArr' : cylinderEdge horn22CylinderIsoNerve.{u + 2}.hom ⟨stdSimplex.obj₀Equiv.symm 0, hx⟩ =
        ComposableArrows.mk₁ f₀ := by
      refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases t <;> rfl
    rw [hArr']; exact ordinaryToSimplicialNerve_catInfinity_edge G f₀ i rfl
  · change IsIso (HomotopyCategory.homMk (Edge.mk' (cylinderEdge HC ⟨stdSimplex.obj₀Equiv.symm 1, hx⟩)))
    apply isIso_subcomplex_edge_of_categoricalEquivalence C hB hB (SSet.categoricalEquivalences.id_mem B.1)
    rw [hCylVal 1 hx]
    dsimp only [H₀]
    rw [cylinderEdge_comp]
    let f₁ : (⟨⟨⟨(0, 1), by decide⟩⟩, 0⟩ : CospanCylPoset.{u + 2}) ⟶ ⟨⟨⟨(0, 1), by decide⟩⟩, 1⟩ :=
      homOfLE ⟨ULift.up_le.{0, u + 2}.2 (by decide), by decide⟩
    have hArr' : cylinderEdge horn22CylinderIsoNerve.{u + 2}.hom ⟨stdSimplex.obj₀Equiv.symm 1, hx⟩ =
        ComposableArrows.mk₁ f₁ := by
      refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases t <;> rfl
    rw [hArr']; exact ordinaryToSimplicialNerve_catInfinity_edge G f₁ (𝟙 B.1) rfl
  · change IsIso (HomotopyCategory.homMk (Edge.mk' (cylinderEdge HC ⟨stdSimplex.obj₀Equiv.symm 2, hx⟩)))
    apply isIso_subcomplex_edge_of_categoricalEquivalence C hY hY (SSet.categoricalEquivalences.id_mem Y.1)
    rw [hCylVal 2 hx]
    dsimp only [H₀]
    rw [cylinderEdge_comp]
    let f₂ : (⟨⟨⟨(1, 1), by decide⟩⟩, 0⟩ : CospanCylPoset.{u + 2}) ⟶ ⟨⟨⟨(1, 1), by decide⟩⟩, 1⟩ :=
      homOfLE ⟨ULift.up_le.{0, u + 2}.2 (by decide), by decide⟩
    have hArr' : cylinderEdge horn22CylinderIsoNerve.{u + 2}.hom ⟨stdSimplex.obj₀Equiv.symm 2, hx⟩ =
        ComposableArrows.mk₁ f₂ := by
      refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases t <;> rfl
    rw [hArr']; exact ordinaryToSimplicialNerve_catInfinity_edge G f₂ (𝟙 Y.1) rfl

/-- Every cospan in `C.subcomplex` has a pullback cone in `C.subcomplex` preserved by
`C.subcomplex.ι`, whenever `C` satisfies `SatisfiesHomotopyPullbackLimitCriterion`. -/
theorem exists_preserved_pullback_subcomplex (C : CatInfinitySubcategory.{u + 1})
    (hPb : C.SatisfiesHomotopyPullbackLimitCriterion)
    (d : (Λ[2, 2] : SSet.{u + 2}) ⟶ (C.subcomplex : SSet.{u + 2})) :
    ∃ q : simplicialLeftCone (Λ[2, 2] : SSet.{u + 2}) ⟶ (C.subcomplex : SSet.{u + 2}),
      simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) ≫ q = d ∧
        IsLimitDiagram q ∧ IsLimitDiagram (q ≫ C.subcomplex.ι) := by
  let : (C.subcomplex : SSet.{u + 2}).Quasicategory := C.quasicategory_subcomplex
  let d₀ := d ≫ C.subcomplex.ι
  let e₀₂ := horn₂₂.ι₀₂ ≫ d₀
  let e₁₂ := horn₂₂.ι₁₂ ≫ d₀
  let X : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv
    ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e₀₂))
  let B : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv
    ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e₁₂))
  let Y : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv
    ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e₀₂))
  have hY : catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e₁₂)) = Y :=
    congrArg catInfinity.vertexEquiv (by
      rw [delta_yonedaEquiv, delta_yonedaEquiv]
      exact congrArg SSet.yonedaEquiv (horn₂₂.isPushout.w_assoc d₀).symm)
  let p : X.1 ⟶ Y.1 := catInfinityOneSimplexFunctor (SSet.yonedaEquiv e₀₂)
  let q : B.1 ⟶ Y.1 := catInfinityOneSimplexFunctor (SSet.yonedaEquiv e₁₂) ≫
    eqToHom (congrArg Subtype.val hY)
  have h₀₂ : SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ d₀) =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv X Y).symm p).val := by
    have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := X) (C₁' := Y) rfl rfl
      (SSet.yonedaEquiv e₀₂) rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
    exact (congrArg SSet.yonedaEquiv (hEq.trans (Equiv.symm_apply_apply SSet.yonedaEquiv e₀₂))).symm
  have h₁₂ : SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ d₀) =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv B Y).symm q).val := by
    have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := B) (C₁' := Y) rfl rfl
      (SSet.yonedaEquiv e₁₂) rfl hY
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
    exact (congrArg SSet.yonedaEquiv (hEq.trans (Equiv.symm_apply_apply SSet.yonedaEquiv e₁₂))).symm
  have hMem₀₂ : SSet.yonedaEquiv e₀₂ ∈ C.subcomplex.obj (op ⦋1⦌) := by
    have : e₀₂ = (horn₂₂.ι₀₂ ≫ d) ≫ C.subcomplex.ι := (Category.assoc _ _ _).symm
    rw [this, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ d)).property
  have hMem₁₂ : SSet.yonedaEquiv e₁₂ ∈ C.subcomplex.obj (op ⦋1⦌) := by
    have : e₁₂ = (horn₂₂.ι₁₂ ≫ d) ≫ C.subcomplex.ι := (Category.assoc _ _ _).symm
    rw [this, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ d)).property
  obtain ⟨hX, hYC, hpC⟩ := (mem_subcomplex_edge_iff_oneSimplex C _).1 hMem₀₂
  obtain ⟨hB, _, hqC₀⟩ := (mem_subcomplex_edge_iff_oneSimplex C _).1 hMem₁₂
  have hqC : C.hom q := by
    simpa only [q, eqToHom_refl, Category.id_comp] using
      hom_of_eqToHom_both C rfl (congrArg Subtype.val hY) hqC₀
  obtain ⟨X', i, p', hi, hiCat, hp'⟩ := exists_categoricalFibration_factorization p
  let : X.1.Quasicategory := X.2
  let : X'.1.Quasicategory := X'.2
  let : B.1.Quasicategory := B.2
  let : Y.1.Quasicategory := Y.2
  have hX'C : C.obj X'.1 := C.obj_of_categoricalEquivalence hiCat hX
  have hiC : C.hom i := C.hom_of_categoricalEquivalence hX hX'C hiCat
  have hp'C : C.hom p' :=
    (hom_comp_iff_of_categoricalEquivalence_left C hX hX'C hYC hiCat p').1 (hi.symm ▸ hpC)
  obtain ⟨qC, hqCι, hqCLim⟩ :=
    largeCatInfinityPullbackCone_factors_subcomplex C hPb (X := X') (B := B) (Y := Y)
      hX'C hB hYC p' q hp' hp'C hqC
  let G := cospanCylFunctor (X := X) (X' := X') (B := B) (Y := Y) p p' q i hi
  obtain ⟨hH₀, hH₁⟩ := cospan_extract_cylinder (X := X) (X' := X') (B := B) (Y := Y)
    d₀ p p' q i hi hp' h₀₂ h₁₂
  have hGObj (a : CospanCylPoset.{u + 2}) : C.obj (G.obj a).1 := by
    change C.obj (cospanCylObjIdx (X := X) (X' := X') (B := B) (Y := Y)
      (cospanCylIdxOf a)).1
    cases cospanCylIdxOf a
    · exact hX
    · exact hX'C
    · exact hB
    · exact hB
    · exact hYC
    · exact hYC
  have hGMapIdx {ia ib : CospanCylIdx} (h' : cospanCylIdxLE ia ib) :
      C.hom (cospanCylMapIdx (X := X) (X' := X') (B := B) (Y := Y) p p' q i h') :=
    let : X.1.Quasicategory := X.2
    let : X'.1.Quasicategory := X'.2
    let : B.1.Quasicategory := B.2
    let : Y.1.Quasicategory := Y.2
    match ia, ib, h' with
    | .x0, .x0, _ => by dsimp [cospanCylMapIdx, cospanCylObjIdx]; exact C.hom_id _ hX
    | .x0, .x1, _ => hiC
    | .x0, .y0, _ => hpC
    | .x0, .y1, _ => hpC
    | .x1, .x1, _ => by dsimp [cospanCylMapIdx, cospanCylObjIdx]; exact C.hom_id _ hX'C
    | .x1, .y1, _ => hp'C
    | .b0, .b0, _ => by dsimp [cospanCylMapIdx, cospanCylObjIdx]; exact C.hom_id _ hB
    | .b0, .b1, _ => by dsimp [cospanCylMapIdx, cospanCylObjIdx]; exact C.hom_id _ hB
    | .b0, .y0, _ => hqC
    | .b0, .y1, _ => hqC
    | .b1, .b1, _ => by dsimp [cospanCylMapIdx, cospanCylObjIdx]; exact C.hom_id _ hB
    | .b1, .y1, _ => hqC
    | .y0, .y0, _ => by dsimp [cospanCylMapIdx, cospanCylObjIdx]; exact C.hom_id _ hYC
    | .y0, .y1, _ => by dsimp [cospanCylMapIdx, cospanCylObjIdx]; exact C.hom_id _ hYC
    | .y1, .y1, _ => by dsimp [cospanCylMapIdx, cospanCylObjIdx]; exact C.hom_id _ hYC
  have hGMap {a b : CospanCylPoset.{u + 2}} (h : a ≤ b) :
      C.hom (cospanCylMapIdx (X := X) (X' := X') (B := B) (Y := Y)
        p p' q i (cospanCylIdxLE_of_le h)) :=
    hGMapIdx (cospanCylIdxLE_of_le h)
  obtain ⟨HC, hHCι⟩ := ordinaryPosetDiagram_factors_subcomplex C G hGObj
    (fun h ↦ ⟨cospanCylMapIdx p p' q i (cospanCylIdxLE_of_le h), rfl, hGMap h⟩)
    horn22CylinderIsoNerve.{u + 2}.hom
  have hHC₀ : SSet.ι₀ ≫ HC = d := by
    apply (cancel_mono C.subcomplex.ι).1; rw [Category.assoc, hHCι, hH₀]
  have hHC₁ : SSet.ι₁ ≫ HC = simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) ≫ qC := by
    apply (cancel_mono C.subcomplex.ι).1; rw [Category.assoc, hHCι, hH₁, Category.assoc, hqCι]
  have hHCEquiv : IsEquivalenceCylinder HC :=
    isEquivalenceCylinder_cospanCyl_subcomplex C (X := X) (X' := X') (B := B) (Y := Y)
      hX hX'C hB hYC p p' q i hi hiCat HC hHCι
  exact exists_preserved_limit_of_equivalenceCylinder C.subcomplex.ι qC HC hHCEquiv hHC₀ hHC₁
    hqCLim (by rw [hqCι]; exact isLimitDiagram_largeCatInfinityPullbackCone (X := X') p' q hp')

/-- `C.subcomplex` admits pullbacks whenever `C` satisfies
`SatisfiesHomotopyPullbackLimitCriterion`. -/
theorem admitsPullbacks_subcomplex (C : CatInfinitySubcategory.{u + 1})
    (hPb : C.SatisfiesHomotopyPullbackLimitCriterion) :
    AdmitsPullbacks (C.subcomplex : SSet.{u + 2}) := fun d ↦ by
  obtain ⟨q, hq, hLim, _⟩ := exists_preserved_pullback_subcomplex C hPb d
  exact ⟨q, hq, hLim⟩

/-- The inclusion `C.subcomplex.ι : C.subcomplex ⟶ largeCatInfinity.{u}` preserves pullbacks
whenever `C` satisfies `SatisfiesHomotopyPullbackLimitCriterion`. -/
theorem preservesPullbacks_subcomplex_ι (C : CatInfinitySubcategory.{u + 1})
    (hPb : C.SatisfiesHomotopyPullbackLimitCriterion) :
    PreservesPullbacks C.subcomplex.ι := fun c hc ↦ by
  let : (C.subcomplex : SSet.{u + 2}).Quasicategory := C.quasicategory_subcomplex
  obtain ⟨q₁, hBase, h₁, hF₁⟩ :=
    exists_preserved_pullback_subcomplex C hPb (simplicialLeftConeDiagram.app _ ≫ c)
  exact isLimitDiagram_postcomp_of_exists_preserved_limit C.subcomplex.ι hBase h₁ hc hF₁

/-! #### Arbitrary `u`-small limits in `largeCatInfinity.{u}` and `C.subcomplex` -/

/-- `largeCatInfinity.{u}` admits all `u`-small limits (from strict pullbacks and `u`-small
products via the dual of HTT Proposition 4.4.2.6). -/
theorem largeCatInfinity_admitsSmallLimitsOfSize :
    AdmitsSmallLimitsOfSize.{u, u + 2} largeCatInfinity.{u} :=
  admitsSmallLimitsOfSize_of_admitsPullbacks_and_products
    admitsPullbacks_largeCatInfinity.{u} admitsSmallProducts_largeCatInfinity.{u}

/-- `largeCatInfinity.{u}` satisfies `LargeCatInfinityHasSmallLimits.{u}` (discharging the
ambient small-limits input of `HigherToposTheory.Chapter5.PrRKappaLimits`). -/
theorem largeCatInfinityHasSmallLimits : LargeCatInfinityHasSmallLimits.{u} :=
  fun {_} _ p ↦ largeCatInfinity_admitsSmallLimitsOfSize.{u} p

/-- **General Hypothesis (a) — Existence of arbitrary `u`-small limits.**
For any replete subcategory `C` of `largeCatInfinity.{u}` satisfying `u`-small product and Joyal
homotopy pullback stability, `C.subcomplex` admits all `u`-small limits. -/
theorem admitsSmallLimitsOfSize_subcomplex (C : CatInfinitySubcategory.{u + 1})
    (hProd : SatisfiesSmallProductLimitCriterion.{u} C)
    (hPb : C.SatisfiesHomotopyPullbackLimitCriterion) :
    AdmitsSmallLimitsOfSize.{u, u + 2} (C.subcomplex : SSet.{u + 2}) := by
  let : (C.subcomplex : SSet.{u + 2}).Quasicategory := C.quasicategory_subcomplex
  intro K _ d
  exact admitsSmallLimitsOfSize_of_admitsPullbacks_and_products.{u, u + 2}
    (admitsPullbacks_subcomplex C hPb) (admitsSmallProducts_subcomplex C hProd) d

/-- **General Hypothesis (a) — Preservation of arbitrary `u`-small limits by the inclusion.**
For any replete subcategory `C` of `largeCatInfinity.{u}` satisfying `u`-small product and Joyal
homotopy pullback stability, the inclusion `C.subcomplex.ι : C.subcomplex ⟶ largeCatInfinity.{u}`
preserves all `u`-small limits. -/
theorem preservesSmallLimitsOfSize_subcomplex_ι (C : CatInfinitySubcategory.{u + 1})
    (hProd : SatisfiesSmallProductLimitCriterion.{u} C)
    (hPb : C.SatisfiesHomotopyPullbackLimitCriterion) :
    PreservesSmallLimitsOfSize.{u, u + 2} C.subcomplex.ι := by
  let : (C.subcomplex : SSet.{u + 2}).Quasicategory := C.quasicategory_subcomplex
  intro K _ q hq
  exact preservesSmallLimitsOfSize_of_preservesPullbacks_and_products.{u, u + 2}
    (admitsPullbacks_subcomplex C hPb) (admitsSmallProducts_subcomplex C hProd)
    (preservesPullbacks_subcomplex_ι C hPb) (preservesSmallProducts_subcomplex_ι C hProd) q hq

/-! #### Ambient limit closure (`IsClosedUnderSmallLimitDiagrams`) -/

private theorem categoricalEquivalences_of_invStruct {x y : (catInfinity.{v}) _⦋0⦌}
    (e : (catInfinity.{v}).Edge x y) (hInv : Nonempty e.InvStruct) :
    SSet.categoricalEquivalences (edgeFunctor e) := by
  let : (catInfinity.vertexEquiv x).1.Quasicategory := (catInfinity.vertexEquiv x).2
  let : (catInfinity.vertexEquiv y).1.Quasicategory := (catInfinity.vertexEquiv y).2
  rcases hInv with ⟨I⟩
  have h1 : AreHomotopic (edgeFunctor (Edge.id x)) (edgeFunctor e ≫ edgeFunctor I.inv) :=
    areHomotopic_of_compStruct I.homInvId
  have h2 : AreHomotopic (edgeFunctor (Edge.id y)) (edgeFunctor I.inv ≫ edgeFunctor e) :=
    areHomotopic_of_compStruct I.invHomId
  rw [edgeFunctor_id] at h1 h2
  exact (categoricalEquivalences_iff_exists_inverse (edgeFunctor e)).2
    ⟨edgeFunctor I.inv,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h1.symm,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h2.symm⟩

private theorem exists_edge_invStruct_of_isFinal {X : SSet.{v}} [X.Quasicategory] {x y : X _⦋0⦌}
    (hx : IsFinal X x) (hy : IsFinal X y) :
    ∃ (e : X.Edge x y), Nonempty e.InvStruct := by
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨eOp, hsOp, htOp, ⟨invOp⟩⟩ :=
    exists_edge_invStruct_of_isInitial
      ((isFinal_iff_isInitial_op y).1 hy)
      ((isFinal_iff_isInitial_op x).1 hx)
  let e : X.Edge x y := Edge.mk (opObjEquiv eOp)
    (by simp [SSet.δ_opObjEquiv, htOp])
    (by simp [SSet.δ_opObjEquiv, hsOp])
  have hInv : IsIso (HomotopyCategory.homMk e) := by
    have hop : opEdge e = Edge.mk eOp hsOp htOp := Edge.ext (Equiv.symm_apply_apply _ _)
    have hisoOp : IsIso (HomotopyCategory.homMk (opEdge e)) := by
      rw [hop]
      exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨invOp.ofEq rfl⟩
    exact (isIso_homMk_opEdge_iff e).1 hisoOp
  exact ⟨e, (isIso_homMk_iff_nonempty_invStruct e).1 hInv⟩

private theorem isFinal_of_invStruct {X : SSet.{v}} [X.Quasicategory] {x y : X _⦋0⦌}
    (hx : IsFinal X x) (e : X.Edge x y) (hInv : Nonempty e.InvStruct) :
    IsFinal X y := by
  let : X.op.Quasicategory := quasicategory_op
  rw [isFinal_iff_isInitial_op]
  have hIso : IsIso (HomotopyCategory.homMk (opEdge e)) :=
    (isIso_homMk_opEdge_iff e).2 ((isIso_homMk_iff_nonempty_invStruct e).2 hInv)
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct (opEdge e)).1 hIso
  exact isInitial_of_invStruct ((isFinal_iff_isInitial_op x).1 hx)
    I.inv ⟨⟨opEdge e, I.invHomId, I.homInvId⟩⟩

private theorem homMk_eq_of_isFinal {X : SSet.{v}} {x y : X _⦋0⦌}
    (hy : IsFinal X y) (e₁ e₂ : X.Edge x y) :
    HomotopyCategory.homMk e₁ = HomotopyCategory.homMk e₂ := by
  obtain ⟨b, h2, h0, h1⟩ := exists_boundaryTwoDesc
    (SSet.yonedaEquiv.symm (Edge.id y).edge)
    (SSet.yonedaEquiv.symm e₂.edge)
    (SSet.yonedaEquiv.symm e₁.edge)
    (by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv, ← delta_yonedaEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e₁.src_eq.trans e₂.src_eq.symm)
    (by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv, ← delta_yonedaEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e₁.tgt_eq.trans (Edge.id y).src_eq.symm)
    (by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv, ← delta_yonedaEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact (Edge.id y).tgt_eq.trans e₂.tgt_eq.symm)
  have hLast : b.app (op ⦋0⦌) (boundaryLastVertex 1) = y := by
    have hV : SSet.yonedaEquiv.symm (boundaryLastVertex 1) =
        stdSimplex.δ (0 : Fin 2) ≫ boundary.ι (0 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply stdSimplex.ext
      intro i; fin_cases i; rfl
    have hEval : b.app (op ⦋0⦌) (boundaryLastVertex 1) =
        SSet.yonedaEquiv (SSet.yonedaEquiv.symm (boundaryLastVertex 1) ≫ b) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hEval, hV, Category.assoc, h0, ← delta_yonedaEquiv, Equiv.apply_symm_apply]
    exact (Edge.id y).tgt_eq
  obtain ⟨σ, hσ⟩ := hy 1 b hLast
  have hFace (i : Fin 3) : X.δ i (SSet.yonedaEquiv σ) = SSet.yonedaEquiv (boundary.ι i ≫ b) := by
    rw [delta_yonedaEquiv, ← hσ]
    rfl
  let cs : Edge.CompStruct e₁ (Edge.id y) e₂ :=
    Edge.CompStruct.mk (SSet.yonedaEquiv σ)
      (by rw [hFace 2, h2, Equiv.apply_symm_apply])
      (by rw [hFace 0, h0, Equiv.apply_symm_apply])
      (by rw [hFace 1, h1, Equiv.apply_symm_apply])
  have hcomp := HomotopyCategory.homMk_comp_homMk cs
  rwa [HomotopyCategory.homMk_id, Category.comp_id] at hcomp

/-- The projection from `simplicialOvercategory p` to the ambient simplicial set sending a cone
to its apex. -/
private def overcategoryApexProj {K C : SSet.{v}} (p : K ⟶ C) :
    simplicialOvercategory p ⟶ C :=
  simplicialJoinInl _ K ≫ (simplicialOvercategoryHomEquiv p _ (𝟙 _)).val

private theorem overcategoryApexProj_comp_hom {K C T : SSet.{v}} (p : K ⟶ C)
    (f : T ⟶ simplicialOvercategory p) :
    f ≫ overcategoryApexProj p =
      simplicialJoinInl T K ≫ (simplicialOvercategoryHomEquiv p T f).val := by
  dsimp only [overcategoryApexProj]
  rw [← Category.assoc, ← simplicialJoinInl_naturality f (𝟙 K), Category.assoc,
    ← simplicialOvercategoryHomEquiv_naturality, Category.comp_id]

private theorem range_comp_le {X Y Z : SSet.{v}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Subcomplex.range (f ≫ g) ≤ Subcomplex.range g := by
  rintro _ _ ⟨x, rfl⟩
  exact ⟨f.app _ x, rfl⟩

private theorem range_comp_ι_le {C : SSet.{v}} (D : C.Subcomplex) {T : SSet.{v}} (f : T ⟶ D) :
    Subcomplex.range (f ≫ D.ι) ≤ D := by
  rintro _ _ ⟨x, rfl⟩
  exact (f.app _ x).property

private theorem range_yonedaEquiv_symm_edge_le (C : CatInfinitySubcategory.{u + 1})
    {e : (largeCatInfinity.{u}) _⦋1⦌} (he : e ∈ C.subcomplex.obj (op ⦋1⦌)) :
    Subcomplex.range (SSet.yonedaEquiv.symm e) ≤ C.subcomplex := by
  rintro ⟨n⟩ _ ⟨s, rfl⟩
  have hEq : (SSet.yonedaEquiv.symm e).app (op n) s =
      (largeCatInfinity.{u}).map (stdSimplex.objEquiv s).op e := by
    have hNat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm e)
      (stdSimplex.objEquiv s).op (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have hId : (SSet.yonedaEquiv.symm e).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = e :=
      Equiv.apply_symm_apply SSet.yonedaEquiv e
    rw [hId] at hNat
    rw [← hNat]
    congr 1
    apply stdSimplex.objEquiv.injective
    exact (Category.comp_id (stdSimplex.objEquiv s)).symm
  rw [hEq]
  exact C.subcomplex.map (stdSimplex.objEquiv s).op he

private theorem range_edge_le (C : CatInfinitySubcategory.{u + 1})
    {f : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}}
    (hf : SSet.yonedaEquiv f ∈ C.subcomplex.obj (op ⦋1⦌)) :
    Subcomplex.range f ≤ C.subcomplex := by
  have hle := range_yonedaEquiv_symm_edge_le C hf
  have hEq : SSet.yonedaEquiv.symm (SSet.yonedaEquiv f) = f := Equiv.symm_apply_apply _ _
  rwa [hEq] at hle

private theorem range_joinOne_le_subcomplex (C : CatInfinitySubcategory.{u + 1})
    {K : SSet.{u + 2}} (E : simplicialJoin (Δ[1] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u})
    (hApex : Subcomplex.range (simplicialJoinInl _ K ≫ E) ≤ C.subcomplex)
    (hBase : Subcomplex.range (simplicialJoinInr _ K ≫ E) ≤ C.subcomplex)
    (h1 : Subcomplex.range (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ E) ≤
      C.subcomplex)
    (h0 : Subcomplex.range (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ E) ≤
      C.subcomplex) :
    Subcomplex.range E ≤ C.subcomplex := by
  apply isEdgeDeterminedSubcomplex_subcomplex C E
  intro e
  rcases simplicialJoin_edge_cases (SSet.yonedaEquiv e) with ⟨eL, heL⟩ | ⟨eK, heK⟩ | ⟨x, k, hxk⟩
  · have heL_eq : e ≫ E = SSet.yonedaEquiv.symm eL ≫ simplicialJoinInl _ K ≫ E := by
      have h' : e = SSet.yonedaEquiv.symm eL ≫ simplicialJoinInl _ K := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, heL]
      rw [h', Category.assoc]
    rw [heL_eq]
    exact (range_comp_le _ _).trans hApex
  · have heK_eq : e ≫ E = SSet.yonedaEquiv.symm eK ≫ simplicialJoinInr _ K ≫ E := by
      have h' : e = SSet.yonedaEquiv.symm eK ≫ simplicialJoinInr _ K := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, heK]
      rw [h', Category.assoc]
    rw [heK_eq]
    exact (range_comp_le _ _).trans hBase
  · obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    match j with
    | 0 =>
      have hx : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
          stdSimplex.δ (1 : Fin 2) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl
      have hfac : e ≫ E =
          ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm k)) ≫
          (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ E) := by
        have h' : e = (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm k) ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) := by
          apply SSet.yonedaEquiv.injective
          rw [← hxk, hx]
          congr 2
          rw [← Functor.map_comp]
          exact congrArg simplicialJoinBifunctor.map
            (Prod.ext (Category.id_comp _).symm (Category.comp_id _).symm)
        rw [h']; simp only [Category.assoc]
      rw [hfac]
      exact (range_comp_le _ _).trans h1
    | 1 =>
      have hx : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
          stdSimplex.δ (0 : Fin 2) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl
      have hfac : e ≫ E =
          ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm k)) ≫
          (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ E) := by
        have h' : e = (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm k) ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) := by
          apply SSet.yonedaEquiv.injective
          rw [← hxk, hx]
          congr 2
          rw [← Functor.map_comp]
          exact congrArg simplicialJoinBifunctor.map
            (Prod.ext (Category.id_comp _).symm (Category.comp_id _).symm)
        rw [h']; simp only [Category.assoc]
      rw [hfac]
      exact (range_comp_le _ _).trans h0

private theorem range_joinTwo_le_subcomplex (C : CatInfinitySubcategory.{u + 1})
    {K : SSet.{u + 2}} (H : simplicialJoin (Δ[2] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u})
    (hFace : ∀ i : Fin 3,
      Subcomplex.range (simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 K) ≫ H) ≤
        C.subcomplex) :
    Subcomplex.range H ≤ C.subcomplex := by
  apply isEdgeDeterminedSubcomplex_subcomplex C H
  intro e
  rcases simplicialJoin_edge_cases (SSet.yonedaEquiv e) with ⟨eL, heL⟩ | ⟨eK, heK⟩ | ⟨x, k, hxk⟩
  · have hFactor : ∃ (i : Fin 3) (u : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1]),
        SSet.yonedaEquiv.symm eL = u ≫ stdSimplex.δ i := by
      let f : Fin 2 →o Fin 3 := stdSimplex.asOrderHom eL
      have hle : f 0 ≤ f 1 := f.monotone (by decide)
      let c0 : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] :=
        stdSimplex.map (SimplexCategory.Hom.mk ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩)
      let c1 : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] :=
        stdSimplex.map (SimplexCategory.Hom.mk ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩)
      have mkEq : ∀ (i : Fin 3) (u : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1]),
          stdSimplex.asOrderHom (SSet.yonedaEquiv (u ≫ stdSimplex.δ i)) 0 = f 0 →
          stdSimplex.asOrderHom (SSet.yonedaEquiv (u ≫ stdSimplex.δ i)) 1 = f 1 →
          SSet.yonedaEquiv.symm eL = u ≫ stdSimplex.δ i := by
        intro i u h0 h1
        apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
        apply stdSimplex.ext; intro t; fin_cases t
        · exact h0.symm
        · exact h1.symm
      match ha : f 0, hb : f 1 with
      | 0, 0 => exact ⟨2, c0, mkEq 2 c0 ha.symm hb.symm⟩
      | 0, 1 => exact ⟨2, 𝟙 _, mkEq 2 (𝟙 _) ha.symm hb.symm⟩
      | 0, 2 => exact ⟨1, 𝟙 _, mkEq 1 (𝟙 _) ha.symm hb.symm⟩
      | 1, 1 => exact ⟨2, c1, mkEq 2 c1 ha.symm hb.symm⟩
      | 1, 2 => exact ⟨0, 𝟙 _, mkEq 0 (𝟙 _) ha.symm hb.symm⟩
      | 2, 2 => exact ⟨0, c1, mkEq 0 c1 ha.symm hb.symm⟩
      | 1, 0 => rw [ha, hb] at hle; exact absurd hle (by decide)
      | 2, 0 => rw [ha, hb] at hle; exact absurd hle (by decide)
      | 2, 1 => rw [ha, hb] at hle; exact absurd hle (by decide)
    obtain ⟨i, u, hu⟩ := hFactor
    have hfac : e ≫ H = (u ≫ simplicialJoinInl _ K) ≫
        (simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 K) ≫ H) := by
      have h' : e = SSet.yonedaEquiv.symm eL ≫ simplicialJoinInl _ K := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, heL]
      rw [h', hu, Category.assoc, Category.assoc, ← Category.assoc (stdSimplex.δ i),
        ← simplicialJoinInl_naturality (stdSimplex.δ i) (𝟙 K), Category.assoc, Category.assoc]
    rw [hfac]
    exact (range_comp_le _ _).trans (hFace i)
  · have hfac : e ≫ H = (SSet.yonedaEquiv.symm eK ≫ simplicialJoinInr _ K) ≫
        (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 3) ×ₘ 𝟙 K) ≫ H) := by
      have h' : e = SSet.yonedaEquiv.symm eK ≫ simplicialJoinInr _ K := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, heK]
      rw [h', Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInr _ K),
        simplicialJoinInr_naturality, Category.id_comp]
    rw [hfac]
    exact (range_comp_le _ _).trans (hFace 0)
  · have hFactor : ∃ (i : Fin 3) (u : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]),
        SSet.yonedaEquiv.symm x = u ≫ stdSimplex.δ i := by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      fin_cases j
      · refine ⟨2, stdSimplex.δ (1 : Fin 2), ?_⟩
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl
      · refine ⟨2, stdSimplex.δ (0 : Fin 2), ?_⟩
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl
      · refine ⟨0, stdSimplex.δ (0 : Fin 2), ?_⟩
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl
    obtain ⟨i, u, hu⟩ := hFactor
    have hfac : e ≫ H = ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (u ×ₘ SSet.yonedaEquiv.symm k)) ≫
        (simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 K) ≫ H) := by
      have h' : e = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (u ×ₘ SSet.yonedaEquiv.symm k) ≫
          simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 K) := by
        apply SSet.yonedaEquiv.injective
        rw [← hxk, hu]
        congr 2
        rw [← Functor.map_comp]
        exact congrArg simplicialJoinBifunctor.map (Prod.ext rfl (Category.comp_id _).symm)
      rw [h']; simp only [Category.assoc]
    rw [hfac]
    exact (range_comp_le _ _).trans (hFace i)

/-- Build a map `∂Δ[1] ⟶ X` from two vertices `x₀, x₁ : X _⦋0⦌`. -/
private def boundaryOneDesc {X : SSet.{v}} (x₀ x₁ : X _⦋0⦌) : (∂Δ[1] : SSet.{v}) ⟶ X where
  app d := TypeCat.ofHom fun s ↦ X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
    (if stdSimplex.asOrderHom s.1 0 = 0 then x₀ else x₁)
  naturality d₁ d₂ f := by
    ext s
    have hConst : ∀ j : Fin (d₁.unop.len + 1),
        stdSimplex.asOrderHom s.1 j = stdSimplex.asOrderHom s.1 0 := by
      obtain ⟨m, hm⟩ := (SSet.mem_boundary_iff_notMem_range s.1).1 s.2
      intro j
      fin_cases m
      · have hne0 : stdSimplex.asOrderHom s.1 0 ≠ 0 := fun h ↦ hm ⟨0, h⟩
        have hnej : stdSimplex.asOrderHom s.1 j ≠ 0 := fun h ↦ hm ⟨j, h⟩
        have h0 : stdSimplex.asOrderHom s.1 0 = 1 := by
          rcases Fin.eq_zero_or_eq_succ (stdSimplex.asOrderHom s.1 0) with h | ⟨k, hk⟩
          · exact absurd h hne0
          · fin_cases k; exact hk
        have hj : stdSimplex.asOrderHom s.1 j = 1 := by
          rcases Fin.eq_zero_or_eq_succ (stdSimplex.asOrderHom s.1 j) with h | ⟨k, hk⟩
          · exact absurd h hnej
          · fin_cases k; exact hk
        exact hj.trans h0.symm
      · have hne0 : stdSimplex.asOrderHom s.1 0 ≠ 1 := fun h ↦ hm ⟨0, h⟩
        have hnej : stdSimplex.asOrderHom s.1 j ≠ 1 := fun h ↦ hm ⟨j, h⟩
        have h0 : stdSimplex.asOrderHom s.1 0 = 0 := by
          rcases Fin.eq_zero_or_eq_succ (stdSimplex.asOrderHom s.1 0) with h | ⟨k, hk⟩
          · exact h
          · fin_cases k; exact absurd hk hne0
        have hj : stdSimplex.asOrderHom s.1 j = 0 := by
          rcases Fin.eq_zero_or_eq_succ (stdSimplex.asOrderHom s.1 j) with h | ⟨k, hk⟩
          · exact h
          · fin_cases k; exact absurd hk hnej
        exact hj.trans h0.symm
    have hEqVal : stdSimplex.asOrderHom ((∂Δ[1] : SSet.{v}).map f s).1 0 =
        stdSimplex.asOrderHom s.1 0 :=
      hConst (f.unop.toOrderHom 0)
    change X.map (SimplexCategory.const d₂.unop ⦋0⦌ 0).op
        (if stdSimplex.asOrderHom ((∂Δ[1] : SSet.{v}).map f s).1 0 = 0 then x₀ else x₁) =
      X.map f (X.map (SimplexCategory.const d₁.unop ⦋0⦌ 0).op
        (if stdSimplex.asOrderHom s.1 0 = 0 then x₀ else x₁))
    rw [hEqVal]
    have hcomp : X.map (SimplexCategory.const d₁.unop ⦋0⦌ 0).op ≫ X.map f =
        X.map (SimplexCategory.const d₂.unop ⦋0⦌ 0).op := by
      rw [← Functor.map_comp, ← Quiver.Hom.op_unop f, ← op_comp]
      congr 2
    exact (ConcreteCategory.congr_hom hcomp _).symm

private theorem boundaryOneDesc_first {X : SSet.{v}} (x₀ x₁ : X _⦋0⦌) :
    (boundaryOneDesc x₀ x₁).app (op ⦋0⦌) (boundaryFirstVertex 0) = x₀ := by
  dsimp only [boundaryOneDesc, TypeCat.hom_ofHom]
  have h0 : stdSimplex.asOrderHom (boundaryFirstVertex.{v} 0).1 0 = 0 := rfl
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext i; fin_cases i; rfl
  simp [h0, hid]

private theorem boundaryOneDesc_last {X : SSet.{v}} (x₀ x₁ : X _⦋0⦌) :
    (boundaryOneDesc x₀ x₁).app (op ⦋0⦌) (boundaryLastVertex 0) = x₁ := by
  dsimp only [boundaryOneDesc, TypeCat.hom_ofHom]
  have h1 : stdSimplex.asOrderHom (boundaryLastVertex.{v} 0).1 0 = 1 := rfl
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext i; fin_cases i; rfl
  simp [h1, hid]

private theorem stdSimplex_delta2_joinStdIso_inv :
    stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{v} 1 0).inv =
      simplicialJoinInl (Δ[1] : SSet.{v}) Δ[0] := by
  rw [← cancel_mono (simplicialJoinStdIso 1 0).hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, simplicialJoinStdIso_inl]
  exact congrArg stdSimplex.map (by ext i; fin_cases i <;> rfl)

private theorem stdSimplex_delta0_joinStdIso_inv :
    stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{v} 1 0).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[0]) := by
  rw [← cancel_mono (simplicialJoinStdIso 1 0).hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.assoc]
  have hnat := simplicialJoinStdIso_naturality.{v} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id stdSimplex ⦋0⦌] at hnat
  change stdSimplex.δ (0 : Fin 3) =
    (simplicialJoinStdIso 0 0).inv ≫
      (simplicialJoinBifunctor.map (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ×ₘ 𝟙 Δ[0]) ≫
        (simplicialJoinStdIso (0 + 1) 0).hom)
  rw [hnat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact congrArg stdSimplex.map (by ext i; fin_cases i <;> rfl)

private theorem stdSimplex_delta1_joinStdIso_inv :
    stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso.{v} 1 0).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 Δ[0]) := by
  rw [← cancel_mono (simplicialJoinStdIso 1 0).hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.assoc]
  have hnat := simplicialJoinStdIso_naturality.{v} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id stdSimplex ⦋0⦌] at hnat
  change stdSimplex.δ (1 : Fin 3) =
    (simplicialJoinStdIso 0 0).inv ≫
      (simplicialJoinBifunctor.map (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ×ₘ 𝟙 Δ[0]) ≫
        (simplicialJoinStdIso (0 + 1) 0).hom)
  rw [hnat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact congrArg stdSimplex.map (by ext i; fin_cases i <;> rfl)

private theorem leftConeEdge_mem_subcomplex_of_apexEquiv (C : CatInfinitySubcategory.{u + 1})
    {K : SSet.{u + 2}} (c : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u})
    (hp : Subcomplex.range (simplicialJoinInr _ K ≫ c) ≤ C.subcomplex)
    (cC : simplicialLeftCone K ⟶ (C.subcomplex : SSet.{u + 2}))
    (hcC_base_amb : simplicialJoinInr _ K ≫ (cC ≫ C.subcomplex.ι) = simplicialJoinInr _ K ≫ c)
    (E : simplicialJoin (Δ[1] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u})
    (hE1 : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ E = cC ≫ C.subcomplex.ι)
    (hE0 : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ E = c)
    {vC_a vc_a : (largeCatInfinity.{u}) _⦋0⦌}
    (hvC_apex : vC_a = SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ cC ≫ C.subcomplex.ι))
    (hvc_apex : vc_a = SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c))
    (eApex : (largeCatInfinity.{u}).Edge vC_a vc_a)
    (hApexEquiv : SSet.categoricalEquivalences (edgeFunctor eApex))
    (hApexMap : SSet.yonedaEquiv.symm eApex.edge = simplicialJoinInl _ K ≫ E)
    (hObj_vC : C.obj (catInfinity.vertexEquiv vC_a).1)
    (hObj_vc : C.obj (catInfinity.vertexEquiv vc_a).1)
    (k : K _⦋0⦌) :
    SSet.yonedaEquiv (leftConeEdge c k) ∈ C.subcomplex.obj (op ⦋1⦌) := by
  let p : K ⟶ largeCatInfinity.{u} := simplicialJoinInr _ K ≫ c
  let : (catInfinity.vertexEquiv vC_a).1.Quasicategory := (catInfinity.vertexEquiv _).2
  let : (catInfinity.vertexEquiv vc_a).1.Quasicategory := (catInfinity.vertexEquiv _).2
  let σ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
    (simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm k) ≫ E
  have hσ2 : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm eApex.edge := by
    dsimp only [σ]
    rw [hApexMap, ← Category.assoc, ← Category.assoc, stdSimplex_delta2_joinStdIso_inv,
      simplicialJoinInl_naturality, Category.id_comp]
  have hσ0 : stdSimplex.δ (0 : Fin 3) ≫ σ = leftConeEdge c k := by
    dsimp only [σ, leftConeEdge]
    rw [← Category.assoc, ← Category.assoc, stdSimplex_delta0_joinStdIso_inv]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc]
    have hswap : (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
        (𝟙 (Δ[1] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm k) =
        (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm k) ≫
          (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) := by
      ext <;> simp
    rw [hswap, Functor.map_comp, Category.assoc, hE0]
  have hσ1 : stdSimplex.δ (1 : Fin 3) ≫ σ = leftConeEdge (cC ≫ C.subcomplex.ι) k := by
    dsimp only [σ, leftConeEdge]
    rw [← Category.assoc, ← Category.assoc, stdSimplex_delta1_joinStdIso_inv]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc]
    have hswap : (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
        (𝟙 (Δ[1] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm k) =
        (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm k) ≫
          (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) := by
      ext <;> simp
    rw [hswap, Functor.map_comp, Category.assoc, hE1]
  have hcone_cC_mem : SSet.yonedaEquiv (leftConeEdge (cC ≫ C.subcomplex.ι) k) ∈
      C.subcomplex.obj (op ⦋1⦌) := by
    have hfac : leftConeEdge (cC ≫ C.subcomplex.ι) k = leftConeEdge cC k ≫ C.subcomplex.ι := by
      dsimp only [leftConeEdge]; simp only [Category.assoc]
    rw [hfac, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (leftConeEdge cC k)).property
  let e0 : (largeCatInfinity.{u}).Edge vc_a (p.app (op ⦋0⦌) k) :=
    Edge.mk (SSet.yonedaEquiv (leftConeEdge c k))
      (by
        rw [delta_yonedaEquiv, hvc_apex, leftConeEdge, ← Category.assoc, ← Category.assoc,
          stdSimplex_δ_one_joinStdIso_inv, simplicialJoinInl_naturality, Category.id_comp]; rfl)
      (by
        rw [delta_yonedaEquiv, leftConeEdge, ← Category.assoc, ← Category.assoc,
          stdSimplex_δ_zero_joinStdIso_inv, simplicialJoinInr_naturality, Category.assoc]
        change SSet.yonedaEquiv (SSet.yonedaEquiv.symm k ≫ p) = _
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
  let e1 : (largeCatInfinity.{u}).Edge vC_a (p.app (op ⦋0⦌) k) :=
    Edge.mk (SSet.yonedaEquiv (leftConeEdge (cC ≫ C.subcomplex.ι) k))
      (by
        rw [delta_yonedaEquiv, hvC_apex, leftConeEdge, ← Category.assoc, ← Category.assoc,
          stdSimplex_δ_one_joinStdIso_inv, simplicialJoinInl_naturality, Category.id_comp]; rfl)
      (by
        rw [delta_yonedaEquiv, leftConeEdge, ← Category.assoc, ← Category.assoc,
          stdSimplex_δ_zero_joinStdIso_inv, simplicialJoinInr_naturality, Category.assoc]
        change SSet.yonedaEquiv (SSet.yonedaEquiv.symm k ≫ simplicialJoinInr _ K ≫
          cC ≫ C.subcomplex.ι) = _
        rw [hcC_base_amb, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
  let cs : Edge.CompStruct eApex e0 e1 :=
    Edge.CompStruct.mk (SSet.yonedaEquiv σ)
      (by rw [delta_yonedaEquiv, hσ2, Equiv.apply_symm_apply])
      (by rw [delta_yonedaEquiv, hσ0]; rfl)
      (by rw [delta_yonedaEquiv, hσ1]; rfl)
  have hHomComp : AreHomotopic (edgeFunctor e1) (edgeFunctor eApex ≫ edgeFunctor e0) :=
    areHomotopic_of_compStruct cs
  have hObj_pk : C.obj (catInfinity.vertexEquiv (p.app (op ⦋0⦌) k)).1 :=
    (C.mem_subcomplex_vertex_iff _).1 (hp (op ⦋0⦌) ⟨k, rfl⟩)
  let : (catInfinity.vertexEquiv (p.app (op ⦋0⦌) k)).1.Quasicategory :=
    (catInfinity.vertexEquiv _).2
  have he1_hom : C.hom (edgeFunctor e1) := ((C.mem_subcomplex_edge_iff e1).1 hcone_cC_mem).2.2
  have he0_hom : C.hom (edgeFunctor e0) :=
    (hom_comp_iff_of_categoricalEquivalence_left C hObj_vC hObj_vc hObj_pk hApexEquiv
      (edgeFunctor e0)).1 (C.hom_of_areHomotopic hObj_vC hObj_pk hHomComp he1_hom)
  exact (C.mem_subcomplex_edge_iff e0).2 ⟨hObj_vc, hObj_pk, he0_hom⟩

private theorem range_limitCone_le_subcomplex (C : CatInfinitySubcategory.{u + 1})
    {K : SSet.{u + 2}} (c : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u})
    (hp : Subcomplex.range (simplicialJoinInr _ K ≫ c) ≤ C.subcomplex)
    (cC : simplicialLeftCone K ⟶ (C.subcomplex : SSet.{u + 2}))
    (hcC_base_amb : simplicialJoinInr _ K ≫ (cC ≫ C.subcomplex.ι) = simplicialJoinInr _ K ≫ c)
    (E : simplicialJoin (Δ[1] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u})
    (hE1 : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ E = cC ≫ C.subcomplex.ι)
    (hE0 : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ E = c)
    {vC_a vc_a : (largeCatInfinity.{u}) _⦋0⦌}
    (hvC_apex : vC_a = SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ cC ≫ C.subcomplex.ι))
    (hvc_apex : vc_a = SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c))
    (eApex : (largeCatInfinity.{u}).Edge vC_a vc_a)
    (hApexEquiv : SSet.categoricalEquivalences (edgeFunctor eApex))
    (hApexMap : SSet.yonedaEquiv.symm eApex.edge = simplicialJoinInl _ K ≫ E)
    (hObj_vC : C.obj (catInfinity.vertexEquiv vC_a).1)
    (hObj_vc : C.obj (catInfinity.vertexEquiv vc_a).1) :
    Subcomplex.range c ≤ C.subcomplex := by
  let p : K ⟶ largeCatInfinity.{u} := simplicialJoinInr _ K ≫ c
  apply isEdgeDeterminedSubcomplex_subcomplex C c
  intro e
  rcases simplicialJoin_edge_cases (SSet.yonedaEquiv e) with ⟨eL, heL⟩ | ⟨eK, heK⟩ | ⟨x, k, hxk⟩
  · have hconst : e = SSet.const (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 2}) K)) := by
      apply SSet.yonedaEquiv.injective
      rw [← heL]
      have heL' : eL = SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
          (Δ[1] : SSet.{u + 2}) ⟶ Δ[0]) := by
        apply SSet.yonedaEquiv.symm.injective
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have h0 : stdSimplex.obj₀Equiv.symm (0 : Fin 1) = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
        apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [heL', ← SSet.yonedaEquiv_comp, SSet.const_comp, h0]
      rfl
    have hvc_mem : SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫ c) ∈
        C.subcomplex.obj (op ⦋0⦌) :=
      (C.mem_subcomplex_vertex_iff _).2 (hvc_apex ▸ hObj_vc)
    rintro ⟨n⟩ _ ⟨s, rfl⟩
    rw [hconst, SSet.const_comp]
    change (largeCatInfinity.{u}).map (SimplexCategory.const n ⦋0⦌ 0).op
      (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫ c)) ∈ C.subcomplex.obj (op n)
    exact C.subcomplex.map (SimplexCategory.const n ⦋0⦌ 0).op hvc_mem
  · have heK' : e ≫ c = SSet.yonedaEquiv.symm eK ≫ p := by
      have h1 : e = SSet.yonedaEquiv.symm eK ≫ simplicialJoinInr _ K := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, heK]
      rw [h1, Category.assoc]
    rw [heK']
    exact (range_comp_le _ _).trans hp
  · have hx : SSet.yonedaEquiv.symm x = 𝟙 (Δ[0] : SSet.{u + 2}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have he_eq : e ≫ c = leftConeEdge c k := by
      have h1 : e = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm k) := by
        apply SSet.yonedaEquiv.injective
        rw [← hxk, hx]
      rw [h1, Category.assoc]
      rfl
    rw [he_eq]
    exact range_edge_le C (leftConeEdge_mem_subcomplex_of_apexEquiv C c hp cC hcC_base_amb E
      hE1 hE0 hvC_apex hvc_apex eApex hApexEquiv hApexMap hObj_vC hObj_vc k)

private noncomputable def liftOverSimplex (C : CatInfinitySubcategory.{u + 1})
    {K : SSet.{u + 2}} {p : K ⟶ largeCatInfinity.{u}}
    (hp : Subcomplex.range p ≤ C.subcomplex) {n : ℕ}
    (τ : (Δ[n] : SSet.{u + 2}) ⟶ simplicialOvercategory p)
    (hτ : Subcomplex.range (simplicialOvercategoryHomEquiv p _ τ).val ≤ C.subcomplex) :
    (Δ[n] : SSet.{u + 2}) ⟶ simplicialOvercategory (Subcomplex.lift p hp) :=
  (simplicialOvercategoryHomEquiv (Subcomplex.lift p hp) _).symm
    ⟨Subcomplex.lift (simplicialOvercategoryHomEquiv p _ τ).val hτ, by
      apply (cancel_mono C.subcomplex.ι).1
      rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]
      exact (simplicialOvercategoryHomEquiv p _ τ).property⟩

private theorem liftOverSimplex_val (C : CatInfinitySubcategory.{u + 1})
    {K : SSet.{u + 2}} {p : K ⟶ largeCatInfinity.{u}}
    (hp : Subcomplex.range p ≤ C.subcomplex) {n : ℕ}
    (τ : (Δ[n] : SSet.{u + 2}) ⟶ simplicialOvercategory p)
    (hτ : Subcomplex.range (simplicialOvercategoryHomEquiv p _ τ).val ≤ C.subcomplex) :
    (simplicialOvercategoryHomEquiv (Subcomplex.lift p hp) _
      (liftOverSimplex C hp τ hτ)).val ≫ C.subcomplex.ι =
      (simplicialOvercategoryHomEquiv p _ τ).val := by
  dsimp only [liftOverSimplex]
  rw [Equiv.apply_symm_apply, Subcomplex.lift_ι]

private theorem liftOverSimplex_delta (C : CatInfinitySubcategory.{u + 1})
    {K : SSet.{u + 2}} {p : K ⟶ largeCatInfinity.{u}}
    (hp : Subcomplex.range p ≤ C.subcomplex) {n : ℕ}
    (τ : (Δ[n + 1] : SSet.{u + 2}) ⟶ simplicialOvercategory p)
    (hτ : Subcomplex.range (simplicialOvercategoryHomEquiv p _ τ).val ≤ C.subcomplex)
    (i : Fin (n + 2))
    (u : (Δ[n] : SSet.{u + 2}) ⟶ simplicialOvercategory (Subcomplex.lift p hp))
    (hu : (simplicialOvercategoryHomEquiv (Subcomplex.lift p hp) _ u).val ≫ C.subcomplex.ι =
      (simplicialOvercategoryHomEquiv p _ (stdSimplex.δ i ≫ τ)).val) :
    (simplicialOvercategory (Subcomplex.lift p hp)).δ i
      (SSet.yonedaEquiv (liftOverSimplex C hp τ hτ)) = SSet.yonedaEquiv u := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply (simplicialOvercategoryHomEquiv (Subcomplex.lift p hp) _).injective; apply Subtype.ext
  apply (cancel_mono C.subcomplex.ι).1
  have hδ : SSet.yonedaEquiv.symm ((simplicialOvercategory (Subcomplex.lift p hp)).δ i
      (SSet.yonedaEquiv (liftOverSimplex C hp τ hτ))) =
      stdSimplex.δ i ≫ liftOverSimplex C hp τ hτ := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, delta_yonedaEquiv]
  rw [hδ, simplicialOvercategoryHomEquiv_naturality, Category.assoc, liftOverSimplex_val,
    ← simplicialOvercategoryHomEquiv_naturality, hu]

private theorem liftOverSimplex_vtx (C : CatInfinitySubcategory.{u + 1})
    {K : SSet.{u + 2}} {p : K ⟶ largeCatInfinity.{u}}
    (hp : Subcomplex.range p ≤ C.subcomplex)
    (τ : (Δ[1] : SSet.{u + 2}) ⟶ simplicialOvercategory p)
    (hτ : Subcomplex.range (simplicialOvercategoryHomEquiv p _ τ).val ≤ C.subcomplex)
    (i : Fin 2) (v : (simplicialOvercategory (Subcomplex.lift p hp)) _⦋0⦌)
    (hv : (simplicialOvercategoryVertexEquiv (Subcomplex.lift p hp) v).val ≫ C.subcomplex.ι =
      (simplicialOvercategoryVertexEquiv p ((simplicialOvercategory p).δ i
        (SSet.yonedaEquiv τ))).val) :
    (simplicialOvercategory (Subcomplex.lift p hp)).δ i
      (SSet.yonedaEquiv (liftOverSimplex C hp τ hτ)) = v := by
  have h1 := liftOverSimplex_delta C hp τ hτ i (SSet.yonedaEquiv.symm v) (by
    rw [← simplicialOvercategoryVertexEquiv_apply_val, hv,
      simplicialOvercategoryVertexEquiv_apply_val, delta_yonedaEquiv, Equiv.symm_apply_apply])
  rwa [Equiv.apply_symm_apply] at h1

private theorem overcategory_id_edge_val (C : CatInfinitySubcategory.{u + 1})
    {K : SSet.{u + 2}} {p : K ⟶ largeCatInfinity.{u}}
    (hp : Subcomplex.range p ≤ C.subcomplex)
    (u : (simplicialOvercategory (Subcomplex.lift p hp)) _⦋0⦌)
    (v : (simplicialOvercategory p) _⦋0⦌)
    (huv : (simplicialOvercategoryVertexEquiv (Subcomplex.lift p hp) u).val ≫ C.subcomplex.ι =
      (simplicialOvercategoryVertexEquiv p v).val) :
    (simplicialOvercategoryHomEquiv (Subcomplex.lift p hp) Δ[1]
      (SSet.yonedaEquiv.symm (Edge.id u).edge)).val ≫ C.subcomplex.ι =
    (simplicialOvercategoryHomEquiv p Δ[1]
      (SSet.yonedaEquiv.symm (Edge.id v).edge)).val := by
  have hConst (S : SSet.{u + 2}) (q : K ⟶ S) (w : (simplicialOvercategory q) _⦋0⦌) :
      SSet.yonedaEquiv.symm (Edge.id w).edge =
        SSet.const (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) ≫ SSet.yonedaEquiv.symm w := by
    apply SSet.yonedaEquiv.injective
    have hw : (SSet.yonedaEquiv.symm w).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = w :=
      Equiv.apply_symm_apply SSet.yonedaEquiv w
    rw [Equiv.apply_symm_apply, SSet.const_comp, hw]
    exact edge_id_eq_yonedaEquiv_const w
  rw [hConst _ (Subcomplex.lift p hp) u, hConst _ p v, simplicialOvercategoryHomEquiv_naturality,
    simplicialOvercategoryHomEquiv_naturality, Category.assoc,
    ← simplicialOvercategoryVertexEquiv_apply_val, ← simplicialOvercategoryVertexEquiv_apply_val,
    huv]

private noncomputable def liftOverCompStruct (C : CatInfinitySubcategory.{u + 1})
    {K : SSet.{u + 2}} {p : K ⟶ largeCatInfinity.{u}}
    (hp : Subcomplex.range p ≤ C.subcomplex)
    {x y z : (simplicialOvercategory p) _⦋0⦌}
    {e₁ : (simplicialOvercategory p).Edge x y}
    {e₂ : (simplicialOvercategory p).Edge y z}
    {e₃ : (simplicialOvercategory p).Edge x z}
    (cs : Edge.CompStruct e₁ e₂ e₃)
    {xC yC zC : (simplicialOvercategory (Subcomplex.lift p hp)) _⦋0⦌}
    {e₁C : (simplicialOvercategory (Subcomplex.lift p hp)).Edge xC yC}
    {e₂C : (simplicialOvercategory (Subcomplex.lift p hp)).Edge yC zC}
    {e₃C : (simplicialOvercategory (Subcomplex.lift p hp)).Edge xC zC}
    (he₁ : (simplicialOvercategoryHomEquiv (Subcomplex.lift p hp) Δ[1]
        (SSet.yonedaEquiv.symm e₁C.edge)).val ≫ C.subcomplex.ι =
      (simplicialOvercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm e₁.edge)).val)
    (he₂ : (simplicialOvercategoryHomEquiv (Subcomplex.lift p hp) Δ[1]
        (SSet.yonedaEquiv.symm e₂C.edge)).val ≫ C.subcomplex.ι =
      (simplicialOvercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm e₂.edge)).val)
    (he₃ : (simplicialOvercategoryHomEquiv (Subcomplex.lift p hp) Δ[1]
        (SSet.yonedaEquiv.symm e₃C.edge)).val ≫ C.subcomplex.ι =
      (simplicialOvercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm e₃.edge)).val) :
    Edge.CompStruct e₁C e₂C e₃C := by
  let σ_map : (Δ[2] : SSet.{u + 2}) ⟶ simplicialOvercategory p :=
    SSet.yonedaEquiv.symm cs.simplex
  have hσ_le : Subcomplex.range (simplicialOvercategoryHomEquiv p Δ[2] σ_map).val ≤
      C.subcomplex := range_joinTwo_le_subcomplex C _ fun i ↦ by
    rw [← simplicialOvercategoryHomEquiv_naturality]
    have hδ : stdSimplex.δ i ≫ σ_map = SSet.yonedaEquiv.symm
        ((simplicialOvercategory p).δ i cs.simplex) := by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hδ]
    match i with
    | 0 => rw [cs.d₀, ← he₂]; exact range_comp_ι_le C.subcomplex _
    | 1 => rw [cs.d₁, ← he₃]; exact range_comp_ι_le C.subcomplex _
    | 2 => rw [cs.d₂, ← he₁]; exact range_comp_ι_le C.subcomplex _
  let σC_map := liftOverSimplex C hp σ_map hσ_le
  refine Edge.CompStruct.mk (SSet.yonedaEquiv σC_map) ?_ ?_ ?_
  · have h := liftOverSimplex_delta C hp σ_map hσ_le 2 (SSet.yonedaEquiv.symm e₁C.edge) (by
      rw [he₁]
      exact congrArg (fun m ↦ (simplicialOvercategoryHomEquiv p Δ[1] m).val) (by
        apply SSet.yonedaEquiv.injective
        rw [← delta_yonedaEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply, cs.d₂]))
    rwa [Equiv.apply_symm_apply] at h
  · have h := liftOverSimplex_delta C hp σ_map hσ_le 0 (SSet.yonedaEquiv.symm e₂C.edge) (by
      rw [he₂]
      exact congrArg (fun m ↦ (simplicialOvercategoryHomEquiv p Δ[1] m).val) (by
        apply SSet.yonedaEquiv.injective
        rw [← delta_yonedaEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply, cs.d₀]))
    rwa [Equiv.apply_symm_apply] at h
  · have h := liftOverSimplex_delta C hp σ_map hσ_le 1 (SSet.yonedaEquiv.symm e₃C.edge) (by
      rw [he₃]
      exact congrArg (fun m ↦ (simplicialOvercategoryHomEquiv p Δ[1] m).val) (by
        apply SSet.yonedaEquiv.injective
        rw [← delta_yonedaEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply, cs.d₁]))
    rwa [Equiv.apply_symm_apply] at h

private theorem isLimitDiagram_lift_of_invStruct (C : CatInfinitySubcategory.{u + 1})
    {K : SSet.{u + 2}} (p : K ⟶ largeCatInfinity.{u})
    (c : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u})
    (hc_base : simplicialJoinInr _ K ≫ c = p)
    (hp : Subcomplex.range p ≤ C.subcomplex)
    (cC : simplicialLeftCone K ⟶ (C.subcomplex : SSet.{u + 2}))
    (hcC_base : simplicialLeftConeDiagram.app K ≫ cC = Subcomplex.lift p hp)
    (hcC_lim : IsLimitDiagram cC)
    (hc_le : Subcomplex.range c ≤ C.subcomplex)
    {vC vc : (simplicialOvercategory p) _⦋0⦌}
    (hvC_val : (simplicialOvercategoryVertexEquiv p vC).val = cC ≫ C.subcomplex.ι)
    (hvc_val : (simplicialOvercategoryVertexEquiv p vc).val = c)
    (eOver : (simplicialOvercategory p).Edge vC vc)
    (hInvOver : Nonempty eOver.InvStruct)
    (hE_le : Subcomplex.range
      (simplicialOvercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm eOver.edge)).val ≤ C.subcomplex)
    (hObj_vC : C.obj (catInfinity.vertexEquiv ((overcategoryApexProj p).app (op ⦋0⦌) vC)).1)
    (hObj_vc : C.obj (catInfinity.vertexEquiv ((overcategoryApexProj p).app (op ⦋0⦌) vc)).1) :
    IsLimitDiagram (Subcomplex.lift c hc_le) := by
  let : (C.subcomplex : SSet.{u + 2}).Quasicategory := C.quasicategory_subcomplex
  let pC : K ⟶ (C.subcomplex : SSet.{u + 2}) := Subcomplex.lift p hp
  have hpC : pC ≫ C.subcomplex.ι = p := Subcomplex.lift_ι p hp
  let c' : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (C.subcomplex : SSet.{u + 2}) :=
    Subcomplex.lift c hc_le
  have hc'_ι : c' ≫ C.subcomplex.ι = c := Subcomplex.lift_ι c hc_le
  have hc'_base : simplicialJoinInr _ K ≫ c' = pC := by
    apply (cancel_mono C.subcomplex.ι).1; rw [Category.assoc, hc'_ι, hc_base, hpC]
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let : (simplicialOvercategory pC).Quasicategory := quasicategory_simplicialOvercategory pC
  let vC' : (simplicialOvercategory pC) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv pC).symm ⟨cC, hcC_base⟩
  let vc' : (simplicialOvercategory pC) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv pC).symm ⟨c', hc'_base⟩
  have hvC'_fin : IsFinal (simplicialOvercategory pC) vC' :=
    (isInfinityLimit_iff_isLimitDiagram pC vC').2 (by rw [Equiv.apply_symm_apply]; exact hcC_lim)
  have hvC_eq : (simplicialOvercategoryVertexEquiv pC vC').val ≫ C.subcomplex.ι =
      (simplicialOvercategoryVertexEquiv p vC).val := by
    dsimp [vC']; rw [Equiv.apply_symm_apply, hvC_val]
  have hvc_eq : (simplicialOvercategoryVertexEquiv pC vc').val ≫ C.subcomplex.ι =
      (simplicialOvercategoryVertexEquiv p vc).val := by
    dsimp [vc']; rw [Equiv.apply_symm_apply, hc'_ι, hvc_val]
  rcases hInvOver with ⟨I⟩
  let eOver_map : (Δ[1] : SSet.{u + 2}) ⟶ simplicialOvercategory p :=
    SSet.yonedaEquiv.symm eOver.edge
  let eOverC_map := liftOverSimplex C hp eOver_map hE_le
  let eOverC : (simplicialOvercategory pC).Edge vC' vc' :=
    Edge.mk (SSet.yonedaEquiv eOverC_map)
      (liftOverSimplex_vtx C hp eOver_map hE_le 1 vC' (by
        have hsrc : (simplicialOvercategory p).δ 1 (SSet.yonedaEquiv eOver_map) = vC := by
          dsimp [eOver_map]; rw [Equiv.apply_symm_apply]; exact eOver.src_eq
        rw [hsrc]; exact hvC_eq))
      (liftOverSimplex_vtx C hp eOver_map hE_le 0 vc' (by
        have htgt : (simplicialOvercategory p).δ 0 (SSet.yonedaEquiv eOver_map) = vc := by
          dsimp [eOver_map]; rw [Equiv.apply_symm_apply]; exact eOver.tgt_eq
        rw [htgt]; exact hvc_eq))
  let inv_map : (Δ[1] : SSet.{u + 2}) ⟶ simplicialOvercategory p :=
    SSet.yonedaEquiv.symm I.inv.edge
  let Einv := (simplicialOvercategoryHomEquiv p Δ[1] inv_map).val
  let : (catInfinity.vertexEquiv ((overcategoryApexProj p).app (op ⦋0⦌) vC)).1.Quasicategory :=
    (catInfinity.vertexEquiv _).2
  let : (catInfinity.vertexEquiv ((overcategoryApexProj p).app (op ⦋0⦌) vc)).1.Quasicategory :=
    (catInfinity.vertexEquiv _).2
  have hInvApex_equiv : SSet.categoricalEquivalences
      (edgeFunctor (I.inv.map (overcategoryApexProj p))) := by
    have hInvIso : IsIso (HomotopyCategory.homMk I.inv) :=
      (isIso_homMk_iff_nonempty_invStruct I.inv).2 ⟨⟨eOver, I.invHomId, I.homInvId⟩⟩
    have hMapIso : IsIso (HomotopyCategory.homMk (I.inv.map (overcategoryApexProj p))) :=
      (mapHomotopyCategory (overcategoryApexProj p)).map_isIso (HomotopyCategory.homMk I.inv)
    exact categoricalEquivalences_of_invStruct _
      ((isIso_homMk_iff_nonempty_invStruct _).1 hMapIso)
  have hInvApex_mem : (I.inv.map (overcategoryApexProj p)).edge ∈ C.subcomplex.obj (op ⦋1⦌) :=
    (C.mem_subcomplex_edge_iff _).2
      ⟨hObj_vc, hObj_vC, C.hom_of_categoricalEquivalence hObj_vc hObj_vC hInvApex_equiv⟩
  have hInvApex_map : simplicialJoinInl _ K ≫ Einv =
      SSet.yonedaEquiv.symm (I.inv.map (overcategoryApexProj p)).edge := by
    rw [← overcategoryApexProj_comp_hom p inv_map]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  have hEinv_le : Subcomplex.range Einv ≤ C.subcomplex :=
    range_joinOne_le_subcomplex C Einv
      (by rw [hInvApex_map]; exact range_yonedaEquiv_symm_edge_le C hInvApex_mem)
      (by rw [(simplicialOvercategoryHomEquiv p Δ[1] inv_map).property]; exact hp)
      (by
        have h1 : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ Einv = c := by
          rw [← simplicialOvercategoryHomEquiv_naturality]
          have hδ : stdSimplex.δ (1 : Fin 2) ≫ inv_map = SSet.yonedaEquiv.symm vc := by
            apply SSet.yonedaEquiv.injective
            rw [← delta_yonedaEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact I.inv.src_eq
          rw [hδ, ← simplicialOvercategoryVertexEquiv_apply_val, hvc_val]
        rw [h1]; exact hc_le)
      (by
        have h0 : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ Einv =
            cC ≫ C.subcomplex.ι := by
          rw [← simplicialOvercategoryHomEquiv_naturality]
          have hδ : stdSimplex.δ (0 : Fin 2) ≫ inv_map = SSet.yonedaEquiv.symm vC := by
            apply SSet.yonedaEquiv.injective
            rw [← delta_yonedaEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact I.inv.tgt_eq
          rw [hδ, ← simplicialOvercategoryVertexEquiv_apply_val, hvC_val]
        rw [h0]; exact range_comp_ι_le C.subcomplex cC)
  let invC_map := liftOverSimplex C hp inv_map hEinv_le
  let invC : (simplicialOvercategory pC).Edge vc' vC' :=
    Edge.mk (SSet.yonedaEquiv invC_map)
      (liftOverSimplex_vtx C hp inv_map hEinv_le 1 vc' (by
        have hsrc : (simplicialOvercategory p).δ 1 (SSet.yonedaEquiv inv_map) = vc := by
          dsimp [inv_map]; rw [Equiv.apply_symm_apply]; exact I.inv.src_eq
        rw [hsrc]; exact hvc_eq))
      (liftOverSimplex_vtx C hp inv_map hEinv_le 0 vC' (by
        have htgt : (simplicialOvercategory p).δ 0 (SSet.yonedaEquiv inv_map) = vC := by
          dsimp [inv_map]; rw [Equiv.apply_symm_apply]; exact I.inv.tgt_eq
        rw [htgt]; exact hvC_eq))
  have heOverC_val : (simplicialOvercategoryHomEquiv pC Δ[1]
      (SSet.yonedaEquiv.symm eOverC.edge)).val ≫ C.subcomplex.ι =
      (simplicialOvercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm eOver.edge)).val := by
    have hEq : SSet.yonedaEquiv.symm eOverC.edge = eOverC_map := Equiv.symm_apply_apply _ _
    rw [hEq]
    exact liftOverSimplex_val C hp eOver_map hE_le
  have hinvC_val : (simplicialOvercategoryHomEquiv pC Δ[1]
      (SSet.yonedaEquiv.symm invC.edge)).val ≫ C.subcomplex.ι =
      (simplicialOvercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm I.inv.edge)).val := by
    have hEq : SSet.yonedaEquiv.symm invC.edge = invC_map := Equiv.symm_apply_apply _ _
    rw [hEq]
    exact liftOverSimplex_val C hp inv_map hEinv_le
  have hOverC_inv : Nonempty eOverC.InvStruct :=
    ⟨⟨invC,
      liftOverCompStruct C hp I.homInvId heOverC_val hinvC_val
        (overcategory_id_edge_val C hp vC' vC hvC_eq),
      liftOverCompStruct C hp I.invHomId hinvC_val heOverC_val
        (overcategory_id_edge_val C hp vc' vc hvc_eq)⟩⟩
  have hvc'_fin : IsFinal (simplicialOvercategory pC) vc' :=
    isFinal_of_invStruct hvC'_fin eOverC hOverC_inv
  have hres := (isInfinityLimit_iff_isLimitDiagram pC vc').1 hvc'_fin
  rwa [Equiv.apply_symm_apply] at hres

private theorem apex_edge_mem_of_isLimitDiagram (C : CatInfinitySubcategory.{u + 1})
    {K : SSet.{u + 2}} (p : K ⟶ largeCatInfinity.{u})
    (hp : Subcomplex.range p ≤ C.subcomplex)
    (c : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u})
    (hc_base : simplicialJoinInr _ K ≫ c = p)
    (hc_le : Subcomplex.range c ≤ C.subcomplex)
    (hc_lim : IsLimitDiagram c)
    (hc'_lim : IsLimitDiagram (Subcomplex.lift c hc_le))
    (F : simplicialJoin (Δ[1] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u})
    (hFinr : simplicialJoinInr _ K ≫ F = p)
    (h1 : Subcomplex.range (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ F) ≤
      C.subcomplex)
    (h0 : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ F = c) :
    Subcomplex.range (simplicialJoinInl _ K ≫ F) ≤ C.subcomplex := by
  let : (C.subcomplex : SSet.{u + 2}).Quasicategory := C.quasicategory_subcomplex
  let pC : K ⟶ (C.subcomplex : SSet.{u + 2}) := Subcomplex.lift p hp
  have hpC : pC ≫ C.subcomplex.ι = p := Subcomplex.lift_ι p hp
  let c' : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (C.subcomplex : SSet.{u + 2}) :=
    Subcomplex.lift c hc_le
  have hc'_ι : c' ≫ C.subcomplex.ι = c := Subcomplex.lift_ι c hc_le
  have hc'_base : simplicialJoinInr _ K ≫ c' = pC := by
    apply (cancel_mono C.subcomplex.ι).1; rw [Category.assoc, hc'_ι, hc_base, hpC]
  let c₁ : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (C.subcomplex : SSet.{u + 2}) :=
    Subcomplex.lift (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ F) h1
  have hc₁_ι : c₁ ≫ C.subcomplex.ι =
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ F := Subcomplex.lift_ι _ _
  have hc₁_base : simplicialJoinInr _ K ≫ c₁ = pC := by
    apply (cancel_mono C.subcomplex.ι).1
    rw [Category.assoc, hc₁_ι, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
      hFinr, hpC]
  let v₁C : (simplicialOvercategory pC) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv pC).symm ⟨c₁, hc₁_base⟩
  let vc' : (simplicialOvercategory pC) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv pC).symm ⟨c', hc'_base⟩
  have hvc'_fin : IsFinal (simplicialOvercategory pC) vc' :=
    (isInfinityLimit_iff_isLimitDiagram pC vc').2 (by rw [Equiv.apply_symm_apply]; exact hc'_lim)
  let b1 : (∂Δ[1] : SSet.{u + 2}) ⟶ simplicialOvercategory pC := boundaryOneDesc v₁C vc'
  have hb1_last : b1.app (op ⦋0⦌) (boundaryLastVertex 0) = vc' := boundaryOneDesc_last v₁C vc'
  obtain ⟨eFC_map, heFC⟩ := hvc'_fin 0 b1 hb1_last
  let FC : simplicialJoin (Δ[1] : SSet.{u + 2}) K ⟶ (C.subcomplex : SSet.{u + 2}) :=
    (simplicialOvercategoryHomEquiv pC Δ[1] eFC_map).val
  have hFC_base : simplicialJoinInr _ K ≫ FC = pC :=
    (simplicialOvercategoryHomEquiv pC Δ[1] eFC_map).property
  have hFC1 : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ FC = c₁ := by
    have hFirstι : SSet.yonedaEquiv.symm (boundaryFirstVertex.{u + 2} 0) ≫
        (∂Δ[1] : (Δ[1] : SSet.{u + 2}).Subcomplex).ι = stdSimplex.δ (1 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl
    have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ eFC_map = SSet.yonedaEquiv.symm v₁C := by
      rw [← hFirstι, Category.assoc, heFC]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact boundaryOneDesc_first v₁C vc'
    have hEq := congrArg (fun m ↦ (simplicialOvercategoryHomEquiv pC Δ[0] m).val) hδ1
    rw [simplicialOvercategoryHomEquiv_naturality, ← simplicialOvercategoryVertexEquiv_apply_val] at hEq
    simpa [FC, v₁C] using hEq
  have hFC0 : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ FC = c' := by
    have hLastι : SSet.yonedaEquiv.symm (boundaryLastVertex.{u + 2} 0) ≫
        (∂Δ[1] : (Δ[1] : SSet.{u + 2}).Subcomplex).ι = stdSimplex.δ (0 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl
    have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ eFC_map = SSet.yonedaEquiv.symm vc' := by
      rw [← hLastι, Category.assoc, heFC]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hb1_last
    have hEq := congrArg (fun m ↦ (simplicialOvercategoryHomEquiv pC Δ[0] m).val) hδ0
    rw [simplicialOvercategoryHomEquiv_naturality, ← simplicialOvercategoryVertexEquiv_apply_val] at hEq
    simpa [FC, vc'] using hEq
  let vc : (simplicialOvercategory p) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv p).symm ⟨c, hc_base⟩
  have hvc_fin : IsFinal (simplicialOvercategory p) vc :=
    (isInfinityLimit_iff_isLimitDiagram p vc).2 (by rw [Equiv.apply_symm_apply]; exact hc_lim)
  let v₁ : (simplicialOvercategory p) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv p).symm
      ⟨c₁ ≫ C.subcomplex.ι, by rw [← Category.assoc, hc₁_base, hpC]⟩
  let eF_map : (Δ[1] : SSet.{u + 2}) ⟶ simplicialOvercategory p :=
    (simplicialOvercategoryHomEquiv p Δ[1]).symm ⟨F, hFinr⟩
  let eFC_amb_map : (Δ[1] : SSet.{u + 2}) ⟶ simplicialOvercategory p :=
    (simplicialOvercategoryHomEquiv p Δ[1]).symm
      ⟨FC ≫ C.subcomplex.ι, by rw [← Category.assoc, hFC_base, hpC]⟩
  let eF : (simplicialOvercategory p).Edge v₁ vc :=
    Edge.mk (SSet.yonedaEquiv eF_map)
      (by
        apply (simplicialOvercategoryVertexEquiv p).injective; apply Subtype.ext
        rw [delta_yonedaEquiv, simplicialOvercategoryVertexEquiv_apply_val,
          Equiv.symm_apply_apply, simplicialOvercategoryHomEquiv_naturality]
        dsimp only [eF_map, v₁]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hc₁_ι.symm)
      (by
        apply (simplicialOvercategoryVertexEquiv p).injective; apply Subtype.ext
        rw [delta_yonedaEquiv, simplicialOvercategoryVertexEquiv_apply_val,
          Equiv.symm_apply_apply, simplicialOvercategoryHomEquiv_naturality]
        dsimp only [eF_map, vc]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact h0)
  let eFC_amb : (simplicialOvercategory p).Edge v₁ vc :=
    Edge.mk (SSet.yonedaEquiv eFC_amb_map)
      (by
        apply (simplicialOvercategoryVertexEquiv p).injective; apply Subtype.ext
        rw [delta_yonedaEquiv, simplicialOvercategoryVertexEquiv_apply_val,
          Equiv.symm_apply_apply, simplicialOvercategoryHomEquiv_naturality]
        dsimp only [eFC_amb_map, v₁]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        change simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ FC ≫ C.subcomplex.ι = _
        rw [← Category.assoc, hFC1])
      (by
        apply (simplicialOvercategoryVertexEquiv p).injective; apply Subtype.ext
        rw [delta_yonedaEquiv, simplicialOvercategoryVertexEquiv_apply_val,
          Equiv.symm_apply_apply, simplicialOvercategoryHomEquiv_naturality]
        dsimp only [eFC_amb_map, vc]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        change simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ FC ≫ C.subcomplex.ι = _
        rw [← Category.assoc, hFC0, hc'_ι])
  have hHoEq : HomotopyCategory.homMk (eFC_amb.map (overcategoryApexProj p)) =
      HomotopyCategory.homMk (eF.map (overcategoryApexProj p)) := by
    have h1 := homMk_eq_of_isFinal hvc_fin eFC_amb eF
    exact congrArg (mapHomotopyCategory (overcategoryApexProj p)).map h1
  have hHomApex : AreHomotopic (edgeFunctor (eFC_amb.map (overcategoryApexProj p)))
      (edgeFunctor (eF.map (overcategoryApexProj p))) :=
    areHomotopic_of_homMk_eq hHoEq
  have hApexF_eq : SSet.yonedaEquiv.symm (eF.map (overcategoryApexProj p)).edge =
      simplicialJoinInl _ K ≫ F := by
    have h2 : SSet.yonedaEquiv.symm (eF.map (overcategoryApexProj p)).edge =
        eF_map ≫ overcategoryApexProj p := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      rfl
    rw [h2, overcategoryApexProj_comp_hom]
    dsimp only [eF_map]; rw [Equiv.apply_symm_apply]
  have hApexFC_eq : SSet.yonedaEquiv.symm (eFC_amb.map (overcategoryApexProj p)).edge =
      (simplicialJoinInl _ K ≫ FC) ≫ C.subcomplex.ι := by
    have h2 : SSet.yonedaEquiv.symm (eFC_amb.map (overcategoryApexProj p)).edge =
        eFC_amb_map ≫ overcategoryApexProj p := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      rfl
    rw [h2, overcategoryApexProj_comp_hom, Category.assoc]
    dsimp only [eFC_amb_map]; rw [Equiv.apply_symm_apply]
  have hFC_apex_mem : (eFC_amb.map (overcategoryApexProj p)).edge ∈ C.subcomplex.obj (op ⦋1⦌) := by
    have h2 : (eFC_amb.map (overcategoryApexProj p)).edge =
        C.subcomplex.ι.app (op ⦋1⦌) (SSet.yonedaEquiv (simplicialJoinInl _ K ≫ FC)) := by
      apply SSet.yonedaEquiv.symm.injective
      rw [hApexFC_eq, ← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply]
    rw [h2]
    exact (SSet.yonedaEquiv (simplicialJoinInl _ K ≫ FC)).property
  obtain ⟨hSrcC, hTgtC, hHomFC⟩ := (C.mem_subcomplex_edge_iff _).1 hFC_apex_mem
  let : (catInfinity.vertexEquiv ((overcategoryApexProj p).app (op ⦋0⦌) v₁)).1.Quasicategory :=
    (catInfinity.vertexEquiv _).2
  let : (catInfinity.vertexEquiv ((overcategoryApexProj p).app (op ⦋0⦌) vc)).1.Quasicategory :=
    (catInfinity.vertexEquiv _).2
  have hF_apex_mem : (eF.map (overcategoryApexProj p)).edge ∈ C.subcomplex.obj (op ⦋1⦌) :=
    (C.mem_subcomplex_edge_iff _).2
      ⟨hSrcC, hTgtC, C.hom_of_areHomotopic hSrcC hTgtC hHomApex hHomFC⟩
  rw [← hApexF_eq]
  exact range_yonedaEquiv_symm_edge_le C hF_apex_mem

/-- **Ambient limit closure (`IsClosedUnderSmallLimitDiagrams`) for replete subcategories.**
If `C : CatInfinitySubcategory.{u + 1}` satisfies `SatisfiesSmallProductLimitCriterion` and
`SatisfiesHomotopyPullbackLimitCriterion`, then `C.subcomplex` is closed under all `u`-small
limit diagrams in `largeCatInfinity.{u}` in the exact sense of `PrRKappaLimits`:
1. Every `u`-small limit cone `c` in `largeCatInfinity.{u}` whose base lies in `C.subcomplex`
   itself lies in `C.subcomplex`;
2. Every overcategory edge `F : Δ[1] ⋆ K ⟶ largeCatInfinity.{u}` from a cone in `C.subcomplex`
   to `c` has its apex edge `simplicialJoinInl _ K ≫ F` in `C.subcomplex`. -/
theorem isClosedUnderSmallLimitDiagrams_subcomplex (C : CatInfinitySubcategory.{u + 1})
    (hProd : SatisfiesSmallProductLimitCriterion.{u} C)
    (hPb : C.SatisfiesHomotopyPullbackLimitCriterion) :
    IsClosedUnderSmallLimitDiagrams.{u} C.subcomplex := by
  intro K _ c hp hc
  let : (C.subcomplex : SSet.{u + 2}).Quasicategory := C.quasicategory_subcomplex
  let p : K ⟶ largeCatInfinity.{u} := simplicialJoinInr _ K ≫ c
  let pC : K ⟶ (C.subcomplex : SSet.{u + 2}) := Subcomplex.lift p hp
  have hpC : pC ≫ C.subcomplex.ι = p := Subcomplex.lift_ι p hp
  obtain ⟨cC, hcC_base, hcC_lim⟩ := admitsSmallLimitsOfSize_subcomplex C hProd hPb pC
  have hcC_amb : IsLimitDiagram (cC ≫ C.subcomplex.ι) :=
    preservesSmallLimitsOfSize_subcomplex_ι C hProd hPb cC hcC_lim
  have hcC_base_amb : simplicialJoinInr _ K ≫ (cC ≫ C.subcomplex.ι) = p := by
    change (simplicialLeftConeDiagram.app K ≫ cC) ≫ C.subcomplex.ι = p
    rw [hcC_base, hpC]
  let vC : (simplicialOvercategory p) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv p).symm ⟨cC ≫ C.subcomplex.ι, hcC_base_amb⟩
  let vc : (simplicialOvercategory p) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv p).symm ⟨c, rfl⟩
  have hvC_fin : IsFinal (simplicialOvercategory p) vC :=
    (isInfinityLimit_iff_isLimitDiagram p vC).2 (by
      rw [Equiv.apply_symm_apply]; exact hcC_amb)
  have hvc_fin : IsFinal (simplicialOvercategory p) vc :=
    (isInfinityLimit_iff_isLimitDiagram p vc).2 (by
      rw [Equiv.apply_symm_apply]; exact hc)
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  obtain ⟨eOver, hInvOver⟩ := exists_edge_invStruct_of_isFinal hvC_fin hvc_fin
  let E : simplicialJoin (Δ[1] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u} :=
    (simplicialOvercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm eOver.edge)).val
  have hE_base : simplicialJoinInr _ K ≫ E = p :=
    (simplicialOvercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm eOver.edge)).property
  have hE_face (i : Fin 2) (v : (simplicialOvercategory p) _⦋0⦌)
      (hv : (simplicialOvercategory p).δ i eOver.edge = v) :
      simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 K) ≫ E =
        (simplicialOvercategoryVertexEquiv p v).val := by
    have hδ : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm eOver.edge = SSet.yonedaEquiv.symm v := by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hv
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← hδ,
      simplicialOvercategoryHomEquiv_naturality]
  have hE1 : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ E =
      cC ≫ C.subcomplex.ι := by
    rw [hE_face 1 vC eOver.src_eq, Equiv.apply_symm_apply]
  have hE0 : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ E = c := by
    rw [hE_face 0 vc eOver.tgt_eq, Equiv.apply_symm_apply]
  let eApex : (largeCatInfinity.{u}).Edge
      ((overcategoryApexProj p).app (op ⦋0⦌) vC)
      ((overcategoryApexProj p).app (op ⦋0⦌) vc) :=
    eOver.map (overcategoryApexProj p)
  have hInvApex : Nonempty eApex.InvStruct := ⟨hInvOver.some.map (overcategoryApexProj p)⟩
  have hApexEquiv : SSet.categoricalEquivalences (edgeFunctor eApex) :=
    categoricalEquivalences_of_invStruct eApex hInvApex
  have hApexMap : SSet.yonedaEquiv.symm eApex.edge = simplicialJoinInl _ K ≫ E := by
    have h1 : SSet.yonedaEquiv.symm eApex.edge =
        SSet.yonedaEquiv.symm eOver.edge ≫ overcategoryApexProj p := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    rw [h1, overcategoryApexProj_comp_hom]
  have hvC_apex : (overcategoryApexProj p).app (op ⦋0⦌) vC =
      SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ cC ≫ C.subcomplex.ι) := by
    have h1 : SSet.yonedaEquiv.symm ((overcategoryApexProj p).app (op ⦋0⦌) vC) =
        SSet.yonedaEquiv.symm vC ≫ overcategoryApexProj p := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv ((overcategoryApexProj p).app (op ⦋0⦌) vC),
      h1, overcategoryApexProj_comp_hom, ← simplicialOvercategoryVertexEquiv_apply_val]
    dsimp only [vC]
    rw [Equiv.apply_symm_apply]
    rfl
  have hvc_apex : (overcategoryApexProj p).app (op ⦋0⦌) vc =
      SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c) := by
    have h1 : SSet.yonedaEquiv.symm ((overcategoryApexProj p).app (op ⦋0⦌) vc) =
        SSet.yonedaEquiv.symm vc ≫ overcategoryApexProj p := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv ((overcategoryApexProj p).app (op ⦋0⦌) vc),
      h1, overcategoryApexProj_comp_hom, ← simplicialOvercategoryVertexEquiv_apply_val]
    dsimp only [vc]
    rw [Equiv.apply_symm_apply]
    rfl
  have hObj_vC : C.obj (catInfinity.vertexEquiv ((overcategoryApexProj p).app (op ⦋0⦌) vC)).1 := by
    rw [hvC_apex, ← Category.assoc, SSet.yonedaEquiv_comp]
    exact (C.mem_subcomplex_vertex_iff _).1
      (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ cC)).property
  let : (catInfinity.vertexEquiv ((overcategoryApexProj p).app (op ⦋0⦌) vC)).1.Quasicategory :=
    (catInfinity.vertexEquiv _).2
  let : (catInfinity.vertexEquiv ((overcategoryApexProj p).app (op ⦋0⦌) vc)).1.Quasicategory :=
    (catInfinity.vertexEquiv _).2
  have hObj_vc : C.obj (catInfinity.vertexEquiv ((overcategoryApexProj p).app (op ⦋0⦌) vc)).1 :=
    C.obj_of_categoricalEquivalence hApexEquiv hObj_vC
  have hApex_mem : eApex.edge ∈ C.subcomplex.obj (op ⦋1⦌) :=
    (C.mem_subcomplex_edge_iff eApex).2
      ⟨hObj_vC, hObj_vc, C.hom_of_categoricalEquivalence hObj_vC hObj_vc hApexEquiv⟩
  have hc_le : Subcomplex.range c ≤ C.subcomplex :=
    range_limitCone_le_subcomplex C c hp cC hcC_base_amb E hE1 hE0 hvC_apex hvc_apex
      eApex hApexEquiv hApexMap hObj_vC hObj_vc
  have hE_le : Subcomplex.range E ≤ C.subcomplex :=
    range_joinOne_le_subcomplex C E
      (by rw [← hApexMap]; exact range_yonedaEquiv_symm_edge_le C hApex_mem)
      (by rw [hE_base]; exact hp)
      (by rw [hE1]; exact range_comp_ι_le C.subcomplex cC)
      (by rw [hE0]; exact hc_le)
  have hc'_lim : IsLimitDiagram (Subcomplex.lift c hc_le) :=
    isLimitDiagram_lift_of_invStruct C p c rfl hp cC hcC_base hcC_lim hc_le
      (by dsimp [vC]; rw [Equiv.apply_symm_apply])
      (by dsimp [vc]; rw [Equiv.apply_symm_apply])
      eOver hInvOver hE_le hObj_vC hObj_vc
  exact ⟨hc_le, fun F hFinr h1 h0 ↦
    apex_edge_mem_of_isLimitDiagram C p hp c rfl hc_le hc hc'_lim F hFinr h1 h0⟩

/-! ### Section 2: Complete HTT Remark 5.4.7.13 (First Bullet) & `Pr^R_κ` Cited Input -/

/-- **HTT Remark 5.4.7.13 (first bullet, colimits), full Hypothesis (a) (existence).**
For any class `𝒦 : ObjectProperty SSet.{u + 1}` of indexing simplicial sets (in particular any
indexed family `indexedShapes K`), the subcategory `(colimitSubcategory 𝒦).subcomplex` of
`largeCatInfinity.{u}` admits all `u`-small limits. -/
theorem colimitSubcategory_admitsSmallLimitsOfSize (𝒦 : ObjectProperty SSet.{u + 1}) :
    AdmitsSmallLimitsOfSize.{u, u + 2} ((colimitSubcategory 𝒦).subcomplex : SSet.{u + 2}) :=
  admitsSmallLimitsOfSize_subcomplex (colimitSubcategory 𝒦)
    (satisfiesSmallProductLimitCriterion_of_product
      (colimitSubcategory_satisfiesProductLimitCriterion 𝒦))
    (colimitSubcategory_satisfiesHomotopyPullbackLimitCriterion 𝒦)

/-- **HTT Remark 5.4.7.13 (first bullet, colimits), full Hypothesis (a) (preservation).**
The literal inclusion `(colimitSubcategory 𝒦).subcomplex.ι` into `largeCatInfinity.{u}` preserves
all `u`-small limits. -/
theorem colimitSubcategory_preservesSmallLimitsOfSize_ι (𝒦 : ObjectProperty SSet.{u + 1}) :
    PreservesSmallLimitsOfSize.{u, u + 2} (colimitSubcategory 𝒦).subcomplex.ι :=
  preservesSmallLimitsOfSize_subcomplex_ι (colimitSubcategory 𝒦)
    (satisfiesSmallProductLimitCriterion_of_product
      (colimitSubcategory_satisfiesProductLimitCriterion 𝒦))
    (colimitSubcategory_satisfiesHomotopyPullbackLimitCriterion 𝒦)

/-- **HTT Remark 5.4.7.13 (first bullet, colimits), closure form.** -/
theorem colimitSubcategory_isClosedUnderSmallLimitDiagrams (𝒦 : ObjectProperty SSet.{u + 1}) :
    IsClosedUnderSmallLimitDiagrams.{u} (colimitSubcategory 𝒦).subcomplex :=
  isClosedUnderSmallLimitDiagrams_subcomplex (colimitSubcategory 𝒦)
    (satisfiesSmallProductLimitCriterion_of_product
      (colimitSubcategory_satisfiesProductLimitCriterion 𝒦))
    (colimitSubcategory_satisfiesHomotopyPullbackLimitCriterion 𝒦)

/-- **HTT Remark 5.4.7.13 (first bullet, limits), full Hypothesis (a) (existence).** -/
theorem limitSubcategory_admitsSmallLimitsOfSize (𝒦 : ObjectProperty SSet.{u + 1}) :
    AdmitsSmallLimitsOfSize.{u, u + 2} ((limitSubcategory 𝒦).subcomplex : SSet.{u + 2}) :=
  admitsSmallLimitsOfSize_subcomplex (limitSubcategory 𝒦)
    (satisfiesSmallProductLimitCriterion_of_product
      (limitSubcategory_satisfiesProductLimitCriterion 𝒦))
    (limitSubcategory_satisfiesHomotopyPullbackLimitCriterion 𝒦)

/-- **HTT Remark 5.4.7.13 (first bullet, limits), full Hypothesis (a) (preservation).** -/
theorem limitSubcategory_preservesSmallLimitsOfSize_ι (𝒦 : ObjectProperty SSet.{u + 1}) :
    PreservesSmallLimitsOfSize.{u, u + 2} (limitSubcategory 𝒦).subcomplex.ι :=
  preservesSmallLimitsOfSize_subcomplex_ι (limitSubcategory 𝒦)
    (satisfiesSmallProductLimitCriterion_of_product
      (limitSubcategory_satisfiesProductLimitCriterion 𝒦))
    (limitSubcategory_satisfiesHomotopyPullbackLimitCriterion 𝒦)

/-- **HTT Remark 5.4.7.13 (first bullet, limits), closure form.** -/
theorem limitSubcategory_isClosedUnderSmallLimitDiagrams (𝒦 : ObjectProperty SSet.{u + 1}) :
    IsClosedUnderSmallLimitDiagrams.{u} (limitSubcategory 𝒦).subcomplex :=
  isClosedUnderSmallLimitDiagrams_subcomplex (limitSubcategory 𝒦)
    (satisfiesSmallProductLimitCriterion_of_product
      (limitSubcategory_satisfiesProductLimitCriterion 𝒦))
    (limitSubcategory_satisfiesHomotopyPullbackLimitCriterion 𝒦)

/-- **HTT Remark 5.4.7.13 (first bullet, colimits) — complete Hypotheses (a), (b), and (c).** -/
theorem colimitSubcategory_remark_5_4_7_13 (𝒦 : ObjectProperty SSet.{u + 1}) :
    AdmitsSmallLimitsOfSize.{u, u + 2} ((colimitSubcategory 𝒦).subcomplex : SSet.{u + 2}) ∧
    PreservesSmallLimitsOfSize.{u, u + 2} (colimitSubcategory 𝒦).subcomplex.ι ∧
    (colimitSubcategory 𝒦).SatisfiesArrowObjectCriterion ∧
    (colimitSubcategory 𝒦).SatisfiesArrowMorphismCriterion :=
  ⟨colimitSubcategory_admitsSmallLimitsOfSize 𝒦,
    colimitSubcategory_preservesSmallLimitsOfSize_ι 𝒦,
    colimitSubcategory_satisfiesArrowObjectCriterion 𝒦,
    colimitSubcategory_satisfiesArrowMorphismCriterion 𝒦⟩

/-- **HTT Remark 5.4.7.13 (first bullet, limits) — complete Hypotheses (a), (b), and (c).** -/
theorem limitSubcategory_remark_5_4_7_13 (𝒦 : ObjectProperty SSet.{u + 1}) :
    AdmitsSmallLimitsOfSize.{u, u + 2} ((limitSubcategory 𝒦).subcomplex : SSet.{u + 2}) ∧
    PreservesSmallLimitsOfSize.{u, u + 2} (limitSubcategory 𝒦).subcomplex.ι ∧
    (limitSubcategory 𝒦).SatisfiesArrowObjectCriterion ∧
    (limitSubcategory 𝒦).SatisfiesArrowMorphismCriterion :=
  ⟨limitSubcategory_admitsSmallLimitsOfSize 𝒦,
    limitSubcategory_preservesSmallLimitsOfSize_ι 𝒦,
    limitSubcategory_satisfiesArrowObjectCriterion 𝒦,
    limitSubcategory_satisfiesArrowMorphismCriterion 𝒦⟩

/-- For every regular cardinal `κ : Cardinal.{u}`, the subcategory `largeCatKappaFiltered.{u} κ`
of `PrRKappaLimits` coincides identically with
`(colimitSubcategory (smallFilteredShapes.{u, u + 1, u} κ)).subcomplex`. -/
theorem largeCatKappaFiltered_eq_colimitSubcategory {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    largeCatKappaFiltered.{u} κ =
      (colimitSubcategory (smallFilteredShapes.{u, u + 1, u} κ)).subcomplex := by
  let C := colimitSubcategory (smallFilteredShapes.{u, u + 1, u} κ)
  apply le_antisymm
  · intro n σ hσ
    apply (C.mem_subcomplex_iff_edges σ).2
    intro θ
    let e := (largeCatInfinity.{u}).map θ.op σ
    have hSrc : HasSmallKappaFilteredColimits.{u + 1, u, u}
        (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).1 κ := by
      have h1 := hσ.1 (SimplexCategory.δ (1 : Fin 2) ≫ θ)
      rw [op_comp, Functor.map_comp] at h1
      exact h1
    have hTgt : HasSmallKappaFilteredColimits.{u + 1, u, u}
        (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).1 κ := by
      have h0 := hσ.1 (SimplexCategory.δ (0 : Fin 2) ≫ θ)
      rw [op_comp, Functor.map_comp] at h0
      exact h0
    have hEdge : catInfinity.EdgeSatisfies (fun _ _ G ↦ IsSmallKappaContinuous.{u + 1, u, u} G κ)
        (SSet.yonedaEquiv.symm e) := hσ.2 θ
    rw [mem_subcomplex_edge_iff_oneSimplex]
    let : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).1.Quasicategory :=
      (catInfinity.vertexEquiv _).2
    let : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).1.Quasicategory :=
      (catInfinity.vertexEquiv _).2
    refine ⟨(admitsColimitsIndexedBy_smallFilteredShapes_iff hκ).2 hSrc,
      (admitsColimitsIndexedBy_smallFilteredShapes_iff hκ).2 hTgt, ?_⟩
    let edgeF : CoherentNerveEdge
        (show catInfinitySimplicial.{u + 1} from
          catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e))
        (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)) :=
      ⟨SSet.yonedaEquiv.symm e,
        by
          change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
            SSet.yonedaEquiv.symm e)) = _
          rw [← delta_yonedaEquiv, Equiv.apply_symm_apply],
        by
          change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
            SSet.yonedaEquiv.symm e)) = _
          rw [← delta_yonedaEquiv, Equiv.apply_symm_apply]⟩
    have hCont : IsSmallKappaContinuous.{u + 1, u, u} (catInfinityOneSimplexFunctor e) κ :=
      hEdge _ _ edgeF rfl
    exact (preservesColimitsIndexedBy_smallFilteredShapes_iff hSrc _).2 hCont
  · intro n σ hσ
    refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
    · have hv := (C.mem_subcomplex_vertex_iff _).1 (C.subcomplex.map i.op hσ)
      let : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).map i.op σ)).1.Quasicategory :=
        (catInfinity.vertexEquiv _).2
      exact (admitsColimitsIndexedBy_smallFilteredShapes_iff hκ).1 hv
    · intro A B f hf
      have he := (mem_subcomplex_edge_iff_oneSimplex C _).1 (C.subcomplex.map θ.op hσ)
      let e := (largeCatInfinity.{u}).map θ.op σ
      have hSrcEq : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e) = A := by
        rw [← Equiv.apply_symm_apply SSet.yonedaEquiv e, delta_yonedaEquiv, ← hf]; exact f.property.1
      have hTgtEq : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e) = B := by
        rw [← Equiv.apply_symm_apply SSet.yonedaEquiv e, delta_yonedaEquiv, ← hf]; exact f.property.2
      have hEq : catInfinityOneSimplexFunctor e =
          eqToHom (congrArg Subtype.val hSrcEq) ≫ catInfinity.edgeEquiv A B f ≫
            eqToHom (congrArg Subtype.val hTgtEq.symm) := by
        have hSymm := catInfinity_edgeEquiv_symm_eqToHom (C₀' := A) (C₁' := B) rfl rfl e hSrcEq hTgtEq
        have hInj := (catInfinity.edgeEquiv A B).symm.injective
          (Subtype.ext (hSymm.trans (hf.symm.trans
            (congrArg Subtype.val (Equiv.symm_apply_apply (catInfinity.edgeEquiv A B) f)).symm)))
        have hCancel := congrArg (fun m ↦ eqToHom (congrArg Subtype.val hSrcEq) ≫ m ≫
          eqToHom (congrArg Subtype.val hTgtEq.symm)) hInj
        simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, Category.comp_id] using hCancel
      have hfPres : PreservesColimitsIndexedBy (smallFilteredShapes.{u, u + 1, u} κ)
          (catInfinity.edgeEquiv A B f) := by
        have h1 : PreservesColimitsIndexedBy (smallFilteredShapes.{u, u + 1, u} κ)
            (eqToHom (congrArg Subtype.val hSrcEq.symm) ≫ catInfinityOneSimplexFunctor e ≫
              eqToHom (congrArg Subtype.val hTgtEq)) :=
          hom_of_eqToHom_both C (congrArg Subtype.val hSrcEq.symm)
            (congrArg Subtype.val hTgtEq) he.2.2
        rw [hEq] at h1
        simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.comp_id] using h1
      let : A.1.Quasicategory := A.2
      let : B.1.Quasicategory := B.2
      have hA : HasSmallKappaFilteredColimits.{u + 1, u, u} A.1 κ :=
        (admitsColimitsIndexedBy_smallFilteredShapes_iff hκ).1 (hSrcEq ▸ he.1)
      exact (preservesColimitsIndexedBy_smallFilteredShapes_iff hA _).1 hfPres

/-- **Discharged Remark 5.4.7.13 cited input of `PrRKappaLimits`.**
For every regular cardinal `κ : Cardinal.{u}`, `largeCatKappaFiltered.{u} κ` satisfies
`IsClosedUnderSmallLimitDiagrams`. -/
theorem largeCatKappaFiltered_isClosedUnderSmallLimitDiagrams {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsClosedUnderSmallLimitDiagrams.{u} (largeCatKappaFiltered.{u} κ) := by
  rw [largeCatKappaFiltered_eq_colimitSubcategory hκ]
  exact colimitSubcategory_isClosedUnderSmallLimitDiagrams (smallFilteredShapes.{u, u + 1, u} κ)

/-! ### Section 3: Full `LimitClosedCatSubcategory` Instantiation for HTT Proposition 5.4.7.11 -/

/-- Dual of `colimitDiagrams_limit_categoricalFibrationTower` for limits in a tower of
categorical fibrations between quasicategories. -/
theorem limitDiagrams_limit_categoricalFibrationTower {K : SSet.{v}}
    (F : ℕᵒᵖ ⥤ SSet.{v}) (hF : ∀ n : ℕ, (F.obj (op n)).Quasicategory)
    (hfib : ∀ n : ℕ, categoricalFibrations (F.map (homOfLE (Nat.le_add_right n 1)).op))
    (hlim : ∀ (n : ℕ) (p : K ⟶ F.obj (op n)),
      ∃ c : simplicialLeftCone K ⟶ F.obj (op n),
        simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c)
    (hpres : ∀ (n : ℕ) (c : simplicialLeftCone K ⟶ F.obj (op (n + 1))),
      IsLimitDiagram c → IsLimitDiagram (c ≫ F.map (homOfLE (Nat.le_add_right n 1)).op)) :
    (limit F).Quasicategory ∧
      (∀ p : K ⟶ limit F, ∃ c : simplicialLeftCone K ⟶ limit F,
        simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c) ∧
      (∀ c : simplicialLeftCone K ⟶ limit F,
        IsLimitDiagram c ↔ ∀ n : ℕ, IsLimitDiagram (c ≫ limit.π F (op n))) := by
  let : opFunctor.{v}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : PreservesLimits opFunctor.{v} :=
    SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  let Fop : ℕᵒᵖ ⥤ SSet.{v} := F ⋙ opFunctor.{v}
  have hFop : ∀ n : ℕ, (Fop.obj (op n)).Quasicategory := fun n ↦
    letI := hF n; quasicategory_op
  have hfibOp : ∀ n : ℕ, categoricalFibrations (Fop.map (homOfLE (Nat.le_add_right n 1)).op) :=
    fun n ↦ (categoricalFibrations_op_iff _).2 (hfib n)
  have hcolimOp : ∀ (n : ℕ) (p : K.op ⟶ Fop.obj (op n)),
      ∃ c : simplicialRightCone K.op ⟶ Fop.obj (op n),
        simplicialRightConeDiagram.app K.op ≫ c = p ∧ IsColimitDiagram c := by
    intro n p
    let p₀ : K ⟶ F.obj (op n) := SSet.opEquivalence.fullyFaithfulFunctor.preimage p
    obtain ⟨c, hc, hLim⟩ := hlim n p₀
    refine ⟨oppositeLimitConeDiagram c, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite c).1 hLim⟩
    change simplicialRightConeDiagram.app K.op ≫ (simplicialLeftConeOpIso K).inv ≫
      opFunctor.map c = p
    rw [← Category.assoc, simplicialLeftConeOpIso_inv_diagram, ← opFunctor.map_comp, hc]
    exact SSet.opEquivalence.fullyFaithfulFunctor.map_preimage p
  have hpresOp : ∀ (n : ℕ) (c : simplicialRightCone K.op ⟶ Fop.obj (op (n + 1))),
      IsColimitDiagram c → IsColimitDiagram (c ≫ Fop.map (homOfLE (Nat.le_add_right n 1)).op) := by
    intro n c hc
    let c₀ : simplicialLeftCone K ⟶ F.obj (op (n + 1)) :=
      SSet.opEquivalence.fullyFaithfulFunctor.preimage ((simplicialLeftConeOpIso K).hom ≫ c)
    have hc₀ : oppositeLimitConeDiagram c₀ = c := by
      change (simplicialLeftConeOpIso K).inv ≫ SSet.opEquivalence.functor.map c₀ = c
      rw [SSet.opEquivalence.fullyFaithfulFunctor.map_preimage, Iso.inv_hom_id_assoc]
    have hLim : IsLimitDiagram (c₀ ≫ F.map (homOfLE (Nat.le_add_right n 1)).op) :=
      hpres n c₀ ((isLimitDiagram_iff_isColimitDiagram_opposite c₀).2 (hc₀.symm ▸ hc))
    have h' := (isLimitDiagram_iff_isColimitDiagram_opposite _).1 hLim
    change IsColimitDiagram ((simplicialLeftConeOpIso K).inv ≫
      opFunctor.map (c₀ ≫ F.map (homOfLE (Nat.le_add_right n 1)).op)) at h'
    rw [opFunctor.map_comp, ← Category.assoc] at h'
    change IsColimitDiagram (oppositeLimitConeDiagram c₀ ≫ Fop.map _) at h'
    rwa [hc₀] at h'
  obtain ⟨hQop, hExOp, hDetOp⟩ :=
    colimitDiagrams_limit_categoricalFibrationTower Fop hFop hfibOp hcolimOp hpresOp
  let eLim : (limit F).op ≅ limit Fop := preservesLimitIso opFunctor.{v} F
  have hQlimOp : (limit F).op.Quasicategory := quasicategory_of_iso eLim.symm
  have hQlim : (limit F).Quasicategory := by
    let : ((opFunctor ⋙ opFunctor).obj (limit F)).Quasicategory := quasicategory_op
    exact quasicategory_of_iso (opFunctorCompOpFunctorIso.app (limit F))
  have heLim_π (n : ℕ) : eLim.hom ≫ limit.π Fop (op n) = opFunctor.map (limit.π F (op n)) :=
    preservesLimitIso_hom_π opFunctor.{v} F (op n)
  refine ⟨hQlim, fun p ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨cOp, hcOp, hColOp⟩ := hExOp (opFunctor.map p ≫ eLim.hom)
    let c₀ : simplicialLeftCone K ⟶ limit F :=
      SSet.opEquivalence.fullyFaithfulFunctor.preimage
        ((simplicialLeftConeOpIso K).hom ≫ cOp ≫ eLim.inv)
    have hc₀ : oppositeLimitConeDiagram c₀ = cOp ≫ eLim.inv := by
      change (simplicialLeftConeOpIso K).inv ≫ SSet.opEquivalence.functor.map c₀ = _
      rw [SSet.opEquivalence.fullyFaithfulFunctor.map_preimage, Iso.inv_hom_id_assoc]
    refine ⟨c₀, ?_, ?_⟩
    · apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
      change opFunctor.map (simplicialLeftConeDiagram.app K ≫ c₀) = opFunctor.map p
      rw [opFunctor.map_comp, ← simplicialLeftConeOpIso_inv_diagram, Category.assoc]
      change simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram c₀ = _
      rw [hc₀, ← Category.assoc]
      change (simplicialJoinInl K.op Δ[0] ≫ cOp) ≫ eLim.inv = opFunctor.map p
      rw [hcOp, Category.assoc, eLim.hom_inv_id, Category.comp_id]
    · apply (isLimitDiagram_iff_isColimitDiagram_opposite c₀).2
      rw [hc₀]
      exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso eLim.inv) cOp).2 hColOp
  · rw [isLimitDiagram_iff_isColimitDiagram_opposite c]
    have hStep : IsColimitDiagram (oppositeLimitConeDiagram c) ↔
        IsColimitDiagram (oppositeLimitConeDiagram c ≫ eLim.hom) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso eLim.hom) (oppositeLimitConeDiagram c)).symm
    rw [hStep, hDetOp]
    refine forall_congr' fun n ↦ ?_
    rw [Category.assoc, heLim_π, isLimitDiagram_iff_isColimitDiagram_opposite]
    have hEq : oppositeLimitConeDiagram c ≫ opFunctor.map (limit.π F (op n)) =
        oppositeLimitConeDiagram (c ≫ limit.π F (op n)) := by
      change (simplicialLeftConeOpIso K).inv ≫ opFunctor.map c ≫ opFunctor.map (limit.π F (op n)) =
        (simplicialLeftConeOpIso K).inv ≫ opFunctor.map (c ≫ limit.π F (op n))
      rw [opFunctor.map_comp]
    rw [hEq]

/-- **Complete `LimitClosedCatSubcategory` for `𝒦`-indexed colimits** (HTT Remark 5.4.7.13,
first bullet, colimit version), supplying all inputs of HTT Proposition 5.4.7.11
(`locallyCocartesianSectionsStatement`). -/
@[expose] def colimitLimitClosedCatSubcategory (𝒦 : ObjectProperty SSet.{v}) :
    LimitClosedCatSubcategory.{u, v} where
  Obj X := X.Quasicategory ∧ AdmitsColimitsIndexedBy 𝒦 X
  Mor {X Y} f := X.Quasicategory ∧ Y.Quasicategory ∧ PreservesColimitsIndexedBy 𝒦 f
  quasicategory_of_obj h := h.1
  mor_id hX := ⟨hX.1, hX.1, PreservesColimitsIndexedBy.id 𝒦 _⟩
  mor_comp hf hg := ⟨hf.1, hg.2.1, hf.2.2.comp hg.2.2⟩
  obj_of_categoricalEquivalence f hX hY hf :=
    ⟨hY, letI := hX.1; letI := hY; AdmitsColimitsIndexedBy.of_categoricalEquivalences hf hX.2⟩
  mor_of_categoricalEquivalence f hX hY hf :=
    ⟨hX.1, hY.1,
      letI := hX.1; letI := hY.1; PreservesColimitsIndexedBy.of_categoricalEquivalences 𝒦 hf⟩
  mor_congr {X Y} f g hfg hf := by
    let : Y.Quasicategory := hf.2.1
    exact ⟨hf.1, hf.2.1,
      PreservesColimitsIndexedBy.of_areHomotopic
        ((areHomotopic_iff_functionSpaceIsoClass_eq f g).2 hfg) hf.2.2⟩
  product {I} _ D c hc hD := by
    let e : c.pt ≅ ∏ᶜ D := hc.conePointUniqueUpToIso (limit.isLimit _)
    have he_π (i : I) : e.hom ≫ Pi.π D i = c.proj i :=
      hc.conePointUniqueUpToIso_hom_comp (limit.isLimit _) ⟨i⟩
    have hProdQ : (∏ᶜ D).Quasicategory := quasicategory_pi_of_factors fun i ↦ (hD i).1
    have hPtQ : c.pt.Quasicategory := quasicategory_of_iso e.symm
    have hProdObj : AdmitsColimitsIndexedBy 𝒦 (∏ᶜ D) :=
      admitsColimitsIndexedBy_pi fun i ↦ (hD i).2
    have hPtObj : AdmitsColimitsIndexedBy 𝒦 c.pt :=
      AdmitsColimitsIndexedBy.of_categoricalEquivalences
        (categoricalEquivalences.of_isIso e.inv) hProdObj
    refine ⟨⟨hPtQ, hPtObj⟩, fun i ↦ ⟨hPtQ, (hD i).1, ?_⟩, fun {Z} hZ f ↦ ?_⟩
    · rw [← he_π i]
      exact (PreservesColimitsIndexedBy.of_categoricalEquivalences 𝒦
        (categoricalEquivalences.of_isIso e.hom)).comp (preservesColimitsIndexedBy_pi_π D i)
    · have hIso : PreservesColimitsIndexedBy 𝒦 f ↔ PreservesColimitsIndexedBy 𝒦 (f ≫ e.hom) := by
        refine ⟨fun hf ↦ hf.comp (PreservesColimitsIndexedBy.of_categoricalEquivalences 𝒦
            (categoricalEquivalences.of_isIso e.hom)), fun hfe ↦ ?_⟩
        have h := hfe.comp (PreservesColimitsIndexedBy.of_categoricalEquivalences 𝒦
          (categoricalEquivalences.of_isIso e.inv))
        rwa [Category.assoc, e.hom_inv_id, Category.comp_id] at h
      constructor
      · intro hf i
        refine ⟨hZ.1, (hD i).1, ?_⟩
        have hAll := (preservesColimitsIndexedBy_pi_iff (f ≫ e.hom)).1 (hIso.1 hf.2.2) i
        rwa [Category.assoc, he_π i] at hAll
      · intro hAll
        refine ⟨hZ.1, hPtQ, hIso.2 ((preservesColimitsIndexedBy_pi_iff (f ≫ e.hom)).2 fun i ↦ ?_)⟩
        rw [Category.assoc, he_π i]
        exact (hAll i).2.2
  pullback {P A B Q} fst snd f g hpb hg hA hB hQ hfM hgM := by
    let : A.Quasicategory := hA.1
    let : B.Quasicategory := hB.1
    let : Q.Quasicategory := hQ.1
    have hPq : P.Quasicategory := by
      have hgIso := (categoricalFibrations_iff_quasicategoryIsofibrations g).1 hg
      have hfstIso := quasicategoryIsofibrations.of_isPullback hpb.flip hgIso
      let : InnerFibration fst := ((quasicategoryIsofibrations_iff fst).1 hfstIso).1
      exact quasicategory_of_innerFibration fst
    have hJoyal : IsJoyalHomotopyCartesian snd fst g f :=
      IsJoyalHomotopyCartesian.of_isPullback hpb.flip hg
    obtain ⟨hObj, hSnd, hFst, hDet⟩ :=
      colimitSubcategory_satisfiesHomotopyPullbackLimitCriterion 𝒦 hJoyal hB.2 hA.2 hQ.2
        hgM.2.2 hfM.2.2
    refine ⟨⟨hPq, hObj⟩, ⟨hPq, hA.1, hFst⟩, ⟨hPq, hB.1, hSnd⟩, fun {Z} hZ h ↦ ?_⟩
    let : Z.Quasicategory := hZ.1
    constructor
    · intro hh
      have ⟨h1, h2⟩ := (hDet Z hZ.2 h).1 hh.2.2
      exact ⟨⟨hZ.1, hA.1, h2⟩, ⟨hZ.1, hB.1, h1⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hZ.1, hPq, (hDet Z hZ.2 h).2 ⟨h2.2.2, h1.2.2⟩⟩
  tower {F c} hc hObj hfib hMor := by
    let e : c.pt ≅ limit F := hc.conePointUniqueUpToIso (limit.isLimit F)
    have he_π (n : ℕ) : e.hom ≫ limit.π F (op n) = c.π.app (op n) :=
      hc.conePointUniqueUpToIso_hom_comp (limit.isLimit F) (op n)
    have hTower {K : SSet.{v}} (hK : 𝒦 K) :=
      colimitDiagrams_limit_categoricalFibrationTower F (fun n ↦ (hObj n).1) hfib
        (fun n p ↦ (hObj n).2 hK p) (fun n q hq ↦ (hMor n).2.2 hK q hq)
    have hLimQ : (limit F).Quasicategory := by
      let : (F.obj (op 0)).Quasicategory := (hObj 0).1
      exact quasicategory_limit_tower F hfib
    have hPtQ : c.pt.Quasicategory := quasicategory_of_iso e.symm
    have hLimObj : AdmitsColimitsIndexedBy 𝒦 (limit F) := fun K hK p ↦ (hTower hK).2.1 p
    have hPtObj : AdmitsColimitsIndexedBy 𝒦 c.pt :=
      AdmitsColimitsIndexedBy.of_categoricalEquivalences
        (categoricalEquivalences.of_isIso e.inv) hLimObj
    refine ⟨⟨hPtQ, hPtObj⟩, fun n ↦ ⟨hPtQ, (hObj n).1, ?_⟩, fun {Z} hZ h ↦ ?_⟩
    · rw [← he_π n]
      exact (PreservesColimitsIndexedBy.of_categoricalEquivalences 𝒦
        (categoricalEquivalences.of_isIso e.hom)).comp
        (fun K hK q hq ↦ ((hTower hK).2.2 q).1 hq n)
    · have hIso : PreservesColimitsIndexedBy 𝒦 h ↔ PreservesColimitsIndexedBy 𝒦 (h ≫ e.hom) := by
        refine ⟨fun hh ↦ hh.comp (PreservesColimitsIndexedBy.of_categoricalEquivalences 𝒦
            (categoricalEquivalences.of_isIso e.hom)), fun hhe ↦ ?_⟩
        have h' := hhe.comp (PreservesColimitsIndexedBy.of_categoricalEquivalences 𝒦
          (categoricalEquivalences.of_isIso e.inv))
        rwa [Category.assoc, e.hom_inv_id, Category.comp_id] at h'
      constructor
      · intro hh n
        refine ⟨hZ.1, (hObj n).1, fun K hK q hq ↦ ?_⟩
        rw [← he_π n, ← Category.assoc, ← Category.assoc]
        exact ((hTower hK).2.2 (q ≫ h ≫ e.hom)).1 (hIso.1 hh.2.2 hK q hq) n
      · intro hAll
        refine ⟨hZ.1, hPtQ, hIso.2 fun K hK q hq ↦ ((hTower hK).2.2 (q ≫ h ≫ e.hom)).2 fun n ↦ ?_⟩
        rw [Category.assoc, Category.assoc, he_π n, ← Category.assoc]
        exact (hAll n).2.2 hK q hq
  obj_arrow hX :=
    letI := hX.1
    ⟨functorSimplicialSet_quasicategory _ _,
      colimitSubcategory_satisfiesArrowObjectCriterion 𝒦 _ hX.2⟩
  mor_arrow_iff {X Y} hX hY f := by
    let : X.Quasicategory := hX.1
    let : Y.Quasicategory := hY.1
    let : (functorSimplicialSet (Δ[1] : SSet.{v}) Y).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    constructor
    · intro hf v
      have ⟨h0, h1⟩ := (preservesColimitsIndexedBy_arrow_iff_endpoints hY.2 f).1 hf.2.2
      refine ⟨hX.1, hY.1, ?_⟩
      rcases stdSimplex_zero_hom_one_cases v with rfl | rfl
      · exact h1
      · exact h0
    · intro h
      exact ⟨hX.1, inferInstance,
        (preservesColimitsIndexedBy_arrow_iff_endpoints hY.2 f).2
          ⟨(h (stdSimplex.δ (1 : Fin 2))).2.2, (h (stdSimplex.δ (0 : Fin 2))).2.2⟩⟩

/-- **Complete `LimitClosedCatSubcategory` for `𝒦`-indexed limits** (HTT Remark 5.4.7.13,
first bullet, limit version), supplying all inputs of HTT Proposition 5.4.7.11
(`locallyCocartesianSectionsStatement`). -/
@[expose] def limitLimitClosedCatSubcategory (𝒦 : ObjectProperty SSet.{v}) :
    LimitClosedCatSubcategory.{u, v} where
  Obj X := X.Quasicategory ∧ AdmitsLimitsIndexedBy 𝒦 X
  Mor {X Y} f := X.Quasicategory ∧ Y.Quasicategory ∧ PreservesLimitsIndexedBy 𝒦 f
  quasicategory_of_obj h := h.1
  mor_id hX := ⟨hX.1, hX.1, PreservesLimitsIndexedBy.id 𝒦 _⟩
  mor_comp hf hg := ⟨hf.1, hg.2.1, hf.2.2.comp hg.2.2⟩
  obj_of_categoricalEquivalence f hX hY hf :=
    ⟨hY, letI := hX.1; letI := hY; AdmitsLimitsIndexedBy.of_categoricalEquivalences hf hX.2⟩
  mor_of_categoricalEquivalence f hX hY hf :=
    ⟨hX.1, hY.1,
      letI := hX.1; letI := hY.1; PreservesLimitsIndexedBy.of_categoricalEquivalences 𝒦 hf⟩
  mor_congr {X Y} f g hfg hf := by
    let : Y.Quasicategory := hf.2.1
    exact ⟨hf.1, hf.2.1,
      PreservesLimitsIndexedBy.of_areHomotopic
        ((areHomotopic_iff_functionSpaceIsoClass_eq f g).2 hfg) hf.2.2⟩
  product {I} _ D c hc hD := by
    let e : c.pt ≅ ∏ᶜ D := hc.conePointUniqueUpToIso (limit.isLimit _)
    have he_π (i : I) : e.hom ≫ Pi.π D i = c.proj i :=
      hc.conePointUniqueUpToIso_hom_comp (limit.isLimit _) ⟨i⟩
    have hQ : ∀ i, (D i).Quasicategory := fun i ↦ (hD i).1
    have hProdQ : (∏ᶜ D).Quasicategory := quasicategory_pi_of_factors hQ
    have hPtQ : c.pt.Quasicategory := quasicategory_of_iso e.symm
    have hProdObj : AdmitsLimitsIndexedBy 𝒦 (∏ᶜ D) :=
      admitsLimitsIndexedBy_pi hQ fun i ↦ (hD i).2
    have hPtObj : AdmitsLimitsIndexedBy 𝒦 c.pt :=
      AdmitsLimitsIndexedBy.of_categoricalEquivalences
        (categoricalEquivalences.of_isIso e.inv) hProdObj
    refine ⟨⟨hPtQ, hPtObj⟩, fun i ↦ ⟨hPtQ, (hD i).1, ?_⟩, fun {Z} hZ f ↦ ?_⟩
    · rw [← he_π i]
      exact (PreservesLimitsIndexedBy.of_categoricalEquivalences 𝒦
        (categoricalEquivalences.of_isIso e.hom)).comp (preservesLimitsIndexedBy_pi_π hQ i)
    · have hIso : PreservesLimitsIndexedBy 𝒦 f ↔ PreservesLimitsIndexedBy 𝒦 (f ≫ e.hom) := by
        refine ⟨fun hf ↦ hf.comp (PreservesLimitsIndexedBy.of_categoricalEquivalences 𝒦
            (categoricalEquivalences.of_isIso e.hom)), fun hfe ↦ ?_⟩
        have h := hfe.comp (PreservesLimitsIndexedBy.of_categoricalEquivalences 𝒦
          (categoricalEquivalences.of_isIso e.inv))
        rwa [Category.assoc, e.hom_inv_id, Category.comp_id] at h
      constructor
      · intro hf i
        refine ⟨hZ.1, (hD i).1, ?_⟩
        have hAll := (preservesLimitsIndexedBy_pi_iff hQ (f ≫ e.hom)).1 (hIso.1 hf.2.2) i
        rwa [Category.assoc, he_π i] at hAll
      · intro hAll
        refine ⟨hZ.1, hPtQ, hIso.2 ((preservesLimitsIndexedBy_pi_iff hQ (f ≫ e.hom)).2 fun i ↦ ?_)⟩
        rw [Category.assoc, he_π i]
        exact (hAll i).2.2
  pullback {P A B Q} fst snd f g hpb hg hA hB hQ hfM hgM := by
    let : A.Quasicategory := hA.1
    let : B.Quasicategory := hB.1
    let : Q.Quasicategory := hQ.1
    have hPq : P.Quasicategory := by
      have hgIso := (categoricalFibrations_iff_quasicategoryIsofibrations g).1 hg
      have hfstIso := quasicategoryIsofibrations.of_isPullback hpb.flip hgIso
      let : InnerFibration fst := ((quasicategoryIsofibrations_iff fst).1 hfstIso).1
      exact quasicategory_of_innerFibration fst
    have hJoyal : IsJoyalHomotopyCartesian snd fst g f :=
      IsJoyalHomotopyCartesian.of_isPullback hpb.flip hg
    obtain ⟨hObj, hSnd, hFst, hDet⟩ :=
      limitSubcategory_satisfiesHomotopyPullbackLimitCriterion 𝒦 hJoyal hB.2 hA.2 hQ.2
        hgM.2.2 hfM.2.2
    refine ⟨⟨hPq, hObj⟩, ⟨hPq, hA.1, hFst⟩, ⟨hPq, hB.1, hSnd⟩, fun {Z} hZ h ↦ ?_⟩
    let : Z.Quasicategory := hZ.1
    constructor
    · intro hh
      have ⟨h1, h2⟩ := (hDet Z hZ.2 h).1 hh.2.2
      exact ⟨⟨hZ.1, hA.1, h2⟩, ⟨hZ.1, hB.1, h1⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hZ.1, hPq, (hDet Z hZ.2 h).2 ⟨h2.2.2, h1.2.2⟩⟩
  tower {F c} hc hObj hfib hMor := by
    let e : c.pt ≅ limit F := hc.conePointUniqueUpToIso (limit.isLimit F)
    have he_π (n : ℕ) : e.hom ≫ limit.π F (op n) = c.π.app (op n) :=
      hc.conePointUniqueUpToIso_hom_comp (limit.isLimit F) (op n)
    have hTower {K : SSet.{v}} (hK : 𝒦 K) :=
      limitDiagrams_limit_categoricalFibrationTower F (fun n ↦ (hObj n).1) hfib
        (fun n p ↦ (hObj n).2 hK p) (fun n q hq ↦ (hMor n).2.2 hK q hq)
    have hLimQ : (limit F).Quasicategory := by
      let : (F.obj (op 0)).Quasicategory := (hObj 0).1
      exact quasicategory_limit_tower F hfib
    have hPtQ : c.pt.Quasicategory := quasicategory_of_iso e.symm
    have hLimObj : AdmitsLimitsIndexedBy 𝒦 (limit F) := fun K hK p ↦ (hTower hK).2.1 p
    have hPtObj : AdmitsLimitsIndexedBy 𝒦 c.pt :=
      AdmitsLimitsIndexedBy.of_categoricalEquivalences
        (categoricalEquivalences.of_isIso e.inv) hLimObj
    refine ⟨⟨hPtQ, hPtObj⟩, fun n ↦ ⟨hPtQ, (hObj n).1, ?_⟩, fun {Z} hZ h ↦ ?_⟩
    · rw [← he_π n]
      exact (PreservesLimitsIndexedBy.of_categoricalEquivalences 𝒦
        (categoricalEquivalences.of_isIso e.hom)).comp
        (fun K hK q hq ↦ ((hTower hK).2.2 q).1 hq n)
    · have hIso : PreservesLimitsIndexedBy 𝒦 h ↔ PreservesLimitsIndexedBy 𝒦 (h ≫ e.hom) := by
        refine ⟨fun hh ↦ hh.comp (PreservesLimitsIndexedBy.of_categoricalEquivalences 𝒦
            (categoricalEquivalences.of_isIso e.hom)), fun hhe ↦ ?_⟩
        have h' := hhe.comp (PreservesLimitsIndexedBy.of_categoricalEquivalences 𝒦
          (categoricalEquivalences.of_isIso e.inv))
        rwa [Category.assoc, e.hom_inv_id, Category.comp_id] at h'
      constructor
      · intro hh n
        refine ⟨hZ.1, (hObj n).1, fun K hK q hq ↦ ?_⟩
        rw [← he_π n, ← Category.assoc, ← Category.assoc]
        exact ((hTower hK).2.2 (q ≫ h ≫ e.hom)).1 (hIso.1 hh.2.2 hK q hq) n
      · intro hAll
        refine ⟨hZ.1, hPtQ, hIso.2 fun K hK q hq ↦ ((hTower hK).2.2 (q ≫ h ≫ e.hom)).2 fun n ↦ ?_⟩
        rw [Category.assoc, Category.assoc, he_π n, ← Category.assoc]
        exact (hAll n).2.2 hK q hq
  obj_arrow hX :=
    letI := hX.1
    ⟨functorSimplicialSet_quasicategory _ _,
      limitSubcategory_satisfiesArrowObjectCriterion 𝒦 _ hX.2⟩
  mor_arrow_iff {X Y} hX hY f := by
    let : X.Quasicategory := hX.1
    let : Y.Quasicategory := hY.1
    let : (functorSimplicialSet (Δ[1] : SSet.{v}) Y).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    constructor
    · intro hf v
      have ⟨h0, h1⟩ := (preservesLimitsIndexedBy_arrow_iff_endpoints hY.2 f).1 hf.2.2
      refine ⟨hX.1, hY.1, ?_⟩
      rcases stdSimplex_zero_hom_one_cases v with rfl | rfl
      · exact h1
      · exact h0
    · intro h
      exact ⟨hX.1, inferInstance,
        (preservesLimitsIndexedBy_arrow_iff_endpoints hY.2 f).2
          ⟨(h (stdSimplex.δ (1 : Fin 2))).2.2, (h (stdSimplex.δ (0 : Fin 2))).2.2⟩⟩

/-! ### Section 4: HTT Remark 5.4.7.13 (Second Bullet) — Literal `IsIndAccessible` & `IsAccessibleFunctor` -/

/-- **HTT Remark 5.4.7.13 (second bullet):** the replete subcategory of `largeCatInfinity.{u}`
whose objects are accessible ∞-categories in the literal sense of HTT Definition 5.4.2.1
(`IsIndAccessible`) and whose morphisms are accessible functors in the sense of HTT Definition
5.4.2.5 (`IsEventuallySmallKappaContinuous`, coinciding on accessible domains with
`AccessibleFunctorsDefinition.IsAccessibleFunctor`). -/
@[expose] def accessibleSubcategory : CatInfinitySubcategory.{u + 1} where
  obj C := AccessibleFunctorsDefinition.IsAccessible.{u} C
  hom F := AccessibleFunctorsDefinition.IsEventuallySmallKappaContinuous.{u + 1, u} F
  obj_of_categoricalEquivalence he hC := hC.of_categoricalEquivalences he
  hom_id _ _ hC := (AccessibleFunctorsDefinition.IsAccessibleFunctor.id hC).2
  hom_comp _ _ _ hf hg := hf.comp hg
  hom_of_areHomotopic _ _ h hf := hf.of_areHomotopic h
  hom_of_categoricalEquivalence hC _ he :=
    (AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences he hC).2

/-- For a quasicategory `C : SSet.{u + 1}`, membership in `accessibleSubcategory.{u}` is
literally `IsIndAccessible.{u} C` (HTT Definition 5.4.2.1). -/
theorem accessibleSubcategory_obj_iff_isIndAccessible {C : SSet.{u + 1}} [C.Quasicategory] :
    accessibleSubcategory.{u}.obj C ↔ IsIndAccessible.{u} C :=
  AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible

/-- For an accessible domain `C`, a functor `F : C ⟶ D` belongs to `accessibleSubcategory.{u}`
if and only if it is an accessible functor in the sense of HTT Definition 5.4.2.5. -/
theorem accessibleSubcategory_hom_iff_isAccessibleFunctor {C D : SSet.{u + 1}}
    (hC : accessibleSubcategory.{u}.obj C) (F : C ⟶ D) :
    accessibleSubcategory.{u}.hom F ↔ AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F :=
  ⟨fun h ↦ ⟨hC, h⟩, fun h ↦ h.2⟩

/-- **HTT Remark 5.4.7.13 (second bullet), Hypothesis (b) — literal `IsIndAccessible` form.**
If `X : SSet.{u + 1}` is accessible in the sense of HTT Definition 5.4.2.1, then `Fun(Δ¹, X)` is
accessible in the sense of HTT Definition 5.4.2.1. -/
theorem isIndAccessible_arrow {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsIndAccessible.{u} X) :
    let : (functorSimplicialSet (Δ[1] : SSet.{u + 1}) X).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    IsIndAccessible.{u} (functorSimplicialSet (Δ[1] : SSet.{u + 1}) X) := by
  intro
  exact isIndAccessible_iff.2
    ((isIndAccessible_iff.1 hX).finitePosetDiagrams (ULift.{u} (Fin 2)) (stdSimplexIsoULiftNerve 1))

/-- **HTT Remark 5.4.7.13 (second bullet), Hypothesis (b).** -/
theorem accessibleSubcategory_satisfiesArrowObjectCriterion :
    accessibleSubcategory.{u}.SatisfiesArrowObjectCriterion := fun X _ hX ↦ by
  let : (functorSimplicialSet (Δ[1] : SSet.{u + 1}) X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  exact accessibleSubcategory_obj_iff_isIndAccessible.2
    (isIndAccessible_arrow (accessibleSubcategory_obj_iff_isIndAccessible.1 hX))

private theorem regular_max {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) :
    (max κ τ).IsRegular := by
  rcases le_total κ τ with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

/-- **HTT Remark 5.4.7.13 (second bullet), Hypothesis (c) — literal `IsIndAccessible` form.**
If `X` and `Y` are accessible (HTT Definition 5.4.2.1), then a functor `F : X ⟶ Fun(Δ¹, Y)` is
accessible (HTT Definition 5.4.2.5) if and only if both vertex composites
`F ≫ evalAtVertex v Y` (`v ∈ {0, 1}`) are accessible. -/
theorem isAccessibleFunctor_arrow_iff_endpoints {X Y : SSet.{u + 1}}
    [X.Quasicategory] [Y.Quasicategory]
    (hX : IsIndAccessible.{u} X) (hY : IsIndAccessible.{u} Y)
    (F : X ⟶ functorSimplicialSet (Δ[1] : SSet.{u + 1}) Y) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F ↔
      ∀ v : (Δ[1] : SSet.{u + 1}) _⦋0⦌,
        AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (F ≫ evalAtVertex v Y) := by
  have hXa : AccessibleFunctorsDefinition.IsAccessible.{u} X :=
    accessibleSubcategory_obj_iff_isIndAccessible.2 hX
  have hYa : AccessibleFunctorsDefinition.IsAccessible.{u} Y :=
    accessibleSubcategory_obj_iff_isIndAccessible.2 hY
  let : (functorSimplicialSet (Δ[1] : SSet.{u + 1}) Y).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨κY, hκY⟩ := hYa.exists_hasSmallKappaFilteredColimits
  constructor
  · rintro ⟨_, κF, hκF⟩ v
    let τ := max κF κY
    have hτ : τ.IsRegular := regular_max hκF.domain.isRegular hκY.isRegular
    have hFτ : IsSmallKappaContinuous.{u + 1, u, u} F τ :=
      AccessibleFunctorsDefinition.isSmallKappaContinuous_of_le hκF hτ (le_max_left _ _)
    have hYτ : HasSmallKappaFilteredColimits.{u + 1, u, u} Y τ :=
      hκY.of_le hτ (le_max_right _ _)
    have hFpres : PreservesColimitsIndexedBy (smallFilteredShapes.{u, u + 1, u} τ) F :=
      (preservesColimitsIndexedBy_smallFilteredShapes_iff hFτ.domain F).2 hFτ
    have hYadm : AdmitsColimitsIndexedBy (smallFilteredShapes.{u, u + 1, u} τ) Y :=
      (admitsColimitsIndexedBy_smallFilteredShapes_iff hτ).2 hYτ
    have hvPres : PreservesColimitsIndexedBy (smallFilteredShapes.{u, u + 1, u} τ)
        (F ≫ evalAtVertex v Y) :=
      (preservesColimitsIndexedBy_functorSimplicialSet_iff hYadm F).1 hFpres v
    exact ⟨hXa, τ, (preservesColimitsIndexedBy_smallFilteredShapes_iff hFτ.domain _).1 hvPres⟩
  · intro hv
    obtain ⟨_, κ₀, hκ₀⟩ := hv (stdSimplex.obj₀Equiv.symm 0)
    obtain ⟨_, κ₁, hκ₁⟩ := hv (stdSimplex.obj₀Equiv.symm 1)
    let τ := max (max κ₀ κ₁) κY
    have hτ : τ.IsRegular :=
      regular_max (regular_max hκ₀.domain.isRegular hκ₁.domain.isRegular) hκY.isRegular
    have h0τ : IsSmallKappaContinuous.{u + 1, u, u}
        (F ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) Y) τ :=
      AccessibleFunctorsDefinition.isSmallKappaContinuous_of_le hκ₀ hτ
        (le_trans (le_max_left _ _) (le_max_left _ _))
    have h1τ : IsSmallKappaContinuous.{u + 1, u, u}
        (F ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) Y) τ :=
      AccessibleFunctorsDefinition.isSmallKappaContinuous_of_le hκ₁ hτ
        (le_trans (le_max_right _ _) (le_max_left _ _))
    have hYτ : HasSmallKappaFilteredColimits.{u + 1, u, u} Y τ :=
      hκY.of_le hτ (le_max_right _ _)
    have hYadm : AdmitsColimitsIndexedBy (smallFilteredShapes.{u, u + 1, u} τ) Y :=
      (admitsColimitsIndexedBy_smallFilteredShapes_iff hτ).2 hYτ
    have hFpres : PreservesColimitsIndexedBy (smallFilteredShapes.{u, u + 1, u} τ) F := by
      refine (preservesColimitsIndexedBy_functorSimplicialSet_iff hYadm F).2 fun v ↦ ?_
      have hvEq : v = stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv v) :=
        (stdSimplex.obj₀Equiv.symm_apply_apply v).symm
      rw [hvEq]
      rcases stdSimplex.obj₀Equiv v with ⟨j, hj⟩
      match j, hj with
      | 0, _ => exact (preservesColimitsIndexedBy_smallFilteredShapes_iff h0τ.domain _).2 h0τ
      | 1, _ => exact (preservesColimitsIndexedBy_smallFilteredShapes_iff h1τ.domain _).2 h1τ
    exact ⟨hXa, τ, (preservesColimitsIndexedBy_smallFilteredShapes_iff h0τ.domain F).1 hFpres⟩

/-- **HTT Remark 5.4.7.13 (second bullet), Hypothesis (c).** -/
theorem accessibleSubcategory_satisfiesArrowMorphismCriterion :
    accessibleSubcategory.{u}.SatisfiesArrowMorphismCriterion := fun X Y _ _ hX hY F ↦ by
  have hXi := accessibleSubcategory_obj_iff_isIndAccessible.1 hX
  have hYi := accessibleSubcategory_obj_iff_isIndAccessible.1 hY
  rw [accessibleSubcategory_hom_iff_isAccessibleFunctor hX F,
    isAccessibleFunctor_arrow_iff_endpoints hXi hYi F]
  exact forall_congr' fun v ↦ (accessibleSubcategory_hom_iff_isAccessibleFunctor hX _).symm

/-- **HTT Lemma 5.4.7.2 — literal `IsIndAccessible` form for `u`-small products.** -/
theorem isIndAccessible_pi_of_smallIndex {I : Type (u + 1)} [Small.{u} I]
    {X : I → SSet.{u + 1}} (hQ : ∀ i, (X i).Quasicategory)
    (hX : ∀ i, IsIndAccessible.{u} (X i)) :
    let : (∏ᶜ X).Quasicategory := quasicategory_pi_of_factors hQ
    IsIndAccessible.{u} (∏ᶜ X) := by
  intro
  exact isIndAccessible_iff.2
    (AccessibleProducts.isAccessibleQuasicategory_pi fun i ↦
      letI := hQ i; isIndAccessible_iff.1 (hX i))

/-- `accessibleSubcategory.{u}` satisfies `SatisfiesSmallProductLimitCriterion` unconditionally
(via HTT Lemma 5.4.7.2 lifted to literal `IsIndAccessible`). -/
theorem accessibleSubcategory_satisfiesSmallProductLimitCriterion :
    SatisfiesSmallProductLimitCriterion.{u} accessibleSubcategory.{u} := by
  intro I _ X hQ hX
  have hAcc : ∀ i, IsAccessibleQuasicategory.{u, u + 1} (X i) := fun i ↦
    letI := hQ i
    isIndAccessible_iff.1 (accessibleSubcategory_obj_iff_isIndAccessible.1 (hX i))
  let : (∏ᶜ X).Quasicategory := quasicategory_pi_of_factors hQ
  refine ⟨accessibleSubcategory_obj_iff_isIndAccessible.2
      (isIndAccessible_iff.2 (AccessibleProducts.isAccessibleQuasicategory_pi hAcc)),
    fun i ↦ AccessibleProducts.isAccessibleFunctor_piProjection hAcc i,
    fun Z _ hZ F ↦ ?_⟩
  have hZAcc : IsAccessibleQuasicategory.{u, u + 1} Z :=
    isIndAccessible_iff.1 (accessibleSubcategory_obj_iff_isIndAccessible.1 hZ)
  exact AccessibleProducts.isAccessibleFunctor_pi_iff hZAcc hQ F

/-- **HTT Remark 5.4.7.13 (second bullet), Hypothesis (a) for `u`-small products (existence).** -/
theorem accessibleSubcategory_admitsSmallProducts :
    AdmitsSmallProducts.{u, u + 2} (accessibleSubcategory.{u}.subcomplex : SSet.{u + 2}) :=
  admitsSmallProducts_subcomplex accessibleSubcategory.{u}
    accessibleSubcategory_satisfiesSmallProductLimitCriterion.{u}

/-- **HTT Remark 5.4.7.13 (second bullet), Hypothesis (a) for `u`-small products (preservation).** -/
theorem accessibleSubcategory_preservesSmallProducts_ι :
    PreservesSmallProducts.{u, u + 2} accessibleSubcategory.{u}.subcomplex.ι :=
  preservesSmallProducts_subcomplex_ι accessibleSubcategory.{u}
    accessibleSubcategory_satisfiesSmallProductLimitCriterion.{u}

/-- **Conditional HTT Proposition 5.4.7.3 / Remark 5.4.7.13 (second bullet, full Hypothesis (a)).**
Given the homotopy pullback stability of accessible ∞-categories (HTT Proposition 5.4.6.6),
`accessibleSubcategory.{u}.subcomplex` admits all `u`-small limits, its inclusion into
`largeCatInfinity.{u}` preserves all `u`-small limits, and it satisfies
`IsClosedUnderSmallLimitDiagrams`. -/
theorem accessibleSubcategory_smallLimits_of_homotopyPullback
    (hPb : accessibleSubcategory.{u}.SatisfiesHomotopyPullbackLimitCriterion) :
    AdmitsSmallLimitsOfSize.{u, u + 2} (accessibleSubcategory.{u}.subcomplex : SSet.{u + 2}) ∧
    PreservesSmallLimitsOfSize.{u, u + 2} accessibleSubcategory.{u}.subcomplex.ι ∧
    IsClosedUnderSmallLimitDiagrams.{u} accessibleSubcategory.{u}.subcomplex :=
  ⟨admitsSmallLimitsOfSize_subcomplex accessibleSubcategory.{u}
      accessibleSubcategory_satisfiesSmallProductLimitCriterion.{u} hPb,
    preservesSmallLimitsOfSize_subcomplex_ι accessibleSubcategory.{u}
      accessibleSubcategory_satisfiesSmallProductLimitCriterion.{u} hPb,
    isClosedUnderSmallLimitDiagrams_subcomplex accessibleSubcategory.{u}
      accessibleSubcategory_satisfiesSmallProductLimitCriterion.{u} hPb⟩

/-! ### Section 5: HTT Remark 5.4.7.12 Bridge to HTT Proposition 5.4.7.11 -/

private theorem isAssociatedLeft_ofEdge_of_strictSection {X S : SSet.{v}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{v}) ⟶ S)
    {F : correspondenceFiber (pullback.snd p e) 0 ⟶ correspondenceFiber (pullback.snd p e) 1}
    (hF : (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F) :
    (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft
      ((SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv ≫ F ≫
        (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).hom) := by
  let e₀ := SimplicialCorrespondence.edgeEndpointFiberIso p e 0
  let e₁ := SimplicialCorrespondence.edgeEndpointFiberIso p e 1
  obtain ⟨cyl, hcoc⟩ := hF
  refine ⟨⟨(e₀.inv ▷ (Δ[1] : SSet.{v})) ≫ cyl.hom, ?_, ?_, ?_⟩, ?_⟩
  · change ((e₀.inv ▷ (Δ[1] : SSet.{v})) ≫ cyl.hom) ≫
        (strictSectionIntervalCorrespondence (pullback.snd p e)).projection = _
    rw [Category.assoc, cyl.over]
    exact CartesianMonoidalCategory.whiskerRight_snd e₀.inv (Δ[1] : SSet.{v})
  · rw [← Category.assoc]
    have hFace : IntervalCorrespondence.intervalFace _ 0 ≫ (e₀.inv ▷ (Δ[1] : SSet.{v})) =
        e₀.inv ≫ IntervalCorrespondence.intervalFace _ 0 := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalFace]
      · simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
    rw [hFace, Category.assoc, cyl.atSource]
    change e₀.inv ≫ 𝟙 _ ≫ pullback.fst _ _ = e₀.inv ≫ pullback.fst _ _
    rw [Category.id_comp]
  · rw [← Category.assoc]
    have hFace : IntervalCorrespondence.intervalFace _ 1 ≫ (e₀.inv ▷ (Δ[1] : SSet.{v})) =
        e₀.inv ≫ IntervalCorrespondence.intervalFace _ 1 := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalFace]
      · simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
    rw [hFace, Category.assoc, cyl.atTarget]
    change e₀.inv ≫ F ≫ 𝟙 _ ≫ pullback.fst _ _ =
      (e₀.inv ≫ F ≫ e₁.hom) ≫ e₁.inv ≫ pullback.fst _ _
    simp only [Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc]
  · intro x
    have hEdge : IntervalCorrespondence.intervalEdge x ≫ (e₀.inv ▷ (Δ[1] : SSet.{v})) =
        IntervalCorrespondence.intervalEdge (e₀.inv.app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [IntervalCorrespondence.intervalEdge, Category.assoc,
          CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc,
          CartesianMonoidalCategory.lift_fst, SSet.const_comp]
      · simp [IntervalCorrespondence.intervalEdge]
    rw [← Category.assoc, hEdge]
    exact hcoc (e₀.inv.app (op ⦋0⦌) x)

/-- **HTT Remark 5.4.7.12 → Proposition 5.4.7.11 bridge.**
Given a `CatInfinitySubcategory` `C` paired with a compatible `LimitClosedCatSubcategory` `L`,
any map `p : X ⟶ S` over a `u`-small base `S` satisfying `SatisfiesSectionLimitHypotheses C p`
(in particular, any coCartesian fibration via `satisfiesSectionLimitHypotheses_of_isCocartesianFibration`
or `satisfiesSectionLimitHypotheses_of_classified`) satisfies the conclusion of HTT Proposition
5.4.7.11 for every set of edges `E`: the category `edgeCocartesianSections p E` lies in `C`, and
morphisms from objects of `C` into it are detected by vertex evaluations. -/
theorem satisfiesSectionLimitHypotheses_to_locallyCocartesianSections
    (C : CatInfinitySubcategory.{v}) (L : LimitClosedCatSubcategory.{u, v})
    (hObj : ∀ X : SSet.{v}, X.Quasicategory → (C.obj X ↔ L.Obj X))
    (hMor : ∀ {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y), C.hom f ↔ L.Mor f)
    {X S : SSet.{v}} (p : X ⟶ S)
    (hS : ∀ n : SimplexCategoryᵒᵖ, Small.{u} (S.obj n))
    (hsat : SatisfiesSectionLimitHypotheses C p)
    (E : Set ((Δ[1] : SSet.{v}) ⟶ S)) :
    L.Obj (edgeCocartesianSections p E : SSet.{v}) ∧
      ∀ {Z : SSet.{v}}, L.Obj Z → ∀ f : Z ⟶ (edgeCocartesianSections p E : SSet.{v}),
        L.Mor f ↔ ∀ s : S _⦋0⦌, L.Mor (f ≫ edgeCocartesianSectionsEvaluation p E s) := by
  let : InnerFibration p :=
    SimplicialMap.IsCategoricalFibration.innerFibration hsat.isCategoricalFibration
  have hfibL (s : S _⦋0⦌) : L.Obj (vertexSections p s) := by
    let : (fiber p s).Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
    have hFibObj : L.Obj (fiber p s) := (hObj (fiber p s) inferInstance).1 (hsat.fiber_mem s)
    let eIso : fiber p s ≅ vertexSections p s :=
      pullback.congrHom rfl (by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]) ≪≫
        (pointSectionSpaceIso p (SSet.yonedaEquiv.symm s)).symm
    exact L.obj_of_iso eIso hFibObj
  have hFL (e : (Δ[1] : SSet.{v}) ⟶ S)
      (F : correspondenceFiber (pullback.snd p e) 0 ⟶ correspondenceFiber (pullback.snd p e) 1)
      (hF : (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F) :
      L.Mor F := by
    let e₀ := SimplicialCorrespondence.edgeEndpointFiberIso p e 0
    let e₁ := SimplicialCorrespondence.edgeEndpointFiberIso p e 1
    let : (fiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd p _)
    let : (fiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd p _)
    have hC : C.hom (e₀.inv ≫ F ≫ e₁.hom) :=
      hsat.edgeFunctor_mem e _ (isAssociatedLeft_ofEdge_of_strictSection p e hF)
    have hL : L.Mor (e₀.inv ≫ F ≫ e₁.hom) := (hMor _).1 hC
    have h0L : L.Obj (correspondenceFiber (pullback.snd p e) 0) :=
      L.obj_of_iso e₀.symm ((hObj _ inferInstance).1 (hsat.fiber_mem _))
    have h1L : L.Obj (fiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
      (hObj _ inferInstance).1 (hsat.fiber_mem _)
    have hComp := L.mor_comp (L.mor_of_iso e₀ h0L) (L.mor_comp hL (L.mor_of_iso e₁.symm h1L))
    simpa only [Category.assoc, Iso.symm_hom, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id] using hComp
  exact locallyCocartesianSectionsStatement L p hS hsat.categoricalFibrations
    hsat.isLocallyCocartesian hfibL hFL E

/-- **Combined HTT Proposition 5.4.7.11 + Remarks 5.4.7.12 & 5.4.7.13 (colimits).**
For any class of shapes `𝒦`, any `p : X ⟶ S` over a `u`-small base `S` satisfying
`SatisfiesSectionLimitHypotheses (colimitSubcategory 𝒦) p` (in particular any coCartesian
fibration with fibers and edge functors in `colimitSubcategory 𝒦`), and any set of edges `E`,
the category `edgeCocartesianSections p E` admits `𝒦`-indexed colimits and colimit-preserving
functors into it are detected by vertex evaluations. -/
theorem colimitSubcategory_locallyCocartesianSections (𝒦 : ObjectProperty SSet.{v})
    {X S : SSet.{v}} (p : X ⟶ S)
    (hS : ∀ n : SimplexCategoryᵒᵖ, Small.{u} (S.obj n))
    (hsat : SatisfiesSectionLimitHypotheses (colimitSubcategory 𝒦) p)
    (E : Set ((Δ[1] : SSet.{v}) ⟶ S)) :
    (edgeCocartesianSections p E : SSet.{v}).Quasicategory ∧
      AdmitsColimitsIndexedBy 𝒦 (edgeCocartesianSections p E : SSet.{v}) ∧
      ∀ {Z : SSet.{v}} [Z.Quasicategory], AdmitsColimitsIndexedBy 𝒦 Z →
        ∀ f : Z ⟶ (edgeCocartesianSections p E : SSet.{v}),
          PreservesColimitsIndexedBy 𝒦 f ↔
            ∀ s : S _⦋0⦌, PreservesColimitsIndexedBy 𝒦
              (f ≫ edgeCocartesianSectionsEvaluation p E s) := by
  obtain ⟨⟨hQ, hAdm⟩, hDet⟩ :=
    satisfiesSectionLimitHypotheses_to_locallyCocartesianSections
      (colimitSubcategory 𝒦) (colimitLimitClosedCatSubcategory.{u, v} 𝒦)
      (fun _ hq ↦ ⟨fun h ↦ ⟨hq, h⟩, fun h ↦ h.2⟩)
      (fun _ ↦ ⟨fun h ↦ ⟨inferInstance, inferInstance, h⟩, fun h ↦ h.2.2⟩) p hS hsat E
  refine ⟨hQ, hAdm, fun {Z} _ hZ f ↦ ?_⟩
  let : InnerFibration p :=
    SimplicialMap.IsCategoricalFibration.innerFibration hsat.isCategoricalFibration
  have hvs (s : S _⦋0⦌) : (vertexSections p s).Quasicategory := by
    let : (fiber p s).Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
    let eIso : fiber p s ≅ vertexSections p s :=
      pullback.congrHom rfl (by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]) ≪≫
        (pointSectionSpaceIso p (SSet.yonedaEquiv.symm s)).symm
    exact quasicategory_of_iso eIso
  constructor
  · intro hf s
    exact ((hDet ⟨inferInstance, hZ⟩ f).1 ⟨inferInstance, hQ, hf⟩ s).2.2
  · intro hs
    exact ((hDet ⟨inferInstance, hZ⟩ f).2 fun s ↦ ⟨inferInstance, hvs s, hs s⟩).2.2

/-- **Combined HTT Proposition 5.4.7.11 + Remarks 5.4.7.12 & 5.4.7.13 (limits).** -/
theorem limitSubcategory_locallyCocartesianSections (𝒦 : ObjectProperty SSet.{v})
    {X S : SSet.{v}} (p : X ⟶ S)
    (hS : ∀ n : SimplexCategoryᵒᵖ, Small.{u} (S.obj n))
    (hsat : SatisfiesSectionLimitHypotheses (limitSubcategory 𝒦) p)
    (E : Set ((Δ[1] : SSet.{v}) ⟶ S)) :
    (edgeCocartesianSections p E : SSet.{v}).Quasicategory ∧
      AdmitsLimitsIndexedBy 𝒦 (edgeCocartesianSections p E : SSet.{v}) ∧
      ∀ {Z : SSet.{v}} [Z.Quasicategory], AdmitsLimitsIndexedBy 𝒦 Z →
        ∀ f : Z ⟶ (edgeCocartesianSections p E : SSet.{v}),
          PreservesLimitsIndexedBy 𝒦 f ↔
            ∀ s : S _⦋0⦌, PreservesLimitsIndexedBy 𝒦
              (f ≫ edgeCocartesianSectionsEvaluation p E s) := by
  obtain ⟨⟨hQ, hAdm⟩, hDet⟩ :=
    satisfiesSectionLimitHypotheses_to_locallyCocartesianSections
      (limitSubcategory 𝒦) (limitLimitClosedCatSubcategory.{u, v} 𝒦)
      (fun _ hq ↦ ⟨fun h ↦ ⟨hq, h⟩, fun h ↦ h.2⟩)
      (fun _ ↦ ⟨fun h ↦ ⟨inferInstance, inferInstance, h⟩, fun h ↦ h.2.2⟩) p hS hsat E
  refine ⟨hQ, hAdm, fun {Z} _ hZ f ↦ ?_⟩
  let : InnerFibration p :=
    SimplicialMap.IsCategoricalFibration.innerFibration hsat.isCategoricalFibration
  have hvs (s : S _⦋0⦌) : (vertexSections p s).Quasicategory := by
    let : (fiber p s).Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
    let eIso : fiber p s ≅ vertexSections p s :=
      pullback.congrHom rfl (by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]) ≪≫
        (pointSectionSpaceIso p (SSet.yonedaEquiv.symm s)).symm
    exact quasicategory_of_iso eIso
  constructor
  · intro hf s
    exact ((hDet ⟨inferInstance, hZ⟩ f).1 ⟨inferInstance, hQ, hf⟩ s).2.2
  · intro hs
    exact ((hDet ⟨inferInstance, hZ⟩ f).2 fun s ↦ ⟨inferInstance, hvs s, hs s⟩).2.2

end

end HigherToposTheory.SubcategoryLimitClosureComplete

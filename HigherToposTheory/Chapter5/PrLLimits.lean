/-
Copyright (c) 2026 The Higher Category Formalization Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigherToposTheory.Chapter4.StrictKanHomotopyLimits
public import HigherToposTheory.Chapter5.LimitClosedSectionCategories
public import HigherToposTheory.Chapter5.PresentableFibrations
public import HigherToposTheory.Chapter5.PresentableJoyalPullbacks
public import HigherToposTheory.Chapter5.PresentableProducts
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter6.AccessibleDiagramCategories
public import HigherToposTheory.Chapter6.CatInfinityStrictLimits
public import HigherToposTheory.Chapter6.LTopLimits
public import HigherToposTheory.Chapter6.LiteralAccessibility
public import HigherToposTheory.Chapter6.SmallLimitReduction
public import HigherToposTheory.Chapter6.ToposFibrations

import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherToposTheory.Chapter4.EquivalenceCoreAdjunction
import HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria
import HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import all HigherToposTheory.Chapter2.HomotopySubcategories
import all HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter2.JoyalModelCategory
import all HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter3.CatInfinityTriangles
import all HigherToposTheory.Chapter5.LimitClosedSectionCategories
import all HigherToposTheory.Chapter5.PresentableSubcategories
import all HigherToposTheory.Chapter6.CatInfinityStrictLimits
import all HigherToposTheory.Chapter6.LTopLimits
import all HigherToposTheory.Chapter6.LTopProducts
import all HigherToposTheory.Chapter6.LTopSubcategory
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion

/-!
# Small limits in `Pr^L` and coCartesian sections of presentable fibrations (HTT 5.5.3.13 & 5.5.3.14)

Unconditional formalization of:
* [HTT Proposition 5.5.3.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=488)
  (April 9, 2017, printed p. 470, PDF p. 488): *The ∞-category `Pr^L` admits all small limits,
  and the inclusion functor `Pr^L ⊆ Cat̂_∞` preserves all small limits.*
* [HTT Corollary 5.5.3.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=488)
  (April 9, 2017, printed p. 470, PDF p. 488): *Let `p : X ⟶ S` be a presentable fibration of
  simplicial sets, where `S` is small. Then the ∞-category `C` of coCartesian sections of `p`
  is presentable.*

## Main results

All declarations are scoped under `HigherToposTheory.PrLLimits`:

1. **Small products in `prL.{u}`**:
   Combining `HigherToposTheory.isPresentableQuasicategory_pi_of_small` (HTT Proposition 5.5.3.5),
   `ProductColimits.isColimitDiagram_pi_iff`, and
   `CatInfinityStrictLimits.isLimitDiagram_largeCatInfinityProductCone`, we prove that `prL.{u}`
   admits all `u`-small products (`admitsSmallProducts_prL`) and the inclusion
   `prL.{u}.ι : prL.{u} ⟶ largeCatInfinity.{u}` preserves them (`preservesSmallProducts_prL_ι`).
2. **Pullbacks and all small limits in `prL.{u}` (HTT Proposition 5.5.3.13)**:
   Combining `HigherToposTheory.isPresentableQuasicategory_of_isPullback_categoricalFibration`,
   `HigherToposTheory.preservesSmallColimits_projections_of_isPullback_categoricalFibration`, and
   `HigherToposTheory.preservesSmallColimits_iff_of_isPullback_categoricalFibration`
   (unconditional HTT Proposition 5.5.3.12 via HTT Proposition 5.4.6.6) with
   `SmallLimitReduction.lean` (HTT Propositions 4.4.2.6–4.4.2.7), we prove unconditionally:
   - `admitsPullbacks_prL` and `preservesPullbacks_prL_ι`,
   - `admitsSmallLimitsOfSize_prL` and `preservesSmallLimitsOfSize_prL_ι`,
   - `isPresentableQuasicategory_limitApex_of_prL_diagram` and
     `isIndAccessible_and_admitsSmallColimits_limitApex_of_prL_diagram`.
3. **Strict tower limits in `largeCatInfinity.{u}`**:
   Every `ℕᵒᵖ`-tower of Kan fibrations with Kan base is injectively fibrant
   (`isInjectivelyFibrant_kanTower`), and every limit cone of a `ℕᵒᵖ`-tower of categorical
   fibrations of quasicategories induces a limit diagram in `largeCatInfinity.{u}`
   (`isLimitDiagram_largeCatInfinityTowerCone`).
4. **CoCartesian sections of presentable fibrations (HTT Corollary 5.5.3.14)**:
   - `prLLimitClosedCatSubcategory`: packages `Pr^L` as a `LimitClosedCatSubcategory.{u, u + 1}`
     (proving arrow-category presentability via
     `AccessibleDiagramCategories.IsPresentableQuasicategory.finitePosetDiagrams` and deriving
     tower limits from `admitsSmallLimitsOfSize_prL` +
     `isLimitDiagram_largeCatInfinityTowerCone`).
   - `edgeCocartesianSections_univ_eq_cocartesianSections`: identifies
     `edgeCocartesianSections p Set.univ` with the canonical
     `HigherToposTheory.cocartesianSections p` for any coCartesian fibration `p`.
   - `isPresentableQuasicategory_cocartesianSections` and
     `isIndAccessible_and_admitsSmallColimits_cocartesianSections`: **HTT Corollary 5.5.3.14**
     for any presentable fibration `p : X ⟶ S` over a `u`-small simplicial set `S`, including
     pointwise colimit-preservation detection along `HigherToposTheory.cocartesianSectionsEvaluation`
     via `LimitClosedSectionCategories.locallyCocartesianSectionsStatement`.
   - `isPresentableQuasicategory_sectionSpace`: bonus presentability of the full section
     ∞-category `sectionSpace p (𝟙 S)` from `prLLimitClosedCatSubcategory` at `E = ∅`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open HomotopicalAlgebra
open HigherToposTheory.ColimitPreservingSubcategoryCriteria
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open HigherToposTheory.PresentableFibrations
open HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.PrLLimits

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Vertex/edge determination and limit detection in `prL.{u}` -/

private theorem preservesSmallColimits_catInfinityEdgeFunctor_of_eq
    {e₁ e₂ : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}} (h : e₁ = e₂)
    (h₁ : PreservesSmallColimits.{u, u + 1} (catInfinityEdgeFunctor e₁)) :
    PreservesSmallColimits.{u, u + 1} (catInfinityEdgeFunctor e₂) := by
  subst h
  exact h₁

/-- `prL.{u}` is determined by its vertices and edges inside `largeCatInfinity.{u}`. -/
theorem isVertexEdgeDetermined_prL : IsVertexEdgeDetermined prL.{u} := by
  intro m σ h0 h1
  refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
  · have hi := (mem_prL_obj_zero_iff _).1 (h0 (i.toOrderHom 0))
    have hEq : stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ =
        SSet.yonedaEquiv.symm ((largeCatInfinity.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m⦌ (i.toOrderHom 0)).op σ) := by
      have hiEq : i = SimplexCategory.const ⦋0⦌ ⦋m⦌ (i.toOrderHom 0) :=
        SimplexCategory.Hom.ext_zero_left _ _ rfl
      rw [hiEq]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      rfl
    rw [hEq]
    simpa only [catInfinityVertex, Equiv.apply_symm_apply] using hi
  · have hθ : PreservesSmallColimits.{u, u + 1}
        (catInfinityEdgeFunctor (stdSimplex.map (𝟙 ⦋1⦌) ≫
          SSet.yonedaEquiv.symm ((largeCatInfinity.{u}).map θ.op σ))) := (h1 θ).2 (𝟙 ⦋1⦌)
    have hEq : stdSimplex.map (𝟙 ⦋1⦌) ≫
        SSet.yonedaEquiv.symm ((largeCatInfinity.{u}).map θ.op σ) =
        stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ := by
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    intro K _ q hq
    exact preservesSmallColimits_catInfinityEdgeFunctor_of_eq hEq hθ q hq

private theorem preservesSmallColimits_of_eqToHom_right {X Y Y' : SSet.{u + 1}} (hY : Y = Y')
    {f : X ⟶ Y} (hf : PreservesSmallColimits.{u, u + 1} (f ≫ eqToHom hY)) :
    PreservesSmallColimits.{u, u + 1} f := by
  subst hY
  intro K _ q hq
  have h1 := hf q hq
  rwa [eqToHom_refl, Category.comp_id] at h1

private theorem preservesSmallColimits_of_eqToHom_both {X X' Y Y' : SSet.{u + 1}}
    (hX : X' = X) (hY : Y = Y') {f : X ⟶ Y} (hf : PreservesSmallColimits.{u, u + 1} f) :
    PreservesSmallColimits.{u, u + 1} (eqToHom hX ≫ f ≫ eqToHom hY) := by
  subst hX hY
  intro K _ q hq
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hf q hq

private theorem catInfinity_edgeEquiv_congr {C₀ C₀' C₁ C₁' : SmallQuasicategory.{u + 1}}
    (h₀ : C₀ = C₀') (h₁ : C₁ = C₁')
    (x : CoherentNerveEdge (C := catInfinitySimplicial.{u + 1}) C₀ C₁)
    (x' : CoherentNerveEdge (C := catInfinitySimplicial.{u + 1}) C₀' C₁')
    (hx : x.val = x'.val) :
    catInfinity.edgeEquiv C₀ C₁ x =
      eqToHom (congrArg Subtype.val h₀) ≫ catInfinity.edgeEquiv C₀' C₁' x' ≫
        eqToHom (congrArg Subtype.val h₁.symm) := by
  subst h₀ h₁
  have : x = x' := Subtype.ext hx
  subst this
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem mem_prL_edge_iff (e : (largeCatInfinity.{u}) _⦋1⦌) :
    e ∈ prL.{u}.obj (op ⦋1⦌) ↔
      IsPresentableQuasicategory.{u, u + 1}
        (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).1 ∧
      IsPresentableQuasicategory.{u, u + 1}
        (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).1 ∧
      PreservesSmallColimits.{u, u + 1} (catInfinityOneSimplexFunctor e) := by
  have h1 := mem_prL_obj_one_iff (SSet.yonedaEquiv.symm e)
  rw [Equiv.apply_symm_apply] at h1
  rw [h1]
  have hSrc : catInfinityEdgeSource (SSet.yonedaEquiv.symm e) =
      catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e) := by
    change catInfinity.vertexEquiv (SSet.yonedaEquiv (edgeEndpointPoint _ 0)) = _
    rw [edgeEndpointPoint_zero]
    exact congrArg catInfinity.vertexEquiv
      ((SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 : Fin 2))
          (SSet.yonedaEquiv.symm e)).symm.trans
        (congrArg ((largeCatInfinity.{u}).δ (1 : Fin 2)) (Equiv.apply_symm_apply _ _)))
  have hTgt : catInfinityEdgeTarget (SSet.yonedaEquiv.symm e) =
      catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e) := by
    change catInfinity.vertexEquiv (SSet.yonedaEquiv (edgeEndpointPoint _ 1)) = _
    rw [edgeEndpointPoint_one]
    exact congrArg catInfinity.vertexEquiv
      ((SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2))
          (SSet.yonedaEquiv.symm e)).symm.trans
        (congrArg ((largeCatInfinity.{u}).δ (0 : Fin 2)) (Equiv.apply_symm_apply _ _)))
  have hFun : catInfinityEdgeFunctor (SSet.yonedaEquiv.symm e) =
      eqToHom (congrArg Subtype.val hSrc) ≫ catInfinityOneSimplexFunctor e ≫
        eqToHom (congrArg Subtype.val hTgt.symm) :=
    catInfinity_edgeEquiv_congr hSrc hTgt _ _ rfl
  constructor
  · rintro ⟨hA, hB, hF⟩
    refine ⟨hSrc ▸ hA, hTgt ▸ hB, ?_⟩
    rw [hFun] at hF
    have hF' : PreservesSmallColimits.{u, u + 1}
        (eqToHom (congrArg Subtype.val hSrc.symm) ≫
          (eqToHom (congrArg Subtype.val hSrc) ≫ catInfinityOneSimplexFunctor e ≫
            eqToHom (congrArg Subtype.val hTgt.symm)) ≫
          eqToHom (congrArg Subtype.val hTgt)) :=
      preservesSmallColimits_of_eqToHom_both (congrArg Subtype.val hSrc.symm)
        (congrArg Subtype.val hTgt) hF
    intro K _ q hq
    have h1 := hF' q hq
    simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h1
  · rintro ⟨hA, hB, hF⟩
    refine ⟨hSrc.symm ▸ hA, hTgt.symm ▸ hB, ?_⟩
    rw [hFun]
    intro K _ q hq
    exact preservesSmallColimits_of_eqToHom_both (congrArg Subtype.val hSrc)
      (congrArg Subtype.val hTgt.symm) hF q hq

/-- **Limit Detection in `prL.{u}`.** A left cone `q : Δ⁰ ⋆ K ⟶ prL.{u}` whose underlying cone
in `largeCatInfinity.{u}` is a limit diagram is already a limit diagram in `prL.{u}`, provided
that for every presentable quasicategory `Z` and functor `f : Z ⟶ apex(q)`, `f` preserves
`u`-small colimits whenever every composite `f ≫ π_k` does. -/
theorem isLimitDiagram_prL_of_detection {K : SSet.{u + 2}} (q : simplicialLeftCone K ⟶ prL.{u})
    (hLim : IsLimitDiagram (q ≫ prL.{u}.ι))
    (hDetect : ∀ (Z : SmallQuasicategory.{u + 1}),
      IsPresentableQuasicategory.{u, u + 1} Z.1 →
      ∀ f : Z.1 ⟶ (catInfinity.vertexEquiv
          (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ prL.{u}.ι))).1,
      (∀ k : K _⦋0⦌,
        PreservesSmallColimits.{u, u + 1} (f ≫
          eqToHom (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1) (by
            rw [delta_yonedaEquiv, leftConeEdge, ← Category.assoc, ← Category.assoc,
              stdSimplex_δ_one_joinStdIso_inv]
            congr 1
            rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]; rfl :
            SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ prL.{u}.ι) =
              (largeCatInfinity.{u}).δ (1 : Fin 2)
                (SSet.yonedaEquiv (leftConeEdge (q ≫ prL.{u}.ι) k)))) ≫
          catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (q ≫ prL.{u}.ι) k)))) →
      PreservesSmallColimits.{u, u + 1} f) :
    IsLimitDiagram q := by
  apply isLimitDiagram_of_subcomplex_edgeDetection isVertexEdgeDetermined_prL q hLim
  intro z e he₁ he₀ hComp
  rw [mem_prL_edge_iff]
  have hSrc : (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e) =
      prL.{u}.ι.app (op ⦋0⦌) z := by
    rw [delta_yonedaEquiv, he₁, Equiv.apply_symm_apply]
  have hTgt : (largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e) =
      SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ prL.{u}.ι) := by
    rw [delta_yonedaEquiv, he₀]
  have hZ : IsPresentableQuasicategory.{u, u + 1} (catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e))).1 := by
    rw [hSrc]
    exact (mem_prL_obj_zero_iff _).1 z.property
  have hA : IsPresentableQuasicategory.{u, u + 1} (catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e))).1 := by
    rw [hTgt]
    have hMem : SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ prL.{u}.ι) ∈
        prL.{u}.obj (op ⦋0⦌) := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q)).property
    exact (mem_prL_obj_zero_iff _).1 hMem
  refine ⟨hZ, hA, ?_⟩
  let Z := catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e))
  let A := catInfinity.vertexEquiv
    (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ prL.{u}.ι))
  have hTgtEq : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2)
      (SSet.yonedaEquiv e)) = A := congrArg catInfinity.vertexEquiv hTgt
  let f : Z.1 ⟶ A.1 :=
    catInfinityOneSimplexFunctor (SSet.yonedaEquiv e) ≫ eqToHom (congrArg Subtype.val hTgtEq)
  apply preservesSmallColimits_of_eqToHom_right (congrArg Subtype.val hTgtEq)
  apply hDetect Z hZ f
  intro k
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := hComp k
  have hLong : PreservesSmallColimits.{u, u + 1} (
      catInfinityOneSimplexFunctor (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))) :=
    ((mem_prL_edge_iff _).1 hσ₁).2.2
  have hConeSrc : (largeCatInfinity.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv (leftConeEdge (q ≫ prL.{u}.ι) k)) =
      SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ prL.{u}.ι) := by
    rw [delta_yonedaEquiv, leftConeEdge, ← Category.assoc, ← Category.assoc,
      stdSimplex_δ_one_joinStdIso_inv]
    congr 1
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]; rfl
  let B := catInfinity.vertexEquiv
    ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv (leftConeEdge (q ≫ prL.{u}.ι) k)))
  have hConeSrcEq : catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (1 : Fin 2)
        (SSet.yonedaEquiv (leftConeEdge (q ≫ prL.{u}.ι) k))) = A :=
    congrArg catInfinity.vertexEquiv hConeSrc
  let g : A.1 ⟶ B.1 := eqToHom (congrArg Subtype.val hConeSrcEq.symm) ≫
    catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (q ≫ prL.{u}.ι) k))
  have hLongSrc : (largeCatInfinity.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) =
      (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e) := by
    rw [delta_yonedaEquiv, delta_yonedaEquiv, ← Category.assoc, ← hσ₂, ← Category.assoc]
    congr 1; congr 1
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl
  have hLongTgt : (largeCatInfinity.{u}).δ (0 : Fin 2)
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) =
      (largeCatInfinity.{u}).δ (0 : Fin 2)
        (SSet.yonedaEquiv (leftConeEdge (q ≫ prL.{u}.ι) k)) := by
    rw [delta_yonedaEquiv, delta_yonedaEquiv, ← Category.assoc, ← hσ₀, ← Category.assoc]
    congr 1
  have hLS : catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))) =
      Z := congrArg catInfinity.vertexEquiv hLongSrc
  have hLT : catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))) =
      B := congrArg catInfinity.vertexEquiv hLongTgt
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
        (SSet.yonedaEquiv (leftConeEdge (q ≫ prL.{u}.ι) k)) hConeSrcEq rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans hEq.symm
    · have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := Z) (C₁' := B) rfl rfl
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) hLS hLT
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans hEq.symm
  let : B.1.Quasicategory := B.2
  have hPrLH : PreservesSmallColimits.{u, u + 1} h :=
    preservesSmallColimits_of_eqToHom_both (congrArg Subtype.val hLS.symm)
      (congrArg Subtype.val hLT) hLong
  intro K' _ q' hq'
  exact (preservesSmallColimits_iff_of_areHomotopic hHom).1 hPrLH q' hq'

private theorem ordinaryDiagram_factors_prL {D : Type (u + 2)} [SmallCategory D]
    (F : D ⥤ ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
    (hObj : ∀ d : D, IsPresentableQuasicategory.{u, u + 1} (F.obj d).1)
    (hMor : ∀ {a b : D} (g : a ⟶ b),
      ∃ k : (F.obj a).1 ⟶ (F.obj b).1,
        F.map g = (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv (F.obj a) (F.obj b) k) ∧
        PreservesSmallColimits.{u, u + 1} k)
    {A : SSet.{u + 2}} (φ : A ⟶ nerve D) :
    ∃ ψ : A ⟶ prL.{u},
      ψ ≫ prL.{u}.ι =
        φ ≫ nerveMap F ≫ ordinaryToSimplicialNerve
          (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) := by
  let q := φ ≫ nerveMap F ≫ ordinaryToSimplicialNerve
    (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
  have hVert : ∀ v : A _⦋0⦌, q.app (op ⦋0⦌) v ∈ prL.{u}.obj (op ⦋0⦌) := by
    intro v
    rw [mem_prL_obj_zero_iff]
    have hEval : catInfinity.vertexEquiv (q.app (op ⦋0⦌) v) =
        F.obj ((φ.app (op ⦋0⦌) v).obj 0) :=
      (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
    rw [hEval]; exact hObj _
  have hEdge : ∀ e : A _⦋1⦌, q.app (op ⦋1⦌) e ∈ prL.{u}.obj (op ⦋1⦌) := by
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
    rw [mem_prL_edge_iff]
    refine ⟨by rw [hSrc]; exact hObj _, by rw [hTgt]; exact hObj _, ?_⟩
    let g : arr.obj 0 ⟶ arr.obj 1 := arr.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    obtain ⟨k, hkMap, hkPrL⟩ := hMor g
    have hArrEq : arr = ComposableArrows.mk₁ g := by
      refine CategoryTheory.Functor.ext (fun t ↦ by fin_cases t <;> rfl) ?_
      intro i j hij
      fin_cases i <;> fin_cases j
      · have h00 : hij = 𝟙 _ := Subsingleton.elim _ _
        subst h00; simp [ComposableArrows.mk₁]
      · have h01 : hij = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _
        subst h01; simp [ComposableArrows.mk₁, g]
      · exact absurd (leOfHom hij) (by decide)
      · have h11 : hij = 𝟙 _ := Subsingleton.elim _ _
        subst h11; simp [ComposableArrows.mk₁]
    have hVal : q.app (op ⦋1⦌) e =
        SSet.yonedaEquiv
          ((catInfinity.edgeEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1))).symm k).val := by
      have hApp := congrArg (fun x ↦ (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app (op ⦋1⦌) x) hArrEq
      exact hApp.trans (ordinaryToSimplicialNerve_catInfinity_edge F g k hkMap)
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
    intro K' _ q' hq'
    exact preservesSmallColimits_of_eqToHom_both
      (congrArg Subtype.val hSrc) (congrArg Subtype.val hTgt.symm) hkPrL q' hq'
  refine ⟨Subcomplex.lift q (by
    rintro ⟨d⟩ _ ⟨x, rfl⟩
    apply isVertexEdgeDetermined_prL.{u} (q.app (op d) x)
    · intro v
      have hNat := NatTrans.naturality_apply q (SimplexCategory.const ⦋0⦌ d v).op x
      exact hNat ▸ hVert _
    · intro α
      have hNat := NatTrans.naturality_apply q α.op x
      exact hNat ▸ hEdge _), Subcomplex.lift_ι _ _⟩

private theorem isIso_homMk_of_edge_eq {Z : SSet.{v}} {x y x' y' : Z _⦋0⦌}
    {e : Edge x y} {e' : Edge x' y'}
    (he : IsIso (HomotopyCategory.homMk e)) (h : e.edge = e'.edge) :
    IsIso (HomotopyCategory.homMk e') := by
  have hx : x = x' := e.src_eq.symm.trans ((congrArg (Z.δ (1 : Fin 2)) h).trans e'.src_eq)
  have hy : y = y' := e.tgt_eq.symm.trans ((congrArg (Z.δ (0 : Fin 2)) h).trans e'.tgt_eq)
  subst hx hy
  have : e = e' := Edge.ext h
  subst this
  exact he

private theorem mem_prL_twoSimplex_of_faces (σ : (largeCatInfinity.{u}) _⦋2⦌)
    (h0 : (largeCatInfinity.{u}).δ (0 : Fin 3) σ ∈ prL.{u}.obj (op ⦋1⦌))
    (h1 : (largeCatInfinity.{u}).δ (1 : Fin 3) σ ∈ prL.{u}.obj (op ⦋1⦌))
    (h2 : (largeCatInfinity.{u}).δ (2 : Fin 3) σ ∈ prL.{u}.obj (op ⦋1⦌)) :
    σ ∈ prL.{u}.obj (op ⦋2⦌) := by
  have hMapComp {a b c : SimplexCategory} (α : a ⟶ b) (β : b ⟶ c)
      (x : (largeCatInfinity.{u}).obj (op c)) :
      (largeCatInfinity.{u}).map (α ≫ β).op x =
        (largeCatInfinity.{u}).map α.op ((largeCatInfinity.{u}).map β.op x) :=
    ConcreteCategory.congr_hom ((largeCatInfinity.{u}).map_comp β.op α.op) x
  have hVertMem (v : Fin 3) :
      (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ v).op σ ∈ prL.{u}.obj (op ⦋0⦌) := by
    have hv0 : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
    rcases hv0 with rfl | rfl | rfl
    · have hEq : SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 =
          SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.δ (2 : Fin 3) := by
        ext t; fin_cases t; rfl
      rw [hEq, hMapComp]
      exact prL.{u}.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op h2
    · have hEq : SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 =
          SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.δ (2 : Fin 3) := by
        ext t; fin_cases t; rfl
      rw [hEq, hMapComp]
      exact prL.{u}.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op h2
    · have hEq : SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 =
          SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.δ (0 : Fin 3) := by
        ext t; fin_cases t; rfl
      rw [hEq, hMapComp]
      exact prL.{u}.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op h0
  apply isVertexEdgeDetermined_prL.{u} σ hVertMem
  intro α
  have hcases : α = SimplexCategory.δ (0 : Fin 3) ∨
      α = SimplexCategory.δ (1 : Fin 3) ∨
      α = SimplexCategory.δ (2 : Fin 3) ∨
      (∃ v : Fin 3, α = SimplexCategory.const ⦋1⦌ ⦋2⦌ v) := by
    have hle : α.toOrderHom 0 ≤ α.toOrderHom 1 := α.toOrderHom.monotone (by decide)
    generalize h0a : α.toOrderHom 0 = a
    generalize h1a : α.toOrderHom 1 = b
    rw [h0a, h1a] at hle
    fin_cases a <;> fin_cases b
    · right; right; right
      exact ⟨0, by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; exact h0a; exact h1a⟩
    · right; right; left
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; exact h0a; exact h1a
    · right; left
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; exact h0a; exact h1a
    · exact absurd hle (by decide)
    · right; right; right
      exact ⟨1, by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; exact h0a; exact h1a⟩
    · left
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; exact h0a; exact h1a
    · exact absurd hle (by decide)
    · exact absurd hle (by decide)
    · right; right; right
      exact ⟨2, by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; exact h0a; exact h1a⟩
  rcases hcases with rfl | rfl | rfl | ⟨v, rfl⟩
  · exact h0
  · exact h1
  · exact h2
  · have hconst : SimplexCategory.const ⦋1⦌ ⦋2⦌ v =
        SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ v := by
      ext i; rfl
    rw [hconst, hMapComp]
    exact prL.{u}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (hVertMem v)

private theorem isIso_prL_edge_of_categoricalEquivalence {X Y : SmallQuasicategory.{u + 1}}
    (_hX : IsPresentableQuasicategory.{u, u + 1} X.1)
    (hY : IsPresentableQuasicategory.{u, u + 1} Y.1)
    {e : (prL.{u} : SSet.{u + 2}) _⦋1⦌} {f : X.1 ⟶ Y.1}
    (hf : SSet.categoricalEquivalences f)
    (he : prL.{u}.ι.app (op ⦋1⦌) e =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv X Y).symm f).val) :
    IsIso (HomotopyCategory.homMk (Edge.mk' e)) := by
  let : X.1.Quasicategory := X.2
  let : Y.1.Quasicategory := Y.2
  have hIsoCat : IsIso (HomotopyCategory.homMk (Edge.mk' (prL.{u}.ι.app (op ⦋1⦌) e))) :=
    isIso_homMk_of_edge_eq ((isIso_homMk_catInfinity_iff_categoricalEquivalences f).2 hf) he.symm
  -- Pull back the inverse edge along `prL.{u}.ι` using repleteness (`mem_prL_of_isIso_source`).
  obtain ⟨invS⟩ := (isIso_homMk_iff_nonempty_invStruct
    (Edge.mk' (prL.{u}.ι.app (op ⦋1⦌) e))).1 hIsoCat
  have hInvIso : IsIso (HomotopyCategory.homMk invS.inv) :=
    (isIso_homMk_iff_nonempty_invStruct invS.inv).2
      ⟨⟨Edge.mk' (prL.{u}.ι.app (op ⦋1⦌) e), invS.invHomId, invS.homInvId⟩⟩
  have hInvMem : invS.inv.edge ∈ prL.{u}.obj (op ⦋1⦌) := by
    have hSrcPres : IsPresentableQuasicategory.{u, u + 1}
        (catInfinityEdgeSource (SSet.yonedaEquiv.symm invS.inv.edge)).1 := by
      have hSrcEq : catInfinityEdgeSource (SSet.yonedaEquiv.symm invS.inv.edge) = Y := by
        change catInfinity.vertexEquiv (SSet.yonedaEquiv (edgeEndpointPoint _ 0)) = Y
        rw [edgeEndpointPoint_zero]
        have hδ : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm invS.inv.edge) =
            (largeCatInfinity.{u}).δ (1 : Fin 2) invS.inv.edge := by
          change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ _) = _
          rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; rfl
        rw [hδ, invS.inv.src_eq, he, delta_yonedaEquiv]
        exact ((catInfinity.edgeEquiv X Y).symm f).property.2
      rw [hSrcEq]
      exact hY
    have hInvIso' : IsIso (HomotopyCategory.homMk
        (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm invS.inv.edge)))) :=
      isIso_homMk_of_edge_eq hInvIso (Equiv.apply_symm_apply _ _).symm
    have := mem_prL_of_isIso_source (SSet.yonedaEquiv.symm invS.inv.edge) hInvIso' hSrcPres
    rwa [Equiv.apply_symm_apply] at this
  let invEdge : Edge ((prL.{u} : SSet.{u + 2}).δ (0 : Fin 2) e)
      ((prL.{u} : SSet.{u + 2}).δ (1 : Fin 2) e) :=
    Edge.mk ⟨invS.inv.edge, hInvMem⟩
      (Subtype.ext invS.inv.src_eq) (Subtype.ext invS.inv.tgt_eq)
  have hσHI : invS.homInvId.simplex ∈ prL.{u}.obj (op ⦋2⦌) :=
    mem_prL_twoSimplex_of_faces _ (invS.homInvId.d₀.symm ▸ hInvMem)
      (invS.homInvId.d₁.symm ▸
        prL.{u}.map (SimplexCategory.σ (0 : Fin 1)).op
          ((prL.{u} : SSet.{u + 2}).δ (1 : Fin 2) e).property)
      (invS.homInvId.d₂.symm ▸ e.property)
  have hσIH : invS.invHomId.simplex ∈ prL.{u}.obj (op ⦋2⦌) :=
    mem_prL_twoSimplex_of_faces _ (invS.invHomId.d₀.symm ▸ e.property)
      (invS.invHomId.d₁.symm ▸
        prL.{u}.map (SimplexCategory.σ (0 : Fin 1)).op
          ((prL.{u} : SSet.{u + 2}).δ (0 : Fin 2) e).property)
      (invS.invHomId.d₂.symm ▸ hInvMem)
  exact (isIso_homMk_iff_nonempty_invStruct (Edge.mk' e)).2 ⟨{
    inv := invEdge
    homInvId := Edge.CompStruct.mk ⟨invS.homInvId.simplex, hσHI⟩
      (Subtype.ext invS.homInvId.d₂) (Subtype.ext invS.homInvId.d₀) (Subtype.ext invS.homInvId.d₁)
    invHomId := Edge.CompStruct.mk ⟨invS.invHomId.simplex, hσIH⟩
      (Subtype.ext invS.invHomId.d₂) (Subtype.ext invS.invHomId.d₀)
      (Subtype.ext invS.invHomId.d₁) }⟩

/-! ### Section 2: Unconditional small products in `prL.{u}` -/

/-- Each projection out of a product of quasicategories preserves `u`-small colimits. -/
theorem preservesSmallColimits_pi_proj {I : Type (u + 1)}
    (C : I → SSet.{u + 1}) [∀ i, (C i).Quasicategory] (i : I) :
    PreservesSmallColimits.{u, u + 1} (Pi.π C i) :=
  fun _ hq ↦ (isColimitDiagram_pi_iff _).1 hq i

/-- A functor into a product of quasicategories preserves `u`-small colimits iff every
projection composite does. -/
theorem preservesSmallColimits_into_pi_iff {I : Type (u + 1)}
    (C : I → SSet.{u + 1}) [∀ i, (C i).Quasicategory]
    {Z : SSet.{u + 1}} (f : Z ⟶ ∏ᶜ C) :
    PreservesSmallColimits.{u, u + 1} f ↔
      ∀ i : I, PreservesSmallColimits.{u, u + 1} (f ≫ Pi.π C i) := by
  constructor
  · intro hf i
    exact preservesSmallColimits_comp hf (preservesSmallColimits_pi_proj C i)
  · intro hf K _ q hq
    apply (isColimitDiagram_pi_iff (q ≫ f)).2
    intro i
    rw [Category.assoc]
    exact hf i q hq

private theorem preservesSmallColimits_productConeArrow {ι : Type u}
    (C : ULift.{u + 1} ι → SmallQuasicategory.{u + 1})
    {a b : ProductConePoset (ULift.{u + 2} (ULift.{u + 1} ι))} (h : a ≤ b) :
    PreservesSmallColimits.{u, u + 1} (productConeArrow C h) := by
  let : ∀ i, (C i).1.Quasicategory := fun i ↦ (C i).2
  intro K _ q hq
  cases a with
  | none =>
    cases b with
    | none => exact preservesSmallColimits_id _ q hq
    | some j => exact preservesSmallColimits_pi_proj (fun i ↦ (C i).1) j.down q hq
  | some i =>
    cases b with
    | none => exact (productConePoset_not_some_le_none h).elim
    | some j =>
      have hij : i = j := productConePoset_some_eq h
      subst hij
      exact preservesSmallColimits_id _ q hq

private theorem exists_isLimitDiagram_prL_productCone {ι : Type u}
    (C : ULift.{u + 1} ι → SmallQuasicategory.{u + 1})
    (hC : ∀ i, IsPresentableQuasicategory.{u, u + 1} (C i).1) :
    ∃ q : simplicialLeftCone (nerve (Discrete (ULift.{u + 2} (ULift.{u + 1} ι)))) ⟶ prL.{u},
      q ≫ prL.{u}.ι = largeCatInfinityProductCone C ∧ IsLimitDiagram q := by
  let I := ULift.{u + 1} ι
  let J := ULift.{u + 2} I
  let : ∀ i, (C i).1.Quasicategory := fun i ↦ (C i).2
  let : Small.{u} I := small_of_injective ULift.down_injective
  have hP : IsPresentableQuasicategory.{u, u + 1} (∏ᶜ (fun i : I ↦ (C i).1)) :=
    HigherToposTheory.isPresentableQuasicategory_pi_of_small hC
  let F := optionULiftDownFunctor I ⋙ largeCatInfinityProductFunctor C
  have hObj : ∀ d : ProductConePoset J, IsPresentableQuasicategory.{u, u + 1} (F.obj d).1 := by
    rintro (_ | j)
    · exact hP
    · exact hC j.down
  have hMor : ∀ {a b : ProductConePoset J} (g : a ⟶ b),
      ∃ k : (F.obj a).1 ⟶ (F.obj b).1,
        F.map g = (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv (F.obj a) (F.obj b) k) ∧
        PreservesSmallColimits.{u, u + 1} k := by
    intro a b g
    exact ⟨productConeArrow C (leOfHom g), largeCatInfinityProductFunctor_map_eq C (leOfHom g),
      preservesSmallColimits_productConeArrow C (leOfHom g)⟩
  obtain ⟨qJ, hqJ⟩ := ordinaryDiagram_factors_prL F hObj hMor
    (nerveLeftCone (productConeInPoset J))
  change qJ ≫ prL.{u}.ι = largeCatInfinityProductCone C at hqJ
  refine ⟨qJ, hqJ, ?_⟩
  let P : SmallQuasicategory.{u + 1} :=
    ⟨∏ᶜ (fun i : I ↦ (C i).1), quasicategory_pi_of_factors (fun i ↦ (C i).2)⟩
  have hPt : catInfinity.vertexEquiv (SSet.yonedaEquiv
      (simplicialLeftConePoint.app (nerve (Discrete J)) ≫ qJ ≫ prL.{u}.ι)) = P := by
    rw [hqJ, largeCatInfinityProductCone_point, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply isLimitDiagram_prL_of_detection qJ
    (by rw [hqJ]; exact isLimitDiagram_largeCatInfinityProductCone C)
  intro Z _ f hf
  apply preservesSmallColimits_of_eqToHom_right (congrArg Subtype.val hPt)
  apply (preservesSmallColimits_into_pi_iff (fun i : I ↦ (C i).1) _).2
  intro i
  let k : (nerve (Discrete J)) _⦋0⦌ := nerveEquiv.symm (Discrete.mk (ULift.up i))
  have hfk : PreservesSmallColimits.{u, u + 1} _ := hf k
  have hEdgeEq : leftConeEdge (qJ ≫ prL.{u}.ι) k =
      ((catInfinity.edgeEquiv P (C i)).symm (Limits.Pi.π (fun j : I ↦ (C j).1) i)).val := by
    rw [hqJ]
    exact largeCatInfinityProductCone_edge C k
  have hSrcEq : (largeCatInfinity.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv (leftConeEdge (qJ ≫ prL.{u}.ι) k)) =
      SSet.yonedaEquiv (simplicialLeftConePoint.app (nerve (Discrete J)) ≫ qJ ≫ prL.{u}.ι) := by
    rw [hEdgeEq, hqJ, largeCatInfinityProductCone_point]
    have h1 := ((catInfinity.edgeEquiv P (C i)).symm
      (Limits.Pi.π (fun j : I ↦ (C j).1) i)).property.1
    apply catInfinity.vertexEquiv.injective
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv ((catInfinity.edgeEquiv P (C i)).symm
        (Limits.Pi.π (fun j : I ↦ (C j).1) i)).val)) = P
    rw [← SSet.yonedaEquiv_naturality] at h1
    exact h1
  have hTgtEq : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2)
      (SSet.yonedaEquiv (leftConeEdge (qJ ≫ prL.{u}.ι) k))) = C i := by
    rw [hEdgeEq]
    have h0 := ((catInfinity.edgeEquiv P (C i)).symm
      (Limits.Pi.π (fun j : I ↦ (C j).1) i)).property.2
    rw [← SSet.yonedaEquiv_naturality] at h0
    exact h0
  have hFComp : f ≫ eqToHom (congrArg Subtype.val hPt) ≫ Limits.Pi.π (fun j : I ↦ (C j).1) i =
      (f ≫ eqToHom (congrArg Subtype.val (congrArg catInfinity.vertexEquiv hSrcEq.symm)) ≫
        catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (qJ ≫ prL.{u}.ι) k))) ≫
        eqToHom (congrArg Subtype.val hTgtEq) := by
    have hFun : catInfinityOneSimplexFunctor
        (SSet.yonedaEquiv (leftConeEdge (qJ ≫ prL.{u}.ι) k)) =
        eqToHom (congrArg Subtype.val (congrArg catInfinity.vertexEquiv hSrcEq)) ≫
        eqToHom (congrArg Subtype.val hPt) ≫ Limits.Pi.π (fun j : I ↦ (C j).1) i ≫
        eqToHom (congrArg Subtype.val hTgtEq.symm) := by
      have hSymm := catInfinity_edgeEquiv_symm_eqToHom (C₀' := P) (C₁' := C i) rfl rfl
        (SSet.yonedaEquiv (leftConeEdge (qJ ≫ prL.{u}.ι) k))
        ((congrArg catInfinity.vertexEquiv hSrcEq).trans hPt) hTgtEq
      rw [Equiv.symm_apply_apply] at hSymm
      have hInj := (catInfinity.edgeEquiv P (C i)).symm.injective
        (Subtype.ext (hSymm.trans hEdgeEq))
      have hRes := congrArg (fun m ↦ eqToHom (congrArg Subtype.val
        (congrArg catInfinity.vertexEquiv hSrcEq)) ≫
        eqToHom (congrArg Subtype.val hPt) ≫ m ≫ eqToHom (congrArg Subtype.val hTgtEq.symm)) hInj
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hRes
    rw [hFun]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]
  rw [Category.assoc, hFComp]
  apply preservesSmallColimits_of_eqToHom_right (congrArg Subtype.val hTgtEq.symm)
  intro K _ q hq
  have h1 := hfk q hq
  simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.comp_id] using h1

/-- **Unconditional small products in `Pr^L`.** Every `u`-small family of vertices in `prL.{u}`
admits a product cone in `prL.{u}` preserved by `prL.{u}.ι : prL.{u} ⟶ largeCatInfinity.{u}`. -/
theorem exists_preserved_smallProduct_prL (A : Type (u + 2)) [Small.{u} A]
    (X : A → (prL.{u} : SSet.{u + 2}) _⦋0⦌) :
    ∃ q : simplicialLeftCone (nerve (Discrete A)) ⟶ prL.{u},
      simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ q = discreteDiagram X ∧
        IsLimitDiagram q ∧ IsLimitDiagram (q ≫ prL.{u}.ι) := by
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
  let C : I → SmallQuasicategory.{u + 1} := fun i ↦
    catInfinity.vertexEquiv (prL.{u}.ι.app (op ⦋0⦌) (X (e.symm (ULift.up i))))
  have hC : ∀ i, IsPresentableQuasicategory.{u, u + 1} (C i).1 := fun i ↦
    (mem_prL_obj_zero_iff _).1 (X (e.symm (ULift.up i))).property
  obtain ⟨qJ, hqJ, hqJlim⟩ := exists_isLimitDiagram_prL_productCone C hC
  let qA : simplicialLeftCone (nerve (Discrete A)) ⟶ prL.{u} :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫ qJ
  have hqAIota : qA ≫ prL.{u}.ι =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫
        largeCatInfinityProductCone C := by
    dsimp only [qA]; rw [Category.assoc, hqJ]
  have hBase : simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ qA = discreteDiagram X := by
    apply (cancel_mono prL.{u}.ι).1
    rw [Category.assoc, hqAIota]
    change (simplicialJoinInr (Δ[0] : SSet.{u + 2}) (nerve (Discrete A)) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom)) ≫
      largeCatInfinityProductCone C = _
    rw [simplicialJoinInr_naturality, Category.assoc]
    change eNerve.hom ≫ simplicialLeftConeDiagram.app (nerve (Discrete J)) ≫
      largeCatInfinityProductCone C = _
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
    dsimp only [C]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨qA, hBase, (isLimitDiagram_precomp_iso_iff eNerve qJ).2 hqJlim, ?_⟩
  rw [hqAIota]
  exact (isLimitDiagram_precomp_iso_iff eNerve (largeCatInfinityProductCone C)).2
    (isLimitDiagram_largeCatInfinityProductCone C)

/-- **Unconditional small products in `Pr^L` (existence).** `prL.{u}` admits all `u`-small
products. -/
theorem admitsSmallProducts_prL :
    AdmitsSmallProducts.{u, u + 2} (prL.{u} : SSet.{u + 2}) := by
  intro A _ X
  obtain ⟨q, hBase, hLim, _⟩ := exists_preserved_smallProduct_prL A X
  exact ⟨q, hBase, hLim⟩

/-- **Unconditional small products in `Pr^L` (preservation).** The inclusion
`prL.{u}.ι : prL.{u} ⟶ largeCatInfinity.{u}` preserves all `u`-small products. -/
theorem preservesSmallProducts_prL_ι :
    PreservesSmallProducts.{u, u + 2} prL.{u}.ι := by
  intro A _ q hq
  let : (prL.{u} : SSet.{u + 2}).Quasicategory := quasicategory_prL.{u}
  let X : A → (prL.{u} : SSet.{u + 2}) _⦋0⦌ := fun a ↦
    SSet.yonedaEquiv (discreteNerveVertex A a ≫
      simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ q)
  have hBaseEq : simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ q = discreteDiagram X := by
    apply (cancel_epi (discreteNerveIsoCoproduct A).inv).1
    apply Sigma.hom_ext; intro a
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc (Sigma.ι _ a),
      discreteNerveIsoCoproduct_inv_comp_ι, discreteNerveVertex_comp_discreteDiagram]
    dsimp only [X]
    rw [Category.assoc, Equiv.symm_apply_apply]
  obtain ⟨q₁, hBase₁, hLim₁, hLim₁Iota⟩ := exists_preserved_smallProduct_prL A X
  exact isLimitDiagram_postcomp_of_exists_preserved_limit prL.{u}.ι
    (hBase₁.trans hBaseEq.symm) hLim₁ hq hLim₁Iota

/-! ### Section 3: Unconditional pullbacks in `prL.{u}` via HTT Proposition 5.5.3.12 -/

private theorem largeCatInfinityPullbackCone_factors_prL
    {X B Y : SmallQuasicategory.{u + 1}}
    (hX : IsPresentableQuasicategory.{u, u + 1} X.1)
    (hB : IsPresentableQuasicategory.{u, u + 1} B.1)
    (hY : IsPresentableQuasicategory.{u, u + 1} Y.1)
    (p : X.1 ⟶ Y.1) (q : B.1 ⟶ Y.1)
    (hp : SSet.categoricalFibrations p)
    (hpC : PreservesSmallColimits.{u, u + 1} p) (hqC : PreservesSmallColimits.{u, u + 1} q) :
    ∃ qL : simplicialLeftCone (Λ[2, 2] : SSet.{u + 2}) ⟶ prL.{u},
      qL ≫ prL.{u}.ι = largeCatInfinityPullbackCone p q hp ∧ IsLimitDiagram qL := by
  let : X.1.Quasicategory := X.2
  let : B.1.Quasicategory := B.2
  let : Y.1.Quasicategory := Y.2
  have hP : IsPresentableQuasicategory.{u, u + 1} (pullback p q) :=
    isPresentableQuasicategory_of_isPullback_categoricalFibration.{u, u + 1}
      (IsPullback.of_hasPullback p q) hp hX hB hY hpC hqC
  obtain ⟨hSndC, hFstC⟩ :=
    preservesSmallColimits_projections_of_isPullback_categoricalFibration
      (IsPullback.of_hasPullback p q) hp hX.2 hB.2 hpC hqC
  let F := largeCatInfinityPullbackFunctor p q hp
  have hObj (a : SquarePoset.{u + 2}) : IsPresentableQuasicategory.{u, u + 1} (F.obj a).1 := by
    rcases a with ⟨⟨a₁, a₂⟩⟩
    fin_cases a₁ <;> fin_cases a₂
    · exact hP
    · exact hB
    · exact hX
    · exact hY
  have hMap {a b : SquarePoset.{u + 2}} (h : a ≤ b) :
      PreservesSmallColimits.{u, u + 1} (pullbackSquareMap p q hp h) := by
    intro K _ c hc
    rcases a with ⟨⟨a₁, a₂⟩⟩
    rcases b with ⟨⟨b₁, b₂⟩⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂
    · exact preservesSmallColimits_id _ c hc
    · exact hSndC c hc
    · exact hFstC c hc
    · exact preservesSmallColimits_comp hFstC hpC c hc
    · exact (not_le_squarePoset (by decide) h).elim
    · exact preservesSmallColimits_id _ c hc
    · exact (not_le_squarePoset (by decide) h).elim
    · exact hqC c hc
    · exact (not_le_squarePoset (by decide) h).elim
    · exact (not_le_squarePoset (by decide) h).elim
    · exact preservesSmallColimits_id _ c hc
    · exact hpC c hc
    · exact (not_le_squarePoset (by decide) h).elim
    · exact (not_le_squarePoset (by decide) h).elim
    · exact (not_le_squarePoset (by decide) h).elim
    · exact preservesSmallColimits_id _ c hc
  obtain ⟨qL, hqLι⟩ := ordinaryDiagram_factors_prL F hObj
    (fun g ↦ ⟨pullbackSquareMap p q hp (leOfHom g), rfl, hMap (leOfHom g)⟩)
    squareConeChart.{u + 2}
  refine ⟨qL, hqLι, ?_⟩
  let P : SmallQuasicategory.{u + 1} :=
    ⟨pullback p q, quasicategory_pullback_of_categoricalFibration p q hp⟩
  have hPt : catInfinity.vertexEquiv (SSet.yonedaEquiv
      (simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u + 2}) ≫ qL ≫ prL.{u}.ι)) = P := by
    rw [hqLι]
    change catInfinity.vertexEquiv (SSet.yonedaEquiv
      ((simplicialLeftConePoint.app _ ≫ squareConeChart.{u + 2}) ≫
        nerveMap F ≫ ordinaryToSimplicialNerve _)) = P
    rw [squareConeChart_apex]
    exact (coherentNerveVertexEquiv_eval _).trans
      (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
  apply isLimitDiagram_prL_of_detection qL
    (by rw [hqLι]; exact isLimitDiagram_largeCatInfinityPullbackCone p q hp)
  intro Z _ f hf
  apply preservesSmallColimits_of_eqToHom_right (congrArg Subtype.val hPt)
  apply (preservesSmallColimits_iff_of_isPullback_categoricalFibration
    (IsPullback.of_hasPullback p q) hp hX.2 hB.2 hpC hqC _).2
  have hConeProj (v : (Λ[2, 2] : SSet.{u + 2}) _⦋0⦌) (a : SquarePoset.{u + 2})
      (hv : (squareConeChart.{u + 2}.app (op ⦋0⦌)
        ((simplicialLeftConeDiagram.app _).app (op ⦋0⦌) v)).obj 0 = a)
      (hle : (⟨(0, 0)⟩ : SquarePoset.{u + 2}) ≤ a) :
      PreservesSmallColimits.{u, u + 1}
        (f ≫ eqToHom (congrArg Subtype.val hPt) ≫ pullbackSquareMap p q hp hle) := by
    have hfv : PreservesSmallColimits.{u, u + 1} _ := hf v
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
        have hApp0 : (squareConeChart.{u + 2}.app (op ⦋1⦌)
            (SSet.yonedaEquiv rawEdge)).obj 0 =
            (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rawEdge ≫
              squareConeChart.{u + 2})).obj 0 := by
          rw [← SSet.yonedaEquiv_comp, ← delta_yonedaEquiv]; rfl
        change (squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge)).obj 0 = _
        rw [hApp0, ← Category.assoc, hSrcEdge, squareConeChart_apex]; rfl
      · have hTgtEdge : stdSimplex.δ (0 : Fin 2) ≫ rawEdge =
            SSet.yonedaEquiv.symm v ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) := by
          dsimp only [rawEdge]
          rw [← Category.assoc, stdSimplex_δ_zero_joinStdIso_inv,
            simplicialJoinInr_naturality]; rfl
        have hApp1 : (squareConeChart.{u + 2}.app (op ⦋1⦌)
            (SSet.yonedaEquiv rawEdge)).obj 1 =
            (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ rawEdge ≫
              squareConeChart.{u + 2})).obj 0 := by
          rw [← SSet.yonedaEquiv_comp, ← delta_yonedaEquiv]; rfl
        change (squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge)).obj 1 = _
        rw [hApp1, ← Category.assoc, hTgtEdge, Category.assoc, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply]
        exact hv
    have hEdgeVal : SSet.yonedaEquiv (leftConeEdge (qL ≫ prL.{u}.ι) v) =
        SSet.yonedaEquiv
          ((catInfinity.edgeEquiv P (F.obj a)).symm (pullbackSquareMap p q hp hle)).val := by
      have hFactor : leftConeEdge (qL ≫ prL.{u}.ι) v =
          rawEdge ≫ squareConeChart.{u + 2} ≫ nerveMap F ≫ ordinaryToSimplicialNerve _ := by
        dsimp only [leftConeEdge, rawEdge]
        simp only [Category.assoc, hqLι]
        rfl
      rw [hFactor, SSet.yonedaEquiv_comp]
      change (nerveMap F ≫ ordinaryToSimplicialNerve _).app (op ⦋1⦌)
        (squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge)) = _
      have hApp := congrArg (fun x ↦ (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app (op ⦋1⦌) x) hEdgeArr
      exact hApp.trans (ordinaryToSimplicialNerve_catInfinity_edge F (homOfLE hle)
        (pullbackSquareMap p q hp hle) rfl)
    have hSrcEq : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2)
        (SSet.yonedaEquiv (leftConeEdge (qL ≫ prL.{u}.ι) v))) = P := by
      rw [hEdgeVal, delta_yonedaEquiv]
      exact ((catInfinity.edgeEquiv P (F.obj a)).symm (pullbackSquareMap p q hp hle)).property.1
    have hTgtEq : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2)
        (SSet.yonedaEquiv (leftConeEdge (qL ≫ prL.{u}.ι) v))) = F.obj a := by
      rw [hEdgeVal, delta_yonedaEquiv]
      exact ((catInfinity.edgeEquiv P (F.obj a)).symm (pullbackSquareMap p q hp hle)).property.2
    have hEdgeF :
        catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (qL ≫ prL.{u}.ι) v)) =
        eqToHom (congrArg Subtype.val hSrcEq) ≫ pullbackSquareMap p q hp hle ≫
          eqToHom (congrArg Subtype.val hTgtEq.symm) := by
      have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := P) (C₁' := F.obj a) rfl rfl
        (SSet.yonedaEquiv (leftConeEdge (qL ≫ prL.{u}.ι) v)) hSrcEq hTgtEq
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
          catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (qL ≫ prL.{u}.ι) v))) ≫
          eqToHom (congrArg Subtype.val hTgtEq) := by
      rw [hEdgeF]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [hComp]
    intro K _ c hc
    have h1 := preservesSmallColimits_of_eqToHom_both rfl (congrArg Subtype.val hTgtEq) hfv c hc
    simpa only [eqToHom_refl, Category.id_comp] using h1
  constructor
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

private theorem isEquivalenceCylinder_cospanCyl_prL {X X' B Y : SmallQuasicategory.{u + 1}}
    (hX : IsPresentableQuasicategory.{u, u + 1} X.1)
    (hX' : IsPresentableQuasicategory.{u, u + 1} X'.1)
    (hB : IsPresentableQuasicategory.{u, u + 1} B.1)
    (hY : IsPresentableQuasicategory.{u, u + 1} Y.1)
    (p : X.1 ⟶ Y.1) (p' : X'.1 ⟶ Y.1) (q : B.1 ⟶ Y.1) (i : X.1 ⟶ X'.1) (hi : i ≫ p' = p)
    (hiCat : SSet.categoricalEquivalences i)
    (HL : (Λ[2, 2] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ prL.{u})
    (hHLι : HL ≫ prL.{u}.ι =
      horn22CylinderIsoNerve.{u + 2}.hom ≫
        nerveMap (cospanCylFunctor (X := X) (X' := X') (B := B) (Y := Y) p p' q i hi) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})) :
    IsEquivalenceCylinder HL := by
  let G := cospanCylFunctor (X := X) (X' := X') (B := B) (Y := Y) p p' q i hi
  let H₀ : (Λ[2, 2] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
    horn22CylinderIsoNerve.{u + 2}.hom ≫ nerveMap G ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
  apply (isEquivalenceCylinder_iff HL).2
  rintro ⟨x, hx⟩
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  have hCylVal (j : Fin 3)
      (hj : stdSimplex.obj₀Equiv.symm j ∈ (horn 2 (2 : Fin 3)).obj (op ⦋0⦌)) :
      prL.{u}.ι.app (op ⦋1⦌) (cylinderEdge HL ⟨stdSimplex.obj₀Equiv.symm j, hj⟩) =
      cylinderEdge H₀ ⟨stdSimplex.obj₀Equiv.symm j, hj⟩ := by
    rw [← cylinderEdge_comp, hHLι]
  fin_cases k
  · change IsIso (HomotopyCategory.homMk
      (Edge.mk' (cylinderEdge HL ⟨stdSimplex.obj₀Equiv.symm 0, hx⟩)))
    apply isIso_prL_edge_of_categoricalEquivalence hX hX' hiCat
    rw [hCylVal 0 hx]
    dsimp only [H₀]
    rw [cylinderEdge_comp]
    let f₀ : (⟨⟨⟨(1, 0), by decide⟩⟩, 0⟩ : CospanCylPoset.{u + 2}) ⟶
        ⟨⟨⟨(1, 0), by decide⟩⟩, 1⟩ :=
      homOfLE ⟨ULift.up_le.{0, u + 2}.2 (by decide), by decide⟩
    have hArr' : cylinderEdge horn22CylinderIsoNerve.{u + 2}.hom
        ⟨stdSimplex.obj₀Equiv.symm 0, hx⟩ = ComposableArrows.mk₁ f₀ := by
      refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases t <;> rfl
    rw [hArr']; exact ordinaryToSimplicialNerve_catInfinity_edge G f₀ i rfl
  · change IsIso (HomotopyCategory.homMk
      (Edge.mk' (cylinderEdge HL ⟨stdSimplex.obj₀Equiv.symm 1, hx⟩)))
    apply isIso_prL_edge_of_categoricalEquivalence hB hB (SSet.categoricalEquivalences.id_mem B.1)
    rw [hCylVal 1 hx]
    dsimp only [H₀]
    rw [cylinderEdge_comp]
    let f₁ : (⟨⟨⟨(0, 1), by decide⟩⟩, 0⟩ : CospanCylPoset.{u + 2}) ⟶
        ⟨⟨⟨(0, 1), by decide⟩⟩, 1⟩ :=
      homOfLE ⟨ULift.up_le.{0, u + 2}.2 (by decide), by decide⟩
    have hArr' : cylinderEdge horn22CylinderIsoNerve.{u + 2}.hom
        ⟨stdSimplex.obj₀Equiv.symm 1, hx⟩ = ComposableArrows.mk₁ f₁ := by
      refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases t <;> rfl
    rw [hArr']; exact ordinaryToSimplicialNerve_catInfinity_edge G f₁ (𝟙 B.1) rfl
  · change IsIso (HomotopyCategory.homMk
      (Edge.mk' (cylinderEdge HL ⟨stdSimplex.obj₀Equiv.symm 2, hx⟩)))
    apply isIso_prL_edge_of_categoricalEquivalence hY hY (SSet.categoricalEquivalences.id_mem Y.1)
    rw [hCylVal 2 hx]
    dsimp only [H₀]
    rw [cylinderEdge_comp]
    let f₂ : (⟨⟨⟨(1, 1), by decide⟩⟩, 0⟩ : CospanCylPoset.{u + 2}) ⟶
        ⟨⟨⟨(1, 1), by decide⟩⟩, 1⟩ :=
      homOfLE ⟨ULift.up_le.{0, u + 2}.2 (by decide), by decide⟩
    have hArr' : cylinderEdge horn22CylinderIsoNerve.{u + 2}.hom
        ⟨stdSimplex.obj₀Equiv.symm 2, hx⟩ = ComposableArrows.mk₁ f₂ := by
      refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases t <;> rfl
    rw [hArr']; exact ordinaryToSimplicialNerve_catInfinity_edge G f₂ (𝟙 Y.1) rfl

/-- Every cospan in `prL.{u}` admits a pullback cone preserved by
`prL.{u}.ι : prL.{u} ⟶ largeCatInfinity.{u}`. -/
theorem exists_preserved_pullback_prL
    (d : (Λ[2, 2] : SSet.{u + 2}) ⟶ prL.{u}) :
    ∃ q : simplicialLeftCone (Λ[2, 2] : SSet.{u + 2}) ⟶ prL.{u},
      simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) ≫ q = d ∧
        IsLimitDiagram q ∧ IsLimitDiagram (q ≫ prL.{u}.ι) := by
  let d₀ := d ≫ prL.{u}.ι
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
  have hMem₀₂ : SSet.yonedaEquiv e₀₂ ∈ prL.{u}.obj (op ⦋1⦌) := by
    have : e₀₂ = (horn₂₂.ι₀₂ ≫ d) ≫ prL.{u}.ι := (Category.assoc _ _ _).symm
    rw [this, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ d)).property
  have hMem₁₂ : SSet.yonedaEquiv e₁₂ ∈ prL.{u}.obj (op ⦋1⦌) := by
    have : e₁₂ = (horn₂₂.ι₁₂ ≫ d) ≫ prL.{u}.ι := (Category.assoc _ _ _).symm
    rw [this, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ d)).property
  obtain ⟨hX, hYPres, hpC⟩ := (mem_prL_edge_iff _).1 hMem₀₂
  obtain ⟨hB, _, hqC₀⟩ := (mem_prL_edge_iff _).1 hMem₁₂
  have hqC : PreservesSmallColimits.{u, u + 1} q := by
    intro K _ c hc
    have h1 := preservesSmallColimits_of_eqToHom_both rfl (congrArg Subtype.val hY) hqC₀ c hc
    rwa [eqToHom_refl, Category.id_comp] at h1
  obtain ⟨X', i, p', hi, hiCat, hp'⟩ := exists_categoricalFibration_factorization p
  let : X.1.Quasicategory := X.2
  let : X'.1.Quasicategory := X'.2
  let : B.1.Quasicategory := B.2
  let : Y.1.Quasicategory := Y.2
  have hX'Pres : IsPresentableQuasicategory.{u, u + 1} X'.1 :=
    (isPresentableQuasicategory_iff_of_categoricalEquivalences hiCat).1 hX
  have hiC : PreservesSmallColimits.{u, u + 1} i :=
    preservesSmallColimits_of_categoricalEquivalences hiCat
  have hp'C : PreservesSmallColimits.{u, u + 1} p' := by
    obtain ⟨j, hji1, hij⟩ := (categoricalEquivalences_iff_exists_inverse i).1 hiCat
    have hjCat : SSet.categoricalEquivalences j :=
      (categoricalEquivalences_iff_exists_inverse j).2 ⟨i, hij, hji1⟩
    have hjC : PreservesSmallColimits.{u, u + 1} j :=
      preservesSmallColimits_of_categoricalEquivalences hjCat
    have hji : AreHomotopic (j ≫ i) (𝟙 X'.1) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hij
    have hp'Hom : AreHomotopic (j ≫ p) p' := by
      rw [← hi, ← Category.assoc]
      simpa only [Category.id_comp] using hji.comp_right p'
    intro K _ c hc
    exact (preservesSmallColimits_iff_of_areHomotopic hp'Hom).1
      (preservesSmallColimits_comp hjC hpC) c hc
  obtain ⟨qL, hqLι, hqLLim⟩ :=
    largeCatInfinityPullbackCone_factors_prL (X := X') (B := B) (Y := Y)
      hX'Pres hB hYPres p' q hp' hp'C hqC
  let G := cospanCylFunctor (X := X) (X' := X') (B := B) (Y := Y) p p' q i hi
  obtain ⟨hH₀, hH₁⟩ := cospan_extract_cylinder (X := X) (X' := X') (B := B) (Y := Y)
    d₀ p p' q i hi hp' h₀₂ h₁₂
  have hGObj (a : CospanCylPoset.{u + 2}) : IsPresentableQuasicategory.{u, u + 1} (G.obj a).1 := by
    change IsPresentableQuasicategory.{u, u + 1}
      (cospanCylObjIdx (X := X) (X' := X') (B := B) (Y := Y) (cospanCylIdxOf a)).1
    cases cospanCylIdxOf a
    · exact hX
    · exact hX'Pres
    · exact hB
    · exact hB
    · exact hYPres
    · exact hYPres
  have hGMapIdx {ia ib : CospanCylIdx} (h' : cospanCylIdxLE ia ib) :
      PreservesSmallColimits.{u, u + 1} (cospanCylMapIdx (X := X) (X' := X') (B := B) (Y := Y)
        p p' q i h') :=
    match ia, ib, h' with
    | .x0, .x0, _ => preservesSmallColimits_id _
    | .x0, .x1, _ => hiC
    | .x0, .y0, _ => hpC
    | .x0, .y1, _ => hpC
    | .x1, .x1, _ => preservesSmallColimits_id _
    | .x1, .y1, _ => hp'C
    | .b0, .b0, _ => preservesSmallColimits_id _
    | .b0, .b1, _ => preservesSmallColimits_id _
    | .b0, .y0, _ => hqC
    | .b0, .y1, _ => hqC
    | .b1, .b1, _ => preservesSmallColimits_id _
    | .b1, .y1, _ => hqC
    | .y0, .y0, _ => preservesSmallColimits_id _
    | .y0, .y1, _ => preservesSmallColimits_id _
    | .y1, .y1, _ => preservesSmallColimits_id _
  obtain ⟨HL, hHLι⟩ := ordinaryDiagram_factors_prL G hGObj
    (fun g ↦ ⟨cospanCylMapIdx p p' q i (cospanCylIdxLE_of_le (leOfHom g)), rfl,
      hGMapIdx (cospanCylIdxLE_of_le (leOfHom g))⟩)
    horn22CylinderIsoNerve.{u + 2}.hom
  have hHL₀ : SSet.ι₀ ≫ HL = d := by
    apply (cancel_mono prL.{u}.ι).1; rw [Category.assoc, hHLι, hH₀]
  have hHL₁ : SSet.ι₁ ≫ HL = simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) ≫ qL := by
    apply (cancel_mono prL.{u}.ι).1; rw [Category.assoc, hHLι, hH₁, Category.assoc, hqLι]
  have hHLEquiv : IsEquivalenceCylinder HL :=
    isEquivalenceCylinder_cospanCyl_prL (X := X) (X' := X') (B := B) (Y := Y)
      hX hX'Pres hB hYPres p p' q i hi hiCat HL hHLι
  exact exists_preserved_limit_of_equivalenceCylinder prL.{u}.ι qL HL hHLEquiv hHL₀ hHL₁
    hqLLim (by rw [hqLι]; exact isLimitDiagram_largeCatInfinityPullbackCone (X := X') p' q hp')

/-- `prL.{u}` admits pullbacks. -/
theorem admitsPullbacks_prL :
    AdmitsPullbacks (prL.{u} : SSet.{u + 2}) := fun d ↦ by
  obtain ⟨q, hq, hLim, _⟩ := exists_preserved_pullback_prL d
  exact ⟨q, hq, hLim⟩

/-- The inclusion `prL.{u}.ι : prL.{u} ⟶ largeCatInfinity.{u}` preserves pullbacks. -/
theorem preservesPullbacks_prL_ι :
    PreservesPullbacks prL.{u}.ι := fun c hc ↦ by
  obtain ⟨q₁, hBase, h₁, hF₁⟩ := exists_preserved_pullback_prL
    (simplicialLeftConeDiagram.app _ ≫ c)
  exact isLimitDiagram_postcomp_of_exists_preserved_limit prL.{u}.ι hBase h₁ hc hF₁

/-! ### Section 4: HTT Proposition 5.5.3.13 (Small limits in `Pr^L` and preservation by `Pr^L ⊆ Cat̂_∞`) -/

/-- **HTT Proposition 5.5.3.13** (existence of small limits in `Pr^L`).
The ∞-category `prL.{u}` admits all `u`-small limits. -/
theorem admitsSmallLimitsOfSize_prL :
    AdmitsSmallLimitsOfSize.{u, u + 2} (prL.{u} : SSet.{u + 2}) :=
  admitsSmallLimitsOfSize_of_admitsPullbacks_and_products
    admitsPullbacks_prL.{u}
    admitsSmallProducts_prL.{u}

/-- **HTT Proposition 5.5.3.13** (preservation of small limits by `Pr^L ⊆ Cat̂_∞`).
The inclusion functor `prL.{u}.ι : prL.{u} ⟶ largeCatInfinity.{u}` preserves all `u`-small
limits. -/
theorem preservesSmallLimitsOfSize_prL_ι :
    PreservesSmallLimitsOfSize.{u, u + 2} prL.{u}.ι :=
  preservesSmallLimitsOfSize_of_preservesPullbacks_and_products
    admitsPullbacks_prL.{u}
    admitsSmallProducts_prL.{u}
    preservesPullbacks_prL_ι.{u}
    preservesSmallProducts_prL_ι.{u}

private theorem nonempty_isTerminal_of_isFinal {C : SSet.{v}} [C.Quasicategory] {x : C _⦋0⦌}
    (hx : IsFinal C x) : Nonempty (IsTerminal (HomotopyCategory.mk x)) :=
  ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hx)).isTerminal_homotopyCategory

private theorem nonempty_iso_of_isFinal {C : SSet.{v}} [C.Quasicategory] {x y : C _⦋0⦌}
    (hx : IsFinal C x) (hy : IsFinal C y) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  obtain ⟨tx⟩ := nonempty_isTerminal_of_isFinal hx
  obtain ⟨ty⟩ := nonempty_isTerminal_of_isFinal hy
  exact ⟨tx.uniqueUpToIso ty⟩

private theorem simplicialOvercategoryProjection_app_zero {K C : SSet.{v}} (p : K ⟶ C)
    (c : (simplicialOvercategory p) _⦋0⦌) :
    (simplicialOvercategoryProjection p).app (op ⦋0⦌) c =
      SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫
        (simplicialOvercategoryVertexEquiv p c).val) := by
  have h1 := simplicialOvercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm c)
  have h2 := congrArg SSet.yonedaEquiv h1
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
  exact h2.trans (congrArg SSet.yonedaEquiv (by
    change simplicialLeftConePoint.app K ≫
      (simplicialOvercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm c)).val = _
    rfl))

/-- Consequence of HTT Proposition 5.5.3.13: for any `u`-small diagram `d : K ⟶ prL.{u}`, the
apex of any limit cone `c : K◁ ⟶ largeCatInfinity.{u}` over `d ≫ prL.{u}.ι` is a presentable
∞-category. -/
theorem isPresentableQuasicategory_limitApex_of_prL_diagram
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K] (d : K ⟶ prL.{u})
    (c : simplicialLeftCone K ⟶ largeCatInfinity.{u})
    (hcBase : simplicialLeftConeDiagram.app K ≫ c = d ≫ prL.{u}.ι)
    (hcLim : IsLimitDiagram c) :
    IsPresentableQuasicategory.{u, u + 1}
      (catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c))).1 := by
  obtain ⟨qL, hqBase, hqLim⟩ := admitsSmallLimitsOfSize_prL.{u} d
  have hqLimCat : IsLimitDiagram (qL ≫ prL.{u}.ι) :=
    preservesSmallLimitsOfSize_prL_ι.{u} qL hqLim
  have hBaseEq : simplicialLeftConeDiagram.app K ≫ (qL ≫ prL.{u}.ι) =
      simplicialLeftConeDiagram.app K ≫ c := by
    rw [← Category.assoc, hqBase, hcBase]
  have hqBaseCat : simplicialLeftConeDiagram.app K ≫ (qL ≫ prL.{u}.ι) = d ≫ prL.{u}.ι := by
    rw [← Category.assoc, hqBase]
  let c₁ : (simplicialOvercategory (d ≫ prL.{u}.ι)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv _).symm ⟨qL ≫ prL.{u}.ι, hqBaseCat⟩
  let c₂ : (simplicialOvercategory (d ≫ prL.{u}.ι)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv _).symm ⟨c, hcBase⟩
  have hFin₁ : IsFinal (simplicialOvercategory (d ≫ prL.{u}.ι)) c₁ :=
    (isInfinityLimit_iff_isLimitDiagram _ c₁).2 (by rw [Equiv.apply_symm_apply]; exact hqLimCat)
  have hFin₂ : IsFinal (simplicialOvercategory (d ≫ prL.{u}.ι)) c₂ :=
    (isInfinityLimit_iff_isLimitDiagram _ c₂).2 (by rw [Equiv.apply_symm_apply]; exact hcLim)
  obtain ⟨eOver⟩ := nonempty_iso_of_isFinal hFin₁ hFin₂
  let proj : simplicialOvercategory (d ≫ prL.{u}.ι) ⟶ largeCatInfinity.{u} :=
    simplicialOvercategoryProjection (d ≫ prL.{u}.ι)
  have hApexIso : HomotopyCategory.mk
      (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ qL ≫ prL.{u}.ι)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c)) := by
    have h1 : proj.app (op ⦋0⦌) c₁ =
        SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ qL ≫ prL.{u}.ι) := by
      dsimp only [proj, c₁]
      rw [simplicialOvercategoryProjection_app_zero, Equiv.apply_symm_apply]
    have h2 : proj.app (op ⦋0⦌) c₂ =
        SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c) := by
      dsimp only [proj, c₂]
      rw [simplicialOvercategoryProjection_app_zero, Equiv.apply_symm_apply]
    rw [← h1, ← h2]
    exact (SSet.mapHomotopyCategory proj).mapIso eOver
  obtain ⟨edgeApex, hEdgeEq⟩ := exists_edge_of_homotopyCategory_hom hApexIso.hom
  have hSrcPres : IsPresentableQuasicategory.{u, u + 1}
      (catInfinityEdgeSource (SSet.yonedaEquiv.symm edgeApex.edge)).1 := by
    have hSrcEq : catInfinityEdgeSource (SSet.yonedaEquiv.symm edgeApex.edge) =
        catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ qL ≫ prL.{u}.ι)) := by
      change catInfinity.vertexEquiv (SSet.yonedaEquiv (edgeEndpointPoint _ 0)) = _
      rw [edgeEndpointPoint_zero]
      have hδ : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm edgeApex.edge) =
          (largeCatInfinity.{u}).δ (1 : Fin 2) edgeApex.edge := by
        change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ _) = _
        rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; rfl
      rw [hδ, edgeApex.src_eq]; rfl
    rw [hSrcEq]
    apply (mem_prL_obj_zero_iff _).1
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ qL)).property
  have hIsoApex : IsIso (HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm edgeApex.edge)))) :=
    isIso_homMk_of_edge_eq (hEdgeEq ▸ inferInstance) (Equiv.apply_symm_apply _ _).symm
  have hEdgeMem : SSet.yonedaEquiv (SSet.yonedaEquiv.symm edgeApex.edge) ∈
      prL.{u}.obj (op ⦋1⦌) :=
    mem_prL_of_isIso_source (SSet.yonedaEquiv.symm edgeApex.edge) hIsoApex hSrcPres
  rw [Equiv.apply_symm_apply, mem_prL_edge_iff] at hEdgeMem
  have hTgtEq : (largeCatInfinity.{u}).δ (0 : Fin 2) edgeApex.edge =
      SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c) := edgeApex.tgt_eq
  have hRes := hEdgeMem.2.1
  rwa [hTgtEq] at hRes

/-- Literal `Ind_κ` form of `isPresentableQuasicategory_limitApex_of_prL_diagram`: the limit
apex in `Cat̂_∞` of any `u`-small diagram in `Pr^L` is literally accessible (Definition 5.4.2.1)
and admits `u`-small colimits. -/
theorem isIndAccessible_and_admitsSmallColimits_limitApex_of_prL_diagram
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K] (d : K ⟶ prL.{u})
    (c : simplicialLeftCone K ⟶ largeCatInfinity.{u})
    (hcBase : simplicialLeftConeDiagram.app K ≫ c = d ≫ prL.{u}.ι)
    (hcLim : IsLimitDiagram c) :
    IsIndAccessible.{u}
        (catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c))).1 ∧
      AdmitsSmallColimits.{u, u + 1}
        (catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c))).1 := by
  let X := catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c))
  let : X.1.Quasicategory := X.2
  exact isPresentableQuasicategory_iff_isIndAccessible.1
    (isPresentableQuasicategory_limitApex_of_prL_diagram d c hcBase hcLim)

/-! ### Section 5: Unconditional strict tower limits in `largeCatInfinity.{u}` -/

private theorem tower_hasLift_of_rlp {F : ℕᵒᵖ ⥤ SSet.{v}} {c : Cone F} (hc : IsLimit c)
    (W : MorphismProperty SSet.{v})
    (hFib : ∀ n : ℕ, W.rlp (F.map (homOfLE (Nat.le_succ n)).op))
    {A B : SSet.{v}} (i : A ⟶ B) (hi : W i) :
    HasLiftingProperty i (c.π.app (op 0)) := by
  constructor
  intro f g sq
  let step (n : ℕ) (k : B ⟶ F.obj (op n)) (hk : i ≫ k = f ≫ c.π.app (op n)) :
      {k' : B ⟶ F.obj (op (n + 1)) //
        i ≫ k' = f ≫ c.π.app (op (n + 1)) ∧
          k' ≫ F.map (homOfLE (Nat.le_succ n)).op = k} := by
    have : HasLiftingProperty i (F.map (homOfLE (Nat.le_succ n)).op) := hFib n i hi
    have hsq : CommSq (f ≫ c.π.app (op (n + 1))) i (F.map (homOfLE (Nat.le_succ n)).op) k :=
      ⟨by rw [Category.assoc, c.w, hk]⟩
    exact ⟨hsq.lift, hsq.fac_left, hsq.fac_right⟩
  let seq : (n : ℕ) → {k : B ⟶ F.obj (op n) // i ≫ k = f ≫ c.π.app (op n)} :=
    Nat.rec ⟨g, sq.w.symm⟩ fun n prev ↦
      let next := step n prev.1 prev.2
      ⟨next.1, next.2.1⟩
  have hStep (n : ℕ) :
      (seq (n + 1)).1 ≫ F.map (homOfLE (Nat.le_succ n)).op = (seq n).1 :=
    (step n (seq n).1 (seq n).2).2.2
  have hNat : ∀ {m n : ℕ} (h : m ≤ n), (seq n).1 ≫ F.map (homOfLE h).op = (seq m).1 := by
    intro m n h
    induction h with
    | refl =>
      have : (homOfLE (le_refl m)).op = 𝟙 (op m) := rfl
      rw [this, CategoryTheory.Functor.map_id, Category.comp_id]
    | @step k hmk ih =>
      have hComp : (homOfLE (Nat.le_succ_of_le hmk)).op =
          (homOfLE (Nat.le_succ k)).op ≫ (homOfLE hmk).op := rfl
      rw [hComp, CategoryTheory.Functor.map_comp, ← Category.assoc, hStep, ih]
  let coneB : Cone F :=
    { pt := B
      π :=
        { app := fun ⟨n⟩ ↦ (seq n).1
          naturality := fun ⟨a⟩ ⟨b⟩ t ↦ by
            simp only [Functor.const_obj_map]
            exact (hNat (leOfHom t.unop)).symm } }
  refine ⟨⟨{
    l := hc.lift coneB
    fac_left := hc.hom_ext fun ⟨n⟩ ↦ by
      rw [Category.assoc, hc.fac coneB (op n)]
      exact (seq n).2
    fac_right := hc.fac coneB (op 0) }⟩⟩

/-- For any `ℕᵒᵖ`-tower of categorical fibrations, the projection from the strict limit to stage 0
is a categorical fibration. -/
theorem categoricalFibrations_tower_proj_zero {F : ℕᵒᵖ ⥤ SSet.{v}} {c : Cone F} (hc : IsLimit c)
    (hFib : ∀ n : ℕ, categoricalFibrations (F.map (homOfLE (Nat.le_succ n)).op)) :
    categoricalFibrations (c.π.app (op 0)) := by
  intro A B i hi
  exact tower_hasLift_of_rlp hc categoricalAnodyneExtensions hFib i hi

/-- For any `ℕᵒᵖ`-tower of Kan fibrations, the projection from the strict limit to stage 0 is a
Kan fibration. -/
theorem fibration_tower_proj_zero {F : ℕᵒᵖ ⥤ SSet.{v}} {c : Cone F} (hc : IsLimit c)
    (hFib : ∀ n : ℕ, Fibration (F.map (homOfLE (Nat.le_succ n)).op)) :
    Fibration (c.π.app (op 0)) := by
  rw [HomotopicalAlgebra.fibration_iff]
  intro A B i hi
  exact tower_hasLift_of_rlp hc SSet.modelCategoryQuillen.J
    (fun n ↦ (HomotopicalAlgebra.fibration_iff _).1 (hFib n)) i hi

/-- Every `ℕᵒᵖ`-tower of Kan fibrations with Kan complex at stage `0` is injectively fibrant
in the Kan–Quillen model structure (for any universe `v`). -/
theorem isInjectivelyFibrant_kanTower {F : ℕᵒᵖ ⥤ SSet.{v}}
    (h0 : (F.obj (op 0)).KanComplex)
    (hFib : ∀ n : ℕ, Fibration (F.map (homOfLE (Nat.le_succ n)).op)) :
    letI := kanQuillenModelCategory.{v}
    IsInjectivelyFibrant F := by
  let := kanQuillenModelCategory.{v}
  intro A B i hi
  refine ⟨fun {α g} sq ↦ ?_⟩
  have hCof (n : ℕ) : Cofibration (i.app (op n)) :=
    (injectiveCofibrations_iff i).1 hi.1 (op n)
  have hW (n : ℕ) : WeakEquivalence (i.app (op n)) :=
    (diagramWeakEquivalences_iff i).1 hi.2 (op n)
  let step (n : ℕ) (k : B.obj (op n) ⟶ F.obj (op n)) (hk : i.app (op n) ≫ k = α.app (op n)) :
      {k' : B.obj (op (n + 1)) ⟶ F.obj (op (n + 1)) //
        i.app (op (n + 1)) ≫ k' = α.app (op (n + 1)) ∧
          k' ≫ F.map (homOfLE (Nat.le_succ n)).op =
            B.map (homOfLE (Nat.le_succ n)).op ≫ k} := by
    have : Cofibration (i.app (op (n + 1))) := hCof (n + 1)
    have : WeakEquivalence (i.app (op (n + 1))) := hW (n + 1)
    have : Fibration (F.map (homOfLE (Nat.le_succ n)).op) := hFib n
    have hsq : CommSq (α.app (op (n + 1))) (i.app (op (n + 1)))
        (F.map (homOfLE (Nat.le_succ n)).op) (B.map (homOfLE (Nat.le_succ n)).op ≫ k) :=
      ⟨by rw [← Category.assoc, ← i.naturality, Category.assoc, hk, α.naturality]⟩
    exact ⟨hsq.lift, hsq.fac_left, hsq.fac_right⟩
  have hBase : ∃ k0 : B.obj (op 0) ⟶ F.obj (op 0), i.app (op 0) ≫ k0 = α.app (op 0) := by
    have : Cofibration (i.app (op 0)) := hCof 0
    have : WeakEquivalence (i.app (op 0)) := hW 0
    have : IsFibrant (F.obj (op 0)) := h0
    have hsq : CommSq (α.app (op 0)) (i.app (op 0)) (terminal.from (F.obj (op 0)))
        (terminal.from (B.obj (op 0))) := ⟨terminal.hom_ext _ _⟩
    exact ⟨hsq.lift, hsq.fac_left⟩
  let seq : (n : ℕ) → {k : B.obj (op n) ⟶ F.obj (op n) // i.app (op n) ≫ k = α.app (op n)} :=
    Nat.rec ⟨hBase.choose, hBase.choose_spec⟩ fun n prev ↦
      let next := step n prev.1 prev.2
      ⟨next.1, next.2.1⟩
  have hStep (n : ℕ) :
      (seq (n + 1)).1 ≫ F.map (homOfLE (Nat.le_succ n)).op =
        B.map (homOfLE (Nat.le_succ n)).op ≫ (seq n).1 :=
    (step n (seq n).1 (seq n).2).2.2
  have hNat : ∀ {m n : ℕ} (h : m ≤ n),
      (seq n).1 ≫ F.map (homOfLE h).op = B.map (homOfLE h).op ≫ (seq m).1 := by
    intro m n h
    induction h with
    | refl =>
      have : (homOfLE (le_refl m)).op = 𝟙 (op m) := rfl
      rw [this, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.comp_id, Category.id_comp]
    | @step k hmk ih =>
      have hComp : (homOfLE (Nat.le_succ_of_le hmk)).op =
          (homOfLE (Nat.le_succ k)).op ≫ (homOfLE hmk).op := rfl
      rw [hComp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        ← Category.assoc, hStep, Category.assoc, ih, ← Category.assoc]
  refine ⟨⟨{
    l :=
      { app := fun ⟨n⟩ ↦ (seq n).1
        naturality := fun ⟨a⟩ ⟨b⟩ t ↦ (hNat (leOfHom t.unop)).symm }
    fac_left := by
      apply NatTrans.ext; funext ⟨n⟩; exact (seq n).2
    fac_right := (Functor.isTerminalConst ℕᵒᵖ terminalIsTerminal).hom_ext _ _ }⟩⟩

/-- For any `ℕᵒᵖ`-tower `F` of categorical fibrations of quasicategories with strict limit cone
`c`, `equivalenceCore` carries `c` to a limit cone of Kan complexes in `SSet`. -/
private def isLimit_equivalenceCore_tower {F : ℕᵒᵖ ⥤ SSet.{v}} {c : Cone F} (hc : IsLimit c)
    (hQ : ∀ n : ℕ, (F.obj (op n)).Quasicategory)
    (hFib : ∀ n : ℕ, categoricalFibrations (F.map (homOfLE (Nat.le_succ n)).op)) :
    letI : c.pt.Quasicategory :=
      letI : (F.obj (op 0)).Quasicategory := hQ 0
      letI : InnerFibration (c.π.app (op 0)) :=
        ((quasicategoryIsofibrations_iff _).1
          ((categoricalFibrations_iff_quasicategoryIsofibrations _).1
            (categoricalFibrations_tower_proj_zero hc hFib))).1
      quasicategory_of_innerFibration (c.π.app (op 0))
    IsLimit ((equivalenceCoreFunctor.{v}).mapCone c) := by
  let : (F.obj (op 0)).Quasicategory := hQ 0
  let : InnerFibration (c.π.app (op 0)) :=
    ((quasicategoryIsofibrations_iff _).1
      ((categoricalFibrations_iff_quasicategoryIsofibrations _).1
        (categoricalFibrations_tower_proj_zero hc hFib))).1
  let : c.pt.Quasicategory := quasicategory_of_innerFibration (c.π.app (op 0))
  let F_Q : ℕᵒᵖ ⥤ QCat.{v} :=
    ObjectProperty.lift SSet.Quasicategory F (fun ⟨n⟩ ↦ hQ n)
  let c_Q : Cone F_Q :=
    { pt := ⟨c.pt, inferInstance⟩
      π :=
        { app := fun n ↦ ObjectProperty.homMk (c.π.app n)
          naturality := fun _ _ f ↦
            ObjectProperty.hom_ext _ ((Category.id_comp _).trans (c.w f).symm) } }
  have hc_Q : IsLimit c_Q :=
    isLimitOfReflects (ObjectProperty.ι SSet.Quasicategory)
      (IsLimit.ofIsoLimit hc (Cone.ext (Iso.refl _) (fun _ ↦ by simp [c_Q])))
  letI : PreservesLimitsOfSize.{0, 0} equivalenceCoreRightAdjoint.{v} :=
    kanInclusionEquivalenceCoreAdjunction.rightAdjoint_preservesLimits
  have hc_K : IsLimit (equivalenceCoreRightAdjoint.mapCone c_Q) :=
    isLimitOfPreserves equivalenceCoreRightAdjoint hc_Q
  let G : ℕᵒᵖ ⥤ SSet.{v} := F ⋙ equivalenceCoreFunctor.{v}
  have hGFib : ∀ n : ℕ, Fibration (G.map (homOfLE (Nat.le_succ n)).op) := fun n ↦ by
    let : (F.obj (op (n + 1))).Quasicategory := hQ (n + 1)
    let : (F.obj (op n)).Quasicategory := hQ n
    exact fibration_equivalenceCoreMap_of_quasicategoryIsofibrations _
      ((categoricalFibrations_iff_quasicategoryIsofibrations _).1 (hFib n))
  have hG0 : (G.obj (op 0)).KanComplex := equivalenceCore_kanComplex (F.obj (op 0))
  have hLimKan : (limit G).KanComplex := by
    have hF0 : Fibration (limit.π G (op 0)) := fibration_tower_proj_zero (limit.isLimit G) hGFib
    exact HomotopicalAlgebra.isFibrant_of_fibration (limit.π G (op 0))
  let limK : Cone (F_Q ⋙ equivalenceCoreRightAdjoint) :=
    { pt := ⟨limit G, hLimKan⟩
      π :=
        { app := fun n ↦ ObjectProperty.homMk (limit.π G n)
          naturality := fun _ _ f ↦
            ObjectProperty.hom_ext _ ((Category.id_comp _).trans (limit.w G f).symm) } }
  have hLimK : IsLimit limK :=
    isLimitOfReflects (ObjectProperty.ι SSet.KanComplex)
      (IsLimit.ofIsoLimit (limit.isLimit G) (Cone.ext (Iso.refl _) (fun _ ↦ by simp [limK])))
  let eK := hc_K.conePointUniqueUpToIso hLimK
  exact IsLimit.ofIsoLimit (limit.isLimit G)
    (Cone.ext ((ObjectProperty.ι SSet.KanComplex).mapIso eK.symm) (fun n ↦ by
      have h := congrArg (ObjectProperty.ι SSet.KanComplex).map
        (hc_K.conePointUniqueUpToIso_inv_comp hLimK n)
      exact h.symm))

private theorem forgetEnrichment_homPointEquiv_id (C : SmallQuasicategory.{u + 1}) :
    (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv C C (𝟙 C.1)) =
      (𝟙 (show ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} from C)) := by
  apply (eHomEquiv SSet.{u + 2}).injective
  rw [Equiv.apply_symm_apply, catInfinity.homPointEquiv_id]
  rfl

private theorem forgetEnrichment_homPointEquiv_comp {C D E : SmallQuasicategory.{u + 1}}
    (f : C.1 ⟶ D.1) (g : D.1 ⟶ E.1) :
    (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv C E (f ≫ g)) =
      ((eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv C D f) :
          (show ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} from C) ⟶ D) ≫
      ((eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv D E g) :
          (show ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} from D) ⟶ E) := by
  apply (eHomEquiv SSet.{u + 2}).injective
  rw [Equiv.apply_symm_apply, catInfinity.homPointEquiv_comp]
  rfl

/-- Universe-lifted `ℕᵒᵖ` index category in `Type (u + 2)`. -/
abbrev LiftedNatOp : Type (u + 2) := (ULift.{u + 2} ℕ)ᵒᵖ

/-- Strict equivalence `(ULift.{u + 2} ℕ)ᵒᵖ ≌ ℕᵒᵖ`. -/
def liftedNatOpEquiv : LiftedNatOp.{u} ≌ ℕᵒᵖ where
  functor :=
    { obj := fun x ↦ op x.unop.down
      map := fun {x y} f ↦
        (homOfLE (X := ℕ) (show y.unop.down ≤ x.unop.down from
          ULift.up_le.1 (leOfHom f.unop))).op }
  inverse :=
    { obj := fun x ↦ op (ULift.up x.unop)
      map := fun {x y} f ↦
        (homOfLE (X := ULift.{u + 2} ℕ) (show ULift.up y.unop ≤ ULift.up x.unop from
          ULift.up_le.2 (leOfHom f.unop))).op }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The ordinary functor on `OrdinaryLeftCone LiftedNatOp.{u}` into
`ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}` built from a tower `F` and cone `c`
whose apex and stages are quasicategories. -/
def largeCatInfinityTowerFunctor {F : ℕᵒᵖ ⥤ SSet.{u + 1}} (c : Cone F)
    (hQ : ∀ n : ℕ, (F.obj (op n)).Quasicategory) (hPt : c.pt.Quasicategory) :
    OrdinaryLeftCone LiftedNatOp.{u} ⥤
      ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} :=
  let apexF : ULift.{u + 2} (Fin 1) ⥤
      ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} :=
    (Functor.const (ULift.{u + 2} (Fin 1))).obj
      (show ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} from ⟨c.pt, hPt⟩)
  let baseF : LiftedNatOp.{u} ⥤
      ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} :=
    { obj := fun x ↦ ⟨F.obj (op x.unop.down), hQ x.unop.down⟩
      map := fun {a b} f ↦
        (eHomEquiv SSet.{u + 2}).symm
          (catInfinity.homPointEquiv
            ⟨F.obj (op a.unop.down), hQ a.unop.down⟩
            ⟨F.obj (op b.unop.down), hQ b.unop.down⟩
            (F.map (homOfLE (X := ℕ) (show b.unop.down ≤ a.unop.down from
              ULift.up_le.1 (leOfHom f.unop))).op))
      map_id := fun a ↦ by
        have hid : (homOfLE (X := ℕ) (show a.unop.down ≤ a.unop.down from
            ULift.up_le.1 (leOfHom (𝟙 a).unop))).op = 𝟙 (op a.unop.down) := rfl
        rw [hid, F.map_id]
        exact forgetEnrichment_homPointEquiv_id ⟨F.obj (op a.unop.down), hQ a.unop.down⟩
      map_comp := fun {a b d} f g ↦ by
        have hcomp : (homOfLE (X := ℕ) (show d.unop.down ≤ a.unop.down from
            ULift.up_le.1 (leOfHom (f ≫ g).unop))).op =
            (homOfLE (X := ℕ) (show b.unop.down ≤ a.unop.down from
              ULift.up_le.1 (leOfHom f.unop))).op ≫
            (homOfLE (X := ℕ) (show d.unop.down ≤ b.unop.down from
              ULift.up_le.1 (leOfHom g.unop))).op := rfl
        rw [hcomp, F.map_comp]
        exact forgetEnrichment_homPointEquiv_comp
          (C := ⟨F.obj (op a.unop.down), hQ a.unop.down⟩)
          (D := ⟨F.obj (op b.unop.down), hQ b.unop.down⟩)
          (E := ⟨F.obj (op d.unop.down), hQ d.unop.down⟩)
          (F.map (homOfLE (X := ℕ) (show b.unop.down ≤ a.unop.down from
            ULift.up_le.1 (leOfHom f.unop))).op)
          (F.map (homOfLE (X := ℕ) (show d.unop.down ≤ b.unop.down from
            ULift.up_le.1 (leOfHom g.unop))).op) }
  let across : CategoryTheory.Prod.fst (ULift.{u + 2} (Fin 1)) LiftedNatOp.{u} ⋙ apexF ⟶
      CategoryTheory.Prod.snd (ULift.{u + 2} (Fin 1)) LiftedNatOp.{u} ⋙ baseF :=
    { app := fun p ↦
        (eHomEquiv SSet.{u + 2}).symm
          (catInfinity.homPointEquiv
            ⟨c.pt, hPt⟩ ⟨F.obj (op p.2.unop.down), hQ p.2.unop.down⟩
            (c.π.app (op p.2.unop.down)))
      naturality := by
        rintro ⟨x, a⟩ ⟨y, b⟩ ⟨_, g⟩
        dsimp only [apexF, baseF, CategoryTheory.Prod.fst, CategoryTheory.Prod.snd,
          Functor.comp_map, Functor.const_obj_map]
        let g' : op a.unop.down ⟶ op b.unop.down :=
          (homOfLE (X := ℕ) (show b.unop.down ≤ a.unop.down from
            ULift.up_le.1 (leOfHom g.unop))).op
        have hnat : c.π.app (op a.unop.down) ≫ F.map g' = c.π.app (op b.unop.down) := c.w g'
        refine (Category.id_comp _).trans ?_
        have hcomp := forgetEnrichment_homPointEquiv_comp
          (C := ⟨c.pt, hPt⟩) (D := ⟨F.obj (op a.unop.down), hQ a.unop.down⟩)
          (E := ⟨F.obj (op b.unop.down), hQ b.unop.down⟩)
          (c.π.app (op a.unop.down)) (F.map g')
        rw [← hnat]
        exact hcomp }
  Join.mkFunctor apexF baseF across

/-- The cone in `largeCatInfinity.{u}` induced by a tower `F` and cone `c`. -/
def largeCatInfinityTowerCone {F : ℕᵒᵖ ⥤ SSet.{u + 1}} (c : Cone F)
    (hQ : ∀ n : ℕ, (F.obj (op n)).Quasicategory) (hPt : c.pt.Quasicategory) :
    simplicialLeftCone (nerve LiftedNatOp.{u}) ⟶ largeCatInfinity.{u} :=
  nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u}) ≫
    nerveMap (largeCatInfinityTowerFunctor c hQ hPt) ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})

private theorem isInjectivelyFibrant_liftedNatOp_of_kanTower
    (HBase : LiftedNatOp.{u} ⥤ SSet.{u + 2})
    (h0 : (HBase.obj (op (ULift.up 0))).KanComplex)
    (hFib : ∀ n : ℕ,
      letI := kanQuillenModelCategory.{u + 2}
      Fibration ((liftedNatOpEquiv.{u}.inverse ⋙ HBase).map (homOfLE (Nat.le_succ n)).op)) :
    letI := kanQuillenModelCategory.{u + 2}
    IsInjectivelyFibrant HBase := by
  let := kanQuillenModelCategory.{u + 2}
  have hInjNat : IsInjectivelyFibrant (liftedNatOpEquiv.{u}.inverse ⋙ HBase) :=
    isInjectivelyFibrant_kanTower h0 hFib
  intro A B i hi
  refine ⟨fun {α g} sq ↦ ?_⟩
  have hi' : (injectiveCofibrations ℕᵒᵖ SSet.{u + 2} ⊓ diagramWeakEquivalences ℕᵒᵖ SSet.{u + 2})
      (Functor.whiskerLeft liftedNatOpEquiv.inverse i) :=
    ⟨(injectiveCofibrations_iff _).2 (fun n ↦ (injectiveCofibrations_iff i).1 hi.1 _),
     (diagramWeakEquivalences_iff _).2 (fun n ↦ (diagramWeakEquivalences_iff i).1 hi.2 _)⟩
  have : HasLiftingProperty (Functor.whiskerLeft liftedNatOpEquiv.inverse i)
      ((Functor.isTerminalConst ℕᵒᵖ terminalIsTerminal).from (liftedNatOpEquiv.inverse ⋙ HBase)) :=
    hInjNat _ hi'
  have hsq' : CommSq (Functor.whiskerLeft liftedNatOpEquiv.inverse α)
      (Functor.whiskerLeft liftedNatOpEquiv.inverse i)
      ((Functor.isTerminalConst ℕᵒᵖ terminalIsTerminal).from _)
      ((Functor.isTerminalConst ℕᵒᵖ terminalIsTerminal).from _) :=
    ⟨(Functor.isTerminalConst ℕᵒᵖ terminalIsTerminal).hom_ext _ _⟩
  refine ⟨⟨{
    l :=
      { app := fun ⟨⟨n⟩⟩ ↦ hsq'.lift.app (op n)
        naturality := fun ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ f ↦ hsq'.lift.naturality
          (homOfLE (X := ℕ) (show b ≤ a from ULift.up_le.1 (leOfHom f.unop))).op }
    fac_left := by
      apply NatTrans.ext; funext ⟨⟨n⟩⟩; exact congrArg (fun τ ↦ τ.app (op n)) hsq'.fac_left
    fac_right := (Functor.isTerminalConst LiftedNatOp.{u} terminalIsTerminal).hom_ext _ _ }⟩⟩

private def leftConeOfFunctor {C : Type v} [SmallCategory C]
    (H : OrdinaryLeftCone C ⥤ SSet.{v}) : Cone (OrdinaryLeftCone.incl C ⋙ H) where
  pt := H.obj (OrdinaryLeftCone.apex C)
  π :=
    { app := fun x ↦ H.map (Join.edge (ULift.up 0) x)
      naturality := fun a _b g ↦
        (Category.id_comp _).trans
          (H.map_comp (Join.edge (ULift.up 0) a) ((OrdinaryLeftCone.incl C).map g)) }

private def towerEnrichedHomFunctor {F : ℕᵒᵖ ⥤ SSet.{u + 1}}
    (hQ : ∀ n : ℕ, (F.obj (op n)).Quasicategory) (Z : SmallQuasicategory.{u + 1}) :
    ℕᵒᵖ ⥤ SSet.{u + 2} where
  obj n := Z ⟶[SSet.{u + 2}] ⟨F.obj n, hQ n.unop⟩
  map {a b} f :=
    eHomWhiskerLeft SSet.{u + 2}
      (show ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} from Z)
      ((eHomEquiv SSet.{u + 2}).symm
        (catInfinity.homPointEquiv ⟨F.obj a, hQ a.unop⟩ ⟨F.obj b, hQ b.unop⟩ (F.map f)))
  map_id a := by
    rw [F.map_id, forgetEnrichment_homPointEquiv_id ⟨F.obj a, hQ a.unop⟩]
    exact eHomWhiskerLeft_id SSet.{u + 2} _ _
  map_comp {a _b d} f g := by
    rw [F.map_comp, forgetEnrichment_homPointEquiv_comp
      (C := ⟨F.obj a, hQ a.unop⟩) (D := ⟨F.obj _b, hQ _b.unop⟩) (E := ⟨F.obj d, hQ d.unop⟩)]
    exact eHomWhiskerLeft_comp SSet.{u + 2} _ _ _

private theorem tower_eHomWhiskerLeft_homInclusion {C D E : SmallQuasicategory.{v}}
    (f : D.1 ⟶ E.1) :
    eHomWhiskerLeft SSet.{v + 1}
        (show ForgetEnrichment SSet.{v + 1} catInfinitySimplicial.{v} from C)
        ((eHomEquiv SSet.{v + 1}).symm (catInfinity.homPointEquiv D E f)) ≫
      catInfinity.homInclusion C E =
      catInfinity.homInclusion C D ≫
        (ihom (catInfinity.lift C)).map ((SSet.uliftFunctor.{v + 1, v}).map f) := by
  change ((ρ_ _).inv ≫ (_ ◁ catInfinity.homPointEquiv D E f) ≫ eComp SSet.{v + 1} C D E) ≫
      catInfinity.homInclusion C E = _
  rw [Category.assoc, Category.assoc, catInfinity.eComp_homInclusion,
    ← Category.assoc (_ ◁ _), ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.id_comp, catInfinity.homPointEquiv_homInclusion]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_left,
    MonoidalClosed.comp_eq, uncurry_curry, compTranspose_eq]
  have hRHS : uncurry ((ihom (catInfinity.lift C)).map ((SSet.uliftFunctor.{v + 1, v}).map f)) =
      (ihom.ev (catInfinity.lift C)).app (catInfinity.lift D) ≫
        (SSet.uliftFunctor.{v + 1, v}).map f := by
    rw [uncurry_eq]
    exact (ihom.ev (catInfinity.lift C)).naturality ((SSet.uliftFunctor.{v + 1, v}).map f)
  rw [hRHS, tensorHom_def, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  dsimp only [Functor.id_obj]
  rw [← uncurry_eq, curry', uncurry_curry]
  rw [associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, ← Category.assoc (catInfinity.lift C ◁ _),
    ← MonoidalCategory.rightUnitor_tensor_inv,
    rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
  exact Category.assoc _ _ _

private theorem tower_simplicialULiftExpComparison_naturality_right {A B C : SSet.{v}} (f : B ⟶ C) :
    (SSet.uliftFunctor.{v + 1, v}).map ((ihom A).map f) ≫
        simplicialULiftExpComparison.{v, v + 1} A C =
      simplicialULiftExpComparison.{v, v + 1} A B ≫
        (ihom ((SSet.uliftFunctor.{v + 1, v}).obj A)).map ((SSet.uliftFunctor.{v + 1, v}).map f) := by
  apply uncurry_injective
  rw [uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry,
    uncurry_natural_left, uncurry_eq]
  have hEv : ((SSet.uliftFunctor.{v + 1, v}).obj A) ◁
      (ihom ((SSet.uliftFunctor.{v + 1, v}).obj A)).map ((SSet.uliftFunctor.{v + 1, v}).map f) ≫
      (ihom.ev ((SSet.uliftFunctor.{v + 1, v}).obj A)).app ((SSet.uliftFunctor.{v + 1, v}).obj C) =
      (ihom.ev ((SSet.uliftFunctor.{v + 1, v}).obj A)).app ((SSet.uliftFunctor.{v + 1, v}).obj B) ≫
      (SSet.uliftFunctor.{v + 1, v}).map f :=
    (ihom.ev ((SSet.uliftFunctor.{v + 1, v}).obj A)).naturality ((SSet.uliftFunctor.{v + 1, v}).map f)
  rw [hEv]
  conv_rhs =>
    rw [← Category.assoc, ← uncurry_eq, simplicialULiftExpComparison, uncurry_curry]
  rw [← Category.assoc, Functor.LaxMonoidal.μ_natural_right, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun x ↦ _ ≫ (SSet.uliftFunctor.{v + 1, v}).map x) ((ihom.ev A).naturality f)

private theorem tower_homIsoULiftEquivalenceCore_naturality {Z C D : SmallQuasicategory.{v}}
    (f : C.1 ⟶ D.1) :
    eHomWhiskerLeft SSet.{v + 1}
        (show ForgetEnrichment SSet.{v + 1} catInfinitySimplicial.{v} from Z)
        ((eHomEquiv SSet.{v + 1}).symm (catInfinity.homPointEquiv C D f)) ≫
      (catInfinity.homIsoULiftEquivalenceCore Z D).hom =
      (catInfinity.homIsoULiftEquivalenceCore Z C).hom ≫
        (SSet.uliftFunctor.{v + 1, v}).map (equivalenceCoreMap ((ihom Z.1).map f)) := by
  let : IsIso (simplicialULiftExpComparison.{v, v + 1} Z.1 D.1) :=
    isIso_simplicialULiftExpComparison.{v, v + 1} Z.1 D.1
  let m := (SSet.uliftFunctor.{v + 1, v}).map (equivalenceCore ((ihom Z.1).obj D.1)).ι ≫
      simplicialULiftExpComparison.{v, v + 1} Z.1 D.1
  have hm : Mono m := mono_comp _ _
  apply (cancel_mono m).1
  dsimp only [m]
  rw [Category.assoc, catInfinity.homIsoULiftEquivalenceCore_hom_comp,
    tower_eHomWhiskerLeft_homInclusion, Category.assoc,
    ← Category.assoc ((SSet.uliftFunctor.{v + 1, v}).map (equivalenceCoreMap _)),
    ← Functor.map_comp, equivalenceCoreMap_ι, Functor.map_comp, Category.assoc,
    tower_simplicialULiftExpComparison_naturality_right, ← Category.assoc, ← Category.assoc]
  rw [Category.assoc (catInfinity.homIsoULiftEquivalenceCore Z C).hom,
    catInfinity.homIsoULiftEquivalenceCore_hom_comp]

private theorem tower_homIsoULiftEquivalenceCore_inv_naturality {Z C D : SmallQuasicategory.{v}}
    (f : C.1 ⟶ D.1) :
    (SSet.uliftFunctor.{v + 1, v}).map (equivalenceCoreMap ((ihom Z.1).map f)) ≫
        (catInfinity.homIsoULiftEquivalenceCore Z D).inv =
      (catInfinity.homIsoULiftEquivalenceCore Z C).inv ≫
        eHomWhiskerLeft SSet.{v + 1}
          (show ForgetEnrichment SSet.{v + 1} catInfinitySimplicial.{v} from Z)
          ((eHomEquiv SSet.{v + 1}).symm (catInfinity.homPointEquiv C D f)) := by
  calc _ = (catInfinity.homIsoULiftEquivalenceCore Z C).inv ≫
            (catInfinity.homIsoULiftEquivalenceCore Z C).hom ≫
            (SSet.uliftFunctor.{v + 1, v}).map (equivalenceCoreMap ((ihom Z.1).map f)) ≫
            (catInfinity.homIsoULiftEquivalenceCore Z D).inv := by
          rw [Iso.inv_hom_id_assoc]
       _ = (catInfinity.homIsoULiftEquivalenceCore Z C).inv ≫
            eHomWhiskerLeft SSet.{v + 1}
              (show ForgetEnrichment SSet.{v + 1} catInfinitySimplicial.{v} from Z)
              ((eHomEquiv SSet.{v + 1}).symm (catInfinity.homPointEquiv C D f)) ≫
            (catInfinity.homIsoULiftEquivalenceCore Z D).hom ≫
            (catInfinity.homIsoULiftEquivalenceCore Z D).inv := by
          rw [← Category.assoc ((catInfinity.homIsoULiftEquivalenceCore Z C).hom),
            ← tower_homIsoULiftEquivalenceCore_naturality (Z := Z) f, Category.assoc]
       _ = _ := by rw [Iso.hom_inv_id, Category.comp_id]

private def towerEnrichedHomIso {F : ℕᵒᵖ ⥤ SSet.{u + 1}}
    (hQ : ∀ n : ℕ, (F.obj (op n)).Quasicategory) (Z : SmallQuasicategory.{u + 1}) :
    ((F ⋙ ihom Z.1) ⋙ equivalenceCoreFunctor.{u + 1} ⋙ SSet.uliftFunctor.{u + 2, u + 1}) ≅
      towerEnrichedHomFunctor hQ Z :=
  NatIso.ofComponents
    (fun n ↦ (catInfinity.homIsoULiftEquivalenceCore Z ⟨F.obj n, hQ n.unop⟩).symm)
    (fun {a b} f ↦
      tower_homIsoULiftEquivalenceCore_inv_naturality (Z := Z)
        (C := ⟨F.obj a, hQ a.unop⟩) (D := ⟨F.obj b, hQ b.unop⟩) (F.map f))

private theorem nonempty_isLimit_enrichedHom_tower {F : ℕᵒᵖ ⥤ SSet.{u + 1}} {c : Cone F}
    (hc : IsLimit c) (hQ : ∀ n : ℕ, (F.obj (op n)).Quasicategory)
    (hFib : ∀ n : ℕ, categoricalFibrations (F.map (homOfLE (Nat.le_succ n)).op))
    (hPt : c.pt.Quasicategory)
    (Z : SmallQuasicategory.{u + 1}) :
    Nonempty (IsLimit (leftConeOfFunctor
      (enrichedDiagramHomFunctor catInfinitySimplicial.{u + 1}
        (largeCatInfinityTowerFunctor c hQ hPt) Z))) := by
  let G := largeCatInfinityTowerFunctor c hQ hPt
  let H := enrichedDiagramHomFunctor catInfinitySimplicial.{u + 1} G Z
  let HBase : LiftedNatOp.{u} ⥤ SSet.{u + 2} := OrdinaryLeftCone.incl LiftedNatOp.{u} ⋙ H
  let cH : Cone HBase := leftConeOfFunctor H
  let F_Z : ℕᵒᵖ ⥤ SSet.{u + 1} := F ⋙ ihom Z.1
  let c_Z : Cone F_Z := (ihom Z.1).mapCone c
  have hc_Z : IsLimit c_Z := isLimitOfPreserves (ihom Z.1) hc
  have hQZ : ∀ n : ℕ, (F_Z.obj (op n)).Quasicategory := fun n ↦ by
    let : (F.obj (op n)).Quasicategory := hQ n
    exact functorSimplicialSet_quasicategory Z.1 (F.obj (op n))
  have hFibZ : ∀ n : ℕ, categoricalFibrations (F_Z.map (homOfLE (Nat.le_succ n)).op) := fun n ↦ by
    let : (F.obj (op (n + 1))).Quasicategory := hQ (n + 1)
    let : (F.obj (op n)).Quasicategory := hQ n
    exact categoricalFibrations_of_quasicategoryIsofibrations
      (isofibration_ihomMap ((categoricalFibrations_iff_quasicategoryIsofibrations _).1 (hFib n))
        Z.1)
  have hcCore : IsLimit ((equivalenceCoreFunctor.{u + 1}).mapCone c_Z) :=
    isLimit_equivalenceCore_tower hc_Z hQZ hFibZ
  have hcUL : IsLimit ((SSet.uliftFunctor.{u + 2, u + 1}).mapCone
      ((equivalenceCoreFunctor.{u + 1}).mapCone c_Z)) :=
    isLimitOfPreserves SSet.uliftFunctor.{u + 2, u + 1} hcCore
  let cH_nat : Cone (towerEnrichedHomFunctor hQ Z) :=
    { pt := Z ⟶[SSet.{u + 2}] ⟨c.pt, hPt⟩
      π :=
        { app := fun n ↦
            eHomWhiskerLeft SSet.{u + 2}
              (show ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} from Z)
              ((eHomEquiv SSet.{u + 2}).symm
                (catInfinity.homPointEquiv ⟨c.pt, hPt⟩ ⟨F.obj n, hQ n.unop⟩ (c.π.app n)))
          naturality := fun a b f ↦ by
            refine (Category.id_comp _).trans ?_
            have hnat : c.π.app a ≫ F.map f = c.π.app b := c.w f
            change eHomWhiskerLeft SSet.{u + 2}
                (show ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} from Z)
                ((eHomEquiv SSet.{u + 2}).symm
                  (catInfinity.homPointEquiv ⟨c.pt, hPt⟩ ⟨F.obj b, hQ b.unop⟩ (c.π.app b))) =
              eHomWhiskerLeft SSet.{u + 2}
                (show ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} from Z)
                ((eHomEquiv SSet.{u + 2}).symm
                  (catInfinity.homPointEquiv ⟨c.pt, hPt⟩ ⟨F.obj a, hQ a.unop⟩ (c.π.app a))) ≫
                eHomWhiskerLeft SSet.{u + 2}
                  (show ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} from Z)
                  ((eHomEquiv SSet.{u + 2}).symm
                    (catInfinity.homPointEquiv ⟨F.obj a, hQ a.unop⟩ ⟨F.obj b, hQ b.unop⟩ (F.map f)))
            rw [← hnat, forgetEnrichment_homPointEquiv_comp
              (C := ⟨c.pt, hPt⟩) (D := ⟨F.obj a, hQ a.unop⟩) (E := ⟨F.obj b, hQ b.unop⟩)]
            exact eHomWhiskerLeft_comp SSet.{u + 2} _ _ _ } }
  have hcH_nat : IsLimit cH_nat :=
    IsLimit.ofIsoLimit
      ((IsLimit.postcomposeHomEquiv (towerEnrichedHomIso hQ Z) _).symm hcUL)
      (Cone.ext (catInfinity.homIsoULiftEquivalenceCore Z ⟨c.pt, hPt⟩).symm fun n ↦
        tower_homIsoULiftEquivalenceCore_inv_naturality (Z := Z)
          (C := ⟨c.pt, hPt⟩) (D := ⟨F.obj n, hQ n.unop⟩) (c.π.app n))
  let isoWhisk : towerEnrichedHomFunctor hQ Z ≅ liftedNatOpEquiv.inverse ⋙ HBase :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun _ ↦ by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl)
  have hcH_whisk : IsLimit (cH.whisker liftedNatOpEquiv.symm.functor) :=
    IsLimit.ofIsoLimit ((IsLimit.postcomposeHomEquiv isoWhisk cH_nat).symm hcH_nat)
      (Cone.ext (Iso.refl _) fun _ ↦ by
        simp only [Cone.postcompose_obj_π, NatTrans.comp_app, isoWhisk, NatIso.ofComponents_hom_app,
          Iso.refl_hom, Category.comp_id, Category.id_comp]
        rfl)
  exact ⟨IsLimit.ofWhiskerEquivalence liftedNatOpEquiv.symm hcH_whisk⟩

/-- **Strict tower limits in `largeCatInfinity.{u}`.** For any `ℕᵒᵖ`-tower `F : ℕᵒᵖ ⥤ SSet.{u + 1}`
of categorical fibrations between quasicategories and any strict limit cone `c : Cone F`, the
induced cone `largeCatInfinityTowerCone c` is a limit diagram in `largeCatInfinity.{u}`. -/
theorem isLimitDiagram_largeCatInfinityTowerCone {F : ℕᵒᵖ ⥤ SSet.{u + 1}} {c : Cone F}
    (hc : IsLimit c) (hQ : ∀ n : ℕ, (F.obj (op n)).Quasicategory)
    (hFib : ∀ n : ℕ, categoricalFibrations (F.map (homOfLE (Nat.le_succ n)).op))
    (hPt : c.pt.Quasicategory) :
    IsLimitDiagram (largeCatInfinityTowerCone c hQ hPt) := by
  let G := largeCatInfinityTowerFunctor c hQ hPt
  apply isLimitDiagram_strictCoherentCone_of_strictKanCone (B := catInfinitySimplicial.{u + 1})
    catInfinity.kanComplex_hom G (nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u}))
  intro Z
  let H := enrichedDiagramHomFunctor catInfinitySimplicial.{u + 1} G Z
  have hH : ∀ a, (H.obj a).KanComplex := fun a ↦ catInfinity.kanComplex_hom Z (G.obj a)
  let HBase : LiftedNatOp.{u} ⥤ SSet.{u + 2} := OrdinaryLeftCone.incl LiftedNatOp.{u} ⋙ H
  let cH : Cone HBase := leftConeOfFunctor H
  have hHExt : H = coneExtendToLeftCone cH := by
    refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun a b f ↦ ?_)
    · rcases a with (⟨a⟩ | a)
      · have ha : a = 0 := Subsingleton.elim a 0; subst ha; rfl
      · rfl
    · rcases a with (⟨a⟩ | a) <;> rcases b with (⟨b⟩ | b)
      · have ha : a = 0 := Subsingleton.elim a 0
        have hb : b = 0 := Subsingleton.elim b 0
        subst ha hb
        rcases f with ⟨f⟩
        have hf : f = 𝟙 (ULift.up (0 : Fin 1)) := Subsingleton.elim _ _
        subst hf
        change H.map (𝟙 (Join.left (ULift.up 0))) =
          eqToHom rfl ≫ (coneExtendToLeftCone cH).map (𝟙 (Join.left (ULift.up 0))) ≫ eqToHom rfl
        rw [H.map_id, (coneExtendToLeftCone cH).map_id, eqToHom_refl, Category.id_comp,
          Category.comp_id]
        rfl
      · have ha : a = 0 := Subsingleton.elim a 0
        subst ha
        have hf : f = Join.edge (ULift.up 0) b := Subsingleton.elim _ _
        subst hf
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
      · exact f.elim
      · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
  have hBaseKan : ∀ x, (HBase.obj x).KanComplex := fun x ↦ hH (Join.right x)
  have hPtKan : cH.pt.KanComplex := hH (OrdinaryLeftCone.apex LiftedNatOp.{u})
  -- Show `cH` is a limit cone of an injectively fibrant tower of Kan complexes!
  obtain ⟨hcH_lim⟩ := nonempty_isLimit_enrichedHom_tower hc hQ hFib hPt Z
  -- Show `HBase` is injectively fibrant (via `liftedNatOpEquiv` from `isInjectivelyFibrant_kanTower`).
  have hInjBase : letI := kanQuillenModelCategory.{u + 2}
      IsInjectivelyFibrant HBase :=
    isInjectivelyFibrant_liftedNatOp_of_kanTower HBase (hBaseKan (op (ULift.up 0))) fun n ↦
      fibration_enrichedHom_pullback
        (X := ⟨F.obj (op (n + 1)), hQ (n + 1)⟩) (Y := ⟨F.obj (op n), hQ n⟩)
        (F.map (homOfLE (Nat.le_succ n)).op) (hFib n) Z
  have hHomLim : letI := kanQuillenModelCategory.{u + 2}
      IsHomotopyLimit cH := by
    let := kanQuillenModelCategory.{u + 2}
    let R : InjectiveFibrantReplacement HBase :=
      { diagram := HBase
        hom := 𝟙 HBase
        weakEquivalence := (diagramWeakEquivalences_iff _).2 fun _ ↦ inferInstance
        fibrant := hInjBase }
    refine (isHomotopyLimit_kanQuillen_iff cH R hcH_lim).2 ?_
    have : hcH_lim.lift ((Cone.postcompose R.hom).obj cH) = 𝟙 cH.pt :=
      hcH_lim.hom_ext fun x ↦ by simp [R]; rfl
    rw [this]
    exact simplicialGeometricWeakEquivalences.id_mem _
  have hNerve := (isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit cH hBaseKan hPtKan).2 hHomLim
  -- `strictKanCone` over `H` equals `strictKanConeNerve cH` via `hHExt`.
  have hConeEq : strictKanCone (nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u})) H hH =
      strictKanConeNerve cH hBaseKan hPtKan := by
    rw [strictKanConeNerve_eq]
    have hAux : ∀ (H' : OrdinaryLeftCone LiftedNatOp.{u} ⥤ SSet.{u + 2})
        (hH' : ∀ a, (H'.obj a).KanComplex), H = H' →
        strictKanCone (nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u})) H hH =
        strictKanCone (nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u})) H' hH' := by
      rintro _ hH' rfl; rfl
    exact hAux (coneExtendToLeftCone cH) (coneExtendToLeftCone_kanComplex cH hBaseKan hPtKan) hHExt
  exact hConeEq ▸ hNerve

/-! ### Section 6: `LimitClosedCatSubcategory` for `Pr^L` and HTT Corollary 5.5.3.14 -/

private theorem stdSimplex_one_to_two_ext {f g : (Δ[1] : SSet.{v}) ⟶ Δ[2]}
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ g)
    (h1 : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (0 : Fin 2) ≫ g) :
    f = g := by
  have hf := stdSimplex.fullyFaithful.map_preimage f
  have hg := stdSimplex.fullyFaithful.map_preimage g
  rw [← hf, ← hg]
  congr 1
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  fin_cases i
  · have hEq : stdSimplex.map (SimplexCategory.δ (1 : Fin 2) ≫ stdSimplex.fullyFaithful.preimage f) =
        stdSimplex.map (SimplexCategory.δ (1 : Fin 2) ≫ stdSimplex.fullyFaithful.preimage g) := by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hf, hg]; exact h0
    exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋2⦌ ↦ φ.toOrderHom 0) (stdSimplex.fullyFaithful.map_injective hEq)
  · have hEq : stdSimplex.map (SimplexCategory.δ (0 : Fin 2) ≫ stdSimplex.fullyFaithful.preimage f) =
        stdSimplex.map (SimplexCategory.δ (0 : Fin 2) ≫ stdSimplex.fullyFaithful.preimage g) := by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hf, hg]; exact h1
    exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋2⦌ ↦ φ.toOrderHom 0) (stdSimplex.fullyFaithful.map_injective hEq)

private theorem nerveMap_comp_functor {C D E : Type v} [SmallCategory C] [SmallCategory D]
    [SmallCategory E] (F : C ⥤ D) (G : D ⥤ E) :
    nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G := by
  apply SSet.hom_ext; intro d; ext x; rfl

/-- Two maps from `simplicialLeftCone (nerve A)` into the nerve of a thin category `C` agree iff
they agree on the cone point and on the base diagram. -/
private theorem simplicialLeftCone_nerve_ext_of_thin {A C : Type v} [SmallCategory A]
    [SmallCategory C] (hThin : ∀ a b : C, Subsingleton (a ⟶ b))
    {f g : simplicialLeftCone (nerve A) ⟶ nerve C}
    (hPt : simplicialLeftConePoint.app (nerve A) ≫ f =
      simplicialLeftConePoint.app (nerve A) ≫ g)
    (hBase : simplicialLeftConeDiagram.app (nerve A) ≫ f =
      simplicialLeftConeDiagram.app (nerve A) ≫ g) :
    f = g := by
  let e0 : (Δ[0] : SSet.{v}) ≅ nerve (Discrete PUnit.{v + 1}) :=
    { hom := nervePoint ⟨PUnit.unit⟩
      inv := stdSimplex.isTerminalObj₀.from _
      hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        exact ComposableArrows.ext (fun _ ↦ by subsingleton) (fun _ _ ↦ by subsingleton) }
  let iso : nerve (Join (Discrete PUnit.{v + 1}) A) ≅ simplicialLeftCone (nerve A) :=
    (nerveJoinIso (Discrete PUnit.{v + 1}) A).trans
      (simplicialJoinBifunctor.mapIso (e0.symm.prod (Iso.refl (nerve A))))
  apply (cancel_epi iso.hom).1
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ (hThin _ _).elim _ _)
  let v : (nerve (Join (Discrete PUnit.{v + 1}) A)) _⦋0⦌ :=
    (nerve (Join (Discrete PUnit.{v + 1}) A)).map (SimplexCategory.const ⦋0⦌ d.unop i).op x
  have hNat (φ : nerve (Join (Discrete PUnit.{v + 1}) A) ⟶ nerve C) :
      (φ.app d x).obj i = (φ.app (op ⦋0⦌) v).obj 0 := by
    have hn := ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.const ⦋0⦌ d.unop i).op) x
    exact congrArg (fun c : ComposableArrows C 0 ↦ c.obj 0) hn.symm
  rw [hNat (iso.hom ≫ f), hNat (iso.hom ≫ g)]
  have hvEq : v = ComposableArrows.mk₀ (v.obj 0) :=
    ComposableArrows.ext (fun j ↦ by fin_cases j; rfl) (fun j hj ↦ by change j < 0 at hj; omega)
  rw [hvEq]
  rcases hObj : v.obj 0 with (a | a)
  · have hInl : simplicialLeftConePoint.app (nerve A) ≫ iso.inv =
        nervePoint ⟨PUnit.unit⟩ ≫ nerveMap (Join.inclLeft (Discrete PUnit.{v + 1}) A) := by
      change simplicialJoinInl (Δ[0] : SSet.{v}) (nerve A) ≫
          simplicialJoinBifunctor.map (e0.hom ×ₘ 𝟙 (nerve A)) ≫
          (nerveJoinIso (Discrete PUnit.{v + 1}) A).inv = _
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
      exact congrArg (e0.hom ≫ ·)
        (LeanFormalizations.Quasicategories.nerveJoinIso_inl (Discrete PUnit.{v + 1}) A)
    have hV : ComposableArrows.mk₀ (Join.left a) =
        (simplicialLeftConePoint.app (nerve A) ≫ iso.inv).app (op ⦋0⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v}))) := by
      rw [hInl]
      exact ComposableArrows.ext (fun j ↦ by fin_cases j; cases a; rfl)
        (fun j hj ↦ by change j < 0 at hj; omega)
    rw [hV]
    change (((simplicialLeftConePoint.app (nerve A) ≫ iso.inv) ≫ iso.hom ≫ f).app (op ⦋0⦌) _).obj 0 =
      (((simplicialLeftConePoint.app (nerve A) ≫ iso.inv) ≫ iso.hom ≫ g).app (op ⦋0⦌) _).obj 0
    rw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id_assoc, hPt]
  · have hInr : simplicialLeftConeDiagram.app (nerve A) ≫ iso.inv =
        nerveMap (Join.inclRight (Discrete PUnit.{v + 1}) A) := by
      change simplicialJoinInr (Δ[0] : SSet.{v}) (nerve A) ≫
          simplicialJoinBifunctor.map (e0.hom ×ₘ 𝟙 (nerve A)) ≫
          (nerveJoinIso (Discrete PUnit.{v + 1}) A).inv = _
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
      exact LeanFormalizations.Quasicategories.nerveJoinIso_inr (Discrete PUnit.{v + 1}) A
    have hV : ComposableArrows.mk₀ (Join.right a) =
        (simplicialLeftConeDiagram.app (nerve A) ≫ iso.inv).app (op ⦋0⦌)
          (ComposableArrows.mk₀ a) := by
      rw [hInr]
      exact ComposableArrows.ext (fun j ↦ by fin_cases j; rfl)
        (fun j hj ↦ by change j < 0 at hj; omega)
    rw [hV]
    change (((simplicialLeftConeDiagram.app (nerve A) ≫ iso.inv) ≫ iso.hom ≫ f).app (op ⦋0⦌) _).obj 0 =
      (((simplicialLeftConeDiagram.app (nerve A) ≫ iso.inv) ≫ iso.hom ≫ g).app (op ⦋0⦌) _).obj 0
    rw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id_assoc, hBase]

private theorem stdSimplex_δ_zero_joinStdIso_one_zero :
    stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{v} 1 0).inv =
      (simplicialJoinStdIso.{v} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{v})) := by
  apply (Iso.comp_inv_eq _).2
  apply stdSimplex_one_to_two_ext
  · rw [Category.assoc, ← Category.assoc (stdSimplex.δ (1 : Fin 2)),
      stdSimplex_δ_one_joinStdIso_inv, ← Category.assoc, simplicialJoinInl_naturality,
      Category.assoc, simplicialJoinStdIso_inl]
    change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
        stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
      stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map _
    rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
    congr 1; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
  · rw [Category.assoc, ← Category.assoc (stdSimplex.δ (0 : Fin 2)),
      stdSimplex_δ_zero_joinStdIso_inv, ← Category.assoc, simplicialJoinInr_naturality,
      Category.id_comp, simplicialJoinStdIso_inr]
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
        stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) = stdSimplex.map _
    rw [← stdSimplex.map_comp]
    congr 1; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl

private theorem stdSimplex_δ_one_joinStdIso_one_zero :
    stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso.{v} 1 0).inv =
      (simplicialJoinStdIso.{v} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{v})) := by
  apply (Iso.comp_inv_eq _).2
  apply stdSimplex_one_to_two_ext
  · rw [Category.assoc, ← Category.assoc (stdSimplex.δ (1 : Fin 2)),
      stdSimplex_δ_one_joinStdIso_inv, ← Category.assoc, simplicialJoinInl_naturality,
      Category.assoc, simplicialJoinStdIso_inl]
    change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
        stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
      stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ stdSimplex.map _
    rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
    congr 1; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
  · rw [Category.assoc, ← Category.assoc (stdSimplex.δ (0 : Fin 2)),
      stdSimplex_δ_zero_joinStdIso_inv, ← Category.assoc, simplicialJoinInr_naturality,
      Category.id_comp, simplicialJoinStdIso_inr]
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
        stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) = stdSimplex.map _
    rw [← stdSimplex.map_comp]
    congr 1; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl

private theorem overcategory_cone_face_zero {K C : SSet.{v}} {p : K ⟶ C}
    {v₀ v₁ : (simplicialOvercategory p) _⦋0⦌} (e : Edge v₀ v₁)
    {q₁ : simplicialLeftCone K ⟶ C}
    (hq₁ : (simplicialOvercategoryVertexEquiv p v₁).val = q₁) (k : K _⦋0⦌) :
    let eCone : simplicialJoin (Δ[1] : SSet.{v}) K ⟶ C :=
      (simplicialOvercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm e.edge)).val
    stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{v}) ×ₘ SSet.yonedaEquiv.symm k) ≫ eCone =
      leftConeEdge q₁ k := by
  intro eCone
  have hPair : (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
      (𝟙 Δ[1] ×ₘ SSet.yonedaEquiv.symm k) =
      (𝟙 Δ[0] ×ₘ SSet.yonedaEquiv.symm k) ≫ (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) :=
    Prod.ext (by simp) (by simp)
  have hComp : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ eCone = q₁ := by
    have hTgt : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.yonedaEquiv.symm v₁ := by
      apply SSet.yonedaEquiv.injective
      have hδ : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge) =
          (simplicialOvercategory p).δ (0 : Fin 2) e.edge := by
        change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ _) = _
        rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; rfl
      rw [hδ, Equiv.apply_symm_apply]
      exact e.tgt_eq
    have hNat := simplicialOvercategoryHomEquiv_naturality p
      (stdSimplex.δ (0 : Fin 2)) (SSet.yonedaEquiv.symm e.edge)
    rw [hTgt] at hNat
    rw [← simplicialOvercategoryVertexEquiv_apply_val] at hNat
    exact hNat.symm.trans hq₁
  dsimp only [leftConeEdge]
  rw [← Category.assoc, stdSimplex_δ_zero_joinStdIso_one_zero, Category.assoc,
    ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, hPair,
    Functor.map_comp, Category.assoc]
  exact congrArg (fun φ : simplicialJoinBifunctor.obj (Δ[0], K) ⟶ C ↦
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ SSet.yonedaEquiv.symm k) ≫ φ) hComp

private theorem overcategory_cone_face_one {K C : SSet.{v}} {p : K ⟶ C}
    {v₀ v₁ : (simplicialOvercategory p) _⦋0⦌} (e : Edge v₀ v₁)
    {q₀ : simplicialLeftCone K ⟶ C}
    (hq₀ : (simplicialOvercategoryVertexEquiv p v₀).val = q₀) (k : K _⦋0⦌) :
    let eCone : simplicialJoin (Δ[1] : SSet.{v}) K ⟶ C :=
      (simplicialOvercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm e.edge)).val
    stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{v}) ×ₘ SSet.yonedaEquiv.symm k) ≫ eCone =
      leftConeEdge q₀ k := by
  intro eCone
  have hPair : (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
      (𝟙 Δ[1] ×ₘ SSet.yonedaEquiv.symm k) =
      (𝟙 Δ[0] ×ₘ SSet.yonedaEquiv.symm k) ≫ (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) :=
    Prod.ext (by simp) (by simp)
  have hComp : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ eCone = q₀ := by
    have hSrc : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.yonedaEquiv.symm v₀ := by
      apply SSet.yonedaEquiv.injective
      have hδ : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge) =
          (simplicialOvercategory p).δ (1 : Fin 2) e.edge := by
        change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ _) = _
        rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; rfl
      rw [hδ, Equiv.apply_symm_apply]
      exact e.src_eq
    have hNat := simplicialOvercategoryHomEquiv_naturality p
      (stdSimplex.δ (1 : Fin 2)) (SSet.yonedaEquiv.symm e.edge)
    rw [hSrc] at hNat
    rw [← simplicialOvercategoryVertexEquiv_apply_val] at hNat
    exact hNat.symm.trans hq₀
  dsimp only [leftConeEdge]
  rw [← Category.assoc, stdSimplex_δ_one_joinStdIso_one_zero, Category.assoc,
    ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, hPair,
    Functor.map_comp, Category.assoc]
  exact congrArg (fun φ : simplicialJoinBifunctor.obj (Δ[0], K) ⟶ C ↦
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ SSet.yonedaEquiv.symm k) ≫ φ) hComp

private theorem leftConeEdge_largeCatInfinityTowerCone
    {F : ℕᵒᵖ ⥤ SSet.{u + 1}} (c : Cone F)
    (hQ : ∀ n : ℕ, (F.obj (op n)).Quasicategory) (hPtQ : c.pt.Quasicategory) (n : ℕ) :
    SSet.yonedaEquiv (leftConeEdge (largeCatInfinityTowerCone c hQ hPtQ)
      (ComposableArrows.mk₀ (op (ULift.up n)))) =
    SSet.yonedaEquiv ((catInfinity.edgeEquiv ⟨c.pt, hPtQ⟩ ⟨F.obj (op n), hQ n⟩).symm
      (c.π.app (op n))).val := by
  let G := largeCatInfinityTowerFunctor c hQ hPtQ
  let k : (nerve LiftedNatOp.{u}) _⦋0⦌ := ComposableArrows.mk₀ (op (ULift.up n))
  let rawEdge : (Δ[1] : SSet.{u + 2}) ⟶ simplicialLeftCone (nerve LiftedNatOp.{u}) :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm k)
  have hThinCone : Quiver.IsThin (OrdinaryLeftCone LiftedNatOp.{u}) := by
    rintro (a | a) (b | b)
    · exact ⟨fun f g ↦ by rcases f with ⟨f⟩; rcases g with ⟨g⟩; congr 1; exact Subsingleton.elim _ _⟩
    · infer_instance
    · exact ⟨fun f _ ↦ f.elim⟩
    · exact ⟨fun f g ↦ by rcases f with ⟨f⟩; rcases g with ⟨g⟩; congr 1; exact Subsingleton.elim _ _⟩
  have hArr : (nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u})).app (op ⦋1⦌)
      (SSet.yonedaEquiv rawEdge) =
      ComposableArrows.mk₁ (Join.edge (ULift.up 0) (op (ULift.up n))) := by
    apply nerve.ext_of_isThin
    funext t
    rcases (show t = 0 ∨ t = 1 by fin_cases t <;> simp) with rfl | rfl
    · have hS : stdSimplex.δ (1 : Fin 2) ≫ rawEdge =
          simplicialLeftConePoint.app (nerve LiftedNatOp.{u}) := by
        dsimp only [rawEdge]
        rw [← Category.assoc, stdSimplex_δ_one_joinStdIso_inv,
          simplicialJoinInl_naturality, Category.id_comp]; rfl
      have hA : ((nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u})).app (op ⦋1⦌)
          (SSet.yonedaEquiv rawEdge)).obj 0 =
          (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rawEdge ≫
            nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u}))).obj 0 := by
        rw [← SSet.yonedaEquiv_comp, ← delta_yonedaEquiv]; rfl
      change _ = OrdinaryLeftCone.apex LiftedNatOp.{u}
      rw [hA, ← Category.assoc, hS, simplicialLeftConePoint_nerveLeftCone]; rfl
    · have hT : stdSimplex.δ (0 : Fin 2) ≫ rawEdge =
          SSet.yonedaEquiv.symm k ≫ simplicialLeftConeDiagram.app (nerve LiftedNatOp.{u}) := by
        dsimp only [rawEdge]
        rw [← Category.assoc, stdSimplex_δ_zero_joinStdIso_inv,
          simplicialJoinInr_naturality]; rfl
      have hA : ((nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u})).app (op ⦋1⦌)
          (SSet.yonedaEquiv rawEdge)).obj 1 =
          (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ rawEdge ≫
            nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u}))).obj 0 := by
        rw [← SSet.yonedaEquiv_comp, ← delta_yonedaEquiv]; rfl
      change _ = Join.right (op (ULift.up n))
      rw [hA, ← Category.assoc, hT, Category.assoc, simplicialLeftConeDiagram_nerveLeftCone,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
  have hFac : leftConeEdge (largeCatInfinityTowerCone c hQ hPtQ) k =
      rawEdge ≫ nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u}) ≫
        nerveMap G ≫ ordinaryToSimplicialNerve _ := by
    dsimp only [leftConeEdge, rawEdge, largeCatInfinityTowerCone, G]
    simp only [Category.assoc]
    rfl
  rw [hFac, SSet.yonedaEquiv_comp]
  change (nerveMap G ≫ ordinaryToSimplicialNerve _).app (op ⦋1⦌)
    ((nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u})).app (op ⦋1⦌)
      (SSet.yonedaEquiv rawEdge)) = _
  rw [hArr]
  exact ordinaryToSimplicialNerve_catInfinity_edge G
    (Join.edge (ULift.up 0) (op (ULift.up n))) (c.π.app (op n)) rfl

private theorem mem_prL_overcategory_iso_apex {K : SSet.{u + 2}}
    {p : K ⟶ largeCatInfinity.{u}}
    {v₀ v₁ : (simplicialOvercategory p) _⦋0⦌} (edgeOver : Edge v₀ v₁)
    (hIso : IsIso (HomotopyCategory.homMk edgeOver))
    {q₀ : simplicialLeftCone K ⟶ largeCatInfinity.{u}}
    (hq₀ : (simplicialOvercategoryVertexEquiv p v₀).val = q₀)
    {C₀ : SmallQuasicategory.{u + 1}}
    (hApex : catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q₀)) = C₀)
    (hPres : IsPresentableQuasicategory.{u, u + 1} C₀.1) :
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm edgeOver.edge ≫ simplicialOvercategoryProjection p) ∈
      prL.{u}.obj (op ⦋1⦌) := by
  have hIsoMap : IsIso (HomotopyCategory.homMk
      (edgeOver.map (simplicialOvercategoryProjection p))) :=
    Functor.map_isIso (SSet.mapHomotopyCategory (simplicialOvercategoryProjection p))
      (HomotopyCategory.homMk edgeOver)
  have hIsoApex : IsIso (HomotopyCategory.homMk (Edge.mk'
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm edgeOver.edge ≫
        simplicialOvercategoryProjection p)))) :=
    isIso_homMk_of_edge_eq hIsoMap (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
  have hSrc : IsPresentableQuasicategory.{u, u + 1}
      (catInfinityEdgeSource (SSet.yonedaEquiv.symm edgeOver.edge ≫
        simplicialOvercategoryProjection p)).1 := by
    have hSrcEq : catInfinityEdgeSource (SSet.yonedaEquiv.symm edgeOver.edge ≫
        simplicialOvercategoryProjection p) = C₀ := by
      change catInfinity.vertexEquiv (SSet.yonedaEquiv (edgeEndpointPoint _ 0)) = _
      rw [edgeEndpointPoint_zero, ← Category.assoc]
      have hSrcOver : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm edgeOver.edge =
          SSet.yonedaEquiv.symm v₀ := by
        apply SSet.yonedaEquiv.injective
        rw [← delta_yonedaEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact edgeOver.src_eq
      rw [hSrcOver, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      change catInfinity.vertexEquiv ((simplicialOvercategoryProjection p).app (op ⦋0⦌) v₀) = _
      rw [simplicialOvercategoryProjection_app_zero, hq₀, hApex]
    rw [hSrcEq]; exact hPres
  exact mem_prL_of_isIso_source _ hIsoApex hSrc

private theorem overcategory_cone_face_two {K : SSet.{u + 2}} {p : K ⟶ largeCatInfinity.{u}}
    {v₀ v₁ : (simplicialOvercategory p) _⦋0⦌} (edgeOver : Edge v₀ v₁) (k : K _⦋0⦌) :
    stdSimplex.δ (2 : Fin 3) ≫
      ((simplicialJoinStdIso 1 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm k) ≫
        (simplicialOvercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm edgeOver.edge)).val) =
      SSet.yonedaEquiv.symm edgeOver.edge ≫ simplicialOvercategoryProjection p := by
  rw [← Category.assoc]
  have hd2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
      simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0] := by
    apply (Iso.comp_inv_eq _).2
    exact (congrArg stdSimplex.map (by ext i; fin_cases i <;> rfl)).trans
      (simplicialJoinStdIso_inl 1 0).symm
  rw [hd2, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  exact (simplicialOvercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm edgeOver.edge)).symm

private theorem mem_prL_twoSimplex_face_one (σ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (h2 : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ) ∈ prL.{u}.obj (op ⦋1⦌))
    (h0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ) ∈ prL.{u}.obj (op ⦋1⦌)) :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ) ∈ prL.{u}.obj (op ⦋1⦌) := by
  have h := prL.{u}.map (SimplexCategory.δ (1 : Fin 3)).op
    (mem_prLAt_of_twoSimplex.{u, u + 1} σ h2 h0)
  have hEq : (largeCatInfinity.{u}).δ (1 : Fin 3) (SSet.yonedaEquiv σ) =
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ) :=
    delta_yonedaEquiv (C := largeCatInfinity.{u}) (1 : Fin 3) σ
  exact hEq ▸ h

/-- First half of the `prL` tower-limit clause: every projection `c.π.app (op n)` preserves small
colimits, by comparing `qStrict` with a `prL` limit cone `qL`. -/
private theorem prL_tower_proj_preservesSmallColimits
    {F : ℕᵒᵖ ⥤ SSet.{u + 1}} {c : Cone F}
    (hQ : ∀ n : ℕ, (F.obj (op n)).Quasicategory) (hPtQ : c.pt.Quasicategory)
    (hPtPres : IsPresentableQuasicategory.{u, u + 1} c.pt)
    {dPrL : nerve LiftedNatOp.{u} ⟶ prL.{u}}
    {qL : simplicialLeftCone (nerve LiftedNatOp.{u}) ⟶ prL.{u}}
    {qStrict : simplicialLeftCone (nerve LiftedNatOp.{u}) ⟶ largeCatInfinity.{u}}
    (hqStrictEq : qStrict = largeCatInfinityTowerCone c hQ hPtQ)
    (hqBase : simplicialLeftConeDiagram.app (nerve LiftedNatOp.{u}) ≫ qL = dPrL)
    (hqLimCat : IsLimitDiagram (qL ≫ prL.{u}.ι))
    (hStrictBase : simplicialLeftConeDiagram.app (nerve LiftedNatOp.{u}) ≫ qStrict =
      dPrL ≫ prL.{u}.ι)
    (hStrictLim : IsLimitDiagram qStrict)
    (hApexEq : catInfinity.vertexEquiv
      (SSet.yonedaEquiv (simplicialLeftConePoint.app (nerve LiftedNatOp.{u}) ≫ qStrict)) =
      ⟨c.pt, hPtQ⟩)
    (n : ℕ) :
    PreservesSmallColimits.{u, u + 1} (c.π.app (op n)) := by
  have hqBaseCat : simplicialLeftConeDiagram.app (nerve LiftedNatOp.{u}) ≫ (qL ≫ prL.{u}.ι) =
      dPrL ≫ prL.{u}.ι := by
    rw [← Category.assoc, hqBase]
  let c₁ : (simplicialOvercategory (dPrL ≫ prL.{u}.ι)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv _).symm ⟨qL ≫ prL.{u}.ι, hqBaseCat⟩
  let c₂ : (simplicialOvercategory (dPrL ≫ prL.{u}.ι)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv _).symm ⟨qStrict, hStrictBase⟩
  have hFin₁ : IsFinal (simplicialOvercategory (dPrL ≫ prL.{u}.ι)) c₁ :=
    (isInfinityLimit_iff_isLimitDiagram _ c₁).2 (by rw [Equiv.apply_symm_apply]; exact hqLimCat)
  have hFin₂ : IsFinal (simplicialOvercategory (dPrL ≫ prL.{u}.ι)) c₂ :=
    (isInfinityLimit_iff_isLimitDiagram _ c₂).2 (by rw [Equiv.apply_symm_apply]; exact hStrictLim)
  obtain ⟨eOver⟩ := nonempty_iso_of_isFinal hFin₂ hFin₁
  obtain ⟨edgeOver, hEdgeOver⟩ := exists_edge_of_homotopyCategory_hom eOver.hom
  let k : (nerve LiftedNatOp.{u}) _⦋0⦌ := ComposableArrows.mk₀ (op (ULift.up n))
  let σ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
    (simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm k) ≫
      (simplicialOvercategoryHomEquiv (dPrL ≫ prL.{u}.ι) Δ[1]
        (SSet.yonedaEquiv.symm edgeOver.edge)).val
  have hσ2 : stdSimplex.δ (2 : Fin 3) ≫ σ =
      SSet.yonedaEquiv.symm edgeOver.edge ≫ simplicialOvercategoryProjection (dPrL ≫ prL.{u}.ι) :=
    overcategory_cone_face_two edgeOver k
  have hσ0 : stdSimplex.δ (0 : Fin 3) ≫ σ = leftConeEdge (qL ≫ prL.{u}.ι) k :=
    overcategory_cone_face_zero edgeOver
      (congrArg Subtype.val (Equiv.apply_symm_apply _ _)) k
  have hσ1 : stdSimplex.δ (1 : Fin 3) ≫ σ = leftConeEdge qStrict k :=
    overcategory_cone_face_one edgeOver
      (congrArg Subtype.val (Equiv.apply_symm_apply _ _)) k
  have hD2Mem : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ) ∈ prL.{u}.obj (op ⦋1⦌) :=
    hσ2 ▸ mem_prL_overcategory_iso_apex edgeOver (hEdgeOver ▸ inferInstance)
      (congrArg Subtype.val (Equiv.apply_symm_apply _ _)) hApexEq hPtPres
  have hD0Mem : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ) ∈ prL.{u}.obj (op ⦋1⦌) := by
    rw [hσ0]
    have hFac : leftConeEdge (qL ≫ prL.{u}.ι) k = leftConeEdge qL k ≫ prL.{u}.ι := by
      dsimp only [leftConeEdge]; simp only [Category.assoc]
    rw [hFac, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (leftConeEdge qL k)).property
  have hD1Mem : SSet.yonedaEquiv (leftConeEdge qStrict k) ∈ prL.{u}.obj (op ⦋1⦌) := by
    have h := mem_prL_twoSimplex_face_one σ hD2Mem hD0Mem
    rwa [hσ1] at h
  have hEdgeVal : SSet.yonedaEquiv (leftConeEdge qStrict k) =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv ⟨c.pt, hPtQ⟩ ⟨F.obj (op n), hQ n⟩).symm
        (c.π.app (op n))).val := by
    rw [hqStrictEq]
    exact leftConeEdge_largeCatInfinityTowerCone c hQ hPtQ n
  rw [hEdgeVal] at hD1Mem
  intro K _ q hq
  exact ((mem_prL_edgeEquiv_symm_iff (C := ⟨c.pt, hPtQ⟩) (D := ⟨F.obj (op n), hQ n⟩)
    (c.π.app (op n))).1 hD1Mem).2.2 q hq

private def towerOverObj {F : ℕᵒᵖ ⥤ SSet.{u + 1}} (c : Cone F)
    (hQ : ∀ n : ℕ, (F.obj (op n)).Quasicategory) (hPtQ : c.pt.Quasicategory)
    {Z : SSet.{u + 1}} (hZQ : Z.Quasicategory) (h : Z ⟶ c.pt) :
    Join (ULift.{u + 2} Bool) LiftedNatOp.{u} ⥤
      ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} :=
  let apexF : ULift.{u + 2} Bool ⥤
      ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} :=
    { obj := fun i ↦
        match i.down with
        | false => ⟨Z, hZQ⟩
        | true => ⟨c.pt, hPtQ⟩
      map := fun {i j} hij ↦
        match i, j, hij with
        | ⟨false⟩, ⟨false⟩, _ =>
            (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv ⟨Z, hZQ⟩ ⟨Z, hZQ⟩ (𝟙 Z))
        | ⟨false⟩, ⟨true⟩, _ =>
            (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv ⟨Z, hZQ⟩ ⟨c.pt, hPtQ⟩ h)
        | ⟨true⟩, ⟨true⟩, _ =>
            (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv ⟨c.pt, hPtQ⟩ ⟨c.pt, hPtQ⟩ (𝟙 c.pt))
        | ⟨true⟩, ⟨false⟩, hij =>
            absurd (ULift.up_le.{u + 2, 0}.1 (leOfHom hij)) (by decide)
      map_id := fun ⟨i⟩ ↦ by
        cases i
        · exact forgetEnrichment_homPointEquiv_id ⟨Z, hZQ⟩
        · exact forgetEnrichment_homPointEquiv_id ⟨c.pt, hPtQ⟩
      map_comp := fun {i j l} f g ↦ by
        rcases i with ⟨i⟩; rcases j with ⟨j⟩; rcases l with ⟨l⟩
        cases i <;> cases j <;> cases l
        · have hc := forgetEnrichment_homPointEquiv_comp
            (C := ⟨Z, hZQ⟩) (D := ⟨Z, hZQ⟩) (E := ⟨Z, hZQ⟩) (𝟙 Z) (𝟙 Z)
          rw [Category.id_comp] at hc; exact hc
        · have hc := forgetEnrichment_homPointEquiv_comp
            (C := ⟨Z, hZQ⟩) (D := ⟨Z, hZQ⟩) (E := ⟨c.pt, hPtQ⟩) (𝟙 Z) h
          rw [Category.id_comp] at hc; exact hc
        · exact absurd (ULift.up_le.{u + 2, 0}.1 (leOfHom g)) (by decide)
        · have hc := forgetEnrichment_homPointEquiv_comp
            (C := ⟨Z, hZQ⟩) (D := ⟨c.pt, hPtQ⟩) (E := ⟨c.pt, hPtQ⟩) h (𝟙 c.pt)
          rw [Category.comp_id] at hc; exact hc
        · exact absurd (ULift.up_le.{u + 2, 0}.1 (leOfHom f)) (by decide)
        · exact absurd (ULift.up_le.{u + 2, 0}.1 (leOfHom f)) (by decide)
        · exact absurd (ULift.up_le.{u + 2, 0}.1 (leOfHom g)) (by decide)
        · have hc := forgetEnrichment_homPointEquiv_comp
            (C := ⟨c.pt, hPtQ⟩) (D := ⟨c.pt, hPtQ⟩) (E := ⟨c.pt, hPtQ⟩) (𝟙 c.pt) (𝟙 c.pt)
          rw [Category.id_comp] at hc; exact hc }
  let baseF : LiftedNatOp.{u} ⥤
      ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} :=
    { obj := fun x ↦ ⟨F.obj (op x.unop.down), hQ x.unop.down⟩
      map := fun {a b} f ↦
        (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv
          ⟨F.obj (op a.unop.down), hQ a.unop.down⟩ ⟨F.obj (op b.unop.down), hQ b.unop.down⟩
          (F.map (homOfLE (X := ℕ) (show b.unop.down ≤ a.unop.down from
            ULift.up_le.1 (leOfHom f.unop))).op))
      map_id := fun a ↦ by
        have hEq : (homOfLE (X := ℕ) (show a.unop.down ≤ a.unop.down from
            ULift.up_le.1 (leOfHom (𝟙 a).unop))).op = 𝟙 (op a.unop.down) := rfl
        have hF : F.map (homOfLE (X := ℕ) (show a.unop.down ≤ a.unop.down from
            ULift.up_le.1 (leOfHom (𝟙 a).unop))).op = 𝟙 (F.obj (op a.unop.down)) :=
          (congrArg F.map hEq).trans (F.map_id _)
        rw [hF]
        exact forgetEnrichment_homPointEquiv_id ⟨F.obj (op a.unop.down), hQ a.unop.down⟩
      map_comp := fun {a b d} f g ↦ by
        let f' : op a.unop.down ⟶ op b.unop.down :=
          (homOfLE (X := ℕ) (show b.unop.down ≤ a.unop.down from
            ULift.up_le.1 (leOfHom f.unop))).op
        let g' : op b.unop.down ⟶ op d.unop.down :=
          (homOfLE (X := ℕ) (show d.unop.down ≤ b.unop.down from
            ULift.up_le.1 (leOfHom g.unop))).op
        have hF : F.map (homOfLE (X := ℕ) (show d.unop.down ≤ a.unop.down from
            ULift.up_le.1 (leOfHom (f ≫ g).unop))).op = F.map f' ≫ F.map g' :=
          F.map_comp f' g'
        rw [hF]
        exact forgetEnrichment_homPointEquiv_comp
          (C := ⟨F.obj (op a.unop.down), hQ a.unop.down⟩)
          (D := ⟨F.obj (op b.unop.down), hQ b.unop.down⟩)
          (E := ⟨F.obj (op d.unop.down), hQ d.unop.down⟩)
          (F.map f') (F.map g') }
  let across : CategoryTheory.Prod.fst (ULift.{u + 2} Bool) LiftedNatOp.{u} ⋙ apexF ⟶
      CategoryTheory.Prod.snd (ULift.{u + 2} Bool) LiftedNatOp.{u} ⋙ baseF :=
    { app := fun ⟨⟨i⟩, x⟩ ↦
        match i with
        | false => (eHomEquiv SSet.{u + 2}).symm
            (catInfinity.homPointEquiv ⟨Z, hZQ⟩ ⟨F.obj (op x.unop.down), hQ x.unop.down⟩
              (h ≫ c.π.app (op x.unop.down)))
        | true => (eHomEquiv SSet.{u + 2}).symm
            (catInfinity.homPointEquiv ⟨c.pt, hPtQ⟩ ⟨F.obj (op x.unop.down), hQ x.unop.down⟩
              (c.π.app (op x.unop.down)))
      naturality := by
        rintro ⟨⟨i⟩, a⟩ ⟨⟨j⟩, b⟩ ⟨hij, g⟩
        let g' : op a.unop.down ⟶ op b.unop.down :=
          (homOfLE (X := ℕ) (show b.unop.down ≤ a.unop.down from
            ULift.up_le.1 (leOfHom g.unop))).op
        have hnat : c.π.app (op a.unop.down) ≫ F.map g' = c.π.app (op b.unop.down) := c.w g'
        cases i <;> cases j
        · have h1 := forgetEnrichment_homPointEquiv_comp
            (C := ⟨Z, hZQ⟩) (D := ⟨Z, hZQ⟩) (E := ⟨F.obj (op b.unop.down), hQ b.unop.down⟩)
            (𝟙 Z) (h ≫ c.π.app (op b.unop.down))
          have h2 := forgetEnrichment_homPointEquiv_comp
            (C := ⟨Z, hZQ⟩) (D := ⟨F.obj (op a.unop.down), hQ a.unop.down⟩)
            (E := ⟨F.obj (op b.unop.down), hQ b.unop.down⟩)
            (h ≫ c.π.app (op a.unop.down)) (F.map g')
          refine h1.symm.trans (Eq.trans ?_ h2)
          congr 2; rw [Category.id_comp, Category.assoc, hnat]
        · have h1 := forgetEnrichment_homPointEquiv_comp
            (C := ⟨Z, hZQ⟩) (D := ⟨c.pt, hPtQ⟩) (E := ⟨F.obj (op b.unop.down), hQ b.unop.down⟩)
            h (c.π.app (op b.unop.down))
          have h2 := forgetEnrichment_homPointEquiv_comp
            (C := ⟨Z, hZQ⟩) (D := ⟨F.obj (op a.unop.down), hQ a.unop.down⟩)
            (E := ⟨F.obj (op b.unop.down), hQ b.unop.down⟩)
            (h ≫ c.π.app (op a.unop.down)) (F.map g')
          refine h1.symm.trans (Eq.trans ?_ h2)
          congr 2; rw [Category.assoc, hnat]
        · exact absurd (ULift.up_le.{u + 2, 0}.1 (leOfHom hij)) (by decide)
        · have h1 := forgetEnrichment_homPointEquiv_comp
            (C := ⟨c.pt, hPtQ⟩) (D := ⟨c.pt, hPtQ⟩) (E := ⟨F.obj (op b.unop.down), hQ b.unop.down⟩)
            (𝟙 c.pt) (c.π.app (op b.unop.down))
          have h2 := forgetEnrichment_homPointEquiv_comp
            (C := ⟨c.pt, hPtQ⟩) (D := ⟨F.obj (op a.unop.down), hQ a.unop.down⟩)
            (E := ⟨F.obj (op b.unop.down), hQ b.unop.down⟩)
            (c.π.app (op a.unop.down)) (F.map g')
          refine h1.symm.trans (Eq.trans ?_ h2)
          congr 2; rw [Category.id_comp, hnat] }
  Join.mkFunctor apexF baseF across

private def deltaOneIsoNerveULiftBool : (Δ[1] : SSet.{v}) ≅ nerve (ULift.{v} Bool) where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom fun s ↦
        { obj := fun i ↦ ULift.up (decide (stdSimplex.asOrderHom s i = 1))
          map := fun h ↦ homOfLE (ULift.up_le.2 (by
            have hm := (stdSimplex.asOrderHom s).monotone (leOfHom h)
            generalize ha : stdSimplex.asOrderHom s _ = a at hm ⊢
            generalize hb : stdSimplex.asOrderHom s _ = b at hm ⊢
            fin_cases a <;> fin_cases b <;> simp_all)) } }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun c ↦
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun i ↦ if (c.obj i).down then 1 else 0, fun i j h ↦ by
            have hm : (c.obj i).down ≤ (c.obj j).down := ULift.up_le.1 (leOfHom (c.map (homOfLE h)))
            cases hi : (c.obj i).down <;> cases hj : (c.obj j).down
            · simp [hi, hj]
            · simp [hi, hj]
            · rw [hi, hj] at hm; exact absurd hm (by decide)
            · simp [hi, hj]⟩) }
  hom_inv_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
    funext i
    change (if decide (stdSimplex.asOrderHom s i = 1) then (1 : Fin 2) else 0) =
      stdSimplex.asOrderHom s i
    generalize stdSimplex.asOrderHom s i = a
    fin_cases a <;> rfl
  inv_hom_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro c
    refine ComposableArrows.ext (fun i ↦ ULift.ext ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    change decide ((if (c.obj i).down then (1 : Fin 2) else 0) = 1) = (c.obj i).down
    cases (c.obj i).down <;> rfl

private theorem towerOverObj_slice_false {F : ℕᵒᵖ ⥤ SSet.{u + 1}} (c : Cone F)
    (hQ : ∀ n : ℕ, (F.obj (op n)).Quasicategory) (hPtQ : c.pt.Quasicategory)
    {Z : SSet.{u + 1}} (hZQ : Z.Quasicategory) (h : Z ⟶ c.pt) :
    simplicialJoinBifunctor.map
        ((stdSimplex.δ (1 : Fin 2) ≫ deltaOneIsoNerveULiftBool.{u + 2}.hom) ×ₘ
          𝟙 (nerve LiftedNatOp.{u})) ≫
      (nerveJoinIso (ULift.{u + 2} Bool) LiftedNatOp.{u}).inv ≫
      nerveMap (towerOverObj c hQ hPtQ hZQ h) =
      nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u}) ≫
        nerveMap (largeCatInfinityTowerFunctor (c.extend h) hQ hZQ) := by
  let embed0 : OrdinaryLeftCone LiftedNatOp.{u} ⥤ Join (ULift.{u + 2} Bool) LiftedNatOp.{u} :=
    Join.mapPair ((Functor.const _).obj (ULift.up false)) (𝟭 LiftedNatOp.{u})
  have hInc : embed0 ⋙ towerOverObj c hQ hPtQ hZQ h =
      largeCatInfinityTowerFunctor (c.extend h) hQ hZQ := by
    refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun a b f ↦ ?_)
    · rcases a with (⟨_⟩ | x) <;> rfl
    · rcases a with (⟨a⟩ | x) <;> rcases b with (⟨b⟩ | y)
      · have ha : a = 0 := Subsingleton.elim a 0
        have hb : b = 0 := Subsingleton.elim b 0
        subst ha hb; rcases f with ⟨f⟩
        have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact forgetEnrichment_homPointEquiv_id ⟨Z, hZQ⟩
      · have ha : a = 0 := Subsingleton.elim a 0; subst ha
        have hf : f = Join.edge (ULift.up 0) y := Subsingleton.elim _ _; subst hf
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
      · exact f.elim
      · rcases f with ⟨f⟩
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
  have hThinJoin : ∀ a b : Join (ULift.{u + 2} Bool) LiftedNatOp.{u}, Subsingleton (a ⟶ b) := by
    rintro (a | a) (b | b)
    · exact ⟨fun f g ↦ by rcases f with ⟨f⟩; rcases g with ⟨g⟩; congr 1; exact Subsingleton.elim _ _⟩
    · infer_instance
    · exact ⟨fun f _ ↦ f.elim⟩
    · exact ⟨fun f g ↦ by rcases f with ⟨f⟩; rcases g with ⟨g⟩; congr 1; exact Subsingleton.elim _ _⟩
  rw [← hInc, nerveMap_comp_functor, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ nerveMap (towerOverObj c hQ hPtQ hZQ h))
    (simplicialLeftCone_nerve_ext_of_thin hThinJoin ?_ ?_)
  · calc simplicialLeftConePoint.app (nerve LiftedNatOp.{u}) ≫
          simplicialJoinBifunctor.map
            ((stdSimplex.δ (1 : Fin 2) ≫ deltaOneIsoNerveULiftBool.{u + 2}.hom) ×ₘ
              𝟙 (nerve LiftedNatOp.{u})) ≫
          (nerveJoinIso (ULift.{u + 2} Bool) LiftedNatOp.{u}).inv
        = (stdSimplex.δ (1 : Fin 2) ≫ deltaOneIsoNerveULiftBool.{u + 2}.hom) ≫
            nerveMap (Join.inclLeft (ULift.{u + 2} Bool) LiftedNatOp.{u}) := by
          change simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map _ ≫ _ = _
          rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
          exact congrArg ((stdSimplex.δ (1 : Fin 2) ≫ deltaOneIsoNerveULiftBool.{u + 2}.hom) ≫ ·)
            (LeanFormalizations.Quasicategories.nerveJoinIso_inl (ULift.{u + 2} Bool) LiftedNatOp.{u})
      _ = nervePoint (OrdinaryLeftCone.apex LiftedNatOp.{u}) ≫ nerveMap embed0 := by
          apply SSet.yonedaEquiv.injective
          exact ComposableArrows.ext (fun i ↦ by fin_cases i; rfl)
            (fun j hj ↦ by change j < 0 at hj; omega)
      _ = simplicialLeftConePoint.app (nerve LiftedNatOp.{u}) ≫
            nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u}) ≫ nerveMap embed0 := by
          rw [← Category.assoc, simplicialLeftConePoint_nerveLeftCone]; rfl
  · calc simplicialLeftConeDiagram.app (nerve LiftedNatOp.{u}) ≫
          simplicialJoinBifunctor.map
            ((stdSimplex.δ (1 : Fin 2) ≫ deltaOneIsoNerveULiftBool.{u + 2}.hom) ×ₘ
              𝟙 (nerve LiftedNatOp.{u})) ≫
          (nerveJoinIso (ULift.{u + 2} Bool) LiftedNatOp.{u}).inv
        = nerveMap (Join.inclRight (ULift.{u + 2} Bool) LiftedNatOp.{u}) := by
          have hNat : simplicialJoinInr (Δ[0] : SSet.{u + 2}) (nerve LiftedNatOp.{u}) ≫
              simplicialJoinBifunctor.map
                ((stdSimplex.δ (1 : Fin 2) ≫ deltaOneIsoNerveULiftBool.{u + 2}.hom) ×ₘ
                  𝟙 (nerve LiftedNatOp.{u})) =
              simplicialJoinInr (nerve (ULift.{u + 2} Bool)) (nerve LiftedNatOp.{u}) :=
            (simplicialJoinInr_naturality _ _).trans (Category.id_comp _)
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (nerveJoinIso (ULift.{u + 2} Bool) LiftedNatOp.{u}).inv) hNat).trans
              (LeanFormalizations.Quasicategories.nerveJoinIso_inr
                (ULift.{u + 2} Bool) LiftedNatOp.{u}))
      _ = nerveMap (OrdinaryLeftCone.incl LiftedNatOp.{u}) ≫ nerveMap embed0 :=
          (nerveMap_comp_functor (OrdinaryLeftCone.incl LiftedNatOp.{u}) embed0).symm
      _ = simplicialLeftConeDiagram.app (nerve LiftedNatOp.{u}) ≫
            nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u}) ≫ nerveMap embed0 := by
          rw [← Category.assoc, simplicialLeftConeDiagram_nerveLeftCone]

private theorem towerOverObj_slice_true {F : ℕᵒᵖ ⥤ SSet.{u + 1}} (c : Cone F)
    (hQ : ∀ n : ℕ, (F.obj (op n)).Quasicategory) (hPtQ : c.pt.Quasicategory)
    {Z : SSet.{u + 1}} (hZQ : Z.Quasicategory) (h : Z ⟶ c.pt) :
    simplicialJoinBifunctor.map
        ((stdSimplex.δ (0 : Fin 2) ≫ deltaOneIsoNerveULiftBool.{u + 2}.hom) ×ₘ
          𝟙 (nerve LiftedNatOp.{u})) ≫
      (nerveJoinIso (ULift.{u + 2} Bool) LiftedNatOp.{u}).inv ≫
      nerveMap (towerOverObj c hQ hPtQ hZQ h) =
      nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u}) ≫
        nerveMap (largeCatInfinityTowerFunctor c hQ hPtQ) := by
  let embed1 : OrdinaryLeftCone LiftedNatOp.{u} ⥤ Join (ULift.{u + 2} Bool) LiftedNatOp.{u} :=
    Join.mapPair ((Functor.const _).obj (ULift.up true)) (𝟭 LiftedNatOp.{u})
  have hInc : embed1 ⋙ towerOverObj c hQ hPtQ hZQ h =
      largeCatInfinityTowerFunctor c hQ hPtQ := by
    refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun a b f ↦ ?_)
    · rcases a with (⟨_⟩ | x) <;> rfl
    · rcases a with (⟨a⟩ | x) <;> rcases b with (⟨b⟩ | y)
      · have ha : a = 0 := Subsingleton.elim a 0
        have hb : b = 0 := Subsingleton.elim b 0
        subst ha hb; rcases f with ⟨f⟩
        have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact forgetEnrichment_homPointEquiv_id ⟨c.pt, hPtQ⟩
      · have ha : a = 0 := Subsingleton.elim a 0; subst ha
        have hf : f = Join.edge (ULift.up 0) y := Subsingleton.elim _ _; subst hf
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
      · exact f.elim
      · rcases f with ⟨f⟩
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
  have hThinJoin : ∀ a b : Join (ULift.{u + 2} Bool) LiftedNatOp.{u}, Subsingleton (a ⟶ b) := by
    rintro (a | a) (b | b)
    · exact ⟨fun f g ↦ by rcases f with ⟨f⟩; rcases g with ⟨g⟩; congr 1; exact Subsingleton.elim _ _⟩
    · infer_instance
    · exact ⟨fun f _ ↦ f.elim⟩
    · exact ⟨fun f g ↦ by rcases f with ⟨f⟩; rcases g with ⟨g⟩; congr 1; exact Subsingleton.elim _ _⟩
  rw [← hInc, nerveMap_comp_functor, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ nerveMap (towerOverObj c hQ hPtQ hZQ h))
    (simplicialLeftCone_nerve_ext_of_thin hThinJoin ?_ ?_)
  · calc simplicialLeftConePoint.app (nerve LiftedNatOp.{u}) ≫
          simplicialJoinBifunctor.map
            ((stdSimplex.δ (0 : Fin 2) ≫ deltaOneIsoNerveULiftBool.{u + 2}.hom) ×ₘ
              𝟙 (nerve LiftedNatOp.{u})) ≫
          (nerveJoinIso (ULift.{u + 2} Bool) LiftedNatOp.{u}).inv
        = (stdSimplex.δ (0 : Fin 2) ≫ deltaOneIsoNerveULiftBool.{u + 2}.hom) ≫
            nerveMap (Join.inclLeft (ULift.{u + 2} Bool) LiftedNatOp.{u}) := by
          change simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map _ ≫ _ = _
          rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
          exact congrArg ((stdSimplex.δ (0 : Fin 2) ≫ deltaOneIsoNerveULiftBool.{u + 2}.hom) ≫ ·)
            (LeanFormalizations.Quasicategories.nerveJoinIso_inl (ULift.{u + 2} Bool) LiftedNatOp.{u})
      _ = nervePoint (OrdinaryLeftCone.apex LiftedNatOp.{u}) ≫ nerveMap embed1 := by
          apply SSet.yonedaEquiv.injective
          exact ComposableArrows.ext (fun i ↦ by fin_cases i; rfl)
            (fun j hj ↦ by change j < 0 at hj; omega)
      _ = simplicialLeftConePoint.app (nerve LiftedNatOp.{u}) ≫
            nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u}) ≫ nerveMap embed1 := by
          rw [← Category.assoc, simplicialLeftConePoint_nerveLeftCone]; rfl
  · calc simplicialLeftConeDiagram.app (nerve LiftedNatOp.{u}) ≫
          simplicialJoinBifunctor.map
            ((stdSimplex.δ (0 : Fin 2) ≫ deltaOneIsoNerveULiftBool.{u + 2}.hom) ×ₘ
              𝟙 (nerve LiftedNatOp.{u})) ≫
          (nerveJoinIso (ULift.{u + 2} Bool) LiftedNatOp.{u}).inv
        = nerveMap (Join.inclRight (ULift.{u + 2} Bool) LiftedNatOp.{u}) := by
          have hNat : simplicialJoinInr (Δ[0] : SSet.{u + 2}) (nerve LiftedNatOp.{u}) ≫
              simplicialJoinBifunctor.map
                ((stdSimplex.δ (0 : Fin 2) ≫ deltaOneIsoNerveULiftBool.{u + 2}.hom) ×ₘ
                  𝟙 (nerve LiftedNatOp.{u})) =
              simplicialJoinInr (nerve (ULift.{u + 2} Bool)) (nerve LiftedNatOp.{u}) :=
            (simplicialJoinInr_naturality _ _).trans (Category.id_comp _)
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (nerveJoinIso (ULift.{u + 2} Bool) LiftedNatOp.{u}).inv) hNat).trans
              (LeanFormalizations.Quasicategories.nerveJoinIso_inr
                (ULift.{u + 2} Bool) LiftedNatOp.{u}))
      _ = nerveMap (OrdinaryLeftCone.incl LiftedNatOp.{u}) ≫ nerveMap embed1 :=
          (nerveMap_comp_functor (OrdinaryLeftCone.incl LiftedNatOp.{u}) embed1).symm
      _ = simplicialLeftConeDiagram.app (nerve LiftedNatOp.{u}) ≫
            nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u}) ≫ nerveMap embed1 := by
          rw [← Category.assoc, simplicialLeftConeDiagram_nerveLeftCone]

private theorem simplicialOvercategoryPostcomp_app_zero_vertex {K X Y : SSet.{u}}
    (p : K ⟶ X) (q : X ⟶ Y) (f : simplicialLeftCone K ⟶ X)
    (hf : simplicialLeftConeDiagram.app K ≫ f = p)
    (hfq : simplicialLeftConeDiagram.app K ≫ (f ≫ q) = p ≫ q) :
    (simplicialOvercategoryPostcomp p q).app (op ⦋0⦌)
        ((simplicialOvercategoryVertexEquiv p).symm ⟨f, hf⟩) =
      (simplicialOvercategoryVertexEquiv (p ≫ q)).symm ⟨f ≫ q, hfq⟩ := by
  apply SSet.yonedaEquiv.symm.injective
  apply (simplicialOvercategoryHomEquiv (p ≫ q) Δ[0]).injective
  apply Subtype.ext
  have hY : SSet.yonedaEquiv.symm ((simplicialOvercategoryPostcomp p q).app (op ⦋0⦌)
      ((simplicialOvercategoryVertexEquiv p).symm ⟨f, hf⟩)) =
      SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨f, hf⟩) ≫
        simplicialOvercategoryPostcomp p q := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hY, simplicialOvercategoryHomEquiv_postcomp,
    ← simplicialOvercategoryVertexEquiv_apply_val,
    ← simplicialOvercategoryVertexEquiv_apply_val,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem towerOverObj_inl_edge {F : ℕᵒᵖ ⥤ SSet.{u + 1}} (c : Cone F)
    (hQ : ∀ n : ℕ, (F.obj (op n)).Quasicategory) (hPtQ : c.pt.Quasicategory)
    {Z : SSet.{u + 1}} (hZQ : Z.Quasicategory) (h : Z ⟶ c.pt) :
    SSet.yonedaEquiv (simplicialJoinInl (Δ[1] : SSet.{u + 2}) (nerve LiftedNatOp.{u}) ≫
        simplicialJoinBifunctor.map
          (deltaOneIsoNerveULiftBool.{u + 2}.hom ×ₘ 𝟙 (nerve LiftedNatOp.{u})) ≫
        (nerveJoinIso (ULift.{u + 2} Bool) LiftedNatOp.{u}).inv ≫
        nerveMap (towerOverObj c hQ hPtQ hZQ h) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})) =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv ⟨Z, hZQ⟩ ⟨c.pt, hPtQ⟩).symm h).val := by
  let overObj := towerOverObj c hQ hPtQ hZQ h
  let eFin2 := deltaOneIsoNerveULiftBool.{u + 2}
  have hJoinNerve : simplicialJoinInl (Δ[1] : SSet.{u + 2}) (nerve LiftedNatOp.{u}) ≫
      simplicialJoinBifunctor.map (eFin2.hom ×ₘ 𝟙 (nerve LiftedNatOp.{u})) ≫
      (nerveJoinIso (ULift.{u + 2} Bool) LiftedNatOp.{u}).inv ≫ nerveMap overObj =
      eFin2.hom ≫ nerveMap (Join.inclLeft (ULift.{u + 2} Bool) LiftedNatOp.{u} ⋙ overObj) := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc eFin2.hom]
    refine congrArg (eFin2.hom ≫ ·) ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ nerveMap overObj)
        (LeanFormalizations.Quasicategories.nerveJoinIso_inl
          (ULift.{u + 2} Bool) LiftedNatOp.{u})).trans
        (nerveMap_comp_functor (Join.inclLeft (ULift.{u + 2} Bool) LiftedNatOp.{u}) overObj).symm)
  have hMapEq : simplicialJoinInl (Δ[1] : SSet.{u + 2}) (nerve LiftedNatOp.{u}) ≫
      simplicialJoinBifunctor.map (eFin2.hom ×ₘ 𝟙 (nerve LiftedNatOp.{u})) ≫
      (nerveJoinIso (ULift.{u + 2} Bool) LiftedNatOp.{u}).inv ≫
      nerveMap overObj ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) =
      eFin2.hom ≫ nerveMap (Join.inclLeft (ULift.{u + 2} Bool) LiftedNatOp.{u} ⋙ overObj) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) := by
    calc _ = (simplicialJoinInl (Δ[1] : SSet.{u + 2}) (nerve LiftedNatOp.{u}) ≫
              simplicialJoinBifunctor.map (eFin2.hom ×ₘ 𝟙 (nerve LiftedNatOp.{u})) ≫
              (nerveJoinIso (ULift.{u + 2} Bool) LiftedNatOp.{u}).inv ≫ nerveMap overObj) ≫
              ordinaryToSimplicialNerve
                (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) := by
            simp only [Category.assoc]
         _ = _ := by rw [hJoinNerve, Category.assoc]
  rw [hMapEq]
  let fBool : (ULift.up false : ULift.{u + 2} Bool) ⟶ ULift.up true :=
    homOfLE (ULift.up_le.2 (by decide : false ≤ true))
  have hArr : eFin2.hom.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 2}))) =
      ComposableArrows.mk₁ fBool :=
    ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _)
  rw [SSet.yonedaEquiv_comp]
  change (nerveMap (Join.inclLeft _ _ ⋙ overObj) ≫ ordinaryToSimplicialNerve _).app (op ⦋1⦌)
    (eFin2.hom.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))) = _
  rw [hArr]
  exact ordinaryToSimplicialNerve_catInfinity_edge (Join.inclLeft _ _ ⋙ overObj) fBool h rfl

private theorem exists_tower_overcategory_edgeH {F : ℕᵒᵖ ⥤ SSet.{u + 1}} (c : Cone F)
    (hQ : ∀ n : ℕ, (F.obj (op n)).Quasicategory) (hPtQ : c.pt.Quasicategory)
    {dPrL : nerve LiftedNatOp.{u} ⟶ prL.{u}}
    (hdPrL : dPrL ≫ prL.{u}.ι =
      nerveMap (OrdinaryLeftCone.incl LiftedNatOp.{u} ⋙
          largeCatInfinityTowerFunctor c hQ hPtQ) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
    {Z : SSet.{u + 1}} (hZQ : Z.Quasicategory) (h : Z ⟶ c.pt)
    {qZPrL : simplicialLeftCone (nerve LiftedNatOp.{u}) ⟶ prL.{u}}
    (hqZPrL : qZPrL ≫ prL.{u}.ι =
      nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u}) ≫
        nerveMap (largeCatInfinityTowerFunctor (c.extend h) hQ hZQ) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
    (hqZBaseCat : simplicialLeftConeDiagram.app (nerve LiftedNatOp.{u}) ≫ (qZPrL ≫ prL.{u}.ι) =
      dPrL ≫ prL.{u}.ι)
    (hStrictBase : simplicialLeftConeDiagram.app (nerve LiftedNatOp.{u}) ≫
      largeCatInfinityTowerCone c hQ hPtQ = dPrL ≫ prL.{u}.ι) :
    ∃ edgeH : Edge
        ((simplicialOvercategoryVertexEquiv (dPrL ≫ prL.{u}.ι)).symm ⟨qZPrL ≫ prL.{u}.ι, hqZBaseCat⟩)
        ((simplicialOvercategoryVertexEquiv (dPrL ≫ prL.{u}.ι)).symm
          ⟨largeCatInfinityTowerCone c hQ hPtQ, hStrictBase⟩),
      (simplicialOvercategoryProjection (dPrL ≫ prL.{u}.ι)).app (op ⦋1⦌) edgeH.edge =
        SSet.yonedaEquiv ((catInfinity.edgeEquiv ⟨Z, hZQ⟩ ⟨c.pt, hPtQ⟩).symm h).val := by
  let G := largeCatInfinityTowerFunctor c hQ hPtQ
  let overObj := towerOverObj c hQ hPtQ hZQ h
  let eFin2 := deltaOneIsoNerveULiftBool.{u + 2}
  let jMap : simplicialJoin (Δ[1] : SSet.{u + 2}) (nerve LiftedNatOp.{u}) ⟶
      largeCatInfinity.{u} :=
    simplicialJoinBifunctor.map (eFin2.hom ×ₘ 𝟙 _) ≫
      (nerveJoinIso (ULift.{u + 2} Bool) LiftedNatOp.{u}).inv ≫
      nerveMap overObj ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
  have hjMapBase : simplicialJoinInr (Δ[1] : SSet.{u + 2}) (nerve LiftedNatOp.{u}) ≫ jMap =
      dPrL ≫ prL.{u}.ι := by
    rw [hdPrL]
    dsimp only [jMap]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality,
      Category.id_comp]
    refine congrArg (· ≫ ordinaryToSimplicialNerve _) ?_
    have hInr := LeanFormalizations.Quasicategories.nerveJoinIso_inr
      (ULift.{u + 2} Bool) LiftedNatOp.{u}
    change (LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
        (LeanFormalizations.Quasicategories.nerveJoinIso _ _).inv) ≫ _ = _
    rw [hInr, ← nerveMap_comp_functor]
    rfl
  let edgeHMap : (Δ[1] : SSet.{u + 2}) ⟶ simplicialOvercategory (dPrL ≫ prL.{u}.ι) :=
    (simplicialOvercategoryHomEquiv (dPrL ≫ prL.{u}.ι) Δ[1]).symm ⟨jMap, hjMapBase⟩
  let zCat := (simplicialOvercategoryVertexEquiv (dPrL ≫ prL.{u}.ι)).symm
    ⟨qZPrL ≫ prL.{u}.ι, hqZBaseCat⟩
  let c₂ := (simplicialOvercategoryVertexEquiv (dPrL ≫ prL.{u}.ι)).symm
    ⟨largeCatInfinityTowerCone c hQ hPtQ, hStrictBase⟩
  have heH0 : stdSimplex.δ (1 : Fin 2) ≫ edgeHMap = SSet.yonedaEquiv.symm zCat := by
    apply (simplicialOvercategoryHomEquiv (dPrL ≫ prL.{u}.ι) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality]
    dsimp only [edgeHMap]
    rw [Equiv.apply_symm_apply, ← simplicialOvercategoryVertexEquiv_apply_val]
    dsimp only [zCat]
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [hqZPrL]
    dsimp only [jMap]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Functor.map_comp]
    have hPair0 : (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (nerve LiftedNatOp.{u})) ≫
        (eFin2.hom ×ₘ 𝟙 (nerve LiftedNatOp.{u})) =
        (stdSimplex.δ (1 : Fin 2) ≫ eFin2.hom) ×ₘ 𝟙 (nerve LiftedNatOp.{u}) :=
      Prod.ext rfl (Category.id_comp _)
    rw [hPair0, ← Category.assoc (nerveLeftCone _)]
    refine congrArg (· ≫ ordinaryToSimplicialNerve _) ?_
    rw [Category.assoc]
    exact towerOverObj_slice_false c hQ hPtQ hZQ h
  have heH1 : stdSimplex.δ (0 : Fin 2) ≫ edgeHMap = SSet.yonedaEquiv.symm c₂ := by
    apply (simplicialOvercategoryHomEquiv (dPrL ≫ prL.{u}.ι) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality]
    dsimp only [edgeHMap]
    rw [Equiv.apply_symm_apply, ← simplicialOvercategoryVertexEquiv_apply_val]
    dsimp only [c₂]
    rw [Equiv.apply_symm_apply]
    change simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫
        simplicialJoinBifunctor.map (eFin2.hom ×ₘ 𝟙 _) ≫
        (nerveJoinIso (ULift.{u + 2} Bool) LiftedNatOp.{u}).inv ≫
        nerveMap overObj ≫ ordinaryToSimplicialNerve _ =
      nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u}) ≫ nerveMap G ≫
        ordinaryToSimplicialNerve _
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Functor.map_comp]
    have hPair1 : (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (nerve LiftedNatOp.{u})) ≫
        (eFin2.hom ×ₘ 𝟙 (nerve LiftedNatOp.{u})) =
        (stdSimplex.δ (0 : Fin 2) ≫ eFin2.hom) ×ₘ 𝟙 (nerve LiftedNatOp.{u}) :=
      Prod.ext rfl (Category.id_comp _)
    rw [hPair1, ← Category.assoc (nerveLeftCone _)]
    refine congrArg (· ≫ ordinaryToSimplicialNerve _) ?_
    rw [Category.assoc]
    exact towerOverObj_slice_true c hQ hPtQ hZQ h
  let edgeH : Edge zCat c₂ := Edge.mk (SSet.yonedaEquiv edgeHMap)
    (by rw [delta_yonedaEquiv, heH0, Equiv.apply_symm_apply])
    (by rw [delta_yonedaEquiv, heH1, Equiv.apply_symm_apply])
  refine ⟨edgeH, ?_⟩
  have hFac : SSet.yonedaEquiv.symm edgeH.edge ≫
      simplicialOvercategoryProjection (dPrL ≫ prL.{u}.ι) =
      simplicialJoinInl (Δ[1] : SSet.{u + 2}) (nerve LiftedNatOp.{u}) ≫ jMap := by
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv edgeHMap) ≫ _ = _
    rw [Equiv.symm_apply_apply, simplicialOvercategoryProjection_homEquiv]
    dsimp only [edgeHMap]
    rw [Equiv.apply_symm_apply]
  have h1 := congrArg SSet.yonedaEquiv hFac
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
  exact h1.trans (towerOverObj_inl_edge c hQ hPtQ hZQ h)

private theorem exists_prL_overcategory_iso_edge {K : SSet.{u + 2}} {dPrL : K ⟶ prL.{u}}
    {qL : simplicialLeftCone K ⟶ prL.{u}}
    (hqBaseCat : simplicialLeftConeDiagram.app K ≫ (qL ≫ prL.{u}.ι) = dPrL ≫ prL.{u}.ι)
    {c₂ : (simplicialOvercategory (dPrL ≫ prL.{u}.ι)) _⦋0⦌}
    (eIso12 : HomotopyCategory.mk
        ((simplicialOvercategoryVertexEquiv (dPrL ≫ prL.{u}.ι)).symm ⟨qL ≫ prL.{u}.ι, hqBaseCat⟩) ≅
      HomotopyCategory.mk c₂) :
    prLHomotopyHom.{u, u + 1}
      ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (dPrL ≫ prL.{u}.ι))).map
        eIso12.hom) := by
  let c₁ := (simplicialOvercategoryVertexEquiv (dPrL ≫ prL.{u}.ι)).symm ⟨qL ≫ prL.{u}.ι, hqBaseCat⟩
  let apexF := SSet.mapHomotopyCategory (simplicialOvercategoryProjection (dPrL ≫ prL.{u}.ι))
  obtain ⟨e12, he12⟩ := exists_edge_of_homotopyCategory_hom (apexF.map eIso12.hom)
  have hSrc1 : IsPresentableQuasicategory.{u, u + 1}
      (catInfinityEdgeSource (SSet.yonedaEquiv.symm e12.edge)).1 := by
    have hSrcEq : catInfinityEdgeSource (SSet.yonedaEquiv.symm e12.edge) =
        catInfinity.vertexEquiv
          ((simplicialOvercategoryProjection (dPrL ≫ prL.{u}.ι)).app (op ⦋0⦌) c₁) := by
      change catInfinity.vertexEquiv (SSet.yonedaEquiv (edgeEndpointPoint _ 0)) = _
      rw [edgeEndpointPoint_zero]
      have hδ : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e12.edge) =
          (largeCatInfinity.{u}).δ (1 : Fin 2) e12.edge := by
        change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ _) = _
        rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; rfl
      rw [hδ, e12.src_eq]; rfl
    rw [hSrcEq]
    apply (mem_prL_obj_zero_iff _).1
    rw [simplicialOvercategoryProjection_app_zero, Equiv.apply_symm_apply, ← Category.assoc,
      SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ qL)).property
  have hMem : e12.edge ∈ prL.{u}.obj (op ⦋1⦌) := by
    have h := mem_prL_of_isIso_source (SSet.yonedaEquiv.symm e12.edge)
      (isIso_homMk_of_edge_eq (he12 ▸ inferInstance) (Equiv.apply_symm_apply _ _).symm)
      hSrc1
    rwa [Equiv.apply_symm_apply] at h
  rw [← he12, prLHomotopyHom_homMk_iff]
  exact ((mem_prL_obj_one_iff _).1 (by rwa [Equiv.apply_symm_apply])).2.2

private theorem exists_prL_extend_tower_cone {F : ℕᵒᵖ ⥤ SSet.{u + 1}} (c : Cone F)
    (hObj : ∀ n : ℕ, (F.obj (op n)).Quasicategory ∧
      IsPresentableQuasicategory.{u, u + 1} (F.obj (op n)))
    (hPtQ : c.pt.Quasicategory)
    (hMorAll : ∀ {m n : ℕ} (h : m ≤ n), PreservesSmallColimits.{u, u + 1} (F.map (homOfLE h).op))
    {dPrL : nerve LiftedNatOp.{u} ⟶ prL.{u}}
    (hdPrL : dPrL ≫ prL.{u}.ι =
      nerveMap (OrdinaryLeftCone.incl LiftedNatOp.{u} ⋙
          largeCatInfinityTowerFunctor c (fun n ↦ (hObj n).1) hPtQ) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
    {Z : SSet.{u + 1}} (hZQ : Z.Quasicategory) (hZPres : IsPresentableQuasicategory.{u, u + 1} Z)
    (h : Z ⟶ c.pt) (hComp : ∀ n : ℕ, PreservesSmallColimits.{u, u + 1} (h ≫ c.π.app (op n))) :
    ∃ qZPrL : simplicialLeftCone (nerve LiftedNatOp.{u}) ⟶ prL.{u},
      qZPrL ≫ prL.{u}.ι =
        nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u}) ≫
          nerveMap (largeCatInfinityTowerFunctor (c.extend h) (fun n ↦ (hObj n).1) hZQ) ≫
          ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) ∧
      simplicialLeftConeDiagram.app (nerve LiftedNatOp.{u}) ≫ qZPrL = dPrL := by
  let hQ : ∀ n : ℕ, (F.obj (op n)).Quasicategory := fun n ↦ (hObj n).1
  let GZ := largeCatInfinityTowerFunctor (c.extend h) hQ hZQ
  have hGZObj : ∀ a : OrdinaryLeftCone LiftedNatOp.{u},
      IsPresentableQuasicategory.{u, u + 1} (GZ.obj a).1 := by
    rintro (x | x)
    · exact hZPres
    · exact (hObj x.unop.down).2
  have hGZMor : ∀ {a b : OrdinaryLeftCone LiftedNatOp.{u}} (g : a ⟶ b),
      ∃ k : (GZ.obj a).1 ⟶ (GZ.obj b).1,
        GZ.map g = (eHomEquiv SSet.{u + 2}).symm
          (catInfinity.homPointEquiv (GZ.obj a) (GZ.obj b) k) ∧
        PreservesSmallColimits.{u, u + 1} k := by
    rintro (⟨a⟩ | a) (⟨b⟩ | b) g
    · have ha : a = 0 := Subsingleton.elim a 0
      have hb : b = 0 := Subsingleton.elim b 0
      subst ha hb
      rcases g with ⟨g⟩
      have hg : g = 𝟙 (ULift.up (0 : Fin 1)) := Subsingleton.elim _ _
      subst hg
      exact ⟨𝟙 Z, (forgetEnrichment_homPointEquiv_id ⟨Z, hZQ⟩).symm, preservesSmallColimits_id Z⟩
    · exact ⟨h ≫ c.π.app (op b.unop.down), rfl, hComp b.unop.down⟩
    · exact g.elim
    · rcases g with ⟨g⟩
      exact ⟨F.map (homOfLE (X := ℕ) (show b.unop.down ≤ a.unop.down from
          ULift.up_le.1 (leOfHom g.unop))).op, rfl, hMorAll _⟩
  obtain ⟨qZPrL, hqZPrL⟩ := ordinaryDiagram_factors_prL GZ hGZObj hGZMor
    (nerveLeftCone (OrdinaryLeftCone.cone LiftedNatOp.{u}))
  refine ⟨qZPrL, hqZPrL, ?_⟩
  apply (cancel_mono prL.{u}.ι).1
  rw [Category.assoc, hqZPrL, hdPrL]
  rw [← Category.assoc, ← Category.assoc, simplicialLeftConeDiagram_nerveLeftCone,
    Category.assoc, ← Category.assoc (nerveMap _), ← nerveMap_comp_functor]
  rfl

private theorem preservesSmallColimits_of_prLHomotopyHom_edge {Z C : SSet.{u + 1}}
    (hZQ : Z.Quasicategory) (hZPres : IsPresentableQuasicategory.{u, u + 1} Z)
    (hCQ : C.Quasicategory) (hCPres : IsPresentableQuasicategory.{u, u + 1} C)
    (h : Z ⟶ C) {v₀ v₁ : (largeCatInfinity.{u}) _⦋0⦌} (e : Edge v₀ v₁)
    (heVal : e.edge = SSet.yonedaEquiv ((catInfinity.edgeEquiv ⟨Z, hZQ⟩ ⟨C, hCQ⟩).symm h).val)
    (hPrL : prLHomotopyHom.{u, u + 1} (HomotopyCategory.homMk e)) :
    PreservesSmallColimits.{u, u + 1} h := by
  rw [prLHomotopyHom_homMk_iff] at hPrL
  have hMemH : SSet.yonedaEquiv ((catInfinity.edgeEquiv ⟨Z, hZQ⟩ ⟨C, hCQ⟩).symm h).val ∈
      prL.{u}.obj (op ⦋1⦌) := by
    rw [← heVal]
    have hObjOne := (mem_prL_obj_one_iff (SSet.yonedaEquiv.symm e.edge)).2 ?_
    · rwa [Equiv.apply_symm_apply] at hObjOne
    · refine ⟨?_, ?_, hPrL⟩
      · have hS : catInfinityEdgeSource (SSet.yonedaEquiv.symm e.edge) = ⟨Z, hZQ⟩ := by
          change catInfinity.vertexEquiv (SSet.yonedaEquiv (edgeEndpointPoint _ 0)) = _
          rw [edgeEndpointPoint_zero, heVal, Equiv.symm_apply_apply]
          exact ((catInfinity.edgeEquiv ⟨Z, hZQ⟩ ⟨C, hCQ⟩).symm h).property.1
        rw [hS]; exact hZPres
      · have hT : catInfinityEdgeTarget (SSet.yonedaEquiv.symm e.edge) = ⟨C, hCQ⟩ := by
          change catInfinity.vertexEquiv (SSet.yonedaEquiv (edgeEndpointPoint _ 1)) = _
          rw [edgeEndpointPoint_one, heVal, Equiv.symm_apply_apply]
          exact ((catInfinity.edgeEquiv ⟨Z, hZQ⟩ ⟨C, hCQ⟩).symm h).property.2
        rw [hT]; exact hCPres
  intro K _ q hq
  exact ((mem_prL_edgeEquiv_symm_iff (C := ⟨Z, hZQ⟩) (D := ⟨C, hCQ⟩) h).1 hMemH).2.2 q hq

/-- Second half of the `prL` tower-limit clause: detection of small-colimit-preserving functors
`h : Z ⟶ c.pt`. -/
private theorem prL_tower_detect_preservesSmallColimits
    {F : ℕᵒᵖ ⥤ SSet.{u + 1}} {c : Cone F}
    (hObj : ∀ n : ℕ, (F.obj (op n)).Quasicategory ∧
      IsPresentableQuasicategory.{u, u + 1} (F.obj (op n)))
    (hPtQ : c.pt.Quasicategory) (hPtPres : IsPresentableQuasicategory.{u, u + 1} c.pt)
    (hMorAll : ∀ {m n : ℕ} (h : m ≤ n), PreservesSmallColimits.{u, u + 1} (F.map (homOfLE h).op))
    {dPrL : nerve LiftedNatOp.{u} ⟶ prL.{u}}
    (hdPrL : dPrL ≫ prL.{u}.ι =
      nerveMap (OrdinaryLeftCone.incl LiftedNatOp.{u} ⋙
          largeCatInfinityTowerFunctor c (fun n ↦ (hObj n).1) hPtQ) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
    {qL : simplicialLeftCone (nerve LiftedNatOp.{u}) ⟶ prL.{u}}
    (hqBase : simplicialLeftConeDiagram.app (nerve LiftedNatOp.{u}) ≫ qL = dPrL)
    (hqLim : IsLimitDiagram qL)
    (hqLimCat : IsLimitDiagram (qL ≫ prL.{u}.ι))
    (hStrictBase : simplicialLeftConeDiagram.app (nerve LiftedNatOp.{u}) ≫
      largeCatInfinityTowerCone c (fun n ↦ (hObj n).1) hPtQ = dPrL ≫ prL.{u}.ι)
    (hStrictLim : IsLimitDiagram (largeCatInfinityTowerCone c (fun n ↦ (hObj n).1) hPtQ))
    {Z : SSet.{u + 1}} (hZQ : Z.Quasicategory) (hZPres : IsPresentableQuasicategory.{u, u + 1} Z)
    (h : Z ⟶ c.pt) (hComp : ∀ n : ℕ, PreservesSmallColimits.{u, u + 1} (h ≫ c.π.app (op n))) :
    PreservesSmallColimits.{u, u + 1} h := by
  let hQ : ∀ n : ℕ, (F.obj (op n)).Quasicategory := fun n ↦ (hObj n).1
  let qStrict := largeCatInfinityTowerCone c hQ hPtQ
  have hqBaseCat : simplicialLeftConeDiagram.app (nerve LiftedNatOp.{u}) ≫ (qL ≫ prL.{u}.ι) =
      dPrL ≫ prL.{u}.ι := by
    rw [← Category.assoc, hqBase]
  let c₁ : (simplicialOvercategory (dPrL ≫ prL.{u}.ι)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv _).symm ⟨qL ≫ prL.{u}.ι, hqBaseCat⟩
  let c₂ : (simplicialOvercategory (dPrL ≫ prL.{u}.ι)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv _).symm ⟨qStrict, hStrictBase⟩
  have hFin₁ : IsFinal (simplicialOvercategory (dPrL ≫ prL.{u}.ι)) c₁ :=
    (isInfinityLimit_iff_isLimitDiagram _ c₁).2 (by rw [Equiv.apply_symm_apply]; exact hqLimCat)
  have hFin₂ : IsFinal (simplicialOvercategory (dPrL ≫ prL.{u}.ι)) c₂ :=
    (isInfinityLimit_iff_isLimitDiagram _ c₂).2 (by rw [Equiv.apply_symm_apply]; exact hStrictLim)
  obtain ⟨qZPrL, hqZPrL, hqZBase⟩ :=
    exists_prL_extend_tower_cone c hObj hPtQ hMorAll hdPrL hZQ hZPres h hComp
  let zVertex : (simplicialOvercategory dPrL) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv dPrL).symm ⟨qZPrL, hqZBase⟩
  let lVertex : (simplicialOvercategory dPrL) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv dPrL).symm ⟨qL, hqBase⟩
  have hFinL : IsFinal (simplicialOvercategory dPrL) lVertex :=
    (isInfinityLimit_iff_isLimitDiagram dPrL lVertex).2 (by rw [Equiv.apply_symm_apply]; exact hqLim)
  obtain ⟨tFinL⟩ := nonempty_isTerminal_of_isFinal hFinL
  obtain ⟨ePrL, _⟩ := exists_edge_of_homotopyCategory_hom (tFinL.from (HomotopyCategory.mk zVertex))
  have hqZBaseCat : simplicialLeftConeDiagram.app (nerve LiftedNatOp.{u}) ≫ (qZPrL ≫ prL.{u}.ι) =
      dPrL ≫ prL.{u}.ι := by
    rw [← Category.assoc, hqZBase]
  let zCat : (simplicialOvercategory (dPrL ≫ prL.{u}.ι)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv (dPrL ≫ prL.{u}.ι)).symm
      ⟨qZPrL ≫ prL.{u}.ι, hqZBaseCat⟩
  obtain ⟨edgeH, hEdgeHVal⟩ :=
    exists_tower_overcategory_edgeH c hQ hPtQ hdPrL hZQ h hqZPrL hqZBaseCat hStrictBase
  let postOver : simplicialOvercategory dPrL ⟶ simplicialOvercategory (dPrL ≫ prL.{u}.ι) :=
    simplicialOvercategoryPostcomp dPrL prL.{u}.ι
  have hPostZ : postOver.app (op ⦋0⦌) zVertex = zCat :=
    simplicialOvercategoryPostcomp_app_zero_vertex dPrL prL.{u}.ι qZPrL hqZBase hqZBaseCat
  have hPostL : postOver.app (op ⦋0⦌) lVertex = c₁ :=
    simplicialOvercategoryPostcomp_app_zero_vertex dPrL prL.{u}.ι qL hqBase hqBaseCat
  obtain ⟨eIso12⟩ := nonempty_iso_of_isFinal hFin₁ hFin₂
  obtain ⟨tFin₂⟩ := nonempty_isTerminal_of_isFinal hFin₂
  have hHomEq : HomotopyCategory.homMk edgeH =
      eqToHom (congrArg HomotopyCategory.mk hPostZ.symm) ≫
      (SSet.mapHomotopyCategory postOver).map (HomotopyCategory.homMk ePrL) ≫
      eqToHom (congrArg HomotopyCategory.mk hPostL) ≫ eIso12.hom :=
    tFin₂.hom_ext _ _
  let apexF := SSet.mapHomotopyCategory (simplicialOvercategoryProjection (dPrL ≫ prL.{u}.ι))
  have hApexEqHom := congrArg apexF.map hHomEq
  have hEPrLMem : (simplicialOvercategoryProjection (dPrL ≫ prL.{u}.ι)).app (op ⦋1⦌)
      (postOver.app (op ⦋1⦌) ePrL.edge) ∈ prL.{u}.obj (op ⦋1⦌) := by
    have hComm : postOver ≫ simplicialOvercategoryProjection (dPrL ≫ prL.{u}.ι) =
        simplicialOvercategoryProjection dPrL ≫ prL.{u}.ι :=
      simplicialOvercategoryPostcomp_projection dPrL prL.{u}.ι
    have hApp := congrArg (fun φ ↦ φ.app (op ⦋1⦌) ePrL.edge) hComm
    change (postOver ≫ simplicialOvercategoryProjection (dPrL ≫ prL.{u}.ι)).app (op ⦋1⦌)
        ePrL.edge ∈ prL.{u}.obj (op ⦋1⦌)
    rw [hApp]
    exact ((simplicialOvercategoryProjection dPrL).app (op ⦋1⦌) ePrL.edge).property
  have hPrLHom1 : prLHomotopyHom.{u, u + 1}
      (apexF.map ((SSet.mapHomotopyCategory postOver).map (HomotopyCategory.homMk ePrL))) := by
    dsimp only [apexF]
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk, prLHomotopyHom_homMk_iff]
    exact ((mem_prL_obj_one_iff _).1 (by rwa [Equiv.apply_symm_apply])).2.2
  have hPrLHom2 : prLHomotopyHom.{u, u + 1} (apexF.map eIso12.hom) :=
    exists_prL_overcategory_iso_edge hqBaseCat eIso12
  have hPrLHomComp : prLHomotopyHom.{u, u + 1} (apexF.map (HomotopyCategory.homMk edgeH)) := by
    rw [hApexEqHom, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      eqToHom_map, eqToHom_map]
    have hEq1 : ∀ {a b c : (largeCatInfinity.{u}).HomotopyCategory} (hab : a = b) (m : b ⟶ c),
        prLHomotopyHom.{u, u + 1} m → prLHomotopyHom.{u, u + 1} (eqToHom hab ≫ m) := by
      rintro _ _ _ rfl _ hm; simpa using hm
    exact hEq1 _ _ (prLHomotopyHom_comp hPrLHom1 (hEq1 _ _ hPrLHom2))
  dsimp only [apexF] at hPrLHomComp
  rw [mapHomotopyCategory_map_homMk] at hPrLHomComp
  intro K _ q hq
  exact preservesSmallColimits_of_prLHomotopyHom_edge hZQ hZPres hPtQ hPtPres h
    (edgeH.map (simplicialOvercategoryProjection (dPrL ≫ prL.{u}.ι))) hEdgeHVal hPrLHomComp q hq

/-- The `prL` tower-limit clause derived from HTT Proposition 5.5.3.13 and
`isLimitDiagram_largeCatInfinityTowerCone`. -/
private theorem prL_tower
    {F : ℕᵒᵖ ⥤ SSet.{u + 1}} {c : Cone F} (hc : IsLimit c)
    (hObj : ∀ n : ℕ, (F.obj (op n)).Quasicategory ∧
      IsPresentableQuasicategory.{u, u + 1} (F.obj (op n)))
    (hFib : ∀ n : ℕ, categoricalFibrations (F.map (homOfLE (Nat.le_succ n)).op))
    (hMor : ∀ n : ℕ, PreservesSmallColimits.{u, u + 1} (F.map (homOfLE (Nat.le_succ n)).op)) :
    (c.pt.Quasicategory ∧ IsPresentableQuasicategory.{u, u + 1} c.pt) ∧
      (∀ n : ℕ, PreservesSmallColimits.{u, u + 1} (c.π.app (op n))) ∧
      ∀ {Z : SSet.{u + 1}}, (Z.Quasicategory ∧ IsPresentableQuasicategory.{u, u + 1} Z) →
        ∀ h : Z ⟶ c.pt,
          PreservesSmallColimits.{u, u + 1} h ↔
            ∀ n : ℕ, PreservesSmallColimits.{u, u + 1} (h ≫ c.π.app (op n)) := by
  have hQ : ∀ n : ℕ, (F.obj (op n)).Quasicategory := fun n ↦ (hObj n).1
  have hPtQ : c.pt.Quasicategory := by
    let : (F.obj (op 0)).Quasicategory := hQ 0
    let : InnerFibration (c.π.app (op 0)) :=
      ((quasicategoryIsofibrations_iff _).1
        ((categoricalFibrations_iff_quasicategoryIsofibrations _).1
          (categoricalFibrations_tower_proj_zero hc hFib))).1
    exact quasicategory_of_innerFibration (c.π.app (op 0))
  have hMorAll : ∀ {m n : ℕ} (h : m ≤ n), PreservesSmallColimits.{u, u + 1} (F.map (homOfLE h).op) := by
    intro m n h
    induction h with
    | refl =>
      intro K _ q hq
      have : (homOfLE (le_refl m)).op = 𝟙 (op m) := rfl
      rw [this, CategoryTheory.Functor.map_id]
      exact preservesSmallColimits_id _ q hq
    | @step k hmk ih =>
      intro K _ q hq
      have hComp : (homOfLE (Nat.le_succ_of_le hmk)).op =
          (homOfLE (Nat.le_succ k)).op ≫ (homOfLE hmk).op := rfl
      rw [hComp, CategoryTheory.Functor.map_comp]
      exact preservesSmallColimits_comp (hMor k) ih q hq
  let G := largeCatInfinityTowerFunctor c hQ hPtQ
  let GBase := OrdinaryLeftCone.incl LiftedNatOp.{u} ⋙ G
  have hBaseObj : ∀ x : LiftedNatOp.{u}, IsPresentableQuasicategory.{u, u + 1} (GBase.obj x).1 :=
    fun x ↦ (hObj x.unop.down).2
  have hBaseMor : ∀ {a b : LiftedNatOp.{u}} (g : a ⟶ b),
      ∃ k : (GBase.obj a).1 ⟶ (GBase.obj b).1,
        GBase.map g = (eHomEquiv SSet.{u + 2}).symm
          (catInfinity.homPointEquiv (GBase.obj a) (GBase.obj b) k) ∧
        PreservesSmallColimits.{u, u + 1} k := fun {a b} g ↦
    ⟨F.map (homOfLE (X := ℕ) (show b.unop.down ≤ a.unop.down from
        ULift.up_le.1 (leOfHom g.unop))).op, rfl, hMorAll _⟩
  obtain ⟨dPrL, hdPrL⟩ := ordinaryDiagram_factors_prL GBase hBaseObj hBaseMor (𝟙 (nerve LiftedNatOp.{u}))
  rw [Category.id_comp] at hdPrL
  let qStrict := largeCatInfinityTowerCone c hQ hPtQ
  have hStrictLim : IsLimitDiagram qStrict :=
    isLimitDiagram_largeCatInfinityTowerCone hc hQ hFib hPtQ
  have hStrictBase : simplicialLeftConeDiagram.app (nerve LiftedNatOp.{u}) ≫ qStrict =
      dPrL ≫ prL.{u}.ι := by
    rw [hdPrL]
    dsimp only [qStrict, largeCatInfinityTowerCone]
    rw [← Category.assoc, ← Category.assoc, simplicialLeftConeDiagram_nerveLeftCone,
      Category.assoc, ← Category.assoc (nerveMap _), ← nerveMap_comp_functor]
  have hSmallNat : FunctorToTypes.Small.{u} (nerve LiftedNatOp.{u}) := by
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ n =>
      change Small.{u} (ComposableArrows LiftedNatOp.{u} n)
      exact small_of_injective (β := Fin (n + 1) → ULift.{u} ℕ)
        (f := fun (x : ComposableArrows LiftedNatOp.{u} n) (i : Fin (n + 1)) ↦
          ULift.up.{u} (x.obj i).unop.down) fun x y h ↦
        ComposableArrows.ext
          (fun i ↦ Opposite.unop_injective (ULift.ext (ULift.up.inj (congrFun h i))))
          (by subsingleton)
  -- Apex of `qStrict` is `c.pt`, so `c.pt` is presentable by Proposition 5.5.3.13!
  have hApexEq : catInfinity.vertexEquiv
      (SSet.yonedaEquiv (simplicialLeftConePoint.app (nerve LiftedNatOp.{u}) ≫ qStrict)) =
      ⟨c.pt, hPtQ⟩ := by
    dsimp only [qStrict, largeCatInfinityTowerCone]
    rw [← Category.assoc, ← Category.assoc, simplicialLeftConePoint_nerveLeftCone]
    exact (coherentNerveVertexEquiv_eval _).trans
      (ordinaryChainSimplex_obj ((nerveMap G).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
  have hPtPres : IsPresentableQuasicategory.{u, u + 1} c.pt := by
    have h := isPresentableQuasicategory_limitApex_of_prL_diagram dPrL qStrict
      hStrictBase hStrictLim
    rwa [hApexEq] at h
  -- Extract a limit cone `qL` in `prL.{u}` over `dPrL`, preserved by `prL.{u}.ι`.
  obtain ⟨qL, hqBase, hqLim⟩ := admitsSmallLimitsOfSize_prL.{u} dPrL
  have hqLimCat : IsLimitDiagram (qL ≫ prL.{u}.ι) :=
    preservesSmallLimitsOfSize_prL_ι.{u} qL hqLim
  -- Compare `qL ≫ prL.{u}.ι` and `qStrict` in `simplicialOvercategory (dPrL ≫ prL.{u}.ι)`.
  have hqBaseCat : simplicialLeftConeDiagram.app (nerve LiftedNatOp.{u}) ≫ (qL ≫ prL.{u}.ι) =
      dPrL ≫ prL.{u}.ι := by
    rw [← Category.assoc, hqBase]
  let c₁ : (simplicialOvercategory (dPrL ≫ prL.{u}.ι)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv _).symm ⟨qL ≫ prL.{u}.ι, hqBaseCat⟩
  let c₂ : (simplicialOvercategory (dPrL ≫ prL.{u}.ι)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv _).symm ⟨qStrict, hStrictBase⟩
  have hFin₁ : IsFinal (simplicialOvercategory (dPrL ≫ prL.{u}.ι)) c₁ :=
    (isInfinityLimit_iff_isLimitDiagram _ c₁).2 (by rw [Equiv.apply_symm_apply]; exact hqLimCat)
  have hFin₂ : IsFinal (simplicialOvercategory (dPrL ≫ prL.{u}.ι)) c₂ :=
    (isInfinityLimit_iff_isLimitDiagram _ c₂).2 (by rw [Equiv.apply_symm_apply]; exact hStrictLim)
  have hProjCol (n : ℕ) : PreservesSmallColimits.{u, u + 1} (c.π.app (op n)) :=
    prL_tower_proj_preservesSmallColimits hQ hPtQ hPtPres rfl hqBase hqLimCat hStrictBase hStrictLim
      hApexEq n
  refine ⟨⟨hPtQ, hPtPres⟩, hProjCol, fun {Z} ⟨hZQ, hZPres⟩ h ↦ ⟨fun hh n ↦
    preservesSmallColimits_comp hh (hProjCol n), fun hComp ↦
      prL_tower_detect_preservesSmallColimits hObj hPtQ hPtPres hMorAll hdPrL hqBase hqLim
        hqLimCat hStrictBase hStrictLim hZQ hZPres h hComp⟩⟩

/-- **`Pr^L` as a `LimitClosedCatSubcategory.{u, u + 1}`** (for HTT Proposition 5.4.7.11 and
HTT Corollary 5.5.3.14). -/
def prLLimitClosedCatSubcategory :
    LimitClosedCatSubcategory.{u, u + 1} where
  Obj X := X.Quasicategory ∧ IsPresentableQuasicategory.{u, u + 1} X
  Mor {X Y} f := X.Quasicategory ∧ Y.Quasicategory ∧ PreservesSmallColimits.{u, u + 1} f
  quasicategory_of_obj h := h.1
  mor_id hX := ⟨hX.1, hX.1, preservesSmallColimits_id _⟩
  mor_comp hf hg := ⟨hf.1, hg.2.1, preservesSmallColimits_comp hf.2.2 hg.2.2⟩
  obj_of_categoricalEquivalence f hX hYQ hf := by
    let := hX.1
    exact ⟨hYQ, (isPresentableQuasicategory_iff_of_categoricalEquivalences hf).1 hX.2⟩
  mor_of_categoricalEquivalence f hX hY hf := by
    let := hX.1; let := hY.1
    exact ⟨hX.1, hY.1, preservesSmallColimits_of_categoricalEquivalences hf⟩
  mor_congr {X Y f g} hfg hf := by
    let : Y.Quasicategory := hf.2.1
    have hHom : AreHomotopic f g := (areHomotopic_iff_functionSpaceIsoClass_eq f g).2 hfg
    exact ⟨hf.1, hf.2.1, (preservesSmallColimits_iff_of_areHomotopic hHom).1 hf.2.2⟩
  product {I} _ D c hc hD := by
    let : ∀ i, (D i).Quasicategory := fun i ↦ (hD i).1
    let e : c.pt ≅ ∏ᶜ D := hc.conePointUniqueUpToIso (limit.isLimit _)
    have heπ (i : I) : e.hom ≫ Pi.π D i = c.proj i :=
      hc.conePointUniqueUpToIso_hom_comp (limit.isLimit _) ⟨i⟩
    have hPiQ : (∏ᶜ D).Quasicategory := quasicategory_pi_of_factors (fun i ↦ (hD i).1)
    have hPtQ : c.pt.Quasicategory := quasicategory_of_iso e.symm
    have hPiP : IsPresentableQuasicategory.{u, u + 1} (∏ᶜ D) :=
      HigherToposTheory.isPresentableQuasicategory_pi_of_small (fun i ↦ (hD i).2)
    have hPtP : IsPresentableQuasicategory.{u, u + 1} c.pt :=
      (isPresentableQuasicategory_iff_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso e.inv)).1 hPiP
    refine ⟨⟨hPtQ, hPtP⟩, fun i ↦ ⟨hPtQ, (hD i).1, ?_⟩, fun {Z} hZ f ↦ ?_⟩
    · rw [← heπ i]
      exact preservesSmallColimits_comp
        (preservesSmallColimits_of_categoricalEquivalences (categoricalEquivalences.of_isIso e.hom))
        (preservesSmallColimits_pi_proj D i)
    · have hIso : PreservesSmallColimits.{u, u + 1} f ↔
          PreservesSmallColimits.{u, u + 1} (f ≫ e.hom) :=
        ⟨fun hf ↦ preservesSmallColimits_comp hf
            (preservesSmallColimits_of_categoricalEquivalences
              (categoricalEquivalences.of_isIso e.hom)),
         fun hf K _ q hq ↦ by
           have h1 := preservesSmallColimits_comp hf
             (preservesSmallColimits_of_categoricalEquivalences
               (categoricalEquivalences.of_isIso e.inv)) q hq
           rwa [Category.assoc f e.hom e.inv, e.hom_inv_id, Category.comp_id] at h1⟩
      constructor
      · intro hf i
        exact ⟨hZ.1, (hD i).1, ((preservesSmallColimits_into_pi_iff D (f ≫ e.hom)).1
          (hIso.1 hf.2.2) i |> fun h' ↦ by rwa [Category.assoc, heπ i] at h')⟩
      · intro hf
        refine ⟨hZ.1, hPtQ, hIso.2 ((preservesSmallColimits_into_pi_iff D (f ≫ e.hom)).2 fun i ↦ ?_)⟩
        rw [Category.assoc, heπ i]
        exact (hf i).2.2
  pullback {P A B Q fst snd f g} hpb hg hA hB hQ hfC hgC := by
    let := hA.1; let := hB.1; let := hQ.1
    have hPQ : P.Quasicategory := quasicategory_of_isPullback_categoricalFibration hpb.flip hg
    have hPP : IsPresentableQuasicategory.{u, u + 1} P :=
      isPresentableQuasicategory_of_isPullback_categoricalFibration.{u, u + 1}
        hpb.flip hg hB.2 hA.2 hQ.2 hgC.2.2 hfC.2.2
    obtain ⟨hFstC, hSndC⟩ :=
      preservesSmallColimits_projections_of_isPullback_categoricalFibration
        hpb.flip hg hB.2.2 hA.2.2 hgC.2.2 hfC.2.2
    refine ⟨⟨hPQ, hPP⟩, ⟨hPQ, hA.1, hFstC⟩, ⟨hPQ, hB.1, hSndC⟩, fun {Z} hZ h ↦ ?_⟩
    have hDet := preservesSmallColimits_iff_of_isPullback_categoricalFibration
      hpb.flip hg hB.2.2 hA.2.2 hgC.2.2 hfC.2.2 h
    exact ⟨fun hh ↦ ⟨⟨hZ.1, hA.1, (hDet.1 hh.2.2).1⟩, ⟨hZ.1, hB.1, (hDet.1 hh.2.2).2⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hZ.1, hPQ, hDet.2 ⟨h1.2.2, h2.2.2⟩⟩⟩
  tower {F c} hc hObj hFib hMor := by
    obtain ⟨hPt, hProj, hDet⟩ :=
      prL_tower hc hObj hFib (fun n ↦ (hMor n).2.2)
    exact ⟨hPt, fun n ↦ ⟨hPt.1, (hObj n).1, hProj n⟩, fun {Z} hZ h ↦
      ⟨fun hh n ↦ ⟨hZ.1, (hObj n).1, (hDet hZ h).1 hh.2.2 n⟩,
       fun hh ↦ ⟨hZ.1, hPt.1, (hDet hZ h).2 (fun n ↦ (hh n).2.2)⟩⟩⟩
  obj_arrow {X} hX := by
    let := hX.1
    exact ⟨functorSimplicialSet_quasicategory (Δ[1] : SSet.{u + 1}) X,
      hX.2.finitePosetDiagrams (ULift.{u} (Fin 2)) (stdSimplexIsoULiftNerve 1)⟩
  mor_arrow_iff {X Y} hX hY f := by
    let := hY.1
    let : ((ihom (Δ[1] : SSet.{u + 1})).obj Y).Quasicategory :=
      functorSimplicialSet_quasicategory (Δ[1] : SSet.{u + 1}) Y
    have hEvalEq (v : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :
        arrowEvaluation v Y = evalAtVertex (SSet.yonedaEquiv v) Y := by
      have hv : v = SSet.const (SSet.yonedaEquiv v) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      dsimp only [arrowEvaluation, evalAtVertex]
      rw [hv]
      rfl
    constructor
    · intro hf v
      refine ⟨hX.1, hY.1, fun {K} _ q hq ↦ ?_⟩
      have : FunctorToTypes.Small.{u} ((𝟭 SSet.{u + 1}).obj K) :=
        inferInstanceAs (FunctorToTypes.Small.{u} K)
      change IsColimitDiagram (q ≫ f ≫ arrowEvaluation v Y)
      rw [hEvalEq v, ← Category.assoc]
      exact (isColimitDiagram_functorSimplicialSet_iff (q ≫ f)
        (fun s ↦ hY.2.2 (simplicialRightConeDiagram.app K ≫ q ≫ f ≫ evalAtVertex s Y))).1
        (hf.2.2 q hq) (SSet.yonedaEquiv v)
    · intro hf
      refine ⟨hX.1, inferInstance, fun {K} _ q hq ↦ ?_⟩
      have : FunctorToTypes.Small.{u} ((𝟭 SSet.{u + 1}).obj K) :=
        inferInstanceAs (FunctorToTypes.Small.{u} K)
      refine (isColimitDiagram_functorSimplicialSet_iff (q ≫ f)
        (fun s ↦ hY.2.2 (simplicialRightConeDiagram.app K ≫ q ≫ f ≫ evalAtVertex s Y))).2
        fun s ↦ ?_
      have hEv : evalAtVertex s Y = arrowEvaluation (SSet.yonedaEquiv.symm s) Y := by
        rw [hEvalEq (SSet.yonedaEquiv.symm s), Equiv.apply_symm_apply]
      rw [hEv, Category.assoc]
      exact (hf (SSet.yonedaEquiv.symm s)).2.2 q hq

private theorem sectionOfVertex_eq_strictSectionVertexEquiv {X S : SSet.{v}}
    (p : X ⟶ S) (σ : (sectionSpace p (𝟙 S)) _⦋0⦌) :
    sectionOfVertex p σ = (PointwiseKanExtension.strictSectionVertexEquiv p (𝟙 S) σ).val := by
  have hParam := PointwiseKanExtension.strictSectionVertexEquiv_parameter p (𝟙 S)
    (SSet.yonedaEquiv.symm σ) (stdSimplex.obj₀Equiv.symm 0)
  have hApp : (SSet.yonedaEquiv.symm σ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = σ := by
    rw [← SSet.yonedaEquiv_const (X := (Δ[0] : SSet.{v})) (stdSimplex.obj₀Equiv.symm (0 : Fin 1)),
      ← SSet.yonedaEquiv_comp,
      show SSet.const (X := (Δ[0] : SSet.{v})) (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
        𝟙 (Δ[0] : SSet.{v}) from stdSimplex.isTerminalObj₀.hom_ext _ _,
      Category.id_comp, Equiv.apply_symm_apply]
  rw [hApp, PointwiseKanExtension.sectionSpaceParameterFamily_eq, ← Category.assoc] at hParam
  have hLift : CartesianMonoidalCategory.lift
        (SSet.const (X := S) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 S) ≫
        (β_ (Δ[0] : SSet.{v}) S).hom =
      CartesianMonoidalCategory.lift (𝟙 S)
        (SSet.const (X := S) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hParam, hLift]
  rfl

/-- For any coCartesian fibration `p : X ⟶ S`, the full subcategory `edgeCocartesianSections p
Set.univ` of `LimitClosedSectionCategories` coincides literally with the canonical
`HigherToposTheory.cocartesianSections p` subcomplex of `ToposFibrations`. -/
theorem edgeCocartesianSections_univ_eq_cocartesianSections {X S : SSet.{v}}
    (p : X ⟶ S) (hp : IsCocartesianFibration p) :
    edgeCocartesianSections p Set.univ = HigherToposTheory.cocartesianSections p := by
  have hProp : cocartesianOnEdges p Set.univ = cocartesianSectionsProperty p := by
    funext x
    apply propext
    constructor
    · intro h e
      have he := h e (Set.mem_univ e)
      rw [CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hp
        (IsPullback.of_hasPullback p e)] at he
      simpa only [sectionEdge, pullback.lift_fst, sectionOfVertex_eq_strictSectionVertexEquiv] using he
    · intro h e _
      rw [CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hp
        (IsPullback.of_hasPullback p e)]
      simpa only [sectionEdge, pullback.lift_fst, sectionOfVertex_eq_strictSectionVertexEquiv] using h e
  change fullSubcategory (sectionSpace p (𝟙 S)) (cocartesianOnEdges p Set.univ) =
    fullSubcategory (sectionSpace p (𝟙 S)) (cocartesianSectionsProperty p)
  rw [hProp]

private theorem sectionVertexEvaluation_comp_pointSectionSpaceIso {X S : SSet.{v}}
    (p : X ⟶ S) (s : S _⦋0⦌) :
    sectionVertexEvaluation p (𝟙 S) s ≫
        (pointSectionSpaceIso p (SSet.yonedaEquiv.symm s)).hom ≫
        eqToHom (congrArg (fun i : (Δ[0] : SSet.{v}) ⟶ S ↦ pullback p i)
          (by apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const])) =
      strictFiberSectionEvaluation p s := by
  have hSymmConst : SSet.yonedaEquiv.symm s = SSet.const s := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc]
    have hEqFst : ∀ {i j : (Δ[0] : SSet.{v}) ⟶ S} (h : i = j),
        eqToHom (congrArg (fun k : (Δ[0] : SSet.{v}) ⟶ S ↦ pullback p k) h) ≫
          pullback.fst p j = pullback.fst p i := by
      rintro i _ rfl; exact Category.id_comp _
    rw [hEqFst hSymmConst, pointSectionSpaceIso_hom_fst]
    have hRhs := comp_strictFiberSectionEvaluation_fst p s (𝟙 (sectionSpace p (𝟙 S)))
    rw [Category.id_comp] at hRhs
    rw [hRhs]
    have hPt := pointSectionEvaluation_fst_eq_family p (𝟙 S) (SSet.const s)
      (𝟙 (sectionSpace p (𝟙 S)))
    rw [Category.id_comp] at hPt
    have hLift : CartesianMonoidalCategory.lift
          (SSet.const (X := sectionSpace p (𝟙 S)) (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
          (𝟙 (sectionSpace p (𝟙 S))) ≫
          (SSet.const s : (Δ[0] : SSet.{v}) ⟶ S) ▷ sectionSpace p (𝟙 S) =
        CartesianMonoidalCategory.lift (SSet.const s) (𝟙 (sectionSpace p (𝟙 S))) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hLift] at hPt
    rw [← hPt, pointSectionEvaluation, Category.assoc, pointSectionSpaceIso_hom_fst,
      ← Category.assoc, ← Category.assoc]
    have hL : sectionVertexEvaluation p (𝟙 S) s ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ (MonoidalClosed.pre (SSet.yonedaEquiv.symm s)).app X := by
      dsimp only [sectionVertexEvaluation]
      exact sectionSpaceRestrictTo_fst p (SSet.yonedaEquiv.symm s) _
    have hR : sectionSpaceRestriction (SSet.const (X := (Δ[0] : SSet.{v})) s) p (𝟙 S) ≫
        pullback.fst ((ihom (Δ[0] : SSet.{v})).map p)
          (functionSpaceDiagramPoint ((SSet.const (X := (Δ[0] : SSet.{v})) s) ≫ 𝟙 S)) =
        pullback.fst ((ihom S).map p) (functionSpaceDiagramPoint (𝟙 S)) ≫
          (MonoidalClosed.pre (SSet.const (X := (Δ[0] : SSet.{v})) s)).app X :=
      pullback.lift_fst _ _ _
    congr 1
    exact (hL.trans (by rw [hSymmConst])).trans hR.symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **HTT Corollary 5.5.3.14.** Let `p : X ⟶ S` be a presentable fibration of simplicial sets,
where `S` is `u`-small. Then the ∞-category `HigherToposTheory.cocartesianSections p` of
coCartesian sections of `p` is presentable, and a functor
`f : Z ⟶ HigherToposTheory.cocartesianSections p` from a presentable ∞-category `Z` preserves
`u`-small colimits if and only if its composite with every vertex evaluation
`HigherToposTheory.cocartesianSectionsEvaluation p s` preserves `u`-small colimits. -/
theorem isPresentableQuasicategory_cocartesianSections
    {X S : SSet.{u + 1}} [FunctorToTypes.Small.{u} S]
    (p : X ⟶ S) (hp : IsPresentableFibration.{u, u + 1} p) :
    (HigherToposTheory.cocartesianSections p : SSet.{u + 1}).Quasicategory ∧
      IsPresentableQuasicategory.{u, u + 1}
        (HigherToposTheory.cocartesianSections p : SSet.{u + 1}) ∧
      ∀ {Z : SSet.{u + 1}} [Z.Quasicategory],
        IsPresentableQuasicategory.{u, u + 1} Z →
        ∀ f : Z ⟶ (HigherToposTheory.cocartesianSections p : SSet.{u + 1}),
          PreservesSmallColimits.{u, u + 1} f ↔
            ∀ s : S _⦋0⦌, PreservesSmallColimits.{u, u + 1}
              (f ≫ HigherToposTheory.cocartesianSectionsEvaluation p s) := by
  let C := prLLimitClosedCatSubcategory.{u}
  have hpFib : categoricalFibrations p :=
    (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations p).1
      hp.isCocartesian.isCategoricalFibration
  have hpLoc : IsLocallyCocartesianFibration p :=
    isLocallyCocartesianFibration_of_isCocartesianFibration hp.isCocartesian
  have hFib : ∀ s : S _⦋0⦌, C.Obj (vertexSections p s) := fun s ↦ by
    let : (strictFiber p s).Quasicategory := hp.fiberQuasicategory s
    exact C.obj_of_iso (pointSectionSpaceIso p (SSet.yonedaEquiv.symm s)).symm
      (by
        rw [SSet.yonedaEquiv_symm_zero]
        exact ⟨hp.fiberQuasicategory s, hp.fiberPresentable s⟩)
  have hAssoc : ∀ (e : (Δ[1] : SSet.{u + 1}) ⟶ S)
      (F : correspondenceFiber (pullback.snd p e) 0 ⟶ correspondenceFiber (pullback.snd p e) 1),
      (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F →
        C.Mor F := fun e F hF ↦ by
    let q := pullback.snd p e
    have hqPres : IsPresentableFibration.{u, u + 1} q := hp.pullback e
    have hqCart : IsCartesianFibration q := hqPres.isCartesian
    have hqCoc : IsCocartesianFibration q := hqPres.isCocartesian
    let M := strictSectionIntervalCorrespondence q
    have hq0 : (correspondenceFiber q 0).Quasicategory :=
      hqPres.fiberQuasicategory (stdSimplex.obj₀Equiv.symm 0)
    have hq1 : (correspondenceFiber q 1).Quasicategory :=
      hqPres.fiberQuasicategory (stdSimplex.obj₀Equiv.symm 1)
    obtain ⟨G, hG⟩ := M.exists_isAssociatedRight hqCart
    have hAdj : IsQuasicategoryLeftAdjoint F G :=
      ⟨{ toIntervalCorrespondence := M
         sourceQuasicategory := hq0
         targetQuasicategory := hq1
         cartesian := hqCart
         cocartesian := hqCoc }, hF, hG⟩
    exact ⟨hq0, hq1, preservesSmallColimits_of_isQuasicategoryLeftAdjoint hAdj⟩
  obtain ⟨⟨hQ, hP⟩, hDet⟩ := locallyCocartesianSectionsStatement C p
    (fun n ↦ inferInstance) hpFib hpLoc hFib hAssoc Set.univ
  have hEqSub : edgeCocartesianSections p Set.univ = HigherToposTheory.cocartesianSections p :=
    edgeCocartesianSections_univ_eq_cocartesianSections p hp.isCocartesian
  have hSymmConst (s : S _⦋0⦌) : SSet.yonedaEquiv.symm s = SSet.const s := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  refine ⟨hEqSub ▸ hQ, hEqSub ▸ hP, fun {Z} hZQ hZP f ↦ ?_⟩
  let eSub : (HigherToposTheory.cocartesianSections p : SSet.{u + 1}) ≅
      (edgeCocartesianSections p Set.univ : SSet.{u + 1}) :=
    eqToIso (congrArg Subcomplex.toSSet hEqSub.symm)
  have hSubIota : eSub.hom ≫ (edgeCocartesianSections p Set.univ).ι =
      (HigherToposTheory.cocartesianSections p).ι := by
    have hGen : ∀ {A B : (sectionSpace p (𝟙 S)).Subcomplex} (h : B = A),
        (eqToIso (congrArg Subcomplex.toSSet h)).hom ≫ A.ι = B.ι := by
      rintro A _ rfl; exact Category.id_comp _
    exact hGen hEqSub.symm
  have hIsoF : PreservesSmallColimits.{u, u + 1} f ↔
      PreservesSmallColimits.{u, u + 1} (f ≫ eSub.hom) := by
    let : (HigherToposTheory.cocartesianSections p : SSet.{u + 1}).Quasicategory := hEqSub ▸ hQ
    let : (edgeCocartesianSections p Set.univ : SSet.{u + 1}).Quasicategory := hQ
    exact ⟨fun hf ↦ preservesSmallColimits_comp hf
        (preservesSmallColimits_of_categoricalEquivalences
          (categoricalEquivalences.of_isIso eSub.hom)),
      fun hf K _ q hq ↦ by
        have h1 := preservesSmallColimits_comp hf
          (preservesSmallColimits_of_categoricalEquivalences
            (categoricalEquivalences.of_isIso eSub.inv)) q hq
        rwa [Category.assoc f eSub.hom eSub.inv, eSub.hom_inv_id, Category.comp_id] at h1⟩
  have hD := hDet ⟨hZQ, hZP⟩ (f ≫ eSub.hom)
  rw [hIsoF]
  constructor
  · intro hf s
    have hVs : PreservesSmallColimits.{u, u + 1}
        ((f ≫ eSub.hom) ≫ edgeCocartesianSectionsEvaluation p Set.univ s) :=
      (hD.1 ⟨hZQ, hQ, hf⟩ s).2.2
    let eFib : vertexSections p s ≅ pullback p (SSet.const s) :=
      (pointSectionSpaceIso p (SSet.yonedaEquiv.symm s)) ≪≫
        eqToIso (congrArg (fun i : (Δ[0] : SSet.{u + 1}) ⟶ S ↦ pullback p i) (hSymmConst s))
    let : (vertexSections p s).Quasicategory := (hFib s).1
    let : (pullback p (SSet.const s)).Quasicategory := hp.fiberQuasicategory s
    have hCompEq : ((f ≫ eSub.hom) ≫ edgeCocartesianSectionsEvaluation p Set.univ s) ≫ eFib.hom =
        f ≫ HigherToposTheory.cocartesianSectionsEvaluation p s := by
      dsimp only [edgeCocartesianSectionsEvaluation, HigherToposTheory.cocartesianSectionsEvaluation,
        eFib]
      simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
      rw [← Category.assoc eSub.hom, hSubIota, sectionVertexEvaluation_comp_pointSectionSpaceIso]
    rw [← hCompEq]
    intro K _ q hq
    exact preservesSmallColimits_comp hVs
      (preservesSmallColimits_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso eFib.hom)) q hq
  · intro hf
    refine (hD.2 fun s ↦ ⟨hZQ, (hFib s).1, ?_⟩).2.2
    let eFib : vertexSections p s ≅ pullback p (SSet.const s) :=
      (pointSectionSpaceIso p (SSet.yonedaEquiv.symm s)) ≪≫
        eqToIso (congrArg (fun i : (Δ[0] : SSet.{u + 1}) ⟶ S ↦ pullback p i) (hSymmConst s))
    let : (vertexSections p s).Quasicategory := (hFib s).1
    let : (pullback p (SSet.const s)).Quasicategory := hp.fiberQuasicategory s
    have hCompEq : ((f ≫ eSub.hom) ≫ edgeCocartesianSectionsEvaluation p Set.univ s) ≫ eFib.hom =
        f ≫ HigherToposTheory.cocartesianSectionsEvaluation p s := by
      dsimp only [edgeCocartesianSectionsEvaluation, HigherToposTheory.cocartesianSectionsEvaluation,
        eFib]
      simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
      rw [← Category.assoc eSub.hom, hSubIota, sectionVertexEvaluation_comp_pointSectionSpaceIso]
    intro K _ q hq
    have h1 := preservesSmallColimits_comp (hf s)
      (preservesSmallColimits_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso eFib.inv)) q hq
    rw [← hCompEq, Category.assoc, eFib.hom_inv_id, Category.comp_id] at h1
    exact h1

/-- **HTT Corollary 5.5.3.14** (literal `Ind_κ` presentability form).
For any presentable fibration `p : X ⟶ S` over a `u`-small simplicial set `S : SSet.{u + 1}`,
the ∞-category `HigherToposTheory.cocartesianSections p` of coCartesian sections of `p` is
literally accessible (HTT Definition 5.4.2.1) and admits all `u`-small colimits. -/
theorem isIndAccessible_and_admitsSmallColimits_cocartesianSections
    {X S : SSet.{u + 1}} [FunctorToTypes.Small.{u} S]
    (p : X ⟶ S) (hp : IsPresentableFibration.{u, u + 1} p) :
    IsIndAccessible.{u} (HigherToposTheory.cocartesianSections p : SSet.{u + 1}) ∧
      AdmitsSmallColimits.{u, u + 1}
        (HigherToposTheory.cocartesianSections p : SSet.{u + 1}) := by
  obtain ⟨hQ, hP, _⟩ := isPresentableQuasicategory_cocartesianSections p hp
  let : (HigherToposTheory.cocartesianSections p : SSet.{u + 1}).Quasicategory := hQ
  exact isPresentableQuasicategory_iff_isIndAccessible.1 hP

/-- Bonus consequence of `prLLimitClosedCatSubcategory` (at `E = ∅`, matching HTT Proposition
5.5.3.17(1)): the full section ∞-category `sectionSpace p (𝟙 S)` of any presentable fibration
`p : X ⟶ S` over a `u`-small simplicial set `S` is presentable. -/
theorem isPresentableQuasicategory_sectionSpace
    {X S : SSet.{u + 1}} [FunctorToTypes.Small.{u} S]
    (p : X ⟶ S) (hp : IsPresentableFibration.{u, u + 1} p) :
    (sectionSpace p (𝟙 S)).Quasicategory ∧
      IsPresentableQuasicategory.{u, u + 1} (sectionSpace p (𝟙 S)) := by
  let C := prLLimitClosedCatSubcategory.{u}
  have hpFib : categoricalFibrations p :=
    (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations p).1
      hp.isCocartesian.isCategoricalFibration
  have hpLoc : IsLocallyCocartesianFibration p :=
    isLocallyCocartesianFibration_of_isCocartesianFibration hp.isCocartesian
  have hFib : ∀ s : S _⦋0⦌, C.Obj (vertexSections p s) := fun s ↦ by
    exact C.obj_of_iso (pointSectionSpaceIso p (SSet.yonedaEquiv.symm s)).symm
      (by
        rw [SSet.yonedaEquiv_symm_zero]
        exact ⟨hp.fiberQuasicategory s, hp.fiberPresentable s⟩)
  have hAssoc : ∀ (e : (Δ[1] : SSet.{u + 1}) ⟶ S)
      (F : correspondenceFiber (pullback.snd p e) 0 ⟶ correspondenceFiber (pullback.snd p e) 1),
      (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F →
        C.Mor F := fun e F hF ↦ by
    let q := pullback.snd p e
    have hqPres : IsPresentableFibration.{u, u + 1} q := hp.pullback e
    have hqCart : IsCartesianFibration q := hqPres.isCartesian
    have hqCoc : IsCocartesianFibration q := hqPres.isCocartesian
    let M := strictSectionIntervalCorrespondence q
    have hq0 : (correspondenceFiber q 0).Quasicategory :=
      hqPres.fiberQuasicategory (stdSimplex.obj₀Equiv.symm 0)
    have hq1 : (correspondenceFiber q 1).Quasicategory :=
      hqPres.fiberQuasicategory (stdSimplex.obj₀Equiv.symm 1)
    obtain ⟨G, hG⟩ := M.exists_isAssociatedRight hqCart
    exact ⟨hq0, hq1, preservesSmallColimits_of_isQuasicategoryLeftAdjoint
      ⟨{ toIntervalCorrespondence := M
         sourceQuasicategory := hq0
         targetQuasicategory := hq1
         cartesian := hqCart
         cocartesian := hqCoc }, hF, hG⟩⟩
  obtain ⟨hEmpty, _⟩ := locallyCocartesianSectionsStatement C p
    (fun n ↦ inferInstance) hpFib hpLoc hFib hAssoc ∅
  have hEqTop : edgeCocartesianSections p (∅ : Set ((Δ[1] : SSet.{u + 1}) ⟶ S)) = ⊤ := by
    apply le_antisymm le_top
    intro d x _ _ _ h; exact h.elim
  exact C.obj_of_iso ((Subcomplex.topIso (sectionSpace p (𝟙 S))).symm.trans
    (eqToIso (congrArg Subcomplex.toSSet hEqTop.symm))).symm hEmpty

end

end HigherToposTheory.PrLLimits

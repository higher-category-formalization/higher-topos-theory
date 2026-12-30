module

public import HigherToposTheory.Chapter7.ClosedExhaustionSheafDescent

import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import HigherToposTheory.Chapter5.LeftAdjointUniqueness
import HigherToposTheory.Chapter6.AlgebraicMorphismCategories
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusInvertsHigherSpheres
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.OpenRestriction
import HigherToposTheory.Chapter7.PosetConeCofinality
import HigherToposTheory.Chapter7.SheafBasisEquivalences
import HigherToposTheory.Chapter7.SheafPullbackSections
import HigherToposTheory.Chapter7.SpaceColimitComponents
import all HigherToposTheory.Chapter7.SpaceColimitComponents
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import HigherToposTheory.Chapter7.SpacesPointClasses
import Mathlib.Topology.Separation.Regular

/-!
# Closed-cover equivalence detection and unconditional HTT Propositions 7.1.5.8 & 7.1.5.10

This module proves that on a paracompact Hausdorff topological space `X`, the family of inverse
images along any countable closed cover `{A_n}` jointly detects equivalences of space-valued
sheaves — without assuming hypercompleteness, covering dimension bounds, monotonicity, or the
final topology. Combining this closed-cover detection lemma with the unconditional comparison
geometric morphism and counit equivalence of
`HigherToposTheory.Chapter7.ClosedExhaustionSheafDescent` removes the remaining unit hypothesis
in [HTT Proposition 7.1.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=728) and
[HTT Remark 7.1.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=730), bypassing the
refuted supported-mapping Kan fibration step of Lemma 7.1.5.7.

## Attribution

- The closed-cover equivalence detection proof (local sections and `π₀`-agreement via HTT 7.1.5.6,
  inductive normality separation + binary open descent on `π₀`, tower `π₀`-surjectivity, and
  iterated relative diagonals over the `F_σ` paracompact open basis) and its application via the
  triangle identity to close HTT Propositions 7.1.5.8 and 7.1.5.10 unconditionally follow
  `@u9lyfish` on
  [Hub `#3583#issuecomment-8128743700`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3583#issuecomment-8128743700).
- Prior finite-truncation, Postnikov-completion, and weak-bouquet constructions motivating this
  descent stack are due to `@Yonoha` on
  [Hub `#3583#issuecomment-7953577208`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3583#issuecomment-7953577208),
  [Hub `#3583#issuecomment-8027368841`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3583#issuecomment-8027368841), and
  [Hub `#3583#issuecomment-8031669527`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3583#issuecomment-8031669527).

## Main results

- `exists_globalSection_of_isFinal_sheafPullback_closedCover`: a sheaf of spaces on a paracompact
  Hausdorff space `X` whose inverse image to every member of a countable closed cover `{A_n}` is
  terminal admits a global section.
- `isIso_sheafGlobalSections_of_forall_isIso_sheafPullback_closedCover`: stagewise equivalences
  along a countable closed cover induce an equivalence on global sections.
- `isIso_of_forall_isIso_sheafPullback_closedCover`: inverse images along any countable closed
  cover of a paracompact Hausdorff space jointly detect equivalences in `Shv(ULift X)`.
- `exists_closedExhaustionEquivalence_geometricMorphism`: unconditional equivalence of the
  comparison geometric morphism `φ : limit (strictClosedExhaustionTower A _) ⟶ Shv(ULift X)`.
- `isLimitDiagram_and_isColimitDiagram_closedExhaustion`: unconditional **HTT Proposition 7.1.5.8**
  (`LTop` limit, `largeCatInfinity` limit, and `rTop` colimit for every weak closed exhaustion of
  a paracompact Hausdorff space).
- `isLimitDiagram_and_isColimitDiagram_of_sequential_retract_filtration` and
  `isLimitDiagram_and_isColimitDiagram_of_sequential_retract_filtration_closedSucc`: unconditional
  **HTT Remark 7.1.5.10** (paracompact Hausdorffness together with `LTop`, `largeCatInfinity`, and
  `rTop` sheaf descent for sequential direct limits of paracompact Hausdorff closed stages with
  open neighborhood retractions).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
  TopologicalSpace Topology
open LeanFormalizations.Quasicategories
open HigherToposTheory.OpenCoverSheafTower HigherToposTheory.ClosedExhaustionSheafDescent
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.ClosedCoverEquivalenceDetection

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Pullback functoriality, edge casting, and `ULift` open helpers -/

section PullbackAndOpenHelpers

/-- Lifted open subset of `ULift.{u + 1} X` corresponding to `U : Opens X`. -/
private abbrev liftOpen {X : Type u} [TopologicalSpace X] (U : Opens X) :
    Opens (ULift.{u + 1} X) :=
  (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.symm U

/-- Exposed restriction edge `H(U) ⟶ H(V)` for `V ≤ U`. -/
private abbrev restEdge {Z : Type (u + 1)} [TopologicalSpace Z]
    (H : (sheavesOfSpace Z spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    {V U : Opens Z} (h : V ≤ U) :
    Edge (sheafValue H U) (sheafValue H V) :=
  (nerve.edgeMk (homOfLE h).op).map (sheafDiagram H)

/-- Casting endpoints of an edge corresponds to conjugation by `eqToHom` in `Ho(C)`. -/
private theorem homMk_ofEq_local {C : SSet.{u + 1}} {x y x' y' : C _⦋0⦌}
    (e : Edge x y) (hx : x = x') (hy : y = y') :
    homMk (e.ofEq hx hy) =
      eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk e ≫
        eqToHom (congrArg HomotopyCategory.mk hy) := by
  subst hx hy
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg homMk (Edge.ext rfl)

/-- Invertibility of `homMk (e.ofEq hx hy)` is equivalent to invertibility of `homMk e`. -/
private theorem isIso_homMk_ofEq_local {C : SSet.{u + 1}} {x y x' y' : C _⦋0⦌}
    (e : Edge x y) (hx : x = x') (hy : y = y') :
    IsIso (homMk (e.ofEq hx hy)) ↔ IsIso (homMk e) := by
  subst hx hy
  rfl

/-- Composition of `sheafPullback` up to homotopy. -/
private theorem areHomotopic_sheafPullback_comp
    {Z Y X : Type (u + 1)} [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace X]
    [Small.{u} Z] [Small.{u} Y] [Small.{u} X] (f : C(Z, Y)) (g : C(Y, X)) :
    AreHomotopic (sheafPullback (g.comp f)) (sheafPullback g ≫ sheafPullback f) := by
  have hComp : IsQuasicategoryLeftAdjoint (sheafPullback g ≫ sheafPullback f)
      (sheafDirectImage f spaces.{u} ≫ sheafDirectImage g spaces.{u}) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ (sheafPullback_isLeftAdjoint g)
      (sheafPullback_isLeftAdjoint f)
  rw [← sheafDirectImage_comp] at hComp
  exact IsQuasicategoryLeftAdjoint.areHomotopic_leftAdjoint_of_universe
    (sheafPullback_isLeftAdjoint (g.comp f)) hComp

/-- An isomorphism in `Ho(C)` preserves finality of objects. -/
private theorem isFinal_of_iso_obj {C : SSet.{u + 1}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) (hx : IsFinal C x) : IsFinal C y := by
  have htx : IsTruncatedObject (-2) x := (isTruncatedObject_neg_two_iff_isFinal x).2 hx
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom e.inv
  have hfIso : IsIso (homMk f) := by rw [hf]; infer_instance
  have hty : IsTruncatedObject (-2) y :=
    (isTruncatedObject_source_iff_isTruncatedMorphism htx f).2
      ((isTruncatedMorphism_neg_two_iff_isIso f).2 hfIso)
  exact (isTruncatedObject_neg_two_iff_isFinal y).1 hty

/-- Left exact functors preserve final objects. -/
private theorem isFinal_map_of_isLeftExact {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} (hF : IsLeftExact F) {t : C _⦋0⦌} (ht : IsFinal C t) :
    IsFinal D (F.app (op ⦋0⦌) t) :=
  SliceClassification.isFinal_app_of_isLeftExact hF ht

/-- Homotopic functors preserve finality of objects. -/
private theorem isFinal_of_areHomotopic {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    {F G : C ⟶ D} (hFG : AreHomotopic F G) {x : C _⦋0⦌}
    (hx : IsFinal D (F.app (op ⦋0⦌) x)) : IsFinal D (G.app (op ⦋0⦌) x) := by
  obtain ⟨θ⟩ := hFG.nonempty_mapHomotopyCategory_iso
  exact isFinal_of_iso_obj (θ.app (HomotopyCategory.mk x)) hx

/-- Homotopic functors preserve invertibility of morphisms in the homotopy category. -/
private theorem isIso_map_of_areHomotopic {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    {F G : C ⟶ D} (hFG : AreHomotopic F G) {x y : C _⦋0⦌} {f : Edge x y}
    (hf : IsIso (homMk (f.map F))) : IsIso (homMk (f.map G)) := by
  obtain ⟨θ⟩ := hFG.nonempty_mapHomotopyCategory_iso
  have hNat := θ.hom.naturality (homMk f)
  simp only [mapHomotopyCategory_map_homMk] at hNat
  have h1 : IsIso (homMk (f.map F) ≫ θ.hom.app (HomotopyCategory.mk y)) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ hf inferInstance
  have h2 : IsIso (θ.hom.app (HomotopyCategory.mk x) ≫ homMk (f.map G)) := by
    rw [← hNat]; exact h1
  exact IsIso.of_isIso_comp_left (θ.hom.app (HomotopyCategory.mk x)) (homMk (f.map G))

/-- Left exact functors preserve pullback squares. -/
private theorem isPullbackSquare_postcomp_of_isLeftExact {C D : SSet.{u + 1}} [C.Quasicategory]
    [D.Quasicategory] {F : C ⟶ D} (hF : IsLeftExact F)
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s) :
    IsPullbackSquare (s ≫ F) := by
  have h := hF.isLimitDiagram_postcomp (inferInstance : (Λ[2, 2] : SSet.{u + 1}).Finite) hs
  rwa [Category.assoc] at h

/-- If `Y ⊆ A ⊆ X` and `H ∈ Shv(ULift X)` becomes terminal upon pullback to `A`, then `H` also
becomes terminal upon pullback to `Y`. -/
private theorem isFinal_sheafPullback_subset {X : Type u} [TopologicalSpace X]
    {Y A : Set X} (hYA : Y ⊆ A)
    {H : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (hA : IsFinal (sheavesOfSpace (ULift.{u + 1} A) spaces.{u})
      ((sheafPullback (uliftSubtypeIncl A)).app (op ⦋0⦌) H)) :
    IsFinal (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u})
      ((sheafPullback (uliftSubtypeIncl Y)).app (op ⦋0⦌) H) := by
  let j : C(ULift.{u + 1} Y, ULift.{u + 1} A) :=
    uliftContinuousMap.{u, u + 1} ⟨Set.inclusion hYA, continuous_inclusion hYA⟩
  have hCompEq : (uliftSubtypeIncl A).comp j = uliftSubtypeIncl Y := by
    ext ⟨y⟩; rfl
  have hHom : AreHomotopic (sheafPullback (uliftSubtypeIncl A) ≫ sheafPullback j)
      (sheafPullback (uliftSubtypeIncl Y)) := by
    rw [← hCompEq]
    exact (areHomotopic_sheafPullback_comp j (uliftSubtypeIncl A)).symm
  exact isFinal_of_areHomotopic hHom (isFinal_map_of_isLeftExact (isLeftExact_sheafPullback j) hA)

end PullbackAndOpenHelpers

/-! ### Section 2: Local sections and `π₀`-agreement near a closed subspace (via HTT 7.1.5.6) -/

section LocalSectionsNearClosed

/-- The equivalence `h(N(J)) ≌ J` for any small category `J`. -/
private def nerveHomotopyEquivLocal (J : Type (u + 1)) [Category.{u + 1} J] :
    (nerve J).HomotopyCategory ≌ J :=
  Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of J)))

/-- The homotopy category of the nerve of a filtered small category is filtered. -/
private theorem isFiltered_homotopyCategory_nerve {J : Type (u + 1)} [Category.{u + 1} J]
    [CategoryTheory.IsFiltered J] :
    CategoryTheory.IsFiltered (nerve J).HomotopyCategory :=
  CategoryTheory.IsFiltered.of_equivalence (nerveHomotopyEquivLocal J).symm

/-- Given a closed subset `Y ⊆ X` of a paracompact Hausdorff space and a sheaf `H ∈ Shv(ULift X)`
whose pullback to `Y` is final:
1. There exists an open neighborhood `V : Opens X` of `Y` with a `π₀`-section in `H(liftOpen V)`.
2. Any two `π₀`-sections over an open neighborhood `V : Opens X` of `Y` become equal after
   restricting to a smaller open neighborhood `O ≤ V` of `Y`. -/
private theorem exists_section_and_agree_near_closed {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {Y : Set X} (hY : IsClosed Y)
    (H : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (hFinal : IsFinal (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u})
      ((sheafPullback (uliftSubtypeIncl Y)).app (op ⦋0⦌) H)) :
    (∃ (V : Opens X), Y ⊆ (V : Set X) ∧
      Nonempty (spacesπ₀.obj (.mk (sheafValue H (liftOpen V))))) ∧
    (∀ (V : Opens X), Y ⊆ (V : Set X) →
      ∀ (s₁ s₂ : spacesπ₀.obj (.mk (sheafValue H (liftOpen V)))),
      ∃ (O : Opens X) (hOV : O ≤ V), Y ⊆ (O : Set X) ∧
        spacesπ₀.map (homMk (restEdge H
          ((Homeomorph.ulift.{u + 1, u}).opensCongr.symm.monotone hOV))) s₁ =
        spacesπ₀.map (homMk (restEdge H
          ((Homeomorph.ulift.{u + 1, u}).opensCongr.symm.monotone hOV))) s₂) := by
  let iY := uliftSubtypeIncl Y
  let Y' : Set (ULift.{u + 1} X) := ULift.down ⁻¹' Y
  let u := sheafPullbackUnitEdge iY H
  have hGerm : IsGermEquivalence u Y' := isGermEquivalence_sheafPullback hY H
  obtain ⟨Q, hQ⟩ := exists_isGermTransformation u Y'
  let K := nerve {V : Opens (ULift.{u + 1} X) // Y' ⊆ V}ᵒᵖ
  let : K.Quasicategory := inferInstance
  have : CategoryTheory.IsFiltered K.HomotopyCategory := isFiltered_homotopyCategory_nerve
  let q : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} := ι₀ ≫ Q
  let r : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} := ι₁ ≫ Q
  have hqLim : IsColimit (spaceComponentsCocone q) :=
    isColimit_spaceComponentsCocone hQ.isColimitDiagram_zero
  have hrLim : IsColimit (spaceComponentsCocone r) :=
    isColimit_spaceComponentsCocone hQ.isColimitDiagram_one
  -- `iY_* (iY^* H)` is final in `Shv(ULift X)`, so every value on opens is final in `spaces.{u}`.
  have hFinalDir : IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u})
      ((sheafDirectImage iY spaces.{u}).app (op ⦋0⦌) ((sheafPullback iY).app (op ⦋0⦌) H)) :=
    isFinal_map_of_isLeftExact (isLeftExact_sheafDirectImage iY) hFinal
  have hBase0 : colimitConeDiagram q = openNbhdsNerve Y' ≫ sheafDiagram H := hQ.base_zero
  have hBase1 : colimitConeDiagram r = openNbhdsNerve Y' ≫
      sheafDiagram ((sheafDirectImage iY spaces.{u}).app (op ⦋0⦌)
        ((sheafPullback iY).app (op ⦋0⦌) H)) := hQ.base_one
  -- Every value of `colimitConeDiagram r` is a final space, hence has nonempty and subsingleton `π₀`.
  have hrFinal (k : K _⦋0⦌) : IsFinal spaces.{u} ((colimitConeDiagram r).app (op ⦋0⦌) k) := by
    obtain ⟨V, rfl⟩ := nerveVertex_surjective k
    have hEq : (colimitConeDiagram r).app (op ⦋0⦌) (nerveVertex V) =
        sheafValue ((sheafDirectImage iY spaces.{u}).app (op ⦋0⦌)
          ((sheafPullback iY).app (op ⦋0⦌) H)) V.unop.1 := by
      rw [hBase1]
      rfl
    have hEv : (sheafEvaluation spaces.{u} V.unop.1).app (op ⦋0⦌)
        ((sheafDirectImage iY spaces.{u}).app (op ⦋0⦌) ((sheafPullback iY).app (op ⦋0⦌) H)) =
        sheafValue ((sheafDirectImage iY spaces.{u}).app (op ⦋0⦌)
          ((sheafPullback iY).app (op ⦋0⦌) H)) V.unop.1 :=
      sheafEvaluation_app_vertex _ V.unop.1
    rw [hEq, ← hEv]
    exact isFinal_map_of_isLeftExact
      (isLeftExact_sheafEvaluation admitsFiniteColimits_op_spaces V.unop.1) hFinalDir
  -- Therefore `(spaceComponentsCocone r).pt` is both `Nonempty` and `Subsingleton`.
  have hrNonempty : Nonempty (spaceComponentsCocone r).pt := by
    let vTop : K _⦋0⦌ := nerveEquiv.symm (op ⟨⊤, fun _ _ ↦ trivial⟩)
    obtain ⟨x⟩ := nonempty_vertex_of_isFinal_spaces (hrFinal vTop)
    exact ⟨(spaceComponentsCocone r).ι.app (.mk vTop) (π₀.mk x)⟩
  have hrSubsingleton : Subsingleton (spaceComponentsCocone r).pt := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨ja, xa, rfl⟩ := Types.jointly_surjective_of_isColimit hrLim a
    obtain ⟨jb, xb, rfl⟩ := Types.jointly_surjective_of_isColimit hrLim b
    obtain ⟨jc, fa, fb, _⟩ := CategoryTheory.IsFilteredOrEmpty.cocone_objs ja jb
    have h1 : (spaceComponentsCocone r).ι.app ja xa =
        (spaceComponentsCocone r).ι.app jc
          ((mapHomotopyCategory (colimitConeDiagram r) ⋙ spacesπ₀).map fa xa) :=
      (ConcreteCategory.congr_hom ((spaceComponentsCocone r).w fa) xa).symm
    have h2 : (spaceComponentsCocone r).ι.app jb xb =
        (spaceComponentsCocone r).ι.app jc
          ((mapHomotopyCategory (colimitConeDiagram r) ⋙ spacesπ₀).map fb xb) :=
      (ConcreteCategory.congr_hom ((spaceComponentsCocone r).w fb) xb).symm
    rw [h1, h2]
    congr 1
    have hSub : Subsingleton ((mapHomotopyCategory (colimitConeDiagram r) ⋙ spacesπ₀).obj jc) := by
      induction jc using HomotopyCategory.rec with | mk k
      exact subsingleton_π₀_of_isFinal_spaces (hrFinal k)
    exact Subsingleton.elim _ _
  -- The germ equivalence gives a bijection `(spaceComponentsCocone q).pt ≃ (spaceComponentsCocone r).pt`.
  let eRaw := Edge.mk' (SSet.yonedaEquiv (transformationEdge Q (simplicialRightConeVertex K)))
  have hApexIso : IsIso (homMk eRaw) := hGerm Q hQ
  have hApexEq0 : (spaces.{u}.map (SimplexCategory.δ (1 : Fin 2)).op eRaw.edge) =
      colimitConeApex q := by
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (SimplicialObject.δ spaces.{u} (1 : Fin 2) eRaw.edge) = _
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm]
    dsimp only [eRaw, Edge.mk'_edge, transformationEdge, colimitConeApex, q]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc,
        SSet.ι₀_fst (simplicialRightCone (nerve {V : Opens (ULift.{u + 1} X) // Y' ⊆ V}ᵒᵖ))]
      change SSet.const (simplicialRightConeVertex K) =
        simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ 𝟙 _
      rw [Category.comp_id]
      exact SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const]; rfl)
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc,
        SSet.ι₀_snd (simplicialRightCone (nerve {V : Opens (ULift.{u + 1} X) // Y' ⊆ V}ᵒᵖ)),
        SSet.comp_const]
      exact SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_const]
        exact stdSimplex.obj₀Equiv.injective (by decide))
  have hApexEq1 : (spaces.{u}.map (SimplexCategory.δ (0 : Fin 2)).op eRaw.edge) =
      colimitConeApex r := by
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (SimplicialObject.δ spaces.{u} (0 : Fin 2) eRaw.edge) = _
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm]
    dsimp only [eRaw, Edge.mk'_edge, transformationEdge, colimitConeApex, r]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc,
        SSet.ι₁_fst (simplicialRightCone (nerve {V : Opens (ULift.{u + 1} X) // Y' ⊆ V}ᵒᵖ))]
      change SSet.const (simplicialRightConeVertex K) =
        simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ 𝟙 _
      rw [Category.comp_id]
      exact SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const]; rfl)
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc,
        SSet.ι₁_snd (simplicialRightCone (nerve {V : Opens (ULift.{u + 1} X) // Y' ⊆ V}ᵒᵖ)),
        SSet.comp_const]
      exact SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_const]
        exact stdSimplex.obj₀Equiv.injective (by decide))
  let eApex : Edge (colimitConeApex q) (colimitConeApex r) :=
    eRaw.ofEq hApexEq0 hApexEq1
  have hIsoE : IsIso (homMk eApex) := (isIso_homMk_ofEq_local eRaw hApexEq0 hApexEq1).2 hApexIso
  have hBij : Function.Bijective (spacesπ₀.map (homMk eApex)) :=
    (CategoryTheory.isIso_iff_bijective _).1 (spacesπ₀.map_isIso (homMk eApex))
  have hqNonempty : Nonempty (spaceComponentsCocone q).pt := by
    obtain ⟨y⟩ := hrNonempty
    obtain ⟨x, _⟩ := hBij.2 y
    exact ⟨x⟩
  have hqSubsingleton : Subsingleton (spaceComponentsCocone q).pt :=
    ⟨fun a b ↦ hBij.1 (hrSubsingleton.elim _ _)⟩
  -- Helper identifying `(colimitConeDiagram q).app (op ⦋0⦌) (nerveEquiv.symm (op V))` with `sheafValue H V.1`.
  have hVal0 (V : {W : Opens (ULift.{u + 1} X) // Y' ⊆ W}) :
      (colimitConeDiagram q).app (op ⦋0⦌) (nerveEquiv.symm (op V)) = sheafValue H V.1 := by
    rw [hBase0]; rfl
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  constructor
  · -- Part 1: existence of a `π₀`-section on some open neighborhood of `Y`.
    obtain ⟨a⟩ := hqNonempty
    obtain ⟨j, x, _⟩ := Types.jointly_surjective_of_isColimit hqLim a
    induction j using HomotopyCategory.rec with | mk k
    obtain ⟨V, rfl⟩ := nerveVertex_surjective k
    refine ⟨φ V.unop.1, fun y hy ↦ V.unop.2 (show ULift.up y ∈ Y' from hy), ?_⟩
    have hVeq : liftOpen (φ V.unop.1) = V.unop.1 := φ.symm_apply_apply V.unop.1
    refine ⟨spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk
      ((hVal0 V.unop).trans (congrArg (sheafValue H) hVeq.symm)))) x⟩
  · -- Part 2: local `π₀`-agreement of any two sections over `V ⊇ Y`.
    intro V hYV s₁ s₂
    let V' : {W : Opens (ULift.{u + 1} X) // Y' ⊆ W} :=
      ⟨liftOpen V, fun ⟨y⟩ hy ↦ hYV hy⟩
    let jV : K.HomotopyCategory := .mk (nerveEquiv.symm (op V'))
    let t₁ : (mapHomotopyCategory (colimitConeDiagram q) ⋙ spacesπ₀).obj jV :=
      spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (hVal0 V').symm)) s₁
    let t₂ : (mapHomotopyCategory (colimitConeDiagram q) ⋙ spacesπ₀).obj jV :=
      spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (hVal0 V').symm)) s₂
    have hEqPt : (spaceComponentsCocone q).ι.app jV t₁ = (spaceComponentsCocone q).ι.app jV t₂ :=
      hqSubsingleton.elim _ _
    obtain ⟨jW, f₁, f₂, hEqW⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hqLim).1 hEqPt
    induction jW using HomotopyCategory.rec with | mk kW
    obtain ⟨W, rfl⟩ := nerveVertex_surjective kW
    let eN := nerveHomotopyEquivLocal {W : Opens (ULift.{u + 1} X) // Y' ⊆ W}ᵒᵖ
    have hThin : ∀ a b : K.HomotopyCategory, Subsingleton (a ⟶ b) := fun a b ↦
      ⟨fun g₁ g₂ ↦ eN.fullyFaithfulFunctor.map_injective (Subsingleton.elim _ _)⟩
    have hfEq : f₁ = f₂ := Subsingleton.elim f₁ f₂
    subst hfEq
    obtain ⟨eEdge, rfl⟩ : ∃ e : Edge (nerveEquiv.symm (op V')) (nerveVertex W), homMk e = f₁ :=
      exists_edge_of_homotopyCategory_hom f₁
    have hSrcEq : eEdge.edge.left = op V' := congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) eEdge.src_eq
    have hTgtEq : eEdge.edge.right = W := congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) eEdge.tgt_eq
    have hWV' : W.unop.1 ≤ V'.1 := by
      have homOp : op V' ⟶ W := eqToHom hSrcEq.symm ≫ eEdge.edge.hom ≫ eqToHom hTgtEq
      exact leOfHom homOp.unop
    let O : Opens X := φ W.unop.1
    have hOV : O ≤ V := fun x hx ↦ hWV' (show ULift.up x ∈ W.unop.1 from hx)
    have hYO : Y ⊆ (O : Set X) := fun y hy ↦ W.unop.2 (show ULift.up y ∈ Y' from hy)
    have hOeq : liftOpen O = W.unop.1 := φ.symm_apply_apply W.unop.1
    refine ⟨O, hOV, hYO, ?_⟩
    have hEdgeEq : eEdge.edge = (nerve.edgeMk (homOfLE hWV' : W.unop ⟶ V').op).edge :=
      ComposableArrows.ext₁ hSrcEq hTgtEq (Subsingleton.elim _ _)
    have hMapEdge : (eEdge.map (colimitConeDiagram q)).edge =
        (restEdge H hWV').edge := by
      change ((colimitConeDiagram q).app (op ⦋1⦌)) eEdge.edge = _
      rw [hBase0, hEdgeEq]
      change (sheafDiagram H).app (op ⦋1⦌)
          ((openNbhdsNerve Y').app (op ⦋1⦌) (nerve.edgeMk (homOfLE hWV' : W.unop ⟶ V').op).edge) =
        (sheafDiagram H).app (op ⦋1⦌) (nerve.edgeMk (homOfLE hWV').op).edge
      congr 1
      exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
    have hValW : (colimitConeDiagram q).app (op ⦋0⦌) (nerveVertex W) = sheafValue H W.unop.1 := by
      rw [hBase0]; rfl
    have hTrans (s : spacesπ₀.obj (.mk (sheafValue H (liftOpen V)))) :
        spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk hValW))
          ((mapHomotopyCategory (colimitConeDiagram q) ⋙ spacesπ₀).map (homMk eEdge)
            (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (hVal0 V').symm)) s)) =
        spacesπ₀.map (homMk (restEdge H hWV')) s := by
      have hOfEq := homMk_ofEq_local (eEdge.map (colimitConeDiagram q)) (hVal0 V') hValW
      have hEqEdge : (eEdge.map (colimitConeDiagram q)).ofEq (hVal0 V') hValW = restEdge H hWV' :=
        Edge.ext hMapEdge
      rw [hEqEdge] at hOfEq
      have hStep1 : (mapHomotopyCategory (colimitConeDiagram q) ⋙ spacesπ₀).map (homMk eEdge)
          (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (hVal0 V').symm)) s) =
          spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (hVal0 V').symm) ≫
            homMk (eEdge.map (colimitConeDiagram q))) s := by
        change spacesπ₀.map (homMk (eEdge.map (colimitConeDiagram q)))
          (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (hVal0 V').symm)) s) = _
        rw [Functor.map_comp]
        rfl
      rw [hStep1]
      have hStep2 : spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk hValW))
          (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (hVal0 V').symm) ≫
            homMk (eEdge.map (colimitConeDiagram q))) s) =
          spacesπ₀.map ((eqToHom (congrArg HomotopyCategory.mk (hVal0 V').symm) ≫
            homMk (eEdge.map (colimitConeDiagram q))) ≫
            eqToHom (congrArg HomotopyCategory.mk hValW)) s := by
        rw [Functor.map_comp (f := eqToHom (congrArg HomotopyCategory.mk (hVal0 V').symm) ≫
            homMk (eEdge.map (colimitConeDiagram q)))]
        rfl
      rw [hStep2, Category.assoc, ← hOfEq]
    have hEqW' : spacesπ₀.map (homMk (restEdge H hWV')) s₁ =
        spacesπ₀.map (homMk (restEdge H hWV')) s₂ := by
      rw [← hTrans s₁, ← hTrans s₂, hEqW]
    have hCast : ∀ {U : Opens (ULift.{u + 1} X)} (hUeq : U = W.unop.1) (hUV : U ≤ liftOpen V) s,
        spacesπ₀.map (eqToHom (congrArg (fun W' ↦ HomotopyCategory.mk (sheafValue H W')) hUeq))
          (spacesπ₀.map (homMk (restEdge H hUV)) s) =
        spacesπ₀.map (homMk (restEdge H hWV')) s := by
      intro U hUeq hUV s
      subst hUeq
      simp
    have hInj : Function.Injective
        (spacesπ₀.map (eqToHom (congrArg (fun W' ↦ HomotopyCategory.mk (sheafValue H W')) hOeq))) := by
      have : IsIso (spacesπ₀.map
          (eqToHom (congrArg (fun W' ↦ HomotopyCategory.mk (sheafValue H W')) hOeq))) :=
        inferInstance
      exact ((CategoryTheory.isIso_iff_bijective _).1 this).1
    exact hInj ((hCast hOeq (φ.symm.monotone hOV) s₁).trans
      (hEqW'.trans (hCast hOeq (φ.symm.monotone hOV) s₂).symm))

end LocalSectionsNearClosed

/-! ### Section 3: Binary open descent on `π₀` -/

section BinaryDescent

/-- Helper: `spacesπ₀.map (homMk e) x = mapπ₀ (spacesHom e).hom x`. -/
private theorem spacesπ₀_map_homMk_eq_mapπ₀ {x y : spaces.{u} _⦋0⦌} (e : Edge x y)
    (a : π₀ (spaces.vertexEquiv x).obj) :
    spacesπ₀.map (homMk e) a = mapπ₀ (spacesHom e).hom a :=
  spacesπ₀_map_homMk e a

/-- **Binary open descent on `π₀`.** For any sheaf of spaces `H` on `Z` and any two open subsets
`U₁, U₂ : Opens Z`, two `π₀`-sections over `U₁` and `U₂` that agree on `U₁ ⊓ U₂` lift to a
`π₀`-section over `U₁ ⊔ U₂` restricting to both. -/
private theorem exists_π₀_sup_of_eq_inf {Z : Type (u + 1)} [TopologicalSpace Z]
    (H : (sheavesOfSpace Z spaces.{u} : SSet.{u + 1}) _⦋0⦌) (U₁ U₂ : Opens Z)
    (s₁ : spacesπ₀.obj (.mk (sheafValue H U₁)))
    (s₂ : spacesπ₀.obj (.mk (sheafValue H U₂)))
    (hAgree : spacesπ₀.map (homMk (restEdge H (inf_le_left : U₁ ⊓ U₂ ≤ U₁))) s₁ =
      spacesπ₀.map (homMk (restEdge H (inf_le_right : U₁ ⊓ U₂ ≤ U₂))) s₂) :
    ∃ s : spacesπ₀.obj (.mk (sheafValue H (U₁ ⊔ U₂))),
      spacesπ₀.map (homMk (restEdge H (le_sup_left : U₁ ≤ U₁ ⊔ U₂))) s = s₁ ∧
      spacesπ₀.map (homMk (restEdge H (le_sup_right : U₂ ≤ U₁ ⊔ U₂))) s = s₂ := by
  let F := sheafDiagram H
  have hF : IsSheaf F := isSheaf_sheafDiagram H
  let σ := posetSquare (w := U₁ ⊔ U₂) (u := U₁) (v := U₂) (t := U₁ ⊓ U₂)
    le_sup_left le_sup_right inf_le_left inf_le_right
  have hS : IsCoveringSieve (U₁ ⊔ U₂) {W | W ≤ U₁ ∨ W ≤ U₂} := by
    refine ⟨fun W W' h hW ↦ hW.imp h.trans h.trans, fun W hW ↦
      hW.elim (·.trans le_sup_left) (·.trans le_sup_right), fun x hx ↦ ?_⟩
    rw [Set.mem_iUnion₂]
    exact hx.elim (fun h ↦ ⟨U₁, .inl le_rfl, h⟩) fun h ↦ ⟨U₂, .inr le_rfl, h⟩
  have hpb : IsPullbackSquare (σ ≫ F) :=
    (isLimitDiagram_posetCone_union_iff_isPullbackSquare (· ∈ {W | W ≤ U₁ ∨ W ≤ U₂}) F
      le_sup_left le_sup_right inf_le_left inf_le_right (fun _ ↦ le_inf) fun _ _ ↦ Iff.rfl).1
        (hF _ _ hS)
  have hEdgeSide {A B : Opens Z} (hAB : B ≤ A)
      (g : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1])
      (hg : g ≫ σ = SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE hAB).op).edge) :
      SSet.yonedaEquiv.symm (restEdge H hAB).edge = g ≫ (σ ≫ F) := by
    rw [← Category.assoc, hg, SSet.yonedaEquiv_symm_comp]
    rfl
  have h1 : SSet.yonedaEquiv.symm (restEdge H (le_sup_left : U₁ ≤ U₁ ⊔ U₂)).edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ (σ ≫ F) :=
    hEdgeSide le_sup_left _ (SSet.yonedaEquiv.injective
      (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))
  have h2 : SSet.yonedaEquiv.symm (restEdge H (le_sup_right : U₂ ≤ U₁ ⊔ U₂)).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (σ ≫ F) :=
    hEdgeSide le_sup_right _ (SSet.yonedaEquiv.injective
      (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))
  have h3 : SSet.yonedaEquiv.symm (restEdge H (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (σ ≫ F) :=
    hEdgeSide inf_le_left _ (SSet.yonedaEquiv.injective
      (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))
  have h4 : SSet.yonedaEquiv.symm (restEdge H (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ (σ ≫ F) :=
    hEdgeSide inf_le_right _ (SSet.yonedaEquiv.injective
      (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))
  obtain ⟨m, hm₁, hm₂⟩ := hpb.exists_π₀_spaces h1 h2 h3 h4 s₁ s₂ (by
    rw [← spacesπ₀_map_homMk_eq_mapπ₀, ← spacesπ₀_map_homMk_eq_mapπ₀]
    exact hAgree)
  refine ⟨m, ?_, ?_⟩
  · rw [spacesπ₀_map_homMk_eq_mapπ₀]; exact hm₁
  · rw [spacesπ₀_map_homMk_eq_mapπ₀]; exact hm₂

/-- Functoriality of `restEdge` on `π₀`. -/
private theorem spacesπ₀_map_restEdge_comp {Z : Type (u + 1)} [TopologicalSpace Z]
    (H : (sheavesOfSpace Z spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    {U V W : Opens Z} (hUV : U ≤ V) (hVW : V ≤ W)
    (s : spacesπ₀.obj (.mk (sheafValue H W))) :
    spacesπ₀.map (homMk (restEdge H hUV))
      (spacesπ₀.map (homMk (restEdge H hVW)) s) =
    spacesπ₀.map (homMk (restEdge H (hUV.trans hVW))) s := by
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
  let eN := nerveHomotopyEquivLocal (Opens Z)ᵒᵖ
  have hCompN : homMk (nerve.edgeMk (homOfLE hVW).op) ≫
      homMk (nerve.edgeMk (homOfLE hUV).op) =
      homMk (nerve.edgeMk (homOfLE (hUV.trans hVW)).op) :=
    eN.fullyFaithfulFunctor.map_injective (Subsingleton.elim _ _)
  have hMap := congrArg (mapHomotopyCategory (sheafDiagram H)).map hCompN
  simp only [Functor.map_comp, mapHomotopyCategory_map_homMk] at hMap
  exact congrArg (fun u ↦ spacesπ₀.map u s) hMap

end BinaryDescent

/-! ### Section 4: Increasing open-cover tower limit cone and global section extraction -/

section IncreasingOpenCoverGlobalSection

/-- For an increasing open cover `U : ℕ → Opens Z` (`⋃ n, U n = Set.univ`), the tower cone
`c : simplicialLeftCone (nerve NatTower.{u + 1}) ⟶ spaces.{u}` with apex `H(⊤)` and stages
`H(U n)` is a limit diagram, so any compatible sequence of `π₀`-sections lifts to a global
section of `H`. -/
private theorem exists_globalSection_of_increasingOpenCover {Z : Type (u + 1)} [TopologicalSpace Z]
    (H : (sheavesOfSpace Z spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (U : ℕ → Opens Z) (hMono : Monotone U) (hCov : (⋃ n, (U n : Set Z)) = Set.univ)
    (γ : ∀ n : ℕ, spacesπ₀.obj (.mk (sheafValue H (U n))))
    (hγ : ∀ n : ℕ,
      spacesπ₀.map (homMk (restEdge H (hMono (Nat.le_succ n)))) (γ (n + 1)) = γ n) :
    Nonempty ((spaces.vertexEquiv ((sheafGlobalSections Z spaces.{u}).app (op ⦋0⦌) H)).obj _⦋0⦌) := by
  let P := WithTop (ULift.{u + 1} ℕ)
  let f : P →o Opens Z :=
    { toFun := fun a ↦ match a with
        | none => ⊤
        | some n => U n.down
      monotone' := fun a b hab ↦ by
        cases a with
        | none =>
          cases b with
          | none => exact le_rfl
          | some _ => exact nomatch WithTop.top_le_iff.1 hab
        | some m =>
          cases b with
          | none => exact le_top
          | some n => exact hMono (ULift.up_le.1 (WithTop.coe_le_coe.1 hab)) }
  let Q : P → Prop := fun a ↦ a ≠ ⊤
  let S : Set (Opens Z) := {W | ∃ n : ℕ, W ≤ U n}
  have hS : IsCoveringSieve (⊤ : Opens Z) S := by
    refine ⟨fun W W' h ⟨n, hn⟩ ↦ ⟨n, h.trans hn⟩, fun _ _ ↦ le_top, fun x _ ↦ ?_⟩
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.1 (hCov.symm ▸ Set.mem_univ x)
    exact Set.mem_iUnion₂.2 ⟨U n, ⟨n, le_rfl⟩, hxn⟩
  have hLimPoset : IsLimitDiagram (posetCone Q (⊤ : P) ≫ nerveMap f.monotone.functor.op ≫ sheafDiagram H) := by
    refine (isLimitDiagram_posetCone_comp_iff f (sheafDiagram H) (Q := Q) (Q' := (· ∈ S)) (u := ⊤)
      (fun a _ ha ↦ ?_) (fun W _ ⟨n₀, hn₀⟩ ↦ ?_)).2 (isSheaf_sheafDiagram H ⊤ S hS)
    · cases a with
      | none => exact (ha rfl).elim
      | some n => exact ⟨n.down, le_rfl⟩
    · refine ⟨⟨(ULift.up n₀ : ULift.{u + 1} ℕ), le_top, WithTop.coe_ne_top, hn₀⟩, .inl ?_⟩
      rintro a ⟨_, haQ, haW⟩ b ⟨_, hbQ, hbW⟩
      cases a with
      | none => exact (haQ rfl).elim
      | some m =>
        cases b with
        | none => exact (hbQ rfl).elim
        | some n =>
          refine ⟨(ULift.up (max m.down n.down) : ULift.{u + 1} ℕ),
            ⟨le_top, WithTop.coe_ne_top, haW.trans (hMono (le_max_left _ _))⟩,
            WithTop.coe_le_coe.2 (ULift.up_le.2 (le_max_left _ _)),
            WithTop.coe_le_coe.2 (ULift.up_le.2 (le_max_right _ _))⟩
  let eCat : NatTower.{u + 1} ≌ (posetSubBelow Q (⊤ : P))ᵒᵖ :=
    { functor :=
        { obj := fun n ↦ op ⟨some n.unop, le_top, WithTop.coe_ne_top⟩
          map := fun g ↦ (homOfLE (WithTop.coe_le_coe.2 (leOfHom g.unop))).op
          map_id := fun _ ↦ Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      inverse :=
        { obj := fun a ↦ op (match a.unop.1, a.unop.2.2 with
            | some n, _ => n
            | none, h => (h rfl).elim)
          map := fun {a b} g ↦ (homOfLE (by
            rcases a with ⟨⟨a1, _, haQ⟩⟩
            rcases b with ⟨⟨b1, _, hbQ⟩⟩
            cases a1 with
            | none => exact (haQ rfl).elim
            | some m =>
              cases b1 with
              | none => exact (hbQ rfl).elim
              | some n => exact WithTop.coe_le_coe.1 (leOfHom g.unop))).op
          map_id := fun _ ↦ Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)
      counitIso := NatIso.ofComponents (fun a ↦ by
        rcases a with ⟨⟨a1, ha1, haQ⟩⟩
        cases a1 with
        | none => exact (haQ rfl).elim
        | some n => exact Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)
      functor_unitIso_comp := fun _ ↦ Subsingleton.elim _ _ }
  let eNerve : nerve NatTower.{u + 1} ≅ nerve (posetSubBelow Q (⊤ : P))ᵒᵖ :=
    { hom := nerveMap eCat.functor
      inv := nerveMap eCat.inverse
      hom_inv_id := by
        ext d x i
        rfl
      inv_hom_id := by
        ext d x i
        cases hx : x.obj i with | op u =>
        rcases u with ⟨a1, ha1, haQ⟩
        cases a1 with
        | none => exact (haQ rfl).elim
        | some n =>
          change eCat.functor.obj (eCat.inverse.obj (x.obj i)) = x.obj i
          rw [hx] }
  let c : simplicialLeftCone (nerve NatTower.{u + 1}) ⟶ spaces.{u} :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eNerve.hom) ≫
      posetCone Q (⊤ : P) ≫ nerveMap f.monotone.functor.op ≫ sheafDiagram H
  have hc : IsLimitDiagram c := by
    have hCof : IsCofinal (opFunctor.map eNerve.hom) :=
      isCofinal_of_isIso (opFunctor.mapIso eNerve).hom
    exact (isLimitDiagram_restrict_iff_of_op_cofinal hCof _).1 hLimPoset
  have hJoinInl_eq : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve NatTower.{u + 1}) ≫
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eNerve.hom) :
        simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve NatTower.{u + 1}) ⟶
          simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (posetSubBelow Q (⊤ : P))ᵒᵖ)) =
      𝟙 (Δ[0] : SSet.{u + 1}) ≫ simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve (posetSubBelow Q (⊤ : P))ᵒᵖ) :=
    LeanFormalizations.Quasicategories.simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u + 1})) eNerve.hom
  have hJoinInr_eq : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve NatTower.{u + 1}) ≫
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eNerve.hom) :
        simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve NatTower.{u + 1}) ⟶
          simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (posetSubBelow Q (⊤ : P))ᵒᵖ)) =
      eNerve.hom ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve (posetSubBelow Q (⊤ : P))ᵒᵖ) :=
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u + 1})) eNerve.hom
  have hApexEq : c.app (op ⦋0⦌) (simplicialLeftConeVertex (nerve NatTower.{u + 1})) =
      (sheafGlobalSections Z spaces.{u}).app (op ⦋0⦌) H := by
    have hInl : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve NatTower.{u + 1}) ≫ c =
        SSet.const (sheafValue H ⊤) := by
      dsimp only [c]
      rw [← Category.assoc, ← Category.assoc, hJoinInl_eq, Category.id_comp, Category.assoc,
        posetCone_inl_assoc, SSet.const_comp]
      rfl
    have hPt := congrArg SSet.yonedaEquiv hInl
    rw [SSet.yonedaEquiv_const] at hPt
    have hLhs : SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve NatTower.{u + 1}) ≫ c) =
        c.app (op ⦋0⦌) (simplicialLeftConeVertex (nerve NatTower.{u + 1})) :=
      SSet.yonedaEquiv_comp _ _
    exact (hLhs.symm.trans hPt).trans (sheafEvaluation_app_vertex H ⊤).symm
  have hInr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve NatTower.{u + 1}) ≫ c =
      nerveMap (eCat.functor ⋙ posetSubBelowIncl Q (⊤ : P) ⋙ f.monotone.functor.op) ≫
        sheafDiagram H := by
    dsimp only [c]
    rw [← Category.assoc, ← Category.assoc, hJoinInr_eq, Category.assoc, Category.assoc,
      posetCone_inr_assoc]
    rfl
  have hStageEq (m : ℕ) :
      c.app (op ⦋0⦌) (leftConeBaseVertex (nerveEquiv.symm (towerStage m))) =
        sheafValue H (U m) := by
    change (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve NatTower.{u + 1}) ≫ c).app (op ⦋0⦌)
      (nerveEquiv.symm (towerStage m)) = _
    rw [hInr]
    rfl
  let γ' (m : ℕ) :
      spacesπ₀.obj (.mk (c.app (op ⦋0⦌) (leftConeBaseVertex (nerveEquiv.symm (towerStage m))))) :=
    spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (hStageEq m).symm)) (γ m)
  have hγ' (m : ℕ) : spacesπ₀.map (homMk (natTowerStepEdge c m)) (γ' (m + 1)) = γ' m := by
    dsimp only [γ']
    have hEdge : (natTowerStepEdge c m).edge =
        (restEdge H (hMono (Nat.le_succ m))).edge := by
      dsimp only [natTowerStepEdge]
      change ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve NatTower.{u + 1}) ≫ c).app (op ⦋1⦌)) _ = _
      rw [hInr]
      change (sheafDiagram H).app (op ⦋1⦌)
          ((nerveMap (eCat.functor ⋙ posetSubBelowIncl Q (⊤ : P) ⋙ f.monotone.functor.op)).app
            (op ⦋1⦌) (ComposableArrows.mk₁ (natTowerStep m))) =
        (sheafDiagram H).app (op ⦋1⦌) (nerve.edgeMk (homOfLE (hMono (Nat.le_succ m))).op).edge
      congr 1
      exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
    rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
    have hCast : eqToHom (congrArg HomotopyCategory.mk (hStageEq (m + 1)).symm) ≫
        homMk (natTowerStepEdge c m) =
        homMk (restEdge H (hMono (Nat.le_succ m))) ≫
          eqToHom (congrArg HomotopyCategory.mk (hStageEq m).symm) := by
      have hOfEq := homMk_ofEq_local (natTowerStepEdge c m) (hStageEq (m + 1)) (hStageEq m)
      have hEqEdge : (natTowerStepEdge c m).ofEq (hStageEq (m + 1)) (hStageEq m) =
          restEdge H (hMono (Nat.le_succ m)) := Edge.ext hEdge
      rw [hEqEdge] at hOfEq
      rw [hOfEq, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [hCast, Functor.map_comp, CategoryTheory.comp_apply, hγ m]
  obtain ⟨v, _⟩ := exists_vertex_of_isLimitDiagram_natTower_spaces c hc γ' hγ'
  exact ⟨hApexEq ▸ v⟩

end IncreasingOpenCoverGlobalSection

/-! ### Section 5: Closed-cover global section existence and equivalence detection -/

section ClosedCoverDetection

/-- Inductive data for gluing `π₀`-sections over a countable closed cover `A : ℕ → Set X`:
at stage `n` we have opens `U, V : Opens X` with `A n ⊆ U`, `closure U ⊆ V`, and a `π₀`-section
`s` over `liftOpen V`. -/
private structure GluingStage {X : Type u} [TopologicalSpace X] (A : ℕ → Set X)
    (H : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) (n : ℕ) where
  U : Opens X
  V : Opens X
  hAU : A n ⊆ (U : Set X)
  hclUV : closure (U : Set X) ⊆ (V : Set X)
  s : spacesπ₀.obj (.mk (sheafValue H (liftOpen V)))

/-- **Global section existence from a countable closed cover.** Let `X` be a paracompact Hausdorff
space, `A : ℕ → Set X` any countable closed cover (`∀ n, IsClosed (A n)` and `⋃ n, A n = univ`,
with neither monotonicity nor final topology assumed), and `H ∈ Shv(ULift X)`. If the inverse
image of `H` to every `A n` is terminal, then `H` admits a global section. -/
theorem exists_globalSection_of_isFinal_sheafPullback_closedCover
    {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {A : ℕ → Set X} (hClosed : ∀ n, IsClosed (A n)) (hCov : (⋃ n, A n) = Set.univ)
    (H : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (hFinal : ∀ n, IsFinal (sheavesOfSpace (ULift.{u + 1} (A n)) spaces.{u})
      ((sheafPullback (stageIncl A n)).app (op ⦋0⦌) H)) :
    Nonempty ((spaces.vertexEquiv ((sheafGlobalSections (ULift.{u + 1} X) spaces.{u}).app (op ⦋0⦌) H)).obj _⦋0⦌) := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  -- Base case `n = 0`.
  have h0_exists : Nonempty (GluingStage A H 0) := by
    obtain ⟨⟨V₀, hA₀V₀, ⟨s₀⟩⟩, _⟩ :=
      exists_section_and_agree_near_closed (hClosed 0) H (hFinal 0)
    obtain ⟨U₀, hU₀Open, hA₀U₀, hclU₀V₀⟩ :=
      normal_exists_closure_subset (hClosed 0) V₀.isOpen hA₀V₀
    exact ⟨⟨⟨U₀, hU₀Open⟩, V₀, hA₀U₀, hclU₀V₀, s₀⟩⟩
  -- Inductive step: from stage `n` to stage `n + 1` via normality separation and binary descent.
  have hStep : ∀ (n : ℕ) (st : GluingStage A H n),
      ∃ st' : GluingStage A H (n + 1),
        ∃ hLe : st.U ≤ st'.U,
          spacesπ₀.map (homMk (restEdge H (φ.symm.monotone
            (hLe.trans (subset_closure.trans st'.hclUV))))) st'.s =
          spacesπ₀.map (homMk (restEdge H (φ.symm.monotone
            (subset_closure.trans st.hclUV)))) st.s := by
    intro n st
    let B : Set X := closure (st.U : Set X)
    let A' : Set X := A (n + 1)
    have hBclosed : IsClosed B := isClosed_closure
    have hA'closed : IsClosed A' := hClosed (n + 1)
    -- Step 1: local section `t` on an open neighborhood `W` of `A'`.
    obtain ⟨⟨W, hA'W, ⟨t⟩⟩, _⟩ :=
      exists_section_and_agree_near_closed hA'closed H (hFinal (n + 1))
    -- Step 2: shrink to an open `O ≤ st.V ⊓ W` around `B ∩ A'` where `st.s` and `t` agree in `π₀`.
    have hBA'_closed : IsClosed (B ∩ A') := hBclosed.inter hA'closed
    have hBA'_final : IsFinal (sheavesOfSpace (ULift.{u + 1} (B ∩ A' : Set X)) spaces.{u})
        ((sheafPullback (uliftSubtypeIncl (B ∩ A'))).app (op ⦋0⦌) H) :=
      isFinal_sheafPullback_subset Set.inter_subset_right (hFinal (n + 1))
    have hBA'_sub : B ∩ A' ⊆ ((st.V ⊓ W : Opens X) : Set X) :=
      fun x hx ↦ ⟨st.hclUV hx.1, hA'W hx.2⟩
    let sV_VW := spacesπ₀.map (homMk (restEdge H (φ.symm.monotone (inf_le_left : st.V ⊓ W ≤ st.V)))) st.s
    let tW_VW := spacesπ₀.map (homMk (restEdge H (φ.symm.monotone (inf_le_right : st.V ⊓ W ≤ W)))) t
    obtain ⟨_, hAgree⟩ := exists_section_and_agree_near_closed hBA'_closed H hBA'_final
    obtain ⟨O, hO_VW, hBA'_O, hEqO⟩ := hAgree (st.V ⊓ W) hBA'_sub sV_VW tW_VW
    -- Step 3: separate closed disjoint `B \ O` and `A' \ O` by disjoint opens `P, Q`.
    have hBO_closed : IsClosed (B \ (O : Set X)) := hBclosed.sdiff O.isOpen
    have hAO_closed : IsClosed (A' \ (O : Set X)) := hA'closed.sdiff O.isOpen
    have hDisjBA : Disjoint (B \ (O : Set X)) (A' \ (O : Set X)) :=
      Set.disjoint_left.2 fun x hxB hxA ↦ hxB.2 (hBA'_O ⟨hxB.1, hxA.1⟩)
    obtain ⟨Pset, Qset, hPopen, hQopen, hBP, hAQ, hDisjPQ⟩ :=
      normal_separation hBO_closed hAO_closed hDisjBA
    let P : Opens X := ⟨Pset, hPopen⟩
    let Q : Opens X := ⟨Qset, hQopen⟩
    -- Step 4: set `V₁ = (P ⊔ O) ⊓ st.V`, `V₂ = (Q ⊔ O) ⊓ W`, so `V₁ ⊓ V₂ = O`.
    let V₁ : Opens X := (P ⊔ O) ⊓ st.V
    let V₂ : Opens X := (Q ⊔ O) ⊓ W
    have hV₁_le : V₁ ≤ st.V := inf_le_right
    have hV₂_le : V₂ ≤ W := inf_le_right
    have hO_le_V₁ : O ≤ V₁ := le_inf le_sup_right (hO_VW.trans inf_le_left)
    have hO_le_V₂ : O ≤ V₂ := le_inf le_sup_right (hO_VW.trans inf_le_right)
    have hInfEq : V₁ ⊓ V₂ = O := by
      apply le_antisymm
      · intro x hx
        rcases hx.1.1 with hxP | hxO
        · rcases hx.2.1 with hxQ | hxO
          · exact False.elim (Set.disjoint_left.1 hDisjPQ hxP hxQ)
          · exact hxO
        · exact hxO
      · exact le_inf hO_le_V₁ hO_le_V₂
    have hB_V₁ : B ⊆ (V₁ : Set X) := by
      intro x hxB
      refine ⟨?_, st.hclUV hxB⟩
      by_cases hxO : x ∈ (O : Set X)
      · exact Or.inr hxO
      · exact Or.inl (hBP ⟨hxB, hxO⟩)
    have hA'_V₂ : A' ⊆ (V₂ : Set X) := by
      intro x hxA
      refine ⟨?_, hA'W hxA⟩
      by_cases hxO : x ∈ (O : Set X)
      · exact Or.inr hxO
      · exact Or.inl (hAQ ⟨hxA, hxO⟩)
    -- Step 5: binary descent on `liftOpen V₁` and `liftOpen V₂`.
    let s₁ := spacesπ₀.map (homMk (restEdge H (φ.symm.monotone hV₁_le))) st.s
    let s₂ := spacesπ₀.map (homMk (restEdge H (φ.symm.monotone hV₂_le))) t
    have hInfLift : liftOpen V₁ ⊓ liftOpen V₂ = liftOpen O := by
      rw [← map_inf, hInfEq]
    have hAgree12 :
        spacesπ₀.map (homMk (restEdge H (inf_le_left : liftOpen V₁ ⊓ liftOpen V₂ ≤ liftOpen V₁))) s₁ =
        spacesπ₀.map (homMk (restEdge H (inf_le_right : liftOpen V₁ ⊓ liftOpen V₂ ≤ liftOpen V₂))) s₂ := by
      dsimp only [s₁, s₂]
      rw [spacesπ₀_map_restEdge_comp, spacesπ₀_map_restEdge_comp]
      have hL : spacesπ₀.map (homMk (restEdge H (φ.symm.monotone (hO_VW.trans inf_le_left)))) st.s =
          spacesπ₀.map (homMk (restEdge H (φ.symm.monotone (hO_VW.trans inf_le_right)))) t := by
        rw [← spacesπ₀_map_restEdge_comp H (φ.symm.monotone hO_VW) (φ.symm.monotone inf_le_left),
          ← spacesπ₀_map_restEdge_comp H (φ.symm.monotone hO_VW) (φ.symm.monotone inf_le_right)]
        exact hEqO
      have hCastEq : ∀ {U₁' U₂' A : Opens (ULift.{u + 1} X)} (hEq : U₁' = U₂')
          (h1 : U₁' ≤ A) (h2 : U₂' ≤ A) (a : spacesπ₀.obj (.mk (sheafValue H A))),
          spacesπ₀.map (eqToHom (congrArg (fun U ↦ HomotopyCategory.mk (sheafValue H U)) hEq))
            (spacesπ₀.map (homMk (restEdge H h1)) a) =
          spacesπ₀.map (homMk (restEdge H h2)) a := by
        intro U₁' U₂' A hEq h1 h2 a
        subst hEq
        simp
      have hInj : Function.Injective (spacesπ₀.map
          (eqToHom (congrArg (fun U ↦ HomotopyCategory.mk (sheafValue H U)) hInfLift))) := by
        have : IsIso (spacesπ₀.map
            (eqToHom (congrArg (fun U ↦ HomotopyCategory.mk (sheafValue H U)) hInfLift))) :=
          inferInstance
        exact ((CategoryTheory.isIso_iff_bijective _).1 this).1
      exact hInj ((hCastEq hInfLift _ (φ.symm.monotone (hO_VW.trans inf_le_left)) st.s).trans
        (hL.trans (hCastEq hInfLift _ (φ.symm.monotone (hO_VW.trans inf_le_right)) t).symm))
    obtain ⟨sSup, hsSup₁, _⟩ := exists_π₀_sup_of_eq_inf H (liftOpen V₁) (liftOpen V₂) s₁ s₂ hAgree12
    have hSupLift : liftOpen V₁ ⊔ liftOpen V₂ = liftOpen (V₁ ⊔ V₂) := (map_sup _ V₁ V₂).symm
    let sNew : spacesπ₀.obj (.mk (sheafValue H (liftOpen (V₁ ⊔ V₂)))) :=
      spacesπ₀.map (eqToHom (congrArg (fun U ↦ HomotopyCategory.mk (sheafValue H U)) hSupLift)) sSup
    have hsNew_V₁ : spacesπ₀.map (homMk (restEdge H (φ.symm.monotone (le_sup_left : V₁ ≤ V₁ ⊔ V₂)))) sNew = s₁ := by
      dsimp only [sNew]
      rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
      have hEqEdge : ∀ {U₁' U₂' : Opens (ULift.{u + 1} X)} (hEq : U₁' = U₂')
          (h1 : liftOpen V₁ ≤ U₁') (h2 : liftOpen V₁ ≤ U₂'),
          eqToHom (congrArg (fun U ↦ HomotopyCategory.mk (sheafValue H U)) hEq) ≫
            homMk (restEdge H h2) = homMk (restEdge H h1) := by
        intro U₁' U₂' hEq h1 h2
        subst hEq
        simp
      rw [hEqEdge hSupLift (le_sup_left : liftOpen V₁ ≤ liftOpen V₁ ⊔ liftOpen V₂)
        (φ.symm.monotone (le_sup_left : V₁ ≤ V₁ ⊔ V₂))]
      exact hsSup₁
    -- Step 6: choose `U'` containing `B ∪ A'` with `closure U' ⊆ V₁ ⊔ V₂` by normality.
    have hBA'_union_sub : B ∪ A' ⊆ ((V₁ ⊔ V₂ : Opens X) : Set X) :=
      Set.union_subset (hB_V₁.trans Set.subset_union_left) (hA'_V₂.trans Set.subset_union_right)
    obtain ⟨U'set, hU'open, hBA'_U', hclU'_sub⟩ :=
      normal_exists_closure_subset (hBclosed.union hA'closed) (V₁ ⊔ V₂).isOpen hBA'_union_sub
    let U' : Opens X := ⟨U'set, hU'open⟩
    have hA'_U' : A' ⊆ (U' : Set X) := Set.subset_union_right.trans hBA'_U'
    have hU_U' : st.U ≤ U' := subset_closure.trans (Set.subset_union_left.trans hBA'_U')
    refine ⟨⟨U', V₁ ⊔ V₂, hA'_U', hclU'_sub, sNew⟩, hU_U', ?_⟩
    -- Compare restrictions to `st.U` via `V₁`.
    have hU_V₁ : st.U ≤ V₁ := subset_closure.trans hB_V₁
    have h1 : spacesπ₀.map (homMk (restEdge H (φ.symm.monotone
          (hU_U'.trans (subset_closure.trans hclU'_sub))))) sNew =
        spacesπ₀.map (homMk (restEdge H (φ.symm.monotone hU_V₁)))
          (spacesπ₀.map (homMk (restEdge H (φ.symm.monotone (le_sup_left : V₁ ≤ V₁ ⊔ V₂)))) sNew) := by
      rw [spacesπ₀_map_restEdge_comp]
    rw [h1, hsNew_V₁]
    dsimp only [s₁]
    rw [spacesπ₀_map_restEdge_comp]
  -- Build the sequence `seq : ∀ n, GluingStage A H n` by recursion.
  let seq : ∀ n : ℕ, GluingStage A H n :=
    Nat.rec (Classical.choice h0_exists) (fun n st ↦ (hStep n st).choose)
  have hSeqLe (n : ℕ) : (seq n).U ≤ (seq (n + 1)).U := (hStep n (seq n)).choose_spec.choose
  have hSeqCompat (n : ℕ) :
      spacesπ₀.map (homMk (restEdge H (φ.symm.monotone
        ((hSeqLe n).trans (subset_closure.trans (seq (n + 1)).hclUV))))) (seq (n + 1)).s =
      spacesπ₀.map (homMk (restEdge H (φ.symm.monotone
        (subset_closure.trans (seq n).hclUV)))) (seq n).s :=
    (hStep n (seq n)).choose_spec.choose_spec
  let U : ℕ → Opens (ULift.{u + 1} X) := fun n ↦ liftOpen (seq n).U
  have hUMono : Monotone U := monotone_nat_of_le_succ fun n ↦ φ.symm.monotone (hSeqLe n)
  have hUCov : (⋃ n, (U n : Set (ULift.{u + 1} X))) = Set.univ := by
    ext ⟨x⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.1 (hCov.symm ▸ Set.mem_univ x)
    exact ⟨n, (seq n).hAU hxn⟩
  let γ (n : ℕ) : spacesπ₀.obj (.mk (sheafValue H (U n))) :=
    spacesπ₀.map (homMk (restEdge H (φ.symm.monotone
      (subset_closure.trans (seq n).hclUV)))) (seq n).s
  have hγ (n : ℕ) :
      spacesπ₀.map (homMk (restEdge H (hUMono (Nat.le_succ n)))) (γ (n + 1)) = γ n := by
    dsimp only [γ]
    rw [spacesπ₀_map_restEdge_comp]
    exact hSeqCompat n
  exact exists_globalSection_of_increasingOpenCover H U hUMono hUCov γ hγ

/-- **Effective epimorphism on global sections from stagewise equivalences.** -/
private theorem isEffectiveEpimorphism_sheafGlobalSections_of_forall_isIso_sheafPullback_closedCover
    {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {A : ℕ → Set X} (hClosed : ∀ n, IsClosed (A n)) (hCov : (⋃ n, A n) = Set.univ)
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (f : Edge F G)
    (hf : ∀ n, IsIso (homMk (f.map (sheafPullback (stageIncl A n))))) :
    IsEffectiveEpimorphism (f.map (sheafGlobalSections (ULift.{u + 1} X) spaces.{u})) := by
  let Γ := sheafGlobalSections (ULift.{u + 1} X) spaces.{u}
  let cF := constantSheafFunctor (ULift.{u + 1} X)
  have hAdj := constantSheafFunctor_isLeftAdjoint (ULift.{u + 1} X)
  let adj := hAdj.nonempty_adjunction.some
  rw [isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀]
  intro y
  obtain ⟨g, rfl⟩ := π₀.mk_surjective y
  obtain ⟨eg, heg⟩ := exists_edge_onePointSpace (Γ.app (op ⦋0⦌) G) g
  -- Transpose `eg : onePointSpace ⟶ Γ G` across `cF ⊣ Γ` to `s : t ⟶ G` where `t = cF(onePointSpace)`.
  let pt : spaces.{u} _⦋0⦌ := spaces.ofKan onePointSpace
  let t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    cF.app (op ⦋0⦌) pt
  have htFinal : IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}) t :=
    isFinal_map_of_isLeftExact (isLeftExact_constantSheafFunctor (ULift.{u + 1} X))
      isFinal_onePointSpace
  have hHomEq : (HomotopyCategory.mk t ⟶ HomotopyCategory.mk G) =
      ((mapHomotopyCategory cF).obj (HomotopyCategory.mk pt) ⟶ HomotopyCategory.mk G) := rfl
  obtain ⟨s, hs⟩ : ∃ s : Edge t G,
      homMk s = (adj.homEquiv (HomotopyCategory.mk pt) (HomotopyCategory.mk G)).symm (homMk eg) :=
    exists_edge_of_homotopyCategory_hom
      ((adj.homEquiv (HomotopyCategory.mk pt) (HomotopyCategory.mk G)).symm (homMk eg))
  -- Form the pullback `H = t ×_G F` in `Shv(ULift X)`.
  have hCart : IsCartesianFibration
      (arrowEndpoint (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) 1) :=
    (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X)).connectivityAmbient.isCartesianFibration
  obtain ⟨H, p, q', sq, hsqPb, hsqSides⟩ := exists_isPullbackSquare_isSquareWithSides hCart s f
  -- For each `n`, `sheafPullback (stageIncl A n)` sends `H` to a final object.
  have hHFinal (n : ℕ) : IsFinal (sheavesOfSpace (ULift.{u + 1} (A n)) spaces.{u})
      ((sheafPullback (stageIncl A n)).app (op ⦋0⦌) H) := by
    let Ln := sheafPullback (stageIncl A n)
    have hLnLex : IsLeftExact Ln := isLeftExact_sheafPullback (stageIncl A n)
    have hPbN : IsPullbackSquare (sq ≫ Ln) := isPullbackSquare_postcomp_of_isLeftExact hLnLex hsqPb
    have hSidesN := hsqSides.map Ln
    have hpIso : IsIso (homMk (p.map Ln)) :=
      hPbN.isIso_homMk_left_of_isIso_right hSidesN (hf n)
    have htFinalN : IsFinal _ (Ln.app (op ⦋0⦌) t) :=
      isFinal_map_of_isLeftExact hLnLex htFinal
    exact isFinal_of_iso_obj (asIso (homMk (p.map Ln))).symm htFinalN
  -- Extract a global section `h₀` of `H`.
  obtain ⟨h₀⟩ := exists_globalSection_of_isFinal_sheafPullback_closedCover hClosed hCov H hHFinal
  -- Push `h₀` forward to `Γ F` via `Γ q'`.
  let x₀ : π₀ (spaces.vertexEquiv (Γ.app (op ⦋0⦌) F)).obj :=
    spacesπ₀.map (homMk (q'.map Γ)) (π₀.mk h₀)
  refine ⟨x₀, ?_⟩
  rw [← spacesπ₀_map_homMk_eq_mapπ₀]
  dsimp only [x₀]
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
  have hSqComm : homMk (q'.map Γ) ≫ homMk (f.map Γ) = homMk (p.map Γ) ≫ homMk (s.map Γ) := by
    have h := congrArg (mapHomotopyCategory Γ).map hsqSides.homMk_comp_eq
    simp only [Functor.map_comp, mapHomotopyCategory_map_homMk] at h
    exact h.symm
  rw [hSqComm, Functor.map_comp, CategoryTheory.comp_apply]
  -- Compare `(Γ s) ((Γ p) (π₀.mk h₀))` with `π₀.mk g` using finality of `Γ t` and adjunction unit.
  have hΓtFinal : IsFinal spaces.{u} (Γ.app (op ⦋0⦌) t) :=
    isFinal_map_of_isLeftExact (isLeftExact_sheafEvaluation admitsFiniteColimits_op_spaces ⊤) htFinal
  have hSubΓt : Subsingleton (spacesπ₀.obj (.mk (Γ.app (op ⦋0⦌) t))) :=
    subsingleton_π₀_of_isFinal_spaces hΓtFinal
  have hEqAdj : adj.unit.app (HomotopyCategory.mk pt) ≫ homMk (s.map Γ) = homMk eg := by
    have h1 : adj.homEquiv (HomotopyCategory.mk pt) (HomotopyCategory.mk G) (homMk s) =
        adj.unit.app (HomotopyCategory.mk pt) ≫
          (mapHomotopyCategory Γ).map (homMk s) :=
      adj.homEquiv_apply (HomotopyCategory.mk pt) (HomotopyCategory.mk G) (homMk s)
    rw [mapHomotopyCategory_map_homMk] at h1
    rw [hs, Equiv.apply_symm_apply] at h1
    exact h1.symm
  have hUnitPt : spacesπ₀.map (homMk (p.map Γ)) (π₀.mk h₀) =
      spacesπ₀.map (adj.unit.app (HomotopyCategory.mk pt)) (π₀.mk PUnit.unit) :=
    Subsingleton.elim _ _
  rw [hUnitPt]
  have hCompApply : spacesπ₀.map (homMk (s.map Γ))
      (spacesπ₀.map (adj.unit.app (HomotopyCategory.mk pt)) (π₀.mk PUnit.unit)) =
      spacesπ₀.map (adj.unit.app (HomotopyCategory.mk pt) ≫ homMk (s.map Γ)) (π₀.mk PUnit.unit) := by
    change (spacesπ₀.map (adj.unit.app (HomotopyCategory.mk pt)) ≫ spacesπ₀.map (homMk (s.map Γ)))
      (π₀.mk PUnit.unit) = _
    rw [← Functor.map_comp]
  rw [hCompApply, hEqAdj]
  exact (spacesπ₀_map_homMk eg (π₀.mk PUnit.unit)).trans ((mapπ₀_mk _ _).trans (congrArg π₀.mk heg))

/-- **Global-section equivalence from stagewise equivalences along a countable closed cover.**
Iterates the relative diagonal construction using left exactness of `sheafPullback` and
`sheafGlobalSections`, obtaining `∞`-connectivity in `spaces.{u}` and hence an equivalence by
Whitehead's theorem (`IsNConnective.isIso_homMk_spaces`). -/
theorem isIso_sheafGlobalSections_of_forall_isIso_sheafPullback_closedCover
    {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {A : ℕ → Set X} (hClosed : ∀ n, IsClosed (A n)) (hCov : (⋃ n, A n) = Set.univ)
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (f : Edge F G)
    (hf : ∀ n, IsIso (homMk (f.map (sheafPullback (stageIncl A n))))) :
    IsIso (homMk (f.map (sheafGlobalSections (ULift.{u + 1} X) spaces.{u}))) := by
  let Γ := sheafGlobalSections (ULift.{u + 1} X) spaces.{u}
  have hΓLex : IsLeftExact Γ := isLeftExact_sheafEvaluation admitsFiniteColimits_op_spaces ⊤
  have hConn (m : ℕ) : ∀ {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
      (f : Edge F G),
      (∀ n, IsIso (homMk (f.map (sheafPullback (stageIncl A n))))) →
      IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (f.map Γ) := by
    induction m with
    | zero =>
      intro F G f hf
      exact (isNConnective_zero_iff _).2
        (isEffectiveEpimorphism_sheafGlobalSections_of_forall_isIso_sheafPullback_closedCover
          hClosed hCov f hf)
    | succ m ih =>
      intro F G f hf
      -- Build the self-pullback `Q = F ×_G F` and diagonal `δ : F ⟶ Q` in `Shv(ULift X)`.
      have hCart : IsCartesianFibration
          (arrowEndpoint (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) 1) :=
        (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X)).connectivityAmbient.isCartesianFibration
      obtain ⟨Q, q₁, q₂, sq, hsqPb, hsqSides⟩ := exists_isPullbackSquare_isSquareWithSides hCart f f
      obtain ⟨χ, hχ, -⟩ :=
        hsqPb.exists_hom hsqSides.left hsqSides.top hsqSides.bottom hsqSides.right (𝟙 _) (𝟙 _) rfl
      obtain ⟨δ, hδ⟩ : ∃ δ : Edge F Q, homMk δ = χ := exists_edge_of_homotopyCategory_hom χ
      rw [← hδ] at hχ
      -- For every `n`, `sheafPullback (stageIncl A n)` sends `δ` to an equivalence.
      have hδStage (n : ℕ) : IsIso (homMk (δ.map (sheafPullback (stageIncl A n)))) := by
        let Ln := sheafPullback (stageIncl A n)
        have hLnLex : IsLeftExact Ln := isLeftExact_sheafPullback (stageIncl A n)
        have hPbN : IsPullbackSquare (sq ≫ Ln) := isPullbackSquare_postcomp_of_isLeftExact hLnLex hsqPb
        have hSidesN := hsqSides.map Ln
        have hq₁Iso : IsIso (homMk (q₁.map Ln)) :=
          hPbN.isIso_homMk_left_of_isIso_right hSidesN (hf n)
        have hSecN : homMk (δ.map Ln) ≫ homMk (q₁.map Ln) = 𝟙 _ := by
          have h := congrArg (mapHomotopyCategory Ln).map hχ
          rw [Functor.map_comp, CategoryTheory.Functor.map_id,
            mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at h
          exact h
        have hCompIso : IsIso (homMk (δ.map Ln) ≫ homMk (q₁.map Ln)) := by
          rw [hSecN]; exact IsIso.id _
        exact IsIso.of_isIso_comp_right (homMk (δ.map Ln)) (homMk (q₁.map Ln))
      -- Push the self-pullback square and diagonal section to `spaces.{u}` via `Γ`.
      have hSecΓ : homMk (δ.map Γ) ≫ homMk (q₁.map Γ) = 𝟙 _ := by
        have h := congrArg (mapHomotopyCategory Γ).map hχ
        rw [Functor.map_comp, CategoryTheory.Functor.map_id,
          mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at h
        exact h
      refine (isInfinityTopos_spaces.connectivityAmbient.isNConnective_succ_iff_of_isPullbackSquare
        (isPullbackSquare_postcomp_of_isLeftExact hΓLex hsqPb) (hsqSides.map Γ) hSecΓ m).2 ?_
      exact ⟨isEffectiveEpimorphism_sheafGlobalSections_of_forall_isIso_sheafPullback_closedCover
        hClosed hCov f hf, ih δ hδStage⟩
  exact (isNConnective_top_iff.2 fun m ↦ hConn m f hf).isIso_homMk_spaces

/-- **Closed-cover equivalence detection (joint conservativity).**
Let `X` be a paracompact Hausdorff space and `A : ℕ → Set X` any countable closed cover of `X`
(neither monotonicity nor the final topology is required). A morphism `f : F ⟶ G` in
`Shv(ULift X)` is an equivalence if (and only if) its inverse image along every inclusion
`A n ↪ X` is an equivalence in `Shv(ULift (A n))`.

This is proved by applying `isIso_sheafGlobalSections_of_forall_isIso_sheafPullback_closedCover`
to every open `F_σ` subset `W ∈ paracompactOpenBasis X` and using basis detection
(`isIso_homMk_of_forall_mem_basis`). -/
theorem isIso_of_forall_isIso_sheafPullback_closedCover
    {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {A : ℕ → Set X} (hClosed : ∀ n, IsClosed (A n)) (hCov : (⋃ n, A n) = Set.univ)
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (f : Edge F G)
    (hf : ∀ n, IsIso (homMk (f.map (sheafPullback (stageIncl A n))))) :
    IsIso (homMk f) := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  let B : Set (Opens (ULift.{u + 1} X)) :=
    {V | ((φ V : Opens X) : Set X) ∈ paracompactOpenBasis X}
  have hB_basis : Opens.IsBasis B := by
    rw [Opens.isBasis_iff_nbhd]
    intro U ⟨x⟩ hxU
    have hxφU : x ∈ ((φ U : Opens X) : Set X) := hxU
    obtain ⟨W, hWmem, hxW, hWU⟩ :=
      (isTopologicalBasis_paracompactOpenBasis (X := X)).isOpen_iff.1 (φ U).isOpen x hxφU
    let Wopen : Opens X := ⟨W, hWmem.1⟩
    refine ⟨liftOpen Wopen, ?_, hxW, fun ⟨y⟩ hy ↦ hWU hy⟩
    change ((φ (liftOpen Wopen) : Opens X) : Set X) ∈ paracompactOpenBasis X
    rw [φ.apply_symm_apply]
    exact hWmem
  have hB_inf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B := by
    intro V hV W hW
    change ((φ (V ⊓ W) : Opens X) : Set X) ∈ paracompactOpenBasis X
    rw [map_inf]
    exact inter_mem_paracompactOpenBasis hV hW
  refine isIso_homMk_of_forall_mem_basis hB_basis hB_inf fun V hV ↦ ?_
  let W : Opens X := φ V
  have hWmem : (W : Set X) ∈ paracompactOpenBasis X := hV
  have : ParacompactSpace (W : Set X) := paracompactSpace_of_mem_paracompactOpenBasis hWmem
  let jW : C(ULift.{u + 1} (W : Set X), ULift.{u + 1} X) := uliftSubtypeIncl (W : Set X)
  have hjW : IsOpenEmbedding jW :=
    Homeomorph.ulift.symm.isOpenEmbedding.comp
      (W.isOpen.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding)
  let A_W : ℕ → Set (W : Set X) := fun n ↦ (Subtype.val : ↥(W : Set X) → X) ⁻¹' A n
  have hAW_closed (n : ℕ) : IsClosed (A_W n) := (hClosed n).preimage continuous_subtype_val
  have hAW_cov : (⋃ n, A_W n) = Set.univ := by
    ext ⟨x, hxW⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true, A_W]
    exact Set.mem_iUnion.1 (hCov.symm ▸ Set.mem_univ x)
  let fW := f.map (sheafOpenRestriction hjW spaces.{u})
  -- For each `n`, `sheafOpenRestriction hjW ≫ sheafPullback (stageIncl A_W n)` is homotopic to
  -- `sheafPullback (stageIncl A n) ≫ sheafPullback k_n`.
  have hfW (n : ℕ) : IsIso (homMk (fW.map (sheafPullback (stageIncl A_W n)))) := by
    let k_n : C(ULift.{u + 1} (A_W n), ULift.{u + 1} (A n)) :=
      uliftContinuousMap.{u, u + 1} ⟨fun x ↦ ⟨x.1.1, x.2⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    have hCompCont : jW.comp (stageIncl A_W n) = (stageIncl A n).comp k_n := by
      ext ⟨x⟩; rfl
    have hOpenEq : AreHomotopic (sheafOpenRestriction hjW spaces.{u}) (sheafPullback jW) :=
      IsQuasicategoryLeftAdjoint.areHomotopic_leftAdjoint_of_universe
        (sheafOpenRestriction_isLeftAdjoint hjW spaces.{u})
        (sheafPullback_isLeftAdjoint jW)
    have hHom : AreHomotopic (sheafPullback (stageIncl A n) ≫ sheafPullback k_n)
        (sheafOpenRestriction hjW spaces.{u} ≫ sheafPullback (stageIncl A_W n)) :=
      ((areHomotopic_sheafPullback_comp k_n (stageIncl A n)).symm.trans (by
        rw [← hCompCont]
        exact areHomotopic_sheafPullback_comp (stageIncl A_W n) jW)).trans
        (hOpenEq.symm.comp_right _)
    have hKN : IsIso (homMk ((f.map (sheafPullback (stageIncl A n))).map (sheafPullback k_n))) := by
      have h := (mapHomotopyCategory (sheafPullback k_n)).map_isIso
        (homMk (f.map (sheafPullback (stageIncl A n))))
      simpa only [mapHomotopyCategory_map_homMk] using h
    have hMap := isIso_map_of_areHomotopic hHom (f := f) (by
      exact isIso_homMk_of_edge_eq _ _ rfl hKN)
    exact isIso_homMk_of_edge_eq _ _ rfl hMap
  have hGlobIso := isIso_sheafGlobalSections_of_forall_isIso_sheafPullback_closedCover
    hAW_closed hAW_cov fW hfW
  -- Identify `fW.map sheafGlobalSections` with `sheafValueMap f V`.
  have hImgW : imageOpens hjW ⊤ = V := by
    ext ⟨x⟩
    constructor
    · rintro ⟨⟨⟨z, hzW⟩⟩, -, hEq⟩
      have hzx : z = x := congrArg ULift.down hEq
      have hxW : x ∈ W := hzx ▸ hzW
      exact (φ.symm_apply_apply V ▸ hxW : ULift.up x ∈ V)
    · intro hxV
      have hxW : x ∈ W := by
        change ULift.up x ∈ V at hxV
        exact hxV
      exact ⟨ULift.up ⟨x, hxW⟩, trivial, rfl⟩
  have hEdgeEq : (fW.map (sheafGlobalSections (ULift.{u + 1} (W : Set X)) spaces.{u})).edge =
      (sheafValueMap f V).edge := by
    dsimp only [fW, sheafValueMap]
    change ((sheafOpenRestriction hjW spaces.{u} ≫
      sheafGlobalSections (ULift.{u + 1} (W : Set X)) spaces.{u}).app (op ⦋1⦌)) f.edge = _
    rw [sheafGlobalSections, sheafOpenRestriction_sheafEvaluation, hImgW]
    rfl
  exact isIso_homMk_of_edge_eq
    (fW.map (sheafGlobalSections (ULift.{u + 1} (W : Set X)) spaces.{u}))
    (sheafValueMap f V) hEdgeEq hGlobIso

end ClosedCoverDetection

/-! ### Section 6: Unconditional HTT Proposition 7.1.5.8 and Remark 7.1.5.10 -/

section Unconditional7158And71510

/-- Helper: if `L ⊣ R` is an adjunction of quasicategories whose homotopy-category adjunction
`adj` has every unit component and every counit component invertible, then both `L` and `R` are
categorical equivalences. -/
private theorem categoricalEquivalences_of_adjunction_isIso_unit_counit
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (hLR : IsQuasicategoryLeftAdjoint L R)
    (adj : mapHomotopyCategory L ⊣ mapHomotopyCategory R)
    (hUnit : ∀ x : C _⦋0⦌, IsIso (adj.unit.app (HomotopyCategory.mk x)))
    (hCounit : ∀ y : D _⦋0⦌, IsIso (adj.counit.app (HomotopyCategory.mk y))) :
    SSet.categoricalEquivalences L ∧ SSet.categoricalEquivalences R := by
  have : ∀ x : C.HomotopyCategory, IsIso (adj.unit.app x) := fun x ↦ by
    obtain ⟨x₀, rfl⟩ : ∃ x₀, HomotopyCategory.mk x₀ = x := ⟨HomotopyCategory.objEquiv x, rfl⟩
    exact hUnit x₀
  have : ∀ y : D.HomotopyCategory, IsIso (adj.counit.app y) := fun y ↦ by
    obtain ⟨y₀, rfl⟩ : ∃ y₀, HomotopyCategory.mk y₀ = y := ⟨HomotopyCategory.objEquiv y, rfl⟩
    exact hCounit y₀
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app adj.unit
  have : IsIso adj.counit := NatIso.isIso_of_isIso_app adj.counit
  let eHo : C.HomotopyCategory ≌ D.HomotopyCategory := adj.toEquivalence
  let : (mapHomotopyCategory L).IsEquivalence := eHo.isEquivalence_functor
  have hLCat : SSet.categoricalEquivalences L := hLR.categoricalEquivalences_left
  obtain ⟨s, hs₁, hs₂⟩ := (categoricalEquivalences_iff_exists_inverse L).1 hLCat
  have hs₁' : AreHomotopic (L ≫ s) (𝟙 C) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs₁
  have hs₂' : AreHomotopic (s ≫ L) (𝟙 D) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs₂
  have hAdjS : IsQuasicategoryLeftAdjoint L s := isQuasicategoryLeftAdjoint_of_areHomotopic_id hs₁' hs₂'
  have hRS : AreHomotopic R s := hLR.areHomotopic_rightAdjoint hAdjS
  have hRCat : SSet.categoricalEquivalences R :=
    (categoricalEquivalences_iff_exists_inverse R).2
      ⟨L, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ((hRS.comp_right L).trans hs₂'),
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ((hRS.comp_left L).trans hs₁')⟩
  exact ⟨hLCat, hRCat⟩

/-- **Unconditional comparison equivalence for weak closed exhaustions (HTT Proposition 7.1.5.8).**
Let `X` be a paracompact Hausdorff space and `A : ℕ → Set X` any weak closed exhaustion
(`IsSequentialDirectLimit A`, `∀ n, IsClosed (A n)` — with no hypercompleteness, covering
dimension, or open-interior assumption). Then there exists a comparison geometric morphism
`φ : limit (strictClosedExhaustionTower A hSeq.mono) ⟶ Shv(ULift X)` whose inverse image and
pushforward are both categorical equivalences and whose stage projections recover the inverse
images `sheafPullback (stageIncl A m)`. -/
theorem exists_closedExhaustionEquivalence_geometricMorphism
    {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {A : ℕ → Set X}
    (hSeq : IsSequentialDirectLimit A) (hClosed : ∀ n, IsClosed (A n)) :
    let E := strictClosedExhaustionTower A hSeq.mono
    letI : (limit E).Quasicategory := quasicategory_limit_strictClosedExhaustionTower A hSeq.mono
    ∃ (φ : GeometricMorphism.{u, u + 1} (limit E)
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})),
      (∀ m : ℕ, AreHomotopic
        (φ.inverseImage ≫ limit.π E (towerStage m))
        (sheafPullback (stageIncl A m) ≫ strictClosedExhaustionStageEquiv A hSeq.mono m)) ∧
      SSet.categoricalEquivalences φ.inverseImage ∧
      SSet.categoricalEquivalences φ.pushforward := by
  let E := strictClosedExhaustionTower A hSeq.mono
  let : (limit E).Quasicategory := quasicategory_limit_strictClosedExhaustionTower A hSeq.mono
  obtain ⟨φ, hComp, hCounit, _, _, _, _, _⟩ :=
    exists_closedExhaustionComparison_geometricMorphism hSeq hClosed
  let adj := φ.adjunction.nonempty_adjunction.some
  have hUnitIso (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
      IsIso (adj.unit.app (HomotopyCategory.mk F)) := by
    obtain ⟨u, hu⟩ := exists_edge_of_homotopyCategory_hom (adj.unit.app (HomotopyCategory.mk F))
    rw [← hu]
    -- By the left triangle identity and counit invertibility, `φ^*(u)` is an isomorphism.
    have hCounitLF : IsIso (adj.counit.app
        ((mapHomotopyCategory φ.inverseImage).obj (HomotopyCategory.mk F))) :=
      hCounit adj (φ.inverseImage.app (op ⦋0⦌) F)
    have hTri := adj.left_triangle_components (HomotopyCategory.mk F)
    rw [← hu] at hTri
    have hCompTri : IsIso ((mapHomotopyCategory φ.inverseImage).map (homMk u) ≫
        adj.counit.app ((mapHomotopyCategory φ.inverseImage).obj (HomotopyCategory.mk F))) := by
      rw [hTri]; exact IsIso.id _
    have hLuIso : IsIso ((mapHomotopyCategory φ.inverseImage).map (homMk u)) :=
      IsIso.of_isIso_comp_right ((mapHomotopyCategory φ.inverseImage).map (homMk u))
        (adj.counit.app ((mapHomotopyCategory φ.inverseImage).obj (HomotopyCategory.mk F)))
    -- Apply closed-cover equivalence detection to `u`.
    refine isIso_of_forall_isIso_sheafPullback_closedCover hClosed hSeq.iUnion_eq u fun m ↦ ?_
    let : (E.obj (towerStage m)).Quasicategory := quasicategory_strictClosedExhaustionTower_obj A hSeq.mono m
    let w := strictClosedExhaustionStageEquiv A hSeq.mono m
    let : (mapHomotopyCategory w).IsEquivalence :=
      SimplicialMap.IsCategoricalEquivalence.isEquivalence_mapHomotopyCategory
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          (categoricalEquivalences_strictClosedExhaustionStageEquiv A hSeq.mono m))
    have hLP : IsIso (homMk (u.map (φ.inverseImage ≫ limit.π E (towerStage m)))) := by
      have h := (mapHomotopyCategory (limit.π E (towerStage m))).map_isIso
        ((mapHomotopyCategory φ.inverseImage).map (homMk u))
      rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at h
      exact isIso_homMk_of_edge_eq _ _ rfl h
    have hJw := isIso_map_of_areHomotopic (hComp m) hLP
    have hJw' : IsIso ((mapHomotopyCategory w).map
        ((mapHomotopyCategory (sheafPullback (stageIncl A m))).map (homMk u))) := by
      rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
      exact isIso_homMk_of_edge_eq _ _ rfl hJw
    have hJm : IsIso ((mapHomotopyCategory (sheafPullback (stageIncl A m))).map (homMk u)) :=
      isIso_of_reflects_iso _ (mapHomotopyCategory w)
    rwa [mapHomotopyCategory_map_homMk] at hJm
  obtain ⟨hLCat, hRCat⟩ := categoricalEquivalences_of_adjunction_isIso_unit_counit
    φ.adjunction adj hUnitIso (hCounit adj)
  exact ⟨φ, hComp, hLCat, hRCat⟩

/-- **HTT Proposition 7.1.5.8.**
([April 9, 2017, printed p. 710, PDF p. 728](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=728)):
Let `X` be a paracompact Hausdorff topological space and let `A : ℕ → Set X` be an increasing
sequence of closed subspaces covering `X` such that `X` carries the direct-limit topology
(`IsSequentialDirectLimit A`, `∀ n, IsClosed (A n)` — with no hypercompleteness, covering
dimension, or open-interior assumption). Then:
1. `strictClosedExhaustionLTopCone A hSeq.mono` is a limit diagram in `LTop.{u}`,
2. `strictClosedExhaustionLTopCone A hSeq.mono ≫ LTop.{u}.ι` is a limit diagram in
   `largeCatInfinity.{u}`, and
3. `strictClosedExhaustionRTopCocone A hSeq.mono` is a colimit diagram in `rTop.{u}`, exhibiting
   `Shv(ULift X)` as the colimit of the sequence `{Shv(ULift (A n))}` in `RTop`. -/
theorem isLimitDiagram_and_isColimitDiagram_closedExhaustion
    {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {A : ℕ → Set X}
    (hSeq : IsSequentialDirectLimit A) (hClosed : ∀ n, IsClosed (A n)) :
    IsLimitDiagram (strictClosedExhaustionLTopCone A hSeq.mono) ∧
      IsLimitDiagram (strictClosedExhaustionLTopCone A hSeq.mono ≫ LTop.{u}.ι) ∧
      IsColimitDiagram (strictClosedExhaustionRTopCocone A hSeq.mono) := by
  let E := strictClosedExhaustionTower A hSeq.mono
  let : (limit E).Quasicategory := quasicategory_limit_strictClosedExhaustionTower A hSeq.mono
  obtain ⟨φ, hComp, hCounit, _, _, hLimLTop, hLimCat, hColRTop⟩ :=
    exists_closedExhaustionComparison_geometricMorphism hSeq hClosed
  let adj := φ.adjunction.nonempty_adjunction.some
  have hUnitIso (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
      IsIso (adj.unit.app (HomotopyCategory.mk F)) := by
    obtain ⟨u, hu⟩ := exists_edge_of_homotopyCategory_hom (adj.unit.app (HomotopyCategory.mk F))
    rw [← hu]
    have hCounitLF : IsIso (adj.counit.app
        ((mapHomotopyCategory φ.inverseImage).obj (HomotopyCategory.mk F))) :=
      hCounit adj (φ.inverseImage.app (op ⦋0⦌) F)
    have hTri := adj.left_triangle_components (HomotopyCategory.mk F)
    rw [← hu] at hTri
    have hCompTri : IsIso ((mapHomotopyCategory φ.inverseImage).map (homMk u) ≫
        adj.counit.app ((mapHomotopyCategory φ.inverseImage).obj (HomotopyCategory.mk F))) := by
      rw [hTri]; exact IsIso.id _
    have hLuIso : IsIso ((mapHomotopyCategory φ.inverseImage).map (homMk u)) :=
      IsIso.of_isIso_comp_right ((mapHomotopyCategory φ.inverseImage).map (homMk u))
        (adj.counit.app ((mapHomotopyCategory φ.inverseImage).obj (HomotopyCategory.mk F)))
    refine isIso_of_forall_isIso_sheafPullback_closedCover hClosed hSeq.iUnion_eq u fun m ↦ ?_
    let : (E.obj (towerStage m)).Quasicategory := quasicategory_strictClosedExhaustionTower_obj A hSeq.mono m
    let w := strictClosedExhaustionStageEquiv A hSeq.mono m
    let : (mapHomotopyCategory w).IsEquivalence :=
      SimplicialMap.IsCategoricalEquivalence.isEquivalence_mapHomotopyCategory
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          (categoricalEquivalences_strictClosedExhaustionStageEquiv A hSeq.mono m))
    have hLP : IsIso (homMk (u.map (φ.inverseImage ≫ limit.π E (towerStage m)))) := by
      have h := (mapHomotopyCategory (limit.π E (towerStage m))).map_isIso
        ((mapHomotopyCategory φ.inverseImage).map (homMk u))
      rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at h
      exact isIso_homMk_of_edge_eq _ _ rfl h
    have hJw := isIso_map_of_areHomotopic (hComp m) hLP
    have hJw' : IsIso ((mapHomotopyCategory w).map
        ((mapHomotopyCategory (sheafPullback (stageIncl A m))).map (homMk u))) := by
      rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
      exact isIso_homMk_of_edge_eq _ _ rfl hJw
    have hJm : IsIso ((mapHomotopyCategory (sheafPullback (stageIncl A m))).map (homMk u)) :=
      isIso_of_reflects_iso _ (mapHomotopyCategory w)
    rwa [mapHomotopyCategory_map_homMk] at hJm
  have hLCat : SSet.categoricalEquivalences φ.inverseImage :=
    (categoricalEquivalences_of_adjunction_isIso_unit_counit φ.adjunction adj hUnitIso
      (hCounit adj)).1
  exact ⟨hLimLTop.2 hLCat, hLimCat.2 hLCat, hColRTop.2 hLCat⟩

/-- **HTT Remark 7.1.5.10.**
([April 9, 2017, printed p. 712, PDF p. 730](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=730)):
Let `X` be the sequential direct limit of an increasing sequence of closed paracompact Hausdorff
subspaces `A : ℕ → Set X` (`IsSequentialDirectLimit A`, `∀ n, IsClosed (A n)`,
`∀ n, T2Space (A n)`, `∀ n, ParacompactSpace (A n)`) admitting open neighborhood retractions
`r n : Y n → A n` inside `A (n + 1)` (`HasSequentialRetractions A hSeq.mono`). Then:
1. `X` is itself paracompact Hausdorff, and
2. `Shv(ULift X)` is unconditionally the limit of `{Shv(ULift (A n))}` in `LTop.{u}` and
   `largeCatInfinity.{u}`, and the colimit in `rTop.{u}` (with no hypercompleteness or covering
   dimension assumption). -/
theorem isLimitDiagram_and_isColimitDiagram_of_sequential_retract_filtration
    {X : Type u} [TopologicalSpace X] {A : ℕ → Set X}
    (hSeq : IsSequentialDirectLimit A) (hClosed : ∀ n, IsClosed (A n))
    (hT2 : ∀ n, T2Space (A n)) (hPara : ∀ n, ParacompactSpace (A n))
    (R : HasSequentialRetractions A hSeq.mono) :
    ParacompactSpace X ∧ T2Space X ∧
      IsLimitDiagram (strictClosedExhaustionLTopCone A hSeq.mono) ∧
      IsLimitDiagram (strictClosedExhaustionLTopCone A hSeq.mono ≫ LTop.{u}.ι) ∧
      IsColimitDiagram (strictClosedExhaustionRTopCocone A hSeq.mono) := by
  obtain ⟨hParaX, hT2X⟩ :=
    paracompactSpace_and_t2Space_of_sequential_retract_filtration hSeq hClosed hT2 hPara R
  let : ParacompactSpace X := hParaX
  let : T2Space X := hT2X
  obtain ⟨h1, h2, h3⟩ := isLimitDiagram_and_isColimitDiagram_closedExhaustion hSeq hClosed
  exact ⟨hParaX, hT2X, h1, h2, h3⟩

/-- **HTT Remark 7.1.5.10 (successive closed-embedding form).**
Same conclusion assuming only that each step inclusion `A n ↪ A (n + 1)` is a closed embedding
(`∀ n, IsClosed ((Subtype.val : A (n + 1) → X) ⁻¹' A n)`), deducing ambient closedness of every
`A n` via `IsSequentialDirectLimit.isClosed_of_isClosed_succ`. -/
theorem isLimitDiagram_and_isColimitDiagram_of_sequential_retract_filtration_closedSucc
    {X : Type u} [TopologicalSpace X] {A : ℕ → Set X}
    (hSeq : IsSequentialDirectLimit A)
    (hClosedSucc : ∀ n, IsClosed ((Subtype.val : A (n + 1) → X) ⁻¹' A n))
    (hT2 : ∀ n, T2Space (A n)) (hPara : ∀ n, ParacompactSpace (A n))
    (R : HasSequentialRetractions A hSeq.mono) :
    ParacompactSpace X ∧ T2Space X ∧
      IsLimitDiagram (strictClosedExhaustionLTopCone A hSeq.mono) ∧
      IsLimitDiagram (strictClosedExhaustionLTopCone A hSeq.mono ≫ LTop.{u}.ι) ∧
      IsColimitDiagram (strictClosedExhaustionRTopCocone A hSeq.mono) :=
  isLimitDiagram_and_isColimitDiagram_of_sequential_retract_filtration hSeq
    (hSeq.isClosed_of_isClosed_succ hClosedSucc) hT2 hPara R

end Unconditional7158And71510

end

end HigherToposTheory.ClosedCoverEquivalenceDetection

module

public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter6.GrothendieckSiteSheaves
public import HigherToposTheory.Chapter6.GrothendieckTopologies
public import HigherToposTheory.Chapter6.InitialSheaves
public import HigherToposTheory.Chapter6.LocalicSheafEquivalence
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter4.FilteredGeometricColimits
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import HigherToposTheory.Chapter4.NerveProductComparison
import HigherToposTheory.Chapter4.PointedColimitSectionCriterion
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.CompactOvercategoryCofinality
import HigherToposTheory.Chapter6.DescentToDiscreteObjects
import HigherToposTheory.Chapter6.FunctorFamilies
import all HigherToposTheory.Chapter6.InitialSheaves
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SliceTopoi
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.TopologicalLocalizations.SieveMonomorphisms
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.OrdinaryNerveFilteredColimits
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Étale compact-generation obstruction (HTT Remark 6.5.4.6, partial)

This file formalizes the étale compact-generation obstruction infrastructure and counterexample
routes for [HTT Remark 6.5.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=702)
(April 9, 2017, printed p. 684):

> *The analogue of Proposition 6.5.4.4 fails, in general, if we replace the coherent topological
> space `X` by a coherent topos. For example, we cannot take `X` to be the topos of étale sheaves
> on an algebraic variety. However, it turns out that the analogue Proposition 6.5.4.4 is true for
> the topos of Nisnevich sheaves on an algebraic variety; we refer the reader to [51] for details.*

This module is **partial** relative to printed HTT Remark 6.5.4.6:
- The positive Nisnevich `[51]` clause is external (`docs/scope-decisions.csv`, Hub `#5290`).
- Section 1 proves an abstract compact-object obstruction on any small site `(C, J)` in which the
  empty sieve covers no object (`∀ c : C, (⊥ : Sieve c) ∉ J c`). Note that the full small étale
  site of a scheme contains the empty chart covered by the empty sieve, contrary to this site
  hypothesis; applying the criterion to an étale topos requires presenting it via a basis of
  nonempty charts (such as connected finite étale covers) and proving the site/topos comparison,
  which remains open.
- Section 2 builds the cyclic profinite orbit site `(Orbit, cyclicOrbitTopology)` (intended to
  present the connected basis of `Spec(𝔽_q)_et`, without formalizing the algebraic-geometry
  comparison to `Spec(𝔽_q)_et`), constructs the finite-join presheaf tower unconditionally with
  final sheafified apex before hypercompletion, and takes sheafhood of the finite-join stages
  (`CyclicOrbitMillerDescent`, motivated by Miller's Theorem A) as an explicit hypothesis.
- Section 3 formalizes the combinatorial partial-labeling join poset and concrete complex-point
  (`ℂ`) Kummer `ℓ`-th root calculations together with an equivariant evaluation hypothesis; it
  does **not** construct the étale site of `𝔸¹_ℂ`, the étale comparison, or the filtered sheaf
  diagram needed by Section 1. The bundled `EtaleChartMillerDescent J` hypothesis simply assumes
  the entire `ChartDetectorObstruction J W` (filtered diagram with final colimit, detector
  sheaves, stage-to-detector edges, and empty sections) for every object `W : C`, and
  `not_isCompactlyGeneratedQuasicategory_of_etaleChartMillerDescent` applies Section 1 directly.

## Structure and Main Results

1. **Abstract chart-and-detector compact-object obstruction (unconditional)**:
   For any small site `(C, J)` in which the empty sieve covers no object, if every object `c : C`
   admits a `ChartDetectorObstruction J c` (a small filtered colimit cone in `siteSheaves J` with
   final apex whose every stage admits an edge to a detector sheaf `B` with `B(c) = ∅`), then:
   - `isInitial_of_isCompactObject_of_chartObstruction`: every compact object of `siteSheaves J`
     is initial;
   - `isCompactObject_iff_isInitial_of_chartObstruction`: `IsCompactObject P ↔ IsInitial P`;
   - `not_isCompactObject_of_isFinal_of_chartObstruction`: when `Nonempty C`, no final object is
     compact;
   - `not_isCompactlyGeneratedQuasicategory_of_chartObstruction`: when `Nonempty C`,
     `siteSheaves J` is not compactly generated.
   - `not_chartDetectorObstruction_punit`: positive contrast on the trivial one-object site
     `Discrete PUnit`, where no `ChartDetectorObstruction` can exist.

2. **Transitive cyclic profinite orbit site `Orbit` (intended connected model for `Spec(𝔽_q)` / `G = ℤ̂`)**:
   - Full small category `Orbit` (`U_a = ℤ̂ / a ℤ̂` for `a > 0`), equivariant-map equivalence
     `arrowEquiv`, free/transitive deck torsor `deck_torsor_arrows`, principal-sieve pullback via
     `lcmObj` (`pullback_principal`, `common_refinement`, `any_nonempty_sieve_contains_refinement`),
     atomic Grothendieck topology `cyclicOrbitTopology` (right Ore, subcanonical, `⊥ ∉ J a`), and
     the uncompleted `∞`-topos `cyclicOrbitSheaves` (`isInfinityTopos_cyclicOrbitSheaves`,
     `isInitial_cyclicOrbitSheaves_iff`).
   - Unconditional finite-join presheaf tower `cyclicTowerCocone d` (`cyclicStagePresheaf d n` =
     Kan replacement of the `n`-skeleton of `N(Codiscrete (U ⟶ d))`), proved unconditionally to
     be a small filtered colimit cone (`isColimitDiagram_cyclicTowerCocone`) whose sheafified apex
     is final in `cyclicOrbitSheaves` BEFORE hypercompletion (`isFinal_cyclicSheafification_apex`),
     while `cyclicStagePresheaf (twoPowOrbit (m.val.factorization 2 + 1)) n` has empty sections at
     `m` (`isEmpty_kanValue_cyclicStagePresheaf`).
   - Under the explicit stage-sheafhood hypothesis `CyclicOrbitMillerDescent` (that each
     finite-join stage `cyclicStagePresheaf (twoPowOrbit (e + 1)) n` is a sheaf for
     `cyclicOrbitInfinityTopology`), deduces
     `isInitial_of_isCompactObject_cyclicOrbitSheaves`,
     `isCompactObject_iff_isInitial_cyclicOrbitSheaves`,
     `not_isCompactObject_of_isFinal_cyclicOrbitSheaves`, and
     `not_isCompactlyGeneratedQuasicategory_cyclicOrbitSheaves`. (The finite-étale comparison
     between `cyclicOrbitSheaves` and the étale `∞`-topos of `Spec(𝔽_q)`, as well as
     discharging `CyclicOrbitMillerDescent` via Miller's Theorem A, remain open.)

3. **Partial-labeling join poset, complex-point `𝔸¹_ℂ` Kummer `ℓ`-th root calculations, and
   bundled abstract chart criterion**:
   - Partial-labeling poset `PartialLabeling T n` (`Fin (n + 1) → Option T`, nonempty) and nerve
     `partialLabelingNerve T n`: explicit 2-step nullhomotopy of the stage inclusion
     `partialLabelingIncl T n` whenever `Nonempty T` (`partialLabelingIncl_le_adjoinLast`,
     `onlyLast_le_adjoinLast`), emptiness when `IsEmpty T`, and free `G`-action ⇒ empty
     `G`-fixed points in every simplicial degree (`isEmpty_partialLabelingNerve_fixedPoints`).
   - Concrete complex-point (`ℂ`) Kummer `ℓ`-th root cover over `D(x)` and `D(x + 1)`
     (`affineLineOpenZero`, `affineLineOpenNegOne`, `affineLine_kummer_jointly_cover`,
     `KummerCoverZero`, `KummerCoverNegOne`, `KummerTotalCover`, `kummerTotalProj_surjective`),
     free and transitive `ZMod ℓ`-torsor deck action on fibers (`kummerDeckZero_free`,
     `kummerDeckZero_transitive`, `kummerDeckNegOne_free`, `kummerDeckNegOne_transitive`),
     natural equivariant evaluation maps `kummerEvalMap` to `KummerDetector` (under an explicit
     equivariant evaluation hypothesis), and empty detector at any `C_ℓ`-fixed point in every
     simplicial degree (`isEmpty_kummerDetector_of_fixedPoint`). These complex-point calculations
     are standalone prerequisites and do not construct the étale site comparison or sheaf diagram.
   - `EtaleChartMillerDescent` and `not_isCompactlyGeneratedQuasicategory_of_etaleChartMillerDescent`:
     bundled packaging of the Section 1 abstract criterion, assuming `ChartDetectorObstruction J W`
     in full for every object `W : C` on a nonempty small site `(C, J)` without empty covering
     sieves.

## Attribution

- **@Yonoha** (Hub `#4081`):
  - Finite-field `Spec(𝔽_q)` / `G = ℤ̂` transitive cyclic orbit site, principal-sieve pullback via
    `lcm`, finite-join tower for `d = 2^{v_2(m)+1}`, and Miller-descent obstruction architecture:
    https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4081#issuecomment-8024597338
  - Lean 4 `HCFCyclicOrbitBasis` implementation (`Orbit`, `Arrow`, `act`, `arrowEquiv`,
    `deck_torsor_arrows`, `factorArr`, `pullback_principal`, `common_refinement`, and moving
    controls):
    https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4081#issuecomment-8043090535
  - Structural profinite-orbit open-subgroup reduction context:
    https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4081#issuecomment-8045251649
- **@u9lyfish** (Hub `#4081`):
  - Positive-dimensional integral variety / `𝔸¹_ℂ` Kummer `ℓ`-th root cover (`D(x)`, `D(x+1)`),
    partial-labeling join stages `T^{*(n+1)}`, free-action equivariant detector `B_n`, and
    chart-varying compact-generation obstruction criterion:
    https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4081#issuecomment-8128089877
-/

public section

noncomputable section

open CategoryTheory Limits Opposite SSet MonoidalClosed
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.EtaleCompactGenerationObstruction

set_option backward.isDefEq.respectTransparency false

private abbrev UL := SSet.uliftFunctor.{1, 0}

/-! ### Section 1: Abstract chart-and-detector obstruction to compact generation -/

section AbstractChartObstruction

variable {C : Type} [SmallCategory.{0} C]

/-- The `∞`-Grothendieck topology on `nerve C` induced by an ordinary Grothendieck topology `J`
on a small category `C` (HTT Remark 6.2.2.3). -/
@[expose] def infinityTopology (J : GrothendieckTopology C) :
    InfinityGrothendieckTopology (nerve C) :=
  (infinityGrothendieckTopologyNerveEquiv C).symm J

/-- The uncompleted `∞`-topos `Shv(N(C), J)` of space-valued sheaves on `(C, J)`
(HTT Definition 6.2.2.6). -/
abbrev siteSheaves (J : GrothendieckTopology C) : SSet.{1} :=
  SiteSheaves.sheavesOnSite (infinityTopology J)

/-- `siteSheaves J` is an `∞`-topos (HTT Proposition 6.2.2.7). -/
theorem isInfinityTopos_siteSheaves (J : GrothendieckTopology C) :
    IsInfinityTopos.{0, 1} (siteSheaves J) :=
  isInfinityTopos_sheavesOnSite (infinityTopology J)

private instance instQuasicategory_siteSheaves (J : GrothendieckTopology C) :
    (siteSheaves J).Quasicategory :=
  (isInfinityTopos_siteSheaves J).connectivityAmbient.quasicategory

/-- The constant one-point presheaf on `nerve C`. -/
abbrev terminalPresheaf (C : Type) [SmallCategory.{0} C] :
    (presheaves (nerve C)) _⦋0⦌ :=
  presheaves.ofSieve (⊤ : InfinitySieve (nerve C))

private theorem isFinal_terminalPresheaf (C : Type) [SmallCategory.{0} C] :
    IsFinal (presheaves (nerve C)) (terminalPresheaf C) := by
  have hpoint : ∀ v : (UL.obj (nerve C).op) _⦋0⦌,
      IsFinal spaces.{0} ((evalAtVertex v spaces.{0}).app (op ⦋0⦌) (terminalPresheaf C)) := by
    intro v
    let x : (nerve C) _⦋0⦌ := opObjEquiv v.down
    have hv : v = ULift.up (opObjEquiv.symm x) := ULift.ext (Equiv.symm_apply_apply _ _).symm
    rw [hv]
    have hev : (evalAtVertex (ULift.up (opObjEquiv.symm x)) spaces.{0}).app (op ⦋0⦌)
          (terminalPresheaf C) =
        spaces.ofKan (presheaves.kanValue (terminalPresheaf C) x) :=
      (spaces.ofKan_vertexEquiv _).symm
    rw [hev, presheaves.kanValue_ofSieve]
    have htop : (⊤ : InfinitySieve (nerve C)).obj (HomotopyCategory.mk x) := trivial
    rw [ite_eq_left htop]
    exact isFinal_onePointSpace.{0}
  exact SliceClassification.isFinal_functor_of_pointwise hpoint

/-- The terminal sheaf in `siteSheaves J`. -/
@[expose] def terminalSheaf (J : GrothendieckTopology C) : (siteSheaves J) _⦋0⦌ :=
  ⟨terminalPresheaf C,
    (GrothendieckSiteSheaves.mem_sheavesOnSite_iff_isSheaf (infinityTopology J)
      (terminalPresheaf C)).2 (GrothendieckSiteSheaves.isSheaf_ofSieve_top (infinityTopology J))⟩

/-- `terminalSheaf J` is final in `siteSheaves J`. -/
theorem isFinal_terminalSheaf (J : GrothendieckTopology C) :
    IsFinal (siteSheaves J) (terminalSheaf J) :=
  isFinal_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι _) (isFinal_terminalPresheaf C)

/-- When the empty sieve covers no object of `(C, J)`, the empty-cover sieve of
`infinityTopology J` is `⊥`. -/
theorem emptyCoverSieve_eq_bot_of_bot_not_mem (J : GrothendieckTopology C)
    (hBot : ∀ c : C, (⊥ : Sieve c) ∉ J c) :
    SiteSheaves.emptyCoverSieve (infinityTopology J) = ⊥ := by
  ext X
  obtain ⟨c, hc⟩ := HomotopyCategory.objEquiv.symm.surjective X
  have hmk : HomotopyCategory.objEquiv.symm c = HomotopyCategory.mk c := rfl
  rw [hmk] at hc
  subst hc
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective c
  simp only [InfinitySieve.bot_obj, iff_false]
  rw [infinityTopology, SiteSheaves.emptyCoverSieve_nerve_iff]
  exact hBot a

/-- When the empty sieve covers no object of `(C, J)`, a sheaf `F` in `siteSheaves J` is initial
if and only if every value `F(c)` is empty (HTT Proposition 6.2.2.18). -/
theorem isInitial_siteSheaves_iff_of_bot_not_mem (J : GrothendieckTopology C)
    (hBot : ∀ c : C, (⊥ : Sieve c) ∉ J c) (F : (siteSheaves J) _⦋0⦌) :
    IsInitial (siteSheaves J) F ↔
      ∀ c : C, IsEmpty ((presheaves.kanValue F.val (ComposableArrows.mk₀ c)).obj _⦋0⦌) := by
  rw [SiteSheaves.isInitial_sheavesOnSite_iff, emptyCoverSieve_eq_bot_of_bot_not_mem J hBot]
  constructor
  · intro ⟨_, h⟩ c
    exact h (ComposableArrows.mk₀ c) (by simp [InfinitySieve.bot_obj])
  · intro h
    refine ⟨fun c hc ↦ (by simp [InfinitySieve.bot_obj] at hc), fun c _ ↦ ?_⟩
    obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective c
    exact h a

/-- Initial objects of `siteSheaves J` are compact. -/
theorem isCompactObject_of_isInitial_siteSheaves (J : GrothendieckTopology C)
    {o : (siteSheaves J) _⦋0⦌} (ho : IsInitial (siteSheaves J) o) :
    IsCompactObject.{1, 0} o := by
  let E : SSet.{1} := nerve (Discrete PEmpty.{2})
  have hE (d) : IsEmpty (E.obj d) := ⟨fun x ↦ (x.obj 0).as.elim⟩
  have hE' : Limits.IsInitial E := isInitialNerveDiscretePEmpty
  let c : simplicialJoin E (Δ[0] : SSet.{1}) ⟶ siteSheaves J := SSet.const o
  have hv : SSet.yonedaEquiv (simplicialJoinInr E (Δ[0] : SSet.{1}) ≫ c) = o := by
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  have hc : IsColimitDiagram c :=
    (isColimitDiagram_iff_isInitial_of_isInitial hE' _).2 (hv.symm ▸ ho)
  have : IsEmpty E.N := ⟨fun x ↦ (hE _).false x.simplex⟩
  have hC : HasSmallKappaFilteredColimits.{1, 0, 0} (siteSheaves J) Cardinal.aleph0 :=
    ⟨inferInstance, Cardinal.isRegular_aleph0,
      fun _ d ↦ (isInfinityTopos_siteSheaves J).admitsSmallColimits d⟩
  have h := IsKappaCompactObject.of_isColimitDiagram_isKappaSmall.{0, 1} hC
    (hasCardinalLT_of_finite E.N _ le_rfl) _ hc fun k ↦ ((hE _).false k).elim
  exact (show colimitConeApex c = o from hv) ▸ h

/-- **Abstract chart-and-detector obstruction at a site object `c : C`**
(following `@u9lyfish` `#4081#issuecomment-8128089877` and `@Yonoha`
`#4081#issuecomment-8024597338`): there exists a small filtered colimit cone in `siteSheaves J`
with final apex whose every stage `k` admits an edge to a detector sheaf `B` having empty
`0`-simplices over `c`. -/
structure ChartDetectorObstruction (J : GrothendieckTopology C) (c : C) : Prop where
  exists_obstruction :
    ∃ (I : SSet.{1}) (_ : FunctorToTypes.Small.{0} I),
      IsKappaFiltered I Cardinal.aleph0.{0} ∧
      ∃ (cocone : simplicialRightCone I ⟶ siteSheaves J),
        IsColimitDiagram cocone ∧
        IsFinal (siteSheaves J) (colimitConeApex cocone) ∧
        ∀ k : I _⦋0⦌,
          ∃ (B : (siteSheaves J) _⦋0⦌),
            Nonempty ((siteSheaves J).Edge
              (cocone.app (op ⦋0⦌) ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) k)) B) ∧
            IsEmpty ((presheaves.kanValue B.val (ComposableArrows.mk₀ c)).obj _⦋0⦌)

private theorem edgeVertex_face_src {X : SSet.{1}} (σ : (Δ[2] : SSet.{1}) ⟶ X) :
    edgeVertex (stdSimplex.δ (2 : Fin 3) ≫ σ) 0 =
      edgeVertex (stdSimplex.δ (1 : Fin 3) ≫ σ) 0 := by
  refine congrArg (σ.app (op ⦋0⦌)) ?_
  apply SSet.stdSimplex.objEquiv.injective; ext j; fin_cases j; rfl

private theorem edgeVertex_face_tgt {X : SSet.{1}} (σ : (Δ[2] : SSet.{1}) ⟶ X) :
    edgeVertex (stdSimplex.δ (2 : Fin 3) ≫ σ) 1 =
      edgeVertex (stdSimplex.δ (0 : Fin 3) ≫ σ) 0 := by
  refine congrArg (σ.app (op ⦋0⦌)) ?_
  apply SSet.stdSimplex.objEquiv.injective; ext j; fin_cases j; rfl

private theorem zeroInl_eq_joinInl :
    SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] := by
  rw [← cancel_mono (simplicialJoinStdIso 0 0).hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply stdSimplex.obj₀Equiv.injective; rfl

private theorem simplicialJoinInl_comp_rightConeMap {K : SSet.{1}} (f : (Δ[0] : SSet.{1}) ⟶ K) :
    simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] ≫ simplicialRightConeFunctor.map f =
      f ≫ simplicialRightConeDiagram.app K :=
  (simplicialRightConeDiagram.naturality f).symm

/-- **HTT Remark 6.5.4.6 (partial — abstract chart-and-detector compact-object obstruction)**:
if a small site `(C, J)` has no empty covering sieves and every chart `c : C` admits a
`ChartDetectorObstruction J c`, then every compact object of `siteSheaves J` is initial. -/
theorem isInitial_of_isCompactObject_of_chartObstruction (J : GrothendieckTopology C)
    (hBot : ∀ c : C, (⊥ : Sieve c) ∉ J c)
    (hObs : ∀ c : C, ChartDetectorObstruction J c)
    {P : (siteSheaves J) _⦋0⦌} (hP : IsCompactObject.{1, 0} P) :
    IsInitial (siteSheaves J) P := by
  rw [isInitial_siteSheaves_iff_of_bot_not_mem J hBot P]
  intro c
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨I, hI, hFilt, cocone, hColim, hApexFinal, hDet⟩ := (hObs c).exists_obstruction
  let t : (siteSheaves J) _⦋0⦌ := colimitConeApex cocone
  have ht_apex : simplicialRightConePoint.app I ≫ cocone = SSet.const t := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  obtain ⟨gEdge, hg0, hg1⟩ := hApexFinal.exists_hom P
  let g : (siteSheaves J).Edge P t := Edge.mk gEdge hg0 hg1
  obtain ⟨k, T, hT0, hT1⟩ :=
    hP.exists_triangle_along_filteredConeLeg hFilt cocone hColim ht_apex g
  let S_k : (siteSheaves J) _⦋0⦌ :=
    cocone.app (op ⦋0⦌) ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) k)
  let fEdge : (siteSheaves J).Edge P S_k :=
    (edgeOfMap (stdSimplex.δ (2 : Fin 3) ≫ T)).ofEq
      (by
        have h := edgeVertex_face_src T
        rw [h, hT1, ← edge_δ_one, Equiv.apply_symm_apply, g.src_eq])
      (by
        have h := edgeVertex_face_tgt T
        rw [h, hT0]
        change SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialRightConeFunctor.map (SSet.const k) ≫ cocone) = S_k
        rw [← Category.assoc, ← Category.assoc, zeroInl_eq_joinInl,
          simplicialJoinInl_comp_rightConeMap (SSet.const k),
          Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const]
        rfl)
  obtain ⟨B, ⟨dEdge⟩, hBEmpty⟩ := hDet k
  have hSkNe : Nonempty ((presheaves.kanValue S_k.val (ComposableArrows.mk₀ c)).obj _⦋0⦌) :=
    presheaves.nonempty_kanValue_of_edge
      (fEdge.map (SiteSheaves.sheavesOnSite (infinityTopology J)).ι) (ComposableArrows.mk₀ c) ⟨x⟩
  have hBNe : Nonempty ((presheaves.kanValue B.val (ComposableArrows.mk₀ c)).obj _⦋0⦌) :=
    presheaves.nonempty_kanValue_of_edge
      (dEdge.map (SiteSheaves.sheavesOnSite (infinityTopology J)).ι) (ComposableArrows.mk₀ c) hSkNe
  exact hBEmpty.false hBNe.some

/-- **HTT Remark 6.5.4.6 (partial — compactness iff initial under chart obstruction)**:
under the hypotheses of `isInitial_of_isCompactObject_of_chartObstruction`, an object of
`siteSheaves J` is compact if and only if it is initial. -/
theorem isCompactObject_iff_isInitial_of_chartObstruction (J : GrothendieckTopology C)
    (hBot : ∀ c : C, (⊥ : Sieve c) ∉ J c)
    (hObs : ∀ c : C, ChartDetectorObstruction J c)
    {P : (siteSheaves J) _⦋0⦌} :
    IsCompactObject.{1, 0} P ↔ IsInitial (siteSheaves J) P :=
  ⟨isInitial_of_isCompactObject_of_chartObstruction J hBot hObs,
    isCompactObject_of_isInitial_siteSheaves J⟩

/-- **HTT Remark 6.5.4.6 (partial — non-compactness of final objects under chart obstruction)**:
if `C` is nonempty, no empty sieve covers any object, and every chart admits a
`ChartDetectorObstruction`, then no final object of `siteSheaves J` is compact. -/
theorem not_isCompactObject_of_isFinal_of_chartObstruction (J : GrothendieckTopology C)
    [Nonempty C]
    (hBot : ∀ c : C, (⊥ : Sieve c) ∉ J c)
    (hObs : ∀ c : C, ChartDetectorObstruction J c)
    {t : (siteSheaves J) _⦋0⦌} (ht : IsFinal (siteSheaves J) t) :
    ¬ IsCompactObject.{1, 0} t := by
  intro hComp
  have hInit : IsInitial (siteSheaves J) t :=
    isInitial_of_isCompactObject_of_chartObstruction J hBot hObs hComp
  obtain ⟨h1⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  obtain ⟨h2⟩ :=
    ((SimplicialMap.isHFinal_iff_isFinal _).2 (isFinal_terminalSheaf J)).isTerminal_homotopyCategory
  let eIso := h2.uniqueUpToIso h1
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom eIso.hom
  let c₀ : C := Classical.arbitrary C
  have hTne :
      Nonempty ((presheaves.kanValue (terminalSheaf J).val (ComposableArrows.mk₀ c₀)).obj _⦋0⦌) :=
    SiteSheaves.nonempty_kanValue_ofSieve_iff.2 trivial
  have htNe : Nonempty ((presheaves.kanValue t.val (ComposableArrows.mk₀ c₀)).obj _⦋0⦌) :=
    presheaves.nonempty_kanValue_of_edge
      (e.map (SiteSheaves.sheavesOnSite (infinityTopology J)).ι) (ComposableArrows.mk₀ c₀) hTne
  exact not_isEmpty_iff.2 htNe
    ((isInitial_siteSheaves_iff_of_bot_not_mem J hBot t).1 hInit c₀)

/-- **HTT Remark 6.5.4.6 (partial — failure of compact generation under chart obstruction)**:
if `C` is nonempty, no empty sieve covers any object, and every chart admits a
`ChartDetectorObstruction`, then `siteSheaves J` is not compactly generated. -/
theorem not_isCompactlyGeneratedQuasicategory_of_chartObstruction (J : GrothendieckTopology C)
    [Nonempty C]
    (hBot : ∀ c : C, (⊥ : Sieve c) ∉ J c)
    (hObs : ∀ c : C, ChartDetectorObstruction J c) :
    ¬ IsCompactlyGeneratedQuasicategory.{0, 1} (siteSheaves J) := by
  intro hCG
  obtain ⟨I, hIw, c, hIf, hc, hComp, ⟨hApexIso⟩⟩ :=
    hCG.2.isFilteredColimitOfCompactObjects (terminalSheaf J)
  have hInitStage : ∀ k : I _⦋0⦌,
      IsInitial (siteSheaves J)
        (c.app (op ⦋0⦌) ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) k)) :=
    fun k ↦ isInitial_of_isCompactObject_of_chartObstruction J hBot hObs (hComp k)
  let o : (siteSheaves J) _⦋0⦌ := SiteSheaves.emptyCoverSheaf (infinityTopology J)
  have hoInit : IsInitial (siteSheaves J) o :=
    SiteSheaves.isInitial_emptyCoverSheaf (infinityTopology J)
  have hoTrunc : IsTruncatedObject 0 o := by
    rw [isTruncatedObject_sheavesOnSite_iff_val]
    exact (presheaves.ofSieve_isTruncatedObject
      (SiteSheaves.emptyCoverSieve (infinityTopology J))).mono (by decide)
  have hInitHC (k : I _⦋0⦌) :
      Limits.IsInitial (HomotopyCategory.mk
        (c.app (op ⦋0⦌) ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) k))) :=
    (((SimplicialMap.isHInitial_iff_isInitial _).2 (hInitStage k)).isInitial_homotopyCategory).some
  obtain ⟨χ, -⟩ := hc.exists_homMk_colimitConeLeg_comp_eq hoTrunc
    (fun k ↦ (hInitHC k).to (HomotopyCategory.mk o))
    (fun k k' _ ↦ (hInitHC k).hom_ext _ _)
  obtain ⟨g, -⟩ := exists_edge_of_homotopyCategory_hom (hApexIso.inv ≫ χ)
  let q : (Δ[1] : SSet.{1}) ⟶ siteSheaves J := SSet.yonedaEquiv.symm g.edge
  let : FunctorToTypes.Small.{0} (⊥_ SSet.{1}) := fun d ↦
    small_of_injective (f := fun _ ↦ (PUnit.unit : PUnit.{1})) fun x _ _ ↦
      PEmpty.elim ((initial.to ((Functor.const _).obj (PEmpty : Type 1))).app d x)
  have h₀ : q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = terminalSheaf J := by
    rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, g.src_eq]; rfl
  have h₁ : q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = o := by
    rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 1),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, g.tgt_eq]; rfl
  have hTermInit : IsInitial (siteSheaves J) (terminalSheaf J) :=
    h₀ ▸ isInitial_of_edge_to_isInitial
      ((isInfinityTopos_siteSheaves J).hasSmallUniversalColimits (⊥_ SSet.{1})) q
      (h₁.symm ▸ hoInit)
  exact not_isCompactObject_of_isFinal_of_chartObstruction J hBot hObs (isFinal_terminalSheaf J)
    (isCompactObject_of_isInitial_siteSheaves J hTermInit)

/-- **Positive contrast (trivial one-object site `Discrete PUnit`)**: on the discrete one-object
site with the minimal (trivial) Grothendieck topology, no `ChartDetectorObstruction` can exist
(because a detector sheaf with empty sections at the unique object is initial, forcing every stage
and hence the colimit apex to be initial, contradicting finality). -/
theorem not_chartDetectorObstruction_punit :
    ¬ ChartDetectorObstruction (⊥ : GrothendieckTopology (Discrete PUnit.{1}))
        (Discrete.mk PUnit.unit) := by
  intro hObs
  let J : GrothendieckTopology (Discrete PUnit.{1}) := ⊥
  have hBot : ∀ c : Discrete PUnit.{1}, (⊥ : Sieve c) ∉ J c := by
    intro c hc
    have htop : (⊥ : Sieve c) = ⊤ := by simp [J] at hc
    have hmem : (⊥ : Sieve c) (𝟙 c) := by rw [htop]; trivial
    exact hmem
  obtain ⟨I, hI, _, cocone, hColim, hApexFinal, hDet⟩ := hObs.exists_obstruction
  let o : (siteSheaves J) _⦋0⦌ := SiteSheaves.emptyCoverSheaf (infinityTopology J)
  have hoInit : IsInitial (siteSheaves J) o :=
    SiteSheaves.isInitial_emptyCoverSheaf (infinityTopology J)
  have hoTrunc : IsTruncatedObject 0 o := by
    rw [isTruncatedObject_sheavesOnSite_iff_val]
    exact (presheaves.ofSieve_isTruncatedObject
      (SiteSheaves.emptyCoverSieve (infinityTopology J))).mono (by decide)
  have hInitStage : ∀ k : I _⦋0⦌,
      IsInitial (siteSheaves J)
        (cocone.app (op ⦋0⦌) ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) k)) := by
    intro k
    obtain ⟨B, ⟨dEdge⟩, hBEmpty⟩ := hDet k
    rw [isInitial_siteSheaves_iff_of_bot_not_mem J hBot]
    intro c
    cases c with | mk u =>
      cases u
      refine ⟨fun x ↦ hBEmpty.false ?_⟩
      exact (presheaves.nonempty_kanValue_of_edge
        (dEdge.map (SiteSheaves.sheavesOnSite (infinityTopology J)).ι)
        (ComposableArrows.mk₀ (Discrete.mk PUnit.unit)) ⟨x⟩).some
  have hInitHC (k : I _⦋0⦌) :
      Limits.IsInitial (HomotopyCategory.mk
        (cocone.app (op ⦋0⦌) ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) k))) :=
    (((SimplicialMap.isHInitial_iff_isInitial _).2 (hInitStage k)).isInitial_homotopyCategory).some
  obtain ⟨χ, -⟩ := hColim.exists_homMk_colimitConeLeg_comp_eq hoTrunc
    (fun k ↦ (hInitHC k).to (HomotopyCategory.mk o))
    (fun k k' _ ↦ (hInitHC k).hom_ext _ _)
  obtain ⟨g, -⟩ := exists_edge_of_homotopyCategory_hom χ
  let q : (Δ[1] : SSet.{1}) ⟶ siteSheaves J := SSet.yonedaEquiv.symm g.edge
  let : FunctorToTypes.Small.{0} (⊥_ SSet.{1}) := fun d ↦
    small_of_injective (f := fun _ ↦ (PUnit.unit : PUnit.{1})) fun x _ _ ↦
      PEmpty.elim ((initial.to ((Functor.const _).obj (PEmpty : Type 1))).app d x)
  have h₀ : q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = colimitConeApex cocone := by
    rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, g.src_eq]; rfl
  have h₁ : q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = o := by
    rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 1),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, g.tgt_eq]; rfl
  have hApexInit : IsInitial (siteSheaves J) (colimitConeApex cocone) :=
    h₀ ▸ isInitial_of_edge_to_isInitial
      ((isInfinityTopos_siteSheaves J).hasSmallUniversalColimits (⊥_ SSet.{1})) q
      (h₁.symm ▸ hoInit)
  obtain ⟨h1⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hApexFinal).isTerminal_homotopyCategory
  obtain ⟨h2⟩ :=
    ((SimplicialMap.isHFinal_iff_isFinal _).2 (isFinal_terminalSheaf J)).isTerminal_homotopyCategory
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom (h2.uniqueUpToIso h1).hom
  have hTne :
      Nonempty ((presheaves.kanValue (terminalSheaf J).val
        (ComposableArrows.mk₀ (Discrete.mk PUnit.unit))).obj _⦋0⦌) :=
    SiteSheaves.nonempty_kanValue_ofSieve_iff.2 trivial
  have hApexNe := presheaves.nonempty_kanValue_of_edge
    (e.map (SiteSheaves.sheavesOnSite (infinityTopology J)).ι)
    (ComposableArrows.mk₀ (Discrete.mk PUnit.unit)) hTne
  exact not_isEmpty_iff.2 hApexNe
    ((isInitial_siteSheaves_iff_of_bot_not_mem J hBot _).1 hApexInit (Discrete.mk PUnit.unit))

end AbstractChartObstruction

/-! ### Section 2: Transitive cyclic profinite orbit site `Orbit` (intended connected model for `Spec(𝔽_q)` / `G = ℤ̂`, `@Yonoha`) -/

section CyclicOrbitSite

/-- An object of the transitive cyclic profinite orbit site `Orbit` (intended connected model for
`Spec(𝔽_q)`, `G = ℤ̂`, `U_a = ℤ̂ / a ℤ̂` for `a > 0`; the étale-site comparison is not formalized
here), adapted from `@Yonoha` `#4081#issuecomment-8043090535`. -/
abbrev Orbit : Type := { n : ℕ // 0 < n }

/-- A morphism `U_b ⟶ U_a` in `Orbit`: divisibility `a ∣ b` together with the shift `t : Fin a`
representing `x ↦ (x + t) mod a`. -/
structure Arrow (b a : Orbit) : Type where
  /-- Divisibility `a ∣ b`. -/
  divides : a.val ∣ b.val
  /-- Translation shift `f(0) ∈ Fin a`. -/
  shift : Fin a.val

/-- Residue of `k : ℕ` modulo `a.val` in `Fin a.val`. -/
@[expose] def residue (a : Orbit) (k : ℕ) : Fin a.val :=
  ⟨k % a.val, Nat.mod_lt _ a.property⟩

/-- Basepoint `0 : Fin a.val`. -/
@[expose] def zero (a : Orbit) : Fin a.val := ⟨0, a.property⟩

/-- Translation by `k : ℕ` on `Fin a.val`. -/
@[expose] def translate (a : Orbit) (k : ℕ) (x : Fin a.val) : Fin a.val :=
  residue a (x.val + k)

/-- Evaluation of an arrow `f : Arrow b a` on `x : Fin b.val`. -/
@[expose] def act {b a : Orbit} (f : Arrow b a) (x : Fin b.val) : Fin a.val :=
  residue a (x.val + f.shift.val)

private theorem reduce_add {a b : ℕ} (h : a ∣ b) (m t : ℕ) :
    (m % b + t) % a = (m + t) % a := by
  rw [Nat.add_mod (m % b) t a, Nat.mod_mod_of_dvd _ h, ← Nat.add_mod]

/-- Identity arrow `U_a ⟶ U_a`. -/
@[expose] def idArr (a : Orbit) : Arrow a a := ⟨dvd_refl _, zero a⟩

/-- Composition of arrows `U_c ⟶ U_b ⟶ U_a`. -/
@[expose] def compArr {c b a : Orbit} (g : Arrow c b) (f : Arrow b a) : Arrow c a :=
  ⟨dvd_trans f.divides g.divides, residue a (g.shift.val + f.shift.val)⟩

theorem act_zero {b a : Orbit} (f : Arrow b a) : act f (zero b) = f.shift := by
  apply Fin.ext
  change (0 + f.shift.val) % a.val = f.shift.val
  rw [Nat.zero_add, Nat.mod_eq_of_lt f.shift.isLt]

theorem act_id (a : Orbit) (x : Fin a.val) : act (idArr a) x = x := by
  apply Fin.ext
  change (x.val + 0) % a.val = x.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt x.isLt]

theorem act_comp {c b a : Orbit} (g : Arrow c b) (f : Arrow b a) (x : Fin c.val) :
    act (compArr g f) x = act f (act g x) := by
  apply Fin.ext
  change (x.val + (g.shift.val + f.shift.val) % a.val) % a.val =
    ((x.val + g.shift.val) % b.val + f.shift.val) % a.val
  rw [Nat.add_mod_mod, reduce_add f.divides, Nat.add_assoc]

theorem same_shift {b a : Orbit} {f g : Arrow b a} (h : f.shift = g.shift) : f = g := by
  cases f; cases g; cases h; rfl

theorem ext_act {b a : Orbit} {f g : Arrow b a}
    (h : ∀ x, act f x = act g x) : f = g := by
  apply same_shift
  simpa only [act_zero] using h (zero b)

instance instSmallCategoryOrbit : SmallCategory.{0} Orbit where
  Hom b a := Arrow b a
  id := idArr
  comp := compArr
  id_comp := by
    intro a b f
    apply ext_act
    intro x
    exact (act_comp (idArr a) f x).trans (congrArg (act f) (act_id a x))
  comp_id := by
    intro a b f
    apply ext_act
    intro x
    exact (act_comp f (idArr b) x).trans (act_id b (act f x))
  assoc := by
    intro a b c d f g h
    apply ext_act
    intro x
    simp only [act_comp]

/-- Translation-equivariance of a map `Fin b.val → Fin a.val` under the `ℤ`-action. -/
@[expose] def IsEquivariant {b a : Orbit} (m : Fin b.val → Fin a.val) : Prop :=
  ∀ (k : ℕ) (x : Fin b.val), m (translate b k x) = translate a k (m x)

theorem act_equivariant {b a : Orbit} (f : Arrow b a) : IsEquivariant (act f) := by
  intro k x
  apply Fin.ext
  change ((x.val + k) % b.val + f.shift.val) % a.val =
    ((x.val + f.shift.val) % a.val + k) % a.val
  rw [reduce_add f.divides, Nat.mod_add_mod]
  congr 1
  omega

private theorem trans_full_zero (b : Orbit) : translate b b.val (zero b) = zero b := by
  apply Fin.ext
  change (0 + b.val) % b.val = 0
  rw [Nat.zero_add, Nat.mod_self]

theorem divisor_of_equivariant {b a : Orbit} {m : Fin b.val → Fin a.val}
    (hm : IsEquivariant m) : a.val ∣ b.val := by
  have H := congrArg Fin.val (hm b.val (zero b))
  rw [trans_full_zero] at H
  change (m (zero b)).val = ((m (zero b)).val + b.val) % a.val at H
  have G : (m (zero b)).val + b.val ≡ (m (zero b)).val + 0 [MOD a.val] := by
    unfold Nat.ModEq
    rw [← H, Nat.add_zero, Nat.mod_eq_of_lt (m (zero b)).isLt]
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ G)

/-- Construct an arrow in `Orbit` from an equivariant map `Fin b.val → Fin a.val`. -/
@[expose] def ofEquivariant {b a : Orbit} (m : Fin b.val → Fin a.val)
    (hm : IsEquivariant m) : Arrow b a :=
  ⟨divisor_of_equivariant hm, m (zero b)⟩

theorem ofEquivariant_act {b a : Orbit} (m : Fin b.val → Fin a.val)
    (hm : IsEquivariant m) (x : Fin b.val) : act (ofEquivariant m hm) x = m x := by
  have H := hm x.val (zero b)
  have hx : translate b x.val (zero b) = x := by
    apply Fin.ext
    change (0 + x.val) % b.val = x.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt x.isLt]
  rw [hx] at H
  change m x = residue a ((m (zero b)).val + x.val) at H
  change residue a (x.val + (m (zero b)).val) = m x
  rw [Nat.add_comm]
  exact H.symm

/-- Explicit bijection between arrows `b ⟶ a` in `Orbit` and equivariant maps
`Fin b.val → Fin a.val` (`@Yonoha` `#4081#issuecomment-8043090535`). -/
@[expose] def arrowEquiv (b a : Orbit) :
    (b ⟶ a) ≃ { m : Fin b.val → Fin a.val // IsEquivariant m } where
  toFun f := ⟨act f, act_equivariant f⟩
  invFun m := ofEquivariant m.val m.property
  left_inv f := ext_act (fun x ↦ ofEquivariant_act (act f) (act_equivariant f) x)
  right_inv m := Subtype.ext (funext (ofEquivariant_act m.val m.property))

theorem act_eq_iff_mod {b a : Orbit} (f : b ⟶ a) (x y : Fin b.val) :
    act f x = act f y ↔ x.val ≡ y.val [MOD a.val] := by
  constructor
  · intro H
    have H' : x.val + f.shift.val ≡ y.val + f.shift.val [MOD a.val] := congrArg Fin.val H
    exact Nat.ModEq.add_right_cancel' _ H'
  · intro H
    apply Fin.ext
    exact H.add_right f.shift.val

theorem deck_translation_in_fiber {b a : Orbit} (f : b ⟶ a) (x : Fin b.val) (k : ℕ) :
    act f (translate b (a.val * k) x) = act f x := by
  calc
    _ = translate a (a.val * k) (act f x) := act_equivariant f _ _
    _ = _ := by
      apply Fin.ext
      change ((act f x).val + a.val * k) % a.val = (act f x).val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (act f x).isLt]

theorem deck_free {b a : Orbit} (f : b ⟶ a) (x : Fin b.val)
    (k l : Fin (b.val / a.val))
    (H : translate b (a.val * k.val) x = translate b (a.val * l.val) x) : k = l := by
  have H' : x.val + a.val * k.val ≡ x.val + a.val * l.val [MOD b.val] := congrArg Fin.val H
  have H'' := Nat.ModEq.add_left_cancel' x.val H'
  have Hmul : a.val * k.val ≡ a.val * l.val [MOD a.val * (b.val / a.val)] := by
    simpa only [Nat.mul_div_cancel' f.divides] using H''
  have Hkl := Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt a.property) Hmul
  apply Fin.ext
  change k.val % (b.val / a.val) = l.val % (b.val / a.val) at Hkl
  rw [Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt l.isLt] at Hkl
  exact Hkl

theorem deck_torsor {b a : Orbit} (f : b ⟶ a) (x y : Fin b.val)
    (H : act f x = act f y) :
    ∃! k : Fin (b.val / a.val), translate b (a.val * k.val) x = y := by
  let d := y.val + b.val - x.val
  have hxd : x.val + d = y.val + b.val := Nat.add_sub_of_le (by have := x.isLt; omega)
  have hmd : x.val + d ≡ x.val + 0 [MOD a.val] := by
    rw [hxd]
    exact ((act_eq_iff_mod f x y).mp H).symm.add f.divides.modEq_zero_nat
  have hd : a.val ∣ d :=
    Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' x.val hmd)
  let t := d % b.val
  have ht : a.val ∣ t := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    change d % b.val % a.val = 0
    rw [Nat.mod_mod_of_dvd _ f.divides, Nat.dvd_iff_mod_eq_zero.mp hd]
  have htb : t < b.val := Nat.mod_lt _ b.property
  let k : Fin (b.val / a.val) := ⟨t / a.val, (Nat.div_lt_iff_lt_mul a.property).mpr
    (by rw [Nat.mul_comm, Nat.mul_div_cancel' f.divides]; exact htb)⟩
  have hk : translate b (a.val * k.val) x = y := by
    apply Fin.ext
    change (x.val + a.val * (t / a.val)) % b.val = y.val
    rw [Nat.mul_div_cancel' ht]
    change (x.val + d % b.val) % b.val = y.val
    rw [Nat.add_mod_mod, hxd, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
  exact ⟨k, hk, fun l hl ↦ deck_free f x l k (hl.trans hk.symm)⟩

/-- Deck automorphism `k ∈ Fin (b / a)` of `U_b` over `f : U_b ⟶ U_a`. -/
@[expose] def deckMap {b a : Orbit} (_f : b ⟶ a) (k : Fin (b.val / a.val)) : b ⟶ b :=
  ⟨dvd_refl _, residue b (a.val * k.val)⟩

theorem deckMap_act {b a : Orbit} (f : b ⟶ a) (k : Fin (b.val / a.val)) (x : Fin b.val) :
    act (deckMap f k) x = translate b (a.val * k.val) x := by
  apply Fin.ext
  change (x.val + (a.val * k.val) % b.val) % b.val = (x.val + a.val * k.val) % b.val
  rw [Nat.add_mod_mod]

theorem deckMap_over {b a : Orbit} (f : b ⟶ a) (k : Fin (b.val / a.val)) :
    deckMap f k ≫ f = f := by
  apply ext_act
  intro x
  exact (act_comp (deckMap f k) f x).trans
    ((congrArg (act f) (deckMap_act f k x)).trans (deck_translation_in_fiber f x k.val))

theorem deck_comp_shift {b a c : Orbit} (f : b ⟶ a) (g : c ⟶ b) (k : Fin (b.val / a.val)) :
    (g ≫ deckMap f k).shift = translate b (a.val * k.val) g.shift := by
  calc
    _ = act (g ≫ deckMap f k) (zero c) := (act_zero _).symm
    _ = act (deckMap f k) (act g (zero c)) := act_comp g (deckMap f k) _
    _ = act (deckMap f k) g.shift := congrArg _ (act_zero g)
    _ = _ := deckMap_act f k g.shift

/-- Every arrow `f : U_b ⟶ U_a` makes lifts `c ⟶ b` over `c ⟶ a` a free transitive torsor under
the cyclic deck group `C_{b/a}` (`@Yonoha` `#4081#issuecomment-8043090535`). -/
theorem deck_torsor_arrows {b a c : Orbit} (f : b ⟶ a) (g g' : c ⟶ b)
    (H : g ≫ f = g' ≫ f) :
    ∃! k : Fin (b.val / a.val), g ≫ deckMap f k = g' := by
  have hp : act f g.shift = act f g'.shift := congrArg Arrow.shift H
  obtain ⟨k, hk, hu⟩ := deck_torsor f g.shift g'.shift hp
  refine ⟨k, same_shift ((deck_comp_shift f g k).trans hk), ?_⟩
  intro l hl
  exact hu l ((deck_comp_shift f g l).symm.trans (congrArg Arrow.shift hl))

/-- Explicit factorization of `g : c ⟶ a` through `f : b ⟶ a` whenever `b.val ∣ c.val`. -/
@[expose] def factorArr {b a c : Orbit} (f : b ⟶ a) (g : c ⟶ a)
    (h : b.val ∣ c.val) : c ⟶ b :=
  ⟨h, ⟨(g.shift.val + a.val - f.shift.val) % a.val,
    lt_of_lt_of_le (Nat.mod_lt _ a.property) (Nat.le_of_dvd b.property f.divides)⟩⟩

theorem factorArr_comp {b a c : Orbit} (f : b ⟶ a) (g : c ⟶ a)
    (h : b.val ∣ c.val) : factorArr f g h ≫ f = g := by
  apply same_shift
  apply Fin.ext
  change (((g.shift.val + a.val - f.shift.val) % a.val) + f.shift.val) % a.val = g.shift.val
  have hf : f.shift.val ≤ g.shift.val + a.val := by
    have := f.shift.isLt
    omega
  rw [Nat.mod_add_mod, Nat.sub_add_cancel hf]
  simpa using Nat.mod_eq_of_lt g.shift.isLt

/-- Factorization predicate: `g : c ⟶ a` factors through `f : b ⟶ a`. -/
@[expose] def Factors {b a c : Orbit} (f : b ⟶ a) (g : c ⟶ a) : Prop :=
  ∃ k : c ⟶ b, k ≫ f = g

theorem factors_iff {b a c : Orbit} (f : b ⟶ a) (g : c ⟶ a) :
    Factors f g ↔ b.val ∣ c.val :=
  ⟨fun ⟨k, _⟩ ↦ k.divides, fun h ↦ ⟨factorArr f g h, factorArr_comp f g h⟩⟩

/-- Least common multiple orbit `U_{lcm(b, c)}`. -/
@[expose] def lcmObj (b c : Orbit) : Orbit :=
  ⟨Nat.lcm b.val c.val, Nat.lcm_pos b.property c.property⟩

/-- Canonical projection `U_{lcm(b, c)} ⟶ U_c`. -/
@[expose] def lcmProjection (b c : Orbit) : lcmObj b c ⟶ c :=
  ⟨Nat.dvd_lcm_right _ _, zero c⟩

/-- Pullback of the principal sieve generated by `f : U_b ⟶ U_a` along `g : U_c ⟶ U_a` is the
principal sieve generated by `lcmProjection b c : U_{lcm(b, c)} ⟶ U_c`. -/
theorem pullback_principal {b a c d : Orbit} (f : b ⟶ a) (g : c ⟶ a) (k : d ⟶ c) :
    Factors f (k ≫ g) ↔ Factors (lcmProjection b c) k := by
  rw [factors_iff, factors_iff]
  change b.val ∣ d.val ↔ Nat.lcm b.val c.val ∣ d.val
  rw [Nat.lcm_dvd_iff]
  exact ⟨fun hb ↦ ⟨hb, k.divides⟩, And.left⟩

/-- Common refinement of any cospan `U_b ⟶ U_a ⟵ U_c` via `U_{lcm(b, c)}`. -/
theorem common_refinement {b a c : Orbit} (f : b ⟶ a) (g : c ⟶ a) :
    ∃ h : lcmObj b c ⟶ b, h ≫ f = lcmProjection b c ≫ g :=
  ⟨factorArr f (lcmProjection b c ≫ g) (Nat.dvd_lcm_left _ _),
    factorArr_comp f (lcmProjection b c ≫ g) (Nat.dvd_lcm_left _ _)⟩

theorem any_nonempty_sieve_contains_refinement {b a c : Orbit} (f : b ⟶ a) (g : c ⟶ a) :
    Factors f (lcmProjection b c ≫ g) :=
  (pullback_principal f g (lcmProjection b c)).2 ⟨𝟙 _, Category.id_comp _⟩

/-- The terminal orbit `U_1 = ℤ̂ / ℤ̂` (intended to model `Spec(𝔽_q)`). -/
abbrev terminalOrbit : Orbit := ⟨1, Nat.one_pos⟩

/-- Every orbit `U_a` admits a unique morphism to `terminalOrbit`. -/
@[expose] def isTerminal_terminalOrbit : IsTerminal terminalOrbit :=
  IsTerminal.ofUniqueHom (fun _ ↦ ⟨one_dvd _, zero terminalOrbit⟩) fun _ f ↦
    same_shift (Fin.ext (by have h : f.shift.val < 1 := f.shift.isLt; change f.shift.val = 0; omega))

/-- `Orbit` satisfies the right Ore condition (`common_refinement`). -/
theorem cyclicOrbitRightOre : GrothendieckTopology.RightOreCondition Orbit := by
  intro a b c f g
  obtain ⟨h, hh⟩ := common_refinement f g
  exact ⟨lcmObj b c, h, lcmProjection b c, hh⟩

/-- The atomic Grothendieck topology on `Orbit`, in which a sieve is covering iff it is nonempty. -/
@[expose] def cyclicOrbitTopology : GrothendieckTopology Orbit :=
  GrothendieckTopology.atomic cyclicOrbitRightOre

theorem mem_cyclicOrbitTopology_iff {a : Orbit} (S : Sieve a) :
    S ∈ cyclicOrbitTopology a ↔ ∃ (b : Orbit) (f : b ⟶ a), S f :=
  Iff.rfl

theorem bot_not_mem_cyclicOrbitTopology (a : Orbit) :
    (⊥ : Sieve a) ∉ cyclicOrbitTopology a := by
  rintro ⟨_, _, h⟩
  exact h

/-- Every representable presheaf on `Orbit` is a sheaf for `cyclicOrbitTopology`
(subcanonicality). -/
instance cyclicOrbitTopology_subcanonical : cyclicOrbitTopology.Subcanonical := by
  refine GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _ fun d ↦ ?_
  intro a S hS fam hcompat
  obtain ⟨b, f, hf⟩ := hS
  let g : b ⟶ d := fam f hf
  have hInv : ∀ k : Fin (b.val / a.val), deckMap f k ≫ g = g := by
    intro k
    have hcomm : deckMap f k ≫ f = 𝟙 b ≫ f := by rw [deckMap_over, Category.id_comp]
    have h := hcompat (deckMap f k) (𝟙 b) hf hf hcomm
    simpa [yoneda] using h
  have hda : d.val ∣ a.val := by
    by_cases hba : b.val / a.val = 1
    · have heq : b.val = a.val := by
        have hmul := Nat.mul_div_cancel' f.divides
        rw [hba, mul_one] at hmul
        exact hmul.symm
      simpa [heq] using g.divides
    · have hlt : 1 < b.val / a.val := by
        have hpos : 0 < b.val / a.val :=
          Nat.div_pos (Nat.le_of_dvd b.property f.divides) a.property
        omega
      let k1 : Fin (b.val / a.val) := ⟨1, hlt⟩
      have hshift : (deckMap f k1 ≫ g).shift = g.shift := congrArg Arrow.shift (hInv k1)
      have hval : ((a.val % b.val) + g.shift.val) % d.val = g.shift.val := by
        have h := congrArg Fin.val hshift
        change ((a.val * 1) % b.val + g.shift.val) % d.val = g.shift.val at h
        simpa [Nat.mul_one] using h
      have hmod : a.val % b.val = a.val :=
        Nat.mod_eq_of_lt (by
          have hmul := Nat.mul_div_cancel' f.divides
          have : a.val * 1 < a.val * (b.val / a.val) :=
            Nat.mul_lt_mul_of_pos_left hlt a.property
          omega)
      rw [hmod] at hval
      have hme : a.val + g.shift.val ≡ 0 + g.shift.val [MOD d.val] := by
        unfold Nat.ModEq
        rw [hval, Nat.zero_add, Nat.mod_eq_of_lt g.shift.isLt]
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' _ hme)
  let t : a ⟶ d := ⟨hda, residue d (g.shift.val + d.val - f.shift.val % d.val)⟩
  have hft : f ≫ t = g := by
    apply same_shift
    apply Fin.ext
    change (f.shift.val + (g.shift.val + d.val - f.shift.val % d.val) % d.val) % d.val =
      g.shift.val
    have hf : f.shift.val % d.val ≤ g.shift.val + d.val := by
      have := Nat.mod_lt f.shift.val d.property
      omega
    rw [Nat.add_mod_mod, Nat.add_mod f.shift.val, Nat.add_mod_mod, Nat.add_sub_of_le hf,
      Nat.add_mod_right, Nat.mod_eq_of_lt g.shift.isLt]
  refine ⟨t, ?_, ?_⟩
  · intro c p hp
    obtain ⟨h, hh⟩ := common_refinement f p
    have hcomp : h ≫ fam f hf = lcmProjection b c ≫ fam p hp :=
      hcompat h (lcmProjection b c) hf hp hh
    have hleft : lcmProjection b c ≫ (p ≫ t) = lcmProjection b c ≫ fam p hp := by
      rw [← Category.assoc, ← hh, Category.assoc, hft]
      exact hcomp
    apply ext_act
    intro x
    let x' : Fin (lcmObj b c).val :=
      ⟨x.val, lt_of_lt_of_le x.isLt
        (Nat.le_of_dvd (lcmObj b c).property (Nat.dvd_lcm_right b.val c.val))⟩
    have hx : act (compArr (lcmProjection b c) (p ≫ t)) x' =
        act (compArr (lcmProjection b c) (fam p hp)) x' :=
      congrArg (fun φ : lcmObj b c ⟶ d ↦ act φ x') hleft
    rw [act_comp, act_comp] at hx
    have hproj : act (lcmProjection b c) x' = x := by
      apply Fin.ext
      change (x.val + 0) % c.val = x.val
      rw [Nat.add_zero, Nat.mod_eq_of_lt x.isLt]
    rw [hproj] at hx
    exact hx
  · intro t' ht'
    have h1 : f ≫ t' = f ≫ t := by
      rw [hft]
      exact ht' f hf
    apply ext_act
    intro x
    have hsurj : ∃ y : Fin b.val, act f y = x := by
      let yv : ℕ := (x.val + a.val - f.shift.val) % a.val
      have hyv : yv < b.val :=
        lt_of_lt_of_le (Nat.mod_lt _ a.property) (Nat.le_of_dvd b.property f.divides)
      refine ⟨⟨yv, hyv⟩, ?_⟩
      apply Fin.ext
      change ((x.val + a.val - f.shift.val) % a.val + f.shift.val) % a.val = x.val
      have hf' : f.shift.val ≤ x.val + a.val := by have := f.shift.isLt; omega
      rw [Nat.mod_add_mod, Nat.sub_add_cancel hf', Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    obtain ⟨y, rfl⟩ := hsurj
    have hy : act (compArr f t') y = act (compArr f t) y :=
      congrArg (fun φ : b ⟶ d ↦ act φ y) h1
    rw [act_comp, act_comp] at hy
    exact hy

/-- The `∞`-Grothendieck topology on `nerve Orbit` induced by `cyclicOrbitTopology`. -/
@[expose] def cyclicOrbitInfinityTopology : InfinityGrothendieckTopology (nerve Orbit) :=
  infinityTopology cyclicOrbitTopology

/-- The uncompleted `∞`-topos `Shv(N(Orbit))` on the cyclic profinite orbit site `Orbit`
(intended to present the connected finite-étale basis of `Spec(𝔽_q)`; the comparison with
`Spec(𝔽_q)_et` is not formalized here). -/
abbrev cyclicOrbitSheaves : SSet.{1} :=
  siteSheaves cyclicOrbitTopology

/-- `cyclicOrbitSheaves` is an `∞`-topos (HTT Proposition 6.2.2.7). -/
theorem isInfinityTopos_cyclicOrbitSheaves : IsInfinityTopos.{0, 1} cyclicOrbitSheaves :=
  isInfinityTopos_siteSheaves cyclicOrbitTopology

/-- A sheaf in `cyclicOrbitSheaves` is initial iff its value at every orbit `U_a` is empty. -/
theorem isInitial_cyclicOrbitSheaves_iff (F : cyclicOrbitSheaves _⦋0⦌) :
    IsInitial cyclicOrbitSheaves F ↔
      ∀ a : Orbit, IsEmpty ((presheaves.kanValue F.val (ComposableArrows.mk₀ a)).obj _⦋0⦌) :=
  isInitial_siteSheaves_iff_of_bot_not_mem cyclicOrbitTopology bot_not_mem_cyclicOrbitTopology F

/-- The `2`-power orbit `U_{2^e}` for `e : ℕ`. -/
@[expose] def twoPowOrbit (e : ℕ) : Orbit :=
  ⟨2 ^ e, pow_pos (by decide) e⟩

/-- For any orbit `m : Orbit`, `d = 2^{v_2(m) + 1}` does not divide `m.val`
(`@Yonoha` `#4081#issuecomment-8024597338` §3). -/
theorem not_dvd_twoPow_succ (m : Orbit) :
    ¬ (twoPowOrbit (m.val.factorization 2 + 1)).val ∣ m.val := by
  intro hdvd
  have hle :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.ne_of_gt m.property)).1 hdvd
  omega

/-! #### Unconditional finite-join presheaf tower on `Orbit` -/

/-- The lifted nerve of `ℕ` indexing the finite-join tower. -/
abbrev cyclicTowerIndex : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj (nerve ℕ)

private instance : FunctorToTypes.Small.{0} cyclicTowerIndex :=
  fun _ ↦ small_of_injective ULift.down_injective

private theorem isFiltered_cyclicTowerIndex : HigherToposTheory.IsFiltered cyclicTowerIndex := by
  have h : HigherToposTheory.IsFiltered (nerve ℕ) := isFiltered_nerve_iff_ordinary.2 inferInstance
  rw [HigherToposTheory.IsFiltered, ← Cardinal.lift_aleph0.{1, 0}]
  exact (isKappaFiltered_lift_iff.{1, 0, 1} _ _).2
    ((isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff.{0, 1} _ _).2
        ((isKappaFiltered_iff_shared _ _).1 h)))

/-- For a target orbit `d : Orbit`, the free simplicial space `E(Hom(U, d)) := N(Codiscrete (U ⟶ d))`. -/
abbrev cyclicFreeSpace (d U : Orbit) : SSet.{0} :=
  nerve (Codiscrete (U ⟶ d))

/-- The `n`-th finite-join / skeletal stage of `cyclicFreeSpace d U`: `sk_n(E(Hom(U, d)))`
(`skeleton (n + 1)` in Mathlib's `SimplicialSet.Skeleton` convention). -/
abbrev cyclicRawStageObj (d : Orbit) (n : ℕ) (U : Orbit) : SSet.{0} :=
  ((cyclicFreeSpace d U).skeleton (n + 1) : SSet.{0})

private theorem mem_skeleton_dim_lt {X : SSet.{0}} {r : ℕ} {k : SimplexCategoryᵒᵖ}
    {x : X.obj k} (hx : x ∈ (X.skeleton r).obj k)
    {m : ℕ} {f : k.unop ⟶ ⦋m⦌} [Epi f] {y : X.nonDegenerate m} (hy : x = X.map f.op y.1) :
    m < r := by
  obtain ⟨s, hs⟩ := isSplitEpi_of_epi f
  have hmem : X.map s.op x ∈ (X.skeleton r).obj (op ⦋m⦌) := (X.skeleton r).map s.op hx
  rw [hy, ← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp, hs, op_id, X.map_id] at hmem
  exact (X.mem_skeleton_obj_iff_of_nonDegenerate y r).1 hmem

private def cyclicRawStep (d : Orbit) {n m : ℕ} (h : n ≤ m) (U : Orbit) :
    cyclicRawStageObj d n U ⟶ cyclicRawStageObj d m U :=
  Subcomplex.homOfLE ((cyclicFreeSpace d U).skeleton.monotone (Nat.add_le_add_right h 1))

private def cyclicRawRestrict (d : Orbit) (n : ℕ) {U V : Orbit} (φ : V ⟶ U) :
    cyclicRawStageObj d n U ⟶ cyclicRawStageObj d n V :=
  Subcomplex.lift
    (((cyclicFreeSpace d U).skeleton (n + 1)).ι ≫
      nerveMap (Codiscrete.functorOfFun (fun ψ : U ⟶ d ↦ φ ≫ ψ))) <| by
    rintro k _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨m, f, _, y, hy⟩ := (cyclicFreeSpace d U).exists_nonDegenerate x
    have hm : m < n + 1 := mem_skeleton_dim_lt hx hy
    have hnat :
        (nerveMap (Codiscrete.functorOfFun (fun ψ : U ⟶ d ↦ φ ≫ ψ))).app k x =
          (cyclicFreeSpace d V).map f.op
            ((nerveMap (Codiscrete.functorOfFun (fun ψ : U ⟶ d ↦ φ ≫ ψ))).app (op ⦋m⦌) y.1) := by
      rw [hy]
      exact ConcreteCategory.congr_hom
        ((nerveMap (Codiscrete.functorOfFun (fun ψ : U ⟶ d ↦ φ ≫ ψ))).naturality f.op) y.1
    change (nerveMap (Codiscrete.functorOfFun (fun ψ : U ⟶ d ↦ φ ≫ ψ))).app k x ∈
      ((cyclicFreeSpace d V).skeleton (n + 1)).obj k
    rw [hnat]
    exact ((cyclicFreeSpace d V).skeleton (n + 1)).map f.op
      ((cyclicFreeSpace d V).mem_skeleton
        ((nerveMap (Codiscrete.functorOfFun (fun ψ : U ⟶ d ↦ φ ≫ ψ))).app (op ⦋m⦌) y.1) hm)

private def cyclicRawDiagram (d : Orbit) (U : Orbit) : ℕ ⥤ SSet.{0} where
  obj n := cyclicRawStageObj d n U
  map h := cyclicRawStep d (leOfHom h) U
  map_id n := by
    rw [← cancel_mono ((cyclicFreeSpace d U).skeleton (n + 1)).ι]
    simp [cyclicRawStep]
  map_comp {n m l} f g := by
    rw [← cancel_mono ((cyclicFreeSpace d U).skeleton (l + 1)).ι]
    simp [cyclicRawStep]

private def cyclicRawLimitCocone (d : Orbit) (U : Orbit) : Cocone (cyclicRawDiagram d U) where
  pt := cyclicFreeSpace d U
  ι :=
    { app := fun n ↦ ((cyclicFreeSpace d U).skeleton (n + 1)).ι
      naturality := fun _ _ _ ↦ by
        simp [cyclicRawDiagram, cyclicRawStep] }

private theorem isIso_colimitDesc_cyclicRaw (d U : Orbit) :
    IsIso (colimit.desc (cyclicRawDiagram d U) (cyclicRawLimitCocone d U)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [isIso_iff_bijective]
  constructor
  · intro x y hxy
    obtain ⟨n₁, x₁, rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation _ _).obj k) (colimit.isColimit (cyclicRawDiagram d U))) x
    obtain ⟨n₂, y₂, rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation _ _).obj k) (colimit.isColimit (cyclicRawDiagram d U))) y
    let n := max n₁ n₂
    let x' := ((cyclicRawDiagram d U).map (homOfLE (le_max_left n₁ n₂))).app k x₁
    let y' := ((cyclicRawDiagram d U).map (homOfLE (le_max_right n₁ n₂))).app k y₂
    have hx' : (colimit.ι (cyclicRawDiagram d U) n).app k x' =
        (colimit.ι (cyclicRawDiagram d U) n₁).app k x₁ :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (colimit.w (cyclicRawDiagram d U) (homOfLE (le_max_left n₁ n₂))) k) x₁
    have hy' : (colimit.ι (cyclicRawDiagram d U) n).app k y' =
        (colimit.ι (cyclicRawDiagram d U) n₂).app k y₂ :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (colimit.w (cyclicRawDiagram d U) (homOfLE (le_max_right n₁ n₂))) k) y₂
    change (colimit.ι (cyclicRawDiagram d U) n₁).app k x₁ =
      (colimit.ι (cyclicRawDiagram d U) n₂).app k y₂
    change (colimit.desc (cyclicRawDiagram d U) (cyclicRawLimitCocone d U)).app k
        ((colimit.ι (cyclicRawDiagram d U) n₁).app k x₁) =
      (colimit.desc (cyclicRawDiagram d U) (cyclicRawLimitCocone d U)).app k
        ((colimit.ι (cyclicRawDiagram d U) n₂).app k y₂) at hxy
    rw [← hx', ← hy'] at hxy ⊢
    congr 1
    have hL : (colimit.desc (cyclicRawDiagram d U) (cyclicRawLimitCocone d U)).app k
        ((colimit.ι (cyclicRawDiagram d U) n).app k x') = x'.1 :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (colimit.ι_desc (cyclicRawLimitCocone d U) n) k) x'
    have hR : (colimit.desc (cyclicRawDiagram d U) (cyclicRawLimitCocone d U)).app k
        ((colimit.ι (cyclicRawDiagram d U) n).app k y') = y'.1 :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (colimit.ι_desc (cyclicRawLimitCocone d U) n) k) y'
    rw [hL, hR] at hxy
    exact Subtype.ext hxy
  · intro f
    let n := k.unop.len
    let a : (cyclicRawStageObj d n U).obj k :=
      ⟨f, (cyclicFreeSpace d U).mem_skeleton f (Nat.lt_succ_self n)⟩
    refine ⟨(colimit.ι (cyclicRawDiagram d U) n).app k a, ?_⟩
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (colimit.ι_desc (cyclicRawLimitCocone d U) n) k) a

/-- When `d ∣ U`, `cyclicFreeSpace d U` is simplicially contractible. -/
private theorem geometric_cyclicFreeSpace_to_onePoint (d U : Orbit) (hd : d.val ∣ U.val) :
    simplicialGeometricWeakEquivalences
      ((Functor.isTerminalConst _ Types.isTerminalPUnit).from (cyclicFreeSpace d U) :
        cyclicFreeSpace d U ⟶ onePointSpace.{0}.obj) := by
  let ψ₀ : U ⟶ d := ⟨hd, zero d⟩
  let p : cyclicFreeSpace d U ⟶ onePointSpace.{0}.obj :=
    (Functor.isTerminalConst _ Types.isTerminalPUnit).from _
  let s : onePointSpace.{0}.obj ⟶ cyclicFreeSpace d U :=
    { app := fun _ ↦ ↾fun _ ↦ (Codiscrete.equivFun (X := U ⟶ d)).symm (fun _ ↦ ψ₀)
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro _
        apply Codiscrete.equivFun.injective; funext _; rfl }
  have hsp : s ≫ p = 𝟙 onePointSpace.{0}.obj :=
    (Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _
  let H : cyclicFreeSpace d U ⊗ Δ[1] ⟶ cyclicFreeSpace d U :=
    { app := fun k ↦ ↾fun z ↦
        (Codiscrete.equivFun (X := U ⟶ d)).symm fun j ↦
          if (SSet.stdSimplex.objEquiv (n := ⦋1⦌) (m := k) z.2).toOrderHom j = 0
          then ψ₀
          else Codiscrete.equivFun z.1 j
      naturality := fun {k l} α ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨f, θ⟩
        apply Codiscrete.equivFun.injective; funext j
        have hθ : (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map α θ)).toOrderHom j =
            (SSet.stdSimplex.objEquiv θ).toOrderHom (α.unop.toOrderHom j) := by
          simp [SSet.stdSimplex.map_apply]
        change (if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map α θ)).toOrderHom j = 0
            then ψ₀ else Codiscrete.equivFun f (α.unop.toOrderHom j)) =
          (if (SSet.stdSimplex.objEquiv θ).toOrderHom (α.unop.toOrderHom j) = 0
            then ψ₀ else Codiscrete.equivFun f (α.unop.toOrderHom j))
        rw [hθ] }
  have hH₀ : SSet.ι₀ ≫ H = p ≫ s := by
    apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro f
    apply Codiscrete.equivFun.injective; funext j; rfl
  have hH₁ : SSet.ι₁ ≫ H = 𝟙 (cyclicFreeSpace d U) := by
    apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro f
    apply Codiscrete.equivFun.injective; funext j; rfl
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  refine ⟨s, ⟨simplicialHomotopyOfCylinder H hH₀ hH₁⟩,
    ⟨simplicialHomotopyOfCylinder (CartesianMonoidalCategory.fst onePointSpace.{0}.obj Δ[1])
      (by rw [SSet.ι₀_fst, hsp]) (by rw [SSet.ι₁_fst])⟩⟩

private def cyclicKanConeObjDvd (d : Orbit) (x1 : OrdinaryRightCone ℕ) (U : Orbit) : SSet.{0} :=
  match x1 with
  | .left n => kanReplacement.obj (cyclicRawStageObj d n U)
  | .right _ => onePointSpace.{0}.obj

private def cyclicKanConeObj (d : Orbit) (x : OrdinaryRightCone ℕ × Orbitᵒᵖ) : SSet.{0} :=
  if d.val ∣ x.2.unop.val then cyclicKanConeObjDvd d x.1 x.2.unop
  else presheaves.emptySpace.{0}.obj

private def cyclicKanConeMapDvd (d : Orbit) (x1 y1 : OrdinaryRightCone ℕ) (U V : Orbit)
    (f : x1 ⟶ y1) (φ : V ⟶ U) : cyclicKanConeObjDvd d x1 U ⟶ cyclicKanConeObjDvd d y1 V :=
  match x1, y1, f with
  | .left _, .left m, f =>
      kanReplacement.map (cyclicRawStep d (leOfHom f.down) U ≫ cyclicRawRestrict d m φ)
  | .left _, .right _, _ =>
      (Functor.isTerminalConst _ Types.isTerminalPUnit).from _
  | .right _, .left _, f => PEmpty.elim f
  | .right _, .right _, _ => 𝟙 onePointSpace.{0}.obj

private def cyclicEmptyTo (X : SSet.{0}) : presheaves.emptySpace.{0}.obj ⟶ X where
  app _ := ↾fun e ↦ PEmpty.elim e
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro e; exact PEmpty.elim e

private def cyclicKanConeMap (d : Orbit) {x y : OrdinaryRightCone ℕ × Orbitᵒᵖ} (f : x ⟶ y) :
    cyclicKanConeObj d x ⟶ cyclicKanConeObj d y := by
  by_cases hx : d.val ∣ x.2.unop.val
  · have hy : d.val ∣ y.2.unop.val := dvd_trans hx f.2.unop.divides
    exact eqToHom (by unfold cyclicKanConeObj; exact ite_eq_left hx) ≫
      cyclicKanConeMapDvd d x.1 y.1 x.2.unop y.2.unop f.1 f.2.unop ≫
      eqToHom (by unfold cyclicKanConeObj; exact (ite_eq_left hy).symm)
  · exact eqToHom (by unfold cyclicKanConeObj; exact ite_eq_right hx) ≫ cyclicEmptyTo _

private theorem cyclicKanConeMap_id (d : Orbit) (x : OrdinaryRightCone ℕ × Orbitᵒᵖ) :
    cyclicKanConeMap d (𝟙 x) = 𝟙 (cyclicKanConeObj d x) := by
  rcases x with ⟨x1, U⟩
  unfold cyclicKanConeMap
  dsimp only
  by_cases hx : d.val ∣ U.unop.val
  · rw [dite_eq_left hx]
    have hDvd : cyclicKanConeMapDvd d x1 x1 U.unop U.unop (𝟙 x1) (𝟙 U.unop) =
        𝟙 (cyclicKanConeObjDvd d x1 U.unop) := by
      cases x1 with
      | left n =>
        dsimp only [cyclicKanConeMapDvd, cyclicKanConeObjDvd]
        have h1 :
            cyclicRawStep d (le_refl n) U.unop ≫
              cyclicRawRestrict d n (𝟙 U.unop) = 𝟙 (cyclicRawStageObj d n U.unop) := by
          rw [← cancel_mono ((cyclicFreeSpace d U.unop).skeleton (n + 1)).ι]
          apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro z
          apply Codiscrete.equivFun.injective; funext j
          change (𝟙 U.unop ≫ Codiscrete.equivFun z.1 j) = Codiscrete.equivFun z.1 j
          exact Category.id_comp _
        exact (congrArg kanReplacement.map h1).trans (kanReplacement.map_id _)
      | right _ => rfl
    change eqToHom _ ≫ cyclicKanConeMapDvd d x1 x1 U.unop U.unop (𝟙 x1) (𝟙 U.unop) ≫ eqToHom _ = _
    rw [hDvd, Category.id_comp, eqToHom_trans, eqToHom_refl]
  · rw [dite_eq_right hx]
    apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro e
    have hE : cyclicKanConeObj d (x1, U) = presheaves.emptySpace.{0}.obj := by
      unfold cyclicKanConeObj; exact ite_eq_right hx
    exact PEmpty.elim (cast (congrArg (fun S : SSet.{0} ↦ S.obj k) hE) e)

private theorem cyclicKanConeMap_comp (d : Orbit) {x y z : OrdinaryRightCone ℕ × Orbitᵒᵖ}
    (f : x ⟶ y) (g : y ⟶ z) :
    cyclicKanConeMap d (f ≫ g) = cyclicKanConeMap d f ≫ cyclicKanConeMap d g := by
  rcases x with ⟨x1, U⟩; rcases y with ⟨y1, V⟩; rcases z with ⟨z1, W⟩
  unfold cyclicKanConeMap
  dsimp only
  by_cases hx : d.val ∣ U.unop.val
  · have hy : d.val ∣ V.unop.val := dvd_trans hx f.2.unop.divides
    simp only [dite_eq_left hx, dite_eq_left hy]
    change eqToHom _ ≫
        cyclicKanConeMapDvd d x1 z1 U.unop W.unop (f.1 ≫ g.1) (g.2.unop ≫ f.2.unop) ≫ eqToHom _ =
      (eqToHom _ ≫ cyclicKanConeMapDvd d x1 y1 U.unop V.unop f.1 f.2.unop ≫ eqToHom _) ≫
        (eqToHom _ ≫ cyclicKanConeMapDvd d y1 z1 V.unop W.unop g.1 g.2.unop ≫ eqToHom _)
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hDvd : cyclicKanConeMapDvd d x1 z1 U.unop W.unop (f.1 ≫ g.1) (g.2.unop ≫ f.2.unop) =
        cyclicKanConeMapDvd d x1 y1 U.unop V.unop f.1 f.2.unop ≫
          cyclicKanConeMapDvd d y1 z1 V.unop W.unop g.1 g.2.unop := by
      cases x1 with
      | left n =>
        cases y1 with
        | left m =>
          cases z1 with
          | left l =>
            dsimp only [cyclicKanConeMapDvd]
            rw [← kanReplacement.map_comp]
            congr 1
            rw [← cancel_mono ((cyclicFreeSpace d W.unop).skeleton (l + 1)).ι]
            apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro s
            apply Codiscrete.equivFun.injective; funext j
            change ((g.2.unop ≫ f.2.unop) ≫ Codiscrete.equivFun s.1 j) =
              g.2.unop ≫ (f.2.unop ≫ Codiscrete.equivFun s.1 j)
            exact Category.assoc _ _ _
          | right _ =>
            exact (Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _
        | right _ =>
          cases z1 with
          | left _ => exact PEmpty.elim g.1
          | right _ =>
            exact (Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _
      | right _ =>
        cases y1 with
        | left _ => exact PEmpty.elim f.1
        | right _ =>
          cases z1 with
          | left _ => exact PEmpty.elim g.1
          | right _ => exact (Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _
    rw [hDvd, Category.assoc]
  · rw [dite_eq_right hx]
    apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro e
    have hE : cyclicKanConeObj d (x1, U) = presheaves.emptySpace.{0}.obj := by
      unfold cyclicKanConeObj; exact ite_eq_right hx
    exact PEmpty.elim (cast (congrArg (fun S : SSet.{0} ↦ S.obj k) hE) e)

private def cyclicKanConeDiagram (d : Orbit) : OrdinaryRightCone ℕ × Orbitᵒᵖ ⥤ SSet.{0} where
  obj := cyclicKanConeObj d
  map := cyclicKanConeMap d
  map_id := cyclicKanConeMap_id d
  map_comp := cyclicKanConeMap_comp d

private theorem cyclicKanConeDiagram_kanComplex (d : Orbit)
    (x : OrdinaryRightCone ℕ × Orbitᵒᵖ) :
    ((cyclicKanConeDiagram d).obj x).KanComplex := by
  dsimp only [cyclicKanConeDiagram, cyclicKanConeObj]
  split_ifs
  · cases x.1 with
    | left _ => exact kanComplex_kanReplacement _
    | right _ => exact onePointSpace.{0}.property
  · exact presheaves.emptySpace.{0}.property

private def uliftProdIso (A B : SSet.{0}) : UL.obj (A ⊗ B) ≅ UL.obj A ⊗ UL.obj B :=
  NatIso.ofComponents (fun _ ↦
    { hom := ↾fun z ↦ (ULift.up z.down.1, ULift.up z.down.2)
      inv := ↾fun z ↦ ULift.up (z.1.down, z.2.down)
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ ↦ rfl

/-- The `ℕ`-indexed Kan-replaced finite-join presheaf tower cocone on `nerve Orbit` for a target
orbit `d : Orbit`. -/
def cyclicTowerCocone (d : Orbit) :
    simplicialRightCone cyclicTowerIndex ⟶ presheaves (nerve Orbit) :=
  curry ((β_ (UL.obj (nerve Orbit).op) (simplicialRightCone cyclicTowerIndex)).hom ≫
    ((liftedOrdinaryRightConeIso ℕ).inv ⊗ₘ UL.map (nerveOpIso Orbit).inv) ≫
    (uliftProdIso (nerve (OrdinaryRightCone ℕ)) (nerve Orbitᵒᵖ)).inv ≫
    UL.map (nerveProdComparison (OrdinaryRightCone ℕ) Orbitᵒᵖ) ≫
    strictKanDiagramNerve (cyclicKanConeDiagram d) (cyclicKanConeDiagram_kanComplex d))

/-- The `n`-th finite-join presheaf stage `cyclicStagePresheaf d n` on `nerve Orbit`. -/
abbrev cyclicStagePresheaf (d : Orbit) (n : ℕ) : (presheaves (nerve Orbit)) _⦋0⦌ :=
  (cyclicTowerCocone d).app (op ⦋0⦌)
    ((simplicialRightConeDiagram.app cyclicTowerIndex).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm n)))

/-- The apex presheaf of `cyclicTowerCocone d`. -/
abbrev cyclicApexPresheaf (d : Orbit) : (presheaves (nerve Orbit)) _⦋0⦌ :=
  colimitConeApex (cyclicTowerCocone d)

private def cyclicConeAt (U : Orbit) : OrdinaryRightCone ℕ ⥤ OrdinaryRightCone ℕ × Orbitᵒᵖ where
  obj x := (x, op U)
  map f := (f, 𝟙 (op U))

private abbrev cyclicKanTowerAt (d U : Orbit) : ℕ ⥤ SSet.{0} :=
  OrdinaryRightCone.incl ℕ ⋙ cyclicConeAt U ⋙ cyclicKanConeDiagram d

private def cyclicKanTowerCoconeAt (d U : Orbit) : Cocone (cyclicKanTowerAt d U) where
  pt := (cyclicKanConeDiagram d).obj (OrdinaryRightCone.apex ℕ, op U)
  ι :=
    { app := fun n ↦ (cyclicKanConeDiagram d).map
        ((Join.edge n (ULift.up 0), 𝟙 (op U)) :
          (Join.left n, op U) ⟶ (OrdinaryRightCone.apex ℕ, op U))
      naturality := fun {n m} h ↦ by
        change (cyclicKanConeDiagram d).map
            (((OrdinaryRightCone.incl ℕ).map h, 𝟙 (op U)) :
              (Join.left n, op U) ⟶ (Join.left m, op U)) ≫
          (cyclicKanConeDiagram d).map
            ((Join.edge m (ULift.up 0), 𝟙 (op U)) :
              (Join.left m, op U) ⟶ (OrdinaryRightCone.apex ℕ, op U)) =
          (cyclicKanConeDiagram d).map
            ((Join.edge n (ULift.up 0), 𝟙 (op U)) :
              (Join.left n, op U) ⟶ (OrdinaryRightCone.apex ℕ, op U)) ≫ 𝟙 _
        rw [Category.comp_id, ← (cyclicKanConeDiagram d).map_comp]
        congr 1 }

private theorem coconeExtendToRightCone_cyclicKanTowerCoconeAt (d U : Orbit) :
    coconeExtendToRightCone (cyclicKanTowerCoconeAt d U) =
      cyclicConeAt U ⋙ cyclicKanConeDiagram d := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y f ↦ ?_)
  · cases x with
    | left _ => rfl
    | right a => obtain rfl : a = ULift.up 0 := Subsingleton.elim _ _; rfl
  · cases x with
    | left n =>
      cases y with
      | left _ => simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
      | right a =>
        obtain rfl : a = ULift.up 0 := Subsingleton.elim _ _
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        change (cyclicKanConeDiagram d).map
            ((Join.edge n (ULift.up 0), 𝟙 (op U)) :
              (Join.left n, op U) ⟶ (OrdinaryRightCone.apex ℕ, op U)) =
          (cyclicKanConeDiagram d).map
            ((f, 𝟙 (op U)) : (Join.left n, op U) ⟶ (OrdinaryRightCone.apex ℕ, op U))
        congr 1
    | right a =>
      cases y with
      | left _ => exact PEmpty.elim f
      | right b =>
        obtain rfl : a = ULift.up 0 := Subsingleton.elim _ _
        obtain rfl : b = ULift.up 0 := Subsingleton.elim _ _
        have hf : f = 𝟙 (OrdinaryRightCone.apex ℕ) := by rcases f with ⟨f'⟩; congr 1
        subst hf
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact ((cyclicKanConeDiagram d).map_id _).symm

private theorem cyclicTowerCocone_evalAtVertex (d U : Orbit) :
    cyclicTowerCocone d ≫
        evalAtVertex (ULift.up (opObjEquiv.symm (nerveEquiv.symm U))) spaces.{0} =
      strictKanCoconeNerve (cyclicKanTowerCoconeAt d U)
        (fun n ↦ cyclicKanConeDiagram_kanComplex d
          ((cyclicConeAt U).obj ((OrdinaryRightCone.incl ℕ).obj n)))
        (cyclicKanConeDiagram_kanComplex d (OrdinaryRightCone.apex ℕ, op U)) := by
  let u : (UL.obj (nerve Orbit).op) _⦋0⦌ :=
    ULift.up (opObjEquiv.symm (nerveEquiv.symm U))
  rw [cyclicTowerCocone, comp_evalAtVertex, uncurry_curry]
  have huInv : (UL.map (nerveOpIso Orbit).inv).app (op ⦋0⦌) u =
      ULift.up (ComposableArrows.mk₀ (op U) : (nerve Orbitᵒᵖ) _⦋0⦌) := by
    apply ULift.ext
    change (nerveOpIso Orbit).inv.app (op ⦋0⦌) (opObjEquiv.symm (ComposableArrows.mk₀ U)) =
      ComposableArrows.mk₀ (op U)
    rw [nerveOpIso_inv_app]
    refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
    · fin_cases j; rfl
    · omega
  have h1 :
      CartesianMonoidalCategory.lift (SSet.const u) (𝟙 (simplicialRightCone cyclicTowerIndex)) ≫
        (β_ (UL.obj (nerve Orbit).op) (simplicialRightCone cyclicTowerIndex)).hom ≫
        ((liftedOrdinaryRightConeIso ℕ).inv ⊗ₘ UL.map (nerveOpIso Orbit).inv) =
      (liftedOrdinaryRightConeIso ℕ).inv ≫
        CartesianMonoidalCategory.lift (𝟙 (UL.obj (nerve (OrdinaryRightCone ℕ))))
          (SSet.const (ULift.up (ComposableArrows.mk₀ (op U) : (nerve Orbitᵒᵖ) _⦋0⦌))) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [CartesianMonoidalCategory.lift_fst]
    · simp [CartesianMonoidalCategory.lift_snd, SSet.comp_const, SSet.const_comp, huInv]
  have h2 :
      CartesianMonoidalCategory.lift (𝟙 (UL.obj (nerve (OrdinaryRightCone ℕ))))
          (SSet.const (ULift.up (ComposableArrows.mk₀ (op U) : (nerve Orbitᵒᵖ) _⦋0⦌))) ≫
        (uliftProdIso (nerve (OrdinaryRightCone ℕ)) (nerve Orbitᵒᵖ)).inv ≫
        UL.map (nerveProdComparison (OrdinaryRightCone ℕ) Orbitᵒᵖ) =
      UL.map (nerveMap (cyclicConeAt U)) := by
    apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro x
    apply ULift.ext
    change (nerveProdComparison (OrdinaryRightCone ℕ) Orbitᵒᵖ).app k _ = _
    rw [nerveProdComparison_app]
    refine ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply Prod.ext <;> rfl
  have hfun :
      CartesianMonoidalCategory.lift (SSet.const u) (𝟙 (simplicialRightCone cyclicTowerIndex)) ≫
        (β_ (UL.obj (nerve Orbit).op) (simplicialRightCone cyclicTowerIndex)).hom ≫
        ((liftedOrdinaryRightConeIso ℕ).inv ⊗ₘ UL.map (nerveOpIso Orbit).inv) ≫
        (uliftProdIso (nerve (OrdinaryRightCone ℕ)) (nerve Orbitᵒᵖ)).inv ≫
        UL.map (nerveProdComparison (OrdinaryRightCone ℕ) Orbitᵒᵖ) =
      (liftedOrdinaryRightConeIso ℕ).inv ≫ UL.map (nerveMap (cyclicConeAt U)) := by
    have h1' := reassoc_of% h1
    rw [h1', h2]
  have hfun' := reassoc_of% hfun
  change CartesianMonoidalCategory.lift (SSet.const u) (𝟙 _) ≫
      (β_ (UL.obj (nerve Orbit).op) (simplicialRightCone cyclicTowerIndex)).hom ≫
      ((liftedOrdinaryRightConeIso ℕ).inv ⊗ₘ UL.map (nerveOpIso Orbit).inv) ≫
      (uliftProdIso (nerve (OrdinaryRightCone ℕ)) (nerve Orbitᵒᵖ)).inv ≫
      UL.map (nerveProdComparison (OrdinaryRightCone ℕ) Orbitᵒᵖ) ≫
      strictKanDiagramNerve (cyclicKanConeDiagram d) (cyclicKanConeDiagram_kanComplex d) =
    (liftedOrdinaryRightConeIso ℕ).inv ≫
      strictKanDiagramNerve (coconeExtendToRightCone (cyclicKanTowerCoconeAt d U)) _
  rw [hfun', strictKanDiagramNerve_restrict]
  have hExt := coconeExtendToRightCone_cyclicKanTowerCoconeAt d U
  congr 1
  exact strictKanDiagramNerve_congr hExt.symm _ _
where
  strictKanDiagramNerve_congr {D : Type 0} [SmallCategory D] {F G : D ⥤ SSet.{0}} (h : F = G)
      (hF : ∀ c, (F.obj c).KanComplex) (hG : ∀ c, (G.obj c).KanComplex) :
      strictKanDiagramNerve F hF = strictKanDiagramNerve G hG := by
    subst h; rfl

private theorem cyclicRawStage_comp_restrict_id (d U : Orbit) {n m : ℕ} (h : n ≤ m) :
    cyclicRawStep d h U = cyclicRawStep d h U ≫ cyclicRawRestrict d m (𝟙 U) := by
  rw [← cancel_mono ((cyclicFreeSpace d U).skeleton (m + 1)).ι]
  apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro s
  apply Codiscrete.equivFun.injective; funext j
  change Codiscrete.equivFun s.1 j = 𝟙 U ≫ Codiscrete.equivFun s.1 j
  exact (Category.id_comp _).symm

private theorem cyclicKanTowerAt_eq_rawComp (d U : Orbit) (hd : d.val ∣ U.val) :
    cyclicKanTowerAt d U = cyclicRawDiagram d U ⋙ kanReplacement := by
  have hobj (k : ℕ) : (cyclicKanTowerAt d U).obj k = kanReplacement.obj (cyclicRawStageObj d k U) := by
    change cyclicKanConeObj d (Join.left k, op U) = kanReplacement.obj (cyclicRawStageObj d k U)
    unfold cyclicKanConeObj
    exact ite_eq_left hd
  refine CategoryTheory.Functor.ext hobj (fun n m h ↦ ?_)
  change cyclicKanConeMap d
      (((OrdinaryRightCone.incl ℕ).map h, 𝟙 (op U)) :
        (Join.left n, op U) ⟶ (Join.left m, op U)) =
    eqToHom (hobj n) ≫ kanReplacement.map ((cyclicRawDiagram d U).map h) ≫ eqToHom (hobj m).symm
  unfold cyclicKanConeMap
  simp only [dite_eq_left hd, cyclicKanConeMapDvd]
  congr 1; congr 1; congr 1
  exact (cyclicRawStage_comp_restrict_id d U (leOfHom h)).symm

private theorem geometric_colimitDesc_cyclicKanTowerCoconeAt (d U : Orbit) :
    simplicialGeometricWeakEquivalences
      (colimit.desc (cyclicKanTowerAt d U) (cyclicKanTowerCoconeAt d U)) := by
  by_cases hd : d.val ∣ U.val
  · let eDiag : (cyclicRawDiagram d U ⋙ kanReplacement) ≅ cyclicKanTowerAt d U :=
      eqToIso (cyclicKanTowerAt_eq_rawComp d U hd).symm
    let η : cyclicRawDiagram d U ⟶ cyclicRawDiagram d U ⋙ kanReplacement :=
      Functor.whiskerLeft (cyclicRawDiagram d U) kanReplacementUnit
    have hη_colim : simplicialGeometricWeakEquivalences (colimMap η) :=
      simplicialGeometricWeakEquivalences_colimMap_of_isFiltered η fun n ↦
        simplicialGeometricWeakEquivalences_of_anodyneExtensions
          (anodyneExtensions_kanReplacementUnit _)
    have hLimOne : simplicialGeometricWeakEquivalences
        ((Functor.isTerminalConst _ Types.isTerminalPUnit).from (cyclicFreeSpace d U) :
          cyclicFreeSpace d U ⟶ onePointSpace.{0}.obj) :=
      geometric_cyclicFreeSpace_to_onePoint d U hd
    have : simplicialGeometricWeakEquivalences.{0}.IsMultiplicative := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]; infer_instance
    have : simplicialGeometricWeakEquivalences.{0}.HasTwoOutOfThreeProperty := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]; infer_instance
    have : IsIso (colimit.desc (cyclicRawDiagram d U) (cyclicRawLimitCocone d U)) :=
      isIso_colimitDesc_cyclicRaw d U
    have hRawToOne : simplicialGeometricWeakEquivalences
        ((Functor.isTerminalConst _ Types.isTerminalPUnit).from (colimit (cyclicRawDiagram d U)) :
          colimit (cyclicRawDiagram d U) ⟶ onePointSpace.{0}.obj) := by
      rw [show (Functor.isTerminalConst _ Types.isTerminalPUnit).from (colimit (cyclicRawDiagram d U)) =
          colimit.desc (cyclicRawDiagram d U) (cyclicRawLimitCocone d U) ≫
            (Functor.isTerminalConst _ Types.isTerminalPUnit).from (cyclicFreeSpace d U) from
        (Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _) hLimOne
    have hKanToOne : simplicialGeometricWeakEquivalences
        ((Functor.isTerminalConst _ Types.isTerminalPUnit).from
            (colimit (cyclicRawDiagram d U ⋙ kanReplacement)) :
          colimit (cyclicRawDiagram d U ⋙ kanReplacement) ⟶ onePointSpace.{0}.obj) := by
      apply simplicialGeometricWeakEquivalences.of_precomp (colimMap η) _ hη_colim
      rw [show colimMap η ≫
          (Functor.isTerminalConst _ Types.isTerminalPUnit).from
            (colimit (cyclicRawDiagram d U ⋙ kanReplacement)) =
          (Functor.isTerminalConst _ Types.isTerminalPUnit).from (colimit (cyclicRawDiagram d U)) from
        (Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _]
      exact hRawToOne
    let ePt : (cyclicKanTowerCoconeAt d U).pt ≅ onePointSpace.{0}.obj :=
      eqToIso (by
        change cyclicKanConeObj d (OrdinaryRightCone.apex ℕ, op U) = onePointSpace.{0}.obj
        unfold cyclicKanConeObj
        rw [ite_eq_left hd]; rfl)
    have hcomp : simplicialGeometricWeakEquivalences
        (colimit.desc (cyclicKanTowerAt d U) (cyclicKanTowerCoconeAt d U) ≫ ePt.hom) := by
      have heq : colimit.desc (cyclicKanTowerAt d U) (cyclicKanTowerCoconeAt d U) ≫ ePt.hom =
          colimMap eDiag.inv ≫
            (Functor.isTerminalConst _ Types.isTerminalPUnit).from
              (colimit (cyclicRawDiagram d U ⋙ kanReplacement)) :=
        (Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _
      rw [heq]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _) hKanToOne
    exact simplicialGeometricWeakEquivalences.of_postcomp _ ePt.hom
      (simplicialGeometricWeakEquivalences.of_isIso ePt.hom) hcomp
  · have hIso : IsIso (colimit.desc (cyclicKanTowerAt d U) (cyclicKanTowerCoconeAt d U)) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro k
      rw [isIso_iff_bijective]
      have hPtEmpty : IsEmpty ((cyclicKanTowerCoconeAt d U).pt.obj k) := by
        have hEq : (cyclicKanTowerCoconeAt d U).pt = presheaves.emptySpace.{0}.obj := by
          change cyclicKanConeObj d (OrdinaryRightCone.apex ℕ, op U) = presheaves.emptySpace.{0}.obj
          unfold cyclicKanConeObj; exact ite_eq_right hd
        rw [hEq]
        exact inferInstanceAs (IsEmpty PEmpty)
      have hColimEmpty : IsEmpty ((colimit (cyclicKanTowerAt d U)).obj k) := by
        refine ⟨fun x ↦ ?_⟩
        obtain ⟨n, xn, _⟩ := Types.jointly_surjective_of_isColimit
          (isColimitOfPreserves ((evaluation _ _).obj k)
            (colimit.isColimit (cyclicKanTowerAt d U))) x
        have hEq : (cyclicKanTowerAt d U).obj n = presheaves.emptySpace.{0}.obj := by
          change cyclicKanConeObj d (Join.left n, op U) = presheaves.emptySpace.{0}.obj
          unfold cyclicKanConeObj; exact ite_eq_right hd
        exact PEmpty.elim (cast (congrArg (fun X : SSet.{0} ↦ X.obj k) hEq) xn)
      exact ⟨fun x _ ↦ hColimEmpty.elim x, fun y ↦ hPtEmpty.elim y⟩
    exact simplicialGeometricWeakEquivalences.of_isIso _

/-- `cyclicTowerCocone d` is unconditionally a colimit cone in `presheaves (nerve Orbit)`. -/
theorem isColimitDiagram_cyclicTowerCocone (d : Orbit) :
    IsColimitDiagram (cyclicTowerCocone d) := by
  refine (isColimitDiagram_functorSpaces_iff (cyclicTowerCocone d)).2 fun v ↦ ?_
  let U : Orbit := nerveEquiv (opObjEquiv v.down)
  have hv : v = ULift.up (opObjEquiv.symm (nerveEquiv.symm U)) := by
    apply ULift.ext
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [hv, cyclicTowerCocone_evalAtVertex d U]
  exact isColimitDiagram_strictKanCoconeNerve_of_geometric (cyclicKanTowerCoconeAt d U) _ _
    (geometric_colimitDesc_cyclicKanTowerCoconeAt d U)

/-- A chosen sheafification left adjoint `L : presheaves (nerve Orbit) ⟶ cyclicOrbitSheaves`. -/
@[expose] def cyclicSheafification : presheaves (nerve Orbit) ⟶ cyclicOrbitSheaves :=
  (isGeometricPushforward_sheavesOnSite_ι cyclicOrbitInfinityTopology).choose

theorem isQuasicategoryLeftAdjoint_cyclicSheafification :
    IsQuasicategoryLeftAdjoint cyclicSheafification
      (SiteSheaves.sheavesOnSite cyclicOrbitInfinityTopology).ι :=
  (isGeometricPushforward_sheavesOnSite_ι cyclicOrbitInfinityTopology).choose_spec.1

private theorem liftedOrdinaryRightConeIso_hom_apex_nat :
    (liftedOrdinaryRightConeIso ℕ).hom.app (op ⦋0⦌)
        (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex ℕ))) =
      simplicialRightConeVertex cyclicTowerIndex := by
  let e := liftedOrdinaryRightConeIso ℕ
  rcases simplicialJoin_vertex_mem_range _ _
    (e.hom.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex ℕ)))) with
    ⟨x, hx⟩ | ⟨y, hy⟩
  · exfalso
    have h₁ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (liftedOrdinaryRightConeIso_base ℕ) (op ⦋0⦌)) x
    have h₂ := congrArg (e.inv.app (op ⦋0⦌)) (h₁.trans hx)
    have h₃ := (e.hom_inv_id_app_apply (op ⦋0⦌) _).symm.trans
      (h₂.trans (e.hom_inv_id_app_apply (op ⦋0⦌) _))
    have h₄ := congrArg (fun z : ULift.{1} (ComposableArrows (OrdinaryRightCone ℕ) 0) ↦
      z.down.obj 0) h₃
    cases h₄
  · rw [← hy]
    refine congrArg ((simplicialJoinInr _ _).app (op ⦋0⦌)) ?_
    exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

private theorem colimitConeApex_strictKanCoconeNerve_nat
    {F : ℕ ⥤ SSet.{0}} (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    colimitConeApex (strictKanCoconeNerve c hF hc) =
      spaces.ofKan (⟨c.pt, hc⟩ : KanCat.{0}) := by
  let e := liftedOrdinaryRightConeIso ℕ
  have hApex : e.inv.app (op ⦋0⦌) (simplicialRightConeVertex cyclicTowerIndex) =
      ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex ℕ)) := by
    rw [← liftedOrdinaryRightConeIso_hom_apex_nat]
    exact e.hom_inv_id_app_apply (op ⦋0⦌) _
  rw [colimitConeApex_eq_app_coneApex]
  unfold strictKanCoconeNerve
  simp only [NatTrans.comp_app, types_comp_apply]
  have hvc : FunctorFilteredColimits.coneApex cyclicTowerIndex =
      simplicialRightConeVertex cyclicTowerIndex :=
    congrArg ((simplicialJoinInr _ _).app (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  rw [hvc, hApex]
  exact strictKanDiagramNerve_vertex (coconeExtendToRightCone c)
    (coconeExtendToRightCone_kanComplex c hF hc) (OrdinaryRightCone.apex ℕ)

private theorem kanValue_cyclicApexPresheaf (d U : Orbit) :
    (presheaves.kanValue (cyclicApexPresheaf d) (nerveEquiv.symm U)).obj =
      (cyclicKanTowerCoconeAt d U).pt := by
  let u : (UL.obj (nerve Orbit).op) _⦋0⦌ :=
    ULift.up (opObjEquiv.symm (nerveEquiv.symm U))
  have hev : (presheaves.vertexEquiv _ (cyclicApexPresheaf d)).app (op ⦋0⦌) u =
      colimitConeApex (cyclicTowerCocone d ≫ evalAtVertex u spaces.{0}) := by
    have h1 : (presheaves.vertexEquiv _ (cyclicApexPresheaf d)).app (op ⦋0⦌) u =
        (evalAtVertex u spaces.{0}).app (op ⦋0⦌) (cyclicApexPresheaf d) := by
      have hu := (evalAtVertex_app_functionSpaceVertexEquiv
        (presheaves.vertexEquiv (nerve Orbit) (cyclicApexPresheaf d)) u).symm
      rw [show (SSet.functionSpaceVertexEquiv (UL.obj (nerve Orbit).op)
            spaces.{0} (presheaves.vertexEquiv (nerve Orbit) (cyclicApexPresheaf d))) =
          cyclicApexPresheaf d from Equiv.apply_symm_apply _ _] at hu
      exact hu
    rw [h1]
    change (evalAtVertex u spaces.{0}).app (op ⦋0⦌)
        (SSet.yonedaEquiv (simplicialJoinInr cyclicTowerIndex (Δ[0] : SSet.{1}) ≫
          cyclicTowerCocone d)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc]
    rfl
  change (spaces.vertexEquiv ((presheaves.vertexEquiv _ (cyclicApexPresheaf d)).app (op ⦋0⦌) u)).obj = _
  rw [hev, cyclicTowerCocone_evalAtVertex d U, colimitConeApex_strictKanCoconeNerve_nat]
  exact congrArg (fun K : KanCat.{0} ↦ K.obj) (spaces.vertexEquiv_ofKan _)

private theorem kanValue_cyclicStagePresheaf (d U : Orbit) (n : ℕ) :
    (presheaves.kanValue (cyclicStagePresheaf d n) (nerveEquiv.symm U)).obj =
      (cyclicKanTowerAt d U).obj n := by
  let u : (UL.obj (nerve Orbit).op) _⦋0⦌ :=
    ULift.up (opObjEquiv.symm (nerveEquiv.symm U))
  have h1 : (presheaves.vertexEquiv _ (cyclicStagePresheaf d n)).app (op ⦋0⦌) u =
      (evalAtVertex u spaces.{0}).app (op ⦋0⦌) (cyclicStagePresheaf d n) := by
    have hu := (evalAtVertex_app_functionSpaceVertexEquiv
      (presheaves.vertexEquiv (nerve Orbit) (cyclicStagePresheaf d n)) u).symm
    rw [show (SSet.functionSpaceVertexEquiv (UL.obj (nerve Orbit).op)
          spaces.{0} (presheaves.vertexEquiv (nerve Orbit) (cyclicStagePresheaf d n))) =
        cyclicStagePresheaf d n from Equiv.apply_symm_apply _ _] at hu
    exact hu
  let hF : ∀ m : ℕ, ((cyclicKanTowerAt d U).obj m).KanComplex :=
    fun m ↦ cyclicKanConeDiagram_kanComplex d
      ((cyclicConeAt U).obj ((OrdinaryRightCone.incl ℕ).obj m))
  let hc : (cyclicKanTowerCoconeAt d U).pt.KanComplex :=
    cyclicKanConeDiagram_kanComplex d (OrdinaryRightCone.apex ℕ, op U)
  have hev : (evalAtVertex u spaces.{0}).app (op ⦋0⦌) (cyclicStagePresheaf d n) =
      (strictKanCoconeNerve (cyclicKanTowerCoconeAt d U) hF hc).app (op ⦋0⦌)
        ((simplicialRightConeDiagram.app cyclicTowerIndex).app (op ⦋0⦌)
          (ULift.up (nerveEquiv.symm n))) := by
    rw [← cyclicTowerCocone_evalAtVertex d U]
    rfl
  change (spaces.vertexEquiv ((presheaves.vertexEquiv _ (cyclicStagePresheaf d n)).app (op ⦋0⦌) u)).obj = _
  rw [h1, hev]
  have hbase := ConcreteCategory.congr_hom
    (NatTrans.congr_app (strictKanCoconeNerve_base (cyclicKanTowerCoconeAt d U) hF hc) (op ⦋0⦌))
    (ULift.up (nerveEquiv.symm n) : cyclicTowerIndex _⦋0⦌)
  change (spaces.vertexEquiv (((simplicialRightConeDiagram.app cyclicTowerIndex ≫
      strictKanCoconeNerve (cyclicKanTowerCoconeAt d U) hF hc).app (op ⦋0⦌))
      (ULift.up (nerveEquiv.symm n) : cyclicTowerIndex _⦋0⦌))).obj = _
  have hpt :
      (strictKanDiagramNerve (cyclicKanTowerAt d U) hF).app (op ⦋0⦌)
          (ULift.up (nerveEquiv.symm n) : cyclicTowerIndex _⦋0⦌) =
        spaces.ofKan (⟨(cyclicKanTowerAt d U).obj n, hF n⟩ : KanCat.{0}) :=
    strictKanDiagramNerve_vertex (cyclicKanTowerAt d U) hF n
  exact (congrArg (fun x ↦ (spaces.vertexEquiv x).obj) (hbase.trans hpt)).trans
    (congrArg (fun K : KanCat.{0} ↦ K.obj) (spaces.vertexEquiv_ofKan _))

/-- Whenever `¬ d.val ∣ U.val`, the `n`-th finite-join presheaf stage `cyclicStagePresheaf d n`
has empty sections at `U`. -/
theorem isEmpty_kanValue_cyclicStagePresheaf (d U : Orbit) (hd : ¬ d.val ∣ U.val) (n : ℕ) :
    IsEmpty ((presheaves.kanValue (cyclicStagePresheaf d n) (ComposableArrows.mk₀ U)).obj _⦋0⦌) := by
  have hEq : (presheaves.kanValue (cyclicStagePresheaf d n) (ComposableArrows.mk₀ U)).obj =
      presheaves.emptySpace.{0}.obj := by
    change (presheaves.kanValue (cyclicStagePresheaf d n) (nerveEquiv.symm U)).obj = _
    rw [kanValue_cyclicStagePresheaf d U n]
    change cyclicKanConeObj d (Join.left n, op U) = presheaves.emptySpace.{0}.obj
    unfold cyclicKanConeObj; exact ite_eq_right hd
  rw [hEq]
  exact inferInstanceAs (IsEmpty PEmpty)

/-- The principal divisibility `∞`-sieve on `nerve Orbit` generated by `U_d ⟶ U_1`. -/
private def cyclicDvdSieve (d : Orbit) : InfinitySieve (nerve Orbit) where
  obj c := d.val ∣ (nerveEquiv (HomotopyCategory.objEquiv c)).val
  closed := (InfinitySieve.closed_iff_edges _).2 fun f hf ↦ by
    let e : (nerve Orbit).Edge (edgeVertex f 0) (edgeVertex f 1) := edgeOfMap f
    have h0 : e.edge.obj 0 = nerveEquiv (edgeVertex f 0) := congrArg nerveEquiv e.src_eq
    have h1 : e.edge.obj 1 = nerveEquiv (edgeVertex f 1) := congrArg nerveEquiv e.tgt_eq
    let φ : e.edge.obj 0 ⟶ e.edge.obj 1 := e.edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    have hdiv : (e.edge.obj 1).val ∣ (e.edge.obj 0).val := φ.divides
    rw [h0, h1] at hdiv
    exact dvd_trans hf hdiv

private abbrev terminalOrbitVertex : (nerve Orbit) _⦋0⦌ :=
  ComposableArrows.mk₀ terminalOrbit

private def cyclicDvdHomotopySieve (d : Orbit) :
    Sieve (HomotopyCategory.mk terminalOrbitVertex) where
  arrows x _ := d.val ∣ (nerveEquiv (HomotopyCategory.objEquiv x)).val
  downward_closed {x y} {f} hf g := by
    obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom g
    have h0 : e.edge.obj 0 = nerveEquiv (HomotopyCategory.objEquiv y) := congrArg nerveEquiv e.src_eq
    have h1 : e.edge.obj 1 = nerveEquiv (HomotopyCategory.objEquiv x) := congrArg nerveEquiv e.tgt_eq
    let φ : e.edge.obj 0 ⟶ e.edge.obj 1 := e.edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    have hdiv : (e.edge.obj 1).val ∣ (e.edge.obj 0).val := φ.divides
    rw [h0, h1] at hdiv
    exact dvd_trans hf hdiv

private def cyclicDvdTerminalSieve (d : Orbit) : ObjectSieve terminalOrbitVertex :=
  sieveEquivObjectSieve terminalOrbitVertex (cyclicDvdHomotopySieve d)

private theorem cyclicDvdTerminalSieve_obj (d : Orbit)
    (v : (simplicialOvercategory (SSet.const terminalOrbitVertex : Δ[0] ⟶ nerve Orbit)) _⦋0⦌) :
    (cyclicDvdTerminalSieve d).obj (HomotopyCategory.mk v) ↔
      d.val ∣ (nerveEquiv (edgeVertex (overVertexEdge terminalOrbitVertex v) 0)).val := by
  rw [cyclicDvdTerminalSieve, sieveEquivObjectSieve_apply_obj, overHomotopyFunctor_obj_mk]
  change d.val ∣ (nerveEquiv ((simplicialOvercategoryProjection _).app (op ⦋0⦌) v)).val ↔ _
  have hsrc : (simplicialOvercategoryProjection
      (SSet.const terminalOrbitVertex : Δ[0] ⟶ nerve Orbit)).app (op ⦋0⦌) v =
      edgeVertex (overVertexEdge terminalOrbitVertex v) 0 := by
    rw [← edge_δ_one, ← (overVertexEdgeStruct terminalOrbitVertex v).src_eq]; rfl
  rw [hsrc]

private theorem cyclicDvdTerminalSieve_mem_infinityTopology (d : Orbit) :
    cyclicDvdTerminalSieve d ∈ cyclicOrbitInfinityTopology.sieves terminalOrbitVertex := by
  let E : (nerve Orbit).HomotopyCategory ≌ Orbit :=
    Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of Orbit)))
  have hEc₀ : E.functor.obj (HomotopyCategory.mk terminalOrbitVertex) = terminalOrbit :=
    SiteSheaves.counit_obj_mk₀ terminalOrbit
  change (sieveEquivObjectSieve terminalOrbitVertex).symm (cyclicDvdTerminalSieve d) ∈
    (grothendieckTopologyEquivOfEquivalence E).symm cyclicOrbitTopology
      (HomotopyCategory.mk terminalOrbitVertex)
  unfold cyclicDvdTerminalSieve
  rw [OrderIso.symm_apply_apply]
  let q : d ⟶ E.functor.obj (HomotopyCategory.mk terminalOrbitVertex) :=
    isTerminal_terminalOrbit.from d ≫ eqToHom hEc₀.symm
  refine ⟨d, q, ?_⟩
  change d.val ∣ (nerveEquiv (HomotopyCategory.objEquiv (E.inverse.obj d))).val
  let X : (nerve Orbit) _⦋0⦌ := HomotopyCategory.objEquiv (E.inverse.obj d)
  have hXeq : X = ComposableArrows.mk₀ (nerveEquiv X) := (Equiv.symm_apply_apply nerveEquiv X).symm
  have hXmk : E.inverse.obj d = HomotopyCategory.mk (ComposableArrows.mk₀ (nerveEquiv X)) := by
    rw [← hXeq]
    exact (HomotopyCategory.objEquiv.symm_apply_apply _).symm
  have hEX : E.functor.obj (E.inverse.obj d) = nerveEquiv X := by
    rw [hXmk]; exact SiteSheaves.counit_obj_mk₀ (nerveEquiv X)
  let isoX : nerveEquiv X ≅ d := eqToIso hEX.symm ≪≫ E.counitIso.app d
  exact isoX.hom.divides

private theorem nonempty_iso_cyclicSheafification_val (S : cyclicOrbitSheaves _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (cyclicSheafification.app (op ⦋0⦌) S.val) ≅
      HomotopyCategory.mk S) := by
  obtain ⟨adj⟩ :=
    IsQuasicategoryLeftAdjoint.nonempty_adjunction isQuasicategoryLeftAdjoint_cyclicSheafification
  have : (mapHomotopyCategory (SiteSheaves.sheavesOnSite cyclicOrbitInfinityTopology).ι).Full :=
    (isFullyFaithful_fullSubcategory_ι _).ordinary.some.full
  have : (mapHomotopyCategory (SiteSheaves.sheavesOnSite cyclicOrbitInfinityTopology).ι).Faithful :=
    (isFullyFaithful_fullSubcategory_ι _).ordinary.some.faithful
  have : IsIso adj.counit := adj.counit_isIso_of_R_fully_faithful
  exact ⟨asIso (adj.counit.app (HomotopyCategory.mk S))⟩

private theorem isFinal_cyclicSheafification_of_isFinal {x : (presheaves (nerve Orbit)) _⦋0⦌}
    (hx : IsFinal (presheaves (nerve Orbit)) x) :
    IsFinal cyclicOrbitSheaves (cyclicSheafification.app (op ⦋0⦌) x) := by
  obtain ⟨h1⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hx).isTerminal_homotopyCategory
  obtain ⟨h2⟩ :=
    ((SimplicialMap.isHFinal_iff_isFinal _).2 (isFinal_terminalPresheaf Orbit)).isTerminal_homotopyCategory
  have hIsoLX : HomotopyCategory.mk (cyclicSheafification.app (op ⦋0⦌) x) ≅
      HomotopyCategory.mk (cyclicSheafification.app (op ⦋0⦌) (terminalPresheaf Orbit)) :=
    (mapHomotopyCategory cyclicSheafification).mapIso (h1.uniqueUpToIso h2)
  obtain ⟨hIsoT⟩ := nonempty_iso_cyclicSheafification_val (terminalSheaf cyclicOrbitTopology)
  exact isFinal_of_nonempty_iso (isFinal_terminalSheaf cyclicOrbitTopology) ⟨(hIsoLX ≪≫ hIsoT).symm⟩

private theorem isTruncatedObject_cyclicApexPresheaf (d : Orbit) :
    IsTruncatedObject (-1) (cyclicApexPresheaf d) := by
  apply presheaves.isTruncatedObject_of_subterminalValues
  intro c
  let U : Orbit := nerveEquiv c
  have hc : c = nerveEquiv.symm U := (Equiv.symm_apply_apply nerveEquiv c).symm
  rw [hc, kanValue_cyclicApexPresheaf d U]
  by_cases hd : d.val ∣ U.val
  · have hpt : (cyclicKanTowerCoconeAt d U).pt = onePointSpace.{0}.obj := by
      change cyclicKanConeObj d (OrdinaryRightCone.apex ℕ, op U) = onePointSpace.{0}.obj
      unfold cyclicKanConeObj; rw [ite_eq_left hd]; rfl
    rw [hpt]
    exact (isTruncatedObject_spaces_iff (-1) _).1
      (((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_onePointSpace.{0}).mono (by decide))
  · have hpt : (cyclicKanTowerCoconeAt d U).pt = presheaves.emptySpace.{0}.obj := by
      change cyclicKanConeObj d (OrdinaryRightCone.apex ℕ, op U) = presheaves.emptySpace.{0}.obj
      unfold cyclicKanConeObj; exact ite_eq_right hd
    rw [hpt]
    let : IsEmpty (presheaves.emptySpace.{0}.obj _⦋0⦌) := inferInstanceAs (IsEmpty PEmpty)
    exact isHomotopyTruncated_of_isEmpty (by decide)

private theorem supportSieve_cyclicApexPresheaf (d : Orbit) :
    presheaves.supportSieve (cyclicApexPresheaf d) = cyclicDvdSieve d := by
  apply InfinitySieve.ext; intro c
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective c
  let U : Orbit := nerveEquiv x
  have hx : x = nerveEquiv.symm U := (Equiv.symm_apply_apply nerveEquiv x).symm
  rw [hx]
  change Nonempty ((presheaves.kanValue (cyclicApexPresheaf d) (nerveEquiv.symm U)).obj _⦋0⦌) ↔
    d.val ∣ (nerveEquiv (nerveEquiv.symm U)).val
  rw [Equiv.apply_symm_apply, kanValue_cyclicApexPresheaf d U]
  by_cases hd : d.val ∣ U.val
  · have hpt : (cyclicKanTowerCoconeAt d U).pt = onePointSpace.{0}.obj := by
      change cyclicKanConeObj d (OrdinaryRightCone.apex ℕ, op U) = onePointSpace.{0}.obj
      unfold cyclicKanConeObj; rw [ite_eq_left hd]; rfl
    rw [hpt]
    exact ⟨fun _ ↦ hd, fun _ ↦ ⟨PUnit.unit⟩⟩
  · have hpt : (cyclicKanTowerCoconeAt d U).pt = presheaves.emptySpace.{0}.obj := by
      change cyclicKanConeObj d (OrdinaryRightCone.apex ℕ, op U) = presheaves.emptySpace.{0}.obj
      unfold cyclicKanConeObj; exact ite_eq_right hd
    rw [hpt]
    exact ⟨fun ⟨e⟩ ↦ PEmpty.elim e, fun h ↦ (hd h).elim⟩

private theorem isMonomorphism_iff_of_edge_eq_local {X : SSet.{1}} [X.Quasicategory]
    {a b a' b' : X _⦋0⦌} (f : X.Edge a b) (g : X.Edge a' b') (h : f.edge = g.edge) :
    IsMonomorphism f ↔ IsMonomorphism g := by
  obtain rfl : a = a' := by rw [← f.src_eq, h, g.src_eq]
  obtain rfl : b = b' := by rw [← f.tgt_eq, h, g.tgt_eq]
  rw [Edge.ext h]

private theorem isIso_homMk_cyclicDvd_mono (d : Orbit) :
    IsIso (HomotopyCategory.homMk
      (edgeOfMap (monoOfSieve (cyclicDvdTerminalSieve d) ≫ cyclicSheafification))) := by
  let w : (Δ[1] : SSet.{1}) ⟶ presheaves (nerve Orbit) :=
    monoOfSieve (cyclicDvdTerminalSieve d)
  have hmW : IsMonomorphism (edgeOfMap w) :=
    (isMonomorphism_iff_of_edge_eq_local (Edge.mk' (SSet.yonedaEquiv w)) (edgeOfMap w) rfl).1
      (isMonomorphism_monoOfSieve (cyclicDvdTerminalSieve d))
  let S₁ := HigherToposTheory.siteSheaves cyclicOrbitInfinityTopology
  have hEqSite : S₁ = SiteSheaves.sheavesOnSite cyclicOrbitInfinityTopology :=
    siteSheaves_eq_sheavesOnSite cyclicOrbitInfinityTopology
  let L' : presheaves (nerve Orbit) ⟶ (S₁ : SSet.{1}) :=
    cyclicSheafification ≫
      eqToHom (congrArg (fun S : (presheaves (nerve Orbit)).Subcomplex ↦ (S : SSet.{1}))
        hEqSite.symm)
  have hL' : IsQuasicategoryLeftAdjoint L' S₁.ι := by
    have : ∀ (A B : (presheaves (nerve Orbit)).Subcomplex) (h : A = B)
        (L : presheaves (nerve Orbit) ⟶ (B : SSet.{1})) (hL : IsQuasicategoryLeftAdjoint L B.ι),
        IsQuasicategoryLeftAdjoint
          (L ≫ eqToHom (congrArg (fun S : (presheaves (nerve Orbit)).Subcomplex ↦ (S : SSet.{1}))
            h.symm)) A.ι := by
      rintro A _ rfl L hL; simpa using hL
    exact this _ _ hEqSite cyclicSheafification isQuasicategoryLeftAdjoint_cyclicSheafification
  have hmem : w ∈ invertedArrows L' :=
    (mem_invertedArrows_iff_mem_sieves cyclicOrbitInfinityTopology hL' hmW
      (correspondsToSieve_monoOfSieve (cyclicDvdTerminalSieve d))).2
      (cyclicDvdTerminalSieve_mem_infinityTopology d)
  have hEqW : ∀ (A B : (presheaves (nerve Orbit)).Subcomplex) (h : A = B)
      (L : presheaves (nerve Orbit) ⟶ (B : SSet.{1})),
      w ∈ invertedArrows
          (L ≫ eqToHom (congrArg (fun S : (presheaves (nerve Orbit)).Subcomplex ↦ (S : SSet.{1}))
            h.symm)) →
        w ∈ invertedArrows L := by
    rintro A _ rfl L h; simpa using h
  exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (w ≫ cyclicSheafification)))
    (edgeOfMap (w ≫ cyclicSheafification)) rfl
    ((isIso_homMk_iff_nonempty_invStruct _).2 (hEqW _ _ hEqSite cyclicSheafification hmem))

private theorem nonempty_iso_cyclicApex_cyclicDvd_src (d : Orbit) :
    Nonempty (HomotopyCategory.mk (cyclicApexPresheaf d) ≅
      HomotopyCategory.mk (edgeVertex (monoOfSieve (cyclicDvdTerminalSieve d)) 0)) := by
  let c₀ : (nerve Orbit) _⦋0⦌ := terminalOrbitVertex
  let w : (Δ[1] : SSet.{1}) ⟶ presheaves (nerve Orbit) :=
    monoOfSieve (cyclicDvdTerminalSieve d)
  have hmW : IsMonomorphism (edgeOfMap w) :=
    (isMonomorphism_iff_of_edge_eq_local (Edge.mk' (SSet.yonedaEquiv w)) (edgeOfMap w) rfl).1
      (isMonomorphism_monoOfSieve (cyclicDvdTerminalSieve d))
  have hcorr := correspondsToSieve_monoOfSieve (cyclicDvdTerminalSieve d)
  have hyFinal : IsFinal (presheaves (nerve Orbit)) (printedYonedaVertex c₀) :=
    isFinal_printedYonedaVertex
      ((isFinal_nerve_iff_nonempty_isTerminal terminalOrbit).2 ⟨isTerminal_terminalOrbit⟩)
  have hSubW : IsTruncatedObject (-1) (edgeVertex w 0) := by
    have hyT : IsTruncatedObject (-1) (edgeVertex w 1) := by
      rw [hcorr.1]
      exact ((isTruncatedObject_neg_two_iff_isFinal _).2 hyFinal).mono (by decide)
    exact (isTruncatedObject_source_iff_isTruncatedMorphism hyT (edgeOfMap w)).2 hmW
  have hSuppW : presheaves.supportSieve (edgeVertex w 0) = cyclicDvdSieve d := by
    apply InfinitySieve.ext; intro c
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective c
    change Nonempty ((presheaves.kanValue (edgeVertex w 0) x).obj _⦋0⦌) ↔
      d.val ∣ (nerveEquiv x).val
    constructor
    · intro hx
      obtain ⟨v, hv0, hvR⟩ := hcorr.exists_of_nonempty_kanValue x hx
      rw [cyclicDvdTerminalSieve_obj] at hvR
      rwa [← hv0]
    · intro hdvd
      let U : Orbit := nerveEquiv x
      have hx : x = nerveEquiv.symm U := (Equiv.symm_apply_apply nerveEquiv x).symm
      let φ : U ⟶ terminalOrbit := isTerminal_terminalOrbit.from U
      let fEdge : (Δ[1] : SSet.{0}) ⟶ nerve Orbit :=
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁ φ)
      have hf1 : edgeVertex fEdge 1 = c₀ := rfl
      have hf0 : edgeVertex fEdge 0 = x := hx.symm
      obtain ⟨v, hv⟩ := exists_overVertexEdge_eq_orbit c₀ fEdge hf1
      have hvR : (cyclicDvdTerminalSieve d).obj (HomotopyCategory.mk v) := by
        rw [cyclicDvdTerminalSieve_obj, hv, hf0]
        exact hdvd
      have hne := hcorr.nonempty_kanValue hvR
      rwa [hv, hf0] at hne
  have hq :
      presheaves.subterminalPresheafClass (cyclicApexPresheaf d)
        (isTruncatedObject_cyclicApexPresheaf d) =
      presheaves.subterminalPresheafClass (edgeVertex w 0) hSubW := by
    apply (presheaves.subterminalPresheafClassesEquivSieve (nerve Orbit)).injective
    rw [presheaves.subterminalPresheafClassesEquivSieve_apply,
      presheaves.subterminalPresheafClassesEquivSieve_apply,
      supportSieve_cyclicApexPresheaf d, hSuppW]
  exact Quotient.exact hq
where
  exists_overVertexEdge_eq_orbit (c : (nerve Orbit) _⦋0⦌)
      (f : (Δ[1] : SSet.{0}) ⟶ nerve Orbit) (hf : edgeVertex f 1 = c) :
      ∃ v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{0}) ⟶ nerve Orbit)) _⦋0⦌,
        overVertexEdge c v = f := by
    refine ⟨(simplicialOvercategoryVertexEquiv (SSet.const c)).symm
      ⟨(simplicialJoinStdIso 0 0).hom ≫ f, ?_⟩, ?_⟩
    · have h : simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
          stdSimplex.δ (0 : Fin 2) := by
        rw [simplicialJoinStdIso_inr 0 0]
        change _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
        congr 1; ext j; fin_cases j; rfl
      rw [← Category.assoc, h, edgeVertex_δ_zero, hf]
    · rw [overVertexEdge, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]

/-- **Unconditional finality of the sheafified join colimit before hypercompletion**: for every
target orbit `d : Orbit`, the sheafification of `cyclicApexPresheaf d` (which is the sequential
colimit of the sheafified finite-join tower `cyclicTowerCocone d ≫ cyclicSheafification`) is final
in the uncompleted `∞`-topos `cyclicOrbitSheaves` (`@Yonoha` `#4081#issuecomment-8024597338` §3). -/
theorem isFinal_cyclicSheafification_apex (d : Orbit) :
    IsFinal cyclicOrbitSheaves (cyclicSheafification.app (op ⦋0⦌) (cyclicApexPresheaf d)) := by
  let c₀ : (nerve Orbit) _⦋0⦌ := terminalOrbitVertex
  let w : (Δ[1] : SSet.{1}) ⟶ presheaves (nerve Orbit) :=
    monoOfSieve (cyclicDvdTerminalSieve d)
  have hcorr := correspondsToSieve_monoOfSieve (cyclicDvdTerminalSieve d)
  have hyFinal : IsFinal (presheaves (nerve Orbit)) (printedYonedaVertex c₀) :=
    isFinal_printedYonedaVertex
      ((isFinal_nerve_iff_nonempty_isTerminal terminalOrbit).2 ⟨isTerminal_terminalOrbit⟩)
  have : IsIso (HomotopyCategory.homMk (edgeOfMap (w ≫ cyclicSheafification))) :=
    isIso_homMk_cyclicDvd_mono d
  obtain ⟨eSrc⟩ := nonempty_iso_cyclicApex_cyclicDvd_src d
  have hTgtEq : edgeVertex (w ≫ cyclicSheafification) 1 =
      cyclicSheafification.app (op ⦋0⦌) (printedYonedaVertex c₀) := by
    rw [← hcorr.1]; rfl
  have hSrcEq : edgeVertex (w ≫ cyclicSheafification) 0 =
      cyclicSheafification.app (op ⦋0⦌) (edgeVertex w 0) := rfl
  have hIsoChain :
      HomotopyCategory.mk (cyclicSheafification.app (op ⦋0⦌) (cyclicApexPresheaf d)) ≅
        HomotopyCategory.mk (cyclicSheafification.app (op ⦋0⦌) (printedYonedaVertex c₀)) :=
    (mapHomotopyCategory cyclicSheafification).mapIso eSrc ≪≫
      eqToIso (congrArg HomotopyCategory.mk hSrcEq.symm) ≪≫
      asIso (HomotopyCategory.homMk (edgeOfMap (w ≫ cyclicSheafification))) ≪≫
      eqToIso (congrArg HomotopyCategory.mk hTgtEq)
  exact isFinal_of_nonempty_iso (isFinal_cyclicSheafification_of_isFinal hyFinal) ⟨hIsoChain.symm⟩

/-- **Explicit stage-sheafhood hypothesis on `Orbit`** (motivated by Miller's Theorem A
homotopy-fixed-point descent in `@Yonoha` `#4081#issuecomment-8024597338` §2): takes as a
hypothesis that for every `2`-power quotient `d = 2^(e + 1)` and every finite-join stage `n : ℕ`,
the Kan-replaced finite-join presheaf `cyclicStagePresheaf (twoPowOrbit (e + 1)) n` is a sheaf
for `cyclicOrbitInfinityTopology`. -/
@[expose] def CyclicOrbitMillerDescent : Prop :=
  ∀ (e n : ℕ),
    GrothendieckSiteSheaves.IsSheaf cyclicOrbitInfinityTopology
      (cyclicStagePresheaf (twoPowOrbit (e + 1)) n)

/-- Under `CyclicOrbitMillerDescent`, every orbit `m : Orbit` admits a
`ChartDetectorObstruction` in `cyclicOrbitSheaves`. -/
theorem chartDetectorObstruction_cyclicOrbit (hMiller : CyclicOrbitMillerDescent) (m : Orbit) :
    ChartDetectorObstruction cyclicOrbitTopology m := by
  let e : ℕ := m.val.factorization 2
  let d : Orbit := twoPowOrbit (e + 1)
  have hNotDvd : ¬ d.val ∣ m.val := not_dvd_twoPow_succ m
  have hTowerFilt0 : IsKappaFiltered cyclicTowerIndex Cardinal.aleph0.{0} :=
    (isKappaFiltered_lift_iff.{1, 0, 1} _ _).1
      (Cardinal.lift_aleph0.{1, 0}.symm ▸ isFiltered_cyclicTowerIndex)
  let c : simplicialRightCone cyclicTowerIndex ⟶ cyclicOrbitSheaves :=
    cyclicTowerCocone d ≫ cyclicSheafification
  have hc : IsColimitDiagram c :=
    isQuasicategoryLeftAdjoint_cyclicSheafification.isColimitDiagram_comp (cyclicTowerCocone d)
      (isColimitDiagram_cyclicTowerCocone d)
  have hApexEq : colimitConeApex c = cyclicSheafification.app (op ⦋0⦌) (cyclicApexPresheaf d) := by
    change SSet.yonedaEquiv
      (simplicialJoinInr cyclicTowerIndex (Δ[0] : SSet.{1}) ≫
        (cyclicTowerCocone d ≫ cyclicSheafification)) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  have hApexFinal : IsFinal cyclicOrbitSheaves (colimitConeApex c) :=
    hApexEq ▸ isFinal_cyclicSheafification_apex d
  refine ⟨⟨cyclicTowerIndex, inferInstance, hTowerFilt0, c, hc, hApexFinal, fun k ↦ ?_⟩⟩
  let n : ℕ := nerveEquiv k.down
  have hk : k = ULift.up (nerveEquiv.symm n) := ULift.ext (Equiv.symm_apply_apply nerveEquiv _).symm
  let B : cyclicOrbitSheaves _⦋0⦌ :=
    ⟨cyclicStagePresheaf d n,
      (GrothendieckSiteSheaves.mem_sheavesOnSite_iff_isSheaf cyclicOrbitInfinityTopology _).2
        (hMiller e n)⟩
  obtain ⟨eIso⟩ := nonempty_iso_cyclicSheafification_val B
  obtain ⟨edge, -⟩ := exists_edge_of_homotopyCategory_hom eIso.hom
  refine ⟨B, ?_, isEmpty_kanValue_cyclicStagePresheaf d m hNotDvd n⟩
  have hStageEq :
      c.app (op ⦋0⦌) ((simplicialRightConeDiagram.app cyclicTowerIndex).app (op ⦋0⦌) k) =
        cyclicSheafification.app (op ⦋0⦌) B.val := by
    rw [hk]; rfl
  exact ⟨hStageEq ▸ edge⟩

/-- **HTT Remark 6.5.4.6 (partial — cyclic orbit site compact-object obstruction)**:
under the stage-sheafhood hypothesis `CyclicOrbitMillerDescent`, every compact object of
`cyclicOrbitSheaves` is initial. (The comparison between `cyclicOrbitSheaves` and the étale
`∞`-topos of `Spec(𝔽_q)` remains open.) -/
theorem isInitial_of_isCompactObject_cyclicOrbitSheaves (hMiller : CyclicOrbitMillerDescent)
    {P : cyclicOrbitSheaves _⦋0⦌} (hP : IsCompactObject.{1, 0} P) :
    IsInitial cyclicOrbitSheaves P :=
  isInitial_of_isCompactObject_of_chartObstruction cyclicOrbitTopology
    bot_not_mem_cyclicOrbitTopology (chartDetectorObstruction_cyclicOrbit hMiller) hP

/-- **HTT Remark 6.5.4.6 (partial — cyclic orbit site compactness iff initial)**:
under the stage-sheafhood hypothesis `CyclicOrbitMillerDescent`, an object of `cyclicOrbitSheaves`
is compact iff it is initial. -/
theorem isCompactObject_iff_isInitial_cyclicOrbitSheaves (hMiller : CyclicOrbitMillerDescent)
    {P : cyclicOrbitSheaves _⦋0⦌} :
    IsCompactObject.{1, 0} P ↔ IsInitial cyclicOrbitSheaves P :=
  isCompactObject_iff_isInitial_of_chartObstruction cyclicOrbitTopology
    bot_not_mem_cyclicOrbitTopology (chartDetectorObstruction_cyclicOrbit hMiller)

/-- **HTT Remark 6.5.4.6 (partial — cyclic orbit site non-compactness of final objects)**:
under the stage-sheafhood hypothesis `CyclicOrbitMillerDescent`, no final object of
`cyclicOrbitSheaves` is compact. -/
theorem not_isCompactObject_of_isFinal_cyclicOrbitSheaves (hMiller : CyclicOrbitMillerDescent)
    {t : cyclicOrbitSheaves _⦋0⦌} (ht : IsFinal cyclicOrbitSheaves t) :
    ¬ IsCompactObject.{1, 0} t :=
  have : Nonempty Orbit := ⟨terminalOrbit⟩
  not_isCompactObject_of_isFinal_of_chartObstruction cyclicOrbitTopology
    bot_not_mem_cyclicOrbitTopology (chartDetectorObstruction_cyclicOrbit hMiller) ht

/-- **HTT Remark 6.5.4.6 (partial — cyclic orbit site failure of compact generation)**:
under the stage-sheafhood hypothesis `CyclicOrbitMillerDescent`, the uncompleted `∞`-topos
`cyclicOrbitSheaves` on `(Orbit, cyclicOrbitTopology)` is not compactly generated. (The
comparison between `cyclicOrbitSheaves` and the étale `∞`-topos of `Spec(𝔽_q)` remains open.) -/
theorem not_isCompactlyGeneratedQuasicategory_cyclicOrbitSheaves
    (hMiller : CyclicOrbitMillerDescent) :
    ¬ IsCompactlyGeneratedQuasicategory.{0, 1} cyclicOrbitSheaves :=
  have : Nonempty Orbit := ⟨terminalOrbit⟩
  not_isCompactlyGeneratedQuasicategory_of_chartObstruction cyclicOrbitTopology
    bot_not_mem_cyclicOrbitTopology (chartDetectorObstruction_cyclicOrbit hMiller)

end CyclicOrbitSite

/-! ### Section 3: Partial-labeling join poset, complex-point `𝔸¹_ℂ` Kummer `ℓ`-th root calculations, and bundled abstract criterion (`@u9lyfish`) -/

section PartialLabelingAndKummer

/-- Nonempty partial labelings of `Fin (n + 1)` by a type `T` (`@u9lyfish`
`#4081#issuecomment-8128089877`), modeling the `(n + 1)`-fold join `T^{*(n+1)}`. -/
@[expose] def PartialLabeling (T : Type u) (n : ℕ) : Type u :=
  { f : Fin (n + 1) → Option T // ∃ i : Fin (n + 1), (f i).isSome }

/-- Partial order on `PartialLabeling T n`: `f ≤ g` iff every slot labeled in `f` carries the same
label in `g` (dual to discarding labels). -/
instance instPartialOrderPartialLabeling (T : Type u) (n : ℕ) :
    PartialOrder (PartialLabeling T n) where
  le f g := ∀ (i : Fin (n + 1)) (t : T), f.1 i = some t → g.1 i = some t
  le_refl _ _ _ h := h
  le_trans _ _ _ hfg hgh i t hi := hgh i t (hfg i t hi)
  le_antisymm f g hfg hgf := by
    apply Subtype.ext
    funext i
    cases hfi : f.1 i with
    | none =>
      cases hgi : g.1 i with
      | none => rfl
      | some t =>
        have h := hgf i t hgi
        rw [hfi] at h
        cases h
    | some t =>
      exact (hfg i t hfi).symm

/-- Functorial action of `φ : S → T` on partial labelings. -/
@[expose] def partialLabelingMap {S T : Type u} (φ : S → T) (n : ℕ) :
    PartialLabeling S n ⥤ PartialLabeling T n where
  obj f := ⟨fun i ↦ (f.1 i).map φ, by
    obtain ⟨i, hi⟩ := f.2
    exact ⟨i, by cases h : f.1 i <;> simp [h] at hi ⊢⟩⟩
  map {f g} h := homOfLE fun i t ht ↦ by
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 ht
    exact Option.map_eq_some_iff.2 ⟨s, h.le i s hs, rfl⟩

/-- The simplicial nerve `partialLabelingNerve T n := N(PartialLabeling T n)` of the `(n + 1)`-fold
partial-labeling join poset. -/
abbrev partialLabelingNerve (T : Type u) (n : ℕ) : SSet.{u} :=
  nerve (PartialLabeling T n)

/-- Canonical stage inclusion `PartialLabeling T n ⥤ PartialLabeling T (n + 1)` placing `none` in
the new last coordinate `Fin.last (n + 1)`. -/
@[expose] def partialLabelingIncl (T : Type u) (n : ℕ) :
    PartialLabeling T n ⥤ PartialLabeling T (n + 1) where
  obj f := ⟨Fin.snoc f.1 none, by
    obtain ⟨i, hi⟩ := f.2
    exact ⟨i.castSucc, by simpa using hi⟩⟩
  map {f g} h := homOfLE fun i t ht ↦ by
    revert ht
    refine Fin.lastCases ?_ ?_ i
    · intro ht; simp at ht
    · intro j ht
      simp only [Fin.snoc_castSucc] at ht ⊢
      exact h.le j t ht

/-- Adjoining a chosen label `t₀ : T` in the fresh last slot `Fin.last (n + 1)`. -/
@[expose] def partialLabelingAdjoinLast {T : Type u} (t₀ : T) (n : ℕ) :
    PartialLabeling T n ⥤ PartialLabeling T (n + 1) where
  obj f := ⟨Fin.snoc f.1 (some t₀), ⟨Fin.last (n + 1), by simp⟩⟩
  map {f g} h := homOfLE fun i t ht ↦ by
    revert ht
    refine Fin.lastCases ?_ ?_ i
    · intro ht; simpa using ht
    · intro j ht
      simp only [Fin.snoc_castSucc] at ht ⊢
      exact h.le j t ht

/-- The singleton partial labeling placing `t₀` solely in the last slot `Fin.last (n + 1)`. -/
@[expose] def partialLabelingOnlyLast {T : Type u} (t₀ : T) (n : ℕ) :
    PartialLabeling T (n + 1) :=
  ⟨Fin.snoc (fun _ : Fin (n + 1) ↦ (none : Option T)) (some t₀), ⟨Fin.last (n + 1), by simp⟩⟩

/-- First step of the 2-step nullhomotopy (`@u9lyfish` `#4081#issuecomment-8128089877`): adjoining
`t₀` in the fresh last position extends `partialLabelingIncl T n`. -/
theorem partialLabelingIncl_le_adjoinLast {T : Type u} (t₀ : T) (n : ℕ)
    (f : PartialLabeling T n) :
    (partialLabelingIncl T n).obj f ≤ (partialLabelingAdjoinLast t₀ n).obj f := by
  intro i t ht
  revert ht
  refine Fin.lastCases ?_ ?_ i
  · intro ht; simp [partialLabelingIncl] at ht
  · intro j ht
    simpa [partialLabelingIncl, partialLabelingAdjoinLast] using ht

/-- Second step of the 2-step nullhomotopy: discarding all old positions yields the constant
labeling `partialLabelingOnlyLast t₀ n`. -/
theorem onlyLast_le_adjoinLast {T : Type u} (t₀ : T) (n : ℕ) (f : PartialLabeling T n) :
    partialLabelingOnlyLast t₀ n ≤ (partialLabelingAdjoinLast t₀ n).obj f := by
  intro i t ht
  revert ht
  refine Fin.lastCases ?_ ?_ i
  · intro ht; simpa [partialLabelingOnlyLast, partialLabelingAdjoinLast] using ht
  · intro j ht
    simp [partialLabelingOnlyLast] at ht

/-- Natural transformation `partialLabelingIncl T n ⟹ partialLabelingAdjoinLast t₀ n`. -/
@[expose] def partialLabelingInclToAdjoinLast {T : Type u} (t₀ : T) (n : ℕ) :
    partialLabelingIncl T n ⟶ partialLabelingAdjoinLast t₀ n where
  app f := homOfLE (partialLabelingIncl_le_adjoinLast t₀ n f)

/-- Natural transformation `const (partialLabelingOnlyLast t₀ n) ⟹ partialLabelingAdjoinLast t₀ n`. -/
@[expose] def partialLabelingOnlyLastToAdjoinLast {T : Type u} (t₀ : T) (n : ℕ) :
    (Functor.const (PartialLabeling T n)).obj (partialLabelingOnlyLast t₀ n) ⟶
      partialLabelingAdjoinLast t₀ n where
  app f := homOfLE (onlyLast_le_adjoinLast t₀ n f)

/-- When `T` is empty, `PartialLabeling T n` is empty. -/
theorem isEmpty_partialLabeling_of_isEmpty {T : Type u} (hT : IsEmpty T) (n : ℕ) :
    IsEmpty (PartialLabeling T n) :=
  ⟨fun f ↦ by
    obtain ⟨i, hi⟩ := f.2
    cases h : f.1 i with
    | none => simp [h] at hi
    | some t => exact hT.false t⟩

/-- When `T` is empty, `partialLabelingNerve T n` is empty in every simplicial degree. -/
theorem isEmpty_partialLabelingNerve_of_isEmpty {T : Type u} (hT : IsEmpty T) (n : ℕ)
    (k : SimplexCategoryᵒᵖ) :
    IsEmpty ((partialLabelingNerve T n).obj k) :=
  ⟨fun σ ↦ (isEmpty_partialLabeling_of_isEmpty hT n).false (σ.obj 0)⟩

/-- Pointwise action of a group `G` on `PartialLabeling T n` induced by `MulAction G T`. -/
@[expose] def partialLabelingAction {G T : Type u} [Group G] [MulAction G T] (g : G) (n : ℕ) :
    PartialLabeling T n ⥤ PartialLabeling T n :=
  partialLabelingMap (fun t : T ↦ g • t) n

/-- If `G` acts freely on `T`, then no non-identity element `g ≠ 1` fixes any partial labeling. -/
theorem not_fixed_partialLabeling_of_free {G T : Type u} [Group G] [MulAction G T]
    (hFree : ∀ (g : G) (t : T), g • t = t → g = 1)
    {g : G} (hg : g ≠ 1) (n : ℕ) (f : PartialLabeling T n) :
    (partialLabelingAction g n).obj f ≠ f := by
  intro hfix
  obtain ⟨i, hi⟩ := f.2
  cases hfi : f.1 i with
  | none => simp [hfi] at hi
  | some t =>
    have hAt := congrFun (congrArg Subtype.val hfix) i
    simp [partialLabelingAction, partialLabelingMap, hfi] at hAt
    exact hg (hFree g t hAt)

/-- If a nontrivial group `G` acts freely on `T`, then the `G`-fixed points of
`partialLabelingNerve T n` are empty in every simplicial degree `k`
(`@u9lyfish` `#4081#issuecomment-8128089877`). -/
theorem isEmpty_partialLabelingNerve_fixedPoints {G T : Type u} [Group G] [MulAction G T]
    (hFree : ∀ (g : G) (t : T), g • t = t → g = 1)
    {g : G} (hg : g ≠ 1) (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    IsEmpty { σ : (partialLabelingNerve T n).obj k //
      ∀ a : G, (nerveMap (partialLabelingAction a n)).app k σ = σ } := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_⟩
  have h0 : ((nerveMap (partialLabelingAction g n)).app k σ).obj 0 = σ.obj 0 :=
    congrArg (fun τ : (partialLabelingNerve T n).obj k ↦ τ.obj 0) (hσ g)
  exact not_fixed_partialLabeling_of_free hFree hg n (σ.obj 0) h0

/-! #### Concrete complex-point (`ℂ`) Kummer `ℓ`-th root cover over `𝔸¹_ℂ` (`@u9lyfish` `#4081#issuecomment-8128089877`) -/

/-- The punctured complex-point open `D(x) ⊆ ℂ`. -/
@[expose] def affineLineOpenZero : Set ℂ := Set.ofPred (fun x : ℂ ↦ x ≠ 0)

/-- The punctured complex-point open `D(x + 1) ⊆ ℂ`. -/
@[expose] def affineLineOpenNegOne : Set ℂ := Set.ofPred (fun x : ℂ ↦ x + 1 ≠ 0)

/-- `D(x)` and `D(x + 1)` jointly cover `ℂ` (`x = 0` and `x + 1 = 0` cannot both hold). -/
theorem affineLine_kummer_jointly_cover :
    affineLineOpenZero ∪ affineLineOpenNegOne = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_univ, iff_true, affineLineOpenZero, affineLineOpenNegOne,
    Set.mem_ofPred_eq]
  by_cases hx : x = 0
  · right
    rw [hx, zero_add]
    exact one_ne_zero
  · left
    exact hx

/-- `D(x)` misses the origin `0 ∈ ℂ`. -/
theorem zero_not_mem_affineLineOpenZero : (0 : ℂ) ∉ affineLineOpenZero := by
  simp [affineLineOpenZero, Set.mem_ofPred_eq]

/-- `D(x + 1)` misses `-1 ∈ ℂ`. -/
theorem neg_one_not_mem_affineLineOpenNegOne : (-1 : ℂ) ∉ affineLineOpenNegOne := by
  simp [affineLineOpenNegOne, Set.mem_ofPred_eq]

/-- The complex-point Kummer `ℓ`-th root cover `{(x, y) ∈ ℂ × ℂ | x ≠ 0, y^ℓ = x}` over
`D(x) ⊆ ℂ`. -/
@[expose] def KummerCoverZero (ℓ : ℕ) : Type :=
  { p : ℂ × ℂ // p.1 ≠ 0 ∧ p.2 ^ ℓ = p.1 }

/-- The complex-point Kummer `ℓ`-th root cover `{(x, z) ∈ ℂ × ℂ | x + 1 ≠ 0, z^ℓ = x + 1}` over
`D(x + 1) ⊆ ℂ`. -/
@[expose] def KummerCoverNegOne (ℓ : ℕ) : Type :=
  { p : ℂ × ℂ // p.1 + 1 ≠ 0 ∧ p.2 ^ ℓ = p.1 + 1 }

/-- The combined two-chart complex-point Kummer cover `KummerCoverZero ℓ ⊕ KummerCoverNegOne ℓ → ℂ`. -/
abbrev KummerTotalCover (ℓ : ℕ) : Type :=
  KummerCoverZero ℓ ⊕ KummerCoverNegOne ℓ

/-- Projection of the combined complex-point Kummer cover to `ℂ`. -/
@[expose] def kummerTotalProj (ℓ : ℕ) : KummerTotalCover ℓ → ℂ :=
  Sum.elim (fun p ↦ p.1.1) (fun q ↦ q.1.1)

private theorem complex_exists_pow_eq (ℓ : ℕ) (hℓ : 0 < ℓ) (x : ℂ) (hx : x ≠ 0) :
    ∃ y : ℂ, y ^ ℓ = x := by
  refine ⟨Complex.exp (Complex.log x / (ℓ : ℂ)), ?_⟩
  rw [← Complex.exp_nat_mul]
  have hℓc : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hℓ)
  rw [mul_div_cancel₀ _ hℓc]
  exact Complex.exp_log hx

/-- For every `ℓ > 0`, the two-chart Kummer `ℓ`-th root cover `KummerTotalCover ℓ → 𝔸¹_ℂ` is
jointly surjective on `𝔸¹_ℂ`. -/
theorem kummerTotalProj_surjective {ℓ : ℕ} (hℓ : 0 < ℓ) :
    Function.Surjective (kummerTotalProj ℓ) := by
  intro x
  by_cases hx : x = 0
  · have hx1 : x + 1 ≠ 0 := by rw [hx, zero_add]; exact one_ne_zero
    obtain ⟨z, hz⟩ := complex_exists_pow_eq ℓ hℓ (x + 1) hx1
    exact ⟨Sum.inr ⟨(x, z), hx1, hz⟩, rfl⟩
  · obtain ⟨y, hy⟩ := complex_exists_pow_eq ℓ hℓ x hx
    exact ⟨Sum.inl ⟨(x, y), hx, hy⟩, rfl⟩

/-- Primitive `ℓ`-th root of unity `ζ_ℓ = exp(2πi / ℓ) ∈ ℂ`. -/
@[expose] def kummerPrimitiveRoot (ℓ : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (ℓ : ℂ))

theorem isPrimitiveRoot_kummerPrimitiveRoot {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    IsPrimitiveRoot (kummerPrimitiveRoot ℓ) ℓ :=
  Complex.isPrimitiveRoot_exp ℓ hℓ

/-- Deck action of `a : ZMod ℓ` on `KummerCoverZero ℓ` multiplying `y` by `ζ_ℓ ^ a`. -/
@[expose] def kummerDeckZero {ℓ : ℕ} (hℓ : ℓ ≠ 0) (a : ZMod ℓ) (p : KummerCoverZero ℓ) :
    KummerCoverZero ℓ :=
  ⟨(p.1.1, kummerPrimitiveRoot ℓ ^ a.val * p.1.2), p.2.1, by
    change (kummerPrimitiveRoot ℓ ^ a.val * p.1.2) ^ ℓ = p.1.1
    rw [mul_pow, ← pow_mul, mul_comm a.val ℓ, pow_mul,
      (isPrimitiveRoot_kummerPrimitiveRoot hℓ).pow_eq_one, one_pow, one_mul, p.2.2]⟩

/-- Deck action of `a : ZMod ℓ` on `KummerCoverNegOne ℓ` multiplying `z` by `ζ_ℓ ^ a`. -/
@[expose] def kummerDeckNegOne {ℓ : ℕ} (hℓ : ℓ ≠ 0) (a : ZMod ℓ) (q : KummerCoverNegOne ℓ) :
    KummerCoverNegOne ℓ :=
  ⟨(q.1.1, kummerPrimitiveRoot ℓ ^ a.val * q.1.2), q.2.1, by
    change (kummerPrimitiveRoot ℓ ^ a.val * q.1.2) ^ ℓ = q.1.1 + 1
    rw [mul_pow, ← pow_mul, mul_comm a.val ℓ, pow_mul,
      (isPrimitiveRoot_kummerPrimitiveRoot hℓ).pow_eq_one, one_pow, one_mul, q.2.2]⟩

/-- The `ZMod ℓ` deck action on `KummerCoverZero ℓ` is free on every fiber over `D(x)`. -/
theorem kummerDeckZero_free {ℓ : ℕ} [NeZero ℓ] (a : ZMod ℓ) (p : KummerCoverZero ℓ)
    (hfix : kummerDeckZero (NeZero.ne ℓ) a p = p) : a = 0 := by
  have hy : kummerPrimitiveRoot ℓ ^ a.val * p.1.2 = p.1.2 :=
    congrArg (fun r : KummerCoverZero ℓ ↦ r.1.2) hfix
  have hp2 : p.1.2 ≠ 0 := by
    intro h0
    have h1 := p.2.2
    rw [h0, zero_pow (NeZero.ne ℓ)] at h1
    exact p.2.1 h1.symm
  have hpow : kummerPrimitiveRoot ℓ ^ a.val = 1 :=
    mul_right_cancel₀ hp2 (hy.trans (one_mul _).symm)
  have hdvd : ℓ ∣ a.val :=
    ((isPrimitiveRoot_kummerPrimitiveRoot (NeZero.ne ℓ)).pow_eq_one_iff_dvd a.val).1 hpow
  have hzero : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt a)
  exact (ZMod.val_eq_zero a).1 hzero

/-- The `ZMod ℓ` deck action on `KummerCoverZero ℓ` is transitive on every fiber over `D(x)`. -/
theorem kummerDeckZero_transitive {ℓ : ℕ} [NeZero ℓ] (p₁ p₂ : KummerCoverZero ℓ)
    (hbase : p₁.1.1 = p₂.1.1) :
    ∃ a : ZMod ℓ, kummerDeckZero (NeZero.ne ℓ) a p₁ = p₂ := by
  have hp1 : p₁.1.2 ≠ 0 := by
    intro h0
    have h1 := p₁.2.2
    rw [h0, zero_pow (NeZero.ne ℓ)] at h1
    exact p₁.2.1 h1.symm
  have hratio : (p₂.1.2 / p₁.1.2) ^ ℓ = 1 := by
    rw [div_pow, p₁.2.2, p₂.2.2, hbase, div_self p₂.2.1]
  have hζ := isPrimitiveRoot_kummerPrimitiveRoot (NeZero.ne ℓ)
  obtain ⟨k, hklt, hk⟩ := hζ.eq_pow_of_pow_eq_one hratio
  refine ⟨(k : ZMod ℓ), ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact hbase
  · change kummerPrimitiveRoot ℓ ^ (k : ZMod ℓ).val * p₁.1.2 = p₂.1.2
    rw [ZMod.val_natCast_of_lt hklt, hk, div_mul_cancel₀ _ hp1]

/-- The `ZMod ℓ` deck action on `KummerCoverNegOne ℓ` is free on every fiber over `D(x + 1)`. -/
theorem kummerDeckNegOne_free {ℓ : ℕ} [NeZero ℓ] (a : ZMod ℓ) (q : KummerCoverNegOne ℓ)
    (hfix : kummerDeckNegOne (NeZero.ne ℓ) a q = q) : a = 0 := by
  have hz : kummerPrimitiveRoot ℓ ^ a.val * q.1.2 = q.1.2 :=
    congrArg (fun r : KummerCoverNegOne ℓ ↦ r.1.2) hfix
  have hq2 : q.1.2 ≠ 0 := by
    intro h0
    have h1 := q.2.2
    rw [h0, zero_pow (NeZero.ne ℓ)] at h1
    exact q.2.1 h1.symm
  have hpow : kummerPrimitiveRoot ℓ ^ a.val = 1 :=
    mul_right_cancel₀ hq2 (hz.trans (one_mul _).symm)
  have hdvd : ℓ ∣ a.val :=
    ((isPrimitiveRoot_kummerPrimitiveRoot (NeZero.ne ℓ)).pow_eq_one_iff_dvd a.val).1 hpow
  have hzero : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt a)
  exact (ZMod.val_eq_zero a).1 hzero

/-- The `ZMod ℓ` deck action on `KummerCoverNegOne ℓ` is transitive on every fiber over
`D(x + 1)`. -/
theorem kummerDeckNegOne_transitive {ℓ : ℕ} [NeZero ℓ] (q₁ q₂ : KummerCoverNegOne ℓ)
    (hbase : q₁.1.1 = q₂.1.1) :
    ∃ a : ZMod ℓ, kummerDeckNegOne (NeZero.ne ℓ) a q₁ = q₂ := by
  have hq1 : q₁.1.2 ≠ 0 := by
    intro h0
    have h1 := q₁.2.2
    rw [h0, zero_pow (NeZero.ne ℓ)] at h1
    exact q₁.2.1 h1.symm
  have hratio : (q₂.1.2 / q₁.1.2) ^ ℓ = 1 := by
    rw [div_pow, q₁.2.2, q₂.2.2, hbase, div_self q₂.2.1]
  have hζ := isPrimitiveRoot_kummerPrimitiveRoot (NeZero.ne ℓ)
  obtain ⟨k, hklt, hk⟩ := hζ.eq_pow_of_pow_eq_one hratio
  refine ⟨(k : ZMod ℓ), ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact hbase
  · change kummerPrimitiveRoot ℓ ^ (k : ZMod ℓ).val * q₁.1.2 = q₂.1.2
    rw [ZMod.val_natCast_of_lt hklt, hk, div_mul_cancel₀ _ hq1]

/-- The equivariant detector simplicial set `Map_{Q}(D, K_n)` for a finite cyclic group
`Q = Multiplicative (ZMod ℓ)` acting on a probe set `D` (modeling geometric points `D(U)` of a
chart `U` over the fixed field `E` in `@u9lyfish` `#4081#issuecomment-8128089877`) and acting
freely by left translation on `K_n = partialLabelingNerve (Multiplicative (ZMod ℓ)) n`. -/
@[expose] def KummerDetector (ℓ : ℕ) (D : Type) [MulAction (Multiplicative (ZMod ℓ)) D]
    (n : ℕ) : SSet.{0} where
  obj k :=
    { φ : D → (partialLabelingNerve (Multiplicative (ZMod ℓ)) n).obj k //
      ∀ (g : Multiplicative (ZMod ℓ)) (d : D),
        φ (g • d) = (nerveMap (partialLabelingAction g n)).app k (φ d) }
  map α := ↾fun φ ↦
    ⟨fun d ↦ (partialLabelingNerve (Multiplicative (ZMod ℓ)) n).map α (φ.1 d), fun g d ↦ by
      dsimp only
      rw [φ.2 g d]
      exact (ConcreteCategory.congr_hom
        ((nerveMap (partialLabelingAction g n)).naturality α) (φ.1 d)).symm⟩
  map_id _ := by apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext; intro φ; apply Subtype.ext; funext d
    change (partialLabelingNerve (Multiplicative (ZMod ℓ)) n).map (_ ≫ _) (φ.1 d) = _
    rw [Functor.map_comp]
    rfl

/-- Natural equivariant evaluation map from partial labelings of cover sections `T` to
`KummerDetector ℓ D n`, given an equivariant evaluation `eval : T → D → Multiplicative (ZMod ℓ)`. -/
@[expose] def kummerEvalMap {ℓ : ℕ} {D T : Type} [MulAction (Multiplicative (ZMod ℓ)) D]
    (eval : T → D → Multiplicative (ZMod ℓ))
    (hEquiv : ∀ (g : Multiplicative (ZMod ℓ)) (t : T) (d : D), eval t (g • d) = g * eval t d)
    (n : ℕ) :
    partialLabelingNerve T n ⟶ KummerDetector ℓ D n where
  app k := ↾fun σ ↦
    ⟨fun d ↦ (nerveMap (partialLabelingMap (fun t ↦ eval t d) n)).app k σ, fun g d ↦ by
      have hFun :
          partialLabelingMap (fun t ↦ eval t (g • d)) n =
            partialLabelingMap (fun t ↦ eval t d) n ⋙ partialLabelingAction g n := by
        refine CategoryTheory.Functor.ext (fun f ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        apply Subtype.ext; funext i
        dsimp only [partialLabelingMap, partialLabelingAction, Functor.comp_obj]
        cases h : f.1 i with
        | none => rfl
        | some t =>
          simp only [Option.map_some]
          exact congrArg some (hEquiv g t d)
      have hNat :
          nerveMap (partialLabelingMap (fun t ↦ eval t (g • d)) n) =
            nerveMap (partialLabelingMap (fun t ↦ eval t d) n) ≫
              nerveMap (partialLabelingAction g n) := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro τ
        refine ComposableArrows.ext (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        change (partialLabelingMap (fun t ↦ eval t (g • d)) n).obj (τ.obj j) =
          (partialLabelingMap (fun t ↦ eval t d) n ⋙ partialLabelingAction g n).obj (τ.obj j)
        rw [hFun]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hNat k) σ⟩
  naturality _ _ α := by
    apply ConcreteCategory.hom_ext; intro σ; apply Subtype.ext; funext d
    exact ConcreteCategory.congr_hom
      ((nerveMap (partialLabelingMap (fun t ↦ eval t d) n)).naturality α) σ

/-- **Empty detector at a chart with a `C_ℓ`-fixed geometric point**
(`@u9lyfish` `#4081#issuecomment-8128089877`, `Etale4081.chart_test`): for every `ℓ ≥ 2`, if `D`
contains a `C_ℓ`-fixed point `w₀`, then `KummerDetector ℓ D n` is empty in every simplicial degree
`k`. -/
theorem isEmpty_kummerDetector_of_fixedPoint {ℓ : ℕ} [Fact (1 < ℓ)]
    {D : Type} [MulAction (Multiplicative (ZMod ℓ)) D]
    (w₀ : D) (hFix : ∀ g : Multiplicative (ZMod ℓ), g • w₀ = w₀)
    (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    IsEmpty ((KummerDetector ℓ D n).obj k) := by
  have : NeZero ℓ := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one Fact.out)⟩
  let g₁ : Multiplicative (ZMod ℓ) := Multiplicative.ofAdd (1 : ZMod ℓ)
  have hg₁ : g₁ ≠ 1 := by
    intro h
    have h1 : (1 : ZMod ℓ) = 0 := congrArg Multiplicative.toAdd h
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_one, ZMod.val_zero] at hval
    exact one_ne_zero hval
  refine ⟨fun φ ↦ ?_⟩
  have hFree : ∀ (g t : Multiplicative (ZMod ℓ)), g • t = t → g = 1 :=
    fun g t h ↦ mul_right_cancel (h.trans (one_mul t).symm)
  exact (isEmpty_partialLabelingNerve_fixedPoints hFree hg₁ n k).false
    ⟨φ.1 w₀, fun a ↦ by
      have h := φ.2 a w₀
      rw [hFix a] at h
      exact h.symm⟩

/-- **Bundled universal chart-obstruction hypothesis on a small site `(C, J)`**:
assumes the entire `ChartDetectorObstruction J W` for every object `W : C` — namely, a small
filtered colimit cone in `siteSheaves J` with final apex, a detector sheaf `B` for each stage,
an edge from each stage to `B`, and empty sections of `B` at `W`.

Despite the historical name referencing `@u9lyfish` `#4081#issuecomment-8128089877`, this
predicate bundles all inputs of the Section 1 abstract criterion rather than only Miller's
Theorem A descent; neither the Section 3 complex-point Kummer calculations nor this module
construct an instance of `EtaleChartMillerDescent` on an étale site. Moreover, the full small
étale site of a scheme contains the empty chart with an empty covering sieve (contrary to the
hypothesis `∀ W, ⊥ ∉ J W` below), so applying this criterion to an étale topos requires
restricting to a basis of nonempty charts and proving the corresponding sheaf-topos comparison. -/
@[expose] def EtaleChartMillerDescent {C : Type} [SmallCategory.{0} C]
    (J : GrothendieckTopology C) : Prop :=
  ∀ W : C, ChartDetectorObstruction J W

/-- **HTT Remark 6.5.4.6 (partial — bundled abstract chart-obstruction criterion)**:
applies the Section 1 theorems directly to any nonempty small site `(C, J)` in which no object is
covered by the empty sieve and every object satisfies `ChartDetectorObstruction J W`
(`EtaleChartMillerDescent J`), concluding that every compact object of `siteSheaves J` is
initial, no final object is compact, and `siteSheaves J` is not compactly generated. -/
theorem not_isCompactlyGeneratedQuasicategory_of_etaleChartMillerDescent
    {C : Type} [SmallCategory.{0} C] [Nonempty C]
    (J : GrothendieckTopology C)
    (hBot : ∀ W : C, (⊥ : Sieve W) ∉ J W)
    (hDescent : EtaleChartMillerDescent J) :
    (∀ {P : (siteSheaves J) _⦋0⦌}, IsCompactObject.{1, 0} P ↔ IsInitial (siteSheaves J) P) ∧
    (∀ {t : (siteSheaves J) _⦋0⦌}, IsFinal (siteSheaves J) t → ¬ IsCompactObject.{1, 0} t) ∧
    ¬ IsCompactlyGeneratedQuasicategory.{0, 1} (siteSheaves J) :=
  ⟨fun {_} ↦ isCompactObject_iff_isInitial_of_chartObstruction J hBot hDescent,
   fun {_} ht ↦ not_isCompactObject_of_isFinal_of_chartObstruction J hBot hDescent ht,
   not_isCompactlyGeneratedQuasicategory_of_chartObstruction J hBot hDescent⟩

end PartialLabelingAndKummer

end HigherToposTheory.EtaleCompactGenerationObstruction

end

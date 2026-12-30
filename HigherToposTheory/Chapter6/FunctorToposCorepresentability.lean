module

public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
public import HigherToposTheory.Chapter6.GeometricMorphismDuality
public import HigherToposTheory.Chapter6.RTopPullbacks.CoherentNerve
public import HigherToposTheory.Chapter6.SmallLimitReduction
public import HigherToposTheory.Chapter7.InfinityToposPoints
public import Mathlib.Order.Hom.Basic

import HigherToposTheory.Chapter1.CoherentRealizationOpposite
import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter2.NCategoryTruncation
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter3.CatInfinity
import HigherToposTheory.Chapter3.PointedSpacesClassifier
import HigherToposTheory.Chapter4.ColimitSectionCriterion
import HigherToposTheory.Chapter4.CombinatorialModelNerveLimits
import HigherToposTheory.Chapter4.FatJoin
import HigherToposTheory.Chapter4.FatOvercategory
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.LimitSectionCriterion
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.WeakExponentialLimit.CylinderPostcomposition
import HigherToposTheory.Chapter5.AccKappaSubcategory
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.CoherentCovariantYoneda
import HigherToposTheory.Chapter5.CoherentNervePostcomposition
import HigherToposTheory.Chapter5.ColimitPreservingFunctorPresentability
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.IndNCategories
import HigherToposTheory.Chapter5.IndOrdinaryCategories
import HigherToposTheory.Chapter5.LiteralColimitPreservingPresentability
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PrRKappaLimits
import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.PresheafUniversalProperty
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import HigherToposTheory.Chapter5.SubcategoryLimitTransfer
import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter6.AlgebraicMorphismCategories
import HigherToposTheory.Chapter6.CanonicalTopologies
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.LTopLimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.MappingSpaceBoundaryCriterion
import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
import HigherToposTheory.Chapter6.PresheafMappingContractibility
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionLocal
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.UniversalArrows
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter7.HomotopyVsCohomologicalDim
import HigherToposTheory.Chapter7.YonedaPathComponents
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.EquivalenceCorePullbacks
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.LeftAnodyneOvercategoryRestriction
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.MappingSpaceDuality
import LeanFormalizations.Quasicategories.OvercategoryRelativeLeftFibration
import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
import Mathlib.CategoryTheory.Monoidal.Closed.Functor
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Functor-topos corepresentability and limit preservation of `θ_X : RTop → Cat̂_∞` (HTT Remark 6.3.4.10)

This module formalizes both the **refutation of the literal printed corepresenter** and the
**corrected corepresentability theorem and small-limit preservation** for
[HTT Remark 6.3.4.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=633)
(April 9, 2017, printed p. 615 / PDF p. 633).

## Mathematical summary

For an ∞-topos `X`, the simplicial functor `Y ↦ Fun_*(X, Y)` from `RTop_Δ` to `Cat̂_∞^Δ` induces
`θ_X : RTop → Cat̂_∞` (`theta X`). Printed Remark 6.3.4.10 asserts that for a small ∞-category `C`,
the composite `e_C ∘ θ_X : RTop → Ŝ` (where `e_C` is corepresented by `C` in `Cat̂_∞`) is
equivalent to the functor corepresented by the ∞-topos `Fun(C, X)`.

- **Part A (Refutation of the printed corepresenter `Fun(C, X)`)**: Passing between algebraic
  (inverse-image) morphisms and geometric (direct-image) morphisms reverses the direction of natural
  transformations, so the literal printed corepresenter `Fun(C, X)` is false. Taking the 3-element
  cospan poset `V = {0, 1 < 2}` (`CospanPoset`), `C = N(V)` (`cospanNerve`), `X = 𝒮_u`
  (`spaces.{u}`), and `Y = Fun(N(V), 𝒮_u)` (`functorTopos spaces.{u} cospanNerve.{u}`), we prove
  `Fun_*(𝒮_u, Y) ≃ N(Vᵒᵖ)` (`categoricalEquivalences_functorToposOpEvalAlg_cospanOp`) and compute
  exact `π₀` bijections for the genuine mapping spaces:
  * `π₀ Map_{RTop}(Fun(C, X), Y) ≃ OrderHom V V` (`nonempty_piZero_printedCorep_cospan_equiv`),
    cardinality **11** (`natCard_piZero_printedCorep_cospan`);
  * `π₀ Map_{Cat̂_∞}(C, θ_X(Y)) ≃ OrderHom V Vᵒᵖ` (`nonempty_piZero_thetaEval_cospan_equiv`),
    cardinality **9** (`natCard_piZero_thetaEval_cospan`).
  Hence the printed comparison fails in `KanHomotopyCategory`
  (`not_iso_printedCorep_thetaEval_cospan`), admits no simplicial homotopy equivalence
  (`not_hasSimplicialHomotopyInverse_printedCorep_cospan`), admits no covariant equivalence of left
  fibrations over `RTop` (`not_leftFibrationCovariantZigzag_printedCorep_cospan`), and refutes the
  universally quantified literal printed corepresentability assertion
  (`not_printed_remark_6_3_4_10_corepresentability`).

- **Part B (Corrected corepresenter `Fun(Cᵒᵖ, X)` and small-limit preservation of `θ_X`)**:
  Replacing `Fun(C, X)` by `Fun(Cᵒᵖ, X)` (`functorToposOp X C`, proved an ∞-topos in
  `isInfinityTopos_functorToposOp`) repairs the variance: precomposition with the coherent right
  mate `r : C↑ ⟶ Fun_*(X, Fun(Cᵒᵖ, X))` (`exists_functorToposOpRightMate`) of the evaluation family
  `functorToposOpEvalAlg` gives a strictly enriched natural transformation `thetaCorepComparison`
  whose components are simplicial homotopy equivalences of Kan complexes
  (`hasSimplicialHomotopyInverse_thetaCorepComparison`), yielding a covariant equivalence of left
  fibrations over `RTop` (`leftFibrationCovariantZigzag_functorToposOp_theta`) and section-restriction
  homotopy equivalence over every limit cone in `RTop`
  (`hasSimplicialHomotopyInverse_sectionRestriction_theta_of_isLimitDiagram`). Testing on `C = Δ[0]`
  and `C = Δ[1]` deduces the remark's main conclusion: `θ_X : RTop ⟶ Cat̂_∞` preserves all
  `u`-small limits (`preservesSmallLimits_theta`).

## Attribution and provenance

The variance erratum, the 3-element poset counterexample (`V = {0, 1 < 2}`, 9 vs 11 components),
the nerve exponential isomorphism strategy, and the implementation-readiness audit on the mounted
Book providers are due to **Yonoha (Keima Akasaka)** on Hub issue `#3636`:
- Ordinary point classification and mate projections on `WalkingCospan`:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3636#issuecomment-7979993439
- Genuine ∞-topos counterexample (9 vs 11 components on `V = {0, 1 < 2}`):
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3636#issuecomment-8021551502
- Ordinary-nerve exponential isomorphism `nerve (C ⥤ D) ≅ (ihom (nerve C)).obj (nerve D)`:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3636#issuecomment-8044682383
- Lane D implementation-readiness audit for corrected `Fun(Cᵒᵖ, X)` corepresentability:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3636#issuecomment-8084154557
- Independent Lane D review and implementation boundary:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3636#issuecomment-8084170314
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.AdjointFunctorCategories
open HigherToposTheory.ClosedComplementSubtopos (IsGeometricMorphism geometricMorphisms)
open HigherToposTheory.ProperGeometricMorphisms (rTop geometricMorphismCore toposVertex)
open HigherToposTheory.RTopPullbacks (rTopSubcategory rTopSimplicial rTopNerveIso rTopHomIso
  kanComplex_rTopSimplicial_hom isGeometricMorphism_id isGeometricMorphism_comp)
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible rightMappingSpace
  rightMappingSpaceMap
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.FunctorToposCorepresentability

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: The simplicial functor `θ_X : RTop_Δ → Cat̂_∞^Δ` and `theta X : RTop → Cat̂_∞` -/

private abbrev U1 := SSet.uliftFunctor.{u + 1, u}

/-- The object `Fun_*(X, Y)` of `catInfinitySimplicial.{u + 1}` assigned to an ∞-topos `Y`. -/
@[expose] def thetaSimplicialObj (X : SSet.{u + 1}) [X.Quasicategory]
    (Y : rTopSimplicial.{u}) : SmallQuasicategory.{u + 1} :=
  haveI : Y.val.1.Quasicategory := Y.val.2
  ⟨(geometricMorphisms X Y.val.1 : SSet.{u + 1}), geometricMorphisms_quasicategory X Y.val.1⟩

private abbrev U2 := SSet.uliftFunctor.{u + 2, u + 1}

/-- The canonical monomorphism `Fun_*(X, Y)↑ ↪ Fun(X↑, Y↑)` in `SSet.{u + 2}`. -/
private def geomLiftIncl (X : SSet.{u + 1}) (Y : SmallQuasicategory.{u + 1}) :
    U2.{u}.obj (geometricMorphisms X Y.1 : SSet.{u + 1}) ⟶
      (ihom (U2.{u}.obj X)).obj (U2.{u}.obj Y.1) :=
  U2.{u}.map (geometricMorphisms X Y.1).ι ≫ simplicialULiftExpComparison.{u + 1, u + 2} X Y.1

private instance mono_geomLiftIncl (X : SSet.{u + 1}) (Y : SmallQuasicategory.{u + 1}) :
    Mono (geomLiftIncl X Y) := by
  have := isIso_simplicialULiftExpComparison.{u + 1, u + 2} X Y.1
  have : Mono (U2.{u}.map (geometricMorphisms X Y.1).ι) := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    intro a b h
    exact ULift.down_injective (Subtype.ext (congrArg ULift.down h))
  exact mono_comp _ _

/-- The canonical monomorphism `(Y ⟶[rTop] Z) ↪ Fun(Y↑, Z↑)` in `SSet.{u + 2}`. -/
private def rTopHomLift (Y Z : rTopSimplicial.{u}) :
    (Y ⟶[SSet.{u + 2}] Z) ⟶ (ihom (U2.{u}.obj Y.val.1)).obj (U2.{u}.obj Z.val.1) :=
  (rTopSubcategory.{u}.hom Y.val Z.val).ι ≫ catInfinity.homInclusion Y.val Z.val

private theorem rTopHomLift_comp (X Y Z : rTopSimplicial.{u}) :
    eComp SSet.{u + 2} X Y Z ≫ rTopHomLift X Z =
      (rTopHomLift X Y ⊗ₘ rTopHomLift Y Z) ≫
        MonoidalClosed.comp (U2.{u}.obj X.val.1) (U2.{u}.obj Y.val.1) (U2.{u}.obj Z.val.1) := by
  dsimp only [rTopHomLift]
  rw [← Category.assoc]
  have hc : eComp SSet.{u + 2} X Y Z ≫ (rTopSubcategory.{u}.hom X.val Z.val).ι =
      ((rTopSubcategory.{u}.hom X.val Y.val).ι ⊗ₘ (rTopSubcategory.{u}.hom Y.val Z.val).ι) ≫
        eComp SSet.{u + 2} X.val Y.val Z.val :=
    rTopSubcategory.{u}.comp_ι X.val Y.val Z.val
  rw [hc, Category.assoc, catInfinity.eComp_homInclusion, tensorHom_comp_tensorHom_assoc]

private theorem rTopHomLift_id (Y : rTopSimplicial.{u}) :
    eId SSet.{u + 2} Y ≫ rTopHomLift Y Y = MonoidalClosed.id (U2.{u}.obj Y.val.1) := by
  dsimp only [rTopHomLift]
  rw [← Category.assoc]
  have hi : eId SSet.{u + 2} Y ≫ (rTopSubcategory.{u}.hom Y.val Y.val).ι =
      eId SSet.{u + 2} Y.val :=
    rTopSubcategory.{u}.inclusion.map_id Y
  rw [hi, catInfinity.eId_homInclusion]

private theorem unitHomEquiv_curry'_eq_functionSpaceVertexEquiv {A B : SSet.{u + 2}} (f : A ⟶ B) :
    SSet.unitHomEquiv _ (curry' f) = functionSpaceVertexEquiv A B f := by
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  rfl

private theorem uliftExp_vertex {X Y : SSet.{u + 1}} (f : X ⟶ Y) :
    (simplicialULiftExpComparison.{u + 1, u + 2} X Y).app (op ⦋0⦌)
      (ULift.up (functionSpaceVertexEquiv X Y f)) =
      SSet.unitHomEquiv _ (curry' (U2.{u}.map f)) :=
  (simplicialULiftExpComparison_vertex f).trans
    (unitHomEquiv_curry'_eq_functionSpaceVertexEquiv (U2.{u}.map f)).symm

private theorem geomLiftIncl_app_vertex (X : SSet.{u + 1}) (Y : SmallQuasicategory.{u + 1})
    (v : (U2.{u}.obj (geometricMorphisms X Y.1 : SSet.{u + 1})) _⦋0⦌) :
    (geomLiftIncl X Y).app (op ⦋0⦌) v =
      SSet.unitHomEquiv _ (curry' (U2.{u}.map (geometricVertexFunctor v.down))) := by
  dsimp only [geomLiftIncl]
  change (simplicialULiftExpComparison.{u + 1, u + 2} X Y.1).app (op ⦋0⦌)
    (ULift.up v.down.val) = _
  have hv : v.down.val = functionSpaceVertexEquiv X Y.1 (geometricVertexFunctor v.down) := by
    change v.down.val = functionSpaceVertexEquiv X Y.1 (functorSimplicialSetVertexEquiv X Y.1 v.down.val)
    rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact (Equiv.symm_apply_apply _ _).symm
  rw [hv]
  exact uliftExp_vertex _

private theorem rTopHomLift_app_vertex (Y Z : rTopSimplicial.{u})
    (v : (Y ⟶[SSet.{u + 2}] Z) _⦋0⦌) :
    ∃ g : Y.val.1 ⟶ Z.val.1, IsGeometricMorphism g ∧
      (rTopHomLift Y Z).app (op ⦋0⦌) v = SSet.unitHomEquiv _ (curry' (U2.{u}.map g)) := by
  let v' : (Y.val ⟶[SSet.{u + 2}] Z.val) _⦋0⦌ :=
    (rTopSubcategory.{u}.hom Y.val Z.val).ι.app (op ⦋0⦌) v
  refine ⟨catInfinity.homVertexEquiv Y.val Z.val v',
    (rTopSubcategory.{u}.mem_hom_vertex_iff v').1 v.property, ?_⟩
  exact catInfinity.homInclusion_app_vertex v'

private theorem comp_curry'_vertex {A B C : SSet.{u + 2}} (f : A ⟶ B) (g : B ⟶ C) :
    (MonoidalClosed.comp A B C).app (op ⦋0⦌)
      (SSet.unitHomEquiv _ (curry' f), SSet.unitHomEquiv _ (curry' g)) =
      SSet.unitHomEquiv _ (curry' (f ≫ g)) := by
  have h : lift (curry' f) (curry' g) ≫ MonoidalClosed.comp A B C =
      (λ_ (𝟙_ SSet.{u + 2})).inv ≫ (curry' f ⊗ₘ curry' g) ≫ MonoidalClosed.comp A B C := by
    rw [← Category.assoc]
    congr 1
  have h2 : (λ_ (𝟙_ SSet.{u + 2})).inv ≫ (curry' f ⊗ₘ curry' g) ≫ MonoidalClosed.comp A B C =
      curry' (f ≫ g) := by
    rw [curry'_comp]
  have hp : SSet.unitHomEquiv _ (lift (curry' f) (curry' g)) =
      (SSet.unitHomEquiv _ (curry' f), SSet.unitHomEquiv _ (curry' g)) := by
    apply Prod.ext <;> rfl
  calc
    (MonoidalClosed.comp A B C).app (op ⦋0⦌)
        (SSet.unitHomEquiv _ (curry' f), SSet.unitHomEquiv _ (curry' g))
      = SSet.unitHomEquiv _ (lift (curry' f) (curry' g) ≫ MonoidalClosed.comp A B C) := by
        rw [← hp]; rfl
    _ = SSet.unitHomEquiv _ (curry' (f ≫ g)) := by rw [h, h2]

private def liftIntoSubcomplexULift {T : SSet.{u + 2}} {B : SSet.{u + 1}}
    (S : B.Subcomplex) (f : T ⟶ U2.{u}.obj B)
    (h : ∀ d p, (f.app d p).down ∈ S.obj d) :
    T ⟶ U2.{u}.obj (S : SSet.{u + 1}) where
  app d := ↾fun p ↦ ULift.up ⟨(f.app d p).down, h d p⟩
  naturality d e α := by
    ext p
    apply ULift.down_injective
    apply Subtype.ext
    exact congrArg ULift.down (ConcreteCategory.congr_hom (f.naturality α) p)

private theorem liftIntoSubcomplexULift_comp_ι {T : SSet.{u + 2}} {B : SSet.{u + 1}}
    (S : B.Subcomplex) (f : T ⟶ U2.{u}.obj B)
    (h : ∀ d p, (f.app d p).down ∈ S.obj d) :
    liftIntoSubcomplexULift S f h ≫ U2.{u}.map S.ι = f := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p; rfl

private theorem thetaAction_factor (X : SSet.{u + 1}) [X.Quasicategory]
    (Y Z : rTopSimplicial.{u}) :
    ∃ a : U2.{u}.obj (geometricMorphisms X Y.val.1 : SSet.{u + 1}) ⊗ (Y ⟶[SSet.{u + 2}] Z) ⟶
        U2.{u}.obj (geometricMorphisms X Z.val.1 : SSet.{u + 1}),
      a ≫ geomLiftIncl X Z.val =
        (geomLiftIncl X Y.val ⊗ₘ rTopHomLift Y Z) ≫
          MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Y.val.1) (U2.{u}.obj Z.val.1) := by
  have := isIso_simplicialULiftExpComparison.{u + 1, u + 2} X Z.val.1
  let eZ := asIso (simplicialULiftExpComparison.{u + 1, u + 2} X Z.val.1)
  let raw : U2.{u}.obj (geometricMorphisms X Y.val.1 : SSet.{u + 1}) ⊗ (Y ⟶[SSet.{u + 2}] Z) ⟶
      U2.{u}.obj ((ihom X).obj Z.val.1) :=
    (geomLiftIncl X Y.val ⊗ₘ rTopHomLift Y Z) ≫
      MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Y.val.1) (U2.{u}.obj Z.val.1) ≫ eZ.inv
  have hraw_comp : raw ≫ eZ.hom =
      (geomLiftIncl X Y.val ⊗ₘ rTopHomLift Y Z) ≫
        MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Y.val.1) (U2.{u}.obj Z.val.1) := by
    simp only [raw, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hmem : ∀ (d : SimplexCategoryᵒᵖ)
      (p : (U2.{u}.obj (geometricMorphisms X Y.val.1 : SSet.{u + 1}) ⊗ (Y ⟶[SSet.{u + 2}] Z)).obj d),
      (raw.app d p).down ∈ (geometricMorphisms X Z.val.1).obj d := by
    intro d p i
    let vi := ((U2.{u}.obj (geometricMorphisms X Y.val.1 : SSet.{u + 1}) ⊗
      (Y ⟶[SSet.{u + 2}] Z)).map i.op p)
    have hnat : ((ihom X).obj Z.val.1).map i.op (raw.app d p).down = (raw.app (op ⦋0⦌) vi).down := by
      have hn := ConcreteCategory.congr_hom (raw.naturality i.op) p
      exact congrArg ULift.down hn.symm
    change IsGeometricMorphism (ClosedComplementSubtopos.functorOfVertex
      (((ihom X).obj Z.val.1).map i.op (raw.app d p).down))
    rw [hnat]
    obtain ⟨g, hg, hgv⟩ := rTopHomLift_app_vertex Y Z vi.2
    have hfv := geomLiftIncl_app_vertex X Y.val vi.1
    have hcomp : ((geomLiftIncl X Y.val ⊗ₘ rTopHomLift Y Z) ≫
        MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Y.val.1) (U2.{u}.obj Z.val.1)).app (op ⦋0⦌) vi =
        SSet.unitHomEquiv _ (curry' (U2.{u}.map (geometricVertexFunctor vi.1.down ≫ g))) := by
      change (MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Y.val.1) (U2.{u}.obj Z.val.1)).app
        (op ⦋0⦌) ((geomLiftIncl X Y.val).app (op ⦋0⦌) vi.1, (rTopHomLift Y Z).app (op ⦋0⦌) vi.2) = _
      rw [hfv, hgv, comp_curry'_vertex, ← Functor.map_comp]
    have hraw0 : (raw.app (op ⦋0⦌) vi).down =
        functionSpaceVertexEquiv X Z.val.1 (geometricVertexFunctor vi.1.down ≫ g) := by
      have hinj : Function.Injective (eZ.hom.app (op ⦋0⦌)) :=
        (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 (inferInstance : Mono eZ.hom) (op ⦋0⦌))
      have hinv : eZ.hom.app (op ⦋0⦌) (raw.app (op ⦋0⦌) vi) =
          ((geomLiftIncl X Y.val ⊗ₘ rTopHomLift Y Z) ≫
            MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Y.val.1) (U2.{u}.obj Z.val.1)).app
            (op ⦋0⦌) vi := by
        rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hraw_comp]
      have hup : raw.app (op ⦋0⦌) vi =
          ULift.up (functionSpaceVertexEquiv X Z.val.1 (geometricVertexFunctor vi.1.down ≫ g)) :=
        hinj (hinv.trans (hcomp.trans (uliftExp_vertex _).symm))
      exact congrArg ULift.down hup
    rw [hraw0]
    have hfov : ClosedComplementSubtopos.functorOfVertex
        (functionSpaceVertexEquiv X Z.val.1 (geometricVertexFunctor vi.1.down ≫ g)) =
        geometricVertexFunctor vi.1.down ≫ g := by
      change (functionSpaceVertexEquiv X Z.val.1).symm
        (functionSpaceVertexEquiv X Z.val.1 (geometricVertexFunctor vi.1.down ≫ g)) = _
      exact Equiv.symm_apply_apply _ _
    rw [hfov]
    exact isGeometricMorphism_comp (isGeometricPushforward_geometricVertexFunctor vi.1.down) hg
  refine ⟨liftIntoSubcomplexULift (geometricMorphisms X Z.val.1) raw hmem, ?_⟩
  dsimp only [geomLiftIncl]
  rw [← Category.assoc, liftIntoSubcomplexULift_comp_ι]
  exact hraw_comp

/-- The Hom-simplicial-set map of `θ_X : RTop_Δ → Cat̂_∞^Δ`. -/
def thetaSimplicialMap (X : SSet.{u + 1}) [X.Quasicategory]
    (Y Z : rTopSimplicial.{u}) :
    (Y ⟶[SSet.{u + 2}] Z) ⟶
      (thetaSimplicialObj X Y ⟶[SSet.{u + 2}] thetaSimplicialObj X Z) :=
  haveI : (Y ⟶[SSet.{u + 2}] Z).KanComplex := kanComplex_rTopSimplicial_hom Y Z
  (equivalenceCoreLiftEquiv _ _).symm (curry (thetaAction_factor X Y Z).choose) ≫
    (catInfinity.homIsoEquivalenceCore (thetaSimplicialObj X Y) (thetaSimplicialObj X Z)).inv

private theorem thetaSimplicialMap_homInclusion_uncurry (X : SSet.{u + 1}) [X.Quasicategory]
    (Y Z : rTopSimplicial.{u}) :
    uncurry (thetaSimplicialMap X Y Z ≫
      catInfinity.homInclusion (thetaSimplicialObj X Y) (thetaSimplicialObj X Z)) ≫
      geomLiftIncl X Z.val =
      (geomLiftIncl X Y.val ⊗ₘ rTopHomLift Y Z) ≫
        MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Y.val.1) (U2.{u}.obj Z.val.1) := by
  have : (Y ⟶[SSet.{u + 2}] Z).KanComplex := kanComplex_rTopSimplicial_hom Y Z
  dsimp only [thetaSimplicialMap]
  rw [Category.assoc, catInfinity.homIsoEquivalenceCore_inv_homInclusion]
  have hlift : ((equivalenceCoreLiftEquiv (Y ⟶[SSet.{u + 2}] Z)
      (catInfinity.funSpace (thetaSimplicialObj X Y) (thetaSimplicialObj X Z))).symm
      (curry (thetaAction_factor X Y Z).choose)) ≫
      (equivalenceCore (catInfinity.funSpace (thetaSimplicialObj X Y) (thetaSimplicialObj X Z))).ι =
      curry (thetaAction_factor X Y Z).choose :=
    (equivalenceCoreLiftEquiv _ _).apply_symm_apply _
  dsimp only [catInfinity.funSpace, catInfinity.lift, thetaSimplicialObj] at hlift ⊢
  rw [hlift, uncurry_curry]
  exact (thetaAction_factor X Y Z).choose_spec

/-- The simplicial functor `θ_X : RTop_Δ → Cat̂_∞^Δ` sending `Y` to `Fun_*(X, Y)`
(HTT Remark 6.3.4.10). -/
@[expose] def thetaSimplicial (X : SSet.{u + 1}) [X.Quasicategory] :
    rTopSimplicial.{u} ⟶ catInfinitySimplicial.{u + 1} where
  obj := thetaSimplicialObj X
  map := thetaSimplicialMap X
  map_id Y := by
    apply (cancel_mono (catInfinity.homInclusion (thetaSimplicialObj X Y) (thetaSimplicialObj X Y))).1
    apply uncurry_injective
    apply (cancel_mono (geomLiftIncl X Y.val)).1
    rw [Category.assoc, uncurry_natural_left, Category.assoc,
      thetaSimplicialMap_homInclusion_uncurry, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, rTopHomLift_id,
      catInfinity.eId_homInclusion]
    have hrid : ((ihom (U2.{u}.obj X)).obj (U2.{u}.obj Y.val.1) ◁
        MonoidalClosed.id (U2.{u}.obj Y.val.1)) ≫
        MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Y.val.1) (U2.{u}.obj Y.val.1) =
        (ρ_ _).hom :=
      ((Iso.inv_comp_eq _).1 (MonoidalClosed.comp_id (U2.{u}.obj X) (U2.{u}.obj Y.val.1))).trans
        (Category.comp_id _)
    have hL : (geomLiftIncl X Y.val ⊗ₘ MonoidalClosed.id (U2.{u}.obj Y.val.1)) ≫
        MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Y.val.1) (U2.{u}.obj Y.val.1) =
        (ρ_ _).hom ≫ geomLiftIncl X Y.val := by
      calc
        (geomLiftIncl X Y.val ⊗ₘ MonoidalClosed.id (U2.{u}.obj Y.val.1)) ≫
            MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Y.val.1) (U2.{u}.obj Y.val.1)
          = (geomLiftIncl X Y.val ▷ 𝟙_ SSet.{u + 2}) ≫
              ((ihom (U2.{u}.obj X)).obj (U2.{u}.obj Y.val.1) ◁
                MonoidalClosed.id (U2.{u}.obj Y.val.1)) ≫
              MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Y.val.1) (U2.{u}.obj Y.val.1) := by
            rw [tensorHom_def, Category.assoc]
        _ = (geomLiftIncl X Y.val ▷ 𝟙_ SSet.{u + 2}) ≫ (ρ_ _).hom := by rw [hrid]
        _ = (ρ_ _).hom ≫ geomLiftIncl X Y.val :=
            rightUnitor_naturality (geomLiftIncl X Y.val)
    have hR : uncurry (MonoidalClosed.id (U2.{u}.obj (geometricMorphisms X Y.val.1 : SSet.{u + 1}))) ≫
        geomLiftIncl X Y.val = (ρ_ _).hom ≫ geomLiftIncl X Y.val := by
      rw [MonoidalClosed.id, uncurry_curry]
    exact hL.trans hR.symm
  map_comp Y Z W := by
    apply (cancel_mono (catInfinity.homInclusion (thetaSimplicialObj X Y) (thetaSimplicialObj X W))).1
    apply uncurry_injective
    apply (cancel_mono (geomLiftIncl X W.val)).1
    rw [Category.assoc, uncurry_natural_left, Category.assoc,
      thetaSimplicialMap_homInclusion_uncurry, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, rTopHomLift_comp]
    rw [Category.assoc, catInfinity.eComp_homInclusion, ← Category.assoc,
      tensorHom_comp_tensorHom, uncurry_natural_left, Category.assoc]
    have h1 := thetaSimplicialMap_homInclusion_uncurry X Z W
    have h2 := thetaSimplicialMap_homInclusion_uncurry X Y Z
    have hassoc : ((ihom (U2.{u}.obj X)).obj (U2.{u}.obj Y.val.1) ◁
        MonoidalClosed.comp (U2.{u}.obj Y.val.1) (U2.{u}.obj Z.val.1) (U2.{u}.obj W.val.1)) ≫
        MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Y.val.1) (U2.{u}.obj W.val.1) =
        (α_ _ _ _).inv ≫
        (MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Y.val.1) (U2.{u}.obj Z.val.1) ▷ _) ≫
        MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Z.val.1) (U2.{u}.obj W.val.1) :=
      (@e_assoc SSet.{u + 2} _ _ SSet.{u + 2} (MonoidalClosed.enrichedCategorySelf SSet.{u + 2})
        (U2.{u}.obj X) (U2.{u}.obj Y.val.1) (U2.{u}.obj Z.val.1) (U2.{u}.obj W.val.1)).symm
    calc
      (geomLiftIncl X Y.val ⊗ₘ
          (rTopHomLift Y Z ⊗ₘ rTopHomLift Z W) ≫
            MonoidalClosed.comp (U2.{u}.obj Y.val.1) (U2.{u}.obj Z.val.1) (U2.{u}.obj W.val.1)) ≫
          MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Y.val.1) (U2.{u}.obj W.val.1)
        = (geomLiftIncl X Y.val ⊗ₘ (rTopHomLift Y Z ⊗ₘ rTopHomLift Z W)) ≫
            ((ihom (U2.{u}.obj X)).obj (U2.{u}.obj Y.val.1) ◁
              MonoidalClosed.comp (U2.{u}.obj Y.val.1) (U2.{u}.obj Z.val.1) (U2.{u}.obj W.val.1)) ≫
            MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Y.val.1) (U2.{u}.obj W.val.1) := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
      _ = (geomLiftIncl X Y.val ⊗ₘ (rTopHomLift Y Z ⊗ₘ rTopHomLift Z W)) ≫
            (α_ _ _ _).inv ≫
            (MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Y.val.1) (U2.{u}.obj Z.val.1) ▷ _) ≫
            MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Z.val.1) (U2.{u}.obj W.val.1) := by
          rw [hassoc]
      _ = (α_ _ _ _).inv ≫
            (((geomLiftIncl X Y.val ⊗ₘ rTopHomLift Y Z) ≫
              MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Y.val.1) (U2.{u}.obj Z.val.1)) ▷
              (Z ⟶[SSet.{u + 2}] W)) ≫
            ((ihom (U2.{u}.obj X)).obj (U2.{u}.obj Z.val.1) ◁ rTopHomLift Z W) ≫
            MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Z.val.1) (U2.{u}.obj W.val.1) := by
          rw [associator_inv_naturality_assoc, tensorHom_def, Category.assoc,
            ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, whisker_exchange_assoc]
      _ = (α_ _ _ _).inv ≫
            (uncurry (thetaSimplicialMap X Y Z ≫ catInfinity.homInclusion _ _) ▷
              (Z ⟶[SSet.{u + 2}] W)) ≫
            (geomLiftIncl X Z.val ⊗ₘ rTopHomLift Z W) ≫
            MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj Z.val.1) (U2.{u}.obj W.val.1) := by
          rw [← h2, comp_whiskerRight_assoc, ← tensorHom_def_assoc]; rfl
      _ = (α_ _ _ _).inv ≫
            (uncurry (thetaSimplicialMap X Y Z ≫ catInfinity.homInclusion _ _) ▷
              (Z ⟶[SSet.{u + 2}] W)) ≫
            uncurry (thetaSimplicialMap X Z W ≫ catInfinity.homInclusion _ _) ≫
            geomLiftIncl X W.val := by
          rw [← h1]
      _ = (catInfinity.lift (thetaSimplicialObj X Y) ◁
            ((thetaSimplicialMap X Y Z ≫ catInfinity.homInclusion _ _) ⊗ₘ
              (thetaSimplicialMap X Z W ≫ catInfinity.homInclusion _ _))) ≫
          uncurry (MonoidalClosed.comp
            (catInfinity.lift (thetaSimplicialObj X Y))
            (catInfinity.lift (thetaSimplicialObj X Z))
            (catInfinity.lift (thetaSimplicialObj X W))) ≫
          geomLiftIncl X W.val := by
          rw [MonoidalClosed.comp_eq, uncurry_curry, MonoidalClosed.compTranspose_eq, Category.assoc,
            Category.assoc]
          simp only [← Category.assoc]
          congr 1

/-- **The functor `θ_X : RTop → Cat̂_∞` of HTT Remark 6.3.4.10**, obtained as the coherent nerve
of the simplicial functor `thetaSimplicial X : RTop_Δ → Cat̂_∞^Δ`. -/
@[expose] def theta (X : SSet.{u + 1}) [X.Quasicategory] :
    (rTop.{u} : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
  rTopNerveIso.{u}.inv ≫ simplicialNerveFunctor.map (thetaSimplicial X)

/-! ### Section 2: Corrected `Fun(Cᵒᵖ, X)` corepresentability for small `C` -/

/-- The corrected corepresenting functor ∞-topos `Fun(Cᵒᵖ, X)` for an ∞-topos `X` and a small
quasicategory `C`. -/
@[expose] def functorToposOp (X : SSet.{u + 1}) (C : SSet.{u}) : SSet.{u + 1} :=
  (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).obj X

/-- For any ∞-topos `X` and small quasicategory `C`, `Fun(Cᵒᵖ, X)` is an ∞-topos
(via `FilteredDiagonalBaseChange.isInfinityTopos_functorSimplicialSet_ulift`). -/
theorem isInfinityTopos_functorToposOp {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (C : SSet.{u}) [C.Quasicategory] :
    IsInfinityTopos.{u, u + 1} (functorToposOp X C) := by
  let : C.op.Quasicategory := quasicategory_op
  exact FilteredDiagonalBaseChange.isInfinityTopos_functorSimplicialSet_ulift hX C.op

/-- Canonical isomorphism `(U1.obj C)ᵒᵖ ≅ U1.obj Cᵒᵖ`. -/
@[expose] def uliftOpIso1 (C : SSet.{u}) :
    ((SSet.uliftFunctor.{u + 1, u}).obj C).op ≅ (SSet.uliftFunctor.{u + 1, u}).obj C.op :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ULift.up (SSet.opObjEquiv.symm (SSet.opObjEquiv x).down)
      invFun := fun x ↦ SSet.opObjEquiv.symm (ULift.up (SSet.opObjEquiv x.down))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl })
    (by intro _ _ _; rfl)

private theorem preservesSmallColimits_evalAtVertex_of_topos {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (J : SSet.{u + 1}) (s : J _⦋0⦌) :
    PresheafUniversalProperty.PreservesSmallColimits.{u} (evalAtVertex s X) := by
  let : X.Quasicategory := hX.quasicategory
  intro K _ q hq
  have hpt : ∀ a : J _⦋0⦌, ∃ c' : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c' =
        (simplicialRightConeDiagram.app K ≫ q) ≫ evalAtVertex a X ∧ IsColimitDiagram c' := fun a ↦
    hX.admitsSmallColimits (K := K) ((simplicialRightConeDiagram.app K ≫ q) ≫ evalAtVertex a X)
  exact (isColimitDiagram_functorSimplicialSet_iff q hpt).1 hq s

private theorem finite_op_of_finite {K : SSet.{u + 1}} [K.Finite] : K.op.Finite :=
  ⟨Finite.of_injective _ (SSet.N.opEquiv (X := K)).injective⟩

private theorem functorSimplicialSetVertexEquiv_eq_lift_uncurry {T A B : SSet.{u + 1}}
    (f : T ⟶ (ihom A).obj B) (t : T _⦋0⦌) :
    functorSimplicialSetVertexEquiv A B (f.app (op ⦋0⦌) t) =
      lift (𝟙 A) (SSet.const t) ≫ uncurry f := by
  have h1 : SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) t) = SSet.yonedaEquiv.symm t ≫ f := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  apply (functorSimplicialSetVertexEquiv A B).symm.injective
  rw [Equiv.symm_apply_apply, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  apply SSet.yonedaEquiv.symm.injective
  rw [h1]
  apply uncurry_injective
  rw [uncurry_natural_left]
  have hfv : uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B
      (lift (𝟙 A) (SSet.const t) ≫ uncurry f))) =
      fst A (Δ[0] : SSet.{u + 1}) ≫ lift (𝟙 A) (SSet.const t) ≫ uncurry f := by
    have hEq := functionSpaceVertexEquiv_curry_fst_aux (lift (𝟙 A) (SSet.const t) ≫ uncurry f)
    rw [hEq, Equiv.symm_apply_apply, uncurry_curry]
  rw [hfv, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, CartesianMonoidalCategory.lift_snd]
    have hconst : (SSet.const t : A ⟶ T) = stdSimplex.isTerminalObj₀.from A ≫ SSet.yonedaEquiv.symm t := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [hconst, ← Category.assoc]
    exact congrArg (· ≫ SSet.yonedaEquiv.symm t) (stdSimplex.isTerminalObj₀.hom_ext _ _)
where
  functionSpaceVertexEquiv_curry_fst_aux {A B : SSet.{u + 1}} (g : A ⟶ B) :
      functionSpaceVertexEquiv A B g = SSet.yonedaEquiv (curry (fst A (Δ[0] : SSet.{u + 1}) ≫ g)) := by
    simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
      Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curry',
      ← curry_natural_left, CartesianMonoidalCategory.rightUnitor_hom,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]

private theorem exists_finiteLimit_of_op {X K : SSet.{u + 1}} [X.Quasicategory] [K.Finite]
    (hXfin : AdmitsFiniteColimits X.op) (d : K ⟶ X) :
    ∃ c : simplicialLeftCone K ⟶ X,
      simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram c := by
  let : K.op.Finite := finite_op_of_finite
  obtain ⟨r, hr, hrc⟩ := hXfin K.op (SSet.opFunctor.map d)
  let : SSet.opFunctor.{u + 1}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let c : simplicialLeftCone K ⟶ X :=
    SSet.opFunctor.preimage ((simplicialLeftConeOpIso K).hom ≫ r)
  have hop : oppositeLimitConeDiagram c = r := by
    change (simplicialLeftConeOpIso K).inv ≫ SSet.opFunctor.map c = r
    rw [SSet.opFunctor.map_preimage, Iso.inv_hom_id_assoc]
  refine ⟨c, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite c).2 (hop.symm ▸ hrc)⟩
  apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
  rw [Functor.map_comp]
  change SSet.opFunctor.map (simplicialLeftConeDiagram.app K) ≫ SSet.opFunctor.map c =
    SSet.opFunctor.map d
  have h1 : SSet.opFunctor.map (simplicialLeftConeDiagram.app K) =
      simplicialRightConeDiagram.app K.op ≫ (simplicialLeftConeOpIso K).inv := by
    rw [simplicialLeftConeOpIso_inv_diagram]
  rw [h1, Category.assoc]
  change simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram c = _
  rw [hop]
  exact hr

/-- Every evaluation functor `ev_s : Fun(Cᵒᵖ, X) ⟶ X` is an algebraic morphism (left exact and
admits a right adjoint). -/
theorem isAlgebraicMorphismMap_evalAtVertex {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (C : SSet.{u}) [C.Quasicategory]
    (s : ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌) :
    IsAlgebraicMorphismMap (evalAtVertex s X) := by
  let hA := isInfinityTopos_functorToposOp hX C
  let : X.Quasicategory := hX.quasicategory
  let : (functorToposOp X C).Quasicategory := hA.quasicategory
  have hCol : PresheafAmbient.PreservesSmallColimits.{u} (evalAtVertex s X) :=
    preservesSmallColimits_evalAtVertex_of_topos hX ((SSet.uliftFunctor.{u + 1, u}).obj C.op) s
  have hLex : IsLeftExact (evalAtVertex s X) := by
    have hXfin : AdmitsFiniteColimits X.op := hX.admitsFiniteColimits_op
    exact (isLeftExact_iff_preservesFiniteLimitDiagrams hA.admitsFiniteColimits_op
      (evalAtVertex s X)).2 fun K _ q hq ↦
      (isLimitDiagram_functor_iff q fun a ↦
        exists_finiteLimit_of_op (K := K) hXfin ((simplicialLeftConeDiagram.app K ≫ q) ≫
          evalAtVertex a X)).1 hq s
  exact ⟨hA.exists_rightAdjoint hX hCol, hLex⟩

/-- The evaluation family `ev : (C↑)ᵒᵖ ⟶ Fun^*(Fun(Cᵒᵖ, X), X)`. -/
def functorToposOpEvalAlg {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (C : SSet.{u}) [C.Quasicategory] :
    ((SSet.uliftFunctor.{u + 1, u}).obj C).op ⟶
      (algebraicMorphisms (functorToposOp X C) X : SSet.{u + 1}) :=
  let J := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let raw : ((SSet.uliftFunctor.{u + 1, u}).obj C).op ⟶
      (ihom (functorToposOp X C)).obj X :=
    curry ((functorToposOp X C ◁ (uliftOpIso1 C).hom) ≫
      (β_ ((ihom J).obj X) J).hom ≫ (ihom.ev J).app X)
  have hRange : Subcomplex.range raw ≤ algebraicMorphisms (functorToposOp X C) X := by
    apply range_le_fullSubcategory_of_vertices
    intro c
    have hev : functorSimplicialSetVertexEquiv (functorToposOp X C) X (raw.app (op ⦋0⦌) c) =
        evalAtVertex ((uliftOpIso1 C).hom.app (op ⦋0⦌) c) X := by
      rw [functorSimplicialSetVertexEquiv_eq_lift_uncurry raw c]
      dsimp only [raw]
      rw [uncurry_curry]
      dsimp only [evalAtVertex, PointwiseIsomorphisms.evaluation]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
    change IsAlgebraicMorphismMap
      (functorSimplicialSetVertexEquiv (functorToposOp X C) X (raw.app (op ⦋0⦌) c))
    rw [hev]
    exact isAlgebraicMorphismMap_evalAtVertex hX C _
  Subcomplex.lift raw hRange

/-- The evaluation family `functorToposOpEvalAlg` followed by the inclusion
`algebraicMorphisms ↪ (ihom _).obj _` is the curried evaluation map. -/
theorem functorToposOpEvalAlg_ι {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (C : SSet.{u}) [C.Quasicategory] :
    functorToposOpEvalAlg hX C ≫ (algebraicMorphisms (functorToposOp X C) X).ι =
      curry ((functorToposOp X C ◁ (uliftOpIso1 C).hom) ≫
        (β_ ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).obj X)
          ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).hom ≫
        (ihom.ev ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).app X) :=
  Subcomplex.lift_ι _ _

/-- Precomposition in geometric morphisms: given `r : K ⟶ Fun_*(X, M)`, induces
`Fun_*(M, Y) ⟶ Fun(K, Fun_*(X, Y))` sending `g` to `c ↦ r(c) ≫ g`. -/
@[expose] def geometricPrecomposition {K X M : SSet.{u}}
    (r : K ⟶ (geometricMorphisms X M : SSet.{u})) (Y : SSet.{u}) :
    (geometricMorphisms M Y : SSet.{u}) ⟶
      functorSimplicialSet K (geometricMorphisms X Y : SSet.{u}) :=
  let raw : K ⊗ (geometricMorphisms M Y : SSet.{u}) ⟶ functorSimplicialSet X Y :=
    lift (fst K _ ≫ r ≫ (geometricMorphisms X M).ι)
      (snd K _ ≫ (geometricMorphisms M Y).ι) ≫ internalComp X M Y
  have hRange : Subcomplex.range raw ≤ geometricMorphisms X Y := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨k, g⟩
    have hraw : raw.app (op ⦋0⦌) (k, g) =
        (internalComp X M Y).app (op ⦋0⦌) ((r.app (op ⦋0⦌) k).val, g.val) := by
      let p : (Δ[0] : SSet.{u}) ⟶ K ⊗ (geometricMorphisms M Y : SSet.{u}) :=
        lift (SSet.yonedaEquiv.symm k) (SSet.yonedaEquiv.symm g)
      have hp : SSet.yonedaEquiv p = (k, g) := yonedaEquiv_lift_symm k g
      have h1 : p ≫ lift (fst K _ ≫ r ≫ (geometricMorphisms X M).ι)
          (snd K _ ≫ (geometricMorphisms M Y).ι) =
          lift (SSet.yonedaEquiv.symm (r.app (op ⦋0⦌) k).val)
            (SSet.yonedaEquiv.symm g.val) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
            CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
            CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
      calc
        raw.app (op ⦋0⦌) (k, g) = SSet.yonedaEquiv (p ≫ raw) := by
          rw [SSet.yonedaEquiv_comp, hp]
        _ = SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm (r.app (op ⦋0⦌) k).val)
              (SSet.yonedaEquiv.symm g.val) ≫ internalComp X M Y) := by
            dsimp only [raw]; rw [← Category.assoc, h1]
        _ = (internalComp X M Y).app (op ⦋0⦌) ((r.app (op ⦋0⦌) k).val, g.val) := by
            rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_symm]; rfl
    change IsGeometricPushforward (functorSimplicialSetVertexEquiv X Y (raw.app (op ⦋0⦌) (k, g)))
    rw [hraw, internalComp_vertex]
    exact (isGeometricPushforward_geometricVertexFunctor (r.app (op ⦋0⦌) k)).comp
      (isGeometricPushforward_geometricVertexFunctor g)
  curry (Subcomplex.lift raw hRange)

/-- Postcomposition in algebraic morphisms: given `eL : K ⟶ Fun^*(M, X)`, induces
`Fun^*(Y, M) ⟶ Fun(K, Fun^*(Y, X))` sending `f` to `c ↦ f ≫ eL(c)`. -/
@[expose] def algebraicPostcomposition {K M X : SSet.{u}}
    (eL : K ⟶ (algebraicMorphisms M X : SSet.{u})) (Y : SSet.{u}) :
    (algebraicMorphisms Y M : SSet.{u}) ⟶
      functorSimplicialSet K (algebraicMorphisms Y X : SSet.{u}) :=
  let raw : K ⊗ (algebraicMorphisms Y M : SSet.{u}) ⟶ functorSimplicialSet Y X :=
    lift (snd K _ ≫ (algebraicMorphisms Y M).ι)
      (fst K _ ≫ eL ≫ (algebraicMorphisms M X).ι) ≫ internalComp Y M X
  have hRange : Subcomplex.range raw ≤ algebraicMorphisms Y X := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨k, f⟩
    have hraw : raw.app (op ⦋0⦌) (k, f) =
        (internalComp Y M X).app (op ⦋0⦌) (f.val, (eL.app (op ⦋0⦌) k).val) := by
      let p : (Δ[0] : SSet.{u}) ⟶ K ⊗ (algebraicMorphisms Y M : SSet.{u}) :=
        lift (SSet.yonedaEquiv.symm k) (SSet.yonedaEquiv.symm f)
      have hp : SSet.yonedaEquiv p = (k, f) := yonedaEquiv_lift_symm k f
      have h1 : p ≫ lift (snd K _ ≫ (algebraicMorphisms Y M).ι)
          (fst K _ ≫ eL ≫ (algebraicMorphisms M X).ι) =
          lift (SSet.yonedaEquiv.symm f.val)
            (SSet.yonedaEquiv.symm (eL.app (op ⦋0⦌) k).val) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
            CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
            CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
      calc
        raw.app (op ⦋0⦌) (k, f) = SSet.yonedaEquiv (p ≫ raw) := by
          rw [SSet.yonedaEquiv_comp, hp]
        _ = SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm f.val)
              (SSet.yonedaEquiv.symm (eL.app (op ⦋0⦌) k).val) ≫ internalComp Y M X) := by
            dsimp only [raw]; rw [← Category.assoc, h1]
        _ = (internalComp Y M X).app (op ⦋0⦌) (f.val, (eL.app (op ⦋0⦌) k).val) := by
            rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_symm]
    change IsAlgebraicMorphismMap (functorSimplicialSetVertexEquiv Y X (raw.app (op ⦋0⦌) (k, f)))
    rw [hraw, internalComp_vertex]
    exact (isAlgebraicMorphismMap_algebraicVertexFunctor f).comp
      (isAlgebraicMorphismMap_algebraicVertexFunctor (eL.app (op ⦋0⦌) k))
  curry (Subcomplex.lift raw hRange)

/-- The canonical factor-exchange isomorphism `Fun(Y, Fun(J, X)) ≅ Fun(J, Fun(Y, X))`. -/
private def swapCurryingIso (Y J X : SSet.{u + 1}) :
    (ihom Y).obj ((ihom J).obj X) ≅ (ihom J).obj ((ihom Y).obj X) where
  hom := curry (curry (((α_ J Y ((ihom Y).obj ((ihom J).obj X))).symm ≪≫
    ((β_ J Y) ⊗ᵢ Iso.refl _) ≪≫ α_ Y J _).inv ≫
    uncurry (uncurry (𝟙 ((ihom Y).obj ((ihom J).obj X))))))
  inv := curry (curry (((α_ J Y ((ihom J).obj ((ihom Y).obj X))).symm ≪≫
    ((β_ J Y) ⊗ᵢ Iso.refl _) ≪≫ α_ Y J _).hom ≫
    uncurry (uncurry (𝟙 ((ihom J).obj ((ihom Y).obj X))))))
  hom_inv_id := by
    apply uncurry_injective; apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry]
    have hnat : ∀ (T U : SSet.{u + 1}) (k : T ⟶ U),
        (J ◁ (Y ◁ k)) ≫ ((α_ J Y U).symm ≪≫ ((β_ J Y) ⊗ᵢ Iso.refl U) ≪≫ α_ Y J U).hom =
        ((α_ J Y T).symm ≪≫ ((β_ J Y) ⊗ᵢ Iso.refl T) ≪≫ α_ Y J T).hom ≫ (Y ◁ (J ◁ k)) := by
      intro T U k
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hnat, Category.assoc]
    have h1 : ∀ {A : SSet.{u + 1}} (f : A ⟶ (ihom J).obj ((ihom Y).obj X)),
        (Y ◁ (J ◁ f)) ≫ uncurry (uncurry (𝟙 ((ihom J).obj ((ihom Y).obj X)))) =
        uncurry (uncurry f) := by
      intro A f
      rw [← uncurry_natural_left, ← uncurry_natural_left, Category.comp_id]
    rw [h1, uncurry_curry, uncurry_curry, Iso.hom_inv_id_assoc]
  inv_hom_id := by
    apply uncurry_injective; apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry]
    have hnat : ∀ (T U : SSet.{u + 1}) (k : T ⟶ U),
        (Y ◁ (J ◁ k)) ≫ ((α_ J Y U).symm ≪≫ ((β_ J Y) ⊗ᵢ Iso.refl U) ≪≫ α_ Y J U).inv =
        ((α_ J Y T).symm ≪≫ ((β_ J Y) ⊗ᵢ Iso.refl T) ≪≫ α_ Y J T).inv ≫ (J ◁ (Y ◁ k)) := by
      intro T U k
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hnat, Category.assoc]
    have h1 : ∀ {A : SSet.{u + 1}} (f : A ⟶ (ihom Y).obj ((ihom J).obj X)),
        (J ◁ (Y ◁ f)) ≫ uncurry (uncurry (𝟙 ((ihom Y).obj ((ihom J).obj X)))) =
        uncurry (uncurry f) := by
      intro A f
      rw [← uncurry_natural_left, ← uncurry_natural_left, Category.comp_id]
    rw [h1, uncurry_curry, uncurry_curry, Iso.inv_hom_id_assoc]

/-- A functor `f : Y ⟶ Fun(Cᵒᵖ, X)` between ∞-topoi is an algebraic morphism if and only if
every evaluation `f ≫ evalAtVertex s X : Y ⟶ X` is an algebraic morphism. -/
theorem isAlgebraicMorphismMap_functorToposOp_iff {X Y : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y)
    (C : SSet.{u}) [C.Quasicategory] (f : Y ⟶ functorToposOp X C) :
    IsAlgebraicMorphismMap f ↔
      ∀ s : ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌,
        IsAlgebraicMorphismMap (f ≫ evalAtVertex s X) := by
  let hA := isInfinityTopos_functorToposOp hX C
  let : X.Quasicategory := hX.quasicategory
  let : Y.Quasicategory := hY.quasicategory
  let : (functorToposOp X C).Quasicategory := hA.quasicategory
  constructor
  · intro hf s
    exact hf.comp (isAlgebraicMorphismMap_evalAtVertex hX C s)
  · intro hall
    have hXfin : AdmitsFiniteColimits X.op := hX.admitsFiniteColimits_op
    have hLex : IsLeftExact f := by
      exact (isLeftExact_iff_preservesFiniteLimitDiagrams hY.admitsFiniteColimits_op f).2
        fun K _ q hq ↦ by
        refine (isLimitDiagram_functor_iff (q ≫ f) fun a ↦
          exists_finiteLimit_of_op (K := K) hXfin ((simplicialLeftConeDiagram.app K ≫ q ≫ f) ≫
            evalAtVertex a X)).2 fun a ↦ ?_
        rw [Category.assoc]
        exact (hall a).2.preservesFiniteLimits K q hq
    have hCol : PresheafAmbient.PreservesSmallColimits.{u} f := by
      intro K _ q hq
      have hpt : ∀ a : ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌,
          ∃ c' : simplicialRightCone K ⟶ X,
            simplicialRightConeDiagram.app K ≫ c' =
              (simplicialRightConeDiagram.app K ≫ q ≫ f) ≫ evalAtVertex a X ∧
                IsColimitDiagram c' := fun a ↦
        hX.admitsSmallColimits (K := K)
          ((simplicialRightConeDiagram.app K ≫ q ≫ f) ≫ evalAtVertex a X)
      refine (isColimitDiagram_functorSimplicialSet_iff (q ≫ f) hpt).2 fun a ↦ ?_
      rw [Category.assoc]
      obtain ⟨g, hadj⟩ := (hall a).1
      exact preservesSmallColimits_of_isQuasicategoryLeftAdjoint hadj q hq
    exact ⟨hY.exists_rightAdjoint hA hCol, hLex⟩

/-- **Restricted currying isomorphism on algebraic morphisms.** Postcomposition with the
evaluation family `functorToposOpEvalAlg hX C : (C↑)ᵒᵖ ⟶ Fun^*(Fun(Cᵒᵖ, X), X)` is an
isomorphism `Fun^*(Y, Fun(Cᵒᵖ, X)) ≅ Fun((C↑)ᵒᵖ, Fun^*(Y, X))` for every ∞-topos `Y`. -/
theorem isIso_algebraicPostcomposition_evalAlg {X Y : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y)
    (C : SSet.{u}) [C.Quasicategory] :
    IsIso (algebraicPostcomposition (functorToposOpEvalAlg hX C) Y) := by
  let J := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let K := ((SSet.uliftFunctor.{u + 1, u}).obj C).op
  let eOp : K ≅ J := uliftOpIso1 C
  let ePre : (ihom J).obj ((ihom Y).obj X) ≅ (ihom K).obj ((ihom Y).obj X) :=
    { hom := (pre eOp.hom).app ((ihom Y).obj X)
      inv := (pre eOp.inv).app ((ihom Y).obj X)
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, eOp.inv_hom_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, eOp.hom_inv_id, pre_id]; rfl }
  let eAmb : (ihom Y).obj ((ihom J).obj X) ≅ (ihom K).obj ((ihom Y).obj X) :=
    swapCurryingIso Y J X ≪≫ ePre
  have hComm : algebraicPostcomposition (functorToposOpEvalAlg hX C) Y ≫
      (ihom K).map (algebraicMorphisms Y X).ι =
      (algebraicMorphisms Y ((ihom J).obj X)).ι ≫ eAmb.hom := by
    apply uncurry_injective
    apply uncurry_injective
    have hev_ι : functorToposOpEvalAlg hX C ≫ (algebraicMorphisms ((ihom J).obj X) X).ι =
        curry ((((ihom J).obj X) ◁ eOp.hom) ≫ (β_ ((ihom J).obj X) J).hom ≫ (ihom.ev J).app X) :=
      Subcomplex.lift_ι _ _
    have hLHS : uncurry (uncurry (algebraicPostcomposition (functorToposOpEvalAlg hX C) Y ≫
        (ihom K).map (algebraicMorphisms Y X).ι)) =
        lift (lift (fst Y (K ⊗ (algebraicMorphisms Y ((ihom J).obj X) : SSet.{u + 1})))
          (snd Y _ ≫ snd K _ ≫ (algebraicMorphisms Y ((ihom J).obj X)).ι) ≫
            (ihom.ev Y).app ((ihom J).obj X))
          (snd Y _ ≫ fst K _ ≫ eOp.hom) ≫ (β_ ((ihom J).obj X) J).hom ≫ (ihom.ev J).app X := by
      dsimp only [algebraicPostcomposition, functorSimplicialSet, functorToposOp, K]
      rw [uncurry_natural_right, uncurry_curry, Subcomplex.lift_ι, uncurry_natural_left]
      dsimp only [internalComp]
      rw [uncurry_curry]
      have h1 : Y ◁ lift (snd K _ ≫ (algebraicMorphisms Y ((ihom J).obj X)).ι)
              (fst K _ ≫ functorToposOpEvalAlg hX C ≫ (algebraicMorphisms ((ihom J).obj X) X).ι) ≫
            lift (lift (fst Y _) (snd Y _ ≫ fst _ _) ≫ (ihom.ev Y).app ((ihom J).obj X))
              (snd Y _ ≫ snd _ _) ≫ (ihom.ev ((ihom J).obj X)).app X =
          lift (lift (fst Y _) (snd Y _ ≫ snd K _ ≫ (algebraicMorphisms Y ((ihom J).obj X)).ι) ≫
              (ihom.ev Y).app ((ihom J).obj X))
            (snd Y _ ≫ fst K _ ≫ functorToposOpEvalAlg hX C ≫
              (algebraicMorphisms ((ihom J).obj X) X).ι) ≫
            (ihom.ev ((ihom J).obj X)).app X := by
        rw [← Category.assoc]
        congr 1
      rw [h1, ← Category.assoc _ (functorToposOpEvalAlg hX C),
        Category.assoc _ _ (algebraicMorphisms ((ihom J).obj X) X).ι, hev_ι]
      have hfactor : lift
            (lift (fst Y (K ⊗ (algebraicMorphisms Y ((ihom J).obj X) : SSet.{u + 1})))
              (snd Y _ ≫ snd K _ ≫ (algebraicMorphisms Y ((ihom J).obj X)).ι) ≫
                (ihom.ev Y).app ((ihom J).obj X))
            (snd Y _ ≫ fst K _ ≫ curry ((((ihom J).obj X) ◁ eOp.hom) ≫
              (β_ ((ihom J).obj X) J).hom ≫ (ihom.ev J).app X)) ≫
            (ihom.ev ((ihom J).obj X)).app X =
          lift (lift (fst Y _) (snd Y _ ≫ snd K _ ≫ (algebraicMorphisms Y ((ihom J).obj X)).ι) ≫
              (ihom.ev Y).app ((ihom J).obj X))
            (snd Y _ ≫ fst K _) ≫
            uncurry (curry ((((ihom J).obj X) ◁ eOp.hom) ≫
              (β_ ((ihom J).obj X) J).hom ≫ (ihom.ev J).app X)) := by
        rw [uncurry_eq, ← Category.assoc]
        exact congrArg (· ≫ (ihom.ev ((ihom J).obj X)).app X) (by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl)
      rw [hfactor, uncurry_curry]
      have hmid : lift (lift (fst Y (K ⊗ (algebraicMorphisms Y ((ihom J).obj X) : SSet.{u + 1})))
            (snd Y _ ≫ snd K _ ≫ (algebraicMorphisms Y ((ihom J).obj X)).ι) ≫
              (ihom.ev Y).app ((ihom J).obj X))
          (snd Y _ ≫ fst K _) ≫ (((ihom J).obj X) ◁ eOp.hom) =
          lift (lift (fst Y (K ⊗ (algebraicMorphisms Y ((ihom J).obj X) : SSet.{u + 1})))
            (snd Y _ ≫ snd K _ ≫ (algebraicMorphisms Y ((ihom J).obj X)).ι) ≫
              (ihom.ev Y).app ((ihom J).obj X))
          (snd Y _ ≫ fst K _ ≫ eOp.hom) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      simpa only [Category.assoc] using
        congrArg (· ≫ (β_ ((ihom J).obj X) J).hom ≫ (ihom.ev J).app X) hmid
    have hRHS : uncurry (uncurry ((algebraicMorphisms Y ((ihom J).obj X)).ι ≫ eAmb.hom)) =
        lift (lift (fst Y (K ⊗ (algebraicMorphisms Y ((ihom J).obj X) : SSet.{u + 1})))
          (snd Y _ ≫ snd K _ ≫ (algebraicMorphisms Y ((ihom J).obj X)).ι) ≫
            (ihom.ev Y).app ((ihom J).obj X))
          (snd Y _ ≫ fst K _ ≫ eOp.hom) ≫ (β_ ((ihom J).obj X) J).hom ≫ (ihom.ev J).app X := by
      dsimp only [eAmb, ePre, swapCurryingIso, Iso.trans_hom]
      have hinner : uncurry (uncurry ((algebraicMorphisms Y ((ihom J).obj X)).ι ≫
          curry (curry (((α_ J Y ((ihom Y).obj ((ihom J).obj X))).symm ≪≫
            ((β_ J Y) ⊗ᵢ Iso.refl _) ≪≫ α_ Y J _).inv ≫
            uncurry (uncurry (𝟙 ((ihom Y).obj ((ihom J).obj X)))))) ≫
          (pre eOp.hom).app ((ihom Y).obj X))) =
          (Y ◁ (K ◁ (algebraicMorphisms Y ((ihom J).obj X)).ι)) ≫
          (Y ◁ (K ◁ curry (curry (((α_ J Y ((ihom Y).obj ((ihom J).obj X))).symm ≪≫
            ((β_ J Y) ⊗ᵢ Iso.refl _) ≪≫ α_ Y J _).inv ≫
            uncurry (uncurry (𝟙 ((ihom Y).obj ((ihom J).obj X)))))))) ≫
          (Y ◁ (eOp.hom ▷ (ihom J).obj ((ihom Y).obj X))) ≫
          (Y ◁ (ihom.ev J).app ((ihom Y).obj X)) ≫ (ihom.ev Y).app X := by
        rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_left,
          ← Category.id_comp ((pre eOp.hom).app ((ihom Y).obj X)), uncurry_pre_app,
          uncurry_natural_left, uncurry_natural_left, uncurry_id_eq_ev,
          uncurry_id_eq_ev]
        conv_lhs => rw [uncurry_eq]
        rfl
      rw [hinner]
      have hcomm : (Y ◁ (K ◁ (algebraicMorphisms Y ((ihom J).obj X)).ι)) ≫
          (Y ◁ (K ◁ curry (curry (((α_ J Y ((ihom Y).obj ((ihom J).obj X))).symm ≪≫
            ((β_ J Y) ⊗ᵢ Iso.refl _) ≪≫ α_ Y J _).inv ≫
            uncurry (uncurry (𝟙 ((ihom Y).obj ((ihom J).obj X)))))))) ≫
          (Y ◁ (eOp.hom ▷ (ihom J).obj ((ihom Y).obj X))) =
          (Y ◁ (eOp.hom ▷ (algebraicMorphisms Y ((ihom J).obj X) : SSet.{u + 1}))) ≫
          (Y ◁ (J ◁ (algebraicMorphisms Y ((ihom J).obj X)).ι)) ≫
          (Y ◁ (J ◁ curry (curry (((α_ J Y ((ihom Y).obj ((ihom J).obj X))).symm ≪≫
            ((β_ J Y) ⊗ᵢ Iso.refl _) ≪≫ α_ Y J _).inv ≫
            uncurry (uncurry (𝟙 ((ihom Y).obj ((ihom J).obj X)))))))) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      have hstep : (Y ◁ (J ◁ curry (curry (((α_ J Y ((ihom Y).obj ((ihom J).obj X))).symm ≪≫
            ((β_ J Y) ⊗ᵢ Iso.refl _) ≪≫ α_ Y J _).inv ≫
            uncurry (uncurry (𝟙 ((ihom Y).obj ((ihom J).obj X)))))))) ≫
          (Y ◁ (ihom.ev J).app ((ihom Y).obj X)) ≫ (ihom.ev Y).app X =
          ((α_ J Y ((ihom Y).obj ((ihom J).obj X))).symm ≪≫
            ((β_ J Y) ⊗ᵢ Iso.refl _) ≪≫ α_ Y J _).inv ≫
          (J ◁ (ihom.ev Y).app ((ihom J).obj X)) ≫ (ihom.ev J).app X := by
        have hu1 : (Y ◁ (J ◁ curry (curry (((α_ J Y ((ihom Y).obj ((ihom J).obj X))).symm ≪≫
              ((β_ J Y) ⊗ᵢ Iso.refl _) ≪≫ α_ Y J _).inv ≫
              uncurry (uncurry (𝟙 ((ihom Y).obj ((ihom J).obj X)))))))) ≫
            (Y ◁ (ihom.ev J).app ((ihom Y).obj X)) ≫ (ihom.ev Y).app X =
            uncurry (uncurry (curry (curry (((α_ J Y ((ihom Y).obj ((ihom J).obj X))).symm ≪≫
              ((β_ J Y) ⊗ᵢ Iso.refl _) ≪≫ α_ Y J _).inv ≫
              uncurry (uncurry (𝟙 ((ihom Y).obj ((ihom J).obj X)))))))) := by
          conv_rhs => rw [uncurry_eq, uncurry_eq, whiskerLeft_comp, Category.assoc]
        rw [hu1, uncurry_curry, uncurry_curry, uncurry_id_eq_ev, uncurry_eq]
      calc _ = ((Y ◁ (K ◁ (algebraicMorphisms Y ((ihom J).obj X)).ι)) ≫
            (Y ◁ (K ◁ curry (curry (((α_ J Y ((ihom Y).obj ((ihom J).obj X))).symm ≪≫
              ((β_ J Y) ⊗ᵢ Iso.refl _) ≪≫ α_ Y J _).inv ≫
              uncurry (uncurry (𝟙 ((ihom Y).obj ((ihom J).obj X)))))))) ≫
            (Y ◁ (eOp.hom ▷ (ihom J).obj ((ihom Y).obj X)))) ≫
            (Y ◁ (ihom.ev J).app ((ihom Y).obj X)) ≫ (ihom.ev Y).app X := by
              simp only [Category.assoc]
        _ = (Y ◁ (eOp.hom ▷ (algebraicMorphisms Y ((ihom J).obj X) : SSet.{u + 1}))) ≫
            (Y ◁ (J ◁ (algebraicMorphisms Y ((ihom J).obj X)).ι)) ≫
            ((Y ◁ (J ◁ curry (curry (((α_ J Y ((ihom Y).obj ((ihom J).obj X))).symm ≪≫
              ((β_ J Y) ⊗ᵢ Iso.refl _) ≪≫ α_ Y J _).inv ≫
              uncurry (uncurry (𝟙 ((ihom Y).obj ((ihom J).obj X)))))))) ≫
            (Y ◁ (ihom.ev J).app ((ihom Y).obj X)) ≫ (ihom.ev Y).app X) := by
              rw [hcomm]; simp only [Category.assoc]
        _ = (Y ◁ (eOp.hom ▷ (algebraicMorphisms Y ((ihom J).obj X) : SSet.{u + 1}))) ≫
            (Y ◁ (J ◁ (algebraicMorphisms Y ((ihom J).obj X)).ι)) ≫
            ((α_ J Y ((ihom Y).obj ((ihom J).obj X))).symm ≪≫
              ((β_ J Y) ⊗ᵢ Iso.refl _) ≪≫ α_ Y J _).inv ≫
            (J ◁ (ihom.ev Y).app ((ihom J).obj X)) ≫ (ihom.ev J).app X := by rw [hstep]
        _ = _ := by
          have hlift : (Y ◁ (eOp.hom ▷ (algebraicMorphisms Y ((ihom J).obj X) : SSet.{u + 1}))) ≫
              (Y ◁ (J ◁ (algebraicMorphisms Y ((ihom J).obj X)).ι)) ≫
              ((α_ J Y ((ihom Y).obj ((ihom J).obj X))).symm ≪≫
                ((β_ J Y) ⊗ᵢ Iso.refl _) ≪≫ α_ Y J _).inv ≫
              (J ◁ (ihom.ev Y).app ((ihom J).obj X)) =
              lift (lift (fst Y (K ⊗ (algebraicMorphisms Y ((ihom J).obj X) : SSet.{u + 1})))
                (snd Y _ ≫ snd K _ ≫ (algebraicMorphisms Y ((ihom J).obj X)).ι) ≫
                  (ihom.ev Y).app ((ihom J).obj X))
                (snd Y _ ≫ fst K _ ≫ eOp.hom) ≫ (β_ ((ihom J).obj X) J).hom := by
            apply CartesianMonoidalCategory.hom_ext
            · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
            · dsimp only [Functor.id_obj]
              rw [Category.assoc, Category.assoc, Category.assoc,
                CartesianMonoidalCategory.whiskerLeft_snd,
                Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
                CartesianMonoidalCategory.lift_fst]
              have hinner' : (Y ◁ (eOp.hom ▷ (algebraicMorphisms Y ((ihom J).obj X) : SSet.{u + 1}))) ≫
                  (Y ◁ (J ◁ (algebraicMorphisms Y ((ihom J).obj X)).ι)) ≫
                  ((α_ J Y ((ihom Y).obj ((ihom J).obj X))).symm ≪≫
                    ((β_ J Y) ⊗ᵢ Iso.refl _) ≪≫ α_ Y J _).inv ≫
                  snd J (Y ⊗ ((ihom Y).obj ((ihom J).obj X))) =
                  lift (fst Y (K ⊗ (algebraicMorphisms Y ((ihom J).obj X) : SSet.{u + 1})))
                    (snd Y _ ≫ snd K _ ≫ (algebraicMorphisms Y ((ihom J).obj X)).ι) := by
                apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
              simpa only [Category.assoc] using
                congrArg (· ≫ (ihom.ev Y).app ((ihom J).obj X)) hinner'
          simpa only [Category.assoc] using congrArg (· ≫ (ihom.ev J).app X) hlift
    exact hLHS.trans hRHS.symm
  let invRaw : (ihom K).obj (algebraicMorphisms Y X : SSet.{u + 1}) ⟶ (ihom Y).obj ((ihom J).obj X) :=
    (ihom K).map (algebraicMorphisms Y X).ι ≫ eAmb.inv
  have hInvRange : Subcomplex.range invRaw ≤ algebraicMorphisms Y ((ihom J).obj X) := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    let f : Y ⟶ (ihom J).obj X := functorSimplicialSetVertexEquiv Y ((ihom J).obj X) (invRaw.app (op ⦋0⦌) v)
    change IsAlgebraicMorphismMap f
    refine (isAlgebraicMorphismMap_functorToposOp_iff hX hY C f).2 fun s ↦ ?_
    let k : K _⦋0⦌ := eOp.inv.app (op ⦋0⦌) s
    let g_v : K ⟶ (algebraicMorphisms Y X : SSet.{u + 1}) :=
      functorSimplicialSetVertexEquiv K (algebraicMorphisms Y X : SSet.{u + 1}) v
    have hfeq : f ≫ evalAtVertex s X = algebraicVertexFunctor (g_v.app (op ⦋0⦌) k) := by
      have h2 : f = lift (𝟙 Y) (SSet.const v) ≫ (Y ◁ invRaw) ≫ (ihom.ev Y).app ((ihom J).obj X) := by
        dsimp only [f]
        rw [functorSimplicialSetVertexEquiv_eq_lift_uncurry invRaw v, uncurry_eq]
      have h3 : algebraicVertexFunctor (g_v.app (op ⦋0⦌) k) =
          lift (𝟙 Y) (lift (SSet.const k) (SSet.const v)) ≫
          (Y ◁ (K ◁ (ihom K).map (algebraicMorphisms Y X).ι)) ≫
          (Y ◁ (ihom.ev K).app ((ihom Y).obj X)) ≫ (ihom.ev Y).app X := by
        have hgv : g_v = lift (𝟙 K) (SSet.const v) ≫ (ihom.ev K).app _ := by
          have := functorSimplicialSetVertexEquiv_eq_lift_uncurry
            (𝟙 ((ihom K).obj (algebraicMorphisms Y X : SSet.{u + 1}))) v
          simpa only [NatTrans.id_app, ConcreteCategory.id_apply, uncurry_id_eq_ev] using this
        have hgk : algebraicVertexFunctor (g_v.app (op ⦋0⦌) k) =
            lift (𝟙 Y) (SSet.const k) ≫ uncurry (g_v ≫ (algebraicMorphisms Y X).ι) :=
          functorSimplicialSetVertexEquiv_eq_lift_uncurry (g_v ≫ (algebraicMorphisms Y X).ι) k
        rw [hgk, uncurry_eq, hgv, Category.assoc]
        have hev_nat : (ihom.ev K).app (algebraicMorphisms Y X : SSet.{u + 1}) ≫
            (algebraicMorphisms Y X).ι =
            (K ◁ (ihom K).map (algebraicMorphisms Y X).ι) ≫ (ihom.ev K).app ((ihom Y).obj X) :=
          (ihom.ev K).naturality (algebraicMorphisms Y X).ι
        rw [hev_nat, ← Category.assoc, whiskerLeft_comp, whiskerLeft_comp]
        have hhead3 : lift (𝟙 Y) (SSet.const k) ≫ (Y ◁ lift (𝟙 K) (SSet.const v)) =
            lift (𝟙 Y) (lift (SSet.const k) (SSet.const v)) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · apply CartesianMonoidalCategory.hom_ext
            · simp
            · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
        simpa only [Category.assoc] using
          congrArg (· ≫ (Y ◁ (K ◁ (ihom K).map (algebraicMorphisms Y X).ι)) ≫
            (Y ◁ (ihom.ev K).app ((ihom Y).obj X)) ≫ (ihom.ev Y).app X) hhead3
      rw [h2, h3]
      dsimp only [evalAtVertex, PointwiseIsomorphisms.evaluation, invRaw, functorSimplicialSet]
      have hinv_ev : (Y ◁ eAmb.inv) ≫ (ihom.ev Y).app ((ihom J).obj X) ≫
          lift (SSet.const s) (𝟙 ((ihom J).obj X)) ≫ (ihom.ev J).app X =
          lift (fst Y _) (lift (SSet.const k) (snd Y _)) ≫
          (Y ◁ (ihom.ev K).app ((ihom Y).obj X)) ≫ (ihom.ev Y).app X := by
        have hcomp : lift (SSet.const s) (𝟙 (Y ⊗ (ihom K).obj ((ihom Y).obj X))) ≫
            (J ◁ (Y ◁ eAmb.inv)) ≫ (J ◁ (ihom.ev Y).app ((ihom J).obj X)) ≫ (ihom.ev J).app X =
            (Y ◁ eAmb.inv) ≫ (ihom.ev Y).app ((ihom J).obj X) ≫
              lift (SSet.const s) (𝟙 ((ihom J).obj X)) ≫ (ihom.ev J).app X := by
          have hsq : lift (SSet.const s) (𝟙 (Y ⊗ (ihom K).obj ((ihom Y).obj X))) ≫
              (J ◁ ((Y ◁ eAmb.inv) ≫ (ihom.ev Y).app ((ihom J).obj X))) =
              ((Y ◁ eAmb.inv) ≫ (ihom.ev Y).app ((ihom J).obj X)) ≫
                lift (SSet.const s) (𝟙 ((ihom J).obj X)) := by
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
          simpa only [whiskerLeft_comp, Category.assoc] using congrArg (· ≫ (ihom.ev J).app X) hsq
        rw [← hcomp]
        have hu : (J ◁ (Y ◁ eAmb.inv)) ≫ (J ◁ (ihom.ev Y).app ((ihom J).obj X)) ≫
              (ihom.ev J).app X =
            ((α_ J Y _).symm ≪≫ ((β_ J Y) ⊗ᵢ Iso.refl _) ≪≫ α_ Y J _).hom ≫
            (Y ◁ (eOp.inv ▷ _)) ≫ (Y ◁ (ihom.ev K).app ((ihom Y).obj X)) ≫ (ihom.ev Y).app X := by
          have h1' : (J ◁ (Y ◁ eAmb.inv)) ≫ (J ◁ (ihom.ev Y).app ((ihom J).obj X)) ≫
                (ihom.ev J).app X =
              uncurry (uncurry eAmb.inv) := by
            rw [uncurry_eq, uncurry_eq, whiskerLeft_comp, Category.assoc]
          rw [h1']
          dsimp only [eAmb, ePre, swapCurryingIso, Iso.trans_inv]
          rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry]
          have hnat : (J ◁ (Y ◁ (pre eOp.inv).app ((ihom Y).obj X))) ≫
              ((α_ J Y _).symm ≪≫ ((β_ J Y) ⊗ᵢ Iso.refl _) ≪≫ α_ Y J _).hom =
              ((α_ J Y _).symm ≪≫ ((β_ J Y) ⊗ᵢ Iso.refl _) ≪≫ α_ Y J _).hom ≫
              (Y ◁ (J ◁ (pre eOp.inv).app ((ihom Y).obj X))) := by
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
          rw [← Category.assoc, hnat, Category.assoc]
          congr 1
        rw [hu]
        have hhead : lift (SSet.const s) (𝟙 (Y ⊗ (ihom K).obj ((ihom Y).obj X))) ≫
            ((α_ J Y _).symm ≪≫ ((β_ J Y) ⊗ᵢ Iso.refl _) ≪≫ α_ Y J _).hom ≫
            (Y ◁ (eOp.inv ▷ _)) =
            lift (fst Y _) (lift (SSet.const k) (snd Y _)) := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
          refine Prod.ext rfl (Prod.ext ?_ rfl)
          exact (ConcreteCategory.congr_hom
            (eOp.inv.naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op) s).symm
        simpa only [Category.assoc] using
          congrArg (· ≫ (Y ◁ (ihom.ev K).app ((ihom Y).obj X)) ≫ (ihom.ev Y).app X) hhead
      rw [whiskerLeft_comp, Category.assoc, Category.assoc, Category.assoc]
      have hstep : (Y ◁ eAmb.inv) ≫ (ihom.ev Y).app ((ihom J).obj X) ≫
          lift (SSet.const s) (𝟙 ((ihom J).obj X)) ≫ (ihom.ev J).app X =
          lift (fst Y ((ihom K).obj ((ihom Y).obj X)))
            (lift (SSet.const k) (snd Y ((ihom K).obj ((ihom Y).obj X)))) ≫
          (Y ◁ (ihom.ev K).app ((ihom Y).obj X)) ≫ (ihom.ev Y).app X := hinv_ev
      rw [hstep]
      have hfin : lift (𝟙 Y) (SSet.const v) ≫
          (Y ◁ (ihom K).map (algebraicMorphisms Y X).ι) ≫
          lift (fst Y ((ihom K).obj ((ihom Y).obj X)))
            (lift (SSet.const k) (snd Y ((ihom K).obj ((ihom Y).obj X)))) =
          lift (𝟙 Y) (lift (SSet.const k) (SSet.const v)) ≫
          (Y ◁ (K ◁ (ihom K).map (algebraicMorphisms Y X).ι)) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      simpa only [Category.assoc] using
        congrArg (· ≫ (Y ◁ (ihom.ev K).app ((ihom Y).obj X)) ≫ (ihom.ev Y).app X) hfin
    rw [hfeq]
    exact isAlgebraicMorphismMap_algebraicVertexFunctor (g_v.app (op ⦋0⦌) k)
  let invMap : functorSimplicialSet K (algebraicMorphisms Y X : SSet.{u + 1}) ⟶
      (algebraicMorphisms Y ((ihom J).obj X) : SSet.{u + 1}) :=
    Subcomplex.lift invRaw hInvRange
  have hMonoK : Mono ((ihom K).map (algebraicMorphisms Y X).ι) := inferInstance
  refine ⟨⟨invMap, ?_, ?_⟩⟩
  · apply (cancel_mono (algebraicMorphisms Y ((ihom J).obj X)).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    dsimp only [invRaw]
    rw [← Category.assoc, hComm, Category.assoc, eAmb.hom_inv_id]
    exact Category.comp_id _
  · apply (cancel_mono ((ihom K).map (algebraicMorphisms Y X).ι)).1
    rw [Category.assoc, hComm, ← Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    dsimp only [invRaw]
    rw [Category.assoc, eAmb.inv_hom_id]
    exact Category.comp_id _

/-! ### Section 2b: Adjoint duality square for precomposition and corepresentability of `e_C ∘ θ_X` -/

private theorem two_maps_same_leftEndpoint_homotopic {Z X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory]
    {q₁ q₂ : Z ⟶ Paired X Y} (h : q₁ ≫ leftEndpoint X Y = q₂ ≫ leftEndpoint X Y) :
    AreHomotopic (q₁ ≫ rightEndpoint X Y) (q₂ ≫ rightEndpoint X Y) := by
  let : (FunRight Y X : SSet.{u}).op.Quasicategory := rightQuasicategory
  let J := SSet.coherentIso.{u}
  let i : Z ⨿ Z ⟶ Z ⊗ J :=
    coprod.desc (lift (𝟙 Z) (SSet.const SSet.coherentIso.x₀))
      (lift (𝟙 Z) (SSet.const SSet.coherentIso.x₁))
  have hi : Mono i := mono_coprod_desc_const_endpoints Z J coherentIso_x₀_ne_x₁
  have hsq : CommSq (coprod.desc q₁ q₂) i (leftEndpoint X Y)
      (fst Z J ≫ q₁ ≫ leftEndpoint X Y) := by
    refine ⟨?_⟩
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, coprod.inl_desc_assoc, CartesianMonoidalCategory.lift_fst_assoc,
        Category.id_comp]
    · rw [coprod.inr_desc_assoc, coprod.inr_desc_assoc, CartesianMonoidalCategory.lift_fst_assoc,
        Category.id_comp, h]
  obtain ⟨L⟩ := (TwistedAttachment.endpointFibrations.1 i hi).sq_hasLift hsq |>.exists_lift
  let : J.KanComplex := coherentIso_kanComplex
  refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2
    ⟨L.l ≫ rightEndpoint X Y, ?_, ?_⟩
  · have hl := congrArg (coprod.inl ≫ ·) L.fac_left
    simp only [i, coprod.inl_desc_assoc, coprod.inl_desc] at hl
    rw [← Category.assoc, hl]
  · have hr := congrArg (coprod.inr ≫ ·) L.fac_left
    simp only [i, coprod.inr_desc_assoc, coprod.inr_desc] at hr
    rw [← Category.assoc, hr]

/-- Explicit opposite-exponential isomorphism `(Fun(A, D))ᵒᵖ ≅ Fun(Aᵒᵖ, Dᵒᵖ)`. -/
private def opFunIso (A D : SSet.{u}) :
    ((ihom A).obj D).op ≅ (ihom A.op).obj D.op := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let hom : ((ihom A).obj D).op ⟶ (ihom A.op).obj D.op :=
    curry (SSet.opFunctor.preimage ((opTensorIso A.op ((ihom A).obj D).op).hom ≫
      ((SSet.opFunctorCompOpFunctorIso.app A).hom ⊗ₘ
        (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj D)).hom) ≫
      (ihom.ev A).app D ≫ (SSet.opFunctorCompOpFunctorIso.app D).inv))
  have hEv : SSet.opFunctor.map (uncurry hom) ≫
      (SSet.opFunctorCompOpFunctorIso.app D).hom =
      (opTensorIso A.op ((ihom A).obj D).op).hom ≫
      ((SSet.opFunctorCompOpFunctorIso.app A).hom ⊗ₘ
        (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj D)).hom) ≫
      (ihom.ev A).app D := by
    dsimp only [hom]
    rw [uncurry_curry, SSet.opFunctor.map_preimage, Category.assoc, Category.assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hIso : IsIso hom := by
    apply isIso_of_yoneda_map_bijective
    intro T
    let E : (T ⟶ ((ihom A).obj D).op) ≃ (T ⟶ (ihom A.op).obj D.op) :=
      { toFun := fun f ↦ f ≫ hom
        invFun := fun g ↦
          let g' : A ⊗ T.op ⟶ D :=
            ((SSet.opFunctorCompOpFunctorIso.app A).inv ▷ T.op) ≫
              (opTensorIso A.op T).inv ≫ SSet.opFunctor.map (uncurry g) ≫
              (SSet.opFunctorCompOpFunctorIso.app D).hom
          SSet.opFunctor.preimage
            (curry g' ≫ (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj D)).inv)
        left_inv := fun f ↦ by
          apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
          change SSet.opFunctor.map (SSet.opFunctor.preimage _) = SSet.opFunctor.map f
          rw [SSet.opFunctor.map_preimage]
          apply (cancel_mono (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj D)).hom).1
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          apply uncurry_injective
          rw [uncurry_curry, uncurry_eq, whiskerLeft_comp, Category.assoc]
          have h1 : SSet.opFunctor.map (uncurry (f ≫ hom)) ≫
              (SSet.opFunctorCompOpFunctorIso.app D).hom =
              SSet.opFunctor.map (A.op ◁ f) ≫
              (opTensorIso A.op ((ihom A).obj D).op).hom ≫
              ((SSet.opFunctorCompOpFunctorIso.app A).hom ⊗ₘ
                (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj D)).hom) ≫
              (ihom.ev A).app D := by
            rw [uncurry_natural_left, SSet.opFunctor.map_comp, Category.assoc, hEv]
          have h2 : A.op ◁ f ≫ A.op ◁ hom ≫ (ihom.ev A.op).app D.op = uncurry (f ≫ hom) := by
            rw [uncurry_natural_left, uncurry_eq]
          rw [h2, h1]
          have hpre : ((SSet.opFunctorCompOpFunctorIso.app A).inv ▷ T.op) ≫
              (opTensorIso A.op T).inv ≫ SSet.opFunctor.map (A.op ◁ f) ≫
              (opTensorIso A.op ((ihom A).obj D).op).hom ≫
              ((SSet.opFunctorCompOpFunctorIso.app A).hom ⊗ₘ
                (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj D)).hom) =
              (A ◁ SSet.opFunctor.map f) ≫
              (A ◁ (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj D)).hom) := by
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
          have hRHS_unc : uncurry (SSet.opFunctor.map f ≫
              (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj D)).hom) =
              (A ◁ SSet.opFunctor.map f) ≫
              (A ◁ (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj D)).hom) ≫
              (ihom.ev A).app D := by
            rw [uncurry_eq, whiskerLeft_comp, Category.assoc]
          rw [hRHS_unc]
          simpa only [Category.assoc] using congrArg (· ≫ (ihom.ev A).app D) hpre
        right_inv := fun g ↦ by
          apply uncurry_injective
          apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
          apply (cancel_mono (SSet.opFunctorCompOpFunctorIso.app D).hom).1
          let g' : A ⊗ T.op ⟶ D :=
            ((SSet.opFunctorCompOpFunctorIso.app A).inv ▷ T.op) ≫
              (opTensorIso A.op T).inv ≫ SSet.opFunctor.map (uncurry g) ≫
              (SSet.opFunctorCompOpFunctorIso.app D).hom
          change SSet.opFunctor.map (uncurry (SSet.opFunctor.preimage
              (curry g' ≫ (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj D)).inv) ≫ hom)) ≫ _ = _
          rw [uncurry_natural_left, SSet.opFunctor.map_comp, Category.assoc, hEv]
          have hp : SSet.opFunctor.map (SSet.opFunctor.preimage
              (curry g' ≫ (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj D)).inv)) ≫
              (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj D)).hom = curry g' := by
            rw [SSet.opFunctor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          have hnat : SSet.opFunctor.map (A.op ◁ SSet.opFunctor.preimage
                (curry g' ≫ (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj D)).inv)) ≫
              (opTensorIso A.op ((ihom A).obj D).op).hom ≫
              ((SSet.opFunctorCompOpFunctorIso.app A).hom ⊗ₘ
                (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj D)).hom) =
              (opTensorIso A.op T).hom ≫
              ((SSet.opFunctorCompOpFunctorIso.app A).hom ▷ T.op) ≫ (A ◁ curry g') := by
            apply CartesianMonoidalCategory.hom_ext
            · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
            · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
              exact ConcreteCategory.congr_hom (NatTrans.congr_app hp d) x.2
          have hnat_ev := congrArg (· ≫ (ihom.ev A).app D) hnat
          simp only [Category.assoc] at hnat_ev
          rw [hnat_ev, ← uncurry_eq, uncurry_curry]
          have hcancel : (opTensorIso A.op T).hom ≫
              ((SSet.opFunctorCompOpFunctorIso.app A).hom ▷ T.op) ≫
              ((SSet.opFunctorCompOpFunctorIso.app A).inv ▷ T.op) ≫
              (opTensorIso A.op T).inv = 𝟙 _ := by
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
          change _ = SSet.opFunctor.map (uncurry g) ≫ (SSet.opFunctorCompOpFunctorIso.app D).hom
          simpa only [g', Category.assoc, Category.id_comp] using
            congrArg (· ≫ SSet.opFunctor.map (uncurry g) ≫
              (SSet.opFunctorCompOpFunctorIso.app D).hom) hcancel }
    exact E.bijective
  exact asIso hom

private theorem opFunIso_hom_ev (A D : SSet.{u}) :
    SSet.opFunctor.map (uncurry (opFunIso A D).hom) ≫
      (SSet.opFunctorCompOpFunctorIso.app D).hom =
      (opTensorIso A.op (functorSimplicialSet A D).op).hom ≫
      ((SSet.opFunctorCompOpFunctorIso.app A).hom ⊗ₘ
        (SSet.opFunctorCompOpFunctorIso.app (functorSimplicialSet A D)).hom) ≫
      (ihom.ev A).app D := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  dsimp only [opFunIso, asIso_hom, functorSimplicialSet]
  rw [uncurry_curry, SSet.opFunctor.map_preimage, Category.assoc, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option maxHeartbeats 1600000 in
/-- **The precomposition/postcomposition duality square.** For a paired family
`e : K ⟶ Fun_*(X, A)` and `eL : Kᵒᵖ ⟶ Fun^*(A, X)` witnessed by `p : Kᵒᵖ ⟶ Paired A X`,
geometric precomposition with `e` on `Fun_*(A, Y)` corresponds under the adjoint duality
antiequivalences `ΦYA`, `ΦYX` to algebraic postcomposition with `eL` on `Fun^*(Y, A)`. -/
private theorem areHomotopic_geometricPrecomposition_algebraicPostcomposition
    {K A X Y : SSet.{u}} [A.Quasicategory] [X.Quasicategory] [Y.Quasicategory]
    (e : K ⟶ (geometricMorphisms X A : SSet.{u}))
    (eL : K.op ⟶ (algebraicMorphisms A X : SSet.{u}))
    (p : K.op ⟶ Paired A X)
    (hpL : p ≫ leftEndpoint A X = eL ≫ algebraicToFunLeft A X)
    (hpR : p ≫ rightEndpoint A X = SSet.opFunctor.map (e ≫ geometricToFunRight X A))
    (sYA : (FunLeft Y A : SSet.{u}) ⟶ Paired Y A) (hsYA : sYA ≫ leftEndpoint Y A = 𝟙 _)
    (ΦYA : (algebraicMorphisms Y A : SSet.{u}) ⟶ (geometricMorphisms A Y : SSet.{u}).op)
    (hΦYA : ΦYA ≫ SSet.opFunctor.map (geometricToFunRight A Y) =
      algebraicToFunLeft Y A ≫ sYA ≫ rightEndpoint Y A)
    (sYX : (FunLeft Y X : SSet.{u}) ⟶ Paired Y X) (hsYX : sYX ≫ leftEndpoint Y X = 𝟙 _)
    (ΦYX : (algebraicMorphisms Y X : SSet.{u}) ⟶ (geometricMorphisms X Y : SSet.{u}).op)
    (hΦYX : ΦYX ≫ SSet.opFunctor.map (geometricToFunRight X Y) =
      algebraicToFunLeft Y X ≫ sYX ≫ rightEndpoint Y X) :
    AreHomotopic
      (ΦYA ≫ SSet.opFunctor.map (geometricPrecomposition e Y) ≫
        (opFunIso K (geometricMorphisms X Y : SSet.{u})).hom)
      (algebraicPostcomposition eL Y ≫ (ihom K.op).map ΦYX) := by
  let : (algebraicMorphisms Y A : SSet.{u}).Quasicategory := algebraicMorphisms_quasicategory Y A
  let : (algebraicMorphisms Y X : SSet.{u}).Quasicategory := algebraicMorphisms_quasicategory Y X
  let : (geometricMorphisms A Y : SSet.{u}).Quasicategory := geometricMorphisms_quasicategory A Y
  let : (geometricMorphisms X Y : SSet.{u}).Quasicategory := geometricMorphisms_quasicategory X Y
  let : (geometricMorphisms A Y : SSet.{u}).op.Quasicategory := HigherToposTheory.quasicategory_op
  let : (geometricMorphisms X Y : SSet.{u}).op.Quasicategory := HigherToposTheory.quasicategory_op
  let : (functorSimplicialSet K.op (algebraicMorphisms Y X : SSet.{u})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet K.op (geometricMorphisms X Y : SSet.{u}).op).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet K (geometricMorphisms X Y : SSet.{u})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet K (geometricMorphisms X Y : SSet.{u})).op.Quasicategory :=
    HigherToposTheory.quasicategory_op
  -- Compose `algebraicToFunLeft Y A ≫ sYA : Fun^*(Y, A) ⟶ Paired Y A` with `p : K.op ⟶ Paired A X`
  obtain ⟨q₀, hq₀L, hq₀R⟩ := exists_composePaired (algebraicToFunLeft Y A ≫ sYA) p
  let q : K.op ⊗ (algebraicMorphisms Y A : SSet.{u}) ⟶ Paired Y X :=
    (β_ K.op (algebraicMorphisms Y A : SSet.{u})).hom ≫ q₀
  let q' : K.op ⊗ (algebraicMorphisms Y A : SSet.{u}) ⟶ Paired Y X :=
    uncurry (algebraicPostcomposition eL Y) ≫ algebraicToFunLeft Y X ≫ sYX
  have hSameLeft : q ≫ leftEndpoint Y X = q' ≫ leftEndpoint Y X := by
    apply (cancel_mono (FunLeft Y X).ι).1
    rw [Category.assoc, Category.assoc, hq₀L]
    have hq'L : q' ≫ leftEndpoint Y X ≫ (FunLeft Y X).ι =
        uncurry (algebraicPostcomposition eL Y) ≫ (algebraicMorphisms Y X).ι := by
      simp only [q', Category.assoc]
      rw [← Category.assoc sYX, hsYX, Category.id_comp, algebraicToFunLeft_ι]
    rw [Category.assoc q', hq'L]
    unfold algebraicPostcomposition
    rw [uncurry_curry, Subcomplex.lift_ι, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.braiding_hom_fst_assoc]
      rw [← Category.assoc sYA, hsYA, Category.id_comp, algebraicToFunLeft_ι]
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.braiding_hom_snd_assoc]
      rw [← Category.assoc p, hpL, Category.assoc, algebraicToFunLeft_ι]
  have hHomRight : AreHomotopic (q ≫ rightEndpoint Y X) (q' ≫ rightEndpoint Y X) :=
    two_maps_same_leftEndpoint_homotopic hSameLeft
  let topRoute : (algebraicMorphisms Y A : SSet.{u}) ⟶
      functorSimplicialSet K.op (geometricMorphisms X Y : SSet.{u}).op :=
    algebraicPostcomposition eL Y ≫ (ihom K.op).map ΦYX
  let botRoute : (algebraicMorphisms Y A : SSet.{u}) ⟶
      functorSimplicialSet K.op (geometricMorphisms X Y : SSet.{u}).op :=
    ΦYA ≫ SSet.opFunctor.map (geometricPrecomposition e Y) ≫
      (opFunIso K (geometricMorphisms X Y : SSet.{u})).hom
  have hq'_right : q' ≫ rightEndpoint Y X =
      uncurry topRoute ≫ SSet.opFunctor.map (geometricToFunRight X Y) := by
    simp only [q', topRoute, Category.assoc, hΦYX, uncurry_natural_right]
  have hq_right : q ≫ rightEndpoint Y X =
      uncurry botRoute ≫ SSet.opFunctor.map (geometricToFunRight X Y) := by
    let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
    apply (cancel_mono ((SSet.opFunctorCompOpFunctorIso.app (FunRight X Y : SSet.{u})).hom ≫
      (FunRight X Y).ι)).1
    have hLHS : SSet.opFunctor.map (q ≫ rightEndpoint Y X) ≫
        (SSet.opFunctorCompOpFunctorIso.app (FunRight X Y : SSet.{u})).hom ≫ (FunRight X Y).ι =
        (opTensorIso K.op (algebraicMorphisms Y A : SSet.{u})).hom ≫
        lift (X := functorSimplicialSet X A) (Y := functorSimplicialSet A Y)
          (fst K.op.op (algebraicMorphisms Y A : SSet.{u}).op ≫
            (SSet.opFunctorCompOpFunctorIso.app K).hom ≫ e ≫ (geometricMorphisms X A).ι)
          (snd K.op.op (algebraicMorphisms Y A : SSet.{u}).op ≫
            SSet.opFunctor.map ΦYA ≫ (SSet.opFunctorCompOpFunctorIso.app _).hom ≫
            (geometricMorphisms A Y).ι) ≫
        internalComp X A Y := by
      dsimp only [q]
      rw [Category.assoc, SSet.opFunctor.map_comp, Category.assoc, hq₀R]
      have hbraid : SSet.opFunctor.map (β_ K.op (algebraicMorphisms Y A : SSet.{u})).hom ≫
          (opTensorIso (algebraicMorphisms Y A : SSet.{u}) K.op).hom =
          (opTensorIso K.op (algebraicMorphisms Y A : SSet.{u})).hom ≫
          (β_ K.op.op (algebraicMorphisms Y A : SSet.{u}).op).hom := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      rw [← Category.assoc (SSet.opFunctor.map (β_ _ _).hom), hbraid, Category.assoc, Category.assoc]
      congr 1
      rw [← Category.assoc (β_ _ _).hom]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.braiding_hom_snd_assoc]
        congr 1
        rw [hpR]
        have hnat := SSet.opFunctorCompOpFunctorIso.hom.naturality (e ≫ geometricToFunRight X A)
        change SSet.opFunctor.map (SSet.opFunctor.map (e ≫ geometricToFunRight X A)) ≫
          (SSet.opFunctorCompOpFunctorIso.app (FunRight X A : SSet.{u})).hom =
          (SSet.opFunctorCompOpFunctorIso.app K).hom ≫ e ≫ geometricToFunRight X A at hnat
        rw [← Category.assoc _ (SSet.opFunctorCompOpFunctorIso.app _).hom, hnat,
          Category.assoc, Category.assoc, geometricToFunRight_ι]
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.braiding_hom_fst_assoc]
        congr 1
        rw [← hΦYA, SSet.opFunctor.map_comp, Category.assoc]
        have hnat := SSet.opFunctorCompOpFunctorIso.hom.naturality (geometricToFunRight A Y)
        change SSet.opFunctor.map (SSet.opFunctor.map (geometricToFunRight A Y)) ≫
          (SSet.opFunctorCompOpFunctorIso.app (FunRight A Y : SSet.{u})).hom =
          (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms A Y : SSet.{u})).hom ≫
            geometricToFunRight A Y at hnat
        rw [← Category.assoc _ (SSet.opFunctorCompOpFunctorIso.app _).hom, hnat,
          Category.assoc, geometricToFunRight_ι]
    have hRHS : SSet.opFunctor.map (uncurry botRoute ≫ SSet.opFunctor.map (geometricToFunRight X Y)) ≫
        (SSet.opFunctorCompOpFunctorIso.app (FunRight X Y : SSet.{u})).hom ≫ (FunRight X Y).ι =
        (opTensorIso K.op (algebraicMorphisms Y A : SSet.{u})).hom ≫
        lift (X := functorSimplicialSet X A) (Y := functorSimplicialSet A Y)
          (fst K.op.op (algebraicMorphisms Y A : SSet.{u}).op ≫
            (SSet.opFunctorCompOpFunctorIso.app K).hom ≫ e ≫ (geometricMorphisms X A).ι)
          (snd K.op.op (algebraicMorphisms Y A : SSet.{u}).op ≫
            SSet.opFunctor.map ΦYA ≫ (SSet.opFunctorCompOpFunctorIso.app _).hom ≫
            (geometricMorphisms A Y).ι) ≫
        internalComp X A Y := by
      let eOp := opFunIso K (geometricMorphisms X Y : SSet.{u})
      have hEv := opFunIso_hom_ev K (geometricMorphisms X Y : SSet.{u})
      have hNatG := SSet.opFunctorCompOpFunctorIso.hom.naturality (geometricToFunRight X Y)
      change SSet.opFunctor.map (SSet.opFunctor.map (geometricToFunRight X Y)) ≫
        (SSet.opFunctorCompOpFunctorIso.app (FunRight X Y : SSet.{u})).hom =
        (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms X Y : SSet.{u})).hom ≫
          geometricToFunRight X Y at hNatG
      rw [SSet.opFunctor.map_comp, Category.assoc,
        ← Category.assoc _ (SSet.opFunctorCompOpFunctorIso.app _).hom, hNatG, Category.assoc,
        geometricToFunRight_ι]
      simp only [botRoute, uncurry_natural_left, SSet.opFunctor.map_comp, Category.assoc]
      rw [← Category.assoc (SSet.opFunctor.map (uncurry eOp.hom)), hEv]
      have hNatPre := SSet.opFunctorCompOpFunctorIso.hom.naturality (geometricPrecomposition e Y)
      change SSet.opFunctor.map (SSet.opFunctor.map (geometricPrecomposition e Y)) ≫
        (SSet.opFunctorCompOpFunctorIso.app (functorSimplicialSet K (geometricMorphisms X Y : SSet.{u}))).hom =
        (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms A Y : SSet.{u})).hom ≫
          geometricPrecomposition e Y at hNatPre
      have hComm : SSet.opFunctor.map (K.op ◁ ΦYA) ≫
          SSet.opFunctor.map (K.op ◁ SSet.opFunctor.map (geometricPrecomposition e Y)) ≫
          (opTensorIso K.op (functorSimplicialSet K (geometricMorphisms X Y : SSet.{u})).op).hom ≫
          ((SSet.opFunctorCompOpFunctorIso.app K).hom ⊗ₘ
            (SSet.opFunctorCompOpFunctorIso.app (functorSimplicialSet K (geometricMorphisms X Y : SSet.{u}))).hom) =
          (opTensorIso K.op (algebraicMorphisms Y A : SSet.{u})).hom ≫
          ((SSet.opFunctorCompOpFunctorIso.app K).hom ⊗ₘ
            (SSet.opFunctor.map ΦYA ≫ (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms A Y : SSet.{u})).hom)) ≫
          (K ◁ geometricPrecomposition e Y) := by
        apply CartesianMonoidalCategory.hom_ext
        · dsimp only [Functor.id_obj]
          rw [Category.assoc, Category.assoc, Category.assoc,
            CartesianMonoidalCategory.tensorHom_fst, opTensorIso,
            CartesianMonoidalCategory.lift_fst_assoc, ← SSet.opFunctor.map_comp_assoc,
            ← SSet.opFunctor.map_comp_assoc, Category.assoc,
            CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.whiskerLeft_fst,
            Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
            CartesianMonoidalCategory.tensorHom_fst, opTensorIso,
            CartesianMonoidalCategory.lift_fst_assoc]
        · dsimp only [Functor.id_obj]
          rw [Category.assoc, Category.assoc, Category.assoc,
            CartesianMonoidalCategory.tensorHom_snd, opTensorIso,
            CartesianMonoidalCategory.lift_snd_assoc, ← SSet.opFunctor.map_comp_assoc,
            ← SSet.opFunctor.map_comp_assoc, Category.assoc,
            CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc _ (snd _ _),
            CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc,
            SSet.opFunctor.map_comp_assoc, SSet.opFunctor.map_comp_assoc, hNatPre,
            Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
            CartesianMonoidalCategory.tensorHom_snd_assoc, opTensorIso,
            CartesianMonoidalCategory.lift_snd_assoc, Category.assoc]
      have hLHS' : SSet.opFunctor.map (K.op ◁ ΦYA) ≫
          SSet.opFunctor.map (K.op ◁ SSet.opFunctor.map (geometricPrecomposition e Y)) ≫
          ((opTensorIso K.op (functorSimplicialSet K (geometricMorphisms X Y : SSet.{u})).op).hom ≫
            ((SSet.opFunctorCompOpFunctorIso.app K).hom ⊗ₘ
              (SSet.opFunctorCompOpFunctorIso.app (functorSimplicialSet K (geometricMorphisms X Y : SSet.{u}))).hom) ≫
            (ihom.ev K).app (geometricMorphisms X Y : SSet.{u})) ≫
          (geometricMorphisms X Y).ι =
          (opTensorIso K.op (algebraicMorphisms Y A : SSet.{u})).hom ≫
          ((SSet.opFunctorCompOpFunctorIso.app K).hom ⊗ₘ
            (SSet.opFunctor.map ΦYA ≫ (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms A Y : SSet.{u})).hom)) ≫
          uncurry (geometricPrecomposition e Y) ≫ (geometricMorphisms X Y).ι := by
        rw [uncurry_eq]
        dsimp only [Functor.id_obj]
        simpa only [Category.assoc] using
          congrArg (· ≫ (ihom.ev K).app (geometricMorphisms X Y : SSet.{u}) ≫
            (geometricMorphisms X Y).ι) hComm
      rw [hLHS']
      unfold geometricPrecomposition
      rw [uncurry_curry, Subcomplex.lift_ι, ← Category.assoc _ (lift _ _) (internalComp X A Y)]
      congr 1
    change SSet.opFunctor.map (q ≫ rightEndpoint Y X) ≫ _ =
      SSet.opFunctor.map (uncurry botRoute ≫ SSet.opFunctor.map (geometricToFunRight X Y)) ≫ _
    rw [hLHS, hRHS]
  have hHomUncurry : AreHomotopic (uncurry botRoute) (uncurry topRoute) := by
    rw [hq_right, hq'_right] at hHomRight
    let : (FunRight X Y : SSet.{u}).op.Quasicategory := rightQuasicategory
    let J := SSet.coherentIso.{u}
    let : J.KanComplex := coherentIso_kanComplex
    obtain ⟨H, hH₀, hH₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 hHomRight
    let Hbase : (K.op ⊗ (algebraicMorphisms Y A : SSet.{u})) ⊗ J ⟶ (functorSimplicialSet X Y).op :=
      H ≫ SSet.opFunctor.map (FunRight X Y).ι
    have hLand : ∀ v : ((K.op ⊗ (algebraicMorphisms Y A : SSet.{u})) ⊗ J) _⦋0⦌,
        SSet.opObjEquiv (Hbase.app (op ⦋0⦌) v) ∈ (geometricMorphisms X Y).obj (op ⦋0⦌) := by
      rintro ⟨u, j⟩
      have hj0 : Nonempty (HomotopyCategory.mk SSet.coherentIso.x₀ ≅ HomotopyCategory.mk j) := by
        let eT : (⊤_ SSet.{u}) ≅ (Δ[0] : SSet.{u}) :=
          terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
        have htriv : (MorphismProperty.monomorphisms SSet.{u}).rlp
            (stdSimplex.isTerminalObj₀.from J) := by
          have hfac : stdSimplex.isTerminalObj₀.from J = terminal.from J ≫ eT.hom :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [hfac]
          intro U V i hi
          have := SSet.coherentIso.rlp_terminal_from i hi
          infer_instance
        have hTerm : SSet.categoricalEquivalences (stdSimplex.isTerminalObj₀.from J) :=
          SSet.categoricalEquivalence_of_rlp_monomorphisms htriv
        have hFF : SimplicialMap.IsFullyFaithful (stdSimplex.isTerminalObj₀.from J) :=
          (SimplicialMap.isGeometricEquivalence_iff (stdSimplex.isTerminalObj₀.from J)).1
            ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hTerm) |>.1
        obtain ⟨ff⟩ := hFF.ordinary
        have heqT : (stdSimplex.isTerminalObj₀.from J).app (op ⦋0⦌) SSet.coherentIso.x₀ =
            (stdSimplex.isTerminalObj₀.from J).app (op ⦋0⦌) j :=
          stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
        exact ⟨ff.preimageIso (eqToIso (congrArg HomotopyCategory.mk heqT))⟩
      obtain ⟨isoJ⟩ := hj0
      let sliceU : J ⟶ (K.op ⊗ (algebraicMorphisms Y A : SSet.{u})) ⊗ J :=
        lift (SSet.const u) (𝟙 J)
      have hApp (j' : J _⦋0⦌) : (sliceU ≫ Hbase).app (op ⦋0⦌) j' = Hbase.app (op ⦋0⦌) (u, j') := by
        have h1 : SSet.yonedaEquiv.symm j' ≫ sliceU =
            lift (SSet.yonedaEquiv.symm u) (SSet.yonedaEquiv.symm j') := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
              CartesianMonoidalCategory.lift_fst, SSet.comp_const]
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
          · simp [sliceU]
        calc
          (sliceU ≫ Hbase).app (op ⦋0⦌) j'
            = SSet.yonedaEquiv (SSet.yonedaEquiv.symm j' ≫ sliceU ≫ Hbase) := by
              rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          _ = SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm u) (SSet.yonedaEquiv.symm j') ≫ Hbase) := by
              rw [← Category.assoc, h1]
          _ = Hbase.app (op ⦋0⦌) (u, j') := by
              rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_symm]
      have isoF := (mapHomotopyCategory (sliceU ≫ Hbase)).mapIso isoJ
      have h0eq : (sliceU ≫ Hbase).app (op ⦋0⦌) SSet.coherentIso.x₀ =
          (uncurry botRoute ≫ SSet.opFunctor.map (geometricMorphisms X Y).ι).app (op ⦋0⦌) u := by
        have hcomp : lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ Hbase =
            uncurry botRoute ≫ SSet.opFunctor.map (geometricMorphisms X Y).ι := by
          dsimp only [Hbase]
          rw [← Category.assoc, hH₀, Category.assoc, ← SSet.opFunctor.map_comp,
            geometricToFunRight_ι]
        have hu := congrArg (fun m ↦ m.app (op ⦋0⦌) u) hcomp
        have h2 : (lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ Hbase).app (op ⦋0⦌) u =
            Hbase.app (op ⦋0⦌) (u, SSet.coherentIso.x₀) := by
          have h1 : SSet.yonedaEquiv.symm u ≫ lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) =
              lift (SSet.yonedaEquiv.symm u) (SSet.yonedaEquiv.symm SSet.coherentIso.x₀) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
                CartesianMonoidalCategory.lift_snd, SSet.comp_const]
              apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
          calc
            (lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ Hbase).app (op ⦋0⦌) u
              = SSet.yonedaEquiv (SSet.yonedaEquiv.symm u ≫
                  lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ Hbase) := by
                rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
            _ = SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm u)
                  (SSet.yonedaEquiv.symm SSet.coherentIso.x₀) ≫ Hbase) := by
                rw [← Category.assoc, h1]
            _ = Hbase.app (op ⦋0⦌) (u, SSet.coherentIso.x₀) := by
                rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_symm]
        rw [hApp, ← h2, hu]
        rfl
      have hjeq : (sliceU ≫ Hbase).app (op ⦋0⦌) j = Hbase.app (op ⦋0⦌) (u, j) := hApp j
      let : (functorSimplicialSet X Y).Quasicategory := functorSimplicialSet_quasicategory X Y
      have hHom : AreHomotopic
          (geometricVertexFunctor (SSet.opObjEquiv ((uncurry botRoute).app (op ⦋0⦌) u)))
          (functorSimplicialSetVertexEquiv X Y (SSet.opObjEquiv (Hbase.app (op ⦋0⦌) (u, j)))) := by
        have iso2 : HomotopyCategory.mk
            ((uncurry botRoute ≫ SSet.opFunctor.map (geometricMorphisms X Y).ι).app (op ⦋0⦌) u) ≅
            HomotopyCategory.mk (Hbase.app (op ⦋0⦌) (u, j)) :=
          eqToIso (congrArg HomotopyCategory.mk h0eq.symm) ≪≫ isoF ≪≫
            eqToIso (congrArg HomotopyCategory.mk hjeq)
        have h3 := op_nonempty_iso_homotopyCategory ⟨iso2⟩
        change Nonempty (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv X Y).symm _) ≅
          HomotopyCategory.mk ((functorSimplicialSetVertexEquiv X Y).symm _))
        simp only [geometricVertexFunctor, Equiv.symm_apply_apply]
        exact h3
      rw [mem_geometricMorphisms_vertex]
      exact (isGeometricPushforward_geometricVertexFunctor
        (SSet.opObjEquiv ((uncurry botRoute).app (op ⦋0⦌) u))).of_areHomotopic hHom
    obtain ⟨H', hH'base⟩ : ∃ H' : (K.op ⊗ (algebraicMorphisms Y A : SSet.{u})) ⊗ J ⟶
        (geometricMorphisms X Y : SSet.{u}).op,
        H' ≫ SSet.opFunctor.map (geometricMorphisms X Y).ι = Hbase :=
      op_fullSubcategory_lift Hbase hLand
    have hMono : Mono (SSet.opFunctor.map (geometricMorphisms X Y).ι) := by
      let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
      exact Functor.map_mono SSet.opFunctor _
    refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨H', ?_, ?_⟩
    · apply (cancel_mono (SSet.opFunctor.map (geometricMorphisms X Y).ι)).1
      rw [Category.assoc, hH'base, ← Category.assoc, hH₀, Category.assoc,
        ← SSet.opFunctor.map_comp, geometricToFunRight_ι]
    · apply (cancel_mono (SSet.opFunctor.map (geometricMorphisms X Y).ι)).1
      rw [Category.assoc, hH'base, ← Category.assoc, hH₁, Category.assoc,
        ← SSet.opFunctor.map_comp, geometricToFunRight_ι]
  let J := SSet.coherentIso.{u}
  let : J.KanComplex := coherentIso_kanComplex
  obtain ⟨H, hH₀, hH₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 hHomUncurry
  let M := (algebraicMorphisms Y A : SSet.{u})
  let Hc : M ⊗ J ⟶
      functorSimplicialSet K.op (geometricMorphisms X Y : SSet.{u}).op :=
    curry (lift (lift (fst K.op (M ⊗ J)) (snd K.op (M ⊗ J) ≫ fst M J))
      (snd K.op (M ⊗ J) ≫ snd M J) ≫ H)
  refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨Hc, ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
    have h0 : (K.op ◁ lift (𝟙 M) (SSet.const SSet.coherentIso.x₀)) ≫
        lift (lift (fst K.op (M ⊗ J)) (snd K.op (M ⊗ J) ≫ fst M J))
          (snd K.op (M ⊗ J) ≫ snd M J) =
        lift (𝟙 (K.op ⊗ M)) (SSet.const SSet.coherentIso.x₀) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [h0, hH₀]
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
    have h1 : (K.op ◁ lift (𝟙 M) (SSet.const SSet.coherentIso.x₁)) ≫
        lift (lift (fst K.op (M ⊗ J)) (snd K.op (M ⊗ J) ≫ fst M J))
          (snd K.op (M ⊗ J) ≫ snd M J) =
        lift (𝟙 (K.op ⊗ M)) (SSet.const SSet.coherentIso.x₁) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [h1, hH₁]

/-- For any paired family `e : K ⟶ Fun_*(X, A)` and `eL : Kᵒᵖ ⟶ Fun^*(A, X)` witnessed
by `p : Kᵒᵖ ⟶ Paired A X`, geometric precomposition with `e` on `Fun_*(A, Y)` is a categorical
equivalence if and only if algebraic postcomposition with `eL` on `Fun^*(Y, A)` is a categorical
equivalence. -/
theorem categoricalEquivalences_geometricPrecomposition_iff_algebraicPostcomposition
    {K A X Y : SSet.{u}} [A.Quasicategory] [X.Quasicategory] [Y.Quasicategory]
    (e : K ⟶ (geometricMorphisms X A : SSet.{u}))
    (eL : K.op ⟶ (algebraicMorphisms A X : SSet.{u}))
    (p : K.op ⟶ Paired A X)
    (hpL : p ≫ leftEndpoint A X = eL ≫ algebraicToFunLeft A X)
    (hpR : p ≫ rightEndpoint A X = SSet.opFunctor.map (e ≫ geometricToFunRight X A)) :
    SSet.categoricalEquivalences (geometricPrecomposition e Y) ↔
      SSet.categoricalEquivalences (algebraicPostcomposition eL Y) := by
  let : (algebraicMorphisms Y A : SSet.{u}).Quasicategory := algebraicMorphisms_quasicategory Y A
  let : (algebraicMorphisms Y X : SSet.{u}).Quasicategory := algebraicMorphisms_quasicategory Y X
  let : (geometricMorphisms A Y : SSet.{u}).Quasicategory := geometricMorphisms_quasicategory A Y
  let : (geometricMorphisms X Y : SSet.{u}).Quasicategory := geometricMorphisms_quasicategory X Y
  let : (geometricMorphisms A Y : SSet.{u}).op.Quasicategory := HigherToposTheory.quasicategory_op
  let : (geometricMorphisms X Y : SSet.{u}).op.Quasicategory := HigherToposTheory.quasicategory_op
  let : (functorSimplicialSet K.op (algebraicMorphisms Y X : SSet.{u})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet K.op (geometricMorphisms X Y : SSet.{u}).op).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet K (geometricMorphisms X Y : SSet.{u})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet K (geometricMorphisms X Y : SSet.{u})).op.Quasicategory :=
    HigherToposTheory.quasicategory_op
  let B₁ := (⊥ : (FunLeft Y A : SSet.{u}).Subcomplex)
  obtain ⟨sYA, hsYA, -⟩ := TwistedAttachment.relativeComparison B₁.ι
    (Subcomplex.isInitialBot.to (Paired Y A)) (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨ΦYA, hΦYA, hEqΦYA, _⟩ := exists_algebraicToGeometricEquivalence_of_section sYA hsYA
  let B₂ := (⊥ : (FunLeft Y X : SSet.{u}).Subcomplex)
  obtain ⟨sYX, hsYX, -⟩ := TwistedAttachment.relativeComparison B₂.ι
    (Subcomplex.isInitialBot.to (Paired Y X)) (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨ΦYX, hΦYX, hEqΦYX, _⟩ := exists_algebraicToGeometricEquivalence_of_section sYX hsYX
  have hHomRoute := areHomotopic_geometricPrecomposition_algebraicPostcomposition e eL p hpL hpR
    sYA hsYA ΦYA hΦYA sYX hsYX ΦYX hΦYX
  let topRoute : (algebraicMorphisms Y A : SSet.{u}) ⟶
      functorSimplicialSet K.op (geometricMorphisms X Y : SSet.{u}).op :=
    algebraicPostcomposition eL Y ≫ (ihom K.op).map ΦYX
  let botRoute : (algebraicMorphisms Y A : SSet.{u}) ⟶
      functorSimplicialSet K.op (geometricMorphisms X Y : SSet.{u}).op :=
    ΦYA ≫ SSet.opFunctor.map (geometricPrecomposition e Y) ≫
      (opFunIso K (geometricMorphisms X Y : SSet.{u})).hom
  change AreHomotopic botRoute topRoute at hHomRoute
  have hIhomΦ : SSet.categoricalEquivalences ((ihom K.op).map ΦYX) :=
    hEqΦYX.ihom_map K.op
  have hIsoOp : SSet.categoricalEquivalences
      (opFunIso K (geometricMorphisms X Y : SSet.{u})).hom :=
    SSet.categoricalEquivalences.of_isIso _
  have hTop_iff : SSet.categoricalEquivalences topRoute ↔
      SSet.categoricalEquivalences (algebraicPostcomposition eL Y) :=
    ⟨fun h ↦ SSet.categoricalEquivalences.of_postcomp _ _ hIhomΦ h,
      fun h ↦ SSet.categoricalEquivalences.comp_mem _ _ h hIhomΦ⟩
  have hBot_iff : SSet.categoricalEquivalences botRoute ↔
      SSet.categoricalEquivalences (geometricPrecomposition e Y) := by
    rw [← SSet.categoricalEquivalences_op_iff (geometricPrecomposition e Y)]
    exact ⟨fun h ↦ SSet.categoricalEquivalences.of_postcomp _ _ hIsoOp
        (SSet.categoricalEquivalences.of_precomp ΦYA _ hEqΦYA h),
      fun h ↦ SSet.categoricalEquivalences.comp_mem _ _ hEqΦYA
        (SSet.categoricalEquivalences.comp_mem _ _ h hIsoOp)⟩
  rw [← hBot_iff, ← hTop_iff]
  exact categoricalEquivalences_iff_of_areHomotopic hHomRoute

/-- **Existence of the universal geometric family `C↑ ⟶ Fun_*(X, Fun(Cᵒᵖ, X))` and categorical
equivalence of geometric precomposition.**
Applying coherent adjoint duality to `functorToposOpEvalAlg hX C` produces a family of geometric
morphisms `r : C↑ ⟶ Fun_*(X, Fun(Cᵒᵖ, X))` such that for every ∞-topos `Y`, geometric
precomposition `Fun_*(Fun(Cᵒᵖ, X), Y) ⟶ Fun(C↑, Fun_*(X, Y))` is a categorical equivalence. -/
theorem exists_functorToposOpRightMate {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (C : SSet.{u}) [C.Quasicategory] :
    ∃ r : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶
        (geometricMorphisms X (functorToposOp X C) : SSet.{u + 1}),
      ∀ {Y : SSet.{u + 1}}, IsInfinityTopos.{u, u + 1} Y →
        SSet.categoricalEquivalences (geometricPrecomposition r Y) := by
  let : X.Quasicategory := hX.quasicategory
  let : (functorToposOp X C).Quasicategory := (isInfinityTopos_functorToposOp hX C).quasicategory
  obtain ⟨r, p, hpL, hpR⟩ := exists_paired_of_algebraic (functorToposOpEvalAlg hX C)
  refine ⟨r, fun {Y} hY ↦ ?_⟩
  let : Y.Quasicategory := hY.quasicategory
  rw [categoricalEquivalences_geometricPrecomposition_iff_algebraicPostcomposition
    r (functorToposOpEvalAlg hX C) p hpL hpR]
  have := isIso_algebraicPostcomposition_evalAlg hX hY C
  exact SSet.categoricalEquivalences.of_isIso _

/-- The object of `rTopSimplicial.{u}` given by `functorToposOp X C = Fun(Cᵒᵖ, X)`. -/
@[expose] def functorToposOpObj {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (C : SSet.{u}) [C.Quasicategory] : rTopSimplicial.{u} :=
  ⟨⟨functorToposOp X C, (isInfinityTopos_functorToposOp hX C).quasicategory⟩,
    isInfinityTopos_functorToposOp hX C⟩

/-- The small quasicategory `C` lifted to `catInfinitySimplicial.{u + 1}`. -/
@[expose] def smallCatObj (C : SSet.{u}) [C.Quasicategory] : SmallQuasicategory.{u + 1} :=
  ⟨(SSet.uliftFunctor.{u + 1, u}).obj C, (quasicategory_ulift_iff C).2 inferInstance⟩

/-- The enriched comparison map
`(Fun(Cᵒᵖ, X) ⟶[RTop_Δ] Y) ⟶ (C↑ ⟶[Cat̂_∞^Δ] Fun_*(X, Y))` induced by `thetaSimplicial X`
followed by enriched precomposition with a family `r : C↑ ⟶ Fun_*(X, Fun(Cᵒᵖ, X))`. -/
@[expose] def thetaCorepComparison {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (C : SSet.{u}) [C.Quasicategory]
    (r : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶
      (geometricMorphisms X (functorToposOp X C) : SSet.{u + 1}))
    (Y : rTopSimplicial.{u}) :
    (functorToposOpObj hX C ⟶[SSet.{u + 2}] Y) ⟶
      letI : X.Quasicategory := hX.quasicategory
      (smallCatObj C ⟶[SSet.{u + 2}] (thetaSimplicial X).obj Y) :=
  letI : X.Quasicategory := hX.quasicategory
  let rPt : 𝟙_ SSet.{u + 2} ⟶
      (smallCatObj C ⟶[SSet.{u + 2}] (thetaSimplicial X).obj (functorToposOpObj hX C)) :=
    (SSet.unitHomEquiv _).symm ((catInfinity.homVertexEquiv (smallCatObj C)
      ((thetaSimplicial X).obj (functorToposOpObj hX C))).symm r)
  (λ_ (functorToposOpObj hX C ⟶[SSet.{u + 2}] Y)).inv ≫
    (rPt ⊗ₘ (thetaSimplicial X).map (functorToposOpObj hX C) Y) ≫
    eComp SSet.{u + 2} (smallCatObj C)
      ((thetaSimplicial X).obj (functorToposOpObj hX C)) ((thetaSimplicial X).obj Y)

private theorem homIsoULift_app_vertex_eq (Z X : SmallQuasicategory.{u + 1})
    (v : (Z ⟶[SSet.{u + 2}] X) _⦋0⦌) :
    ((catInfinity.homIsoULiftEquivalenceCore Z X).hom.app (op ⦋0⦌) v).down.val =
      functionSpaceVertexEquiv Z.1 X.1 (catInfinity.homVertexEquiv Z X v) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (catInfinity.homIsoULiftEquivalenceCore_hom_comp Z X) (op ⦋0⦌)) v
  rw [catInfinity.homInclusion_app_vertex] at h
  have := isIso_simplicialULiftExpComparison.{u + 1, u + 2} Z.1 X.1
  have hinj := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1
    (inferInstance : Mono (simplicialULiftExpComparison.{u + 1, u + 2} Z.1 X.1)) (op ⦋0⦌))
  exact congrArg ULift.down (hinj (h.trans (simplicialULiftExpComparison_vertex _).symm))

private theorem rTopHomCoreFwd_range (Z X : rTopSimplicial.{u}) :
    letI : Z.val.1.Quasicategory := Z.val.2
    letI : X.val.1.Quasicategory := X.val.2
    letI : (geometricMorphisms Z.val.1 X.val.1 : SSet.{u + 1}).Quasicategory :=
      geometricMorphisms_quasicategory Z.val.1 X.val.1
    Subcomplex.range (U2.{u}.map (equivalenceCoreMap (geometricMorphisms Z.val.1 X.val.1).ι) ≫
      (catInfinity.homIsoULiftEquivalenceCore Z.val X.val).inv) ≤
      rTopSubcategory.{u}.hom Z.val X.val := by
  let : Z.val.1.Quasicategory := Z.val.2
  let : X.val.1.Quasicategory := X.val.2
  let : (geometricMorphisms Z.val.1 X.val.1 : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory Z.val.1 X.val.1
  let eCat := catInfinity.homIsoULiftEquivalenceCore Z.val X.val
  let j := U2.{u}.map (equivalenceCoreMap (geometricMorphisms Z.val.1 X.val.1).ι)
  rintro d _ ⟨x, rfl⟩
  let y : (Z.val ⟶[SSet.{u + 2}] X.val).obj d := eCat.inv.app d (j.app d x)
  change y ∈ (rTopSubcategory.{u}.hom Z.val X.val).obj d
  have hy : eCat.hom.app d y = j.app d x := by
    change (eCat.inv.app d ≫ eCat.hom.app d) (j.app d x) = j.app d x
    rw [← NatTrans.comp_app, Iso.inv_hom_id]
    rfl
  intro i
  change IsGeometricMorphism (catInfinity.homVertexEquiv Z.val X.val
    ((Z.val ⟶[SSet.{u + 2}] X.val).map i.op y))
  have h1 : (eCat.hom.app (op ⦋0⦌) ((Z.val ⟶[SSet.{u + 2}] X.val).map i.op y)).down.val =
      ((geometricMorphisms Z.val.1 X.val.1 : SSet.{u + 1}).map i.op x.down.val).val := by
    have hn := NatTrans.naturality_apply eCat.hom i.op y
    exact congrArg (fun z ↦ z.down.val) (hn.trans (congrArg _ hy))
  have hv_eq : catInfinity.homVertexEquiv Z.val X.val ((Z.val ⟶[SSet.{u + 2}] X.val).map i.op y) =
      geometricVertexFunctor ((geometricMorphisms Z.val.1 X.val.1 : SSet.{u + 1}).map i.op x.down.val) := by
    have h2 := homIsoULift_app_vertex_eq Z.val X.val ((Z.val ⟶[SSet.{u + 2}] X.val).map i.op y)
    exact (functionSpaceVertexEquiv Z.val.1 X.val.1).injective
      ((h2.symm.trans h1).trans ((functionSpaceVertexEquiv Z.val.1 X.val.1).apply_symm_apply _).symm)
  rw [hv_eq]
  exact isGeometricPushforward_geometricVertexFunctor _

/-- Transparent forward map from `U2 (geometricMorphismCore Z X)` into `(Z ⟶[rTopSimplicial] X)`. -/
private def rTopHomCoreFwd (Z X : rTopSimplicial.{u}) :
    U2.{u}.obj (geometricMorphismCore Z.val.1 X.val.1) ⟶ (Z ⟶[SSet.{u + 2}] X) :=
  letI : Z.val.1.Quasicategory := Z.val.2
  letI : X.val.1.Quasicategory := X.val.2
  letI : (geometricMorphisms Z.val.1 X.val.1 : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory Z.val.1 X.val.1
  Subcomplex.lift
    (U2.{u}.map (equivalenceCoreMap (geometricMorphisms Z.val.1 X.val.1).ι) ≫
      (catInfinity.homIsoULiftEquivalenceCore Z.val X.val).inv)
    (rTopHomCoreFwd_range Z X)

private theorem rTopHomCoreFwd_lift (Z X : rTopSimplicial.{u}) :
    rTopHomCoreFwd Z X ≫ rTopHomLift Z X =
      U2.{u}.map ((equivalenceCore (geometricMorphisms Z.val.1 X.val.1 : SSet.{u + 1})).ι) ≫
        geomLiftIncl Z.val.1 X.val := by
  let : Z.val.1.Quasicategory := Z.val.2
  let : X.val.1.Quasicategory := X.val.2
  let : (geometricMorphisms Z.val.1 X.val.1 : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory Z.val.1 X.val.1
  dsimp only [rTopHomCoreFwd, rTopHomLift, geomLiftIncl]
  rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc]
  have heq := catInfinity.homIsoULiftEquivalenceCore_hom_comp Z.val X.val
  rw [← heq, Iso.inv_hom_id_assoc, ← Category.assoc, ← Functor.map_comp,
    equivalenceCoreMap_ι, Functor.map_comp, Category.assoc]

set_option maxHeartbeats 600000 in
/-- Explicit isomorphism identifying the enriched Hom space `(Z ⟶[RTop_Δ] X)` with the universe
lift of the Kan core `geometricMorphismCore Z X` of `Fun_*(Z, X)`. -/
def rTopHomCoreIso (Z X : rTopSimplicial.{u}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore Z.val.1 X.val.1) ≅
      (Z ⟶[SSet.{u + 2}] X) := by
  letI : Z.val.1.Quasicategory := Z.val.2
  letI : X.val.1.Quasicategory := X.val.2
  letI : (geometricMorphisms Z.val.1 X.val.1 : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory Z.val.1 X.val.1
  let eCat := catInfinity.homIsoULiftEquivalenceCore Z.val X.val
  have hBwdMem : ∀ (d : SimplexCategoryᵒᵖ) (y : (Z ⟶[SSet.{u + 2}] X).obj d),
      (eCat.hom.app d y.val).down.val ∈ (geometricMorphisms Z.val.1 X.val.1).obj d := by
    intro d y i
    change IsGeometricMorphism (ClosedComplementSubtopos.functorOfVertex
      (((ihom Z.val.1).obj X.val.1).map i.op (eCat.hom.app d y.val).down.val))
    have hnat : ((ihom Z.val.1).obj X.val.1).map i.op (eCat.hom.app d y.val).down.val =
        (eCat.hom.app (op ⦋0⦌) ((Z.val ⟶[SSet.{u + 2}] X.val).map i.op y.val)).down.val := by
      have hn := ConcreteCategory.congr_hom (eCat.hom.naturality i.op) y.val
      exact congrArg (fun z ↦ z.down.val) hn.symm
    rw [hnat, homIsoULift_app_vertex_eq]
    have hfov : ClosedComplementSubtopos.functorOfVertex
        (functionSpaceVertexEquiv Z.val.1 X.val.1
          (catInfinity.homVertexEquiv Z.val X.val ((Z.val ⟶[SSet.{u + 2}] X.val).map i.op y.val))) =
        catInfinity.homVertexEquiv Z.val X.val ((Z.val ⟶[SSet.{u + 2}] X.val).map i.op y.val) :=
      (functionSpaceVertexEquiv Z.val.1 X.val.1).symm_apply_apply _
    rw [hfov]
    exact y.property i
  have hBwdCore : ∀ (d : SimplexCategoryᵒᵖ) (y : (Z ⟶[SSet.{u + 2}] X).obj d),
      (⟨(eCat.hom.app d y.val).down.val, hBwdMem d y⟩ :
        (geometricMorphisms Z.val.1 X.val.1).obj d) ∈
        (equivalenceCore (geometricMorphisms Z.val.1 X.val.1 : SSet.{u + 1})).obj d := by
    intro d y e
    have hIsoAmb : IsIso (HomotopyCategory.homMk
        (Edge.mk' (((ihom Z.val.1).obj X.val.1).map e.op (eCat.hom.app d y.val).down.val))) :=
      (isIso_homMk_iff_nonempty_invStruct _).2 ((eCat.hom.app d y.val).down.property e)
    have : (SSet.mapHomotopyCategory (geometricMorphisms Z.val.1 X.val.1).ι).ReflectsIsomorphisms :=
      (isFullyFaithful_fullSubcategory_ι (C := (ihom Z.val.1).obj X.val.1)
        (P := fun f ↦ IsGeometricMorphism (ClosedComplementSubtopos.functorOfVertex
          (HomotopyCategory.objEquiv f)))).ordinary.some.reflectsIsomorphisms
    have hIsoSub : IsIso (HomotopyCategory.homMk
        (Edge.mk' ((geometricMorphisms Z.val.1 X.val.1 : SSet.{u + 1}).map e.op
          ⟨(eCat.hom.app d y.val).down.val, hBwdMem d y⟩))) := by
      have : IsIso ((SSet.mapHomotopyCategory (geometricMorphisms Z.val.1 X.val.1).ι).map
          (HomotopyCategory.homMk
            (Edge.mk' ((geometricMorphisms Z.val.1 X.val.1 : SSet.{u + 1}).map e.op
              ⟨(eCat.hom.app d y.val).down.val, hBwdMem d y⟩)))) := hIsoAmb
      exact isIso_of_reflects_iso _
        (SSet.mapHomotopyCategory (geometricMorphisms Z.val.1 X.val.1).ι)
    exact (isIso_homMk_iff_nonempty_invStruct _).1 hIsoSub
  let bwd : (Z ⟶[SSet.{u + 2}] X) ⟶ U2.{u}.obj (geometricMorphismCore Z.val.1 X.val.1) :=
    { app d := ↾fun y ↦ ULift.up ⟨⟨(eCat.hom.app d y.val).down.val, hBwdMem d y⟩, hBwdCore d y⟩
      naturality d₁ d₂ f := by
        apply ConcreteCategory.hom_ext; intro y
        apply ULift.down_injective; apply Subtype.ext; apply Subtype.ext
        exact congrArg (fun z ↦ z.down.val) (NatTrans.naturality_apply eCat.hom f y.val) }
  refine ⟨rTopHomCoreFwd Z X, bwd, ?_, ?_⟩
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply ULift.down_injective; apply Subtype.ext; apply Subtype.ext
    have hcomp : (rTopHomCoreFwd Z X ≫ (rTopSubcategory.{u}.hom Z.val X.val).ι) ≫ eCat.hom =
        U2.{u}.map (equivalenceCoreMap (geometricMorphisms Z.val.1 X.val.1).ι) := by
      dsimp only [rTopHomCoreFwd]
      rw [Subcomplex.lift_ι, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact congrArg (fun z ↦ z.down.val) (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp d) x)
  · apply (cancel_mono (rTopSubcategory.{u}.hom Z.val X.val).ι).1
    rw [Category.id_comp, Category.assoc]
    dsimp only [rTopHomCoreFwd]
    rw [Subcomplex.lift_ι, ← Category.assoc]
    have hbw : bwd ≫ U2.{u}.map (equivalenceCoreMap (geometricMorphisms Z.val.1 X.val.1).ι) =
        (rTopSubcategory.{u}.hom Z.val X.val).ι ≫ eCat.hom := by
      apply SSet.hom_ext; intro d'; apply ConcreteCategory.hom_ext; intro y'
      apply ULift.down_injective; apply Subtype.ext; rfl
    rw [hbw, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem rTopHomCoreIso_hom_eq (Z X : rTopSimplicial.{u}) :
    (rTopHomCoreIso Z X).hom = rTopHomCoreFwd Z X := rfl

private theorem rTopHomCoreIso_hom_lift (Z X : rTopSimplicial.{u}) :
    (rTopHomCoreIso Z X).hom ≫ rTopHomLift Z X =
      U2.{u}.map ((equivalenceCore (geometricMorphisms Z.val.1 X.val.1 : SSet.{u + 1})).ι) ≫
        geomLiftIncl Z.val.1 X.val :=
  rTopHomCoreFwd_lift Z X

/-- `thetaCorepComparison` is strictly compatible with `rTopHomCoreIso` and
`geometricPrecomposition r Y`: it is identified with
`U2 (equivalenceCoreMap (geometricPrecomposition r Y))`. -/
theorem thetaCorepComparison_eq_ulift_equivalenceCoreMap {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (C : SSet.{u}) [C.Quasicategory]
    (r : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶
      (geometricMorphisms X (functorToposOp X C) : SSet.{u + 1}))
    (Y : rTopSimplicial.{u}) :
    letI : X.Quasicategory := hX.quasicategory
    (rTopHomCoreIso (functorToposOpObj hX C) Y).hom ≫ thetaCorepComparison hX C r Y =
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCoreMap (geometricPrecomposition r Y.val.1)) ≫
        (catInfinity.homIsoULiftEquivalenceCore (smallCatObj C)
          ((thetaSimplicial X).obj Y)).inv := by
  let : X.Quasicategory := hX.quasicategory
  let : (functorToposOp X C).Quasicategory := (isInfinityTopos_functorToposOp hX C).quasicategory
  let : Y.val.1.Quasicategory := Y.val.2
  let : (geometricMorphisms X Y.val.1 : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory X Y.val.1
  let : (geometricMorphisms (functorToposOp X C) Y.val.1 : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj C)
      (geometricMorphisms X Y.val.1 : SSet.{u + 1})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let A := functorToposOpObj hX C
  let C' := smallCatObj C
  let θ := thetaSimplicial X
  apply (cancel_mono (catInfinity.homInclusion C' (θ.obj Y))).1
  have hLHS : ((rTopHomCoreIso A Y).hom ≫ thetaCorepComparison hX C r Y) ≫
      catInfinity.homInclusion C' (θ.obj Y) =
      (λ_ _).inv ≫
      (((SSet.unitHomEquiv _).symm ((catInfinity.homVertexEquiv C' (θ.obj A)).symm r) ≫
        catInfinity.homInclusion C' (θ.obj A)) ⊗ₘ
        ((rTopHomCoreIso A Y).hom ≫ θ.map A Y ≫ catInfinity.homInclusion (θ.obj A) (θ.obj Y))) ≫
      MonoidalClosed.comp (U2.{u}.obj C'.1) (U2.{u}.obj (θ.obj A).1) (U2.{u}.obj (θ.obj Y).1) := by
    dsimp only [thetaCorepComparison, A, C', θ]
    rw [Category.assoc, Category.assoc, Category.assoc, catInfinity.eComp_homInclusion,
      ← Category.assoc _ (_ ⊗ₘ _) (MonoidalClosed.comp _ _ _),
      leftUnitor_inv_naturality_assoc (rTopHomCoreIso (functorToposOpObj hX C) Y).hom,
      ← id_tensorHom, Category.assoc,
      tensorHom_comp_tensorHom_assoc, Category.id_comp,
      tensorHom_comp_tensorHom_assoc, Category.assoc]
  rw [hLHS]
  apply uncurry_injective
  apply (cancel_mono (geomLiftIncl X Y.val)).1
  have hr_inc : (SSet.unitHomEquiv _).symm ((catInfinity.homVertexEquiv C' (θ.obj A)).symm r) ≫
      catInfinity.homInclusion C' (θ.obj A) = curry' (U2.{u}.map r) := by
    apply (SSet.unitHomEquiv _).injective
    change (catInfinity.homInclusion C' (θ.obj A)).app (op ⦋0⦌)
      (SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm
        ((catInfinity.homVertexEquiv C' (θ.obj A)).symm r))) = _
    rw [Equiv.apply_symm_apply, catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply]
  -- Simplify LHS uncurry
  have hLHS_unc : uncurry ((λ_ _).inv ≫
        (((SSet.unitHomEquiv _).symm ((catInfinity.homVertexEquiv C' (θ.obj A)).symm r) ≫
          catInfinity.homInclusion C' (θ.obj A)) ⊗ₘ
          ((rTopHomCoreIso A Y).hom ≫ θ.map A Y ≫
            catInfinity.homInclusion (θ.obj A) (θ.obj Y))) ≫
        MonoidalClosed.comp (U2.{u}.obj C'.1) (U2.{u}.obj (θ.obj A).1) (U2.{u}.obj (θ.obj Y).1)) ≫
      geomLiftIncl X Y.val =
      (U2.{u}.map r ⊗ₘ (rTopHomCoreIso A Y).hom) ≫
        (geomLiftIncl X A.val ⊗ₘ rTopHomLift A Y) ≫
        MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj A.val.1) (U2.{u}.obj Y.val.1) := by
    rw [hr_inc]
    have hcomp_unc : ∀ (S T : SSet.{u + 2}) (f : S ⟶ (ihom (U2.{u}.obj C'.1)).obj (U2.{u}.obj (θ.obj A).1))
        (g : T ⟶ (ihom (U2.{u}.obj (θ.obj A).1)).obj (U2.{u}.obj (θ.obj Y).1)),
        uncurry ((f ⊗ₘ g) ≫ MonoidalClosed.comp (U2.{u}.obj C'.1) (U2.{u}.obj (θ.obj A).1) (U2.{u}.obj (θ.obj Y).1)) =
        (α_ _ _ _).inv ≫ (uncurry f ▷ T) ≫ uncurry g := by
      intro S T f g
      rw [uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq,
        MonoidalCategory.tensorHom_def, whiskerLeft_comp_assoc,
        associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
        ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← uncurry_eq,
        whisker_exchange_assoc]
      dsimp only [Functor.id_obj]
      rw [← uncurry_eq]
    rw [uncurry_natural_left, hcomp_unc, Category.assoc, Category.assoc]
    have hun_r : uncurry (curry' (U2.{u}.map r)) = (ρ_ (U2.{u}.obj C'.1)).hom ≫ U2.{u}.map r := by
      rw [curry', uncurry_curry]; rfl
    have hun_θ : uncurry ((rTopHomCoreIso A Y).hom ≫ θ.map A Y ≫
          catInfinity.homInclusion (θ.obj A) (θ.obj Y)) ≫ geomLiftIncl X Y.val =
        ((U2.{u}.obj (θ.obj A).1) ◁ (rTopHomCoreIso A Y).hom) ≫
          (geomLiftIncl X A.val ⊗ₘ rTopHomLift A Y) ≫
          MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj A.val.1) (U2.{u}.obj Y.val.1) := by
      dsimp only [θ, A, thetaSimplicial]
      rw [uncurry_natural_left, Category.assoc, thetaSimplicialMap_homInclusion_uncurry]
    rw [hun_r, Category.assoc, hun_θ]
    have hpre : (U2.{u}.obj C'.1 ◁ (λ_ _).inv) ≫ (α_ _ _ _).inv ≫
        (((ρ_ (U2.{u}.obj C'.1)).hom ≫ U2.{u}.map r) ▷ _) ≫
        ((U2.{u}.obj (θ.obj A).1) ◁ (rTopHomCoreIso A Y).hom) =
        U2.{u}.map r ⊗ₘ (rTopHomCoreIso A Y).hom := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    simpa only [Category.assoc] using
      congrArg (· ≫ (geomLiftIncl X A.val ⊗ₘ rTopHomLift A Y) ≫
        MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj A.val.1) (U2.{u}.obj Y.val.1)) hpre
  rw [hLHS_unc, tensorHom_comp_tensorHom_assoc, rTopHomCoreIso_hom_lift]
  -- Now simplify RHS uncurry and compare via `uncurry_injective`
  have hRHS_inc : (U2.{u}.map (equivalenceCoreMap (geometricPrecomposition r Y.val.1)) ≫
      (catInfinity.homIsoULiftEquivalenceCore C' (θ.obj Y)).inv) ≫
      catInfinity.homInclusion C' (θ.obj Y) =
      U2.{u}.map ((equivalenceCore (geometricMorphisms A.val.1 Y.val.1 : SSet.{u + 1})).ι ≫
        geometricPrecomposition r Y.val.1) ≫
      simplicialULiftExpComparison.{u + 1, u + 2} C'.1 (θ.obj Y).1 := by
    rw [Category.assoc, ← catInfinity.homIsoULiftEquivalenceCore_hom_comp C' (θ.obj Y),
      ← Category.assoc _ (catInfinity.homIsoULiftEquivalenceCore C' (θ.obj Y)).hom,
      Iso.inv_hom_id, Category.id_comp, ← Category.assoc, ← Functor.map_comp, equivalenceCoreMap_ι]
    rfl
  rw [hRHS_inc]
  -- Helper: uncurrying a universe-lifted exponential map
  have hUncExp : ∀ {P Q R : SSet.{u + 1}} (f : R ⟶ (ihom P).obj Q),
      uncurry (U2.{u}.map f ≫ simplicialULiftExpComparison.{u + 1, u + 2} P Q) =
        Functor.LaxMonoidal.μ U2.{u} P R ≫ U2.{u}.map (uncurry f) := by
    intro P Q R f
    rw [uncurry_natural_left]
    have hcomp_exp' : uncurry (simplicialULiftExpComparison.{u + 1, u + 2} P Q) =
        Functor.LaxMonoidal.μ U2.{u} P ((ihom P).obj Q) ≫ U2.{u}.map ((ihom.ev P).app Q) := by
      dsimp only [simplicialULiftExpComparison]; exact uncurry_curry _
    rw [hcomp_exp', Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp, ← uncurry_eq]
  -- Apply `uncurry_injective` on the inner `X↑` variable
  apply uncurry_injective
  have hRHS_ev : uncurry (U2.{u}.map ((equivalenceCore (geometricMorphisms A.val.1 Y.val.1 : SSet.{u + 1})).ι ≫
        geometricPrecomposition r Y.val.1) ≫
      simplicialULiftExpComparison.{u + 1, u + 2} C'.1 (θ.obj Y).1) ≫
      geomLiftIncl X Y.val =
      (Functor.LaxMonoidal.μ U2.{u} _ _) ≫
      U2.{u}.map (uncurry ((equivalenceCore (geometricMorphisms A.val.1 Y.val.1 : SSet.{u + 1})).ι ≫
        geometricPrecomposition r Y.val.1) ≫ (geometricMorphisms X Y.val.1).ι) ≫
      simplicialULiftExpComparison.{u + 1, u + 2} X Y.val.1 := by
    erw [hUncExp (P := C'.1) (Q := (θ.obj Y).1)
      ((equivalenceCore (geometricMorphisms A.val.1 Y.val.1 : SSet.{u + 1})).ι ≫
        geometricPrecomposition r Y.val.1)]
    dsimp only [geomLiftIncl]
    rw [Category.assoc, ← Functor.map_comp_assoc]
    rfl
  rw [hRHS_ev]
  -- Simplify LHS uncurry
  have hcomp_unc' : ∀ (S T : SSet.{u + 2}) (f : S ⟶ (ihom (U2.{u}.obj X)).obj (U2.{u}.obj A.val.1))
      (g : T ⟶ (ihom (U2.{u}.obj A.val.1)).obj (U2.{u}.obj Y.val.1)),
      uncurry ((f ⊗ₘ g) ≫ MonoidalClosed.comp (U2.{u}.obj X) (U2.{u}.obj A.val.1) (U2.{u}.obj Y.val.1)) =
      (α_ _ _ _).inv ≫ (uncurry f ▷ T) ≫ uncurry g := by
    intro S T f g
    rw [uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq,
      MonoidalCategory.tensorHom_def, whiskerLeft_comp_assoc,
      associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
      ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← uncurry_eq,
      whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [← uncurry_eq]
  rw [hcomp_unc']
  dsimp only [geomLiftIncl]
  rw [← Category.assoc (U2.{u}.map r), ← Functor.map_comp,
    ← Category.assoc (U2.{u}.map _), ← Functor.map_comp,
    hUncExp, hUncExp,
    uncurry_natural_left (Functor.LaxMonoidal.μ U2.{u} _ _), hUncExp,
    comp_whiskerRight_assoc]
  erw [Functor.LaxMonoidal.μ_natural_left_assoc,
    ← Functor.LaxMonoidal.associativity_inv_assoc]
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

private theorem hasSimplicialHomotopyInverse_ulift {A B : SSet.{u + 1}} {f : A ⟶ B}
    (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse (U2.{u}.map f) := by
  obtain ⟨t, ⟨H⟩, ⟨K⟩⟩ := hf
  have liftH : ∀ {P Q : SSet.{u + 1}} {g₁ g₂ : P ⟶ Q}, SSet.Homotopy g₁ g₂ →
      SSet.Homotopy (U2.{u}.map g₁) (U2.{u}.map g₂) := fun {P Q g₁ g₂} h ↦ by
    let eProd : U2.{u}.obj P ⊗ (Δ[1] : SSet.{u + 2}) ⟶ U2.{u}.obj (P ⊗ (Δ[1] : SSet.{u + 1})) :=
      { app := fun _ ↦ TypeCat.ofHom fun p ↦ ULift.up (p.1.down, ULift.up p.2.down)
        naturality := by intros; rfl }
    refine { h := eProd ≫ U2.{u}.map h.h, h₀ := ?_, h₁ := ?_, rel := ?_ }
    · ext d ⟨a⟩
      exact congrArg ULift.up (ConcreteCategory.congr_hom (congr_app h.h₀ d) a)
    · ext d ⟨a⟩
      exact congrArg ULift.up (ConcreteCategory.congr_hom (congr_app h.h₁ d) a)
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨x, _⟩
      exact x.property.elim
  refine ⟨U2.{u}.map t, ⟨?_⟩, ⟨?_⟩⟩
  · rw [← U2.{u}.map_comp, ← U2.{u}.map_id]; exact liftH H
  · rw [← U2.{u}.map_comp, ← U2.{u}.map_id]; exact liftH K

/-- For any ∞-topos `Y`, `thetaCorepComparison hX C r Y` is a simplicial homotopy equivalence
of Kan complexes whenever `geometricPrecomposition r Y` is a categorical equivalence. -/
theorem hasSimplicialHomotopyInverse_thetaCorepComparison {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (C : SSet.{u}) [C.Quasicategory]
    (r : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶
      (geometricMorphisms X (functorToposOp X C) : SSet.{u + 1}))
    (hr : ∀ {Y : SSet.{u + 1}}, IsInfinityTopos.{u, u + 1} Y →
      SSet.categoricalEquivalences (geometricPrecomposition r Y))
    (Y : rTopSimplicial.{u}) :
    HasSimplicialHomotopyInverse (thetaCorepComparison hX C r Y) := by
  let : X.Quasicategory := hX.quasicategory
  let : (functorToposOp X C).Quasicategory := (isInfinityTopos_functorToposOp hX C).quasicategory
  let : Y.val.1.Quasicategory := Y.val.2
  let : (geometricMorphisms X Y.val.1 : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory X Y.val.1
  let : (geometricMorphisms (functorToposOp X C) Y.val.1 : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj C)
      (geometricMorphisms X Y.val.1 : SSet.{u + 1})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (functorToposOpObj hX C ⟶[SSet.{u + 2}] Y).KanComplex :=
    kanComplex_rTopSimplicial_hom _ _
  let : (smallCatObj C ⟶[SSet.{u + 2}] (thetaSimplicial X).obj Y).KanComplex :=
    catInfinity.kanComplex_hom _ _
  let : (U2.{u}.obj (equivalenceCore
      (geometricMorphisms (functorToposOp X C) Y.val.1 : SSet.{u + 1}) : SSet.{u + 1})).KanComplex :=
    (kanComplex_ulift_iff _).2 (equivalenceCore_kanComplex _)
  let : (U2.{u}.obj (equivalenceCore (functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj C)
      (geometricMorphisms X Y.val.1 : SSet.{u + 1})) : SSet.{u + 1})).KanComplex :=
    (kanComplex_ulift_iff _).2 (equivalenceCore_kanComplex _)
  have hEq : HasSimplicialHomotopyInverse
      (equivalenceCoreMap (geometricPrecomposition r Y.val.1)) :=
    hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences (hr Y.property)
  have hLift : IsIso (toKanHomotopyCategory.map
      (U2.{u}.map (equivalenceCoreMap (geometricPrecomposition r Y.val.1)))) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (hasSimplicialHomotopyInverse_ulift hEq)
  have hEqMap := congrArg toKanHomotopyCategory.map
    (thetaCorepComparison_eq_ulift_equivalenceCoreMap hX C r Y)
  simp only [Functor.map_comp] at hEqMap
  have hRHS : IsIso (toKanHomotopyCategory.map (rTopHomCoreIso (functorToposOpObj hX C) Y).hom ≫
      toKanHomotopyCategory.map (thetaCorepComparison hX C r Y)) := by
    rw [hEqMap]
    infer_instance
  have hComp : IsIso (toKanHomotopyCategory.map (thetaCorepComparison hX C r Y)) :=
    IsIso.of_isIso_comp_left (toKanHomotopyCategory.map
      (rTopHomCoreIso (functorToposOpObj hX C) Y).hom) _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 hComp

/-! ### Section 2c: Covariant equivalence of left fibrations over `RTop` -/

private def enrichedOppositeFunctor {C D : SmallSimplicialCategory.{u}}
    (F : C ⟶ D) : NativeCoherentOpposite.O C ⟶ NativeCoherentOpposite.O D where
  obj x := op (F.obj x.unop)
  map x y := F.map y.unop x.unop
  map_id x := F.map_id x.unop
  map_comp x y z := by
    change eComp SSet.{u} x y z ≫ F.map z.unop x.unop =
      (F.map y.unop x.unop ⊗ₘ F.map z.unop y.unop) ≫
        eComp SSet.{u} (op (F.obj x.unop)) (op (F.obj y.unop)) (op (F.obj z.unop))
    rw [eComp_op_eq, eComp_op_eq, Category.assoc, F.map_comp]
    exact (BraidedCategory.braiding_naturality_assoc _ _ _).symm

private def enrichedUnopFunctor {C D : SmallSimplicialCategory.{u}}
    (F : NativeCoherentOpposite.O C ⟶ NativeCoherentOpposite.O D) : C ⟶ D where
  obj x := (F.obj (op x)).unop
  map x y := F.map (op y) (op x)
  map_id x := F.map_id (op x)
  map_comp x y z := by
    have h := F.map_comp (op z) (op y) (op x)
    rw [eComp_op_eq, Category.assoc, tensorHom_eComp_op_eq] at h
    exact (cancel_epi (β_ _ _).hom).mp h

private def enrichedOppositeEquiv {C D : SmallSimplicialCategory.{u}} :
    (C ⟶ D) ≃ (NativeCoherentOpposite.O C ⟶ NativeCoherentOpposite.O D) where
  toFun := enrichedOppositeFunctor
  invFun := enrichedUnopFunctor
  left_inv _ := rfl
  right_inv _ := rfl

private def nerveOppositeSimplexEquiv (B : SmallSimplicialCategory.{u}) (d : SimplexCategory) :
    ((simplicialNerveFunctor.obj B).op).obj (op d) ≃
      (simplicialNerveFunctor.obj (NativeCoherentOpposite.O B)).obj (op d) :=
  (Equiv.refl _).trans (enrichedOppositeEquiv.trans
    { toFun := fun x ↦ (NativeCoherentOpposite.revForward d).comp SSet.{u} x
      invFun := fun x ↦ (NativeCoherentOpposite.revBack d).comp SSet.{u} x
      left_inv := by
        intro x
        change ((NativeCoherentOpposite.stdOppositeIso d).inv ≫
          (NativeCoherentOpposite.stdOppositeIso d).hom).comp SSet.{u} x = x
        rw [Iso.inv_hom_id]
        rfl
      right_inv := by
        intro x
        change ((NativeCoherentOpposite.stdOppositeIso d).hom ≫
          (NativeCoherentOpposite.stdOppositeIso d).inv).comp SSet.{u} x = x
        rw [Iso.hom_inv_id]
        rfl })

private def nerveOppositeIso (B : SmallSimplicialCategory.{u}) :
    (simplicialNerveFunctor.obj B).op ≅ simplicialNerveFunctor.obj (NativeCoherentOpposite.O B) :=
  NatIso.ofComponents (fun d ↦ (nerveOppositeSimplexEquiv B d.unop).toIso) (by
    intro d e f
    ext z
    change (nerveOppositeSimplexEquiv B e.unop) (((simplicialNerveFunctor.obj B).op).map f z) =
      (simplicialNerveFunctor.obj (NativeCoherentOpposite.O B)).map f
        (nerveOppositeSimplexEquiv B d.unop z)
    rw [SSet.op_map]
    let g := f.unop
    have h := NativeCoherentOpposite.stdOpposite_natural (SimplexCategory.rev.map g)
    rw [SimplexCategory.rev_map_rev_map] at h
    change (NativeCoherentOpposite.revForward e.unop ≫
        NativeCoherentOpposite.enrichedOp.map
          (cosimplicialThickening.map (SimplexCategory.rev.map g))).comp SSet.{u}
          (enrichedOppositeFunctor (SSet.opObjEquiv z)) =
      (cosimplicialThickening.map g ≫ NativeCoherentOpposite.revForward d.unop).comp SSet.{u}
        (enrichedOppositeFunctor (SSet.opObjEquiv z))
    exact congrArg (fun k : cosimplicialThickening.obj e.unop ⟶
        NativeCoherentOpposite.O (cosimplicialThickening.obj d.unop) ↦
      k.comp SSet.{u} (enrichedOppositeFunctor (SSet.opObjEquiv z))) h.symm)

private theorem nerveOppositeIso_naturality {A B : SmallSimplicialCategory.{u}} (G : B ⟶ A) :
    SSet.opFunctor.map (simplicialNerveFunctor.map G) ≫ (nerveOppositeIso A).hom =
      (nerveOppositeIso B).hom ≫ simplicialNerveFunctor.map (NativeCoherentOpposite.opHom G) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  change (NativeCoherentOpposite.revForward d.unop).comp SSet.{u}
      (enrichedOppositeFunctor ((SSet.opObjEquiv s).comp SSet.{u} G)) =
    ((NativeCoherentOpposite.revForward d.unop).comp SSet.{u}
      (enrichedOppositeFunctor (SSet.opObjEquiv s))).comp SSet.{u}
      (NativeCoherentOpposite.opHom G)
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun _ _ ↦ ?_)
  simp [EnrichedFunctor.comp, enrichedOppositeFunctor, NativeCoherentOpposite.opHom]

private theorem rTopNerveIso_hom_vertex {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y) :
    rTopNerveIso.{u}.hom.app (op ⦋0⦌)
        ((coherentNerveVertexEquiv rTopSimplicial.{u}).symm ⟨⟨Y, hY.quasicategory⟩, hY⟩) =
      toposVertex hY := by
  apply Subtype.ext
  change (rTopNerveIso.{u}.hom ≫ rTop.{u}.ι).app (op ⦋0⦌) _ =
    catInfinity.vertexEquiv.{u + 1}.symm ⟨Y, hY.quasicategory⟩
  rw [RTopPullbacks.rTopNerveIso_hom_ι]
  apply catInfinity.vertexEquiv.{u + 1}.injective
  rw [Equiv.apply_symm_apply]
  exact (coherentNerveVertexEquiv_naturality rTopSubcategory.{u}.inclusion _).trans
    (congrArg rTopSubcategory.{u}.inclusion.obj (Equiv.apply_symm_apply _ _))

/-- On vertices of `RTop`, `θ_X` evaluates to `Fun_*(X, Y)` viewed in `Cat̂_∞`. -/
theorem theta_app_toposVertex {X Y : SSet.{u + 1}} [X.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) :
    (theta X).app (op ⦋0⦌) (toposVertex hY) =
      catInfinity.vertexEquiv.{u + 1}.symm
        (thetaSimplicialObj X ⟨⟨Y, hY.quasicategory⟩, hY⟩) := by
  rw [← rTopNerveIso_hom_vertex hY]
  change (rTopNerveIso.{u}.hom ≫ rTopNerveIso.{u}.inv ≫
    simplicialNerveFunctor.map (thetaSimplicial X)).app (op ⦋0⦌) _ = _
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  apply catInfinity.vertexEquiv.{u + 1}.injective
  rw [Equiv.apply_symm_apply]
  exact (coherentNerveVertexEquiv_naturality (thetaSimplicial X) _).trans
    (congrArg (thetaSimplicial X).obj (Equiv.apply_symm_apply _ _))

private theorem nerveOppositeIso_vertex {C : SmallSimplicialCategory.{u}}
    (x : (simplicialNerveFunctor.obj C) _⦋0⦌) :
    coherentNerveVertexEquiv (NativeCoherentOpposite.O C)
        ((nerveOppositeIso C).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm x)) =
      Opposite.op (coherentNerveVertexEquiv C x) := by
  rw [coherentNerveVertexEquiv_eval, coherentNerveVertexEquiv_eval]
  rfl

private theorem leftFibrationCovariantZigzag_overMap {S T : SSet.{u}} (e : S ≅ T)
    {P Q : Over S} (h : LeftFibrationCovariantZigzag P Q) :
    LeftFibrationCovariantZigzag ((Over.map e.hom).obj P) ((Over.map e.hom).obj Q) := by
  induction h with
  | rel A B hAB =>
    obtain ⟨hA, hB, f, hf⟩ := hAB
    have hA' : leftFibrations ((Over.map e.hom).obj A).hom :=
      leftFibrations.comp_mem _ _ hA (leftFibrations.of_isIso e.hom)
    have hB' : leftFibrations ((Over.map e.hom).obj B).hom :=
      leftFibrations.comp_mem _ _ hB (leftFibrations.of_isIso e.hom)
    refine LeftFibrationCovariantZigzag.of_vertexFibres ((Over.map e.hom).map f) hA' hB' fun v ↦ ?_
    have hfib := (covariantHEquivalences_iff_geometric_vertexFibres f hA hB).1 hf (v ≫ e.inv)
    let pbA : IsPullback (pullback.fst A.hom (v ≫ e.inv)) (pullback.snd A.hom (v ≫ e.inv))
        ((Over.map e.hom).obj A).hom v :=
      (IsPullback.of_hasPullback A.hom (v ≫ e.inv)).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e
        (by simp) (by simp) (by simp) (by simp)
    let pbB : IsPullback (pullback.fst B.hom (v ≫ e.inv)) (pullback.snd B.hom (v ≫ e.inv))
        ((Over.map e.hom).obj B).hom v :=
      (IsPullback.of_hasPullback B.hom (v ≫ e.inv)).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e
        (by simp) (by simp) (by simp) (by simp)
    have hcomm : pbA.isoPullback.hom ≫ ((Over.pullback v).map ((Over.map e.hom).map f)).left =
        ((Over.pullback (v ≫ e.inv)).map f).left ≫ pbB.isoPullback.hom := by
      apply pullback.hom_ext
      · simp only [Category.assoc, Over.pullback_map_left, Over.map_map_left,
          pullback.lift_fst, IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_fst_assoc]
      · simp only [Category.assoc, Over.pullback_map_left, Over.map_map_left,
          pullback.lift_snd, IsPullback.isoPullback_hom_snd]
    have := simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
      (Arrow.isoMk pbA.isoPullback pbB.isoPullback hcomm)
    exact this.1 hfib
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private theorem leftFibrationCovariantZigzag_of_iso {S : SSet.{u}} {P Q : Over S}
    (e : P ≅ Q) (hp : leftFibrations P.hom) : LeftFibrationCovariantZigzag P Q := by
  have hq : leftFibrations Q.hom := by
    have : Q.hom = e.inv.left ≫ P.hom := e.inv.w.symm
    rw [this]
    exact leftFibrations.comp_mem _ _ (leftFibrations.of_isIso e.inv.left) hp
  refine LeftFibrationCovariantZigzag.of_vertexFibres e.hom hp hq fun v ↦ ?_
  have : IsIso ((Over.pullback v).map e.hom).left := by
    have := ((Over.pullback v).mapIso e).isIso_hom
    exact (Over.forget _).map_isIso ((Over.pullback v).map e.hom)
  exact simplicialGeometricWeakEquivalences.of_isIso _

private theorem geometricWeakEquivalences_of_isIso_Q {A B : SSet.{u}} (f : A ⟶ B)
    (h : IsIso (toSimplicialGeometricHomotopyCategory.map f)) :
    simplicialGeometricWeakEquivalences f := by
  let K := LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}
  let Q := toSimplicialGeometricHomotopyCategory.{u}
  let η := Localization.fac K (Localization.inverts K simplicialGeometricWeakEquivalences) Q
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2
  let := h
  apply (NatIso.isIso_map_iff η f).1
  change IsIso ((Localization.lift K (Localization.inverts K simplicialGeometricWeakEquivalences) Q).map
    (Q.map f))
  infer_instance

private theorem rightAnodyne_δ_zero :
    rightAnodyneExtensions (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  rw [SSet.stdSimplex.δ_zero_eq_const]
  exact (isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_const_stdSimplex_last 1)

private theorem joinExtensions_transport_projection {K C : SSet.{u}} {p q : K ⟶ C} {h : p = q} :
    eqToHom (congrArg joinExtensions h) ≫ joinExtensionsProjection q = joinExtensionsProjection p := by
  subst h; exact Category.id_comp _

private def pullbackFiberIso {A B C D : SSet.{u}} (p : A ⟶ D) (f : B ⟶ D)
    (v : C ⟶ B) (w : C ⟶ D) (hw : v ≫ f = w) :
    pullback (pullback.snd p f) v ≅ pullback p w where
  hom := pullback.lift (pullback.fst _ _ ≫ pullback.fst p f) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
      Category.assoc, hw])
  inv := pullback.lift
    (pullback.lift (pullback.fst p w) (pullback.snd p w ≫ v)
      (by rw [pullback.condition, Category.assoc, hw]))
    (pullback.snd p w)
    (by rw [pullback.lift_snd])
  hom_inv_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_snd_assoc,
          Category.id_comp]
        exact (pullback.condition (f := pullback.snd p f) (g := v)).symm
    · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
    · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]

private theorem const_comp_eq {X Y : SSet.{u}} (x : X _⦋0⦌) (f : X ⟶ Y) :
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ f = SSet.const (f.app (op ⦋0⦌) x) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]

private theorem quasicategory_of_iso {X Y : SSet.{u}} [X.Quasicategory] (e : X ≅ Y) :
    Y.Quasicategory := by
  refine ⟨fun n i f h₀ hₙ ↦ ?_⟩
  obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling h₀ hₙ (f ≫ e.inv)
  refine ⟨g ≫ e.hom, ?_⟩
  rw [← Category.assoc, ← hg, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem leftJoinExtensions_transport_projection {K C : SSet.{u}} {p q : K ⟶ C} {h : p = q} :
    eqToHom (congrArg leftJoinExtensions h) ≫ leftJoinExtensionsProjection q =
      leftJoinExtensionsProjection p := by
  subst h; exact Category.id_comp _

private def leftJoinExtensionsPostcompIso {K C D : SSet.{u}} (p : K ⟶ C) (e : C ≅ D) :
    leftJoinExtensions p ≅ leftJoinExtensions (p ≫ e.hom) where
  hom := leftJoinExtensionsPostcomp p e.hom
  inv := leftJoinExtensionsPostcomp (p ≫ e.hom) e.inv ≫
    eqToHom (congrArg leftJoinExtensions (by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]))
  hom_inv_id := by
    have hpe : (p ≫ e.hom) ≫ e.inv = p := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hright : ∀ {p₁ p₂ : K ⟶ C} (h : p₁ = p₂) {d} (z : (leftJoinExtensions p₁).obj d),
        ((eqToHom (congrArg leftJoinExtensions h)).app d z).right = z.right := by
      intro p₁ p₂ h d z; subst h; rfl
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    apply Under.UnderMorphism.ext
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
      hright hpe]
    change (s.right ≫ e.hom) ≫ e.inv = s.right
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  inv_hom_id := by
    have hpe : (p ≫ e.hom) ≫ e.inv = p := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hright : ∀ {p₁ p₂ : K ⟶ C} (h : p₁ = p₂) {d} (z : (leftJoinExtensions p₁).obj d),
        ((eqToHom (congrArg leftJoinExtensions h)).app d z).right = z.right := by
      intro p₁ p₂ h d z; subst h; rfl
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    apply Under.UnderMorphism.ext
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app, ConcreteCategory.comp_apply]
    change (((eqToHom (congrArg leftJoinExtensions hpe)).app d
      ((leftJoinExtensionsPostcomp (p ≫ e.hom) e.inv).app d s)).right) ≫ e.hom = s.right
    rw [hright hpe]
    change (s.right ≫ e.inv) ≫ e.hom = s.right
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private def rightMappingSpaceIsoOfIso {X Y : SSet.{u}} (e : X ≅ Y) (x y : X _⦋0⦌) :
    LeanFormalizations.Quasicategories.rightMappingSpace x y ≅
      LeanFormalizations.Quasicategories.rightMappingSpace
        (e.hom.app (op ⦋0⦌) x) (e.hom.app (op ⦋0⦌) y) where
  hom := LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom x y
  inv := LeanFormalizations.Quasicategories.rightMappingSpaceMapTo e.inv _ _
    (by change (e.hom ≫ e.inv).app (op ⦋0⦌) x = x; rw [Iso.hom_inv_id]; rfl)
    (by change (e.hom ≫ e.inv).app (op ⦋0⦌) y = y; rw [Iso.hom_inv_id]; rfl)
  hom_inv_id := by
    apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ x y).injective
    apply Subtype.ext
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMapTo_homEquiv,
      ← Category.id_comp (LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom x y),
      LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  inv_hom_id := by
    apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv,
      ← Category.id_comp (LeanFormalizations.Quasicategories.rightMappingSpaceMapTo _ _ _ _ _),
      LeanFormalizations.Quasicategories.rightMappingSpaceMapTo_homEquiv,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]

private def joinExtensionsPostcompIso {K C D : SSet.{u}} (p : K ⟶ C) (e : C ≅ D) :
    joinExtensions p ≅ joinExtensions (p ≫ e.hom) where
  hom := joinExtensionsPostcomp p e.hom
  inv := joinExtensionsPostcomp (p ≫ e.hom) e.inv ≫
    eqToHom (congrArg joinExtensions (by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]))
  hom_inv_id := by
    have hpe : (p ≫ e.hom) ≫ e.inv = p := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hright : ∀ {p₁ p₂ : K ⟶ C} (h : p₁ = p₂) {d} (z : (joinExtensions p₁).obj d),
        ((eqToHom (congrArg joinExtensions h)).app d z).right = z.right := by
      intro p₁ p₂ h d z; subst h; rfl
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    apply Under.UnderMorphism.ext
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
      hright hpe]
    change (s.right ≫ e.hom) ≫ e.inv = s.right
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  inv_hom_id := by
    have hpe : (p ≫ e.hom) ≫ e.inv = p := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hright : ∀ {p₁ p₂ : K ⟶ C} (h : p₁ = p₂) {d} (z : (joinExtensions p₁).obj d),
        ((eqToHom (congrArg joinExtensions h)).app d z).right = z.right := by
      intro p₁ p₂ h d z; subst h; rfl
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    apply Under.UnderMorphism.ext
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app, ConcreteCategory.comp_apply]
    change (((eqToHom (congrArg joinExtensions hpe)).app d
      ((joinExtensionsPostcomp (p ≫ e.hom) e.inv).app d s)).right) ≫ e.hom = s.right
    rw [hright hpe]
    change (s.right ≫ e.inv) ≫ e.hom = s.right
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem leftJoinExtensions_app_right_eq_adj {K X T : SSet.{u}} (p : K ⟶ X)
    (k : T ⟶ leftJoinExtensions p) (d : SimplexCategoryᵒᵖ) (s : T.obj d) :
    (k.app d s).right =
      (((simplicialJoinUnderRightAdjunction K).homEquiv (SSet.stdSimplex.obj d.unop) (Under.mk p)).symm
        (SSet.yonedaEquiv.symm s ≫ k)).right := by
  let f := ((simplicialJoinUnderRightAdjunction K).homEquiv (SSet.stdSimplex.obj d.unop) (Under.mk p)).symm
    (SSet.yonedaEquiv.symm s ≫ k)
  have hf : (simplicialJoinUnderRightAdjunction K).homEquiv (SSet.stdSimplex.obj d.unop) (Under.mk p) f =
      SSet.yonedaEquiv.symm s ≫ k := Equiv.apply_symm_apply _ _
  have happ : (((simplicialJoinUnderRightAdjunction K).homEquiv (SSet.stdSimplex.obj d.unop) (Under.mk p) f).app d
      (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj d.unop)))).right =
      ((SSet.yonedaEquiv.symm s ≫ k).app d (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj d.unop)))).right :=
    congrArg (fun g : SSet.stdSimplex.obj d.unop ⟶ leftJoinExtensions p ↦
      (g.app d (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj d.unop)))).right) hf
  have hlhs := simplicialJoinUnderRight_homEquiv_app_right f d (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj d.unop)))
  rw [Equiv.symm_apply_apply] at hlhs
  have hid : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (SSet.stdSimplex.obj d.unop) ×ₘ 𝟙 K) = 𝟙 _ :=
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _
  rw [hid, Category.id_comp] at hlhs
  have hrhs : ((SSet.yonedaEquiv.symm s ≫ k).app d (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj d.unop)))).right =
      (k.app d s).right := by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
    have hs : (SSet.yonedaEquiv.symm s).app d (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj d.unop))) = s := by
      have := SSet.yonedaEquiv_comp (𝟙 (SSet.stdSimplex.obj d.unop)) (SSet.yonedaEquiv.symm s)
      rw [Category.id_comp, Equiv.apply_symm_apply] at this
      exact this.symm
    rw [hs]
  exact hrhs.symm.trans (happ.symm.trans hlhs)

private theorem rightMappingSpaceMap_fst_app_right {X Y : SSet.{u}} (g : X ⟶ Y) (x y : X _⦋0⦌)
    (d : SimplexCategoryᵒᵖ) (s : (LeanFormalizations.Quasicategories.rightMappingSpace x y).obj d) :
    ((LeanFormalizations.Quasicategories.rightMappingSpaceMap g x y ≫
        pullback.fst (leftJoinExtensionsProjection (SSet.const (g.app (op ⦋0⦌) y)))
          (SSet.const (g.app (op ⦋0⦌) x))).app d s).right =
      ((pullback.fst (leftJoinExtensionsProjection (SSet.const y))
          (SSet.const x)).app d s).right ≫ g := by
  rw [leftJoinExtensions_app_right_eq_adj, leftJoinExtensions_app_right_eq_adj]
  have h := LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv g x y
    (SSet.yonedaEquiv.symm s)
  simp only [LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv, Equiv.trans_apply,
    LeanFormalizations.Quasicategories.homFiberAtVertexEquiv, Equiv.coe_fn_mk,
    Under.mk_hom, Category.assoc] at h
  exact h

private def edgeSliceOpIso {Y Y' : SSet.{u}} (eD : Y.op ≅ Y')
    (rMap : (Δ[1] : SSet.{u}) ⟶ Y) {opFa opC : Y' _⦋0⦌} (e_r_op : Y'.Edge opFa opC)
    (hrMap_op : (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map rMap ≫ eD.hom =
      SSet.yonedaEquiv.symm e_r_op.edge) :
    (joinExtensions rMap).op ≅ leftJoinExtensions (SSet.yonedaEquiv.symm e_r_op.edge) := by
  have : IsIso (leftJoinExtensionsRestrict (SSet.stdSimplex.opIso.{u} ⦋1⦌).inv
      (SSet.opFunctor.map rMap)) := isIso_leftJoinExtensionsRestrict _ _
  exact joinExtensionsOpIso rMap ≪≫
    asIso (leftJoinExtensionsRestrict (SSet.stdSimplex.opIso.{u} ⦋1⦌).inv
      (SSet.opFunctor.map rMap)) ≪≫
    leftJoinExtensionsPostcompIso ((SSet.stdSimplex.opIso.{u} ⦋1⦌).inv ≫
      SSet.opFunctor.map rMap) eD ≪≫
    eqToIso (congrArg leftJoinExtensions (by rw [Category.assoc]; exact hrMap_op))

private theorem edgeSliceOpIso_projection {Y Y' : SSet.{u}} (eD : Y.op ≅ Y')
    (rMap : (Δ[1] : SSet.{u}) ⟶ Y) {opFa opC : Y' _⦋0⦌} (e_r_op : Y'.Edge opFa opC)
    (hrMap_op : (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map rMap ≫ eD.hom =
      SSet.yonedaEquiv.symm e_r_op.edge) :
    (edgeSliceOpIso eD rMap e_r_op hrMap_op).hom ≫
        leftJoinExtensionsProjection (SSet.yonedaEquiv.symm e_r_op.edge) =
      SSet.opFunctor.map (joinExtensionsProjection rMap) ≫ eD.hom := by
  dsimp only [edgeSliceOpIso, leftJoinExtensionsPostcompIso]
  simp only [Iso.trans_hom, asIso_hom, eqToIso.hom, Category.assoc]
  rw [leftJoinExtensions_transport_projection (h := by rw [Category.assoc]; exact hrMap_op),
    leftJoinExtensionsPostcomp_projection, ← Category.assoc _ _ eD.hom,
    leftJoinExtensionsRestrict_projection, ← Category.assoc _ _ eD.hom,
    joinExtensionsOpIso_projection]

private theorem edgeSliceOpIso_app_right {Y Y' : SSet.{u}} (eD : Y.op ≅ Y')
    (rMap : (Δ[1] : SSet.{u}) ⟶ Y) {opFa opC : Y' _⦋0⦌} (e_r_op : Y'.Edge opFa opC)
    (hrMap_op : (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map rMap ≫ eD.hom =
      SSet.yonedaEquiv.symm e_r_op.edge)
    (d : SimplexCategoryᵒᵖ) (s : (joinExtensions rMap).op.obj d) :
    ((edgeSliceOpIso eD rMap e_r_op hrMap_op).hom.app d s).right =
      (simplicialJoinBifunctor.map (𝟙 (SSet.stdSimplex.obj d.unop) ×ₘ (SSet.stdSimplex.opIso ⦋1⦌).inv) ≫
        (oppositeUnderJoinSimplexIso Δ[1] d.unop).inv ≫
        SSet.opFunctor.map (SSet.opObjEquiv s).right) ≫ eD.hom := by
  have hright : ∀ {p₁ p₂ : (Δ[1] : SSet.{u}) ⟶ Y'} (h : p₁ = p₂) (z : (leftJoinExtensions p₁).obj d),
      ((eqToHom (congrArg leftJoinExtensions h)).app d z).right = z.right := by
    intro p₁ p₂ h z; subst h; rfl
  dsimp only [edgeSliceOpIso, leftJoinExtensionsPostcompIso, Iso.trans_hom, asIso_hom, eqToIso.hom]
  rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    hright (by rw [Category.assoc]; exact hrMap_op)]
  change ((leftJoinExtensionsRestrict _ _).app d ((joinExtensionsOpIso rMap).hom.app d s)).right ≫ eD.hom = _
  rw [← Category.assoc]
  congr 1
  change simplicialJoinBifunctor.map (𝟙 (SSet.stdSimplex.obj d.unop) ×ₘ (SSet.stdSimplex.opIso ⦋1⦌).inv) ≫
    ((joinExtensionsOpIso rMap).hom.app d s).right = _
  rw [joinExtensionsOpIso_hom_app_right, Category.assoc]

private theorem rightMappingSpaceMap_fst {X Y : SSet.{u}} (g : X ⟶ Y) (x y : X _⦋0⦌) :
    LeanFormalizations.Quasicategories.rightMappingSpaceMap g x y ≫
      pullback.fst (leftJoinExtensionsProjection (SSet.const (g.app (op ⦋0⦌) y)))
        (SSet.const (g.app (op ⦋0⦌) x)) =
    pullback.fst (leftJoinExtensionsProjection (SSet.const y)) (SSet.const x) ≫
      leftJoinExtensionsPostcomp (SSet.const y) g ≫
      eqToHom (congrArg leftJoinExtensions (const_comp_eq y g)) := by
  have hright : ∀ {p₁ p₂ : (Δ[0] : SSet.{u}) ⟶ Y} (h : p₁ = p₂) {d} (z : (leftJoinExtensions p₁).obj d),
      ((eqToHom (congrArg leftJoinExtensions h)).app d z).right = z.right := by
    intro p₁ p₂ h d z; subst h; rfl
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  apply Under.UnderMorphism.ext
  rw [rightMappingSpaceMap_fst_app_right]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [hright (const_comp_eq y g)]
  rfl

private theorem leftMappingSpace_postcomp_op_comm
    {X Y X' Y' : SSet.{u}} (F : X ⟶ Y) (Fop : X' ⟶ Y')
    (eB : X.op ≅ X') (eD : Y.op ≅ Y')
    (hNatOp : SSet.opFunctor.map F ≫ eD.hom = eB.hom ≫ Fop)
    (a y : X _⦋0⦌)
    (hFy_op : eD.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm (F.app (op ⦋0⦌) y)) =
      Fop.app (op ⦋0⦌) (eB.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm y)))
    (hFa_op : eD.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm (F.app (op ⦋0⦌) a)) =
      Fop.app (op ⦋0⦌) (eB.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm a))) :
    let Fa := F.app (op ⦋0⦌) a
    let Fy := F.app (op ⦋0⦌) y
    let postF : joinExtensions (SSet.const a : (Δ[0] : SSet.{u}) ⟶ X) ⟶
        joinExtensions (SSet.const Fa : (Δ[0] : SSet.{u}) ⟶ Y) :=
      joinExtensionsPostcomp (SSet.const a) F ≫
        eqToHom (congrArg joinExtensions (const_comp_eq a F))
    let f₁y : pullback (joinExtensionsProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ X))
          (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) ⟶
        pullback (joinExtensionsProjection (SSet.const Fa : (Δ[0] : SSet.{u}) ⟶ Y))
          (SSet.const Fy : (Δ[0] : SSet.{u}) ⟶ Y) :=
      pullback.lift (pullback.fst (joinExtensionsProjection (SSet.const a)) (SSet.const y) ≫ postF)
        (pullback.snd (joinExtensionsProjection (SSet.const a)) (SSet.const y))
        (by
          dsimp only [postF]
          rw [Category.assoc, Category.assoc,
            joinExtensions_transport_projection (h := const_comp_eq a F),
            joinExtensionsPostcomp_projection, pullback.condition_assoc, const_comp_eq])
    SSet.opFunctor.map f₁y ≫
      (leftMappingSpaceOpIso Fa Fy).hom ≫
      (rightMappingSpaceIsoOfIso eD (SSet.opObjEquiv.symm Fy) (SSet.opObjEquiv.symm Fa)).hom =
    (leftMappingSpaceOpIso a y).hom ≫
      (rightMappingSpaceIsoOfIso eB (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm a)).hom ≫
      LeanFormalizations.Quasicategories.rightMappingSpaceMap Fop
        (eB.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm y))
        (eB.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm a)) ≫
      eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace hFy_op.symm hFa_op.symm) := by
  intro Fa Fy postF f₁y
  apply pullback.hom_ext
  · have hEq_fst : ∀ {S : SSet.{u}} {x₁ x₂ y₁ y₂ : S _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂),
        (eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace hx hy) :
          LeanFormalizations.Quasicategories.rightMappingSpace x₁ y₁ ⟶
          LeanFormalizations.Quasicategories.rightMappingSpace x₂ y₂) ≫
        pullback.fst (leftJoinExtensionsProjection (SSet.const y₂)) (SSet.const x₂) =
        pullback.fst (leftJoinExtensionsProjection (SSet.const y₁)) (SSet.const x₁) ≫
          eqToHom (by rw [hy]) := by
      intro S x₁ x₂ y₁ y₂ hx hy; subst hx hy; simp
    have hright : ∀ {S : SSet.{u}} {K : SSet.{u}} {p₁ p₂ : K ⟶ S} (h : p₁ = p₂) {d}
        (z : (leftJoinExtensions p₁).obj d),
        ((eqToHom (congrArg leftJoinExtensions h)).app d z).right = z.right := by
      intro S K p₁ p₂ h d z; subst h; rfl
    have hright_j : ∀ {S : SSet.{u}} {K : SSet.{u}} {p₁ p₂ : K ⟶ S} (h : p₁ = p₂) {d}
        (z : (joinExtensions p₁).obj d),
        ((eqToHom (congrArg joinExtensions h)).app d z).right = z.right := by
      intro S K p₁ p₂ h d z; subst h; rfl
    dsimp only [rightMappingSpaceIsoOfIso]
    simp only [Category.assoc]
    rw [rightMappingSpaceMap_fst, hEq_fst hFy_op.symm hFa_op.symm,
      ← Category.assoc (LeanFormalizations.Quasicategories.rightMappingSpaceMap Fop _ _),
      rightMappingSpaceMap_fst, Category.assoc, Category.assoc,
      ← Category.assoc (LeanFormalizations.Quasicategories.rightMappingSpaceMap eB.hom _ _),
      rightMappingSpaceMap_fst,
      ← Category.assoc (leftMappingSpaceOpIso Fa Fy).hom, leftMappingSpaceOpIso_hom_fst,
      Category.assoc, Category.assoc,
      ← Category.assoc (leftMappingSpaceOpIso a y).hom, leftMappingSpaceOpIso_hom_fst,
      ← Category.assoc (SSet.opFunctor.map f₁y), ← SSet.opFunctor.map_comp,
      pullback.lift_fst, SSet.opFunctor.map_comp]
    simp only [Category.assoc]
    congr 1
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    apply Under.UnderMorphism.ext
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [hright (const_comp_eq _ eD.hom), hright (by rw [hFa_op]), hright (const_comp_eq _ Fop)]
    change (((oppositePointUndercategoryIso Fa).hom.app d
        ((SSet.opFunctor.map postF).app d s)).right) ≫ eD.hom =
      ((((eqToHom (congrArg leftJoinExtensions (const_comp_eq _ eB.hom))).app d
        ((leftJoinExtensionsPostcomp _ eB.hom).app d
          ((oppositePointUndercategoryIso a).hom.app d s))).right) ≫ Fop)
    rw [hright (const_comp_eq _ eB.hom)]
    change (((oppositePointUndercategoryIso Fa).hom.app d
        ((SSet.opFunctor.map postF).app d s)).right) ≫ eD.hom =
      ((((oppositePointUndercategoryIso a).hom.app d s).right ≫ eB.hom) ≫ Fop)
    rw [oppositePointUndercategoryIso_app_right, oppositePointUndercategoryIso_app_right]
    have hpostF_app : (SSet.opObjEquiv ((SSet.opFunctor.map postF).app d s)).right =
        (SSet.opObjEquiv s).right ≫ F := by
      change ((postF.app (op d.unop)) (SSet.opObjEquiv s)).right = _
      dsimp only [postF]
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [hright_j (const_comp_eq a F)]; rfl
    rw [hpostF_app, SSet.opFunctor.map_comp, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, hNatOp]
    simp only [Category.assoc]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem leftMappingSpace_edgeRestrict_op_comm
    {Y Y' : SSet.{u}} (eD : Y.op ≅ Y')
    (rMap : (Δ[1] : SSet.{u}) ⟶ Y)
    (i : Fin 2) (v : Y _⦋0⦌) (hri : SSet.stdSimplex.δ i ≫ rMap = SSet.const v)
    (Fy : Y _⦋0⦌)
    {opFa opC : Y' _⦋0⦌} (e_r_op : Y'.Edge opFa opC)
    (_hrMap_op : (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map rMap ≫ eD.hom =
      SSet.yonedaEquiv.symm e_r_op.edge)
    (eR_slice : (joinExtensions rMap).op ≅ leftJoinExtensions (SSet.yonedaEquiv.symm e_r_op.edge))
    (heR_app : ∀ d s, (eR_slice.hom.app d s).right =
      (simplicialJoinBifunctor.map (𝟙 (SSet.stdSimplex.obj d.unop) ×ₘ (SSet.stdSimplex.opIso ⦋1⦌).inv) ≫
        (oppositeUnderJoinSimplexIso Δ[1] d.unop).inv ≫
        SSet.opFunctor.map (SSet.opObjEquiv s).right) ≫ eD.hom)
    (eR_fib : (pullback (joinExtensionsProjection rMap) (SSet.const Fy)).op ≅
      pullback (leftJoinExtensionsProjection (SSet.yonedaEquiv.symm e_r_op.edge))
        (SSet.const (eD.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm Fy))))
    (heR_fib_fst : eR_fib.hom ≫ pullback.fst
        (leftJoinExtensionsProjection (SSet.yonedaEquiv.symm e_r_op.edge))
        (SSet.const (eD.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm Fy))) =
      SSet.opFunctor.map (pullback.fst (joinExtensionsProjection rMap) (SSet.const Fy)) ≫ eR_slice.hom)
    (hri_op : SSet.stdSimplex.δ i.rev ≫ SSet.yonedaEquiv.symm e_r_op.edge =
      SSet.const (eD.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm v))) :
    let resI := joinExtensionsRestrictTo (SSet.stdSimplex.δ i) hri
    let πy : pullback (joinExtensionsProjection rMap) (SSet.const Fy : (Δ[0] : SSet.{u}) ⟶ Y) ⟶
        pullback (joinExtensionsProjection (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Y))
          (SSet.const Fy : (Δ[0] : SSet.{u}) ⟶ Y) :=
      pullback.lift (pullback.fst _ _ ≫ resI) (pullback.snd _ _)
        (by rw [Category.assoc, joinExtensionsRestrictTo_projection, pullback.condition])
    SSet.opFunctor.map πy ≫
      (leftMappingSpaceOpIso v Fy).hom ≫
      (rightMappingSpaceIsoOfIso eD (SSet.opObjEquiv.symm Fy) (SSet.opObjEquiv.symm v)).hom =
    eR_fib.hom ≫
      LeanFormalizations.Quasicategories.coneFiberRestrictTo
        (SSet.stdSimplex.δ i.rev) hri_op (eD.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm Fy)) := by
  intro resI πy
  apply pullback.hom_ext
  · have hright : ∀ {S : SSet.{u}} {K : SSet.{u}} {p₁ p₂ : K ⟶ S} (h : p₁ = p₂) {d}
        (z : (leftJoinExtensions p₁).obj d),
        ((eqToHom (congrArg leftJoinExtensions h)).app d z).right = z.right := by
      intro S K p₁ p₂ h d z; subst h; rfl
    have hright_j : ∀ {S : SSet.{u}} {K : SSet.{u}} {p₁ p₂ : K ⟶ S} (h : p₁ = p₂) {d}
        (z : (joinExtensions p₁).obj d),
        ((eqToHom (congrArg joinExtensions h)).app d z).right = z.right := by
      intro S K p₁ p₂ h d z; subst h; rfl
    have hδ_op : SSet.stdSimplex.δ i.rev ≫ (SSet.stdSimplex.opIso.{u} ⦋1⦌).inv =
        (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.stdSimplex.δ i) := by
      have h := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ i.rev)
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ i.rev) = SimplexCategory.δ i := by
        ext k; fin_cases i <;> fin_cases k <;> rfl
      rw [hrev] at h
      exact h
    have hjoin_nat : ∀ (d : SimplexCategoryᵒᵖ) (s : (joinExtensions rMap).op.obj d),
        (oppositeUnderJoinSimplexIso Δ[0] d.unop).inv ≫
          SSet.opFunctor.map (simplicialJoinBifunctor.map
            (SSet.stdSimplex.δ i ×ₘ 𝟙 (SSet.stdSimplex.obj d.unop)) ≫ (SSet.opObjEquiv s).right) =
        simplicialJoinBifunctor.map
          (𝟙 (SSet.stdSimplex.obj d.unop) ×ₘ SSet.opFunctor.map (SSet.stdSimplex.δ i)) ≫
          (oppositeUnderJoinSimplexIso Δ[1] d.unop).inv ≫
          SSet.opFunctor.map (SSet.opObjEquiv s).right := by
      intro d s
      have hr := congrArg (fun g ↦ (g.app d s).right)
        (joinExtensionsOpIso_restrict (SSet.stdSimplex.δ i) rMap)
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hr
      rw [joinExtensionsOpIso_hom_app_right, hright (SSet.opFunctor.map_comp _ _).symm] at hr
      change (oppositeUnderJoinSimplexIso Δ[0] d.unop).inv ≫
          SSet.opFunctor.map (simplicialJoinBifunctor.map
            (SSet.stdSimplex.δ i ×ₘ 𝟙 (SSet.stdSimplex.obj d.unop)) ≫ (SSet.opObjEquiv s).right) =
        simplicialJoinBifunctor.map
          (𝟙 (SSet.stdSimplex.obj d.unop) ×ₘ SSet.opFunctor.map (SSet.stdSimplex.δ i)) ≫
          ((joinExtensionsOpIso rMap).hom.app d s).right at hr
      rwa [joinExtensionsOpIso_hom_app_right] at hr
    dsimp only [rightMappingSpaceIsoOfIso]
    simp only [Category.assoc]
    rw [rightMappingSpaceMap_fst, ← Category.assoc (leftMappingSpaceOpIso v Fy).hom,
      leftMappingSpaceOpIso_hom_fst, Category.assoc,
      ← Category.assoc (SSet.opFunctor.map πy),
      ← SSet.opFunctor.map_comp, pullback.lift_fst, SSet.opFunctor.map_comp,
      LeanFormalizations.Quasicategories.coneFiberRestrictTo_fst,
      ← Category.assoc eR_fib.hom, heR_fib_fst]
    simp only [Category.assoc]
    congr 1
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    apply Under.UnderMorphism.ext
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, leftJoinExtensionsRestrictTo]
    rw [hright (const_comp_eq _ eD.hom), hright hri_op]
    change (((oppositePointUndercategoryIso v).hom.app d
        ((SSet.opFunctor.map resI).app d s)).right) ≫ eD.hom =
      simplicialJoinBifunctor.map (𝟙 (SSet.stdSimplex.obj d.unop) ×ₘ SSet.stdSimplex.δ i.rev) ≫
        ((eR_slice.hom.app d s).right)
    rw [oppositePointUndercategoryIso_app_right, heR_app]
    have hres_app : (SSet.opObjEquiv ((SSet.opFunctor.map resI).app d s)).right =
        simplicialJoinBifunctor.map (SSet.stdSimplex.δ i ×ₘ 𝟙 (SSet.stdSimplex.obj d.unop)) ≫
          (SSet.opObjEquiv s).right := by
      change ((resI.app (op d.unop)) (SSet.opObjEquiv s)).right = _
      dsimp only [resI, joinExtensionsRestrictTo]
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [hright_j hri]; rfl
    have hmap : ∀ {A B C D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C),
        simplicialJoinBifunctor.map (𝟙 D ×ₘ f) ≫ simplicialJoinBifunctor.map (𝟙 D ×ₘ g) =
          simplicialJoinBifunctor.map (𝟙 D ×ₘ (f ≫ g)) := fun f g ↦ by
      rw [← Functor.map_comp, prod_comp, Category.id_comp]
    rw [hres_app, hjoin_nat d s]
    simp only [← Category.assoc]
    congr 3
    exact (hmap _ _).trans ((congrArg (fun k ↦ simplicialJoinBifunctor.map (𝟙 _ ×ₘ k)) hδ_op.symm).trans (hmap _ _).symm)
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

set_option maxHeartbeats 400000 in
/-- In `Q = toSimplicialGeometricHomotopyCategory`, restricting an edge cone fiber to its source
and postcomposing with `rightMappingSpacePostcompose` equals restricting to its target,
using public cylinder-prism composition (`ComposesOver` + `rightMappingSpacePostcompose_composesOver`). -/
private theorem toSimplicialGeometric_coneFiberRestrictTo_δ1_comp_postcompose
    {X : SSet.{u + 2}} [X.Quasicategory] (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : X.Edge y z) :
    let Q := toSimplicialGeometricHomotopyCategory.{u + 2}
    let hδ1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.const y :=
      e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y)
    let hδ0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.const z :=
      e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z)
    Q.map (LeanFormalizations.Quasicategories.coneFiberRestrictTo (SSet.stdSimplex.δ (1 : Fin 2)) hδ1 x) ≫
      Q.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose x e) =
    Q.map (LeanFormalizations.Quasicategories.coneFiberRestrictTo (SSet.stdSimplex.δ (0 : Fin 2)) hδ0 x) := by
  intro Q hδ1 hδ0
  let Kcat := LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u + 2}
  let I : SSet.{u + 2} := Δ[1]
  let d : I ⟶ X := SSet.yonedaEquiv.symm e.edge
  let U : SSet.{u + 2} := pullback (leftJoinExtensionsProjection d) (SSet.const x : (Δ[0] : SSet.{u + 2}) ⟶ X)
  let src := LeanFormalizations.Quasicategories.coneFiberRestrictTo (SSet.stdSimplex.δ (1 : Fin 2)) hδ1 x
  let tgt := LeanFormalizations.Quasicategories.coneFiberRestrictTo (SSet.stdSimplex.δ (0 : Fin 2)) hδ0 x
  let prism {V : SSet.{u + 2}} {a b : X _⦋0⦌} (p : V ⟶ cylinderMappingFiber a b) : V ⊗ I ⟶ X :=
    (β_ V I).hom ≫ (cylinderMappingFiberHomEquiv a b p).val
  have prism_pre : ∀ {V W : SSet.{u + 2}} {a b : X _⦋0⦌}
      (p : V ⟶ cylinderMappingFiber a b) (u : W ⟶ V),
      (u ▷ I) ≫ prism p = prism (u ≫ p) := fun p u ↦ by
    dsimp only [prism]
    rw [cylinderMappingFiberHomEquiv_naturality, ← Category.assoc, ← Category.assoc]
    rfl
  have prism_start : ∀ {V : SSet.{u + 2}} {a b : X _⦋0⦌} (p : V ⟶ cylinderMappingFiber a b),
      HigherToposTheory.IntervalCorrespondence.intervalFace V 0 ≫ prism p = SSet.const a := fun {V a b} p ↦ by
    dsimp only [prism]
    change SSet.ι₀ ≫ (β_ V I).hom ≫ (cylinderMappingFiberHomEquiv a b p).val = _
    rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint]
    exact (cylinderMappingFiberHomEquiv a b p).property.1
  have prism_end : ∀ {V : SSet.{u + 2}} {a b : X _⦋0⦌} (p : V ⟶ cylinderMappingFiber a b),
      HigherToposTheory.IntervalCorrespondence.intervalFace V 1 ≫ prism p = SSet.const b := fun {V a b} p ↦ by
    dsimp only [prism]
    change SSet.ι₁ ≫ (β_ V I).hom ≫ (cylinderMappingFiberHomEquiv a b p).val = _
    rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint]
    exact (cylinderMappingFiberHomEquiv a b p).property.2
  have comp_iff : ∀ {V : SSet.{u + 2}} {a b c : ((ihom V).obj X) _⦋0⦌}
      (f : Edge a b) (g : Edge b c) (k : Edge a c) {F G H : V ⊗ I ⟶ X}
      (_hf : curry F = SSet.yonedaEquiv.symm f.edge)
      (_hg : curry G = SSet.yonedaEquiv.symm g.edge)
      (_hk : curry H = SSet.yonedaEquiv.symm k.edge),
      HigherToposTheory.WeakExponentialLimit.ComposesOver F G H ↔
        SSet.HomotopyCategory.homMk f ≫ SSet.HomotopyCategory.homMk g = SSet.HomotopyCategory.homMk k := by
    intro V a b c f g k F G H hf hg hk
    let M := (ihom V).obj X
    let : M.Quasicategory := functorSimplicialSet_quasicategory V X
    have face (i : Fin 3) (s : V ⊗ Δ[2] ⟶ X) (K' : V ⊗ I ⟶ X) (e' : M _⦋1⦌)
        (he' : curry K' = SSet.yonedaEquiv.symm e') :
        V ◁ SSet.stdSimplex.δ i ≫ s = K' ↔ M.δ i (SSet.yonedaEquiv (curry s)) = e' := by
      rw [← (SSet.yonedaEquiv.symm.injective.eq_iff),
        ← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
        ← curry_natural_left, ← he']
      exact ⟨congrArg curry, fun h ↦ curry_injective h⟩
    constructor
    · rintro ⟨s, h₂, h₀, h₁⟩
      exact SSet.HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv (curry s))
        ((face 2 s F _ hf).1 h₂) ((face 0 s G _ hg).1 h₀) ((face 1 s H _ hk).1 h₁))
    · intro h
      obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
      let s := uncurry (SSet.yonedaEquiv.symm t.simplex)
      refine ⟨s, (face 2 s F _ hf).2 ?_, (face 0 s G _ hg).2 ?_, (face 1 s H _ hk).2 ?_⟩ <;>
        rw [show curry s = _ from curry_uncurry _, Equiv.apply_symm_apply]
      · exact t.d₂
      · exact t.d₀
      · exact t.d₁
  have diagram_square : ∀ {V : SSet.{u + 2}} {a b c d' : ((ihom V).obj X) _⦋0⦌}
      (f : Edge a b) (g : Edge b d') (h : Edge a c) (k : Edge c d')
      (s : (V ⊗ I) ⊗ I ⟶ X)
      (_hf : curry (HigherToposTheory.IntervalCorrespondence.intervalFace (V ⊗ I) 0 ≫ s) =
        SSet.yonedaEquiv.symm f.edge)
      (_hg : curry ((HigherToposTheory.IntervalCorrespondence.intervalFace V 1 ▷ I) ≫ s) =
        SSet.yonedaEquiv.symm g.edge)
      (_hh : curry ((HigherToposTheory.IntervalCorrespondence.intervalFace V 0 ▷ I) ≫ s) =
        SSet.yonedaEquiv.symm h.edge)
      (_hk : curry (HigherToposTheory.IntervalCorrespondence.intervalFace (V ⊗ I) 1 ≫ s) =
        SSet.yonedaEquiv.symm k.edge),
      SSet.HomotopyCategory.homMk f ≫ SSet.HomotopyCategory.homMk g =
        SSet.HomotopyCategory.homMk h ≫ SSet.HomotopyCategory.homMk k := by
    intro V a b c d' f g h k s hf hg hh hk
    let s' : I ⊗ I ⟶ (ihom V).obj X := curry ((α_ V I I).inv ≫ s)
    have hf' : SSet.ι₀ ≫ s' = SSet.yonedaEquiv.symm f.edge := by
      change HigherToposTheory.IntervalCorrespondence.intervalFace I 0 ≫ curry ((α_ V I I).inv ≫ s) = _
      rw [← curry_natural_left, ← Category.assoc]; exact hf
    have hg' : leftCylinderEndpoint 1 I ≫ s' = SSet.yonedaEquiv.symm g.edge := by
      rw [← curry_natural_left, ← Category.assoc]; exact hg
    have hh' : leftCylinderEndpoint 0 I ≫ s' = SSet.yonedaEquiv.symm h.edge := by
      rw [← curry_natural_left, ← Category.assoc]; exact hh
    have hk' : SSet.ι₁ ≫ s' = SSet.yonedaEquiv.symm k.edge := by
      change HigherToposTheory.IntervalCorrespondence.intervalFace I 1 ≫ curry ((α_ V I I).inv ≫ s) = _
      rw [← curry_natural_left, ← Category.assoc]; exact hk
    let M := (ihom V).obj X
    let t := SSet.yonedaEquiv (LeanFormalizations.Quasicategories.SimplicialSquareGluing.triangle10 ≫ s')
    let t' := SSet.yonedaEquiv (LeanFormalizations.Quasicategories.SimplicialSquareGluing.triangle01 ≫ s')
    have δ10₂ : SSet.stdSimplex.δ 2 ≫
        LeanFormalizations.Quasicategories.SimplicialSquareGluing.triangle10.{u + 2} = SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [LeanFormalizations.Quasicategories.SimplicialSquareGluing.triangle10,
          Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd,
          SSet.ι₀_fst, SSet.ι₀_snd] <;> decide
    have δ10₀ : SSet.stdSimplex.δ 0 ≫
        LeanFormalizations.Quasicategories.SimplicialSquareGluing.triangle10.{u + 2} =
        leftCylinderEndpoint 1 I := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [LeanFormalizations.Quasicategories.SimplicialSquareGluing.triangle10,
          leftCylinderEndpoint, Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_snd] <;> decide
    have δ01₂ : SSet.stdSimplex.δ 2 ≫
        LeanFormalizations.Quasicategories.SimplicialSquareGluing.triangle01.{u + 2} =
        leftCylinderEndpoint 0 I := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [LeanFormalizations.Quasicategories.SimplicialSquareGluing.triangle01,
          leftCylinderEndpoint, Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_snd] <;> decide
    have δ01₀ : SSet.stdSimplex.δ 0 ≫
        LeanFormalizations.Quasicategories.SimplicialSquareGluing.triangle01.{u + 2} = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [LeanFormalizations.Quasicategories.SimplicialSquareGluing.triangle01,
          Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd,
          SSet.ι₁_fst, SSet.ι₁_snd] <;> decide
    have face {i : Fin 3} {v : (Δ[2] : SSet.{u + 2}) ⟶ M} {e' : M _⦋1⦌}
        (he' : SSet.stdSimplex.δ i ≫ v = SSet.yonedaEquiv.symm e') :
        M.δ i (SSet.yonedaEquiv v) = e' := by
      apply SSet.yonedaEquiv.symm.injective
      rwa [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
    have h₂ : M.δ 2 t = f.edge := face (by rw [← Category.assoc, δ10₂, hf'])
    have h₀ : M.δ 0 t = g.edge := face (by rw [← Category.assoc, δ10₀, hg'])
    let eMid : Edge a d' := Edge.mk (M.δ 1 t)
      (by
        have h1 := (SSet.δ_comp_δ_apply (S := M) (by decide : (1 : Fin 2) ≤ (1 : Fin 2)) t).symm
        change M.δ 1 (M.δ 1 t) = M.δ 1 (M.δ 2 t) at h1
        change M.δ 1 (M.δ 1 t) = a
        rw [h1, h₂, f.src_eq])
      (by
        have h0 := SSet.δ_comp_δ_apply (S := M) (by decide : (0 : Fin 2) ≤ (0 : Fin 2)) t
        change M.δ 0 (M.δ 1 t) = M.δ 0 (M.δ 0 t) at h0
        change M.δ 0 (M.δ 1 t) = d'
        rw [h0, h₀, g.tgt_eq])
    have h₁' : M.δ 1 t' = eMid.edge := by
      apply SSet.yonedaEquiv.symm.injective
      change SSet.yonedaEquiv.symm (M.δ 1 t') = SSet.yonedaEquiv.symm (M.δ 1 t)
      rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, ← SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← Category.assoc, ← Category.assoc,
        LeanFormalizations.Quasicategories.SimplicialSquareGluing.δ₁_triangle10,
        LeanFormalizations.Quasicategories.SimplicialSquareGluing.δ₁_triangle01]
    exact (SSet.HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (e₀₁ := f) (e₁₂ := g) (e₀₂ := eMid) t h₂ h₀ rfl)).trans
      (SSet.HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.mk (e₀₁ := h) (e₁₂ := k) (e₀₂ := eMid) t'
          (face (by rw [← Category.assoc, δ01₂, hh']))
          (face (by rw [← Category.assoc, δ01₀, hk'])) h₁')).symm
  have simplex_prism : ∀ (n : ℕ),
      (lift (𝟙 (Δ[n] : SSet.{u + 2})) (SSet.stdSimplex.isTerminalObj₀.from _) ▷ I) ≫
        HigherToposTheory.fatJoinCylinderComparison Δ[n] Δ[0] =
      (β_ _ _).hom ≫ cylinderToSuffixPointJoin n := fun n ↦ by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso n 0).hom).mp
    apply SSet.hom_ext; rintro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨a, t⟩
    apply SSet.stdSimplex.ext; intro j
    have hpt : ∀ (i : Fin 2), t j = i →
        ((lift (𝟙 (Δ[n] : SSet.{u + 2})) (SSet.stdSimplex.isTerminalObj₀.from _) ▷ I) ≫
          HigherToposTheory.fatJoinCylinderComparison Δ[n] Δ[0] ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso n 0).hom).app (op ⦋m⦌) (a, t) j =
        ((β_ _ _).hom ≫ cylinderToSuffixPointJoin n ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso n 0).hom).app (op ⦋m⦌) (a, t) j := by
      intro i hi
      let c0 : ⦋0⦌ ⟶ ⦋m⦌ := SimplexCategory.const ⦋0⦌ ⦋m⦌ j
      let a0 : (Δ[n] : SSet.{u + 2}) _⦋0⦌ := (Δ[n] : SSet.{u + 2}).map c0.op a
      let t0 : I _⦋0⦌ := I.map c0.op t
      have hEval : ∀ (g : (Δ[n] : SSet.{u + 2}) ⊗ I ⟶ (Δ[n + 0 + 1] : SSet.{u + 2})),
          (g.app (op ⦋m⦌) (a, t)) j = (g.app (op ⦋0⦌) (a0, t0)) 0 := fun g ↦ by
        have hn := ConcreteCategory.congr_hom (g.naturality c0.op)
          ((a, t) : ((Δ[n] : SSet.{u + 2}) ⊗ I) _⦋m⦌)
        exact (congrFun (congrArg DFunLike.coe hn) 0).symm
      rw [hEval, hEval]
      have h0 : t0 = SSet.stdSimplex.obj₀Equiv.symm i := by
        apply SSet.stdSimplex.ext; intro k; fin_cases k; exact hi
      rw [h0]
      fin_cases i
      · have hL : SSet.ι₀ ≫ (lift (𝟙 (Δ[n] : SSet.{u + 2})) (SSet.stdSimplex.isTerminalObj₀.from _) ▷ I) ≫
            HigherToposTheory.fatJoinCylinderComparison Δ[n] Δ[0] =
            SSet.ι₀ ≫ (β_ _ _).hom ≫ cylinderToSuffixPointJoin n := by
          rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, HigherToposTheory.ι₀_fatJoinCylinderComparison,
            CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, ← Category.assoc,
            ι₀_braiding_eq_leftCylinderEndpoint, (cylinderToSuffixPointJoin_endpoints n).1]; rfl
        have hEq := ConcreteCategory.congr_hom (NatTrans.congr_app
          (congrArg (· ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso n 0).hom) hL) (op ⦋0⦌)) a0
        exact congrFun (congrArg DFunLike.coe hEq) 0
      · have hR : SSet.ι₁ ≫ (lift (𝟙 (Δ[n] : SSet.{u + 2})) (SSet.stdSimplex.isTerminalObj₀.from _) ▷ I) ≫
            HigherToposTheory.fatJoinCylinderComparison Δ[n] Δ[0] =
            SSet.ι₁ ≫ (β_ _ _).hom ≫ cylinderToSuffixPointJoin n := by
          rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, HigherToposTheory.ι₁_fatJoinCylinderComparison,
            CartesianMonoidalCategory.lift_snd_assoc, ← Category.assoc,
            ι₁_braiding_eq_leftCylinderEndpoint, (cylinderToSuffixPointJoin_endpoints n).2]
          exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        have hEq := ConcreteCategory.congr_hom (NatTrans.congr_app
          (congrArg (· ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso n 0).hom) hR) (op ⦋0⦌)) a0
        exact congrFun (congrArg DFunLike.coe hEq) 0
    exact hpt (t j) rfl
  let E := (simplicialJoinUnderRightAdjunction I).homEquiv U (Under.mk d)
  let W := E.symm (pullback.fst (leftJoinExtensionsProjection d) (SSet.const x : (Δ[0] : SSet.{u + 2}) ⟶ X))
  have cone_face : ∀ {w : X _⦋0⦌} (i : (Δ[0] : SSet.{u + 2}) ⟶ I) (hi : i ≫ d = SSet.const w),
      (lift (𝟙 U) (SSet.stdSimplex.isTerminalObj₀.from U ≫ i) ▷ I) ≫
        HigherToposTheory.fatJoinCylinderComparison U I ≫ W.right =
      prism (LeanFormalizations.Quasicategories.coneFiberRestrictTo i hi x ≫
        rightMappingSpaceToCylinderFiber x w) := by
    intro w i hi
    let p := LeanFormalizations.Quasicategories.coneFiberRestrictTo i hi x
    have hp : p ≫ pullback.fst _ _ = E W ≫ leftJoinExtensionsRestrictTo i hi := by
      rw [show E W = _ from E.apply_symm_apply _]
      exact LeanFormalizations.Quasicategories.coneFiberRestrictTo_fst i hi x
    suffices h : ∀ {n : ℕ} (k : (Δ[n] : SSet.{u + 2}) ⟶ U),
        (k ▷ I) ≫ (lift (𝟙 U) (SSet.stdSimplex.isTerminalObj₀.from U ≫ i) ▷ I) ≫
          HigherToposTheory.fatJoinCylinderComparison U I ≫ W.right =
        (k ▷ I) ≫ prism (p ≫ rightMappingSpaceToCylinderFiber x w) by
      apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨a, t⟩
      have he := ConcreteCategory.congr_hom
        (NatTrans.congr_app (h (SSet.yonedaEquiv.symm a)) (op ⦋n⦌))
        ((SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u + 2})), t) : ((Δ[n] : SSet.{u + 2}) ⊗ I) _⦋n⦌)
      have hgen : (SSet.yonedaEquiv.symm a ▷ I).app (op ⦋n⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u + 2})), t) = (a, t) :=
        Prod.ext (SSet.yonedaEquiv_symm_app_id a) rfl
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, hgen] at he
      exact he
    intro n k
    let a := SSet.yonedaEquiv k
    have r : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[n] x w (k ≫ p)).val =
        simplicialJoinBifunctor.map (k ×ₘ i) ≫ W.right := by
      have hSimplex : ((pullback.fst (leftJoinExtensionsProjection (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ X))
            (SSet.const x : (Δ[0] : SSet.{u + 2}) ⟶ X)).app (op ⦋n⦌) (p.app (op ⦋n⦌) a)).right =
          (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[n] x w (k ≫ p)).val := by
        let pW : Under (Δ[0] : SSet.{u + 2}) := Under.mk (SSet.const w)
        let EW := (simplicialJoinUnderRightAdjunction Δ[0]).homEquiv Δ[n] pW
        let g : (Δ[n] : SSet.{u + 2}) ⟶ (leftJoinExtensionsArrow Δ[0] ⋙ Arrow.leftFunc).obj pW :=
          (k ≫ p) ≫ pullback.fst (leftJoinExtensionsProjection pW.hom) (SSet.const x)
        let w' := EW.symm g
        have hw := simplicialJoinUnderRight_homEquiv_app_right w' (op ⦋n⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u + 2})))
        rw [show EW w' = g from EW.apply_symm_apply g, ← SSet.yonedaEquiv_comp, Category.id_comp,
          Equiv.symm_apply_apply,
          show Prod.mkHom (𝟙 (Δ[n] : SSet.{u + 2})) (𝟙 (Δ[0] : SSet.{u + 2})) = 𝟙 _ from rfl,
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id, Category.id_comp] at hw
        have hg : SSet.yonedaEquiv g = (pullback.fst (leftJoinExtensionsProjection pW.hom)
            (SSet.const x)).app (op ⦋n⦌) (p.app (op ⦋n⦌) a) := by
          dsimp only [g, a]
          rw [Category.assoc, SSet.yonedaEquiv_comp]; rfl
        rw [hg] at hw
        exact hw
      rw [← hSimplex]
      change ((p ≫ pullback.fst _ _).app (op ⦋n⦌) a).right = _
      rw [hp]
      change ((leftJoinExtensionsRestrictTo i hi).app (op ⦋n⦌) ((E W).app (op ⦋n⦌) a)).right = _
      rw [leftJoinExtensionsRestrictTo_app_right, simplicialJoinUnderRight_homEquiv_app_right,
        ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id,
        show SSet.yonedaEquiv.symm a = k from Equiv.symm_apply_apply _ _]
      rfl
    have he : k ≫ lift (𝟙 U) (SSet.stdSimplex.isTerminalObj₀.from U ≫ i) =
        lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ (k ⊗ₘ i) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc,
        CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.tensorHom_snd,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc,
        Category.comp_id, Category.id_comp]
      rw [← Category.assoc,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (k ≫ _) (SSet.stdSimplex.isTerminalObj₀.from _)]
    rw [prism_pre, ← Category.assoc k p]
    dsimp only [prism]
    rw [rightMappingSpaceToCylinderFiber_computation, r,
      ← Category.assoc, ← comp_whiskerRight, he, comp_whiskerRight, Category.assoc,
      ← Category.assoc ((k ⊗ₘ i) ▷ I), HigherToposTheory.fatJoinCylinderComparison_naturality,
      Category.assoc, ← Category.assoc, simplex_prism, Category.assoc]
  have hComp1 : HigherToposTheory.WeakExponentialLimit.ComposesOver
      (prism (src ≫ rightMappingSpaceToCylinderFiber x y))
      (snd U I ≫ d)
      (prism (tgt ≫ rightMappingSpaceToCylinderFiber x z)) := by
    let s := HigherToposTheory.fatJoinCylinderComparison U I ≫ W.right
    have h₀ : HigherToposTheory.IntervalCorrespondence.intervalFace (U ⊗ I) 0 ≫ s = SSet.const x := by
      have h := simplicialJoinUnderRight_homEquiv_projection (U := U) (p := Under.mk d) W
      rw [show E W = _ from E.apply_symm_apply _] at h
      change SSet.ι₀ ≫ HigherToposTheory.fatJoinCylinderComparison U I ≫ W.right = _
      rw [← Category.assoc, HigherToposTheory.ι₀_fatJoinCylinderComparison, Category.assoc]
      change fst U I ≫ LeanFormalizations.Quasicategories.simplicialJoinInl U I ≫ W.right = _
      rw [← h]
      have hpc : pullback.fst (leftJoinExtensionsProjection d) (SSet.const x : (Δ[0] : SSet.{u + 2}) ⟶ X) ≫
          leftJoinExtensionsProjection d =
          pullback.snd (leftJoinExtensionsProjection d) (SSet.const x : (Δ[0] : SSet.{u + 2}) ⟶ X) ≫
            SSet.const x := pullback.condition
      change fst U I ≫ pullback.fst (leftJoinExtensionsProjection d) (SSet.const x) ≫
        leftJoinExtensionsProjection d = _
      rw [hpc, SSet.comp_const, SSet.comp_const]
    have h₁ : HigherToposTheory.IntervalCorrespondence.intervalFace (U ⊗ I) 1 ≫ s = snd U I ≫ d := by
      change SSet.ι₁ ≫ HigherToposTheory.fatJoinCylinderComparison U I ≫ W.right = _
      rw [← Category.assoc, HigherToposTheory.ι₁_fatJoinCylinderComparison, Category.assoc]
      exact congrArg (snd U I ≫ ·) (Under.w W)
    have hf : (HigherToposTheory.IntervalCorrespondence.intervalFace U 0 ▷ I) ≫ s =
        prism (src ≫ rightMappingSpaceToCylinderFiber x y) := by
      have t := cone_face (SSet.stdSimplex.δ (1 : Fin 2)) hδ1
      conv_lhs at t => rw [SSet.stdSimplex.δ_one_eq_const, SSet.comp_const]
      exact t
    have hg : (HigherToposTheory.IntervalCorrespondence.intervalFace U 1 ▷ I) ≫ s =
        prism (tgt ≫ rightMappingSpaceToCylinderFiber x z) := by
      have t := cone_face (SSet.stdSimplex.δ (0 : Fin 2)) hδ0
      conv_lhs at t => rw [SSet.stdSimplex.δ_zero_eq_const, SSet.comp_const]
      exact t
    let fE := HigherToposTheory.WeakExponentialLimit.diagramEdge
      (prism (src ≫ rightMappingSpaceToCylinderFiber x y)) (prism_start _) (prism_end _)
    let gE := HigherToposTheory.WeakExponentialLimit.diagramEdge
      (prism (tgt ≫ rightMappingSpaceToCylinderFiber x z)) (prism_start _) (prism_end _)
    let kE := e.map (HigherToposTheory.WeakExponentialLimit.constantDiagrams U X)
    have hConst : curry (snd U I ≫ d) = SSet.yonedaEquiv.symm kE.edge := by
      dsimp only [kE, d]
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
        HigherToposTheory.WeakExponentialLimit.curry_constantDiagrams]
    apply (comp_iff fE kE gE (Equiv.symm_apply_apply _ _).symm hConst
      (Equiv.symm_apply_apply _ _).symm).mpr
    have H := diagram_square (Edge.id _) gE fE kE s
      (by rw [h₀, Edge.id_edge, ← SSet.stdSimplex.σ_comp_yonedaEquiv_symm,
            ← SSet.yonedaEquiv_symm_comp,
            ← HigherToposTheory.WeakExponentialLimit.curry_constantDiagrams,
            SSet.yonedaEquiv_symm_zero, SSet.comp_const, ← curry_natural_left, SSet.comp_const])
      (by rw [hg]; exact (Equiv.symm_apply_apply _ _).symm)
      (by rw [hf]; exact (Equiv.symm_apply_apply _ _).symm)
      (by rw [h₁]; exact hConst)
    simpa only [SSet.HomotopyCategory.homMk_id, Category.id_comp] using H.symm
  have hComp2 : HigherToposTheory.WeakExponentialLimit.ComposesOver
      (prism (src ≫ rightMappingSpaceToCylinderFiber x y))
      (snd U I ≫ d)
      (prism (src ≫ LeanFormalizations.Quasicategories.rightMappingSpacePostcompose x e ≫
        rightMappingSpaceToCylinderFiber x z)) := by
    have h := (HigherToposTheory.WeakExponentialLimit.rightMappingSpacePostcompose_composesOver x e).whisker
      src (𝟙 X)
    simp only [Category.comp_id] at h
    rw [prism_pre, ← Category.assoc _ (snd _ _), CartesianMonoidalCategory.whiskerRight_snd,
      prism_pre] at h
    exact h
  have hKanEq : Kcat.map (src ≫ LeanFormalizations.Quasicategories.rightMappingSpacePostcompose x e ≫
      rightMappingSpaceToCylinderFiber x z) =
      Kcat.map (tgt ≫ rightMappingSpaceToCylinderFiber x z) := by
    let fE := HigherToposTheory.WeakExponentialLimit.diagramEdge
      (prism (src ≫ rightMappingSpaceToCylinderFiber x y)) (prism_start _) (prism_end _)
    let p1 := src ≫ LeanFormalizations.Quasicategories.rightMappingSpacePostcompose x e ≫
      rightMappingSpaceToCylinderFiber x z
    let p2 := tgt ≫ rightMappingSpaceToCylinderFiber x z
    let e1 := HigherToposTheory.WeakExponentialLimit.diagramEdge (prism p1) (prism_start _) (prism_end _)
    let e2 := HigherToposTheory.WeakExponentialLimit.diagramEdge (prism p2) (prism_start _) (prism_end _)
    let kE := e.map (HigherToposTheory.WeakExponentialLimit.constantDiagrams U X)
    have hConst : curry (snd U I ≫ d) = SSet.yonedaEquiv.symm kE.edge := by
      dsimp only [kE, d]
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
        HigherToposTheory.WeakExponentialLimit.curry_constantDiagrams]
    have hHomEq : SSet.HomotopyCategory.homMk e1 = SSet.HomotopyCategory.homMk e2 :=
      ((comp_iff fE kE e1 (Equiv.symm_apply_apply _ _).symm hConst
        (Equiv.symm_apply_apply _ _).symm).1 hComp2).symm.trans
      ((comp_iff fE kE e2 (Equiv.symm_apply_apply _ _).symm hConst
        (Equiv.symm_apply_apply _ _).symm).1 hComp1)
    have he : curry (SSet.const z : U ⊗ I ⟶ X) =
        SSet.yonedaEquiv.symm (Edge.id ((HigherToposTheory.WeakExponentialLimit.constantDiagrams U X).app
          (op ⦋0⦌) z)).edge := by
      rw [Edge.id_edge, ← SSet.stdSimplex.σ_comp_yonedaEquiv_symm,
        ← SSet.yonedaEquiv_symm_comp,
        ← HigherToposTheory.WeakExponentialLimit.curry_constantDiagrams,
        SSet.yonedaEquiv_symm_zero, SSet.comp_const, ← curry_natural_left, SSet.comp_const]
    obtain ⟨s, h₂, h₀, h₁⟩ := (comp_iff e1 (Edge.id _) e2
      (Equiv.symm_apply_apply _ _).symm he (Equiv.symm_apply_apply _ _).symm).2
      (by simpa only [SSet.HomotopyCategory.homMk_id, Category.comp_id] using hHomEq)
    let sweepOrder : Fin 2 × Fin 2 →o Fin 3 :=
      { toFun := fun p ↦ if p.1 = 0 then 0 else p.2.succ
        monotone' := fun p q h ↦ by
          have hp := h.1; have hq := h.2; dsimp only; split_ifs <;> simp_all }
    let sweep : I ⊗ I ⟶ Δ[2] :=
      { app := fun _ ↦ TypeCat.ofHom fun t ↦ SSet.stdSimplex.objMk (sweepOrder.comp
          ((SSet.stdSimplex.asOrderHom t.1).prod (SSet.stdSimplex.asOrderHom t.2)))
        naturality := fun _ _ _ ↦ rfl }
    let sweepFam : I ⊗ (U ⊗ I) ⟶ U ⊗ Δ[2] :=
      lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ sweep)
    have sweep_side : ∀ (i : Fin 2) (j : Fin 3),
        (∀ k : Fin 2, sweepOrder (k, i) = (SimplexCategory.δ j).toOrderHom k) →
        I ◁ HigherToposTheory.IntervalCorrespondence.intervalFace U i ≫ sweepFam =
        (β_ I U).hom ≫ U ◁ SSet.stdSimplex.δ j := fun i j hij ↦ by
      apply CartesianMonoidalCategory.hom_ext
      · rfl
      · apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro t
        apply SSet.stdSimplex.ext; intro k; exact hij (t.1 k)
    let m := sweepFam ≫ s
    have hm₀ : leftCylinderEndpoint 0 (U ⊗ I) ≫ m = SSet.const x := by
      have eEq : leftCylinderEndpoint 0 (U ⊗ I) ≫ sweepFam =
          fst _ _ ≫ HigherToposTheory.IntervalCorrespondence.intervalFace U 0 ≫
            U ◁ SSet.stdSimplex.δ (2 : Fin 3) := by
        apply CartesianMonoidalCategory.hom_ext
        · rfl
        · apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨a, t⟩
          apply SSet.stdSimplex.ext; intro j; rfl
      dsimp only [m]
      rw [← Category.assoc, eEq, Category.assoc, Category.assoc, h₂, prism_start, SSet.comp_const]
    have hm₁ : leftCylinderEndpoint 1 (U ⊗ I) ≫ m = SSet.const z := by
      have eEq : leftCylinderEndpoint 1 (U ⊗ I) ≫ sweepFam = U ◁ SSet.stdSimplex.δ (0 : Fin 3) := by
        apply CartesianMonoidalCategory.hom_ext
        · rfl
        · apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨a, t⟩
          apply SSet.stdSimplex.ext; intro j; rfl
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) eEq).trans h₀)
    let H := (cylinderMappingFiberHomEquiv x z).symm ⟨m, hm₀, hm₁⟩
    have hH : ∀ (i : Fin 2) (j : Fin 3),
        (∀ k : Fin 2, sweepOrder (k, i) = (SimplexCategory.δ j).toOrderHom k) →
        ∀ (v : U ⟶ cylinderMappingFiber x z), U ◁ SSet.stdSimplex.δ j ≫ s = prism v →
        HigherToposTheory.IntervalCorrespondence.intervalFace U i ≫ H = v := fun i j hij v hv ↦ by
      apply (cylinderMappingFiberHomEquiv x z).injective; apply Subtype.ext
      rw [cylinderMappingFiberHomEquiv_naturality,
        show (cylinderMappingFiberHomEquiv x z H).val = m by dsimp only [H]; rw [Equiv.apply_symm_apply]]
      dsimp only [m]
      rw [← Category.assoc, sweep_side i j hij, Category.assoc, hv, SymmetricCategory.symmetry_assoc]
    exact map_eq_of_homotopy_of_inverts_anodyneExtensions Kcat
      (fun _ _ _ hi ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi)
      { h := H
        h₀ := hH 0 2 (by intro k; fin_cases k <;> rfl) p1 h₂
        h₁ := hH 1 1 (by intro k; fin_cases k <;> rfl) p2 h₁
        rel := by
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨x, _⟩
          exact x.property.elim }
  have hKanMain : Kcat.map (src ≫ LeanFormalizations.Quasicategories.rightMappingSpacePostcompose x e) =
      Kcat.map tgt := by
    let : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
    let : (LeanFormalizations.Quasicategories.rightMappingSpace x z).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection _) _
    let : (cylinderMappingFiber x z).KanComplex := cylinderMappingFiber_kanComplex x z
    have hCylIso : IsIso (Kcat.map (rightMappingSpaceToCylinderFiber x z)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
        (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x z)
    rw [← Category.assoc, Kcat.map_comp, Kcat.map_comp] at hKanEq
    exact (cancel_mono (Kcat.map (rightMappingSpaceToCylinderFiber x z))).1
      (by simpa only [Kcat.map_comp] using hKanEq)
  let Lfun := Localization.lift Q (Localization.inverts Q simplicialGeometricWeakEquivalences) Kcat
  let η : Kcat ⋙ Lfun ≅ Q :=
    Localization.fac Q (Localization.inverts Q simplicialGeometricWeakEquivalences) Kcat
  have hNat1 := η.hom.naturality (src ≫ LeanFormalizations.Quasicategories.rightMappingSpacePostcompose x e)
  have hNat2 := η.hom.naturality tgt
  have hL : (Kcat ⋙ Lfun).map (src ≫ LeanFormalizations.Quasicategories.rightMappingSpacePostcompose x e) =
      (Kcat ⋙ Lfun).map tgt :=
    congrArg Lfun.map hKanMain
  have hQ : η.hom.app _ ≫ Q.map (src ≫ LeanFormalizations.Quasicategories.rightMappingSpacePostcompose x e) =
      η.hom.app _ ≫ Q.map tgt := by
    rw [← hNat1, ← hNat2, hL]; rfl
  have hFinal := (cancel_epi (η.hom.app _)).1 hQ
  rwa [Q.map_comp] at hFinal

set_option maxHeartbeats 800000 in
/-- **Corrected HTT Remark 6.3.4.10 (Corepresentability of `e_C ∘ θ_X` by `Fun(Cᵒᵖ, X)`).**
For every ∞-topos `X` and small quasicategory `C`, the representable left fibration
`RTop_{Fun(Cᵒᵖ, X)/} ⟶ RTop` is covariantly equivalent over `RTop` to the pullback along
`θ_X : RTop ⟶ Cat̂_∞` of `(Cat̂_∞)_{C↑/} ⟶ Cat̂_∞`. -/
theorem leftFibrationCovariantZigzag_functorToposOp_theta
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (C : SSet.{u}) [C.Quasicategory] :
    letI : X.Quasicategory := hX.quasicategory
    LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const (toposVertex (isInfinityTopos_functorToposOp hX C)) :
          (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))))
      (Over.mk (pullback.snd
        (simplicialUndercategoryProjection
          (SSet.const (catInfinity.vertexEquiv.{u + 1}.symm (smallCatObj C)) :
            (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}))
        (theta X))) := by
  let : X.Quasicategory := hX.quasicategory
  let : (functorToposOp X C).Quasicategory := (isInfinityTopos_functorToposOp hX C).quasicategory
  obtain ⟨r, hr⟩ := exists_functorToposOpRightMate hX C
  let B := rTopSimplicial.{u}
  let D := catInfinitySimplicial.{u + 1}
  let N := simplicialNerveFunctor.{u + 2}
  let F : B ⟶ D := thetaSimplicial X
  let A_obj : B := functorToposOpObj hX C
  let C_obj : D := smallCatObj C
  let a : (N.obj B) _⦋0⦌ := (coherentNerveVertexEquiv B).symm A_obj
  let c : (N.obj D) _⦋0⦌ := (coherentNerveVertexEquiv D).symm C_obj
  let Fa : (N.obj D) _⦋0⦌ := (N.map F).app (op ⦋0⦌) a
  let : (N.obj B).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} B) _ _
      (fun x y ↦ kanComplex_rTopSimplicial_hom x y)
  let : (N.obj D).Quasicategory := inferInstance
  let : (N.obj B).op.Quasicategory := quasicategory_op
  let : (N.obj D).op.Quasicategory := quasicategory_op
  let : (N.obj (NativeCoherentOpposite.O B)).Quasicategory :=
    quasicategory_of_iso (nerveOppositeIso B)
  let : (N.obj (NativeCoherentOpposite.O D)).Quasicategory :=
    quasicategory_of_iso (nerveOppositeIso D)
  let eB : (N.obj B).op ≅ N.obj (NativeCoherentOpposite.O B) :=
    nerveOppositeIso B
  let eD : (N.obj D).op ≅ N.obj (NativeCoherentOpposite.O D) :=
    nerveOppositeIso D
  let Fop : NativeCoherentOpposite.O B ⟶ NativeCoherentOpposite.O D :=
    NativeCoherentOpposite.opHom F
  have hNatOp : SSet.opFunctor.map (N.map F) ≫ eD.hom = eB.hom ≫ N.map Fop :=
    nerveOppositeIso_naturality F
  -- Construct the edge `e_r_op : opFa ⟶ opC` in `N(O D)` from `r`
  let opFa : (N.obj (NativeCoherentOpposite.O D)) _⦋0⦌ := eD.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm Fa)
  let opC : (N.obj (NativeCoherentOpposite.O D)) _⦋0⦌ := eD.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm c)
  have hOpFa_vtx : coherentNerveVertexEquiv (NativeCoherentOpposite.O D) opFa =
      Opposite.op (F.obj A_obj) := by
    rw [nerveOppositeIso_vertex, coherentNerveVertexEquiv_naturality,
      Equiv.apply_symm_apply]
  have hOpC_vtx : coherentNerveVertexEquiv (NativeCoherentOpposite.O D) opC =
      Opposite.op C_obj := by
    rw [nerveOppositeIso_vertex, Equiv.apply_symm_apply]
  let rPt0 : 𝟙_ SSet.{u + 2} ⟶ (C_obj ⟶[SSet.{u + 2}] F.obj A_obj) :=
    (SSet.unitHomEquiv _).symm ((catInfinity.homVertexEquiv C_obj (F.obj A_obj)).symm r)
  let rPt : 𝟙_ SSet.{u + 2} ⟶
      (coherentNerveVertexEquiv (NativeCoherentOpposite.O D) opFa ⟶[SSet.{u + 2}]
        coherentNerveVertexEquiv (NativeCoherentOpposite.O D) opC) :=
    rPt0 ≫ eqToHom (by rw [hOpFa_vtx, hOpC_vtx]; rfl)
  let e_r_op : (N.obj (NativeCoherentOpposite.O D)).Edge opFa opC :=
    coherentNerveSimplicialEdgeOfPoint rPt
  -- Transport `e_r_op` to `rMap : Δ[1] ⟶ N(D)` with `δ 0 ≫ rMap = const Fa` and `δ 1 ≫ rMap = const c`
  let e_r_op' : (N.obj D).op.Edge (SSet.opObjEquiv.symm Fa) (SSet.opObjEquiv.symm c) :=
    (e_r_op.map eD.inv).ofEq
      (by change (eD.hom ≫ eD.inv).app (op ⦋0⦌) _ = _; rw [Iso.hom_inv_id]; rfl)
      (by change (eD.hom ≫ eD.inv).app (op ⦋0⦌) _ = _; rw [Iso.hom_inv_id]; rfl)
  let e_r : (N.obj D).Edge c Fa :=
    Edge.mk (SSet.opObjEquiv e_r_op'.edge)
      (by
        have h0 := e_r_op'.tgt_eq
        rw [SimplicialObject.δ, SSet.op_map] at h0
        have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
            SimplexCategory.δ (1 : Fin 2) := by
          ext i; fin_cases i; rfl
        change SSet.opObjEquiv.symm ((N.obj D).map
          (SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2))).op
          (SSet.opObjEquiv e_r_op'.edge)) = SSet.opObjEquiv.symm c at h0
        rw [hrev] at h0
        exact SSet.opObjEquiv.symm.injective h0)
      (by
        have h1 := e_r_op'.src_eq
        rw [SimplicialObject.δ, SSet.op_map] at h1
        have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
            SimplexCategory.δ (0 : Fin 2) := by
          ext i; fin_cases i; rfl
        change SSet.opObjEquiv.symm ((N.obj D).map
          (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2))).op
          (SSet.opObjEquiv e_r_op'.edge)) = SSet.opObjEquiv.symm Fa at h1
        rw [hrev] at h1
        exact SSet.opObjEquiv.symm.injective h1)
  have hOpEdge_r : (opEdge e_r).map eD.hom = e_r_op := by
    apply Edge.ext
    change eD.hom.app (op ⦋1⦌) (eD.inv.app (op ⦋1⦌) e_r_op.edge) = e_r_op.edge
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.inv_hom_id]; rfl
  let rMap : (Δ[1] : SSet.{u + 2}) ⟶ N.obj D := SSet.yonedaEquiv.symm e_r.edge
  have hr₀ : SSet.stdSimplex.δ (0 : Fin 2) ≫ rMap = SSet.const Fa :=
    e_r.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero Fa)
  have hr₁ : SSet.stdSimplex.δ (1 : Fin 2) ≫ rMap = SSet.const c :=
    e_r.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero c)
  -- Build the 2-step zigzag `P₁ ←∼ E ⟶ P₂` over `N(B)`
  let pA := joinExtensionsProjection (SSet.const a : (Δ[0] : SSet.{u + 2}) ⟶ N.obj B)
  let pFa := joinExtensionsProjection (SSet.const Fa : (Δ[0] : SSet.{u + 2}) ⟶ N.obj D)
  let pR := joinExtensionsProjection rMap
  let pC := joinExtensionsProjection (SSet.const c : (Δ[0] : SSet.{u + 2}) ⟶ N.obj D)
  have hpA : leftFibrations pA := leftFibrations_joinExtensionsProjection _
  have hpFa : leftFibrations pFa := leftFibrations_joinExtensionsProjection _
  have hpR : leftFibrations pR := leftFibrations_joinExtensionsProjection _
  have hpC : leftFibrations pC := leftFibrations_joinExtensionsProjection _
  let P₁ : Over (N.obj B) := Over.mk pA
  let P_Fa : Over (N.obj B) := Over.mk (pullback.snd pFa (N.map F))
  let P_r : Over (N.obj B) := Over.mk (pullback.snd pR (N.map F))
  let P₂ : Over (N.obj B) := Over.mk (pullback.snd pC (N.map F))
  have hP_Fa : leftFibrations P_Fa.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback pFa (N.map F)) hpFa
  have hP_r : leftFibrations P_r.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback pR (N.map F)) hpR
  have hP₂ : leftFibrations P₂.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback pC (N.map F)) hpC
  -- Map `f₁ : P₁ ⟶ P_Fa` induced by `N.map F`
  let postF : joinExtensions (SSet.const a : (Δ[0] : SSet.{u + 2}) ⟶ N.obj B) ⟶
      joinExtensions (SSet.const Fa : (Δ[0] : SSet.{u + 2}) ⟶ N.obj D) :=
    joinExtensionsPostcomp (SSet.const a) (N.map F) ≫
      eqToHom (congrArg joinExtensions (const_comp_eq a (N.map F)))
  have hpostF_proj : postF ≫ pFa = pA ≫ N.map F := by
    dsimp only [postF, pFa, pA]
    rw [Category.assoc, joinExtensions_transport_projection (h := const_comp_eq a (N.map F)),
      joinExtensionsPostcomp_projection]
  let f₁ : P₁ ⟶ P_Fa := Over.homMk
    (pullback.lift postF pA hpostF_proj) (pullback.lift_snd _ _ _)
  -- Maps `π₀ : P_r ⟶ P_Fa` (restriction to `δ 0`) and `π₁ : P_r ⟶ P₂` (restriction to `δ 1`)
  let res₀ : joinExtensions rMap ⟶ joinExtensions (SSet.const Fa : (Δ[0] : SSet.{u + 2}) ⟶ N.obj D) :=
    joinExtensionsRestrictTo (SSet.stdSimplex.δ (0 : Fin 2)) hr₀
  let res₁ : joinExtensions rMap ⟶ joinExtensions (SSet.const c : (Δ[0] : SSet.{u + 2}) ⟶ N.obj D) :=
    joinExtensionsRestrictTo (SSet.stdSimplex.δ (1 : Fin 2)) hr₁
  have hres₀_proj : res₀ ≫ pFa = pR := joinExtensionsRestrictTo_projection _ _
  have hres₁_proj : res₁ ≫ pC = pR := joinExtensionsRestrictTo_projection _ _
  let π₀ : P_r ⟶ P_Fa := Over.homMk
    (pullback.lift (pullback.fst pR (N.map F) ≫ res₀) (pullback.snd pR (N.map F))
      (by rw [Category.assoc, hres₀_proj, pullback.condition])) (pullback.lift_snd _ _ _)
  let π₁ : P_r ⟶ P₂ := Over.homMk
    (pullback.lift (pullback.fst pR (N.map F) ≫ res₁) (pullback.snd pR (N.map F))
      (by rw [Category.assoc, hres₁_proj, pullback.condition])) (pullback.lift_snd _ _ _)
  -- `res₀`, hence `π₀.left`, has `rlp` against all monomorphisms
  have hrlp_res₀ : (MorphismProperty.monomorphisms SSet.{u + 2}).rlp res₀ := by
    dsimp only [res₀, joinExtensionsRestrictTo]
    refine (MorphismProperty.monomorphisms SSet.{u + 2}).rlp.comp_mem _ _ ?_
      (fun _ _ _ _ ↦ ⟨fun {f g} sq ↦ ⟨⟨g ≫ inv _, by
        rw [← Category.assoc, ← sq.w, Category.assoc, IsIso.hom_inv_id, Category.comp_id],
        by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩⟩⟩)
    exact rlp_monomorphisms_joinExtensionsRestrict_of_rightAnodyne
      (SSet.stdSimplex.δ (0 : Fin 2)) rightAnodyne_δ_zero rMap
  have hpb_π₀ : IsPullback (pullback.fst pR (N.map F)) π₀.left res₀ (pullback.fst pFa (N.map F)) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
    have hs : π₀.left ≫ pullback.snd pFa (N.map F) = pullback.snd pR (N.map F) :=
      pullback.lift_snd _ _ _
    rw [hs, hres₀_proj]
    exact IsPullback.of_hasPullback _ _
  have hrlp_π₀ : (MorphismProperty.monomorphisms SSet.{u + 2}).rlp π₀.left :=
    (MorphismProperty.monomorphisms SSet.{u + 2}).rlp.of_isPullback hpb_π₀ hrlp_res₀
  -- Define `E = P₁ ×_{P_Fa} P_r` over `N(B)`
  let E_obj : SSet.{u + 2} := pullback f₁.left π₀.left
  let E : Over (N.obj B) := Over.mk (pullback.fst f₁.left π₀.left ≫ pA)
  let p₁ : E ⟶ P₁ := Over.homMk (pullback.fst f₁.left π₀.left)
    (by change pullback.fst f₁.left π₀.left ≫ pA = pullback.fst f₁.left π₀.left ≫ pA; rfl)
  let p_r : E ⟶ P_r := Over.homMk (pullback.snd f₁.left π₀.left) (by
    dsimp only [E, P_r]
    rw [← π₀.w, ← Category.assoc, ← pullback.condition, Category.assoc, f₁.w]; rfl)
  let p₂ : E ⟶ P₂ := p_r ≫ π₁
  have hrlp_p₁ : (MorphismProperty.monomorphisms SSet.{u + 2}).rlp p₁.left :=
    (MorphismProperty.monomorphisms SSet.{u + 2}).rlp.of_isPullback
      (IsPullback.of_hasPullback f₁.left π₀.left).flip hrlp_π₀
  have hE : leftFibrations E.hom := by
    have hp₁_lf : leftFibrations p₁.left := fun _ _ i hi ↦ by
      cases hi
      exact hrlp_p₁ _ (MorphismProperty.monomorphisms.infer_property _)
    exact leftFibrations.comp_mem _ _ hp₁_lf hpA
  -- Leg 1: `p₁ : E ⟶ P₁` is a covariant equivalence over `N(B)`
  have hZig₁ : LeftFibrationCovariantZigzag E P₁ := by
    refine LeftFibrationCovariantZigzag.of_vertexFibres p₁ hE hpA fun v ↦ ?_
    have hpb_v : IsPullback (pullback.fst E.hom v) ((Over.pullback v).map p₁).left
        p₁.left (pullback.fst P₁.hom v) := by
      refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
      have hs : ((Over.pullback v).map p₁).left ≫ pullback.snd P₁.hom v = pullback.snd E.hom v :=
        pullback.lift_snd _ _ _
      rw [hs, p₁.w]
      exact IsPullback.of_hasPullback _ _
    have hrlp_v := (MorphismProperty.monomorphisms SSet.{u + 2}).rlp.of_isPullback hpb_v hrlp_p₁
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hrlp_v)
  -- Leg 2: `p₂ : E ⟶ P₂` is a covariant equivalence over `N(B)`
  have hZig₂ : LeftFibrationCovariantZigzag E P₂ := by
    refine LeftFibrationCovariantZigzag.of_vertexFibres p₂ hE hP₂ fun v ↦ ?_
    have hv_ex : ∃ y : (N.obj B) _⦋0⦌, v = SSet.const y :=
      ⟨SSet.yonedaEquiv v, by apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]⟩
    rcases hv_ex with ⟨y, rfl⟩
    -- Show `opFunctor.map ((Over.pullback (const y)).map p₂).left` is a geometric weak equivalence
    rw [← simplicialGeometricWeakEquivalences_opFunctor_map_iff]
    apply geometricWeakEquivalences_of_isIso_Q
    let Q := toSimplicialGeometricHomotopyCategory.{u + 2}
    let K := LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u + 2}
    -- Compare vertex fibers of `E ⟶ P₁`, `P₁ ⟶ P_Fa`, `P_r ⟶ P_Fa`, `P_r ⟶ P₂` at `y`
    let Fy := (N.map F).app (op ⦋0⦌) y
    let cFy : (Δ[0] : SSet.{u + 2}) ⟶ N.obj D := SSet.const Fy
    let cy : (Δ[0] : SSet.{u + 2}) ⟶ N.obj B := SSet.const y
    let f₁y : pullback pA cy ⟶ pullback pFa cFy :=
      pullback.lift (pullback.fst pA cy ≫ postF) (pullback.snd pA cy)
        (by rw [Category.assoc, hpostF_proj, pullback.condition_assoc, const_comp_eq])
    let π₀y : pullback pR cFy ⟶ pullback pFa cFy :=
      pullback.lift (pullback.fst pR cFy ≫ res₀) (pullback.snd pR cFy)
        (by rw [Category.assoc, hres₀_proj, pullback.condition])
    let π₁y : pullback pR cFy ⟶ pullback pC cFy :=
      pullback.lift (pullback.fst pR cFy ≫ res₁) (pullback.snd pR cFy)
        (by rw [Category.assoc, hres₁_proj, pullback.condition])
    -- Identify fibers of pullbacks along `N.map F` with direct fibers at `Fy`
    let isoFa : pullback P_Fa.hom cy ≅ pullback pFa cFy :=
      pullbackFiberIso pFa (N.map F) cy cFy (const_comp_eq y (N.map F))
    let isoR : pullback P_r.hom cy ≅ pullback pR cFy :=
      pullbackFiberIso pR (N.map F) cy cFy (const_comp_eq y (N.map F))
    let isoC : pullback P₂.hom cy ≅ pullback pC cFy :=
      pullbackFiberIso pC (N.map F) cy cFy (const_comp_eq y (N.map F))
    have hf₁y_comm : ((Over.pullback cy).map f₁).left ≫ isoFa.hom = f₁y := by
      apply pullback.hom_ext
      · dsimp only [isoFa, pullbackFiberIso, f₁, f₁y, P₁, P_Fa, Over.mk_hom]
        simp only [Category.assoc, Over.pullback_map_left, Over.mk_hom, Over.homMk_left,
          pullback.lift_fst, pullback.lift_fst_assoc]
      · dsimp only [isoFa, pullbackFiberIso, f₁, f₁y, P₁, P_Fa, Over.mk_hom]
        simp only [Category.assoc, Over.pullback_map_left, Over.mk_hom, pullback.lift_snd]
    have hπ₀y_comm : ((Over.pullback cy).map π₀).left ≫ isoFa.hom = isoR.hom ≫ π₀y := by
      apply pullback.hom_ext
      · dsimp only [isoFa, isoR, pullbackFiberIso, π₀, π₀y, P_r, P_Fa, Over.mk_hom]
        simp only [Category.assoc, Over.pullback_map_left, Over.mk_hom, Over.homMk_left,
          pullback.lift_fst, pullback.lift_fst_assoc]
      · dsimp only [isoFa, isoR, pullbackFiberIso, π₀, π₀y, P_r, P_Fa, Over.mk_hom]
        simp only [Category.assoc, Over.pullback_map_left, Over.mk_hom, pullback.lift_snd]
    have hπ₁y_comm : ((Over.pullback cy).map π₁).left ≫ isoC.hom = isoR.hom ≫ π₁y := by
      apply pullback.hom_ext
      · dsimp only [isoC, isoR, pullbackFiberIso, π₁, π₁y, P_r, P₂, Over.mk_hom]
        simp only [Category.assoc, Over.pullback_map_left, Over.mk_hom, Over.homMk_left,
          pullback.lift_fst, pullback.lift_fst_assoc]
      · dsimp only [isoC, isoR, pullbackFiberIso, π₁, π₁y, P_r, P₂, Over.mk_hom]
        simp only [Category.assoc, Over.pullback_map_left, Over.mk_hom, pullback.lift_snd]
    -- The op of `f₁y`, `π₀y`, `π₁y` matches `rightMappingSpaceMap (N.map Fop)`,
    -- `rightMappingSpaceOverEdgeToSource`, `rightMappingSpaceOverEdgeToTarget` in `N(O D)`
    let y_op : (N.obj (NativeCoherentOpposite.O B)) _⦋0⦌ :=
      eB.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm y)
    let a_op : (N.obj (NativeCoherentOpposite.O B)) _⦋0⦌ :=
      eB.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm a)
    let Fy_op : (N.obj (NativeCoherentOpposite.O D)) _⦋0⦌ :=
      eD.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm Fy)
    have hFy_op : Fy_op = (N.map Fop).app (op ⦋0⦌) y_op := by
      have hn := ConcreteCategory.congr_hom (NatTrans.congr_app hNatOp (op ⦋0⦌)) (SSet.opObjEquiv.symm y)
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hn
      have hop : (SSet.opFunctor.map (N.map F)).app (op ⦋0⦌) (SSet.opObjEquiv.symm y) =
          SSet.opObjEquiv.symm Fy := rfl
      rw [hop] at hn
      exact hn
    have hFa_op : opFa = (N.map Fop).app (op ⦋0⦌) a_op := by
      have hn := ConcreteCategory.congr_hom (NatTrans.congr_app hNatOp (op ⦋0⦌)) (SSet.opObjEquiv.symm a)
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hn
      have hop : (SSet.opFunctor.map (N.map F)).app (op ⦋0⦌) (SSet.opObjEquiv.symm a) =
          SSet.opObjEquiv.symm Fa := rfl
      rw [hop] at hn
      exact hn
    -- Isomorphisms from `(pullback p* _).op` to `rightMappingSpace` / `rightMappingSpaceOverEdge`
    let eA_fib : (pullback pA (SSet.const y)).op ≅
        LeanFormalizations.Quasicategories.rightMappingSpace y_op a_op :=
      leftMappingSpaceOpIso a y ≪≫
        rightMappingSpaceIsoOfIso eB (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm a)
    let eFa_fib : (pullback pFa (SSet.const Fy)).op ≅
        LeanFormalizations.Quasicategories.rightMappingSpace Fy_op opFa :=
      leftMappingSpaceOpIso Fa Fy ≪≫
        rightMappingSpaceIsoOfIso eD (SSet.opObjEquiv.symm Fy) (SSet.opObjEquiv.symm Fa)
    let eC_fib : (pullback pC (SSet.const Fy)).op ≅
        LeanFormalizations.Quasicategories.rightMappingSpace Fy_op opC :=
      leftMappingSpaceOpIso c Fy ≪≫
        rightMappingSpaceIsoOfIso eD (SSet.opObjEquiv.symm Fy) (SSet.opObjEquiv.symm c)
    -- Transport `oppositeCoconeFiberIso rMap Fy` along `stdSimplex.opIso ⦋1⦌` and `eD`
    have hrMap_op : (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map rMap ≫ eD.hom =
        SSet.yonedaEquiv.symm e_r_op.edge := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_map_op]
      dsimp only [rMap]
      rw [Equiv.apply_symm_apply]
      exact congrArg Edge.edge hOpEdge_r
    let eR_slice : (joinExtensions rMap).op ≅
        leftJoinExtensions (SSet.yonedaEquiv.symm e_r_op.edge) :=
      edgeSliceOpIso eD rMap e_r_op hrMap_op
    have heR_slice_proj : eR_slice.hom ≫ leftJoinExtensionsProjection (SSet.yonedaEquiv.symm e_r_op.edge) =
        SSet.opFunctor.map pR ≫ eD.hom :=
      edgeSliceOpIso_projection eD rMap e_r_op hrMap_op
    let eR_fib : (pullback pR cFy).op ≅
        pullback (leftJoinExtensionsProjection (SSet.yonedaEquiv.symm e_r_op.edge))
          (SSet.const Fy_op) := by
      let : SSet.opFunctor.{u + 2}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
      have hpb : IsPullback
          (SSet.opFunctor.map (pullback.fst pR cFy) ≫ eR_slice.hom)
          (SSet.opFunctor.map (pullback.snd pR cFy) ≫ (SSet.stdSimplex.opIso ⦋0⦌).hom)
          (leftJoinExtensionsProjection (SSet.yonedaEquiv.symm e_r_op.edge)) (SSet.const Fy_op) := by
        let i := PreservesPullback.iso SSet.opFunctor pR cFy
        refine (IsPullback.of_hasPullback (SSet.opFunctor.map pR)
            (SSet.opFunctor.map cFy)).of_iso i.symm eR_slice
          (SSet.stdSimplex.opIso ⦋0⦌) eD
          (by rw [Iso.symm_hom, PreservesPullback.iso_inv_fst_assoc])
          (by rw [Iso.symm_hom, PreservesPullback.iso_inv_snd_assoc])
          heR_slice_proj.symm ?_
        rw [opFunctor_map_const_vertex, Category.assoc, const_comp_eq]
      exact hpb.isoPullback
    have heR_app := edgeSliceOpIso_app_right eD rMap e_r_op hrMap_op
    have hδ1_op : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e_r_op.edge =
        SSet.const opFa :=
      e_r_op.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
    have hδ0_op : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e_r_op.edge =
        SSet.const opC :=
      e_r_op.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
    -- Check the 3 strict compatibility squares under `eA_fib`, `eFa_fib`, `eR_fib`, `eC_fib`
    have hsq_f₁ : SSet.opFunctor.map f₁y ≫ eFa_fib.hom =
        eA_fib.hom ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap (N.map Fop) y_op a_op ≫
        eqToHom (by rw [hFy_op, hFa_op]) := by
      simpa only [eA_fib, eFa_fib, Iso.trans_hom, Category.assoc] using
        leftMappingSpace_postcomp_op_comm (N.map F) (N.map Fop) eB eD hNatOp a y hFy_op hFa_op
    have hsq_π₀ : SSet.opFunctor.map π₀y ≫ eFa_fib.hom =
        eR_fib.hom ≫ LeanFormalizations.Quasicategories.coneFiberRestrictTo
          (SSet.stdSimplex.δ (1 : Fin 2)) hδ1_op Fy_op :=
      leftMappingSpace_edgeRestrict_op_comm eD rMap 0 Fa hr₀ Fy e_r_op hrMap_op eR_slice
        heR_app eR_fib (IsPullback.isoPullback_hom_fst _) hδ1_op
    have hsq_π₁ : SSet.opFunctor.map π₁y ≫ eC_fib.hom =
        eR_fib.hom ≫ LeanFormalizations.Quasicategories.coneFiberRestrictTo
          (SSet.stdSimplex.δ (0 : Fin 2)) hδ0_op Fy_op :=
      leftMappingSpace_edgeRestrict_op_comm eD rMap 1 c hr₁ Fy e_r_op hrMap_op eR_slice
        heR_app eR_fib (IsPullback.isoPullback_hom_fst _) hδ0_op
    -- Assemble in `Q`
    have hQ_p₁ : IsIso (Q.map (SSet.opFunctor.map ((Over.pullback cy).map p₁).left)) := by
      have hpb_v : IsPullback (pullback.fst E.hom cy)
          ((Over.pullback cy).map p₁).left p₁.left (pullback.fst P₁.hom cy) := by
        refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
        have hs : ((Over.pullback cy).map p₁).left ≫ pullback.snd P₁.hom cy =
            pullback.snd E.hom cy := pullback.lift_snd _ _ _
        rw [hs, p₁.w]; exact IsPullback.of_hasPullback _ _
      have hrlp_v := (MorphismProperty.monomorphisms SSet.{u + 2}).rlp.of_isPullback hpb_v hrlp_p₁
      exact Localization.inverts Q simplicialGeometricWeakEquivalences _
        ((simplicialGeometricWeakEquivalences_opFunctor_map_iff _).2
          (simplicialGeometricWeakEquivalences_of_homotopyInverse
            (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hrlp_v)))
    -- In `Q`, `coneFiberRestrictTo (δ 1) ≫ rightMappingSpacePostcompose = coneFiberRestrictTo (δ 0)`
    have hQ_post : Q.map (LeanFormalizations.Quasicategories.coneFiberRestrictTo
          (SSet.stdSimplex.δ (1 : Fin 2)) hδ1_op Fy_op) ≫
        Q.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose Fy_op e_r_op) =
        Q.map (LeanFormalizations.Quasicategories.coneFiberRestrictTo
          (SSet.stdSimplex.δ (0 : Fin 2)) hδ0_op Fy_op) :=
      toSimplicialGeometric_coneFiberRestrictTo_δ1_comp_postcompose Fy_op e_r_op
    -- Show `Q.map (RMMap (N.map Fop) y_op a_op ≫ eqToHom _ ≫ rightMappingSpacePostcompose Fy_op e_r_op)` is an iso
    -- via `coherentNerveRightMappingToHom_naturality`, `coherentNerveRightMappingToHom_postcompose`,
    -- and `hasSimplicialHomotopyInverse_thetaCorepComparison`
    have hCompIso : IsIso (Q.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap (N.map Fop) y_op a_op) ≫
        Q.map (eqToHom (by rw [hFy_op, hFa_op]) :
          LeanFormalizations.Quasicategories.rightMappingSpace ((N.map Fop).app (op ⦋0⦌) y_op)
            ((N.map Fop).app (op ⦋0⦌) a_op) ⟶
          LeanFormalizations.Quasicategories.rightMappingSpace Fy_op opFa) ≫
        Q.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose Fy_op e_r_op)) := by
      let Y_obj : B := coherentNerveVertexEquiv B y
      have hY_vtx : coherentNerveVertexEquiv (NativeCoherentOpposite.O B) y_op = Opposite.op Y_obj :=
        nerveOppositeIso_vertex y
      have hA_vtx : coherentNerveVertexEquiv (NativeCoherentOpposite.O B) a_op = Opposite.op A_obj := by
        rw [nerveOppositeIso_vertex, Equiv.apply_symm_apply]
      have hFy_vtx : coherentNerveVertexEquiv (NativeCoherentOpposite.O D) Fy_op =
          Opposite.op (F.obj Y_obj) := by
        rw [nerveOppositeIso_vertex, coherentNerveVertexEquiv_naturality]
      have : (coherentNerveVertexEquiv (NativeCoherentOpposite.O B) y_op ⟶[SSet.{u + 2}]
          coherentNerveVertexEquiv (NativeCoherentOpposite.O B) a_op).KanComplex :=
        kanComplex_rTopSimplicial_hom _ _
      have : (coherentNerveVertexEquiv (NativeCoherentOpposite.O D) Fy_op ⟶[SSet.{u + 2}]
          coherentNerveVertexEquiv (NativeCoherentOpposite.O D) opC).KanComplex :=
        catInfinity.kanComplex_hom _ _
      have : IsIso (coherentNerveRightMappingToHom y_op a_op) :=
        isIso_coherentNerveRightMappingToHom y_op a_op
      have : IsIso (coherentNerveRightMappingToHom Fy_op opC) :=
        isIso_coherentNerveRightMappingToHom Fy_op opC
      -- Use `coherentNerveRightMappingToHom_naturality` and `coherentNerveRightMappingToHom_postcompose`
      have hnat := coherentNerveRightMappingToHom_naturality Fop y_op a_op
      have hpost := coherentNerveRightMappingToHom_postcompose Fy_op e_r_op
      rw [coherentNerveEdgePoint_ofPoint rPt] at hpost
      -- Rewrite in terms of `thetaCorepComparison hX C r Y_obj`
      have htheta : (eqToHom (by rw [hY_vtx, hA_vtx]; rfl) :
            (coherentNerveVertexEquiv (NativeCoherentOpposite.O B) y_op ⟶[SSet.{u + 2}]
              coherentNerveVertexEquiv (NativeCoherentOpposite.O B) a_op) ⟶
            (A_obj ⟶[SSet.{u + 2}] Y_obj)) ≫
          thetaCorepComparison hX C r Y_obj ≫
          (eqToHom (by rw [hFy_vtx, hOpC_vtx]; rfl) :
            (C_obj ⟶[SSet.{u + 2}] F.obj Y_obj) ⟶
            (coherentNerveVertexEquiv (NativeCoherentOpposite.O D) Fy_op ⟶[SSet.{u + 2}]
              coherentNerveVertexEquiv (NativeCoherentOpposite.O D) opC)) =
          RightMappingComparison.homMap Fop
            (coherentNerveVertexEquiv_naturality Fop y_op).symm
            (coherentNerveVertexEquiv_naturality Fop a_op).symm ≫
          (eqToHom (by rw [hFy_op, hFa_op]) :
            (coherentNerveVertexEquiv (NativeCoherentOpposite.O D) ((N.map Fop).app (op ⦋0⦌) y_op) ⟶[SSet.{u + 2}]
              coherentNerveVertexEquiv (NativeCoherentOpposite.O D) ((N.map Fop).app (op ⦋0⦌) a_op)) ⟶
            (coherentNerveVertexEquiv (NativeCoherentOpposite.O D) Fy_op ⟶[SSet.{u + 2}]
              coherentNerveVertexEquiv (NativeCoherentOpposite.O D) opFa)) ≫
          enrichedHomPostcompose (coherentNerveVertexEquiv (NativeCoherentOpposite.O D) Fy_op) rPt := by
        -- Transport all `coherentNerveVertexEquiv` labels cleanly using `generalize`
        have hGen : ∀ (y' a' : NativeCoherentOpposite.O B) (fy' fa' c' : NativeCoherentOpposite.O D)
            (hy' : y' = Opposite.op Y_obj) (ha' : a' = Opposite.op A_obj)
            (hfy' : fy' = Opposite.op (F.obj Y_obj)) (hfa' : fa' = Opposite.op (F.obj A_obj))
            (hc' : c' = Opposite.op C_obj)
            (hFy_nat : Fop.obj y' = fy') (hFa_nat : Fop.obj a' = fa'),
            (eqToHom (by subst hy' ha'; rfl) : (y' ⟶[SSet.{u + 2}] a') ⟶ (A_obj ⟶[SSet.{u + 2}] Y_obj)) ≫
            thetaCorepComparison hX C r Y_obj ≫
            (eqToHom (by subst hfy' hc'; rfl) : (C_obj ⟶[SSet.{u + 2}] F.obj Y_obj) ⟶ (fy' ⟶[SSet.{u + 2}] c')) =
            RightMappingComparison.homMap Fop hFy_nat hFa_nat ≫
            enrichedHomPostcompose fy' (rPt0 ≫ eqToHom (by subst hfa' hc'; rfl)) := by
          intro y' a' fy' fa' c' hy' ha' hfy' hfa' hc' hFy_nat hFa_nat
          subst hy' ha' hfy' hfa' hc'
          dsimp only [RightMappingComparison.homMap, eqToHom_refl, Category.comp_id, Category.id_comp,
            thetaCorepComparison]
          rw [enrichedHomPostcompose_formula]
          change (λ_ (A_obj ⟶[SSet.{u + 2}] Y_obj)).inv ≫
              (rPt0 ⊗ₘ F.map A_obj Y_obj) ≫ eComp SSet.{u + 2} C_obj (F.obj A_obj) (F.obj Y_obj) =
            F.map A_obj Y_obj ≫ (ρ_ (F.obj A_obj ⟶[SSet.{u + 2}] F.obj Y_obj)).inv ≫
              ((F.obj A_obj ⟶[SSet.{u + 2}] F.obj Y_obj) ◁ rPt0) ≫
              (β_ (F.obj A_obj ⟶[SSet.{u + 2}] F.obj Y_obj) (C_obj ⟶[SSet.{u + 2}] F.obj A_obj)).hom ≫
              eComp SSet.{u + 2} C_obj (F.obj A_obj) (F.obj Y_obj)
          have hpre : (λ_ (A_obj ⟶[SSet.{u + 2}] Y_obj)).inv ≫ (rPt0 ⊗ₘ F.map A_obj Y_obj) =
              F.map A_obj Y_obj ≫ (ρ_ (F.obj A_obj ⟶[SSet.{u + 2}] F.obj Y_obj)).inv ≫
              ((F.obj A_obj ⟶[SSet.{u + 2}] F.obj Y_obj) ◁ rPt0) ≫
              (β_ (F.obj A_obj ⟶[SSet.{u + 2}] F.obj Y_obj) (C_obj ⟶[SSet.{u + 2}] F.obj A_obj)).hom := by
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
          simpa only [Category.assoc] using
            congrArg (· ≫ eComp SSet.{u + 2} C_obj (F.obj A_obj) (F.obj Y_obj)) hpre
        have hstep := hGen (coherentNerveVertexEquiv (NativeCoherentOpposite.O B) y_op)
          (coherentNerveVertexEquiv (NativeCoherentOpposite.O B) a_op)
          (coherentNerveVertexEquiv (NativeCoherentOpposite.O D) Fy_op)
          (coherentNerveVertexEquiv (NativeCoherentOpposite.O D) opFa)
          (coherentNerveVertexEquiv (NativeCoherentOpposite.O D) opC)
          hY_vtx hA_vtx hFy_vtx hOpFa_vtx hOpC_vtx
          ((coherentNerveVertexEquiv_naturality Fop y_op).symm.trans (congrArg _ hFy_op.symm))
          ((coherentNerveVertexEquiv_naturality Fop a_op).symm.trans (congrArg _ hFa_op.symm))
        refine hstep.trans ?_
        congr 1
      have hIsoTheta : IsIso (Q.map (thetaCorepComparison hX C r Y_obj)) :=
        Localization.inverts Q simplicialGeometricWeakEquivalences _
          (simplicialGeometricWeakEquivalences_of_homotopyInverse
            (hasSimplicialHomotopyInverse_thetaCorepComparison hX C r hr Y_obj))
      have hEq_nat : ∀ {a₁ a₂ b₁ b₂ : (N.obj (NativeCoherentOpposite.O D)) _⦋0⦌}
          (ha : a₁ = a₂) (hb : b₁ = b₂),
          Q.map (eqToHom (by rw [ha, hb]) :
            LeanFormalizations.Quasicategories.rightMappingSpace a₁ b₁ ⟶
            LeanFormalizations.Quasicategories.rightMappingSpace a₂ b₂) ≫
            coherentNerveRightMappingToHom a₂ b₂ =
          coherentNerveRightMappingToHom a₁ b₁ ≫
            Q.map (eqToHom (by rw [ha, hb]) :
              (coherentNerveVertexEquiv (NativeCoherentOpposite.O D) a₁ ⟶[SSet.{u + 2}]
                coherentNerveVertexEquiv (NativeCoherentOpposite.O D) b₁) ⟶
              (coherentNerveVertexEquiv (NativeCoherentOpposite.O D) a₂ ⟶[SSet.{u + 2}]
                coherentNerveVertexEquiv (NativeCoherentOpposite.O D) b₂)) := by
        intro a₁ a₂ b₁ b₂ ha hb; subst ha hb
        rw [eqToHom_refl, eqToHom_refl, Q.map_id, Q.map_id, Category.id_comp, Category.comp_id]
      have hEqChain : (Q.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap (N.map Fop) y_op a_op) ≫
            Q.map (eqToHom (by rw [hFy_op, hFa_op]) :
              LeanFormalizations.Quasicategories.rightMappingSpace ((N.map Fop).app (op ⦋0⦌) y_op)
                ((N.map Fop).app (op ⦋0⦌) a_op) ⟶
              LeanFormalizations.Quasicategories.rightMappingSpace Fy_op opFa) ≫
            Q.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose Fy_op e_r_op)) ≫
          coherentNerveRightMappingToHom Fy_op opC =
          coherentNerveRightMappingToHom y_op a_op ≫
          Q.map ((eqToHom (by rw [hY_vtx, hA_vtx]; rfl) :
              (coherentNerveVertexEquiv (NativeCoherentOpposite.O B) y_op ⟶[SSet.{u + 2}]
                coherentNerveVertexEquiv (NativeCoherentOpposite.O B) a_op) ⟶
              (A_obj ⟶[SSet.{u + 2}] Y_obj)) ≫
            thetaCorepComparison hX C r Y_obj ≫
            (eqToHom (by rw [hFy_vtx, hOpC_vtx]; rfl) :
              (C_obj ⟶[SSet.{u + 2}] F.obj Y_obj) ⟶
              (coherentNerveVertexEquiv (NativeCoherentOpposite.O D) Fy_op ⟶[SSet.{u + 2}]
                coherentNerveVertexEquiv (NativeCoherentOpposite.O D) opC))) := by
        rw [htheta, Q.map_comp, Q.map_comp, Category.assoc, Category.assoc,
          hpost, ← Category.assoc (Q.map (eqToHom _)),
          hEq_nat hFy_op.symm hFa_op.symm,
          ← Category.assoc (Q.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap _ _ _)),
          ← Category.assoc (Q.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap _ _ _)),
          hnat]
        simp only [Category.assoc]; rfl
      have hRHS_iso : IsIso (coherentNerveRightMappingToHom y_op a_op ≫
          Q.map ((eqToHom (by rw [hY_vtx, hA_vtx]; rfl) :
              (coherentNerveVertexEquiv (NativeCoherentOpposite.O B) y_op ⟶[SSet.{u + 2}]
                coherentNerveVertexEquiv (NativeCoherentOpposite.O B) a_op) ⟶
              (A_obj ⟶[SSet.{u + 2}] Y_obj)) ≫
            thetaCorepComparison hX C r Y_obj ≫
            (eqToHom (by rw [hFy_vtx, hOpC_vtx]; rfl) :
              (C_obj ⟶[SSet.{u + 2}] F.obj Y_obj) ⟶
              (coherentNerveVertexEquiv (NativeCoherentOpposite.O D) Fy_op ⟶[SSet.{u + 2}]
                coherentNerveVertexEquiv (NativeCoherentOpposite.O D) opC)))) := by
        rw [Functor.map_comp, Functor.map_comp]
        infer_instance
      rw [← hEqChain] at hRHS_iso
      exact IsIso.of_isIso_comp_right _ (coherentNerveRightMappingToHom Fy_op opC)
    -- Now deduce `IsIso (Q.map (opFunctor.map ((Over.pullback (const y)).map p₂).left))`
    have hpb_eq : ((Over.pullback cy).map p₁).left ≫
        ((Over.pullback cy).map f₁).left =
        ((Over.pullback cy).map p_r).left ≫
        ((Over.pullback cy).map π₀).left := by
      rw [← Over.comp_left, ← Functor.map_comp, ← Over.comp_left, ← Functor.map_comp]
      congr 2
      apply Over.OverMorphism.ext
      exact pullback.condition
    have hE_eq : Q.map (SSet.opFunctor.map ((Over.pullback cy).map p₂).left) ≫
        Q.map (SSet.opFunctor.map isoC.hom) ≫ Q.map eC_fib.hom =
        Q.map (SSet.opFunctor.map ((Over.pullback cy).map p₁).left) ≫
        Q.map eA_fib.hom ≫
        Q.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap (N.map Fop) y_op a_op) ≫
        Q.map (eqToHom (by rw [hFy_op, hFa_op])) ≫
        Q.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose Fy_op e_r_op) := by
      have h1_strict : SSet.opFunctor.map ((Over.pullback cy).map p₁).left ≫
          SSet.opFunctor.map f₁y ≫ eFa_fib.hom =
          SSet.opFunctor.map ((Over.pullback cy).map p_r).left ≫
          SSet.opFunctor.map isoR.hom ≫ eR_fib.hom ≫
          LeanFormalizations.Quasicategories.coneFiberRestrictTo
            (SSet.stdSimplex.δ (1 : Fin 2)) hδ1_op Fy_op := by
        rw [← hf₁y_comm, SSet.opFunctor.map_comp, ← Category.assoc _ _ eFa_fib.hom,
          ← Category.assoc (SSet.opFunctor.map ((Over.pullback cy).map p₁).left),
          ← SSet.opFunctor.map_comp, hpb_eq, SSet.opFunctor.map_comp, Category.assoc, Category.assoc,
          ← Category.assoc (SSet.opFunctor.map ((Over.pullback cy).map π₀).left),
          ← SSet.opFunctor.map_comp, hπ₀y_comm, SSet.opFunctor.map_comp, Category.assoc, hsq_π₀]
      have h2_strict : SSet.opFunctor.map ((Over.pullback cy).map p₂).left ≫
          SSet.opFunctor.map isoC.hom ≫ eC_fib.hom =
          SSet.opFunctor.map ((Over.pullback cy).map p_r).left ≫
          SSet.opFunctor.map isoR.hom ≫ eR_fib.hom ≫
          LeanFormalizations.Quasicategories.coneFiberRestrictTo
            (SSet.stdSimplex.δ (0 : Fin 2)) hδ0_op Fy_op := by
        dsimp only [p₂]
        rw [Functor.map_comp, Over.comp_left, SSet.opFunctor.map_comp, Category.assoc,
          ← Category.assoc (SSet.opFunctor.map ((Over.pullback cy).map π₁).left),
          ← SSet.opFunctor.map_comp, hπ₁y_comm, SSet.opFunctor.map_comp, Category.assoc, hsq_π₁]
      have h1 := congrArg Q.map h1_strict
      have h2 := congrArg Q.map h2_strict
      simp only [Q.map_comp] at h1 h2
      have hf₁_Q := congrArg Q.map hsq_f₁
      simp only [Q.map_comp] at hf₁_Q
      rw [h2, ← hQ_post]
      calc Q.map (SSet.opFunctor.map ((Over.pullback cy).map p_r).left) ≫
            Q.map (SSet.opFunctor.map isoR.hom) ≫ Q.map eR_fib.hom ≫
            (Q.map (LeanFormalizations.Quasicategories.coneFiberRestrictTo
                (SSet.stdSimplex.δ (1 : Fin 2)) hδ1_op Fy_op) ≫
             Q.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose Fy_op e_r_op))
          = (Q.map (SSet.opFunctor.map ((Over.pullback cy).map p_r).left) ≫
              Q.map (SSet.opFunctor.map isoR.hom) ≫ Q.map eR_fib.hom ≫
              Q.map (LeanFormalizations.Quasicategories.coneFiberRestrictTo
                (SSet.stdSimplex.δ (1 : Fin 2)) hδ1_op Fy_op)) ≫
            Q.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose Fy_op e_r_op) := by
            simp only [Category.assoc]
        _ = (Q.map (SSet.opFunctor.map ((Over.pullback cy).map p₁).left) ≫
              Q.map (SSet.opFunctor.map f₁y) ≫ Q.map eFa_fib.hom) ≫
            Q.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose Fy_op e_r_op) := by
            rw [h1]
        _ = Q.map (SSet.opFunctor.map ((Over.pullback cy).map p₁).left) ≫
            Q.map eA_fib.hom ≫
            Q.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap (N.map Fop) y_op a_op) ≫
            Q.map (eqToHom (by rw [hFy_op, hFa_op])) ≫
            Q.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose Fy_op e_r_op) := by
            simp only [Category.assoc]
            rw [← Category.assoc (Q.map (SSet.opFunctor.map f₁y)), hf₁_Q]
            simp only [Category.assoc]
    have hRHS_iso : IsIso (Q.map (SSet.opFunctor.map ((Over.pullback cy).map p₁).left) ≫
        Q.map eA_fib.hom ≫
        Q.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap (N.map Fop) y_op a_op) ≫
        Q.map (eqToHom (by rw [hFy_op, hFa_op])) ≫
        Q.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose Fy_op e_r_op)) := by
      have := hQ_p₁
      have := hCompIso
      exact IsIso.comp_isIso
    rw [← hE_eq] at hRHS_iso
    exact IsIso.of_isIso_comp_right _ (Q.map (SSet.opFunctor.map isoC.hom) ≫ Q.map eC_fib.hom)
  -- Combine `hZig₁` and `hZig₂` and transport from `N(B)` to `rTop` along `rTopNerveIso`
  have hZigN : LeftFibrationCovariantZigzag P₁ P₂ :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hZig₁) hZig₂
  have hZigRTop := leftFibrationCovariantZigzag_overMap rTopNerveIso.{u} hZigN
  -- Identify `((Over.map rTopNerveIso.hom).obj P₁)` and `((Over.map rTopNerveIso.hom).obj P₂)`
  -- with the target Over objects over `rTop`
  let e₁ : Over.mk (simplicialUndercategoryProjection
        (SSet.const (toposVertex (isInfinityTopos_functorToposOp hX C)) :
          (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))) ≅
      (Over.map rTopNerveIso.{u}.hom).obj P₁ := by
    let pTop : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) :=
      SSet.const (toposVertex (isInfinityTopos_functorToposOp hX C))
    have hpt : (SSet.const a : (Δ[0] : SSet.{u + 2}) ⟶ N.obj B) ≫ rTopNerveIso.{u}.hom = pTop := by
      rw [const_comp_eq]
      dsimp only [a, A_obj, B, pTop, functorToposOpObj]
      rw [rTopNerveIso_hom_vertex]
    let fwd : joinExtensions (SSet.const a : (Δ[0] : SSet.{u + 2}) ⟶ N.obj B) ≅
        joinExtensions pTop :=
      joinExtensionsPostcompIso (SSet.const a) rTopNerveIso.{u} ≪≫
        eqToIso (congrArg joinExtensions hpt)
    exact Over.isoMk (simplicialUndercategoryIsoShared _ ≪≫ fwd.symm) (by
      change (simplicialUndercategoryIsoShared _).hom ≫ fwd.inv ≫ pA ≫ rTopNerveIso.{u}.hom = _
      have hproj : fwd.inv ≫ pA ≫ rTopNerveIso.{u}.hom = joinExtensionsProjection pTop := by
        have hpe : ((SSet.const a : (Δ[0] : SSet.{u + 2}) ⟶ N.obj B) ≫ rTopNerveIso.{u}.hom) ≫
            rTopNerveIso.{u}.inv = SSet.const a := by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        dsimp only [fwd, joinExtensionsPostcompIso, pA]
        simp only [Iso.trans_inv, eqToIso.inv, Category.assoc]
        rw [← Category.assoc (eqToHom (congrArg joinExtensions hpe)),
          joinExtensions_transport_projection (h := hpe),
          ← Category.assoc _ _ rTopNerveIso.{u}.hom,
          joinExtensionsPostcomp_projection, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          joinExtensions_transport_projection (h := hpt.symm)]
      rw [hproj, simplicialUndercategoryIsoShared_projection]; rfl)
  let e₂ : (Over.map rTopNerveIso.{u}.hom).obj P₂ ≅
      Over.mk (pullback.snd
        (simplicialUndercategoryProjection
          (SSet.const (catInfinity.vertexEquiv.{u + 1}.symm (smallCatObj C)) :
            (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}))
        (theta X)) := by
    have hθ : rTopNerveIso.{u}.hom ≫ theta X = N.map F := by
      dsimp only [theta, N, F]
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    let sq : IsPullback (pullback.fst pC (N.map F) ≫ (simplicialUndercategoryIsoShared _).inv)
        (pullback.snd pC (N.map F) ≫ rTopNerveIso.{u}.hom)
        (simplicialUndercategoryProjection (SSet.const c : (Δ[0] : SSet.{u + 2}) ⟶ N.obj D))
        (theta X) :=
      (IsPullback.of_hasPullback pC (N.map F)).of_iso (Iso.refl _)
        (simplicialUndercategoryIsoShared _).symm rTopNerveIso.{u} (Iso.refl _)
        (by simp) (by simp)
        (by rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, ← simplicialUndercategoryIsoShared_projection,
          Iso.inv_hom_id_assoc])
        (by rw [Iso.refl_hom, Category.comp_id, hθ])
    exact Over.isoMk sq.isoPullback sq.isoPullback_hom_snd
  have hpTop : leftFibrations (simplicialUndercategoryProjection
      (SSet.const (toposVertex (isInfinityTopos_functorToposOp hX C)) :
        (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))) := by
    let : (rTop.{u} : SSet.{u + 2}).Quasicategory := ProperGeometricMorphisms.quasicategory_rTop
    exact (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hP₂' : leftFibrations ((Over.map rTopNerveIso.{u}.hom).obj P₂).hom :=
    leftFibrations.comp_mem _ _ hP₂ (leftFibrations.of_isIso rTopNerveIso.{u}.hom)
  exact Relation.EqvGen.trans _ _ _
    (leftFibrationCovariantZigzag_of_iso e₁ hpTop)
    (Relation.EqvGen.trans _ _ _ hZigRTop (leftFibrationCovariantZigzag_of_iso e₂ hP₂'))

/-- **Section-restriction form of corrected HTT Remark 6.3.4.10.**
If `q : K^◁ ⟶ RTop` is a limit diagram in `RTop`, then for every small quasicategory `C`,
restricting sections of `(Cat̂_∞)_{C↑/} ⟶ Cat̂_∞` along `K ↪ K^◁` over `q ≫ θ_X` is a
simplicial homotopy equivalence. -/
theorem hasSimplicialHomotopyInverse_sectionRestriction_theta_of_isLimitDiagram
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (C : SSet.{u}) [C.Quasicategory] {K : SSet.{u + 2}}
    (q : simplicialLeftCone K ⟶ (rTop.{u} : SSet.{u + 2})) (hq : IsLimitDiagram q) :
    letI : X.Quasicategory := hX.quasicategory
    HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K)
        (simplicialUndercategoryProjection
          (SSet.const (catInfinity.vertexEquiv.{u + 1}.symm (smallCatObj C)) :
            (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}))
        (q ≫ theta X)) := by
  let : X.Quasicategory := hX.quasicategory
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := ProperGeometricMorphisms.quasicategory_rTop
  let : largeCatInfinity.{u}.Quasicategory := inferInstance
  have hA := (isLimitDiagram_iff_representableSectionRestriction q).1 hq
    (toposVertex (isInfinityTopos_functorToposOp hX C))
  have hZig := leftFibrationCovariantZigzag_functorToposOp_theta hX C
  let p := simplicialUndercategoryProjection
    (SSet.const (catInfinity.vertexEquiv.{u + 1}.symm (smallCatObj C)) :
      (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
  have hPB : HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) (pullback.snd p (theta X)) q) :=
    (hZig.sectionRestriction_iff q (simplicialLeftConeDiagram.app K)).1 hA
  have hp : leftFibrations p :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hp' : leftFibrations (pullback.snd p (theta X)) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p (theta X)) hp
  let : (sectionSpace p (q ≫ theta X)).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p (simplicialLeftConeDiagram.app K ≫ q ≫ theta X)).KanComplex :=
    kanComplex_sectionSpace_left hp _
  let : (sectionSpace (pullback.snd p (theta X)) q).KanComplex := kanComplex_sectionSpace_left hp' _
  let : (sectionSpace (pullback.snd p (theta X)) (simplicialLeftConeDiagram.app K ≫ q)).KanComplex :=
    kanComplex_sectionSpace_left hp' _
  let a := sectionSpaceBaseChange p (theta X) q (q ≫ theta X) rfl
  let c := sectionSpaceBaseChange p (theta X) (simplicialLeftConeDiagram.app K ≫ q)
    (simplicialLeftConeDiagram.app K ≫ q ≫ theta X) (Category.assoc _ _ _)
  have hsq : sectionSpaceRestriction (simplicialLeftConeDiagram.app K) p (q ≫ theta X) ≫ c =
      a ≫ sectionSpaceRestriction (simplicialLeftConeDiagram.app K) (pullback.snd p (theta X)) q := by
    apply sectionSpace_hom_ext
    rw [sectionSpaceHomEquiv_comp_parameter, sectionSpaceHomEquiv_comp_restriction]
    dsimp only [a, c, sectionSpaceBaseChange]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      rw [← sectionSpaceHomEquiv_comp_parameter, Category.comp_id,
        ← Category.id_comp (sectionSpaceRestriction _ p _), sectionSpaceHomEquiv_comp_restriction]
    · simp only [Category.assoc, pullback.lift_snd]
      rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc,
        CartesianMonoidalCategory.whiskerRight_fst_assoc]
  have hsq' : sectionSpaceRestriction (simplicialLeftConeDiagram.app K) (pullback.snd p (theta X)) q ≫ inv c =
      inv a ≫ sectionSpaceRestriction (simplicialLeftConeDiagram.app K) p (q ≫ theta X) := by
    rw [IsIso.eq_inv_comp]
    apply (cancel_mono c).1
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, hsq]
  exact hasSimplicialHomotopyInverse_of_iso_square _ _ (inv a) (inv c) hsq' hPB

/-! ### Section 3: Small-limit preservation of `θ_X : RTop ⟶ Cat̂_∞` -/

private theorem kanComplex_prod (A B : SSet.{v}) [A.KanComplex] [B.KanComplex] :
    (A ⊗ B).KanComplex := by
  refine (kanComplex_iff_hornFilling _).2 fun n i f ↦ ?_
  obtain ⟨a, ha⟩ := (kanComplex_iff_hornFilling A).1 inferInstance n i (f ≫ fst A B)
  obtain ⟨b, hb⟩ := (kanComplex_iff_hornFilling B).1 inferInstance n i (f ≫ snd A B)
  refine ⟨lift a b, ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [Category.assoc, CartesianMonoidalCategory.lift_fst] using ha
  · simpa only [Category.assoc, CartesianMonoidalCategory.lift_snd] using hb

private def equivalenceCoreProdIso (A B : SSet.{v}) [A.Quasicategory] [B.Quasicategory] :
    (equivalenceCore (A ⊗ B) : SSet.{v}) ≅
      (equivalenceCore A : SSet.{v}) ⊗ (equivalenceCore B : SSet.{v}) :=
  let : (A ⊗ B).Quasicategory := quasicategory_of_innerFibration (snd A B)
  let : (equivalenceCore A : SSet.{v}).KanComplex := kanComplex_equivalenceCore A
  let : (equivalenceCore B : SSet.{v}).KanComplex := kanComplex_equivalenceCore B
  let : ((equivalenceCore A : SSet.{v}) ⊗ (equivalenceCore B : SSet.{v})).KanComplex :=
    kanComplex_prod _ _
  have hinv : ((equivalenceCoreLiftEquiv ((equivalenceCore A : SSet.{v}) ⊗
      (equivalenceCore B : SSet.{v})) (A ⊗ B)).symm
      ((equivalenceCore A).ι ⊗ₘ (equivalenceCore B).ι)) ≫ (equivalenceCore (A ⊗ B)).ι =
      (equivalenceCore A).ι ⊗ₘ (equivalenceCore B).ι :=
    (equivalenceCoreLiftEquiv _ (A ⊗ B)).apply_symm_apply _
  { hom := lift (equivalenceCoreMap (fst A B)) (equivalenceCoreMap (snd A B))
    inv := (equivalenceCoreLiftEquiv _ (A ⊗ B)).symm
      ((equivalenceCore A).ι ⊗ₘ (equivalenceCore B).ι)
    hom_inv_id := by
      apply (cancel_mono (equivalenceCore (A ⊗ B)).ι).1
      rw [Category.assoc, hinv, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
          CartesianMonoidalCategory.lift_fst_assoc, equivalenceCoreMap_ι]
      · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
          CartesianMonoidalCategory.lift_snd_assoc, equivalenceCoreMap_ι]
    inv_hom_id := by
      apply CartesianMonoidalCategory.hom_ext
      · apply (cancel_mono (equivalenceCore A).ι).1
        rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst_assoc,
          equivalenceCoreMap_ι, ← Category.assoc, hinv,
          CartesianMonoidalCategory.tensorHom_fst, Category.id_comp]
      · apply (cancel_mono (equivalenceCore B).ι).1
        rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd_assoc,
          equivalenceCoreMap_ι, ← Category.assoc, hinv,
          CartesianMonoidalCategory.tensorHom_snd, Category.id_comp] }

private def homotopyTensor {A B C D : SSet.{v}} {f₁ f₂ : A ⟶ B} {g₁ g₂ : C ⟶ D}
    (H₁ : SSet.Homotopy f₁ f₂) (H₂ : SSet.Homotopy g₁ g₂) :
    SSet.Homotopy (f₁ ⊗ₘ g₁) (f₂ ⊗ₘ g₂) where
  h := lift (lift (fst (A ⊗ C) (Δ[1] : SSet.{v}) ≫ fst A C) (snd (A ⊗ C) Δ[1]))
            (lift (fst (A ⊗ C) (Δ[1] : SSet.{v}) ≫ snd A C) (snd (A ⊗ C) Δ[1])) ≫
       (H₁.h ⊗ₘ H₂.h)
  h₀ := by
    change SSet.ι₀ ≫ _ = f₁ ⊗ₘ g₁
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.lift_fst_assoc]
      have h1 : SSet.ι₀ ≫ lift (fst (A ⊗ C) (Δ[1] : SSet.{v}) ≫ fst A C) (snd (A ⊗ C) Δ[1]) =
          fst A C ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₀]
        · simp [SSet.ι₀, SSet.comp_const]
      rw [← Category.assoc, h1, Category.assoc, H₁.h₀]
    · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
        CartesianMonoidalCategory.lift_snd_assoc]
      have h2 : SSet.ι₀ ≫ lift (fst (A ⊗ C) (Δ[1] : SSet.{v}) ≫ snd A C) (snd (A ⊗ C) Δ[1]) =
          snd A C ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₀]
        · simp [SSet.ι₀, SSet.comp_const]
      rw [← Category.assoc, h2, Category.assoc, H₂.h₀]
  h₁ := by
    change SSet.ι₁ ≫ _ = f₂ ⊗ₘ g₂
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.lift_fst_assoc]
      have h1 : SSet.ι₁ ≫ lift (fst (A ⊗ C) (Δ[1] : SSet.{v}) ≫ fst A C) (snd (A ⊗ C) Δ[1]) =
          fst A C ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₁]
        · simp [SSet.ι₁, SSet.comp_const]
      rw [← Category.assoc, h1, Category.assoc, H₁.h₁]
    · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
        CartesianMonoidalCategory.lift_snd_assoc]
      have h2 : SSet.ι₁ ≫ lift (fst (A ⊗ C) (Δ[1] : SSet.{v}) ≫ snd A C) (snd (A ⊗ C) Δ[1]) =
          snd A C ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₁]
        · simp [SSet.ι₁, SSet.comp_const]
      rw [← Category.assoc, h2, Category.assoc, H₂.h₁]
  rel := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
    rintro ⟨⟨_, hx⟩, _⟩; exact False.elim hx

private theorem hasSimplicialHomotopyInverse_tensorHom {A B C D : SSet.{v}}
    {f : A ⟶ B} {g : C ⟶ D}
    (hf : HasSimplicialHomotopyInverse f) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse (f ⊗ₘ g) := by
  obtain ⟨t₁, ⟨hL₁⟩, ⟨hR₁⟩⟩ := hf
  obtain ⟨t₂, ⟨hL₂⟩, ⟨hR₂⟩⟩ := hg
  refine ⟨t₁ ⊗ₘ t₂, ?_, ?_⟩
  · rw [tensorHom_comp_tensorHom]
    have hL := homotopyTensor hL₁ hL₂
    refine ⟨⟨hL.h, hL.h₀, ?_, hL.rel⟩⟩
    rw [hL.h₁]; change (𝟙 A ⊗ₘ 𝟙 C) = 𝟙 (A ⊗ C); exact id_tensorHom_id A C
  · rw [tensorHom_comp_tensorHom]
    have hR := homotopyTensor hR₁ hR₂
    refine ⟨⟨hR.h, hR.h₀, ?_, hR.rel⟩⟩
    rw [hR.h₁]; change (𝟙 B ⊗ₘ 𝟙 D) = 𝟙 (B ⊗ D); exact id_tensorHom_id B D

private theorem hasSimplicialHomotopyInverse_of_ulift {A B : SSet.{u}} {f : A ⟶ B}
    (hf : HasSimplicialHomotopyInverse ((SSet.uliftFunctor.{u + 1, u}).map f)) :
    HasSimplicialHomotopyInverse f := by
  let U := SSet.uliftFunctor.{u + 1, u}
  obtain ⟨t', ⟨hL'⟩, ⟨hR'⟩⟩ := hf
  let t : B ⟶ A := fullyFaithfulSSetULift.{u, u + 1}.preimage t'
  have ht : U.map t = t' := fullyFaithfulSSetULift.{u, u + 1}.map_preimage t'
  have pullHomotopy : ∀ {X Y : SSet.{u}} {a b : X ⟶ Y},
      SSet.Homotopy (U.map a) (U.map b) → SSet.Homotopy a b := by
    intro X Y a b H
    let eProd : U.obj (X ⊗ (Δ[1] : SSet.{u})) ≅ U.obj X ⊗ (Δ[1] : SSet.{u + 1}) :=
      NatIso.ofComponents (fun d ↦
        (Equiv.mk
          (fun p : ULift ((X ⊗ (Δ[1] : SSet.{u})).obj d) ↦
            (ULift.up p.down.1, (uliftStdIso.{u, u + 1} ⦋1⦌).hom.app d (ULift.up p.down.2)))
          (fun p : ULift (X.obj d) × (Δ[1] : SSet.{u + 1}).obj d ↦
            ULift.up (p.1.down, ((uliftStdIso.{u, u + 1} ⦋1⦌).inv.app d p.2).down))
          (fun ⟨⟨x, s⟩⟩ ↦ by
            have h : (uliftStdIso.{u, u + 1} ⦋1⦌).inv.app d
                ((uliftStdIso.{u, u + 1} ⦋1⦌).hom.app d (ULift.up s)) = ULift.up s := by
              change (((uliftStdIso.{u, u + 1} ⦋1⦌).hom ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).inv).app d)
                (ULift.up s) = ULift.up s
              rw [Iso.hom_inv_id]; rfl
            exact congrArg (fun z : ULift _ ↦ ULift.up (x, z.down)) h)
          (fun ⟨⟨x⟩, s⟩ ↦ by
            have h : (uliftStdIso.{u, u + 1} ⦋1⦌).hom.app d
                ((uliftStdIso.{u, u + 1} ⦋1⦌).inv.app d s) = s := by
              change (((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom).app d) s = s
              rw [Iso.inv_hom_id]; rfl
            exact congrArg (fun z ↦ (ULift.up x, z)) h)).toIso)
        (by
          intro d₁ d₂ g
          apply ConcreteCategory.hom_ext
          intro ⟨⟨x, s⟩⟩
          apply Prod.ext
          · rfl
          · exact (CategoryTheory.ConcreteCategory.congr_hom
              ((uliftStdIso.{u, u + 1} ⦋1⦌).hom.naturality g)
              (ULift.up s : (U.obj Δ[1]).obj d₁)).symm)
    have hι : ∀ (i : Fin 2),
        U.map (lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))) ≫ eProd.hom =
          lift (𝟙 (U.obj X)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) := by
      intro i
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro ⟨x⟩
      dsimp only [NatTrans.comp_app, ConcreteCategory.comp_apply, eProd, NatIso.ofComponents_hom_app]
      fin_cases i <;> rfl
    refine ⟨fullyFaithfulSSetULift.{u, u + 1}.preimage (eProd.hom ≫ H.h), ?_, ?_, ?_⟩
    · apply fullyFaithfulSSetULift.{u, u + 1}.map_injective
      rw [U.map_comp, fullyFaithfulSSetULift.map_preimage, ← Category.assoc]
      change U.map (lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) ≫ eProd.hom ≫ H.h = _
      rw [← Category.assoc, hι 0]
      exact H.h₀
    · apply fullyFaithfulSSetULift.{u, u + 1}.map_injective
      rw [U.map_comp, fullyFaithfulSSetULift.map_preimage, ← Category.assoc]
      change U.map (lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))) ≫ eProd.hom ≫ H.h = _
      rw [← Category.assoc, hι 1]
      exact H.h₁
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
      rintro ⟨⟨_, hx⟩, _⟩; exact False.elim hx
  refine ⟨t, ⟨pullHomotopy ?_⟩, ⟨pullHomotopy ?_⟩⟩
  · rw [U.map_comp, U.map_id, ht]; exact hL'
  · rw [U.map_comp, U.map_id, ht]; exact hR'

private theorem equivalenceCore_inclusion_isIso_of_kanComplex (X : SSet.{v}) [X.KanComplex] :
    IsIso (equivalenceCore X).ι := by
  let : IsSplitEpi (equivalenceCore X).ι := IsSplitEpi.mk' ⟨
    (equivalenceCoreLiftEquiv X X).symm (𝟙 X), (equivalenceCoreLiftEquiv X X).apply_symm_apply _⟩
  exact isIso_of_mono_of_isSplitEpi _

private theorem coreMap_square {W X Y Z : SSet.{v}} {a : W ⟶ X} {b : X ⟶ Z}
    {c : W ⟶ Y} {d : Y ⟶ Z} (h : a ≫ b = c ≫ d) :
    equivalenceCoreFunctor.map a ≫ equivalenceCoreFunctor.map b =
      equivalenceCoreFunctor.map c ≫ equivalenceCoreFunctor.map d := by
  simpa only [Functor.map_comp] using congrArg equivalenceCoreFunctor.map h

/-- A functor between quasicategories that induces simplicial homotopy equivalences on
equivalence cores and on equivalence cores of arrow categories is a categorical equivalence. -/
private theorem categoricalEquivalences_of_core_and_arrowCore {A L : SSet.{v}}
    [A.Quasicategory] [L.Quasicategory] (m : A ⟶ L)
    (h0 : HasSimplicialHomotopyInverse (equivalenceCoreMap m))
    (h1 : HasSimplicialHomotopyInverse (equivalenceCoreMap ((ihom (Δ[1] : SSet.{v})).map m))) :
    SSet.categoricalEquivalences m := by
  rw [categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse]
  constructor
  · -- Essential surjectivity from `h0`
    refine ⟨fun y ↦ ?_⟩
    let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
    let y₀ : L _⦋0⦌ := HomotopyCategory.objEquiv y
    let yCoreMap : (Δ[0] : SSet.{v}) ⟶ (equivalenceCore L : SSet.{v}) :=
      (equivalenceCoreLiftEquiv Δ[0] L).symm (SSet.const y₀)
    have hyCoreMap : yCoreMap ≫ (equivalenceCore L).ι = SSet.const y₀ :=
      (equivalenceCoreLiftEquiv Δ[0] L).apply_symm_apply _
    let yCore : (equivalenceCore L : SSet.{v}) _⦋0⦌ := SSet.yonedaEquiv yCoreMap
    have hyCore_val : (equivalenceCore L).ι.app (op ⦋0⦌) yCore = y₀ := by
      change ((equivalenceCore L).ι.app (op ⦋0⦌)) (SSet.yonedaEquiv yCoreMap) = y₀
      rw [← SSet.yonedaEquiv_comp, hyCoreMap, SSet.yonedaEquiv_const]
    obtain ⟨g, _, ⟨hR⟩⟩ := h0
    let xCore : (equivalenceCore A : SSet.{v}) _⦋0⦌ := g.app (op ⦋0⦌) yCore
    let x₀ : A _⦋0⦌ := (equivalenceCore A).ι.app (op ⦋0⦌) xCore
    let eCoreMap : (Δ[1] : SSet.{v}) ⟶ (equivalenceCore L : SSet.{v}) :=
      lift (SSet.const yCore) (𝟙 (Δ[1] : SSet.{v})) ≫ hR.h
    have heCore₀ : SSet.stdSimplex.δ (1 : Fin 2) ≫ eCoreMap =
        SSet.const ((equivalenceCoreMap m).app (op ⦋0⦌) xCore) := by
      have hι : SSet.stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const yCore) (𝟙 (Δ[1] : SSet.{v})) =
          SSet.const yCore ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₀, SSet.comp_const]
        · simp [SSet.ι₀, SSet.stdSimplex.δ_one_eq_const, SSet.comp_const]
      rw [← Category.assoc, hι, Category.assoc, hR.h₀, SSet.const_comp]
      rfl
    have heCore₁ : SSet.stdSimplex.δ (0 : Fin 2) ≫ eCoreMap = SSet.const yCore := by
      have hι : SSet.stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const yCore) (𝟙 (Δ[1] : SSet.{v})) =
          SSet.const yCore ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₁, SSet.comp_const]
        · simp [SSet.ι₁, SSet.stdSimplex.δ_zero_eq_const, SSet.comp_const]
      rw [← Category.assoc, hι, Category.assoc, hR.h₁, Category.comp_id]
    let eMap : (Δ[1] : SSet.{v}) ⟶ L := eCoreMap ≫ (equivalenceCore L).ι
    have hsrc : L.δ 1 (SSet.yonedaEquiv eMap) = m.app (op ⦋0⦌) x₀ := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, heCore₀]
      have hιm := congrArg (fun f ↦ f.app (op ⦋0⦌) xCore) (equivalenceCoreMap_ι m)
      have hconst : (SSet.const ((equivalenceCoreMap m).app (op ⦋0⦌) xCore) : (Δ[0] : SSet.{v}) ⟶ _) ≫
          (equivalenceCore L).ι = SSet.const ((equivalenceCore L).ι.app (op ⦋0⦌)
            ((equivalenceCoreMap m).app (op ⦋0⦌) xCore)) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
      rw [hconst, SSet.yonedaEquiv_const]
      exact hιm
    have htgt : L.δ 0 (SSet.yonedaEquiv eMap) = y₀ := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, heCore₁]
      have hconst : (SSet.const yCore : (Δ[0] : SSet.{v}) ⟶ _) ≫ (equivalenceCore L).ι =
          SSet.const ((equivalenceCore L).ι.app (op ⦋0⦌) yCore) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
      rw [hconst, SSet.yonedaEquiv_const, hyCore_val]
    let e : L.Edge (m.app (op ⦋0⦌) x₀) y₀ := SSet.Edge.mk (SSet.yonedaEquiv eMap) hsrc htgt
    have heMem : e.edge ∈ (equivalenceCore L).obj (op ⦋1⦌) := by
      change SSet.yonedaEquiv (eCoreMap ≫ (equivalenceCore L).ι) ∈ (equivalenceCore L).obj (op ⦋1⦌)
      rw [SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv eCoreMap).property
    have : IsIso (HomotopyCategory.homMk e) :=
      (edge_mem_equivalenceCore_iff_isIso_homMk e).1 heMem
    refine ⟨HomotopyCategory.mk x₀, ⟨asIso (HomotopyCategory.homMk e) ≪≫
      eqToIso (HomotopyCategory.objEquiv.injective rfl)⟩⟩
  · -- Fully faithfulness from `h0` and `h1` via cylinder mapping fibers
    intro x y
    let x' := m.app (op ⦋0⦌) x
    let y' := m.app (op ⦋0⦌) y
    have hCyl : HasSimplicialHomotopyInverse (cylinderMappingFiberMap m x y) := by
      let T := (Δ[0] : SSet.{v})
      let p := arrowEndpoints A
      let p' := arrowEndpoints L
      let t : T ⟶ A ⊗ A := SSet.const (x, y)
      let t' : T ⟶ L ⊗ L := SSet.const (x', y')
      let a := (ihom (Δ[1] : SSet.{v})).map m
      let z := m ⊗ₘ m
      let f := cylinderMappingFiberMap m x y
      have ha : a ≫ p' = p ≫ z := arrowEndpoints_postcomp m
      have ht : 𝟙 T ≫ t' = t ≫ z := by
        rw [Category.id_comp]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]; rfl
      have hf₁ : f ≫ pullback.fst p' t' = pullback.fst p t ≫ a :=
        cylinderMappingFiberMap_comp_fst m x y
      have hf₂ : f ≫ pullback.snd p' t' = pullback.snd p t ≫ 𝟙 T :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      let : T.KanComplex := kanComplex_standardPoint
      let : (A ⊗ A).Quasicategory := quasicategory_tensorSquare A
      let : (L ⊗ L).Quasicategory := quasicategory_tensorSquare L
      let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
      let : (cylinderMappingFiber x' y').KanComplex := cylinderMappingFiber_kanComplex x' y'
      let I := equivalenceCoreFunctor.{v}
      let : (I.obj T).KanComplex := kanComplex_equivalenceCore T
      let : (I.obj ((ihom (Δ[1] : SSet.{v})).obj A)).KanComplex := kanComplex_equivalenceCore _
      let : (I.obj ((ihom (Δ[1] : SSet.{v})).obj L)).KanComplex := kanComplex_equivalenceCore _
      let : (I.obj (A ⊗ A)).KanComplex := kanComplex_equivalenceCore _
      let : (I.obj (L ⊗ L)).KanComplex := kanComplex_equivalenceCore _
      let hp := quasicategoryIsofibrations_arrowEndpoints A
      let hp' := quasicategoryIsofibrations_arrowEndpoints L
      let : Fibration (I.map p) := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations p hp
      let : Fibration (I.map p') := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations p' hp'
      let s : IsPullback (I.map (pullback.fst p t)) (I.map (pullback.snd p t)) (I.map p) (I.map t) :=
        (isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations
          (IsPullback.of_hasPullback p t).flip hp).flip
      let s' : IsPullback (I.map (pullback.fst p' t')) (I.map (pullback.snd p' t')) (I.map p') (I.map t') :=
        (isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations
          (IsPullback.of_hasPullback p' t').flip hp').flip
      let g := pullback.map (I.map p) (I.map t) (I.map p') (I.map t')
        (I.map a) (I.map (𝟙 T)) (I.map z) (coreMap_square ha.symm) (coreMap_square ht.symm)
      have hzCore : HasSimplicialHomotopyInverse (I.map z) := by
        have : (equivalenceCore A : SSet.{v}).KanComplex := kanComplex_equivalenceCore A
        have : (equivalenceCore L : SSet.{v}).KanComplex := kanComplex_equivalenceCore L
        have : ((equivalenceCore A : SSet.{v}) ⊗ (equivalenceCore A : SSet.{v})).KanComplex :=
          kanComplex_prod (equivalenceCore A : SSet.{v}) (equivalenceCore A : SSet.{v})
        have : ((equivalenceCore L : SSet.{v}) ⊗ (equivalenceCore L : SSet.{v})).KanComplex :=
          kanComplex_prod (equivalenceCore L : SSet.{v}) (equivalenceCore L : SSet.{v})
        let eA := equivalenceCoreProdIso A A
        let eL := equivalenceCoreProdIso L L
        have hsq : (equivalenceCoreMap m ⊗ₘ equivalenceCoreMap m) ≫ eL.inv = eA.inv ≫ I.map z := by
          apply (cancel_mono (equivalenceCore (L ⊗ L)).ι).1
          change ((equivalenceCoreMap m ⊗ₘ equivalenceCoreMap m) ≫ eL.inv) ≫ (equivalenceCore (L ⊗ L)).ι =
            (eA.inv ≫ equivalenceCoreMap z) ≫ (equivalenceCore (L ⊗ L)).ι
          rw [Category.assoc, Category.assoc, equivalenceCoreMap_ι]
          have hinvA : eA.inv ≫ (equivalenceCore (A ⊗ A)).ι =
              (equivalenceCore A).ι ⊗ₘ (equivalenceCore A).ι :=
            (equivalenceCoreLiftEquiv _ (A ⊗ A)).apply_symm_apply _
          have hinvL : eL.inv ≫ (equivalenceCore (L ⊗ L)).ι =
              (equivalenceCore L).ι ⊗ₘ (equivalenceCore L).ι :=
            (equivalenceCoreLiftEquiv _ (L ⊗ L)).apply_symm_apply _
          rw [hinvL, ← Category.assoc eA.inv, hinvA, tensorHom_comp_tensorHom,
            tensorHom_comp_tensorHom, equivalenceCoreMap_ι]
        exact hasSimplicialHomotopyInverse_of_iso_square
          (equivalenceCoreMap m ⊗ₘ equivalenceCoreMap m) (I.map z) eA.inv eL.inv hsq
          (hasSimplicialHomotopyInverse_tensorHom h0 h0)
      have hg : HasSimplicialHomotopyInverse g :=
        hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
          (I.map (𝟙 T)) (I.map a) (I.map z) (coreMap_square ht) (coreMap_square ha)
          (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
            (categoricalEquivalences.of_isIso (𝟙 T)))
          h1 hzCore
      have hw : I.map f ≫ s'.isoPullback.hom = s.isoPullback.hom ≫ g := by
        apply pullback.hom_ext
        · simp only [Category.assoc, g, pullback.map, pullback.lift_fst]
          rw [s'.isoPullback_hom_fst, s.isoPullback_hom_fst_assoc]
          exact coreMap_square hf₁
        · simp only [Category.assoc, g, pullback.map, pullback.lift_snd]
          rw [s'.isoPullback_hom_snd, s.isoPullback_hom_snd_assoc]
          exact coreMap_square hf₂
      let : (pullback (I.map p) (I.map t)).KanComplex :=
        haveI := kanFibration_pullback_snd (I.map p) (I.map t)
        isFibrant_of_fibration (pullback.snd (I.map p) (I.map t))
      let : (pullback (I.map p') (I.map t')).KanComplex :=
        haveI := kanFibration_pullback_snd (I.map p') (I.map t')
        isFibrant_of_fibration (pullback.snd (I.map p') (I.map t'))
      let : (I.obj (cylinderMappingFiber x y)).KanComplex := kanComplex_equivalenceCore _
      let : (I.obj (cylinderMappingFiber x' y')).KanComplex := kanComplex_equivalenceCore _
      have hcore : HasSimplicialHomotopyInverse (I.map f) :=
        hasSimplicialHomotopyInverse_of_iso_square g (I.map f) s.isoPullback.inv s'.isoPullback.inv
          (by
            symm
            rw [s'.isoPullback.eq_comp_inv, Category.assoc, s.isoPullback.inv_comp_eq, hw]) hg
      let : IsIso (equivalenceCore (cylinderMappingFiber x y)).ι :=
        equivalenceCore_inclusion_isIso_of_kanComplex _
      let : IsIso (equivalenceCore (cylinderMappingFiber x' y')).ι :=
        equivalenceCore_inclusion_isIso_of_kanComplex _
      exact hasSimplicialHomotopyInverse_of_iso_square (I.map f) f
        (equivalenceCore (cylinderMappingFiber x y)).ι (equivalenceCore (cylinderMappingFiber x' y')).ι
        (equivalenceCoreMap_ι f) hcore
    -- Transfer from `cylinderMappingFiberMap` to `rightMappingSpaceMap`
    let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
    let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection _) _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace x' y').KanComplex :=
      kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection _) _
    let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
    let : (cylinderMappingFiber x' y').KanComplex := cylinderMappingFiber_kanComplex x' y'
    let K := toKanHomotopyCategory.{v}
    have h1 := (isIso_toKanHomotopyCategory_map_iff_of_kan (rightMappingSpaceToCylinderFiber x y)).2
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x y)
    have h2 := (isIso_toKanHomotopyCategory_map_iff_of_kan (rightMappingSpaceToCylinderFiber x' y')).2
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x' y')
    have h3 := (isIso_toKanHomotopyCategory_map_iff_of_kan (cylinderMappingFiberMap m x y)).2 hCyl
    have hnat := congrArg K.map (rightMappingSpaceToCylinderFiber_naturality m x y)
    rw [K.map_comp, K.map_comp] at hnat
    have hIso : IsIso (K.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap m x y)) := by
      have := h1; have := h2; have := h3
      have hcomp : IsIso (K.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap m x y) ≫
          K.map (rightMappingSpaceToCylinderFiber x' y')) := by
        rw [← hnat]; infer_instance
      exact IsIso.of_isIso_comp_right _ (K.map (rightMappingSpaceToCylinderFiber x' y'))
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 hIso

/-! #### Cone comparison and left-anodyne join helpers -/

private abbrev coneApex {K C : SSet.{v}} (c : simplicialLeftCone K ⟶ C) : C _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c)

private def coneVertex {K C : SSet.{v}} {p : K ⟶ C} (c : simplicialLeftCone K ⟶ C)
    (hc : simplicialLeftConeDiagram.app K ≫ c = p) : (simplicialOvercategory p) _⦋0⦌ :=
  (simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩

private theorem simplicialOvercategoryProjection_coneVertex {K C : SSet.{v}} {p : K ⟶ C}
    (c : simplicialLeftCone K ⟶ C) (hc : simplicialLeftConeDiagram.app K ≫ c = p) :
    (simplicialOvercategoryProjection p).app (op ⦋0⦌) (coneVertex c hc) =
      coneApex c := by
  have h0 : SSet.yonedaEquiv.symm (coneVertex c hc) ≫ simplicialOvercategoryProjection p =
      simplicialLeftConePoint.app K ≫ c := by
    rw [simplicialOvercategoryProjection_homEquiv]
    have hv : (simplicialOvercategoryHomEquiv p Δ[0]
        (SSet.yonedaEquiv.symm (coneVertex c hc))).val = c := by
      have h1 := simplicialOvercategoryVertexEquiv_apply_val p (coneVertex c hc)
      rw [coneVertex, Equiv.apply_symm_apply] at h1
      exact h1.symm
    rw [hv]; rfl
  have h1 := congrArg SSet.yonedaEquiv h0
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
  exact h1

private def coneComparisonApexEdge {K C : SSet.{v}} {p : K ⟶ C} {c q : simplicialLeftCone K ⟶ C}
    {hc : simplicialLeftConeDiagram.app K ≫ c = p}
    {hq : simplicialLeftConeDiagram.app K ≫ q = p}
    (e : (simplicialOvercategory p).Edge (coneVertex c hc) (coneVertex q hq)) :
    C.Edge (coneApex c) (coneApex q) :=
  (e.map (simplicialOvercategoryProjection p)).ofEq
    (simplicialOvercategoryProjection_coneVertex c hc)
    (simplicialOvercategoryProjection_coneVertex q hq)

private theorem isLimitDiagram_iff_isFinal_coneVertex {K C : SSet.{v}} [C.Quasicategory] {p : K ⟶ C}
    (c : simplicialLeftCone K ⟶ C) (hc : simplicialLeftConeDiagram.app K ≫ c = p) :
    IsLimitDiagram c ↔ IsFinal (simplicialOvercategory p) (coneVertex c hc) := by
  have h := isInfinityLimit_iff_isLimitDiagram p (coneVertex c hc)
  change IsFinal (simplicialOvercategory p) (coneVertex c hc) ↔
    IsLimitDiagram ((simplicialOvercategoryVertexEquiv p) (coneVertex c hc)).val at h
  rw [coneVertex, Equiv.apply_symm_apply] at h
  exact h.symm

private theorem exists_coneComparisonEdge {K C : SSet.{v}} [C.Quasicategory] {p : K ⟶ C}
    (c q : simplicialLeftCone K ⟶ C)
    (hc : simplicialLeftConeDiagram.app K ≫ c = p)
    (hq : simplicialLeftConeDiagram.app K ≫ q = p)
    (hqLim : IsLimitDiagram q) :
    Nonempty ((simplicialOvercategory p).Edge (coneVertex c hc) (coneVertex q hq)) := by
  have hFin : IsFinal (simplicialOvercategory p) (coneVertex q hq) :=
    (isLimitDiagram_iff_isFinal_coneVertex q hq).1 hqLim
  obtain ⟨e, hsrc, htgt⟩ := hFin.exists_hom (coneVertex c hc)
  exact ⟨Edge.mk e hsrc htgt⟩

private theorem isLimitDiagram_of_isIso_coneComparison {K C : SSet.{v}} [C.Quasicategory]
    {p : K ⟶ C} {c q : simplicialLeftCone K ⟶ C}
    {hc : simplicialLeftConeDiagram.app K ≫ c = p}
    {hq : simplicialLeftConeDiagram.app K ≫ q = p}
    (hqLim : IsLimitDiagram q)
    (e : (simplicialOvercategory p).Edge (coneVertex c hc) (coneVertex q hq))
    (he : IsIso (HomotopyCategory.homMk (coneComparisonApexEdge e))) :
    IsLimitDiagram c := by
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  have hqFin : IsFinal (simplicialOvercategory p) (coneVertex q hq) :=
    (isLimitDiagram_iff_isFinal_coneVertex q hq).1 hqLim
  have hEdgeIso : IsIso (HomotopyCategory.homMk e) := by
    have hProj : IsIso (HomotopyCategory.homMk e) ↔
        IsIso (HomotopyCategory.homMk (e.map (simplicialOvercategoryProjection p))) := by
      rw [← isTruncatedMorphism_neg_two_iff_isIso, ← isTruncatedMorphism_neg_two_iff_isIso]
      exact (isRightFibration_simplicialOvercategoryProjection p).isTruncatedMorphism_map_iff (-2) e
    exact hProj.2 (isIso_homMk_of_edge_eq (coneComparisonApexEdge e)
      (e.map (simplicialOvercategoryProjection p)) rfl he)
  exact (isLimitDiagram_iff_isFinal_coneVertex c hc).2
    ((isTruncatedObject_neg_two_iff_isFinal (coneVertex c hc)).1
      ((isTruncatedObject_iff_of_iso (asIso (HomotopyCategory.homMk e)) (-2)).2
        ((isTruncatedObject_neg_two_iff_isFinal (coneVertex q hq)).2 hqFin)))

private theorem leftAnodyneExtensions_stdSimplex_δ1 :
    leftAnodyneExtensions (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) := by
  have h : (SSet.horn.{v} 1 0 : (Δ[1] : SSet.{v}).Subcomplex) = SSet.stdSimplex.face {1}ᶜ := by
    apply le_antisymm
    · rw [SSet.horn_eq_iSup]
      refine iSup_le fun j ↦ ?_
      have hj : j.val ≠ 0 := j.property
      have eq : j.val = 1 := by rcases j with ⟨j, _⟩; fin_cases j <;> simp_all
      rw [eq]
    · exact SSet.face_le_horn (1 : Fin 2) 0 (by decide)
  let e : (Δ[0] : SSet.{v}) ≅ (Λ[1, 0] : SSet.{v}) :=
    SSet.stdSimplex.faceSingletonComplIso (1 : Fin 2) ≪≫ SSet.Subcomplex.eqToIso h.symm
  have he : e.hom ≫ (SSet.horn 1 0).ι = SSet.stdSimplex.δ (1 : Fin 2) := by
    dsimp [e]
    rw [Category.assoc, SSet.Subcomplex.eqToIso_hom, SSet.Subcomplex.homOfLE_ι,
      SSet.stdSimplex.faceSingletonComplIso_hom_ι]
  rw [← he]
  exact leftFibrations.llp.comp_mem _ _ (leftFibrations.llp_of_isIso e.hom)
    (fun _ _ _ hq ↦ hq _ ⟨0, by decide⟩)

private theorem leftAnodyneExtensions_simplicialJoinInl_interval (K : SSet.{v}) :
    leftAnodyneExtensions (simplicialJoinInl (Δ[1] : SSet.{v}) K) := by
  let P := (Δ[0] : SSet.{v})
  let I := (Δ[1] : SSet.{v})
  let E := (⊥_ SSet.{v})
  let j : P ⟶ I := SSet.stdSimplex.δ (1 : Fin 2)
  let k : E ⟶ K := initial.to K
  have : Mono k := by
    let i := (⊥ : K.Subcomplex).ι
    let e := initialIsInitial.uniqueUpToIso (Subcomplex.isInitialBot (X := K))
    have hk : k = e.hom ≫ i := initialIsInitial.hom_ext _ _
    rw [hk]; infer_instance
  let : IsIso (simplicialJoinInl P E) := isIso_simplicialJoinInl_initial P
  let : IsIso (simplicialJoinInl I E) := isIso_simplicialJoinInl_initial I
  let eP : simplicialJoin P E ≅ P := (asIso (simplicialJoinInl P E)).symm
  let Q := pushout (simplicialJoinBifunctor.map (𝟙 P ×ₘ k))
    (simplicialJoinBifunctor.map (j ×ₘ 𝟙 E))
  let po : IsPushout (simplicialJoinBifunctor.map (𝟙 P ×ₘ k))
      (simplicialJoinBifunctor.map (j ×ₘ 𝟙 E)) (pushout.inl _ _) (pushout.inr _ _) :=
    IsPushout.of_hasPushout _ _
  let v : Q ⟶ simplicialJoin I K :=
    pushout.desc (simplicialJoinBifunctor.map (j ×ₘ 𝟙 K))
      (simplicialJoinBifunctor.map (𝟙 I ×ₘ k))
      (by
        rw [← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp,
          Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp])
  have hv : leftAnodyneExtensions v :=
    leftAnodyneExtensions_of_isPushout_join j leftAnodyneExtensions_stdSimplex_δ1 k po
      (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)
  have h1 : leftAnodyneExtensions (simplicialJoinBifunctor.map (𝟙 P ×ₘ k)) := by
    have heq : simplicialJoinInl P E ≫ simplicialJoinBifunctor.map (𝟙 P ×ₘ k) =
        simplicialJoinInl P K := by
      simpa only [Category.id_comp] using simplicialJoinInl_naturality (𝟙 P) k
    have hcomp : simplicialJoinBifunctor.map (𝟙 P ×ₘ k) = eP.hom ≫ simplicialJoinInl P K := by
      rw [← heq, ← Category.assoc, show eP.hom = inv (simplicialJoinInl P E) from rfl,
        IsIso.inv_hom_id, Category.id_comp]
    rw [hcomp]
    exact leftFibrations.llp.comp_mem _ _ (leftFibrations.llp_of_isIso eP.hom)
      (leftAnodyneExtensions_simplicialJoinInl_point K)
  have hinr : leftAnodyneExtensions (pushout.inr (simplicialJoinBifunctor.map (𝟙 P ×ₘ k))
      (simplicialJoinBifunctor.map (j ×ₘ 𝟙 E))) :=
    leftFibrations.llp.of_isPushout po.flip h1
  have hfact : simplicialJoinInl I K =
      simplicialJoinInl I E ≫ pushout.inr _ _ ≫ v := by
    rw [pushout.inr_desc]
    simpa only [Category.id_comp] using (simplicialJoinInl_naturality (𝟙 I) k).symm
  rw [hfact]
  exact leftFibrations.llp.comp_mem _ _ (leftFibrations.llp_of_isIso (simplicialJoinInl I E))
    (leftFibrations.llp.comp_mem _ _ hinr hv)

private def simplicialUndercategoryChangeIso {A B C : SSet.{v}} (e : A ≅ B)
    (d : B ⟶ C) {r : A ⟶ C} (h : e.hom ≫ d = r) :
    simplicialUndercategory d ≅ simplicialUndercategory r where
  hom := simplicialUndercategoryChange d e.hom (𝟙 C) (by rw [Category.comp_id, h])
  inv := simplicialUndercategoryChange r e.inv (𝟙 C) (by rw [Category.comp_id, ← h, Iso.inv_hom_id_assoc])
  hom_inv_id := by
    apply (simplicialUndercategoryHomEquiv d _).injective; apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change,
      ← Category.id_comp (simplicialUndercategoryChange d e.hom (𝟙 C) _),
      simplicialUndercategoryHomEquiv_change,
      Category.comp_id, Category.comp_id, ← Category.assoc, ← Functor.map_comp, prod_comp,
      Iso.inv_hom_id, Category.id_comp, show (𝟙 B ×ₘ 𝟙 _) = 𝟙 _ from rfl,
      simplicialJoinBifunctor.map_id, Category.id_comp]
  inv_hom_id := by
    apply (simplicialUndercategoryHomEquiv r _).injective; apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change,
      ← Category.id_comp (simplicialUndercategoryChange r e.inv (𝟙 C) _),
      simplicialUndercategoryHomEquiv_change,
      Category.comp_id, Category.comp_id, ← Category.assoc, ← Functor.map_comp, prod_comp,
      Iso.hom_inv_id, Category.id_comp, show (𝟙 A ×ₘ 𝟙 _) = 𝟙 _ from rfl,
      simplicialJoinBifunctor.map_id, Category.id_comp]

private theorem simplicialUndercategoryChangeIso_projection {A B C : SSet.{v}} (e : A ≅ B)
    (d : B ⟶ C) {r : A ⟶ C} (h : e.hom ≫ d = r) :
    (simplicialUndercategoryChangeIso e d h).hom ≫ simplicialUndercategoryProjection r =
      simplicialUndercategoryProjection d := by
  dsimp only [simplicialUndercategoryChangeIso]
  rw [simplicialUndercategoryChange_projection, Category.comp_id]

private theorem hasSimplicialHomotopyInverse_iff_geometric {A B : SSet.{v}}
    [A.KanComplex] [B.KanComplex] (f : A ⟶ B) :
    HasSimplicialHomotopyInverse f ↔ simplicialGeometricWeakEquivalences f :=
  (isIso_toKanHomotopyCategory_map_iff_of_kan f).symm.trans
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).symm

private theorem simplicialJoinOpIso_inv_naturality_id_right {X Y Y' : SSet.{v}} (g : Y ⟶ Y') :
    (simplicialJoinOpIso X Y).inv ≫ SSet.opFunctor.map (simplicialJoinBifunctor.map (𝟙 X ×ₘ g)) =
      simplicialJoinBifunctor.map (SSet.opFunctor.map g ×ₘ 𝟙 (SSet.opFunctor.obj X)) ≫
        (simplicialJoinOpIso X Y').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  have h := simplicialJoinOpIso_naturality (𝟙 X) g
  rw [SSet.opFunctor.map_id] at h
  exact h

private theorem simplicialOvercategoryOpIso_projection_local {K X : SSet.{v}} (p : K ⟶ X) :
    (simplicialOvercategoryOpIso p).hom ≫ simplicialUndercategoryProjection (SSet.opFunctor.map p) =
      SSet.opFunctor.map (simplicialOvercategoryProjection p) := by
  have h1 := simplicialUndercategoryProjection_homEquiv (SSet.opFunctor.map p)
    (simplicialOvercategoryOpIso p).hom
  have h2 := simplicialOvercategoryOpIso_homEquiv p (𝟙 (simplicialOvercategory p))
  rw [SSet.opFunctor.map_id, Category.id_comp] at h2
  rw [h1, h2, ← Category.assoc]
  have hInl : simplicialJoinInr K.op (simplicialOvercategory p).op ≫
      (simplicialJoinOpIso (simplicialOvercategory p) K).inv =
      SSet.opFunctor.map (simplicialJoinInl (simplicialOvercategory p) K) := by
    rw [Iso.comp_inv_eq]
    exact (simplicialJoinOpIso_inl (simplicialOvercategory p) K).symm
  change (simplicialJoinInr K.op (simplicialOvercategory p).op ≫
      (simplicialJoinOpIso (simplicialOvercategory p) K).inv) ≫ _ = _
  rw [hInl, ← SSet.opFunctor.map_comp,
    ← simplicialOvercategoryProjection_homEquiv p (𝟙 (simplicialOvercategory p)), Category.id_comp]

private theorem simplicialUndercategoryOpIso_projection_local {K C : SSet.{v}} (p : K ⟶ C) :
    (simplicialUndercategoryOpIso p).hom ≫ simplicialOvercategoryProjection (SSet.opFunctor.map p) =
      SSet.opFunctor.map (simplicialUndercategoryProjection p) := by
  rw [simplicialUndercategoryOpIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Category.assoc, ← simplicialOvercategoryIsoShared_projection (SSet.opFunctor.map p),
    Iso.inv_hom_id_assoc, joinExtensionsOpIso_projection]
  change SSet.opFunctor.map (simplicialUndercategoryIsoShared p).hom ≫
      SSet.opFunctor.map (joinExtensionsProjection p) = _
  rw [← SSet.opFunctor.map_comp, simplicialUndercategoryIsoShared_projection]

private def oppositePointOvercategoryIso_local {C : SSet.{v}} (y : C _⦋0⦌) :
    (simplicialUndercategory (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C)).op ≅
      simplicialOvercategory (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{v}) ⟶ C.op) := by
  let p : (Δ[0] : SSet.{v}) ⟶ C := SSet.const y
  let k := (SSet.stdSimplex.opIso.{v} ⦋0⦌).inv
  have hk : k ≫ SSet.opFunctor.map p = SSet.const (SSet.opObjEquiv.symm y) := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_map_op, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  have := isIso_leftJoinExtensionsRestrict k (SSet.opFunctor.map p)
  exact simplicialUndercategoryOpIso p ≪≫ simplicialOvercategoryIsoShared (SSet.opFunctor.map p) ≪≫
    asIso (leftJoinExtensionsRestrict k (SSet.opFunctor.map p)) ≪≫
    (simplicialOvercategoryIsoShared (k ≫ SSet.opFunctor.map p)).symm ≪≫
    eqToIso (congrArg simplicialOvercategory hk)

private theorem oppositePointOvercategoryIso_projection_local {C : SSet.{v}} (y : C _⦋0⦌) :
    (oppositePointOvercategoryIso_local y).hom ≫
      simplicialOvercategoryProjection (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{v}) ⟶ C.op) =
      SSet.opFunctor.map (simplicialUndercategoryProjection (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C)) := by
  let p : (Δ[0] : SSet.{v}) ⟶ C := SSet.const y
  let k := (SSet.stdSimplex.opIso.{v} ⦋0⦌).inv
  have hk : k ≫ SSet.opFunctor.map p = SSet.const (SSet.opObjEquiv.symm y) := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_map_op, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  have ht : eqToHom (congrArg simplicialOvercategory hk) ≫ simplicialOvercategoryProjection _ =
      simplicialOvercategoryProjection (k ≫ SSet.opFunctor.map p) := by
    generalize k ≫ SSet.opFunctor.map p = f at hk ⊢
    generalize SSet.const (SSet.opObjEquiv.symm y) = g at hk ⊢
    subst g
    simp
  simp only [oppositePointOvercategoryIso_local, Iso.trans_hom, asIso_hom, Iso.symm_hom, eqToIso.hom,
    Category.assoc, ht]
  rw [← simplicialOvercategoryIsoShared_projection (k ≫ SSet.opFunctor.map p), Iso.inv_hom_id_assoc,
    leftJoinExtensionsRestrict_projection, simplicialOvercategoryIsoShared_projection,
    simplicialUndercategoryOpIso_projection_local]

private def sectionSpacePostcomposeIso_local {E E' S B : SSet.{v}} {p : E ⟶ S}
    {p' : E' ⟶ S} (e : E ≅ E') (he : e.hom ≫ p' = p) (b : B ⟶ S) :
    sectionSpace p b ≅ sectionSpace p' b where
  hom := sectionSpacePostcompose p p' e.hom he b
  inv := sectionSpacePostcompose p' p e.inv (by rw [← he, Iso.inv_hom_id_assoc]) b
  hom_inv_id := by
    apply pullback.hom_ext
    · simp only [sectionSpacePostcompose, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        ← Functor.map_comp, Iso.hom_inv_id, Category.id_comp]
      rw [(CategoryTheory.ihom B).map_id _, Category.comp_id]
    · simp [sectionSpacePostcompose]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp only [sectionSpacePostcompose, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        ← Functor.map_comp, Iso.inv_hom_id, Category.id_comp]
      rw [(CategoryTheory.ihom B).map_id _, Category.comp_id]
    · simp [sectionSpacePostcompose]

private theorem geometric_sectionSpaceRestriction_iff_of_targetIso_local {E E' S A B : SSet.{v}}
    {p : E ⟶ S} {p' : E' ⟶ S} (e : E ≅ E') (he : e.hom ≫ p' = p) (b : B ⟶ S) (i : A ⟶ B) :
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p b) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p' b) := by
  let eA := sectionSpacePostcomposeIso_local e he (i ≫ b)
  let eB := sectionSpacePostcomposeIso_local e he b
  have h : sectionSpaceRestriction i p b ≫ eA.hom = eB.hom ≫ sectionSpaceRestriction i p' b := by
    let T := sectionSpace p b
    apply (sectionSpaceHomEquiv p' (i ≫ b) T).injective
    apply Subtype.ext
    change ((sectionSpaceHomEquiv p' (i ≫ b) T)
      (sectionSpaceRestriction i p b ≫ sectionSpacePostcompose p p' e.hom he (i ≫ b))).val =
        ((sectionSpaceHomEquiv p' (i ≫ b) T)
          (sectionSpacePostcompose p p' e.hom he b ≫ sectionSpaceRestriction i p' b)).val
    rw [sectionSpaceHomEquiv_comp_postcompose, ← Category.id_comp (sectionSpaceRestriction i p b),
      sectionSpaceHomEquiv_comp_restriction, ← Category.id_comp (sectionSpacePostcompose p p' e.hom he b),
      sectionSpaceHomEquiv_comp_restriction, sectionSpaceHomEquiv_comp_postcompose, Category.assoc]
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ eA.hom,
    h, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]

private def sectionSpaceDiagramIso_local {E S B B' : SSet.{v}} (p : E ⟶ S) (b : B ⟶ S)
    (e : B' ≅ B) : sectionSpace p b ≅ sectionSpace p (e.hom ≫ b) where
  hom := sectionSpaceRestrictTo p e.hom rfl
  inv := sectionSpaceRestrictTo p e.inv (by rw [Iso.inv_hom_id_assoc])
  hom_inv_id := by
    rw [sectionSpaceRestrictTo_comp]
    exact (sectionSpaceRestrictTo_congr p e.inv_hom_id _ (Category.id_comp b)).trans
      (sectionSpaceRestrictTo_id p b (Category.id_comp b))
  inv_hom_id := by
    rw [sectionSpaceRestrictTo_comp]
    exact (sectionSpaceRestrictTo_congr p e.hom_inv_id _ (Category.id_comp (e.hom ≫ b))).trans
      (sectionSpaceRestrictTo_id p _ (Category.id_comp (e.hom ≫ b)))

private theorem geometric_sectionSpaceRestriction_iff_of_shapeIso_local {E S A B B' : SSet.{v}}
    (p : E ⟶ S) (b : B ⟶ S) (e : B' ≅ B) (i : A ⟶ B') :
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction (i ≫ e.hom) p b) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p (e.hom ≫ b)) := by
  let I := sectionSpaceDiagramIso_local p b e
  have hw : I.hom ≫ sectionSpaceRestriction i p (e.hom ≫ b) =
      sectionSpaceRestrictTo p (i ≫ e.hom) (Category.assoc i e.hom b) :=
    sectionSpaceRestrictTo_comp p e.hom i rfl rfl
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso I.hom,
    hw, sectionSpaceRestrictTo_eq, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]

private theorem representableSectionRestriction_iff_op_local {K C : SSet.{v}} [C.Quasicategory]
    (q : simplicialLeftCone K ⟶ C) (y : C _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K)
        (simplicialUndercategoryProjection (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C)) q) ↔
    HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialRightConeDiagram.app K.op)
        (simplicialOvercategoryProjection (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{v}) ⟶ C.op))
        (oppositeLimitConeDiagram q)) := by
  let p := simplicialUndercategoryProjection (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C)
  let p' := simplicialOvercategoryProjection (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{v}) ⟶ C.op)
  let i := simplicialLeftConeDiagram.app K
  let j := simplicialRightConeDiagram.app K.op
  let q' := oppositeLimitConeDiagram q
  let : C.op.Quasicategory := quasicategory_op
  have hp := (isLeftFibration_iff_leftFibrations p).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hp' := (isRightFibration_iff_rightFibrations p').1 (isRightFibration_simplicialOvercategoryProjection _)
  let : (sectionSpace p q).KanComplex := kanComplex_sectionSpace_left hp q
  let : (sectionSpace p (i ≫ q)).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p' q').KanComplex := kanComplex_sectionSpace_right hp' q'
  let : (sectionSpace p' (j ≫ q')).KanComplex := kanComplex_sectionSpace_right hp' _
  change HasSimplicialHomotopyInverse (sectionSpaceRestriction i p q) ↔
    HasSimplicialHomotopyInverse (sectionSpaceRestriction j p' q')
  rw [hasSimplicialHomotopyInverse_iff_geometric, hasSimplicialHomotopyInverse_iff_geometric,
    geometric_sectionSpaceRestriction_iff_op, geometric_sectionSpaceRestriction_iff_of_targetIso_local
      (oppositePointOvercategoryIso_local y) (oppositePointOvercategoryIso_projection_local y)]
  have h := geometric_sectionSpaceRestriction_iff_of_shapeIso_local p' (SSet.opFunctor.map q)
    (simplicialLeftConeOpIso K).symm j
  change simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (j ≫ (simplicialLeftConeOpIso K).inv) p' (SSet.opFunctor.map q)) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction j p' q') at h
  rwa [simplicialLeftConeOpIso_inv_diagram] at h

private theorem coneFiberRestrictTo_op_homEquiv_eq {K C : SSet.{v}} (q : simplicialLeftCone K ⟶ C) :
    let O := SSet.opFunctor.{v}
    let i : K ⟶ simplicialLeftCone K := simplicialLeftConeDiagram.app K
    let p : K ⟶ C := i ≫ q
    (simplicialJoinOpIso (leftJoinExtensions q) K).inv ≫
      O.map (simplicialOvercategoryHomEquiv p (leftJoinExtensions q)
        (leftJoinExtensionsRestrictTo i rfl ≫ (simplicialOvercategoryIsoShared p).inv)).val =
    simplicialJoinBifunctor.map (O.map i ×ₘ 𝟙 (O.obj (leftJoinExtensions q))) ≫
      (simplicialJoinOpIso (leftJoinExtensions q) (simplicialLeftCone K)).inv ≫
      O.map (simplicialOvercategoryHomEquiv q (leftJoinExtensions q)
        (simplicialOvercategoryIsoShared q).inv).val := by
  intro O i p
  have hLeft : (simplicialOvercategoryHomEquiv p (leftJoinExtensions q)
      (leftJoinExtensionsRestrictTo i rfl ≫ (simplicialOvercategoryIsoShared p).inv)).val =
      simplicialJoinBifunctor.map (𝟙 (leftJoinExtensions q) ×ₘ i) ≫
        (simplicialOvercategoryHomEquiv q (leftJoinExtensions q)
          (simplicialOvercategoryIsoShared q).inv).val := by
    have hs := simplicialOvercategoryIsoShared_homEquiv q (𝟙 _ ≫ (simplicialOvercategoryIsoShared q).inv)
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hs
    have hs' := simplicialOvercategoryIsoShared_homEquiv (i ≫ q)
      (𝟙 _ ≫ leftJoinExtensionsRestrict i q ≫ (simplicialOvercategoryIsoShared (i ≫ q)).inv)
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] at hs'
    let g := ((simplicialJoinUnderRightAdjunction (simplicialLeftCone K)).homEquiv
      (leftJoinExtensions q) (Under.mk q)).symm (𝟙 _)
    have hrg := congrArg (((simplicialJoinUnderRightAdjunction K).homEquiv
      (leftJoinExtensions q) (Under.mk (i ≫ q))).symm) (leftJoinExtensionsRestrict_homEquiv i q g)
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hrg
    have h1 : (simplicialOvercategoryHomEquiv p (leftJoinExtensions q)
        (leftJoinExtensionsRestrictTo i rfl ≫ (simplicialOvercategoryIsoShared p).inv)).val =
        (simplicialOvercategoryHomEquiv (i ≫ q) (leftJoinExtensions q)
          (𝟙 _ ≫ leftJoinExtensionsRestrict i q ≫ (simplicialOvercategoryIsoShared (i ≫ q)).inv)).val := by
      rw [Category.id_comp]; rfl
    have h2 : (simplicialOvercategoryHomEquiv q (leftJoinExtensions q)
        (simplicialOvercategoryIsoShared q).inv).val =
        (simplicialOvercategoryHomEquiv q (leftJoinExtensions q)
          (𝟙 _ ≫ (simplicialOvercategoryIsoShared q).inv)).val := by
      rw [Category.id_comp]
    rw [h1, h2, ← hs, ← hs']
    exact congrArg Under.Hom.right hrg
  rw [hLeft, O.map_comp, ← Category.assoc,
    simplicialJoinOpIso_inv_naturality_id_right (X := leftJoinExtensions q) i, Category.assoc]

private theorem hasSimplicialHomotopyInverse_coneFiberRestrictTo_iff_sectionSpace
    {K C : SSet.{v}} [C.Quasicategory] (q : simplicialLeftCone K ⟶ C) (x : C _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (coneFiberRestrictTo (simplicialLeftConeDiagram.app K)
        (rfl : simplicialLeftConeDiagram.app K ≫ q = simplicialLeftConeDiagram.app K ≫ q) x) ↔
    HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K)
        (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) q) := by
  let : C.op.Quasicategory := quasicategory_op
  rw [representableSectionRestriction_iff_op_local q x,
    ← coneFiberRestriction_iff_representableSectionRestriction (oppositeLimitConeDiagram q)
      (SSet.opObjEquiv.symm x) (simplicialRightConeDiagram.app K.op)]
  let O := SSet.opFunctor.{v}
  let i : K ⟶ simplicialLeftCone K := simplicialLeftConeDiagram.app K
  let p : K ⟶ C := i ≫ q
  let q' : simplicialRightCone K.op ⟶ C.op := oppositeLimitConeDiagram q
  let j : K.op ⟶ simplicialRightCone K.op := simplicialRightConeDiagram.app K.op
  have hjq' : j ≫ q' = O.map p := by
    dsimp only [q', oppositeLimitConeDiagram, j, p]
    rw [← Category.assoc, simplicialLeftConeOpIso_inv_diagram, ← O.map_comp]
  let eSliceCone : (leftJoinExtensions q).op ≅ simplicialUndercategory q' :=
    O.mapIso (simplicialOvercategoryIsoShared q).symm ≪≫
      simplicialOvercategoryOpIso q ≪≫
      simplicialUndercategoryChangeIso (simplicialLeftConeOpIso K).symm (O.map q)
        (rfl : (simplicialLeftConeOpIso K).symm.hom ≫ O.map q = q')
  have hProjCone : eSliceCone.hom ≫ simplicialUndercategoryProjection q' =
      O.map (leftJoinExtensionsProjection q) := by
    dsimp only [eSliceCone, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [Category.assoc, Category.assoc, simplicialUndercategoryChangeIso_projection,
      simplicialOvercategoryOpIso_projection_local, ← O.map_comp,
      (Iso.inv_comp_eq _).2 (simplicialOvercategoryIsoShared_projection q).symm]
  let eSliceBase : (leftJoinExtensions p).op ≅ simplicialUndercategory (j ≫ q') :=
    O.mapIso (simplicialOvercategoryIsoShared p).symm ≪≫
      simplicialOvercategoryOpIso p ≪≫
      simplicialUndercategoryChangeIso (Iso.refl K.op) (O.map p) (by rw [Iso.refl_hom, Category.id_comp, hjq'])
  have hProjBase : eSliceBase.hom ≫ simplicialUndercategoryProjection (j ≫ q') =
      O.map (leftJoinExtensionsProjection p) := by
    dsimp only [eSliceBase, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [Category.assoc, Category.assoc, simplicialUndercategoryChangeIso_projection,
      simplicialOvercategoryOpIso_projection_local, ← O.map_comp,
      (Iso.inv_comp_eq _).2 (simplicialOvercategoryIsoShared_projection p).symm]
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let eCone : (pullback (leftJoinExtensionsProjection q) (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).op ≅
      simplicialUndercategoryFiber q' (SSet.const (SSet.opObjEquiv.symm x)) := by
    have hpb : IsPullback
        (O.map (pullback.fst (leftJoinExtensionsProjection q) (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) ≫
          eSliceCone.hom)
        (O.map (pullback.snd (leftJoinExtensionsProjection q) (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) ≫
          (SSet.stdSimplex.opIso ⦋0⦌).hom)
        (simplicialUndercategoryProjection q') (SSet.const (SSet.opObjEquiv.symm x)) := by
      let pbIso := PreservesPullback.iso O (leftJoinExtensionsProjection q)
        (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)
      refine (IsPullback.of_hasPullback (O.map (leftJoinExtensionsProjection q))
        (O.map (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C))).of_iso pbIso.symm eSliceCone
        (SSet.stdSimplex.opIso ⦋0⦌) (Iso.refl _)
        (by rw [Iso.symm_hom, PreservesPullback.iso_inv_fst_assoc])
        (by rw [Iso.symm_hom, PreservesPullback.iso_inv_snd_assoc])
        (by rw [Iso.refl_hom, Category.comp_id]; exact hProjCone.symm)
        (by rw [Iso.refl_hom, Category.comp_id]; exact opFunctor_map_const_vertex x)
    exact hpb.isoPullback
  let eBase : (pullback (leftJoinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).op ≅
      simplicialUndercategoryFiber (j ≫ q') (SSet.const (SSet.opObjEquiv.symm x)) := by
    have hpb : IsPullback
        (O.map (pullback.fst (leftJoinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) ≫
          eSliceBase.hom)
        (O.map (pullback.snd (leftJoinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) ≫
          (SSet.stdSimplex.opIso ⦋0⦌).hom)
        (simplicialUndercategoryProjection (j ≫ q')) (SSet.const (SSet.opObjEquiv.symm x)) := by
      let pbIso := PreservesPullback.iso O (leftJoinExtensionsProjection p)
        (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)
      refine (IsPullback.of_hasPullback (O.map (leftJoinExtensionsProjection p))
        (O.map (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C))).of_iso pbIso.symm eSliceBase
        (SSet.stdSimplex.opIso ⦋0⦌) (Iso.refl _)
        (by rw [Iso.symm_hom, PreservesPullback.iso_inv_fst_assoc])
        (by rw [Iso.symm_hom, PreservesPullback.iso_inv_snd_assoc])
        (by rw [Iso.refl_hom, Category.comp_id]; exact hProjBase.symm)
        (by rw [Iso.refl_hom, Category.comp_id]; exact opFunctor_map_const_vertex x)
    exact hpb.isoPullback
  have hSq : O.map (coneFiberRestrictTo i (rfl : i ≫ q = p) x) ≫ eBase.hom =
      eCone.hom ≫ simplicialUndercategoryFiberRestrict q' j (SSet.const (SSet.opObjEquiv.symm x)) := by
    apply pullback.hom_ext
    · have h1 : eBase.hom ≫ pullback.fst (simplicialUndercategoryProjection (j ≫ q')) _ =
          O.map (pullback.fst (leftJoinExtensionsProjection p) _) ≫ eSliceBase.hom :=
        IsPullback.isoPullback_hom_fst _
      have h2 : eCone.hom ≫ pullback.fst (simplicialUndercategoryProjection q') _ =
          O.map (pullback.fst (leftJoinExtensionsProjection q) _) ≫ eSliceCone.hom :=
        IsPullback.isoPullback_hom_fst _
      rw [Category.assoc, h1, ← Category.assoc, ← O.map_comp, coneFiberRestrictTo_fst, O.map_comp,
        Category.assoc, Category.assoc, simplicialUndercategoryFiberChange_fst,
        ← Category.assoc eCone.hom, h2]
      simp only [Category.assoc]
      congr 1
      apply (simplicialUndercategoryHomEquiv (j ≫ q') _).injective
      apply Subtype.ext
      dsimp only [eSliceBase, eSliceCone, simplicialUndercategoryChangeIso, Iso.trans_hom,
        Functor.mapIso_hom, Iso.symm_hom]
      rw [← Category.assoc (O.map (leftJoinExtensionsRestrictTo i _)),
        ← Category.assoc (O.map (leftJoinExtensionsRestrictTo i _) ≫ _),
        simplicialUndercategoryHomEquiv_change, Category.comp_id, ← O.map_comp,
        simplicialOvercategoryOpIso_homEquiv]
      rw [simplicialUndercategoryHomEquiv_change, Category.comp_id,
        ← Category.assoc (O.map (simplicialOvercategoryIsoShared q).inv),
        simplicialUndercategoryHomEquiv_change, Category.comp_id,
        simplicialOvercategoryOpIso_homEquiv,
        ← Category.assoc (simplicialJoinBifunctor.map (j ×ₘ _)), ← Functor.map_comp,
        show (j ×ₘ 𝟙 (O.obj (leftJoinExtensions q))) ≫
            ((simplicialLeftConeOpIso K).inv ×ₘ 𝟙 (O.obj (leftJoinExtensions q))) =
          (j ≫ (simplicialLeftConeOpIso K).inv) ×ₘ 𝟙 (O.obj (leftJoinExtensions q)) by
          apply Prod.ext
          · rfl
          · exact Category.id_comp _,
        simplicialLeftConeOpIso_inv_diagram, Iso.refl_hom]
      have hIdJoin : simplicialJoinBifunctor.map (𝟙 K.op ×ₘ 𝟙 (O.obj (leftJoinExtensions q))) = 𝟙 _ :=
        CategoryTheory.Functor.map_id simplicialJoinBifunctor (K.op, O.obj (leftJoinExtensions q))
      rw [hIdJoin]
      exact (Category.id_comp _).trans (coneFiberRestrictTo_op_homEquiv_eq q)
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let : (pullback (leftJoinExtensionsProjection q) (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection q) _
  let : (pullback (leftJoinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection p) _
  let : (simplicialUndercategoryFiber q' (SSet.const (SSet.opObjEquiv.symm x))).KanComplex :=
    kanComplex_simplicialUndercategoryFiber q' _
  let : (simplicialUndercategoryFiber (j ≫ q') (SSet.const (SSet.opObjEquiv.symm x))).KanComplex :=
    kanComplex_simplicialUndercategoryFiber (j ≫ q') _
  rw [hasSimplicialHomotopyInverse_iff_geometric, hasSimplicialHomotopyInverse_iff_geometric,
    ← simplicialGeometricWeakEquivalences_opFunctor_map_iff]
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ eBase.hom,
    hSq, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]

/-- `coneFiberRestrictTo (δ 0)` along an edge `e : y ⟶ z` at `x` is a simplicial homotopy
equivalence if and only if `rightMappingSpacePostcompose x e` is a simplicial homotopy equivalence. -/
private theorem hasSimplicialHomotopyInverse_coneFiberRestrictTo_δ0_iff_rightMappingSpacePostcompose
    {C : SSet.{v}} [C.Quasicategory] {y z : C _⦋0⦌} (e : C.Edge y z) (x : C _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (coneFiberRestrictTo (SSet.stdSimplex.δ (0 : Fin 2))
        (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z)) x) ↔
    HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose x e) := by
  let O := SSet.opFunctor.{v}
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : C.op.Quasicategory := quasicategory_op
  let : C.op.op.Quasicategory := quasicategory_op
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let pE : (Δ[1] : SSet.{v}) ⟶ C := SSet.yonedaEquiv.symm e.edge
  let hδ0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ pE = SSet.const z :=
    e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z)
  let eOp : C.op.Edge (SSet.opObjEquiv.symm z) (SSet.opObjEquiv.symm y) := opEdge e
  let fOp : (Δ[1] : SSet.{v}) ⟶ C.op := SSet.yonedaEquiv.symm eOp.edge
  let w : C.op _⦋0⦌ := SSet.opObjEquiv.symm x
  -- Step 1: `(stdSimplex.opIso ⦋1⦌).inv ≫ O.map pE = fOp` and `δ 1 ≫ opIso.inv = O.map (δ 0)`
  have hOpIso1_map : (SSet.stdSimplex.opIso.{v} ⦋1⦌).inv ≫ O.map pE = fOp := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change SSet.yonedaEquiv ((SSet.stdSimplex.opIso.{v} ⦋1⦌).inv ≫ O.map (SSet.yonedaEquiv.symm e.edge)) = _
    rw [yonedaEquiv_map_op, Equiv.apply_symm_apply]
    exact (opEdge_edge e).symm
  have hδ1_op : SSet.stdSimplex.δ (1 : Fin 2) ≫ (SSet.stdSimplex.opIso.{v} ⦋1⦌).inv =
      (SSet.stdSimplex.opIso.{v} ⦋0⦌).inv ≫ O.map (SSet.stdSimplex.δ (0 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, yonedaEquiv_map_op]
    apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
  have hδ1_fOp : SSet.stdSimplex.δ (1 : Fin 2) ≫ fOp =
      (SSet.stdSimplex.opIso.{v} ⦋0⦌).inv ≫ O.map (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C) := by
    rw [← hOpIso1_map, ← Category.assoc, hδ1_op, Category.assoc, ← O.map_comp, hδ0]
  -- Step 2: Compare `O.map (coneFiberRestrictTo (δ 0) hδ0 x)` with `simplicialUndercategoryFiberRestrict fOp (δ 1) (const w)`
  let eSliceE : (leftJoinExtensions pE).op ≅ simplicialUndercategory fOp :=
    O.mapIso (simplicialOvercategoryIsoShared pE).symm ≪≫
      simplicialOvercategoryOpIso pE ≪≫
      simplicialUndercategoryChangeIso (SSet.stdSimplex.opIso.{v} ⦋1⦌).symm (O.map pE) hOpIso1_map
  have hProjE : eSliceE.hom ≫ simplicialUndercategoryProjection fOp =
      O.map (leftJoinExtensionsProjection pE) := by
    dsimp only [eSliceE, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [Category.assoc, Category.assoc, simplicialUndercategoryChangeIso_projection,
      simplicialOvercategoryOpIso_projection_local, ← O.map_comp,
      (Iso.inv_comp_eq _).2 (simplicialOvercategoryIsoShared_projection pE).symm]
  let eSliceZ : (leftJoinExtensions (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C)).op ≅
      simplicialUndercategory (SSet.stdSimplex.δ (1 : Fin 2) ≫ fOp) :=
    O.mapIso (simplicialOvercategoryIsoShared _).symm ≪≫
      simplicialOvercategoryOpIso _ ≪≫
      simplicialUndercategoryChangeIso (SSet.stdSimplex.opIso.{v} ⦋0⦌).symm
        (O.map (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C)) hδ1_fOp.symm
  have hProjZ : eSliceZ.hom ≫ simplicialUndercategoryProjection (SSet.stdSimplex.δ (1 : Fin 2) ≫ fOp) =
      O.map (leftJoinExtensionsProjection (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C)) := by
    dsimp only [eSliceZ, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [Category.assoc, Category.assoc, simplicialUndercategoryChangeIso_projection,
      simplicialOvercategoryOpIso_projection_local, ← O.map_comp,
      (Iso.inv_comp_eq _).2 (simplicialOvercategoryIsoShared_projection _).symm]
  let eFibE : (pullback (leftJoinExtensionsProjection pE) (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).op ≅
      simplicialUndercategoryFiber fOp (SSet.const w) := by
    let pbIso := PreservesPullback.iso O (leftJoinExtensionsProjection pE)
      (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)
    exact ((IsPullback.of_hasPullback (O.map (leftJoinExtensionsProjection pE))
      (O.map (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C))).of_iso pbIso.symm eSliceE
      (SSet.stdSimplex.opIso ⦋0⦌) (Iso.refl _)
      (by rw [Iso.symm_hom, PreservesPullback.iso_inv_fst_assoc])
      (by rw [Iso.symm_hom, PreservesPullback.iso_inv_snd_assoc])
      (by rw [Iso.refl_hom, Category.comp_id]; exact hProjE.symm)
      (by rw [Iso.refl_hom, Category.comp_id]; exact opFunctor_map_const_vertex x)).isoPullback
  let eFibZ : (pullback (leftJoinExtensionsProjection (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C))
        (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).op ≅
      simplicialUndercategoryFiber (SSet.stdSimplex.δ (1 : Fin 2) ≫ fOp) (SSet.const w) := by
    let pbIso := PreservesPullback.iso O (leftJoinExtensionsProjection (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C))
      (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)
    exact ((IsPullback.of_hasPullback
      (O.map (leftJoinExtensionsProjection (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C)))
      (O.map (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C))).of_iso pbIso.symm eSliceZ
      (SSet.stdSimplex.opIso ⦋0⦌) (Iso.refl _)
      (by rw [Iso.symm_hom, PreservesPullback.iso_inv_fst_assoc])
      (by rw [Iso.symm_hom, PreservesPullback.iso_inv_snd_assoc])
      (by rw [Iso.refl_hom, Category.comp_id]; exact hProjZ.symm)
      (by rw [Iso.refl_hom, Category.comp_id]; exact opFunctor_map_const_vertex x)).isoPullback
  have hSqOp : O.map (coneFiberRestrictTo (SSet.stdSimplex.δ (0 : Fin 2)) hδ0 x) ≫ eFibZ.hom =
      eFibE.hom ≫ simplicialUndercategoryFiberRestrict fOp (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.const w) := by
    apply pullback.hom_ext
    · have h1 : eFibZ.hom ≫ pullback.fst (simplicialUndercategoryProjection _) _ =
          O.map (pullback.fst (leftJoinExtensionsProjection _) _) ≫ eSliceZ.hom :=
        IsPullback.isoPullback_hom_fst _
      have h2 : eFibE.hom ≫ pullback.fst (simplicialUndercategoryProjection _) _ =
          O.map (pullback.fst (leftJoinExtensionsProjection _) _) ≫ eSliceE.hom :=
        IsPullback.isoPullback_hom_fst _
      rw [Category.assoc, h1, ← Category.assoc, ← O.map_comp, coneFiberRestrictTo_fst, O.map_comp,
        Category.assoc, Category.assoc, simplicialUndercategoryFiberChange_fst,
        ← Category.assoc eFibE.hom, h2]
      simp only [Category.assoc]
      congr 1
      apply (simplicialUndercategoryHomEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ fOp) _).injective
      apply Subtype.ext
      dsimp only [eSliceZ, eSliceE, simplicialUndercategoryChangeIso, Iso.trans_hom,
        Functor.mapIso_hom, Iso.symm_hom]
      rw [← Category.assoc (O.map (leftJoinExtensionsRestrictTo _ _)),
        ← Category.assoc (O.map (leftJoinExtensionsRestrictTo _ _) ≫ _),
        simplicialUndercategoryHomEquiv_change, Category.comp_id, ← O.map_comp,
        simplicialOvercategoryOpIso_homEquiv]
      rw [simplicialUndercategoryHomEquiv_change, Category.comp_id,
        ← Category.assoc (O.map (simplicialOvercategoryIsoShared pE).inv),
        simplicialUndercategoryHomEquiv_change, Category.comp_id,
        simplicialOvercategoryOpIso_homEquiv,
        ← Category.assoc (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ _)),
        ← Functor.map_comp,
        show (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (O.obj (leftJoinExtensions pE))) ≫
            ((SSet.stdSimplex.opIso.{v} ⦋1⦌).inv ×ₘ 𝟙 (O.obj (leftJoinExtensions pE))) =
          (SSet.stdSimplex.δ (1 : Fin 2) ≫ (SSet.stdSimplex.opIso.{v} ⦋1⦌).inv) ×ₘ
            𝟙 (O.obj (leftJoinExtensions pE)) by
          apply Prod.ext
          · rfl
          · exact Category.id_comp _,
        hδ1_op,
        show ((SSet.stdSimplex.opIso.{v} ⦋0⦌).inv ≫ O.map (SSet.stdSimplex.δ (0 : Fin 2))) ×ₘ
            𝟙 (O.obj (leftJoinExtensions pE)) =
          ((SSet.stdSimplex.opIso.{v} ⦋0⦌).inv ×ₘ 𝟙 (O.obj (leftJoinExtensions pE))) ≫
            (O.map (SSet.stdSimplex.δ (0 : Fin 2)) ×ₘ 𝟙 (O.obj (leftJoinExtensions pE))) by
          apply Prod.ext
          · rfl
          · exact (Category.id_comp _).symm,
        Functor.map_comp, Category.assoc]
      congr 1
      have hLeft : (simplicialOvercategoryHomEquiv (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C)
          (leftJoinExtensions pE)
          (leftJoinExtensionsRestrictTo (SSet.stdSimplex.δ (0 : Fin 2)) hδ0 ≫
            (simplicialOvercategoryIsoShared _).inv)).val =
          simplicialJoinBifunctor.map (𝟙 (leftJoinExtensions pE) ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) ≫
            (simplicialOvercategoryHomEquiv pE (leftJoinExtensions pE)
              (simplicialOvercategoryIsoShared pE).inv).val := by
        have hs := simplicialOvercategoryIsoShared_homEquiv pE
          (𝟙 _ ≫ (simplicialOvercategoryIsoShared pE).inv)
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hs
        have hs' := simplicialOvercategoryIsoShared_homEquiv
          (SSet.stdSimplex.δ (0 : Fin 2) ≫ pE)
          (𝟙 _ ≫ leftJoinExtensionsRestrict (SSet.stdSimplex.δ (0 : Fin 2)) pE ≫
            (simplicialOvercategoryIsoShared _).inv)
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] at hs'
        let g := ((simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{v})).homEquiv
          (leftJoinExtensions pE) (Under.mk pE)).symm (𝟙 _)
        have hrg := congrArg (((simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{v})).homEquiv
          (leftJoinExtensions pE) (Under.mk (SSet.stdSimplex.δ (0 : Fin 2) ≫ pE))).symm)
          (leftJoinExtensionsRestrict_homEquiv (SSet.stdSimplex.δ (0 : Fin 2)) pE g)
        rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hrg
        have htr : ∀ {p₁ p₂ : (Δ[0] : SSet.{v}) ⟶ C} (hp : p₁ = p₂)
            (k : leftJoinExtensions pE ⟶ leftJoinExtensions p₁),
            (simplicialOvercategoryHomEquiv p₂ (leftJoinExtensions pE)
              (k ≫ eqToHom (congrArg leftJoinExtensions hp) ≫ (simplicialOvercategoryIsoShared p₂).inv)).val =
            (simplicialOvercategoryHomEquiv p₁ (leftJoinExtensions pE)
              (k ≫ (simplicialOvercategoryIsoShared p₁).inv)).val := by
          intro p₁ p₂ hp k; subst hp; simp
        rw [leftJoinExtensionsRestrictTo, Category.assoc, htr hδ0,
          ← Category.id_comp (leftJoinExtensionsRestrict _ _ ≫ (simplicialOvercategoryIsoShared _).inv),
          ← Category.id_comp (simplicialOvercategoryIsoShared pE).inv,
          ← hs, ← hs']
        exact congrArg Under.Hom.right hrg
      rw [hLeft, O.map_comp, ← Category.assoc,
        simplicialJoinOpIso_inv_naturality_id_right (X := leftJoinExtensions pE), Category.assoc]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let : (pullback (leftJoinExtensionsProjection pE) (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection pE) _
  let : (pullback (leftJoinExtensionsProjection (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C))
      (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection _) _
  let : (simplicialUndercategoryFiber fOp (SSet.const w)).KanComplex :=
    kanComplex_simplicialUndercategoryFiber fOp _
  let : (simplicialUndercategoryFiber (SSet.stdSimplex.δ (1 : Fin 2) ≫ fOp) (SSet.const w)).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ _
  have hStep1 : HasSimplicialHomotopyInverse
      (coneFiberRestrictTo (SSet.stdSimplex.δ (0 : Fin 2)) hδ0 x) ↔
      HasSimplicialHomotopyInverse
        (simplicialUndercategoryFiberRestrict fOp (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.const w)) := by
    rw [hasSimplicialHomotopyInverse_iff_geometric, hasSimplicialHomotopyInverse_iff_geometric,
      ← simplicialGeometricWeakEquivalences_opFunctor_map_iff,
      ← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ eFibZ.hom,
      hSqOp, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  -- Step 3: Bridge `undercategoryFiberRestrict ↔ nativePrecomposition ↔ representedEdge ↔ rightMappingSpacePostcompose`
  have hStep2 : HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberRestrict fOp (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.const w)) ↔
      IsIso (toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
          (SSet.opObjEquiv.symm w) (opEdge eOp))) := by
    rw [← isIso_nativePrecomposition_iff_undercategoryFiberRestrict w fOp,
      LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge w fOp]
    exact isEquivalenceEdge_representedEdge_iff_rightMappingSpacePostcompose eOp w
  -- Step 4: Transport `C.op.op ≅ C` via `SSet.opEquivalence.unitIso.app C`
  let φ : C.op.op ≅ C := (SSet.opEquivalence.unitIso.app C).symm
  have hφ_x : φ.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm w) = x := rfl
  have hφ_y : φ.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm y)) = y := rfl
  have hφ_z : φ.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm z)) = z := rfl
  have hφ_e : (opEdge eOp).map φ.hom = e := SSet.Edge.ext rfl
  have hNat := rightMappingSpacePostcompose_naturality_in_homotopyCategory φ.hom
    (SSet.opObjEquiv.symm w) (opEdge eOp)
  have hStep3 : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
        (SSet.opObjEquiv.symm w) (opEdge eOp))) ↔
      IsIso (toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose x e)) := by
    have hIsoMap : ∀ (a b : C.op.op _⦋0⦌),
        IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap φ.hom a b) := by
      intro a b
      let fwd := LeanFormalizations.Quasicategories.rightMappingSpaceMap φ.hom a b
      let bwd := LeanFormalizations.Quasicategories.rightMappingSpaceMap φ.inv
        (φ.hom.app (op ⦋0⦌) a) (φ.hom.app (op ⦋0⦌) b) ≫
        eqToHom (by
          have ha : φ.inv.app (op ⦋0⦌) (φ.hom.app (op ⦋0⦌) a) = a := by
            change (φ.hom ≫ φ.inv).app (op ⦋0⦌) a = a; rw [Iso.hom_inv_id]; rfl
          have hb : φ.inv.app (op ⦋0⦌) (φ.hom.app (op ⦋0⦌) b) = b := by
            change (φ.hom ≫ φ.inv).app (op ⦋0⦌) b = b; rw [Iso.hom_inv_id]; rfl
          rw [ha, hb])
      have hCompId : ∀ {S : SSet.{v}} (g : S ⟶ S) (hg : g = 𝟙 S) (u v : S _⦋0⦌)
          (hu : g.app (op ⦋0⦌) u = u) (hv : g.app (op ⦋0⦌) v = v),
          LeanFormalizations.Quasicategories.rightMappingSpaceMap g u v ≫
            eqToHom (by rw [hu, hv]) = 𝟙 _ := by
        intro S g hg u v hu hv; subst hg
        rw [eqToHom_refl, Category.comp_id, LeanFormalizations.Quasicategories.rightMappingSpaceMap_id]
      refine ⟨⟨bwd, ?_, ?_⟩⟩
      · have hcomp : fwd ≫ bwd =
            LeanFormalizations.Quasicategories.rightMappingSpaceMap (φ.hom ≫ φ.inv) a b ≫
              eqToHom (by
                have ha : (φ.hom ≫ φ.inv).app (op ⦋0⦌) a = a := by rw [Iso.hom_inv_id]; rfl
                have hb : (φ.hom ≫ φ.inv).app (op ⦋0⦌) b = b := by rw [Iso.hom_inv_id]; rfl
                rw [ha, hb]) := by
          dsimp only [fwd, bwd]
          rw [← Category.assoc, ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
        exact hcomp.trans (hCompId (φ.hom ≫ φ.inv) (Iso.hom_inv_id φ) a b
          (by rw [Iso.hom_inv_id]; rfl) (by rw [Iso.hom_inv_id]; rfl))
      · have ha' : φ.inv.app (op ⦋0⦌) (φ.hom.app (op ⦋0⦌) a) = a := by
          change (φ.hom ≫ φ.inv).app (op ⦋0⦌) a = a; rw [Iso.hom_inv_id]; rfl
        have hb' : φ.inv.app (op ⦋0⦌) (φ.hom.app (op ⦋0⦌) b) = b := by
          change (φ.hom ≫ φ.inv).app (op ⦋0⦌) b = b; rw [Iso.hom_inv_id]; rfl
        have hcomp : bwd ≫ fwd =
            LeanFormalizations.Quasicategories.rightMappingSpaceMap (φ.inv ≫ φ.hom)
              (φ.hom.app (op ⦋0⦌) a) (φ.hom.app (op ⦋0⦌) b) ≫
              eqToHom (by
                have ha : (φ.inv ≫ φ.hom).app (op ⦋0⦌) (φ.hom.app (op ⦋0⦌) a) = φ.hom.app (op ⦋0⦌) a := by
                  rw [Iso.inv_hom_id]; rfl
                have hb : (φ.inv ≫ φ.hom).app (op ⦋0⦌) (φ.hom.app (op ⦋0⦌) b) = φ.hom.app (op ⦋0⦌) b := by
                  rw [Iso.inv_hom_id]; rfl
                rw [ha, hb]) := by
          dsimp only [fwd, bwd]
          have htr : ∀ {a₁ a₂ b₁ b₂ : C.op.op _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂),
              (eqToHom (by rw [ha, hb]) : LeanFormalizations.Quasicategories.rightMappingSpace a₁ b₁ ⟶
                LeanFormalizations.Quasicategories.rightMappingSpace a₂ b₂) ≫
              LeanFormalizations.Quasicategories.rightMappingSpaceMap φ.hom a₂ b₂ =
              LeanFormalizations.Quasicategories.rightMappingSpaceMap φ.hom a₁ b₁ ≫
              eqToHom (by rw [ha, hb]) := by
            intro a₁ a₂ b₁ b₂ ha hb; subst ha hb; simp
          rw [Category.assoc, htr ha' hb', ← Category.assoc,
            ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
        exact hcomp.trans (hCompId (φ.inv ≫ φ.hom) (Iso.inv_hom_id φ) _ _
          (by rw [Iso.inv_hom_id]; rfl) (by rw [Iso.inv_hom_id]; rfl))
    have hMap1 : IsIso (toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap φ.hom
          (SSet.opObjEquiv.symm w) (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm y)))) :=
      @Functor.map_isIso _ _ _ _ _ _ _ _ (hIsoMap _ _)
    have hMap2 : IsIso (toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap φ.hom
          (SSet.opObjEquiv.symm w) (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm z)))) :=
      @Functor.map_isIso _ _ _ _ _ _ _ _ (hIsoMap _ _)
    have hNat' : toKanHomotopyCategory.map
          (LeanFormalizations.Quasicategories.rightMappingSpaceMap φ.hom
            (SSet.opObjEquiv.symm w) (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm y))) ≫
        toKanHomotopyCategory.map
          (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose x e) =
        toKanHomotopyCategory.map
          (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
            (SSet.opObjEquiv.symm w) (opEdge eOp)) ≫
        toKanHomotopyCategory.map
          (LeanFormalizations.Quasicategories.rightMappingSpaceMap φ.hom
            (SSet.opObjEquiv.symm w) (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm z))) := by
      have hNat1 : toKanHomotopyCategory.map
            (LeanFormalizations.Quasicategories.rightMappingSpaceMap φ.hom
              (SSet.opObjEquiv.symm w) (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm y))) ≫
          toKanHomotopyCategory.map
            (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
              (φ.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm w)) ((opEdge eOp).map φ.hom)) =
          toKanHomotopyCategory.map
            (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
              (SSet.opObjEquiv.symm w) (opEdge eOp)) ≫
          toKanHomotopyCategory.map
            (LeanFormalizations.Quasicategories.rightMappingSpaceMap φ.hom
              (SSet.opObjEquiv.symm w) (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm z))) := hNat
      rw [hφ_e] at hNat1
      exact hNat1
    constructor
    · intro h1
      have : IsIso (toKanHomotopyCategory.map
            (LeanFormalizations.Quasicategories.rightMappingSpaceMap φ.hom
              (SSet.opObjEquiv.symm w) (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm y))) ≫
          toKanHomotopyCategory.map
            (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose x e)) := by
        rw [hNat']; exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 hMap2
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hMap1 this
    · intro h2
      have : IsIso (toKanHomotopyCategory.map
            (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
              (SSet.opObjEquiv.symm w) (opEdge eOp)) ≫
          toKanHomotopyCategory.map
            (LeanFormalizations.Quasicategories.rightMappingSpaceMap φ.hom
              (SSet.opObjEquiv.symm w) (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm z)))) := by
        rw [← hNat']; exact @IsIso.comp_isIso _ _ _ _ _ _ _ hMap1 h2
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hMap2 this
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection _) _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x z).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection _) _
  exact hStep1.trans (hStep2.trans (hStep3.trans (isIso_toKanHomotopyCategory_map_iff_of_kan _)))

private theorem hasSimplicialHomotopyInverse_edgePostcompose_iff_rightMappingSpacePostcompose
    {C : SSet.{v}} [C.Quasicategory] {y z : C _⦋0⦌} (e : C.Edge y z) (x : C _⦋0⦌) :
    HasSimplicialHomotopyInverse (edgePostcompose x e) ↔
    HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose x e) := by
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection _) _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x z).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection _) _
  let : (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdge x e).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection _) _
  let Kcat := toKanHomotopyCategory.{v}
  have hIsoSrc : IsIso (Kcat.map (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToSource x e)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (LeanFormalizations.Quasicategories.rlp_rightMappingSpaceOverEdgeToSource x e))
  have hIsoSec : IsIso (Kcat.map (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeSection x e)) := by
    have h1 : Kcat.map (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeSection x e) ≫
        Kcat.map (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToSource x e) = 𝟙 _ := by
      rw [← Kcat.map_comp, LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeSection_comp, Kcat.map_id]
    have : IsIso (Kcat.map (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeSection x e) ≫
        Kcat.map (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToSource x e)) := by
      rw [h1]; infer_instance
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hIsoSrc this
  have hIsoComp : IsIso (Kcat.map (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeSection x e) ≫
      Kcat.map (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget x e)) ↔
      IsIso (Kcat.map (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget x e)) :=
    ⟨fun h ↦ @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hIsoSec h,
     fun h ↦ @IsIso.comp_isIso _ _ _ _ _ _ _ hIsoSec h⟩
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan (edgePostcompose x e),
    edgePostcompose, Kcat.map_comp, hIsoComp,
    LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo,
    isIso_toKanHomotopyCategory_map_iff_of_kan]
  exact hasSimplicialHomotopyInverse_coneFiberRestrictTo_δ0_iff_rightMappingSpacePostcompose e x

/-- Given a cone `c`, a limit cone `q` over the same diagram `p` in a quasicategory `C`,
and a cone morphism `e : c ⟶ q`, if both `c` and `q` satisfy the representable section
restriction criterion at `x : C _⦋0⦌`, then postcomposition on right mapping spaces by
the apex edge `coneComparisonApexEdge e` is a simplicial homotopy equivalence. -/
private theorem hasSimplicialHomotopyInverse_postcompose_coneComparisonApexEdge
    {K C : SSet.{v}} [C.Quasicategory] {p : K ⟶ C}
    {c q : simplicialLeftCone K ⟶ C}
    {hc : simplicialLeftConeDiagram.app K ≫ c = p}
    {hq : simplicialLeftConeDiagram.app K ≫ q = p}
    (e : (simplicialOvercategory p).Edge (coneVertex c hc) (coneVertex q hq))
    (x : C _⦋0⦌)
    (hcSec : HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K)
        (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) c))
    (hqSec : HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K)
        (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) q)) :
    HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose x (coneComparisonApexEdge e)) := by
  let fEdge := coneComparisonApexEdge e
  let eMap : (Δ[1] : SSet.{v}) ⟶ simplicialOvercategory p := SSet.yonedaEquiv.symm e.edge
  let H : simplicialJoin (Δ[1] : SSet.{v}) K ⟶ C :=
    (simplicialOvercategoryHomEquiv p Δ[1] eMap).val
  have hH_base : simplicialJoinInr (Δ[1] : SSet.{v}) K ≫ H = p :=
    (simplicialOvercategoryHomEquiv p Δ[1] eMap).property
  have hH_edge : simplicialJoinInl (Δ[1] : SSet.{v}) K ≫ H = SSet.yonedaEquiv.symm fEdge.edge := by
    have h1 := simplicialOvercategoryProjection_homEquiv p eMap
    change eMap ≫ simplicialOvercategoryProjection p = simplicialJoinInl Δ[1] K ≫ H at h1
    rw [← h1]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  have hH_1 : simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ H = c := by
    have hδ : SSet.stdSimplex.δ (1 : Fin 2) ≫ eMap = SSet.yonedaEquiv.symm (coneVertex c hc) :=
      e.δ_one_yonedaEquiv_symm
    have hnat := simplicialOvercategoryHomEquiv_naturality p (SSet.stdSimplex.δ (1 : Fin 2)) eMap
    rw [hδ] at hnat
    have hv := simplicialOvercategoryVertexEquiv_apply_val p (coneVertex c hc)
    rw [coneVertex, Equiv.apply_symm_apply] at hv
    exact hnat.symm.trans hv.symm
  have hH_0 : simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ H = q := by
    have hδ : SSet.stdSimplex.δ (0 : Fin 2) ≫ eMap = SSet.yonedaEquiv.symm (coneVertex q hq) :=
      e.δ_zero_yonedaEquiv_symm
    have hnat := simplicialOvercategoryHomEquiv_naturality p (SSet.stdSimplex.δ (0 : Fin 2)) eMap
    rw [hδ] at hnat
    have hv := simplicialOvercategoryVertexEquiv_apply_val p (coneVertex q hq)
    rw [coneVertex, Equiv.apply_symm_apply] at hv
    exact hnat.symm.trans hv.symm
  -- Helper: `coneFiberRestrictTo` of a left-anodyne map is a trivial Kan fibration (hence homotopy equiv)
  have hAnodyne : ∀ {A B : SSet.{v}} {dA : A ⟶ C} {dB : B ⟶ C} (k : A ⟶ B) (hk : k ≫ dB = dA),
      leftAnodyneExtensions k →
      HasSimplicialHomotopyInverse (coneFiberRestrictTo k hk x) := by
    intro A B dA dB k hk hLA
    have hrlp : (monomorphisms SSet.{v}).rlp (leftJoinExtensionsRestrictTo k hk) :=
      (monomorphisms SSet.{v}).rlp.comp_mem _ _
        (rlp_monomorphisms_leftJoinExtensionsRestrict_of_leftAnodyne k hLA dB)
        (rlp_of_isIso (monomorphisms SSet.{v}) _)
    have hpb : IsPullback
        (pullback.fst (leftJoinExtensionsProjection dB) (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C))
        (coneFiberRestrictTo k hk x) (leftJoinExtensionsRestrictTo k hk)
        (pullback.fst (leftJoinExtensionsProjection dA) (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) := by
      refine IsPullback.of_bot ?_ (coneFiberRestrictTo_fst k hk x).symm
        (IsPullback.of_hasPullback _ _)
      rw [coneFiberRestrictTo_snd, leftJoinExtensionsRestrictTo_projection]
      exact IsPullback.of_hasPullback _ _
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      ((monomorphisms SSet.{v}).rlp.of_isPullback hpb hrlp)
  -- Helper: composition of `coneFiberRestrictTo`
  have hComp : ∀ {A B D : SSet.{v}} {dA : A ⟶ C} {dB : B ⟶ C} {dD : D ⟶ C}
      (k : A ⟶ B) (l : B ⟶ D) (hk : k ≫ dB = dA) (hl : l ≫ dD = dB),
      coneFiberRestrictTo l hl x ≫ coneFiberRestrictTo k hk x =
        coneFiberRestrictTo (k ≫ l) (by rw [Category.assoc, hl, hk]) x := by
    intro A B D dA dB dD k l hk hl
    apply pullback.hom_ext
    · rw [Category.assoc, coneFiberRestrictTo_fst, ← Category.assoc, coneFiberRestrictTo_fst,
        coneFiberRestrictTo_fst, Category.assoc]
      congr 1
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      apply Under.UnderMorphism.ext
      have hrt : ∀ {S : SSet.{v}} {p₁ p₂ : S ⟶ C} (h : p₁ = p₂) (z : (leftJoinExtensions p₁).obj d),
          ((eqToHom (congrArg leftJoinExtensions h)).app d z).right = z.right := by
        intro S p₁ p₂ h z; subst h; rfl
      simp only [leftJoinExtensionsRestrictTo, NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [hrt hk, hrt (by rw [Category.assoc, hl, hk])]
      change simplicialJoinBifunctor.map (𝟙 _ ×ₘ k) ≫
          ((eqToHom (congrArg leftJoinExtensions hl)).app d
            ((leftJoinExtensionsRestrict l dD).app d s)).right =
        simplicialJoinBifunctor.map (𝟙 _ ×ₘ (k ≫ l)) ≫ s.right
      rw [hrt hl]
      change simplicialJoinBifunctor.map (𝟙 _ ×ₘ k) ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ l) ≫ s.right = _
      rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hCongr : ∀ {A B : SSet.{v}} {dA : A ⟶ C} {dB : B ⟶ C}
      {k₁ k₂ : A ⟶ B} (hk : k₁ = k₂) (h₁ : k₁ ≫ dB = dA) (h₂ : k₂ ≫ dB = dA),
      coneFiberRestrictTo k₁ h₁ x = coneFiberRestrictTo k₂ h₂ x := by
    intro A B dA dB k₁ k₂ hk h₁ h₂; subst hk; rfl
  -- Work in `K = toKanHomotopyCategory` for clean 2-out-of-3
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let Kcat := toKanHomotopyCategory.{v}
  have hIsoOfHI : ∀ {A B : SSet.{v}} {dA : A ⟶ C} {dB : B ⟶ C} (k : A ⟶ B) (hk : k ≫ dB = dA),
      HasSimplicialHomotopyInverse (coneFiberRestrictTo k hk x) →
      IsIso (Kcat.map (coneFiberRestrictTo k hk x)) := by
    intro A B dA dB k hk hHI
    let : (pullback (leftJoinExtensionsProjection dB) (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection dB) _
    let : (pullback (leftJoinExtensionsProjection dA) (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection dA) _
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hHI
  -- Step 1: `coneFiberRestrictTo` along `c ⟶ p` and `q ⟶ p` are isos in `Kcat`
  have hcCone : HasSimplicialHomotopyInverse
      (coneFiberRestrictTo (simplicialLeftConeDiagram.app K) hc x) := by
    have h := (hasSimplicialHomotopyInverse_coneFiberRestrictTo_iff_sectionSpace c x).2 hcSec
    let e := eqToIso (congrArg (fun d ↦ pullback (leftJoinExtensionsProjection d)
      (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) hc)
    have hsq : coneFiberRestrictTo (simplicialLeftConeDiagram.app K)
          (rfl : simplicialLeftConeDiagram.app K ≫ c = simplicialLeftConeDiagram.app K ≫ c) x ≫ e.hom =
        𝟙 _ ≫ coneFiberRestrictTo (simplicialLeftConeDiagram.app K) hc x := by
      dsimp only [e]; generalize hc = hc'; cases hc'; simp
    let : (pullback (leftJoinExtensionsProjection c) (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection c) _
    let : (pullback (leftJoinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection p) _
    let : (pullback (leftJoinExtensionsProjection (simplicialLeftConeDiagram.app K ≫ c))
        (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection _) _
    exact hasSimplicialHomotopyInverse_of_iso_square _ _ (𝟙 _) e.hom hsq h
  have hqCone : HasSimplicialHomotopyInverse
      (coneFiberRestrictTo (simplicialLeftConeDiagram.app K) hq x) := by
    have h := (hasSimplicialHomotopyInverse_coneFiberRestrictTo_iff_sectionSpace q x).2 hqSec
    let e := eqToIso (congrArg (fun d ↦ pullback (leftJoinExtensionsProjection d)
      (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) hq)
    have hsq : coneFiberRestrictTo (simplicialLeftConeDiagram.app K)
          (rfl : simplicialLeftConeDiagram.app K ≫ q = simplicialLeftConeDiagram.app K ≫ q) x ≫ e.hom =
        𝟙 _ ≫ coneFiberRestrictTo (simplicialLeftConeDiagram.app K) hq x := by
      dsimp only [e]; generalize hq = hq'; cases hq'; simp
    let : (pullback (leftJoinExtensionsProjection q) (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection q) _
    let : (pullback (leftJoinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection p) _
    let : (pullback (leftJoinExtensionsProjection (simplicialLeftConeDiagram.app K ≫ q))
        (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection _) _
    exact hasSimplicialHomotopyInverse_of_iso_square _ _ (𝟙 _) e.hom hsq h
  -- Step 2: 2-out-of-3 in `Kcat`
  have hIso_rc : IsIso (Kcat.map (coneFiberRestrictTo (simplicialLeftConeDiagram.app K) hc x)) :=
    hIsoOfHI _ hc hcCone
  have hIso_rq : IsIso (Kcat.map (coneFiberRestrictTo (simplicialLeftConeDiagram.app K) hq x)) :=
    hIsoOfHI _ hq hqCone
  have hc_apex : simplicialJoinInl (Δ[0] : SSet.{v}) K ≫ c = SSet.const (coneApex c) := by
    rw [← SSet.yonedaEquiv_symm_zero]; exact (SSet.yonedaEquiv.symm_apply_apply _).symm
  have hq_apex : simplicialJoinInl (Δ[0] : SSet.{v}) K ≫ q = SSet.const (coneApex q) := by
    rw [← SSet.yonedaEquiv_symm_zero]; exact (SSet.yonedaEquiv.symm_apply_apply _).symm
  have hδ1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm fEdge.edge =
      SSet.const (coneApex c) :=
    fEdge.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  have hδ0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm fEdge.edge =
      SSet.const (coneApex q) :=
    fEdge.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  have hIso_jc : IsIso (Kcat.map (coneFiberRestrictTo (simplicialJoinInl (Δ[0] : SSet.{v}) K) hc_apex x)) :=
    hIsoOfHI _ hc_apex (hAnodyne _ hc_apex (leftAnodyneExtensions_simplicialJoinInl_point K))
  have hIso_jq : IsIso (Kcat.map (coneFiberRestrictTo (simplicialJoinInl (Δ[0] : SSet.{v}) K) hq_apex x)) :=
    hIsoOfHI _ hq_apex (hAnodyne _ hq_apex (leftAnodyneExtensions_simplicialJoinInl_point K))
  have hIso_jE : IsIso (Kcat.map (coneFiberRestrictTo (simplicialJoinInl (Δ[1] : SSet.{v}) K) hH_edge x)) :=
    hIsoOfHI _ hH_edge (hAnodyne _ hH_edge (leftAnodyneExtensions_simplicialJoinInl_interval K))
  have hIso_d1 : IsIso (Kcat.map (coneFiberRestrictTo (SSet.stdSimplex.δ (1 : Fin 2)) hδ1 x)) :=
    hIsoOfHI _ hδ1 (hAnodyne _ hδ1 leftAnodyneExtensions_stdSimplex_δ1)
  -- `r_1 ≫ j_c = j_E ≫ d_1` → `r_1` is iso
  have hIso_r1 : IsIso (Kcat.map (coneFiberRestrictTo
      (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K)) hH_1 x)) := by
    have hsq : coneFiberRestrictTo (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K)) hH_1 x ≫
        coneFiberRestrictTo (simplicialJoinInl (Δ[0] : SSet.{v}) K) hc_apex x =
        coneFiberRestrictTo (simplicialJoinInl (Δ[1] : SSet.{v}) K) hH_edge x ≫
        coneFiberRestrictTo (SSet.stdSimplex.δ (1 : Fin 2)) hδ1 x := by
      rw [hComp, hComp]
      exact hCongr (simplicialJoinInl_naturality (SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 K)) _ _
    have hK := congrArg Kcat.map hsq
    rw [Kcat.map_comp, Kcat.map_comp] at hK
    have := hIso_jc; have := hIso_jE; have := hIso_d1
    have hcomp : IsIso (Kcat.map (coneFiberRestrictTo
        (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K)) hH_1 x) ≫
        Kcat.map (coneFiberRestrictTo (simplicialJoinInl (Δ[0] : SSet.{v}) K) hc_apex x)) := by
      rw [hK]; infer_instance
    exact IsIso.of_isIso_comp_right
      (Kcat.map (coneFiberRestrictTo (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K)) hH_1 x))
      (Kcat.map (coneFiberRestrictTo (simplicialJoinInl (Δ[0] : SSet.{v}) K) hc_apex x))
  -- `r_1 ≫ r_c = r_0 ≫ r_q` → `r_0` is iso
  have hIso_r0 : IsIso (Kcat.map (coneFiberRestrictTo
      (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K)) hH_0 x)) := by
    have hsq : coneFiberRestrictTo (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K)) hH_1 x ≫
        coneFiberRestrictTo (simplicialLeftConeDiagram.app K) hc x =
        coneFiberRestrictTo (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K)) hH_0 x ≫
        coneFiberRestrictTo (simplicialLeftConeDiagram.app K) hq x := by
      rw [hComp, hComp]
      have h1 : simplicialLeftConeDiagram.app K ≫
          simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) =
          simplicialJoinInr (Δ[1] : SSet.{v}) K := by
        change simplicialJoinInr (Δ[0] : SSet.{v}) K ≫ _ = _
        simpa only [Category.id_comp] using simplicialJoinInr_naturality (SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 K)
      have h0 : simplicialLeftConeDiagram.app K ≫
          simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) =
          simplicialJoinInr (Δ[1] : SSet.{v}) K := by
        change simplicialJoinInr (Δ[0] : SSet.{v}) K ≫ _ = _
        simpa only [Category.id_comp] using simplicialJoinInr_naturality (SSet.stdSimplex.δ (0 : Fin 2)) (𝟙 K)
      exact hCongr (h1.trans h0.symm) _ _
    have hK := congrArg Kcat.map hsq
    rw [Kcat.map_comp, Kcat.map_comp] at hK
    have := hIso_r1; have := hIso_rc; have := hIso_rq
    have hcomp : IsIso (Kcat.map (coneFiberRestrictTo
        (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K)) hH_0 x) ≫
        Kcat.map (coneFiberRestrictTo (simplicialLeftConeDiagram.app K) hq x)) := by
      rw [← hK]; infer_instance
    exact IsIso.of_isIso_comp_right
      (Kcat.map (coneFiberRestrictTo (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K)) hH_0 x))
      (Kcat.map (coneFiberRestrictTo (simplicialLeftConeDiagram.app K) hq x))
  -- `r_0 ≫ j_q = j_E ≫ d_0` → `d_0` is iso
  have hIso_d0 : IsIso (Kcat.map (coneFiberRestrictTo (SSet.stdSimplex.δ (0 : Fin 2)) hδ0 x)) := by
    have hsq : coneFiberRestrictTo (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K)) hH_0 x ≫
        coneFiberRestrictTo (simplicialJoinInl (Δ[0] : SSet.{v}) K) hq_apex x =
        coneFiberRestrictTo (simplicialJoinInl (Δ[1] : SSet.{v}) K) hH_edge x ≫
        coneFiberRestrictTo (SSet.stdSimplex.δ (0 : Fin 2)) hδ0 x := by
      rw [hComp, hComp]
      exact hCongr (simplicialJoinInl_naturality (SSet.stdSimplex.δ (0 : Fin 2)) (𝟙 K)) _ _
    have hK := congrArg Kcat.map hsq
    rw [Kcat.map_comp, Kcat.map_comp] at hK
    have := hIso_r0; have := hIso_jq; have := hIso_jE
    have hcomp : IsIso (Kcat.map (coneFiberRestrictTo (simplicialJoinInl (Δ[1] : SSet.{v}) K) hH_edge x) ≫
        Kcat.map (coneFiberRestrictTo (SSet.stdSimplex.δ (0 : Fin 2)) hδ0 x)) := by
      rw [← hK]; infer_instance
    exact IsIso.of_isIso_comp_left (Kcat.map (coneFiberRestrictTo (simplicialJoinInl (Δ[1] : SSet.{v}) K) hH_edge x)) _
  -- Step 3: `coneFiberRestrictTo (δ 0)` is a homotopy equivalence, hence `rightMappingSpacePostcompose x fEdge` is
  let : (pullback (leftJoinExtensionsProjection (SSet.yonedaEquiv.symm fEdge.edge))
      (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection _) _
  let : (pullback (leftJoinExtensionsProjection (SSet.const (coneApex q) : (Δ[0] : SSet.{v}) ⟶ C))
      (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection _) _
  exact (hasSimplicialHomotopyInverse_coneFiberRestrictTo_δ0_iff_rightMappingSpacePostcompose fEdge x).1
    ((isIso_toKanHomotopyCategory_map_iff_of_kan _).1 hIso_d0)

/-! #### From `rightMappingSpacePostcompose` in `Cat̂_∞` to `equivalenceCoreMap ((ihom C↑).map m)` -/

private theorem hasSimplicialHomotopyInverse_catInfinityPostcompose_iff_equivalenceCoreMap
    (C : SmallQuasicategory.{u + 1}) {x y : largeCatInfinity.{u} _⦋0⦌}
    (fEdge : largeCatInfinity.{u}.Edge x y) :
    let A := catInfinity.vertexEquiv.{u + 1} x
    let L := catInfinity.vertexEquiv.{u + 1} y
    let m : A.1 ⟶ L.1 := (catInfinity.homPointEquiv A L).symm (coherentNerveEdgePoint fEdge)
    letI : A.1.Quasicategory := A.2
    letI : L.1.Quasicategory := L.2
    HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
        (catInfinity.vertexEquiv.{u + 1}.symm C) fEdge) ↔
    HasSimplicialHomotopyInverse
      (equivalenceCoreMap ((ihom C.1).map m)) := by
  let A := catInfinity.vertexEquiv.{u + 1} x
  let L := catInfinity.vertexEquiv.{u + 1} y
  let m : A.1 ⟶ L.1 := (catInfinity.homPointEquiv A L).symm (coherentNerveEdgePoint fEdge)
  let c_vtx := catInfinity.vertexEquiv.{u + 1}.symm C
  let Q := toSimplicialGeometricHomotopyCategory.{u + 2}
  let Kcat := toKanHomotopyCategory.{u + 2}
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let : A.1.Quasicategory := A.2
  let : L.1.Quasicategory := L.2
  let : (coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} c_vtx ⟶[SSet.{u + 2}]
      coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} x).KanComplex :=
    catInfinity.kanComplex_hom _ _
  let : (coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} c_vtx ⟶[SSet.{u + 2}]
      coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} y).KanComplex :=
    catInfinity.kanComplex_hom _ _
  have : IsIso (coherentNerveRightMappingToHom (C := catInfinitySimplicial.{u + 1}) c_vtx x) :=
    isIso_coherentNerveRightMappingToHom c_vtx x
  have : IsIso (coherentNerveRightMappingToHom (C := catInfinitySimplicial.{u + 1}) c_vtx y) :=
    isIso_coherentNerveRightMappingToHom c_vtx y
  have hnat := coherentNerveRightMappingToHom_postcompose (C := catInfinitySimplicial.{u + 1}) c_vtx fEdge
  have hPt : coherentNerveEdgePoint (C := catInfinitySimplicial.{u + 1}) fEdge =
      catInfinity.homPointEquiv A L m :=
    (Equiv.apply_symm_apply (catInfinity.homPointEquiv A L) _).symm
  have hC : coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} c_vtx = C :=
    Equiv.apply_symm_apply _ _
  let eA : (C ⟶[SSet.{u + 2}] A) ≅ U.obj (equivalenceCore ((ihom C.1).obj A.1) : SSet.{u + 1}) :=
    catInfinity.homIsoULiftEquivalenceCore C A
  let eL : (C ⟶[SSet.{u + 2}] L) ≅ U.obj (equivalenceCore ((ihom C.1).obj L.1) : SSet.{u + 1}) :=
    catInfinity.homIsoULiftEquivalenceCore C L
  have hComm : enrichedHomPostcompose (C := catInfinitySimplicial.{u + 1}) C
        (catInfinity.homPointEquiv A L m) ≫ eL.hom =
      eA.hom ≫ U.map (equivalenceCoreMap ((ihom C.1).map m)) := by
    have : IsIso (simplicialULiftExpComparison.{u + 1, u + 2} C.1 L.1) :=
      isIso_simplicialULiftExpComparison.{u + 1, u + 2} C.1 L.1
    have : ∀ d, Mono ((U.map (equivalenceCore ((ihom C.1).obj L.1)).ι).app d) := fun d ↦ by
      rw [mono_iff_injective]; intro ⟨a⟩ ⟨b⟩ hab
      exact congrArg ULift.up (Subtype.ext (congrArg ULift.down hab))
    have : Mono (U.map (equivalenceCore ((ihom C.1).obj L.1)).ι) :=
      NatTrans.mono_of_mono_app _
    apply (cancel_mono (U.map (equivalenceCore ((ihom C.1).obj L.1)).ι ≫
      simplicialULiftExpComparison.{u + 1, u + 2} C.1 L.1)).1
    rw [Category.assoc, catInfinity.homIsoULiftEquivalenceCore_hom_comp]
    rw [Category.assoc, ← Category.assoc (U.map _), ← U.map_comp, equivalenceCoreMap_ι,
      U.map_comp, Category.assoc]
    have hPostIncl : enrichedHomPostcompose (C := catInfinitySimplicial.{u + 1}) C
        (catInfinity.homPointEquiv A L m) ≫ catInfinity.homInclusion C L =
        catInfinity.homInclusion C A ≫ (ihom (U.obj C.1)).map (U.map m) := by
      rw [enrichedHomPostcompose_formula, Category.assoc, Category.assoc,
        catInfinity.eComp_homInclusion]
      have hpair : (ρ_ (C ⟶[SSet.{u + 2}] A)).inv ≫
          ((C ⟶[SSet.{u + 2}] A) ◁ catInfinity.homPointEquiv A L m) ≫
          (catInfinity.homInclusion C A ⊗ₘ catInfinity.homInclusion A L) =
          (ρ_ (C ⟶[SSet.{u + 2}] A)).inv ≫
          (catInfinity.homInclusion C A ⊗ₘ curry' (U.map m)) := by
        rw [whiskerLeft_comp_tensorHom, catInfinity.homPointEquiv_homInclusion]
      rw [← Category.assoc ((C ⟶[SSet.{u + 2}] A) ◁ _),
        ← Category.assoc (ρ_ _).inv, hpair]
      apply MonoidalClosed.uncurry_injective
      rw [uncurry_natural_left, uncurry_natural_left, MonoidalClosed.comp, uncurry_curry]
      simp only [uncurry_eq]
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      dsimp only [compTranspose, catInfinity.lift]
      have h1 : (U.obj C.1 ◁ (ρ_ (C ⟶[SSet.{u + 2}] A)).inv) ≫
          (U.obj C.1 ◁ (catInfinity.homInclusion C A ⊗ₘ curry' (U.map m))) ≫
          (α_ (U.obj C.1) ((ihom (U.obj C.1)).obj (U.obj A.1))
            ((ihom (U.obj A.1)).obj (U.obj L.1))).inv =
          (ρ_ (U.obj C.1 ⊗ (C ⟶[SSet.{u + 2}] A))).inv ≫
          ((U.obj C.1 ◁ catInfinity.homInclusion C A) ⊗ₘ curry' (U.map m)) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro ⟨c, a⟩; rfl
      rw [reassoc_of% h1, ← Category.assoc _ (_ ▷ _), tensorHom_comp_whiskerRight]
      have h2 : ((U.obj C.1 ◁ catInfinity.homInclusion C A) ≫ (ihom.ev (U.obj C.1)).app (U.obj A.1)) ⊗ₘ
          curry' (U.map m) =
          (((U.obj C.1 ◁ catInfinity.homInclusion C A) ≫ (ihom.ev (U.obj C.1)).app (U.obj A.1)) ▷
            (𝟙_ SSet.{u + 2})) ≫ (U.obj A.1 ◁ curry' (U.map m)) :=
        tensorHom_def' _ _
      rw [h2, Category.assoc, ← Category.assoc (ρ_ _).inv, ← rightUnitor_inv_naturality,
        Category.assoc, Category.assoc]
      congr 1
    rw [hPostIncl, ← catInfinity.homIsoULiftEquivalenceCore_hom_comp C A, Category.assoc, Category.assoc]
    congr 2
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_natural_right, uncurry_natural_left, simplicialULiftExpComparison,
      simplicialULiftExpComparison, uncurry_curry, uncurry_curry,
      Functor.LaxMonoidal.μ_natural_right_assoc, Category.assoc, ← U.map_comp, ← U.map_comp]
    have hnatEv : (ihom.ev C.1).app A.1 ≫ m =
        (C.1 ◁ (ihom C.1).map m) ≫ (ihom.ev C.1).app L.1 :=
      ((ihom.ev C.1).naturality m).symm
    rw [hnatEv]
  let : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
  let : (LeanFormalizations.Quasicategories.rightMappingSpace c_vtx x).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection _) _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace c_vtx y).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection _) _
  let : (equivalenceCore ((ihom C.1).obj A.1) : SSet.{u + 1}).KanComplex :=
    kanComplex_equivalenceCore _
  let : (equivalenceCore ((ihom C.1).obj L.1) : SSet.{u + 1}).KanComplex :=
    kanComplex_equivalenceCore _
  let : (U.obj (equivalenceCore ((ihom C.1).obj A.1) : SSet.{u + 1})).KanComplex :=
    (kanComplex_ulift_iff _).2 inferInstance
  let : (U.obj (equivalenceCore ((ihom C.1).obj L.1) : SSet.{u + 1})).KanComplex :=
    (kanComplex_ulift_iff _).2 inferInstance
  have hQ_iff_HI : ∀ {S T : SSet.{u + 2}} [S.KanComplex] [T.KanComplex] (f : S ⟶ T),
      IsIso (Q.map f) ↔ HasSimplicialHomotopyInverse f := by
    intro S T _ _ f
    constructor
    · intro hQ
      let Lfun := Localization.lift Kcat (Localization.inverts Kcat simplicialGeometricWeakEquivalences) Q
      let η : Q ⋙ Lfun ≅ Kcat :=
        Localization.fac Kcat (Localization.inverts Kcat simplicialGeometricWeakEquivalences) Q
      have hnat' := η.hom.naturality f
      have : IsIso ((Q ⋙ Lfun).map f) := Functor.map_isIso Lfun _
      have : IsIso (η.hom.app _ ≫ Kcat.map f) := by rw [← hnat']; infer_instance
      exact (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
        (IsIso.of_isIso_comp_left (η.hom.app _) _)
    · intro hHI
      exact Localization.inverts Q simplicialGeometricWeakEquivalences _
        (simplicialGeometricWeakEquivalences_of_homotopyInverse hHI)
  have hIff1 : IsIso (Q.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose c_vtx fEdge)) ↔
      IsIso (Q.map (enrichedHomPostcompose
        (coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} c_vtx)
        (coherentNerveEdgePoint fEdge))) := by
    constructor
    · intro h1
      have : IsIso (coherentNerveRightMappingToHom c_vtx x ≫
          Q.map (enrichedHomPostcompose (coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} c_vtx)
            (coherentNerveEdgePoint fEdge))) := by rw [← hnat]; infer_instance
      exact IsIso.of_isIso_comp_left (coherentNerveRightMappingToHom c_vtx x) _
    · intro h2
      have : IsIso (Q.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose c_vtx fEdge) ≫
          coherentNerveRightMappingToHom c_vtx y) := by rw [hnat]; infer_instance
      exact IsIso.of_isIso_comp_right _ (coherentNerveRightMappingToHom c_vtx y)
  have hIff2 : IsIso (Q.map (enrichedHomPostcompose
        (coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} c_vtx)
        (coherentNerveEdgePoint fEdge))) ↔
      IsIso (Q.map (enrichedHomPostcompose (C := catInfinitySimplicial.{u + 1}) C
        (catInfinity.homPointEquiv A L m))) := by
    rw [← hPt]
    have hGen : ∀ (C' : catInfinitySimplicial.{u + 1}) (h : C' = C),
        IsIso (Q.map (enrichedHomPostcompose (C := catInfinitySimplicial.{u + 1}) C'
          (coherentNerveEdgePoint fEdge))) ↔
        IsIso (Q.map (enrichedHomPostcompose (C := catInfinitySimplicial.{u + 1}) C
          (coherentNerveEdgePoint fEdge))) := by
      intro C' h; subst h; rfl
    exact hGen _ hC
  have hIff3 : IsIso (Q.map (enrichedHomPostcompose (C := catInfinitySimplicial.{u + 1}) C
        (catInfinity.homPointEquiv A L m))) ↔
      IsIso (Q.map (U.map (equivalenceCoreMap ((ihom C.1).map m)))) := by
    have hsq := congrArg Q.map hComm
    rw [Q.map_comp, Q.map_comp] at hsq
    constructor
    · intro h1
      have : IsIso (Q.map eA.hom ≫ Q.map (U.map (equivalenceCoreMap ((ihom C.1).map m)))) := by
        rw [← hsq]; infer_instance
      exact IsIso.of_isIso_comp_left (Q.map eA.hom) _
    · intro h2
      have : IsIso (Q.map (enrichedHomPostcompose (C := catInfinitySimplicial.{u + 1}) C
            (catInfinity.homPointEquiv A L m)) ≫ Q.map eL.hom) := by
        rw [hsq]; infer_instance
      exact IsIso.of_isIso_comp_right _ (Q.map eL.hom)
  have hIff4 : HasSimplicialHomotopyInverse (U.map (equivalenceCoreMap ((ihom C.1).map m))) ↔
      HasSimplicialHomotopyInverse (equivalenceCoreMap ((ihom C.1).map m)) := by
    constructor
    · exact hasSimplicialHomotopyInverse_of_ulift
    · intro ⟨t, ⟨h1⟩, ⟨h2⟩⟩
      let liftH : ∀ {S T : SSet.{u + 1}} {f g : S ⟶ T}, SSet.Homotopy f g →
          SSet.Homotopy (U.map f) (U.map g) := fun {S T f g} H ↦ by
        let eProd : U.obj S ⊗ (Δ[1] : SSet.{u + 2}) ⟶ U.obj (S ⊗ (Δ[1] : SSet.{u + 1})) :=
          { app := fun _ ↦ TypeCat.ofHom fun p ↦ ULift.up (p.1.down, ULift.up p.2.down)
            naturality := by intros; rfl }
        refine { h := eProd ≫ U.map H.h, h₀ := ?_, h₁ := ?_, rel := ?_ }
        · ext d ⟨a⟩
          exact congrArg ULift.up (ConcreteCategory.congr_hom (congr_app H.h₀ d) a)
        · ext d ⟨a⟩
          exact congrArg ULift.up (ConcreteCategory.congr_hom (congr_app H.h₁ d) a)
        · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨x, _⟩
          exact x.property.elim
      refine ⟨U.map t, ⟨?_⟩, ⟨?_⟩⟩
      · rw [← U.map_comp, ← U.map_id]; exact liftH h1
      · rw [← U.map_comp, ← U.map_id]; exact liftH h2
  exact (hQ_iff_HI _).symm.trans (hIff1.trans (hIff2.trans (hIff3.trans ((hQ_iff_HI _).trans hIff4))))

private def ihomPointIso (X : SSet.{v}) : (ihom (Δ[0] : SSet.{v})).obj X ≅ X where
  hom := lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (ihom.ev (Δ[0] : SSet.{v})).app X
  inv := MonoidalClosed.curry (snd (Δ[0] : SSet.{v}) X)
  hom_inv_id := by
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
    have hpt : ((Δ[0] : SSet.{v}) ◁
          (lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (ihom.ev (Δ[0] : SSet.{v})).app X)) ≫
        snd (Δ[0] : SSet.{v}) X =
        snd (Δ[0] : SSet.{v}) _ ≫
          lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (ihom.ev (Δ[0] : SSet.{v})).app X :=
      CartesianMonoidalCategory.whiskerLeft_snd _ _
    rw [hpt, ← Category.assoc, ← Category.id_comp ((ihom.ev (Δ[0] : SSet.{v})).app X)]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  inv_hom_id := by
    rw [← Category.assoc]
    have h : MonoidalClosed.curry (snd (Δ[0] : SSet.{v}) X) ≫
        lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
        lift (SSet.stdSimplex.isTerminalObj₀.from X) (𝟙 X) ≫
          ((Δ[0] : SSet.{v}) ◁ MonoidalClosed.curry (snd (Δ[0] : SSet.{v}) X)) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [h, Category.assoc, ← uncurry_eq, uncurry_curry]
    simp

private theorem ihomPointIso_naturality {X Y : SSet.{v}} (f : X ⟶ Y) :
    (ihom (Δ[0] : SSet.{v})).map f ≫ (ihomPointIso Y).hom = (ihomPointIso X).hom ≫ f := by
  dsimp only [ihomPointIso]
  rw [← Category.assoc]
  have h : (ihom (Δ[0] : SSet.{v})).map f ≫ lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
      lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
        ((Δ[0] : SSet.{v}) ◁ (ihom (Δ[0] : SSet.{v})).map f) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  rw [h, Category.assoc]
  change lift _ _ ≫ ((ihom (Δ[0] : SSet.{v}) ⋙ tensorLeft (Δ[0] : SSet.{v})).map f ≫
    (ihom.ev (Δ[0] : SSet.{v})).app Y) = _
  rw [(ihom.ev (Δ[0] : SSet.{v})).naturality f, Category.assoc]; rfl

private def preIsoOfIso {A B : SSet.{v}} (e : A ≅ B) (X : SSet.{v}) :
    (ihom A).obj X ≅ (ihom B).obj X where
  hom := (MonoidalClosed.pre e.inv).app X
  inv := (MonoidalClosed.pre e.hom).app X
  hom_inv_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id, MonoidalClosed.pre_id]; rfl
  inv_hom_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id, MonoidalClosed.pre_id]; rfl

/-- **Corrected HTT Remark 6.3.4.10 (Small-limit preservation of `θ_X`).**
For every ∞-topos `X`, the functor `θ_X : RTop ⟶ Cat̂_∞` preserves all small limits. -/
theorem preservesSmallLimits_theta {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    letI : X.Quasicategory := hX.quasicategory
    PreservesSmallLimitsOfSize.{u, u + 2} (theta X) := by
  let : X.Quasicategory := hX.quasicategory
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := ProperGeometricMorphisms.quasicategory_rTop
  let : largeCatInfinity.{u}.Quasicategory := inferInstance
  intro K _ q hq
  let c : simplicialLeftCone K ⟶ largeCatInfinity.{u} := q ≫ theta X
  let p : K ⟶ largeCatInfinity.{u} := simplicialLeftConeDiagram.app K ≫ c
  have hc : simplicialLeftConeDiagram.app K ≫ c = p := rfl
  obtain ⟨q_lim, hq_lim_diag, hq_lim⟩ := largeCatInfinity_hasSmallLimits p
  obtain ⟨e⟩ := exists_coneComparisonEdge c q_lim hc hq_lim_diag hq_lim
  apply isLimitDiagram_of_isIso_coneComparison hq_lim e
  let fEdge := coneComparisonApexEdge e
  let A := catInfinity.vertexEquiv.{u + 1} (coneApex c)
  let L := catInfinity.vertexEquiv.{u + 1} (coneApex q_lim)
  let m : A.1 ⟶ L.1 := (catInfinity.homPointEquiv A L).symm (coherentNerveEdgePoint fEdge)
  let : A.1.Quasicategory := A.2
  let : L.1.Quasicategory := L.2
  -- For any small quasicategory `C`, get `HasSimplicialHomotopyInverse (equivalenceCoreMap ((ihom C↑).map m))`
  have hCore : ∀ (C : SSet.{u}) [C.Quasicategory],
      HasSimplicialHomotopyInverse
        (equivalenceCoreMap ((ihom (smallCatObj C).1).map m)) := by
    intro C _
    have hcSec := hasSimplicialHomotopyInverse_sectionRestriction_theta_of_isLimitDiagram hX C q hq
    have hqSec := (isLimitDiagram_iff_representableSectionRestriction q_lim).1 hq_lim
      (catInfinity.vertexEquiv.{u + 1}.symm (smallCatObj C))
    have hPost := hasSimplicialHomotopyInverse_postcompose_coneComparisonApexEdge e
      (catInfinity.vertexEquiv.{u + 1}.symm (smallCatObj C)) hcSec hqSec
    exact (hasSimplicialHomotopyInverse_catInfinityPostcompose_iff_equivalenceCoreMap
      (smallCatObj C) fEdge).1 hPost
  -- Instantiate at `C = Δ[0]` and `C = Δ[1]`
  have h0 : HasSimplicialHomotopyInverse (equivalenceCoreMap m) := by
    have hPt := hCore (Δ[0] : SSet.{u})
    let e0 : (smallCatObj (Δ[0] : SSet.{u})).1 ≅ (Δ[0] : SSet.{u + 1}) := uliftStdIso.{u, u + 1} ⦋0⦌
    let eA0 : (equivalenceCore ((ihom (smallCatObj (Δ[0] : SSet.{u})).1).obj A.1) : SSet.{u + 1}) ≅
        (equivalenceCore A.1 : SSet.{u + 1}) :=
      equivalenceCoreFunctor.mapIso (preIsoOfIso e0 A.1 ≪≫ ihomPointIso A.1)
    let eL0 : (equivalenceCore ((ihom (smallCatObj (Δ[0] : SSet.{u})).1).obj L.1) : SSet.{u + 1}) ≅
        (equivalenceCore L.1 : SSet.{u + 1}) :=
      equivalenceCoreFunctor.mapIso (preIsoOfIso e0 L.1 ≪≫ ihomPointIso L.1)
    have hsq : equivalenceCoreMap ((ihom (smallCatObj (Δ[0] : SSet.{u})).1).map m) ≫ eL0.hom =
        eA0.hom ≫ equivalenceCoreMap m := by
      have hmap : (ihom (smallCatObj (Δ[0] : SSet.{u})).1).map m ≫
            (preIsoOfIso e0 L.1 ≪≫ ihomPointIso L.1).hom =
          (preIsoOfIso e0 A.1 ≪≫ ihomPointIso A.1).hom ≫ m := by
        dsimp only [Iso.trans_hom, preIsoOfIso]
        rw [← Category.assoc, (MonoidalClosed.pre e0.inv).naturality m, Category.assoc,
          ihomPointIso_naturality, Category.assoc]
      exact (equivalenceCoreFunctor.map_comp _ _).symm.trans
        ((congrArg equivalenceCoreFunctor.map hmap).trans (equivalenceCoreFunctor.map_comp _ _))
    let : (equivalenceCore ((ihom (smallCatObj (Δ[0] : SSet.{u})).1).obj A.1) : SSet.{u + 1}).KanComplex :=
      kanComplex_equivalenceCore _
    let : (equivalenceCore ((ihom (smallCatObj (Δ[0] : SSet.{u})).1).obj L.1) : SSet.{u + 1}).KanComplex :=
      kanComplex_equivalenceCore _
    let : (equivalenceCore A.1 : SSet.{u + 1}).KanComplex := kanComplex_equivalenceCore _
    let : (equivalenceCore L.1 : SSet.{u + 1}).KanComplex := kanComplex_equivalenceCore _
    exact hasSimplicialHomotopyInverse_of_iso_square _ _ eA0.hom eL0.hom hsq hPt
  have h1 : HasSimplicialHomotopyInverse (equivalenceCoreMap ((ihom (Δ[1] : SSet.{u + 1})).map m)) := by
    have hArr := hCore (Δ[1] : SSet.{u})
    let e1 : (smallCatObj (Δ[1] : SSet.{u})).1 ≅ (Δ[1] : SSet.{u + 1}) := uliftStdIso.{u, u + 1} ⦋1⦌
    let eA1 : (equivalenceCore ((ihom (smallCatObj (Δ[1] : SSet.{u})).1).obj A.1) : SSet.{u + 1}) ≅
        (equivalenceCore ((ihom (Δ[1] : SSet.{u + 1})).obj A.1) : SSet.{u + 1}) :=
      equivalenceCoreFunctor.mapIso (preIsoOfIso e1 A.1)
    let eL1 : (equivalenceCore ((ihom (smallCatObj (Δ[1] : SSet.{u})).1).obj L.1) : SSet.{u + 1}) ≅
        (equivalenceCore ((ihom (Δ[1] : SSet.{u + 1})).obj L.1) : SSet.{u + 1}) :=
      equivalenceCoreFunctor.mapIso (preIsoOfIso e1 L.1)
    have hsq : equivalenceCoreMap ((ihom (smallCatObj (Δ[1] : SSet.{u})).1).map m) ≫ eL1.hom =
        eA1.hom ≫ equivalenceCoreMap ((ihom (Δ[1] : SSet.{u + 1})).map m) := by
      have hmap : (ihom (smallCatObj (Δ[1] : SSet.{u})).1).map m ≫ (preIsoOfIso e1 L.1).hom =
          (preIsoOfIso e1 A.1).hom ≫ (ihom (Δ[1] : SSet.{u + 1})).map m :=
        ((MonoidalClosed.pre e1.inv).naturality m).symm
      exact (equivalenceCoreFunctor.map_comp _ _).symm.trans
        ((congrArg equivalenceCoreFunctor.map hmap).trans (equivalenceCoreFunctor.map_comp _ _))
    let : (equivalenceCore ((ihom (smallCatObj (Δ[1] : SSet.{u})).1).obj A.1) : SSet.{u + 1}).KanComplex :=
      kanComplex_equivalenceCore _
    let : (equivalenceCore ((ihom (smallCatObj (Δ[1] : SSet.{u})).1).obj L.1) : SSet.{u + 1}).KanComplex :=
      kanComplex_equivalenceCore _
    let : (equivalenceCore ((ihom (Δ[1] : SSet.{u + 1})).obj A.1) : SSet.{u + 1}).KanComplex :=
      kanComplex_equivalenceCore _
    let : (equivalenceCore ((ihom (Δ[1] : SSet.{u + 1})).obj L.1) : SSet.{u + 1}).KanComplex :=
      kanComplex_equivalenceCore _
    exact hasSimplicialHomotopyInverse_of_iso_square _ _ eA1.hom eL1.hom hsq hArr
  have hm : SSet.categoricalEquivalences m := categoricalEquivalences_of_core_and_arrowCore m h0 h1
  -- Deduce `IsIso (HomotopyCategory.homMk fEdge)` via `IsUniversalArrowTo.iff_isIso` for `g = 𝟙`
  have hIsoOfPost : ∀ {a₀ b₀ : largeCatInfinity.{u} _⦋0⦌} (e₀ : largeCatInfinity.{u}.Edge a₀ b₀),
      (∀ z : largeCatInfinity.{u} _⦋0⦌,
        HasSimplicialHomotopyInverse
          (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose z e₀)) →
      IsIso (SSet.HomotopyCategory.homMk e₀) := by
    intro a₀ b₀ e₀ hPostAll
    let : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
    have hsId : IsUniversalArrowTo (𝟙 largeCatInfinity.{u}) (SSet.Edge.id b₀) := by
      intro z
      rw [universalArrowComparison, LeanFormalizations.Quasicategories.rightMappingSpaceMap_id,
        Category.id_comp]
      apply (hasSimplicialHomotopyInverse_edgePostcompose_iff_rightMappingSpacePostcompose _ z).2
      let : (LeanFormalizations.Quasicategories.rightMappingSpace z b₀).KanComplex :=
        kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection _) _
      change HasSimplicialHomotopyInverse
        (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose z (SSet.Edge.id b₀))
      apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      rw [rightMappingSpacePostcompose_id_in_homotopyCategory]
      infer_instance
    have htEdge : IsUniversalArrowTo (𝟙 largeCatInfinity.{u}) e₀ := by
      intro z
      rw [universalArrowComparison, LeanFormalizations.Quasicategories.rightMappingSpaceMap_id,
        Category.id_comp]
      exact (hasSimplicialHomotopyInverse_edgePostcompose_iff_rightMappingSpacePostcompose e₀ z).2
        (hPostAll z)
    exact (hsId.iff_isIso (a := e₀) (by
      rw [show e₀.map (𝟙 largeCatInfinity.{u}) = e₀ from SSet.Edge.ext rfl]
      change SSet.HomotopyCategory.homMk e₀ ≫ SSet.HomotopyCategory.homMk (SSet.Edge.id b₀) =
        SSet.HomotopyCategory.homMk e₀
      rw [SSet.HomotopyCategory.homMk_id, Category.comp_id])).1 htEdge
  apply hIsoOfPost fEdge
  intro z
  let D := catInfinity.vertexEquiv.{u + 1} z
  have hD : catInfinity.vertexEquiv.{u + 1}.symm D = z := Equiv.symm_apply_apply _ _
  have hEq := (hasSimplicialHomotopyInverse_catInfinityPostcompose_iff_equivalenceCoreMap D fEdge).2
    (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences (hm.ihom_map D.1))
  rwa [hD] at hEq

/-! ### Section 4: Part A — Refutation of literal printed `Fun(C, X)` corepresentability -/

/-- The 3-element cospan poset `V = {0, 1 < 2}` (`left → top ← right`). -/
@[ext]
structure CospanPoset : Type u where
  /-- Underlying index in `{0, 1, 2}`: `0` is `left`, `1` is `right`, `2` is `top`. -/
  val : Fin 3

namespace CospanPoset

/-- The left minimal element `0 ∈ V`. -/
@[expose] def left : CospanPoset.{u} := ⟨0⟩
/-- The right minimal element `1 ∈ V`. -/
@[expose] def right : CospanPoset.{u} := ⟨1⟩
/-- The top element `2 ∈ V`. -/
@[expose] def top : CospanPoset.{u} := ⟨2⟩

/-- Three-way case analysis on `CospanPoset`. -/
@[elab_as_elim]
def cases {motive : CospanPoset.{u} → Sort*} (a : CospanPoset.{u})
    (hleft : motive .left) (hright : motive .right) (htop : motive .top) : motive a :=
  match a with
  | ⟨⟨0, _⟩⟩ => hleft
  | ⟨⟨1, _⟩⟩ => hright
  | ⟨⟨2, _⟩⟩ => htop

instance : DecidableEq CospanPoset.{u} := fun a b ↦
  decidable_of_iff (a.val = b.val) ⟨fun h ↦ CospanPoset.ext h, fun h ↦ congrArg CospanPoset.val h⟩

instance : PartialOrder CospanPoset.{u} where
  le a b := a = b ∨ b = .top
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | rfl
    · exact hbc
    · rcases hbc with rfl | rfl <;> exact Or.inr rfl
  le_antisymm a b hab hba := by
    rcases hab with rfl | rfl
    · rfl
    · rcases hba with rfl | rfl <;> rfl

instance : DecidableLE CospanPoset.{u} := fun a b ↦ by
  change Decidable (a = b ∨ b = .top)
  infer_instance

/-- Explicit equivalence between `CospanPoset.{u}` and `Fin 3`. -/
def equivFin3 : CospanPoset.{u} ≃ Fin 3 where
  toFun a := a.val
  invFun i := ⟨i⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype CospanPoset.{u} := Fintype.ofEquiv (Fin 3) equivFin3.symm

/-- Universe-polymorphic order isomorphism `CospanPoset.{u} ≃o CospanPoset.{0}`. -/
def downOrderIso : CospanPoset.{u} ≃o CospanPoset.{0} where
  toFun a := ⟨a.val⟩
  invFun a := ⟨a.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    change (⟨a.val⟩ : CospanPoset.{0}) = ⟨b.val⟩ ∨ (⟨b.val⟩ : CospanPoset.{0}) = .top ↔
      a = b ∨ b = .top
    simp [CospanPoset.ext_iff, top]

private def orderHomSelfEquiv :
    (CospanPoset.{0} →o CospanPoset.{0}) ≃
      { f : CospanPoset.{0} → CospanPoset.{0} // f .left ≤ f .top ∧ f .right ≤ f .top } where
  toFun f := ⟨f.toFun, f.monotone (Or.inr rfl), f.monotone (Or.inr rfl)⟩
  invFun f := ⟨f.val, fun a b hab ↦ by
    rcases hab with rfl | rfl
    · exact le_rfl
    · exact CospanPoset.cases a f.property.1 f.property.2 le_rfl⟩
  left_inv f := by ext a; rfl
  right_inv f := by ext a; rfl

private def orderHomOpEquiv :
    (CospanPoset.{0} →o OrderDual CospanPoset.{0}) ≃
      { f : CospanPoset.{0} → CospanPoset.{0} // f .top ≤ f .left ∧ f .top ≤ f .right } where
  toFun f := ⟨fun a ↦ OrderDual.ofDual (f a), f.monotone (Or.inr rfl), f.monotone (Or.inr rfl)⟩
  invFun f := ⟨fun a ↦ OrderDual.toDual (f.val a), fun a b hab ↦ by
    rcases hab with rfl | rfl
    · exact le_rfl
    · exact CospanPoset.cases a f.property.1 f.property.2 le_rfl⟩
  left_inv f := by ext a; rfl
  right_inv f := by ext a; rfl

/-- The number of order-preserving self-maps of `V = {0, 1 < 2}` is **11**. -/
theorem card_orderHom_self :
    Nat.card (CospanPoset.{0} →o CospanPoset.{0}) = 11 := by
  rw [Nat.card_congr orderHomSelfEquiv, Nat.card_eq_fintype_card]
  decide

/-- The number of order-reversing self-maps of `V = {0, 1 < 2}` is **9**. -/
theorem card_orderHom_op :
    Nat.card (CospanPoset.{0} →o OrderDual CospanPoset.{0}) = 9 := by
  rw [Nat.card_congr orderHomOpEquiv, Nat.card_eq_fintype_card]
  decide

end CospanPoset

/-- The small quasicategory `C = N(V)` of the cospan poset `V = {0, 1 < 2}`. -/
abbrev cospanNerve : SSet.{u} := nerve CospanPoset.{u}

/-- The opposite small quasicategory `N(Vᵒᵖ)`. -/
abbrev cospanOpNerve : SSet.{u} := nerve CospanPoset.{u}ᵒᵖ

/-- The literal printed functor topos `Fun(C↑, X)` (without taking `Cᵒᵖ`). -/
@[expose] def functorTopos (X : SSet.{u + 1}) (C : SSet.{u}) : SSet.{u + 1} :=
  (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C)).obj X

/-- Canonical isomorphism `N(V) ≅ N(Vᵒᵖ)ᵒᵖ`. -/
def cospanNerveIsoOpOp : cospanNerve.{u} ≅ cospanOpNerve.{u}.op :=
  (SSet.opFunctorCompOpFunctorIso.app cospanNerve.{u}).symm ≪≫
    SSet.opFunctor.mapIso (nerveOpIso CospanPoset.{u}).symm

/-- Canonical isomorphism `Fun(N(V)↑, 𝒮_u) ≅ P(N(Vᵒᵖ))` identifying the printed functor topos
on `V` with the presheaf ∞-topos on `Vᵒᵖ`. -/
def functorToposCospanIsoPresheaves :
    functorTopos spaces.{u} cospanNerve.{u} ≅ presheaves cospanOpNerve.{u} :=
  { hom := (MonoidalClosed.pre (U1.{u}.map cospanNerveIsoOpOp.{u}.inv)).app spaces.{u}
    inv := (MonoidalClosed.pre (U1.{u}.map cospanNerveIsoOpOp.{u}.hom)).app spaces.{u}
    hom_inv_id := by
      change (MonoidalClosed.pre (U1.{u}.map cospanNerveIsoOpOp.{u}.inv)).app spaces.{u} ≫
          (MonoidalClosed.pre (U1.{u}.map cospanNerveIsoOpOp.{u}.hom)).app spaces.{u} = _
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← U1.{u}.map_comp,
        Iso.hom_inv_id, U1.{u}.map_id, MonoidalClosed.pre_id]; rfl
    inv_hom_id := by
      change (MonoidalClosed.pre (U1.{u}.map cospanNerveIsoOpOp.{u}.hom)).app spaces.{u} ≫
          (MonoidalClosed.pre (U1.{u}.map cospanNerveIsoOpOp.{u}.inv)).app spaces.{u} = _
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← U1.{u}.map_comp,
        Iso.inv_hom_id, U1.{u}.map_id, MonoidalClosed.pre_id]; rfl }

/-- `Fun(N(V)↑, 𝒮_u)` is an ∞-topos. -/
theorem isInfinityTopos_functorTopos_cospan :
    IsInfinityTopos.{u, u + 1} (functorTopos spaces.{u} cospanNerve.{u}) :=
  letI : (presheaves cospanOpNerve.{u}).Quasicategory := presheaves.quasicategory _
  letI : (functorTopos spaces.{u} cospanNerve.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  isInfinityTopos_of_categoricalEquivalence
    (SSet.categoricalEquivalences.of_isIso functorToposCospanIsoPresheaves.{u}.inv)
    (isInfinityTopos_functorToposOp isInfinityTopos_spaces cospanOpNerve.{u})

/-- `Fun(N(V)↑, 𝒮_u)` as an object of `RTop_Δ`. -/
def cospanFunctorToposObj : rTopSimplicial.{u} :=
  ⟨⟨functorTopos spaces.{u} cospanNerve.{u},
      isInfinityTopos_functorTopos_cospan.{u}.quasicategory⟩,
    isInfinityTopos_functorTopos_cospan.{u}⟩

/-! #### Step 4.1: Explicit pullback-and-pushout square of representables in `P(N(Vᵒᵖ))` -/

private def squareRepVal (i j : Fin 2) (v : CospanPoset.{u}) : Fin 2 :=
  match i, j, v.val with
  | 0, 0, ⟨2, _⟩ => 1
  | 0, 0, _ => 0
  | 1, 0, ⟨0, _⟩ => 1
  | 1, 0, ⟨2, _⟩ => 1
  | 1, 0, _ => 0
  | 0, 1, ⟨1, _⟩ => 1
  | 0, 1, ⟨2, _⟩ => 1
  | 0, 1, _ => 0
  | 1, 1, _ => 1

private theorem squareRepVal_mono {i₁ i₂ j₁ j₂ : Fin 2} {v₁ v₂ : CospanPoset.{u}}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) (hv : v₁ ≤ v₂) :
    squareRepVal i₁ j₁ v₁ ≤ squareRepVal i₂ j₂ v₂ := by
  rcases v₁ with ⟨v₁⟩; rcases v₂ with ⟨v₂⟩
  change (⟨v₁⟩ : CospanPoset.{u}) = ⟨v₂⟩ ∨ (⟨v₂⟩ : CospanPoset.{u}) = .top at hv
  simp only [CospanPoset.ext_iff, CospanPoset.top] at hv
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    fin_cases v₁ <;> fin_cases v₂ <;>
    first | decide | (exfalso; revert hi hj hv; decide)

private def emptyToPointInterval : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  SSet.yonedaEquiv.symm
    (spacesEdge ((Functor.isTerminalConst _ Types.isTerminalPUnit).from presheaves.emptySpace.{u}.obj :
      presheaves.emptySpace.{u}.obj ⟶ onePointSpace.{u}.obj)).edge

private theorem delta_yonedaEquiv_interval {X : SSet.{v}} (f : (Δ[1] : SSet.{v}) ⟶ X) :
    X.δ 1 (SSet.yonedaEquiv f) = f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ∧
    X.δ 0 (SSet.yonedaEquiv f) = f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
  constructor
  · have h1 : Δ[1].map (SimplexCategory.δ (1 : Fin 2)).op (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
        stdSimplex.obj₀Equiv.symm 0 := by apply stdSimplex.ext; intro k; fin_cases k; rfl
    exact (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (1 : Fin 2)).op)
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm.trans (congrArg (f.app (op ⦋0⦌)) h1)
  · have h0 : Δ[1].map (SimplexCategory.δ (0 : Fin 2)).op (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
        stdSimplex.obj₀Equiv.symm 1 := by apply stdSimplex.ext; intro k; fin_cases k; rfl
    exact (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (0 : Fin 2)).op)
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm.trans (congrArg (f.app (op ⦋0⦌)) h0)

private theorem emptyToPointInterval_vertex (i : Fin 2) :
    emptyToPointInterval.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      spaces.ofKan (if i = 0 then presheaves.emptySpace.{u} else onePointSpace.{u}) := by
  let e := spacesEdge ((Functor.isTerminalConst _ Types.isTerminalPUnit).from
    presheaves.emptySpace.{u}.obj : presheaves.emptySpace.{u}.obj ⟶ onePointSpace.{u}.obj)
  have he : SSet.yonedaEquiv emptyToPointInterval.{u} = e.edge :=
    SSet.yonedaEquiv.apply_symm_apply e.edge
  have hδ := delta_yonedaEquiv_interval emptyToPointInterval.{u}
  fin_cases i
  · change emptyToPointInterval.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [← hδ.1, he]; exact e.src_eq
  · change emptyToPointInterval.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = _
    rw [← hδ.2, he]; exact e.tgt_eq

private def cospanRepSquareToInterval :
    U1.{u}.obj cospanOpNerve.{u}.op ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⟶ (Δ[1] : SSet.{u + 1}) where
  app d := TypeCat.ofHom fun ⟨⟨x⟩, a, b⟩ ↦
    stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        { toFun := fun k ↦ squareRepVal ((stdSimplex.objEquiv a).toOrderHom k)
            ((stdSimplex.objEquiv b).toOrderHom k) ((cospanNerveIsoOpOp.{u}.inv.app d x).obj k)
          monotone' := fun _ _ hk ↦
            squareRepVal_mono ((stdSimplex.objEquiv a).toOrderHom.monotone hk)
              ((stdSimplex.objEquiv b).toOrderHom.monotone hk)
              (leOfHom ((cospanNerveIsoOpOp.{u}.inv.app d x).map (homOfLE hk))) })
  naturality d₁ d₂ g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨x⟩, a, b⟩
    apply stdSimplex.ext
    intro k
    have hnat := ConcreteCategory.congr_hom (cospanNerveIsoOpOp.{u}.inv.naturality g) x
    simp only [ConcreteCategory.comp_apply] at hnat
    change squareRepVal _ _ ((cospanNerveIsoOpOp.{u}.inv.app d₂ (cospanOpNerve.{u}.op.map g x)).obj k) =
      squareRepVal _ _ ((cospanNerve.{u}.map g (cospanNerveIsoOpOp.{u}.inv.app d₁ x)).obj k)
    rw [hnat]; rfl

/-- Explicit square `Δ¹ ⊗ Δ¹ ⟶ P(N(Vᵒᵖ))` whose corners are the subterminal presheaves
supported on `{top}`, `{left, top}`, `{right, top}`, and `{left, right, top}` (in `Vᵒᵖ`). -/
private def cospanRepSquare :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom (U1.{u}.obj cospanOpNerve.{u}.op)).obj spaces.{u} :=
  curry (cospanRepSquareToInterval.{u} ≫ emptyToPointInterval.{u})

private def cospanOpVertex (v : CospanPoset.{u}) :
    (U1.{u}.obj cospanOpNerve.{u}.op) _⦋0⦌ :=
  (U1.{u}.map cospanNerveIsoOpOp.{u}.hom).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm v))

private def squareAtVertexToInterval (v : CospanPoset.{u}) :
    ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⟶ (Δ[1] : SSet.{u + 1}) where
  app _ := TypeCat.ofHom fun ⟨a, b⟩ ↦
    stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        { toFun := fun k ↦ squareRepVal ((stdSimplex.objEquiv a).toOrderHom k)
            ((stdSimplex.objEquiv b).toOrderHom k) v
          monotone' := fun _ _ hk ↦
            squareRepVal_mono ((stdSimplex.objEquiv a).toOrderHom.monotone hk)
              ((stdSimplex.objEquiv b).toOrderHom.monotone hk) le_rfl })
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; apply stdSimplex.ext; intro k; rfl

private theorem cospanRepSquare_evalAtVertex (v : CospanPoset.{u}) :
    cospanRepSquare.{u} ≫ evalAtVertex (cospanOpVertex v) spaces.{u} =
      squareAtVertexToInterval.{u} v ≫ emptyToPointInterval.{u} := by
  unfold cospanRepSquare
  rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc]
  congr 1
  apply SSet.hom_ext; rintro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
  apply stdSimplex.ext; intro k
  have hv : cospanNerveIsoOpOp.{u}.inv.app (op ⦋0⦌)
      (cospanNerveIsoOpOp.{u}.hom.app (op ⦋0⦌) (nerveEquiv.symm v)) = nerveEquiv.symm v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app cospanNerveIsoOpOp.{u}.hom_inv_id (op ⦋0⦌)) _
  have hcomp : SSet.const (cospanNerveIsoOpOp.{u}.hom.app (op ⦋0⦌) (nerveEquiv.symm v)) ≫
        cospanNerveIsoOpOp.{u}.inv =
      (SSet.const (nerveEquiv.symm v) : (Δ[0] : SSet.{u}) ⟶ cospanNerve.{u}) := by
    rw [SSet.const_comp, hv]
  have happ := congrArg (fun φ : (Δ[0] : SSet.{u}) _⦋m⦌ ⟶ cospanNerve.{u} _⦋m⦌ ↦
      φ (stdSimplex.objEquiv.symm (⦋m⦌.const ⦋0⦌ 0)))
    (NatTrans.congr_app hcomp (op ⦋m⦌))
  change squareRepVal ((stdSimplex.objEquiv a).toOrderHom k) ((stdSimplex.objEquiv b).toOrderHom k)
      ((cospanNerveIsoOpOp.{u}.inv.app (op ⦋m⦌)
        (((SSet.const (cospanOpVertex v) : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ _).app (op ⦋m⦌) (a, b))).down).obj k) =
    squareRepVal ((stdSimplex.objEquiv a).toOrderHom k) ((stdSimplex.objEquiv b).toOrderHom k) v
  have hconst : ((SSet.const (cospanOpVertex v) : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ _).app (op ⦋m⦌) (a, b)).down =
      (SSet.const (cospanNerveIsoOpOp.{u}.hom.app (op ⦋0⦌) (nerveEquiv.symm v)) :
        (Δ[0] : SSet.{u}) ⟶ cospanOpNerve.{u}.op).app (op ⦋m⦌)
        (stdSimplex.objEquiv.symm (⦋m⦌.const ⦋0⦌ 0)) := rfl
  rw [hconst]
  change squareRepVal _ _
      (((SSet.const (cospanNerveIsoOpOp.{u}.hom.app (op ⦋0⦌) (nerveEquiv.symm v)) ≫
        cospanNerveIsoOpOp.{u}.inv).app (op ⦋m⦌) _).obj k) = _
  rw [happ]
  rfl

private theorem isEquivalenceEdge_const {C : SSet.{v}} [C.Quasicategory] (x : C _⦋0⦌) :
    IsEquivalenceEdge (SSet.const x : (Δ[1] : SSet.{v}) ⟶ C) := by
  let e0 := SSet.Edge.mk' (SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{v}) ⟶ C))
  have hye : SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{v}) ⟶ C) = (SSet.Edge.id x).edge :=
    congrArg (fun f : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ C.map f.op x)
      (by ext i; fin_cases i <;> rfl)
  have hsrc : C.δ 1 (SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{v}) ⟶ C)) = x := by
    rw [hye]; exact (SSet.Edge.id x).src_eq
  have htgt : C.δ 0 (SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{v}) ⟶ C)) = x := by
    rw [hye]; exact (SSet.Edge.id x).tgt_eq
  have heq : e0.ofEq hsrc htgt = SSet.Edge.id x := SSet.Edge.ext hye
  have hIso : IsIso (HomotopyCategory.homMk (e0.ofEq hsrc htgt)) := by
    rw [heq, HomotopyCategory.homMk_id]; infer_instance
  change IsIso (HomotopyCategory.homMk e0)
  have hgen : ∀ {a b : C _⦋0⦌} (e : SSet.Edge a b) (ha : a = x) (hb : b = x),
      IsIso (HomotopyCategory.homMk (e.ofEq ha hb)) → IsIso (HomotopyCategory.homMk e) := by
    intro a b e ha hb; subst ha; subst hb; exact id
  exact hgen e0 hsrc htgt hIso

private theorem isEquivalenceEdge_const_emptyToPoint (i : Fin 2)
    {f : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]}
    (hf : ∀ (m : ℕ) (s : (Δ[1] : SSet.{u + 1}) _⦋m⦌) (k : Fin (m + 1)),
      (f.app (op ⦋m⦌) s) k = i) :
    IsEquivalenceEdge (f ≫ emptyToPointInterval.{u}) := by
  have h : f = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
    apply SSet.hom_ext; rintro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro s
    apply stdSimplex.ext; intro k; exact hf m s k
  rw [h, SSet.const_comp]
  exact isEquivalenceEdge_const _

private theorem isPullbackSquare_cospanRepSquare :
    IsPullbackSquare cospanRepSquare.{u} := by
  apply SliceClassification.isPullbackSquare_functor_of_pointwise
  intro t
  obtain ⟨v, rfl⟩ : ∃ v : CospanPoset.{u}, t = cospanOpVertex v := by
    let w : cospanNerve.{u} _⦋0⦌ := cospanNerveIsoOpOp.{u}.inv.app (op ⦋0⦌) t.down
    refine ⟨nerveEquiv w, ?_⟩
    apply ULift.ext
    change t.down = cospanNerveIsoOpOp.{u}.hom.app (op ⦋0⦌) (nerveEquiv.symm (nerveEquiv w))
    rw [Equiv.symm_apply_apply nerveEquiv w]
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app cospanNerveIsoOpOp.{u}.inv_hom_id (op ⦋0⦌)) t.down).symm
  rw [cospanRepSquare_evalAtVertex v]
  refine CospanPoset.cases v ?_ ?_ ?_
  · apply isPullbackSquare_of_isEquivalenceEdge_leftCylinderEndpoint
    · rw [← Category.assoc]
      exact isEquivalenceEdge_const_emptyToPoint 0 fun _ s k ↦ by
        change squareRepVal 0 ((stdSimplex.objEquiv s).toOrderHom k) .left = 0
        generalize (stdSimplex.objEquiv s).toOrderHom k = j; fin_cases j <;> rfl
    · rw [← Category.assoc]
      exact isEquivalenceEdge_const_emptyToPoint 1 fun _ s k ↦ by
        change squareRepVal 1 ((stdSimplex.objEquiv s).toOrderHom k) .left = 1
        generalize (stdSimplex.objEquiv s).toOrderHom k = j; fin_cases j <;> rfl
  · apply isPullbackSquare_of_isEquivalenceEdge_ι
    · rw [← Category.assoc]
      exact isEquivalenceEdge_const_emptyToPoint 0 fun _ s k ↦ by
        change squareRepVal ((stdSimplex.objEquiv s).toOrderHom k) 0 .right = 0
        generalize (stdSimplex.objEquiv s).toOrderHom k = j; fin_cases j <;> rfl
    · rw [← Category.assoc]
      exact isEquivalenceEdge_const_emptyToPoint 1 fun _ s k ↦ by
        change squareRepVal ((stdSimplex.objEquiv s).toOrderHom k) 1 .right = 1
        generalize (stdSimplex.objEquiv s).toOrderHom k = j; fin_cases j <;> rfl
  · apply isPullbackSquare_of_isEquivalenceEdge_ι
    · rw [← Category.assoc]
      exact isEquivalenceEdge_const_emptyToPoint 1 fun _ s k ↦ by
        change squareRepVal ((stdSimplex.objEquiv s).toOrderHom k) 0 .top = 1
        generalize (stdSimplex.objEquiv s).toOrderHom k = j; fin_cases j <;> rfl
    · rw [← Category.assoc]
      exact isEquivalenceEdge_const_emptyToPoint 1 fun _ s k ↦ by
        change squareRepVal ((stdSimplex.objEquiv s).toOrderHom k) 1 .top = 1
        generalize (stdSimplex.objEquiv s).toOrderHom k = j; fin_cases j <;> rfl

private theorem isPushoutSquare_cospanRepSquare :
    IsPushoutSquare cospanRepSquare.{u} := by
  unfold IsPushoutSquare
  refine (isColimitDiagram_functorSimplicialSet_iff (K := (Λ[2, 0] : SSet.{u + 1}))
    (horn20RightConeIsoSquare.hom ≫ cospanRepSquare.{u})
    (fun s ↦ HigherToposTheory.admitsSmallColimits_spaces _)).2 fun t ↦ ?_
  refine (congrArg IsColimitDiagram (Category.assoc horn20RightConeIsoSquare.hom cospanRepSquare.{u}
    (evalAtVertex t spaces.{u}))).mpr ?_
  change IsPushoutSquare (cospanRepSquare.{u} ≫ evalAtVertex t spaces.{u})
  obtain ⟨v, rfl⟩ : ∃ v : CospanPoset.{u}, t = cospanOpVertex v := by
    let w : cospanNerve.{u} _⦋0⦌ := cospanNerveIsoOpOp.{u}.inv.app (op ⦋0⦌) t.down
    refine ⟨nerveEquiv w, ?_⟩
    apply ULift.ext
    change t.down = cospanNerveIsoOpOp.{u}.hom.app (op ⦋0⦌) (nerveEquiv.symm (nerveEquiv w))
    rw [Equiv.symm_apply_apply nerveEquiv w]
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app cospanNerveIsoOpOp.{u}.inv_hom_id (op ⦋0⦌)) t.down).symm
  rw [cospanRepSquare_evalAtVertex v]
  refine CospanPoset.cases v ?_ ?_ ?_
  · apply isPushoutSquare_of_isEquivalenceEdge_leftCylinderEndpoint
    · rw [← Category.assoc]
      exact isEquivalenceEdge_const_emptyToPoint 0 fun _ s k ↦ by
        change squareRepVal 0 ((stdSimplex.objEquiv s).toOrderHom k) .left = 0
        generalize (stdSimplex.objEquiv s).toOrderHom k = j; fin_cases j <;> rfl
    · rw [← Category.assoc]
      exact isEquivalenceEdge_const_emptyToPoint 1 fun _ s k ↦ by
        change squareRepVal 1 ((stdSimplex.objEquiv s).toOrderHom k) .left = 1
        generalize (stdSimplex.objEquiv s).toOrderHom k = j; fin_cases j <;> rfl
  · apply isPushoutSquare_of_isEquivalenceEdge_ι
    · rw [← Category.assoc]
      exact isEquivalenceEdge_const_emptyToPoint 0 fun _ s k ↦ by
        change squareRepVal ((stdSimplex.objEquiv s).toOrderHom k) 0 .right = 0
        generalize (stdSimplex.objEquiv s).toOrderHom k = j; fin_cases j <;> rfl
    · rw [← Category.assoc]
      exact isEquivalenceEdge_const_emptyToPoint 1 fun _ s k ↦ by
        change squareRepVal ((stdSimplex.objEquiv s).toOrderHom k) 1 .right = 1
        generalize (stdSimplex.objEquiv s).toOrderHom k = j; fin_cases j <;> rfl
  · apply isPushoutSquare_of_isEquivalenceEdge_ι
    · rw [← Category.assoc]
      exact isEquivalenceEdge_const_emptyToPoint 1 fun _ s k ↦ by
        change squareRepVal ((stdSimplex.objEquiv s).toOrderHom k) 0 .top = 1
        generalize (stdSimplex.objEquiv s).toOrderHom k = j; fin_cases j <;> rfl
    · rw [← Category.assoc]
      exact isEquivalenceEdge_const_emptyToPoint 1 fun _ s k ↦ by
        change squareRepVal ((stdSimplex.objEquiv s).toOrderHom k) 1 .top = 1
        generalize (stdSimplex.objEquiv s).toOrderHom k = j; fin_cases j <;> rfl

/-! #### Step 4.2: Classifying `Fun^*(P(N(Vᵒᵖ)), 𝒮_u) ≃ N(V)` -/

private theorem isHomotopyTruncated_neg_one_rightMappingSpace_poset
    {P : Type v} [PartialOrder P] (x y : (nerve P) _⦋0⦌) :
    IsHomotopyTruncated (-1) (rightMappingSpace x y) := by
  have hTFAE := tfae_categoricalEquivalence_isNCategory (C := nerve P) (n := 0) (by decide)
  have h : ∀ a b : (nerve P) _⦋0⦌, IsHomotopyTruncated ((0 : ℤ) - 1) (rightMappingSpace a b) :=
    (hTFAE.out 2 3
      (a := ∃ (D : SSet.{v}) (f : D ⟶ nerve P), IsNCategory 0 D ∧ SimplicialMap.IsCategoricalEquivalence f)
      (b := ∀ a b : (nerve P) _⦋0⦌, IsHomotopyTruncated ((0 : ℤ) - 1) (rightMappingSpace a b))
      rfl rfl).1
      ⟨nerve P, 𝟙 (nerve P), isNCategory_zero_nerve P,
        SimplicialMap.IsCategoricalEquivalence.of_isIso (𝟙 (nerve P))⟩
  simpa using h x y

private def orderDualOpEquiv (P : Type v) [PartialOrder P] :
    OrderDual P ≌ Pᵒᵖ where
  functor :=
    { obj := fun x ↦ op (OrderDual.ofDual x)
      map := fun f ↦ (homOfLE (OrderDual.ofDual_le_ofDual.2 (leOfHom f))).op
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := fun x ↦ OrderDual.toDual x.unop
      map := fun f ↦ homOfLE (OrderDual.toDual_le_toDual.2 (leOfHom f.unop))
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)
  functor_unitIso_comp := fun _ ↦ Subsingleton.elim _ _

private theorem isHomotopyTruncated_neg_one_rightMappingSpace_posetOp
    {P : Type v} [PartialOrder P] (x y : (nerve Pᵒᵖ) _⦋0⦌) :
    IsHomotopyTruncated (-1) (rightMappingSpace x y) := by
  let e : nerve (OrderDual P) ≅ nerve Pᵒᵖ :=
    { hom := nerveMap (orderDualOpEquiv P).functor
      inv := nerveMap (orderDualOpEquiv P).inverse
      hom_inv_id := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
      inv_hom_id := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _ }
  have : IsIso e.hom := Iso.isIso_hom e
  have hTFAE := tfae_categoricalEquivalence_isNCategory (C := nerve Pᵒᵖ) (n := 0) (by decide)
  have h : ∀ a b : (nerve Pᵒᵖ) _⦋0⦌, IsHomotopyTruncated ((0 : ℤ) - 1) (rightMappingSpace a b) :=
    (hTFAE.out 2 3
      (a := ∃ (D : SSet.{v}) (f : D ⟶ nerve Pᵒᵖ), IsNCategory 0 D ∧ SimplicialMap.IsCategoricalEquivalence f)
      (b := ∀ a b : (nerve Pᵒᵖ) _⦋0⦌, IsHomotopyTruncated ((0 : ℤ) - 1) (rightMappingSpace a b))
      rfl rfl).1
      ⟨nerve (OrderDual P), e.hom, isNCategory_zero_nerve (OrderDual P),
        SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom⟩
  simpa using h x y

private theorem homotopyInverse_of_subterminal {A B : SSet.{v}} [A.KanComplex] [B.KanComplex]
    (f : A ⟶ B) (hA : IsHomotopyTruncated (-1) A) (hB : IsHomotopyTruncated (-1) B)
    (h : Nonempty (B _⦋0⦌) → Nonempty (A _⦋0⦌)) : HasSimplicialHomotopyInverse f := by
  by_cases hb : Nonempty (B _⦋0⦌)
  · let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
    have hcontract (T : SSet.{v}) [T.KanComplex]
        (ht : IsHomotopyTruncated (-1) T) (hne : Nonempty (T _⦋0⦌)) :
        HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from T) := by
      rcases isHomotopyTruncated_neg_one_iff.1 ht with hi | hc
      · exfalso
        exact (nonempty_isInitial_iff_isEmpty.1 hi).false hne.some
      · exact hc
    have hAC := hcontract A hA (h hb)
    have hBC := hcontract B hB hb
    have hEq : f ≫ stdSimplex.isTerminalObj₀.from B = stdSimplex.isTerminalObj₀.from A :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hAIso : IsIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from A)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hAC
    have hBIso : IsIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from B)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hBC
    have hCompIso : IsIso (toKanHomotopyCategory.map f ≫
        toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from B)) := by
      rw [← toKanHomotopyCategory.map_comp, hEq]; exact hAIso
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
      (IsIso.of_isIso_comp_right (toKanHomotopyCategory.map f)
        (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from B)))
  · have hEmptyB : IsEmpty (B _⦋0⦌) := not_nonempty_iff.1 hb
    have hEmptyA : IsEmpty (A _⦋0⦌) := ⟨fun a ↦ hEmptyB.false (f.app (op ⦋0⦌) a)⟩
    have hInitA : IsInitial A := (nonempty_isInitial_iff_isEmpty.2 hEmptyA).some
    have hInitB : IsInitial B := (nonempty_isInitial_iff_isEmpty.2 hEmptyB).some
    have : IsIso f := by
      rw [show f = (hInitA.uniqueUpToIso hInitB).hom from hInitA.hom_ext _ _]
      infer_instance
    exact hasSimplicialHomotopyInverse_of_isIso f

private theorem isInitial_spaces_of_isEmpty {x : spaces.{u} _⦋0⦌}
    (hx : IsEmpty ((spaces.vertexEquiv x).obj _⦋0⦌)) :
    LeanFormalizations.Quasicategories.IsInitial spaces.{u} x := by
  let X := spaces.vertexEquiv x
  have hxEq : spaces.ofKan X = x := spaces.ofKan_vertexEquiv x
  rw [← hxEq]
  have hInitX : Limits.IsInitial X.obj :=
    Limits.IsInitial.ofUniqueHom (fun _ ↦
      { app := fun n ↦ TypeCat.ofHom fun a ↦
          (hx.false (X.obj.map (SimplexCategory.const ⦋0⦌ n.unop 0).op a)).elim
        naturality := fun m _ _ ↦ ConcreteCategory.hom_ext _ _ fun a ↦ (hx.false
          (X.obj.map (SimplexCategory.const ⦋0⦌ m.unop 0).op a)).elim })
      fun _ _ ↦ SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun a ↦ (hx.false
        (X.obj.map (SimplexCategory.const ⦋0⦌ n.unop 0).op a)).elim
  apply (LeanFormalizations.Quasicategories.isInitial_iff_rlp_monomorphisms_rightMappingSpace _).2
  intro y
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  let T := (ihom X.obj).obj Y.obj
  have hTerm : IsTerminal T := by
    refine IsTerminal.ofUniqueHom
      (fun M ↦ curry ((hInitX.isInitialObj (tensorRight M) _).to Y.obj)) (fun M f ↦ ?_)
    apply uncurry_injective
    rw [uncurry_curry]
    exact (hInitX.isInitialObj (tensorRight M) _).hom_ext _ _
  let k := spacesInternalHomToRightMapping X Y
  have hk := simplicialGeometricWeakEquivalences_of_homotopyInverse
    (spacesInternalHomToRightMapping_homotopyInverse X Y)
  have hTerm' : IsTerminal (U1.{u}.obj T) := hTerm.isTerminalObj U1.{u} _
  let e := rightMappingSpaceIso (spaces.ofKan X) (spaces.ofKan Y)
  let S := LeanFormalizations.Quasicategories.rightMappingSpace (spaces.ofKan X) (spaces.ofKan Y)
  let : S.KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have h := simplicialGeometricWeakEquivalences.comp_mem k e.hom hk
    (MorphismProperty.of_isIso _ _)
  have hSource : IsWeaklyContractible (U1.{u}.obj T) := by
    change simplicialGeometricWeakEquivalences (SSet.stdSimplex.isTerminalObj₀.from _)
    have : IsIso (SSet.stdSimplex.isTerminalObj₀.from (U1.{u}.obj T)) :=
      isIso_of_isTerminal hTerm' SSet.stdSimplex.isTerminalObj₀ _
    exact simplicialGeometricWeakEquivalences.of_isIso _
  have hS : IsWeaklyContractible S :=
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences h).1 hSource
  let : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
  have : Fibration (SSet.stdSimplex.isTerminalObj₀.from S) :=
    (isFibrant_iff_of_isTerminal (SSet.stdSimplex.isTerminalObj₀.from S)
      SSet.stdSimplex.isTerminalObj₀).1 inferInstance
  have hInv : HasSimplicialHomotopyInverse (SSet.stdSimplex.isTerminalObj₀.from S) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hS)
  obtain ⟨u, ⟨H⟩, ⟨K⟩⟩ := hInv
  have hRlp := rlp_monomorphisms_of_fibration_of_homotopyInverse
    (SSet.stdSimplex.isTerminalObj₀.from S) u H K
  change (monomorphisms SSet.{u + 1}).rlp (terminal.from S)
  rw [show terminal.from S = SSet.stdSimplex.isTerminalObj₀.from S ≫
      (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).hom from
    terminalIsTerminal.hom_ext _ _]
  exact MorphismProperty.comp_mem _ _ _ hRlp (MorphismProperty.of_isIso _ _)

private theorem isFinal_spaces_of_subterminal_nonempty {x : spaces.{u} _⦋0⦌}
    (hTr : IsTruncatedObject (-1) x) (hNe : Nonempty ((spaces.vertexEquiv x).obj _⦋0⦌)) :
    LeanFormalizations.Quasicategories.IsFinal spaces.{u} x := by
  let X := spaces.vertexEquiv x
  let : X.obj.KanComplex := X.property
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have hxEq : spaces.ofKan X = x := spaces.ofKan_vertexEquiv x
  rw [← hxEq] at hTr ⊢
  have hKTr : IsHomotopyTruncated (-1) X.obj := (isTruncatedObject_spaces_iff (-1) X.obj).1 hTr
  rcases isHomotopyTruncated_neg_one_iff.1 hKTr with hInit | hContr
  · exfalso; exact (nonempty_isInitial_iff_isEmpty.1 hInit).false hNe.some
  · refine (isTruncatedObject_neg_two_iff_isFinal _).1 ?_
    refine (isTruncatedObject_spaces_iff (-2) X.obj).2 ?_
    have hIso0 : IsIso (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u})) := by
      rw [show stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ from
        stdSimplex.isTerminalObj₀.hom_ext _ _]
      infer_instance
    have hContr0 : IsHomotopyTruncated (-2) (Δ[0] : SSet.{u}) := by
      change IsWeaklyContractible (Δ[0] : SSet.{u})
      exact simplicialGeometricWeakEquivalences.of_isIso (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}))
    exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hContr (-2)).2 hContr0

private theorem isEquivalenceEdge_of_isFinal {C : SSet.{v}} [C.Quasicategory]
    (e : (Δ[1] : SSet.{v}) ⟶ C)
    (h0 : LeanFormalizations.Quasicategories.IsFinal C (C.δ 1 (SSet.yonedaEquiv e)))
    (h1 : LeanFormalizations.Quasicategories.IsFinal C (C.δ 0 (SSet.yonedaEquiv e))) :
    IsEquivalenceEdge e := by
  let a := SSet.Edge.mk' (SSet.yonedaEquiv e)
  change IsIso (HomotopyCategory.homMk a)
  have hSubHom : ∀ (z : C _⦋0⦌), LeanFormalizations.Quasicategories.IsFinal C z →
      ∀ (y : C.HomotopyCategory), Subsingleton (y ⟶ HomotopyCategory.mk z) := fun z hz y ↦ by
    obtain ⟨y₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    have hTr := (isTruncatedObject_neg_two_iff_isFinal z).2 hz y₀
    have : Subsingleton (π₀ (rightMappingSpace y₀ z)) := by
      let : (rightMappingSpace y₀ z).KanComplex := rightMappingSpace_kanComplex y₀ z
      have hTop : Subsingleton (ZerothHomotopy |(rightMappingSpace y₀ z)|) := by
        simp only [IsHomotopyTruncated, le_refl, ↓reduceIte] at hTr
        exact hTr.1.injective.subsingleton
      exact (realizationComponentEquiv _).subsingleton
    exact (HigherToposTheory.HomotopyVsCohomologicalDim.rightMappingComponentsEquiv y₀ z).symm.subsingleton
  have hExHom : ∀ (z : C _⦋0⦌), LeanFormalizations.Quasicategories.IsFinal C z →
      ∀ (y : C.HomotopyCategory), Nonempty (y ⟶ HomotopyCategory.mk z) := fun z hz y ↦ by
    obtain ⟨y₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    obtain ⟨edge, h1, h0⟩ := hz.exists_hom y₀
    exact ⟨HomotopyCategory.homMk (SSet.Edge.mk edge h1 h0)⟩
  let t0 : Limits.IsTerminal (HomotopyCategory.mk (C.δ 1 (SSet.yonedaEquiv e))) :=
    Limits.IsTerminal.ofUniqueHom (fun y ↦ (hExHom _ h0 y).some)
      (fun y m ↦ (hSubHom _ h0 y).elim m _)
  let t1 : Limits.IsTerminal (HomotopyCategory.mk (C.δ 0 (SSet.yonedaEquiv e))) :=
    Limits.IsTerminal.ofUniqueHom (fun y ↦ (hExHom _ h1 y).some)
      (fun y m ↦ (hSubHom _ h1 y).elim m _)
  have hEq : HomotopyCategory.homMk a = (t0.uniqueUpToIso t1).hom := t1.hom_ext _ _
  rw [hEq]; infer_instance

private theorem isEquivalenceEdge_of_isInitial {C : SSet.{v}} [C.Quasicategory]
    (e : (Δ[1] : SSet.{v}) ⟶ C)
    (h0 : LeanFormalizations.Quasicategories.IsInitial C (C.δ 1 (SSet.yonedaEquiv e)))
    (h1 : LeanFormalizations.Quasicategories.IsInitial C (C.δ 0 (SSet.yonedaEquiv e))) :
    IsEquivalenceEdge e := by
  let : C.op.Quasicategory := quasicategory_op
  let e' : (Δ[1] : SSet.{v}) ⟶ C.op := (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e
  have hδ := delta_yonedaEquiv_interval e
  have hδ' := delta_yonedaEquiv_interval e'
  have hOp : IsEquivalenceEdge e' := by
    apply isEquivalenceEdge_of_isFinal
    · rw [hδ'.1]
      have hEq : e'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          opObjEquiv.symm (C.δ 0 (SSet.yonedaEquiv e)) := by
        rw [hδ.2]; rfl
      rw [hEq]
      exact h1
    · rw [hδ'.2]
      have hEq : e'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          opObjEquiv.symm (C.δ 1 (SSet.yonedaEquiv e)) := by
        rw [hδ.1]; rfl
      rw [hEq]
      exact h0
  exact (isEquivalenceEdge_op_iff).1 hOp

private theorem nonempty_space_iff_of_iso {x y : spaces.{u} _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    Nonempty ((spaces.vertexEquiv x).obj _⦋0⦌) ↔ Nonempty ((spaces.vertexEquiv y).obj _⦋0⦌) := by
  have hObj (t : spaces.{u} _⦋0⦌) :
      spacesπ₀.obj (HomotopyCategory.mk t) = π₀ (spaces.vertexEquiv t).obj :=
    spacesπ₀_obj t
  constructor <;> intro h
  · have h1 : Nonempty (spacesπ₀.obj (HomotopyCategory.mk x)) :=
      (hObj x).symm ▸ (π₀.nonempty_iff _).2 h
    exact (π₀.nonempty_iff _).1 ((hObj y) ▸ h1.map (spacesπ₀.map e.hom))
  · have h1 : Nonempty (spacesπ₀.obj (HomotopyCategory.mk y)) :=
      (hObj y).symm ▸ (π₀.nonempty_iff _).2 h
    exact (π₀.nonempty_iff _).1 ((hObj x) ▸ h1.map (spacesπ₀.map e.inv))

private theorem cospanOp_evalVertex_eq_lifted (v : CospanPoset.{u}) :
    cospanOpVertex v = printedYonedaEvaluationVertex (A := cospanOpNerve.{u}) (nerveVertex (op v)) := by
  apply ULift.ext
  change cospanNerveIsoOpOp.{u}.hom.app (op ⦋0⦌) (nerveEquiv.symm v) =
    opObjEquiv.symm (nerveVertex (op v))
  apply opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  change (nerveOpIso CospanPoset.{u}).inv.app (op ⦋0⦌) (opObjEquiv.symm (nerveEquiv.symm v)) =
    nerveEquiv.symm (op v)
  rw [nerveOpIso_inv_app]
  refine CategoryTheory.Functor.ext (fun i ↦ by fin_cases i; rfl) fun _ _ _ ↦ Subsingleton.elim _ _

private theorem isTruncatedObject_presheaf_of_eval {C : SSet.{u}} (U : (presheaves C) _⦋0⦌)
    (h : ∀ s : (U1.{u}.obj C.op) _⦋0⦌,
      IsTruncatedObject (-1) ((evalAtVertex s spaces.{u}).app (op ⦋0⦌) U)) :
    IsTruncatedObject (-1) U := by
  let U' : ((ihom (U1.{u}.obj C.op)).obj spaces.{u}) _⦋0⦌ := U
  change IsTruncatedObject (-1) U'
  rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv (U1.{u}.obj C.op) spaces.{u}) U']
  apply isTruncatedObject_functionSpace_of_forall
  intro s
  have hEv := evalAtVertex_functionSpaceVertexEquiv
    ((functionSpaceVertexEquiv (U1.{u}.obj C.op) spaces.{u}).symm U') s
  rw [Equiv.apply_symm_apply] at hEv
  rw [← hEv]
  exact h s

private theorem nonempty_kanValue_iff_evalAtVertex {C : SSet.{u}}
    (U : (presheaves C) _⦋0⦌) (x : C _⦋0⦌) :
    Nonempty ((presheaves.kanValue U x).obj _⦋0⦌) ↔
      Nonempty ((spaces.vertexEquiv
        ((evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌) U)).obj _⦋0⦌) := by
  rw [presheaves.nonempty_kanValue_iff_nonempty_edge]
  have hEdgeHom : Nonempty ((presheaves C).Edge (printedYonedaVertex x) U) ↔
      Nonempty (HomotopyCategory.mk (printedYonedaVertex x) ⟶ HomotopyCategory.mk U) :=
    ⟨fun ⟨e⟩ ↦ ⟨HomotopyCategory.homMk e⟩,
      fun ⟨f⟩ ↦ let ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom f; ⟨e⟩⟩
  rw [hEdgeHom]
  obtain ⟨Y⟩ := nonempty_corepresentableBy_printedYonedaVertex (A := C) x
  exact Y.homEquiv.nonempty_congr.trans (π₀.nonempty_iff _)

private theorem iso_of_supportSieve_eq {C : SSet.{u}} {U V : (presheaves C) _⦋0⦌}
    (hU : IsTruncatedObject (-1) U) (hV : IsTruncatedObject (-1) V)
    (hSupp : presheaves.supportSieve U = presheaves.supportSieve V) :
    Nonempty (HomotopyCategory.mk U ≅ HomotopyCategory.mk V) := by
  obtain ⟨f⟩ := (presheaves.supportSieve_le_iff hU hV).1 hSupp.le
  obtain ⟨g⟩ := (presheaves.supportSieve_le_iff hV hU).1 hSupp.ge
  have hSub (W : (presheaves C) _⦋0⦌) (hW : IsTruncatedObject (-1) W) :
      Subsingleton (HomotopyCategory.mk W ⟶ HomotopyCategory.mk W) := by
    let : (rightMappingSpace W W).KanComplex := rightMappingSpace_kanComplex W W
    let : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
    have hTr := hW W
    have : Subsingleton (π₀ (rightMappingSpace W W)) := by
      rcases isHomotopyTruncated_neg_one_iff.1 hTr with hI | hC
      · exact ⟨fun a b ↦ by
          obtain ⟨v, _⟩ := π₀.mk_surjective a
          exact ((nonempty_isInitial_iff_isEmpty.1 hI).false v).elim⟩
      · have hTop : Subsingleton (ZerothHomotopy |(rightMappingSpace W W)|) := by
          have hIso0 : IsIso (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u + 1})) := by
            rw [show stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u + 1}) = 𝟙 _ from
              stdSimplex.isTerminalObj₀.hom_ext _ _]
            infer_instance
          have hContr0 : IsHomotopyTruncated (-2) (Δ[0] : SSet.{u + 1}) := by
            change IsWeaklyContractible (Δ[0] : SSet.{u + 1})
            exact simplicialGeometricWeakEquivalences.of_isIso
              (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u + 1}))
          have h2 : IsHomotopyTruncated (-2) (rightMappingSpace W W) :=
            (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hC (-2)).2 hContr0
          simp only [IsHomotopyTruncated, le_refl, ↓reduceIte] at h2
          exact h2.1.injective.subsingleton
        exact (realizationComponentEquiv _).subsingleton
    exact (HigherToposTheory.HomotopyVsCohomologicalDim.rightMappingComponentsEquiv W W).symm.subsingleton
  exact ⟨⟨f, g, (hSub U hU).elim _ _, (hSub V hV).elim _ _⟩⟩

private theorem printedYonedaVertex_cospanOp_props (w : CospanPoset.{u}) :
    IsTruncatedObject (-1) (printedYonedaVertex (A := cospanOpNerve.{u}) (nerveVertex (op w))) ∧
      ∀ v : CospanPoset.{u},
        (presheaves.supportSieve (printedYonedaVertex (A := cospanOpNerve.{u}) (nerveVertex (op w)))).obj
          (HomotopyCategory.mk (nerveVertex (op v))) ↔ w ≤ v := by
  have hTrVal : ∀ d : cospanOpNerve.{u} _⦋0⦌,
      IsTruncatedObject (-1) ((evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}).app (op ⦋0⦌)
        (printedYonedaVertex (A := cospanOpNerve.{u}) (nerveVertex (op w)))) := fun d ↦
    isTruncatedObject_value_printedYonedaVertex (C := cospanOpNerve.{u})
      (fun a b ↦ isHomotopyTruncated_neg_one_rightMappingSpace_posetOp (P := CospanPoset.{u}) a b)
      d (nerveVertex (op w))
  have hTr : IsTruncatedObject (-1)
      (printedYonedaVertex (A := cospanOpNerve.{u}) (nerveVertex (op w))) := by
    apply isTruncatedObject_presheaf_of_eval
    intro s
    obtain ⟨d, hd⟩ : ∃ d : cospanOpNerve.{u} _⦋0⦌, s = printedYonedaEvaluationVertex d :=
      ⟨opObjEquiv s.down, ULift.ext (Equiv.symm_apply_apply _ _).symm⟩
    rw [hd]
    exact hTrVal d
  refine ⟨hTr, fun v ↦ ?_⟩
  erw [presheaves.supportSieve_obj_mk, presheaves.nonempty_kanValue_iff_nonempty_edge]
  have hEdgeHom : Nonempty ((presheaves cospanOpNerve.{u}).Edge
        (printedYonedaVertex (nerveVertex (op v))) (printedYonedaVertex (nerveVertex (op w)))) ↔
      Nonempty (HomotopyCategory.mk (printedYonedaVertex (A := cospanOpNerve.{u}) (nerveVertex (op v))) ⟶
        HomotopyCategory.mk (printedYonedaVertex (A := cospanOpNerve.{u}) (nerveVertex (op w)))) :=
    ⟨fun ⟨e⟩ ↦ ⟨HomotopyCategory.homMk e⟩,
      fun ⟨f⟩ ↦ let ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom f; ⟨e⟩⟩
  rw [hEdgeHom]
  let : (U1.{u}.obj cospanOpNerve.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨hFF⟩ := (printedYonedaEmbedding_isFullyFaithful (A := cospanOpNerve.{u})).ordinary
  let uv : (U1.{u}.obj cospanOpNerve.{u}) _⦋0⦌ := ULift.up (nerveVertex (op v))
  let uw : (U1.{u}.obj cospanOpNerve.{u}) _⦋0⦌ := ULift.up (nerveVertex (op w))
  have hYonHom : Nonempty (HomotopyCategory.mk (printedYonedaVertex (A := cospanOpNerve.{u}) (nerveVertex (op v))) ⟶
        HomotopyCategory.mk (printedYonedaVertex (A := cospanOpNerve.{u}) (nerveVertex (op w)))) ↔
      Nonempty (HomotopyCategory.mk uv ⟶ HomotopyCategory.mk uw) :=
    (hFF.homEquiv (X := HomotopyCategory.mk uv) (Y := HomotopyCategory.mk uw)).symm.nonempty_congr
  rw [hYonHom]
  constructor
  · rintro ⟨f⟩
    obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom f
    let e0 : cospanOpNerve.{u}.Edge (nerveVertex (op v)) (nerveVertex (op w)) :=
      SSet.Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)
    exact leOfHom (CategoryTheory.nerve.homEquiv e0).unop
  · intro h
    let e0 : cospanOpNerve.{u}.Edge (nerveVertex (op v)) (nerveVertex (op w)) :=
      nerve.edgeMk (homOfLE h).op
    exact ⟨HomotopyCategory.homMk
      (SSet.Edge.mk (ULift.up e0.edge) (ULift.ext e0.src_eq) (ULift.ext e0.tgt_eq))⟩

private def squareCorner (i j : Fin 2) : (presheaves cospanOpNerve.{u}) _⦋0⦌ :=
  cospanRepSquare.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)

private theorem squareCorner_eval (i j : Fin 2) (v : CospanPoset.{u}) :
    (evalAtVertex (cospanOpVertex v) spaces.{u}).app (op ⦋0⦌) (squareCorner i j) =
      spaces.ofKan (if squareRepVal i j v = 0 then presheaves.emptySpace.{u} else onePointSpace.{u}) := by
  have h1 := congrArg
    (fun φ : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) _⦋0⦌ ⟶ spaces.{u} _⦋0⦌ ↦
      φ (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j))
    (NatTrans.congr_app (cospanRepSquare_evalAtVertex v) (op ⦋0⦌))
  change (evalAtVertex (cospanOpVertex v) spaces.{u}).app (op ⦋0⦌) (squareCorner i j) =
    emptyToPointInterval.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (squareRepVal i j v)) at h1
  rw [h1, emptyToPointInterval_vertex]

private theorem squareCorner_isTruncated (i j : Fin 2) :
    IsTruncatedObject (-1) (squareCorner.{u} i j) := by
  apply isTruncatedObject_presheaf_of_eval
  intro s
  obtain ⟨v, rfl⟩ : ∃ v : CospanPoset.{u}, s = cospanOpVertex v := by
    let w : cospanNerve.{u} _⦋0⦌ := cospanNerveIsoOpOp.{u}.inv.app (op ⦋0⦌) s.down
    refine ⟨nerveEquiv w, ?_⟩
    apply ULift.ext
    change s.down = cospanNerveIsoOpOp.{u}.hom.app (op ⦋0⦌) (nerveEquiv.symm (nerveEquiv w))
    rw [Equiv.symm_apply_apply nerveEquiv w]
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app cospanNerveIsoOpOp.{u}.inv_hom_id (op ⦋0⦌)) s.down).symm
  rw [squareCorner_eval]
  split_ifs
  · apply (isTruncatedObject_spaces_iff (-1) presheaves.emptySpace.{u}.obj).2
    exact isHomotopyTruncated_neg_one_iff.2 (Or.inl (nonempty_isInitial_iff_isEmpty.2 ⟨fun x ↦ x.elim⟩))
  · apply (isTruncatedObject_spaces_iff (-1) onePointSpace.{u}.obj).2
    have : IsIso (stdSimplex.isTerminalObj₀.from onePointSpace.{u}.obj) := by
      rw [show stdSimplex.isTerminalObj₀.from onePointSpace.{u}.obj =
        ((Functor.isTerminalConst _ Types.isTerminalPUnit).uniqueUpToIso stdSimplex.isTerminalObj₀).hom from
        stdSimplex.isTerminalObj₀.hom_ext _ _]
      infer_instance
    exact isHomotopyTruncated_neg_one_iff.2 (Or.inr (hasSimplicialHomotopyInverse_of_isIso _))

private theorem squareCorner_support (i j : Fin 2) (v : CospanPoset.{u}) :
    (presheaves.supportSieve (squareCorner.{u} i j)).obj (HomotopyCategory.mk (nerveVertex (op v))) ↔
      squareRepVal i j v = 1 := by
  rw [presheaves.supportSieve_obj_mk, nonempty_kanValue_iff_evalAtVertex,
    ← cospanOp_evalVertex_eq_lifted v, squareCorner_eval, spaces.vertexEquiv_ofKan]
  generalize squareRepVal i j v = r
  fin_cases r
  · simp [presheaves.emptySpace]
  · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨PUnit.unit⟩⟩

private theorem squareCorner_isos :
    Nonempty (HomotopyCategory.mk (squareCorner.{u} 0 0) ≅
      HomotopyCategory.mk (printedYonedaVertex (A := cospanOpNerve.{u}) (nerveVertex (op .top)))) ∧
    Nonempty (HomotopyCategory.mk (squareCorner.{u} 1 0) ≅
      HomotopyCategory.mk (printedYonedaVertex (A := cospanOpNerve.{u}) (nerveVertex (op .left)))) ∧
    Nonempty (HomotopyCategory.mk (squareCorner.{u} 0 1) ≅
      HomotopyCategory.mk (printedYonedaVertex (A := cospanOpNerve.{u}) (nerveVertex (op .right)))) ∧
    LeanFormalizations.Quasicategories.IsFinal (presheaves cospanOpNerve.{u}) (squareCorner.{u} 1 1) := by
  have hIsoOfSupp : ∀ (i j : Fin 2) (w : CospanPoset.{u}),
      (∀ v : CospanPoset.{u}, squareRepVal i j v = 1 ↔ w ≤ v) →
      Nonempty (HomotopyCategory.mk (squareCorner.{u} i j) ≅
        HomotopyCategory.mk (printedYonedaVertex (A := cospanOpNerve.{u}) (nerveVertex (op w)))) := by
    intro i j w hiff
    have hSupp : presheaves.supportSieve (squareCorner.{u} i j) =
        presheaves.supportSieve (printedYonedaVertex (A := cospanOpNerve.{u}) (nerveVertex (op w))) := by
      apply InfinitySieve.ext; intro c
      obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective c
      obtain ⟨v, rfl⟩ : ∃ v : CospanPoset.{u}, x = nerveVertex (op v) :=
        ⟨(nerveEquiv x).unop, (Equiv.symm_apply_apply nerveEquiv x).symm⟩
      erw [squareCorner_support, (printedYonedaVertex_cospanOp_props w).2 v]
      exact hiff v
    exact iso_of_supportSieve_eq (squareCorner_isTruncated i j)
      (printedYonedaVertex_cospanOp_props w).1 hSupp
  refine ⟨hIsoOfSupp 0 0 .top fun v ↦ CospanPoset.cases v (by decide) (by decide) (by decide),
    hIsoOfSupp 1 0 .left fun v ↦ CospanPoset.cases v (by decide) (by decide) (by decide),
    hIsoOfSupp 0 1 .right fun v ↦ CospanPoset.cases v (by decide) (by decide) (by decide), ?_⟩
  apply SliceClassification.isFinal_functor_of_pointwise
  intro t
  obtain ⟨v, rfl⟩ : ∃ v : CospanPoset.{u}, t = cospanOpVertex v := by
    let w : cospanNerve.{u} _⦋0⦌ := cospanNerveIsoOpOp.{u}.inv.app (op ⦋0⦌) t.down
    refine ⟨nerveEquiv w, ?_⟩
    apply ULift.ext
    change t.down = cospanNerveIsoOpOp.{u}.hom.app (op ⦋0⦌) (nerveEquiv.symm (nerveEquiv w))
    rw [Equiv.symm_apply_apply nerveEquiv w]
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app cospanNerveIsoOpOp.{u}.inv_hom_id (op ⦋0⦌)) t.down).symm
  rw [squareCorner_eval]
  have h1 : squareRepVal 1 1 v = 1 := CospanPoset.cases v rfl rfl rfl
  rw [h1]
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  have : IsIso (stdSimplex.isTerminalObj₀.from onePointSpace.{u}.obj) := by
    rw [show stdSimplex.isTerminalObj₀.from onePointSpace.{u}.obj =
      ((Functor.isTerminalConst _ Types.isTerminalPUnit).uniqueUpToIso stdSimplex.isTerminalObj₀).hom from
      stdSimplex.isTerminalObj₀.hom_ext _ _]
    infer_instance
  exact isFinal_spaces_of_subterminal_nonempty
    ((isTruncatedObject_spaces_iff (-1) onePointSpace.{u}.obj).2
      (isHomotopyTruncated_neg_one_iff.2 (Or.inr (hasSimplicialHomotopyInverse_of_isIso _))))
    (by rw [spaces.vertexEquiv_ofKan]; exact ⟨PUnit.unit⟩)

/-- Every algebraic morphism `P(N(Vᵒᵖ)) ⟶ 𝒮_u` preserves small colimits, giving a full
subcategory inclusion `Fun^*(P(N(Vᵒᵖ)), 𝒮_u) ↪ Fun^L(P(N(Vᵒᵖ)), 𝒮_u)`. -/
private def algToColimCospan :
    (algebraicMorphisms (functorToposOp spaces.{u} cospanOpNerve.{u}) spaces.{u} : SSet.{u + 1}) ⟶
      (ColimitPreservingFunctorPresentability.colimitPreservingFunctors.{u, u + 1}
        (printedPresheaves cospanOpNerve.{u}) spaces.{u} : SSet.{u + 1}) :=
  Subcomplex.homOfLE (by
    intro d s hs v
    have hv : IsAlgebraicMorphismMap
        ((functionSpaceVertexEquiv (functorToposOp spaces.{u} cospanOpNerve.{u}) spaces.{u}).symm
          ((functorSimplicialSet (functorToposOp spaces.{u} cospanOpNerve.{u}) spaces.{u}).map v.op s)) :=
      hs v
    obtain ⟨⟨g, hAdj⟩, _⟩ := hv
    intro K _ q hq
    exact hAdj.isColimitDiagram_comp q hq)

private def toPresheavesCospan :
    (ihom (U1.{u}.obj cospanOpNerve.{u})).obj spaces.{u} ≅ presheaves cospanNerve.{u} where
  hom := (MonoidalClosed.pre (U1.{u}.map (nerveOpIso CospanPoset.{u}).inv)).app spaces.{u}
  inv := (MonoidalClosed.pre (U1.{u}.map (nerveOpIso CospanPoset.{u}).hom)).app spaces.{u}
  hom_inv_id := by
    change (MonoidalClosed.pre (U1.{u}.map (nerveOpIso CospanPoset.{u}).inv)).app spaces.{u} ≫
        (MonoidalClosed.pre (U1.{u}.map (nerveOpIso CospanPoset.{u}).hom)).app spaces.{u} = _
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← U1.{u}.map_comp,
      Iso.hom_inv_id, U1.{u}.map_id, MonoidalClosed.pre_id]; rfl
  inv_hom_id := by
    change (MonoidalClosed.pre (U1.{u}.map (nerveOpIso CospanPoset.{u}).hom)).app spaces.{u} ≫
        (MonoidalClosed.pre (U1.{u}.map (nerveOpIso CospanPoset.{u}).inv)).app spaces.{u} = _
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← U1.{u}.map_comp,
      Iso.inv_hom_id, U1.{u}.map_id, MonoidalClosed.pre_id]; rfl

/-- The composite `Fun^*(P(N(Vᵒᵖ)), 𝒮_u) ↪ Fun^L(P(N(Vᵒᵖ)), 𝒮_u) ≃ Fun(N(Vᵒᵖ)↑, 𝒮_u) ≅ P(N(V))`. -/
private def algToPresheavesCospan :
    (algebraicMorphisms (functorToposOp spaces.{u} cospanOpNerve.{u}) spaces.{u} : SSet.{u + 1}) ⟶
      presheaves cospanNerve.{u} :=
  algToColimCospan.{u} ≫
    ((ColimitPreservingFunctorPresentability.colimitPreservingFunctors.{u, u + 1}
      (printedPresheaves cospanOpNerve.{u}) spaces.{u}).ι ≫
      (MonoidalClosed.pre (printedYonedaEmbedding cospanOpNerve.{u})).app spaces.{u}) ≫
    toPresheavesCospan.{u}.hom

private theorem isFullyFaithful_algToPresheavesCospan :
    SimplicialMap.IsFullyFaithful algToPresheavesCospan.{u} := by
  let : (functorSimplicialSet (functorToposOp spaces.{u} cospanOpNerve.{u}) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (algebraicMorphisms (functorToposOp spaces.{u} cospanOpNerve.{u}) spaces.{u} :
      SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (ColimitPreservingFunctorPresentability.colimitPreservingFunctors.{u, u + 1}
      (printedPresheaves cospanOpNerve.{u}) spaces.{u} : SSet.{u + 1}).Quasicategory :=
    ColimitPreservingFunctorPresentability.colimitPreservingFunctors_quasicategory _ _
  have hAdmits : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} spaces.{u} :=
    fun {K} _ p ↦ HigherToposTheory.admitsSmallColimits_spaces p
  have hY : SSet.categoricalEquivalences
      ((ColimitPreservingFunctorPresentability.colimitPreservingFunctors.{u, u + 1}
        (printedPresheaves cospanOpNerve.{u}) spaces.{u}).ι ≫
        (MonoidalClosed.pre (printedYonedaEmbedding cospanOpNerve.{u})).app spaces.{u}) :=
    LiteralColimitPreservingPresentability.categoricalEquivalences_printedYonedaRestriction_colimitPreservingFunctors
      cospanOpNerve.{u} hAdmits
  have hYT : SSet.categoricalEquivalences
      (((ColimitPreservingFunctorPresentability.colimitPreservingFunctors.{u, u + 1}
        (printedPresheaves cospanOpNerve.{u}) spaces.{u}).ι ≫
        (MonoidalClosed.pre (printedYonedaEmbedding cospanOpNerve.{u})).app spaces.{u}) ≫
        toPresheavesCospan.{u}.hom) :=
    SSet.categoricalEquivalences.comp_mem _ _ hY (SSet.categoricalEquivalences.of_isIso _)
  have hFF2 : SimplicialMap.IsFullyFaithful
      (((ColimitPreservingFunctorPresentability.colimitPreservingFunctors.{u, u + 1}
        (printedPresheaves cospanOpNerve.{u}) spaces.{u}).ι ≫
        (MonoidalClosed.pre (printedYonedaEmbedding cospanOpNerve.{u})).app spaces.{u}) ≫
        toPresheavesCospan.{u}.hom) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hYT)).1
  have hFF1 : SimplicialMap.IsFullyFaithful algToColimCospan.{u} := by
    refine (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
      fun x y ↦ ?_
    have h1 := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
      (isFullyFaithful_fullSubcategory_ι (C := functorSimplicialSet (functorToposOp spaces.{u} cospanOpNerve.{u}) spaces.{u}) _) x y
    have h2 := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
      (isFullyFaithful_fullSubcategory_ι (C := (ihom (printedPresheaves cospanOpNerve.{u})).obj spaces.{u}) _)
      (algToColimCospan.{u}.app (op ⦋0⦌) x) (algToColimCospan.{u}.app (op ⦋0⦌) y)
    let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace (algToColimCospan.{u}.app (op ⦋0⦌) x)
        (algToColimCospan.{u}.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        ((algebraicMorphisms (functorToposOp spaces.{u} cospanOpNerve.{u}) spaces.{u}).ι.app (op ⦋0⦌) x)
        ((algebraicMorphisms (functorToposOp spaces.{u} cospanOpNerve.{u}) spaces.{u}).ι.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        ((ColimitPreservingFunctorPresentability.colimitPreservingFunctors.{u, u + 1}
          (printedPresheaves cospanOpNerve.{u}) spaces.{u}).ι.app (op ⦋0⦌)
          (algToColimCospan.{u}.app (op ⦋0⦌) x))
        ((ColimitPreservingFunctorPresentability.colimitPreservingFunctors.{u, u + 1}
          (printedPresheaves cospanOpNerve.{u}) spaces.{u}).ι.app (op ⦋0⦌)
          (algToColimCospan.{u}.app (op ⦋0⦌) y))).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have hIso1 : IsIso (toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (algebraicMorphisms _ _).ι x y)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h1
    have hIso2 : IsIso (toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap
          (ColimitPreservingFunctorPresentability.colimitPreservingFunctors.{u, u + 1}
            (printedPresheaves cospanOpNerve.{u}) spaces.{u}).ι
          (algToColimCospan.{u}.app (op ⦋0⦌) x) (algToColimCospan.{u}.app (op ⦋0⦌) y))) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h2
    have hComp : LeanFormalizations.Quasicategories.rightMappingSpaceMap algToColimCospan.{u} x y ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap
          (ColimitPreservingFunctorPresentability.colimitPreservingFunctors.{u, u + 1}
            (printedPresheaves cospanOpNerve.{u}) spaces.{u}).ι
          (algToColimCospan.{u}.app (op ⦋0⦌) x) (algToColimCospan.{u}.app (op ⦋0⦌) y) =
        LeanFormalizations.Quasicategories.rightMappingSpaceMap
          (algebraicMorphisms (functorToposOp spaces.{u} cospanOpNerve.{u}) spaces.{u}).ι x y := by
      rw [← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]; rfl
    have hCompIso : IsIso (toKanHomotopyCategory.map
          (LeanFormalizations.Quasicategories.rightMappingSpaceMap algToColimCospan.{u} x y) ≫
        toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap
          (ColimitPreservingFunctorPresentability.colimitPreservingFunctors.{u, u + 1}
            (printedPresheaves cospanOpNerve.{u}) spaces.{u}).ι
          (algToColimCospan.{u}.app (op ⦋0⦌) x) (algToColimCospan.{u}.app (op ⦋0⦌) y))) := by
      rw [← toKanHomotopyCategory.map_comp, hComp]; exact hIso1
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      (IsIso.of_isIso_comp_right
        (toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap algToColimCospan.{u} x y))
        (toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap
          (ColimitPreservingFunctorPresentability.colimitPreservingFunctors.{u, u + 1}
            (printedPresheaves cospanOpNerve.{u}) spaces.{u}).ι
          (algToColimCospan.{u}.app (op ⦋0⦌) x) (algToColimCospan.{u}.app (op ⦋0⦌) y))))
  exact SimplicialMap.IsFullyFaithful.comp hFF1 hFF2

private theorem algToPresheavesCospan_eval
    (x : (algebraicMorphisms (functorToposOp spaces.{u} cospanOpNerve.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (w : CospanPoset.{u}) :
    (evalAtVertex (printedYonedaEvaluationVertex (A := cospanNerve.{u}) (nerveVertex w)) spaces.{u}).app
        (op ⦋0⦌) (algToPresheavesCospan.{u}.app (op ⦋0⦌) x) =
      (functorSimplicialSetVertexEquiv (functorToposOp spaces.{u} cospanOpNerve.{u}) spaces.{u} x.val).app
        (op ⦋0⦌) (printedYonedaVertex (A := cospanOpNerve.{u}) (nerveVertex (op w))) := by
  let F := functorSimplicialSetVertexEquiv (functorToposOp spaces.{u} cospanOpNerve.{u}) spaces.{u} x.val
  let y : ((ihom (U1.{u}.obj cospanNerve.{u}.op)).obj spaces.{u}) _⦋0⦌ :=
    algToPresheavesCospan.{u}.app (op ⦋0⦌) x
  have h1 : (functionSpaceVertexEquiv (U1.{u}.obj cospanNerve.{u}.op) spaces.{u}).symm y =
      U1.{u}.map (nerveOpIso CospanPoset.{u}).inv ≫ printedYonedaEmbedding cospanOpNerve.{u} ≫ F := by
    apply (functionSpaceVertexEquiv (U1.{u}.obj cospanNerve.{u}.op) spaces.{u}).injective
    rw [Equiv.apply_symm_apply]
    change ((MonoidalClosed.pre (U1.{u}.map (nerveOpIso CospanPoset.{u}).inv)).app spaces.{u}).app
        (op ⦋0⦌) (((MonoidalClosed.pre (printedYonedaEmbedding cospanOpNerve.{u})).app spaces.{u}).app
          (op ⦋0⦌) x.val) = _
    have hpre : ∀ {A B : SSet.{u + 1}} (g : A ⟶ B) (z : ((ihom B).obj spaces.{u}) _⦋0⦌),
        ((MonoidalClosed.pre g).app spaces.{u}).app (op ⦋0⦌) z =
          functionSpaceVertexEquiv A spaces.{u} (g ≫ (functionSpaceVertexEquiv B spaces.{u}).symm z) := by
      intro A B g z
      obtain ⟨h, rfl⟩ := (functionSpaceVertexEquiv B spaces.{u}).surjective z
      rw [Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.symm.injective
      apply uncurry_injective
      rw [← SSet.yonedaEquiv_symm_comp, uncurry_pre_app]
      simp only [functionSpaceVertexEquiv]
      congr 1
    erw [hpre, hpre, Equiv.symm_apply_apply]
    rfl
  have hEv := evalAtVertex_functionSpaceVertexEquiv
    ((functionSpaceVertexEquiv (U1.{u}.obj cospanNerve.{u}.op) spaces.{u}).symm y)
    (printedYonedaEvaluationVertex (A := cospanNerve.{u}) (nerveVertex w))
  rw [Equiv.apply_symm_apply] at hEv
  change (evalAtVertex (printedYonedaEvaluationVertex (A := cospanNerve.{u}) (nerveVertex w)) spaces.{u}).app
    (op ⦋0⦌) y = _
  rw [hEv, h1]
  have hw : (U1.{u}.map (nerveOpIso CospanPoset.{u}).inv).app (op ⦋0⦌)
      (ULift.up (opObjEquiv.symm (nerveVertex w))) = ULift.up (nerveVertex (op w)) := by
    apply ULift.ext
    change (nerveOpIso CospanPoset.{u}).inv.app (op ⦋0⦌) (opObjEquiv.symm (nerveVertex w)) =
      nerveVertex (op w)
    erw [nerveOpIso_inv_app]
    refine CategoryTheory.Functor.ext (fun i ↦ by fin_cases i; rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  change F.app (op ⦋0⦌) ((printedYonedaEmbedding cospanOpNerve.{u}).app (op ⦋0⦌)
    ((U1.{u}.map (nerveOpIso CospanPoset.{u}).inv).app (op ⦋0⦌)
      (ULift.up (opObjEquiv.symm (nerveVertex w))))) = _
  rw [hw]

/-- **Key classification for the counterexample**: evaluating at vertices of `V = {0, 1 < 2}`
gives a categorical equivalence `(N(Vᵒᵖ)↑)ᵒᵖ ≃ Fun^*(P(N(Vᵒᵖ)), 𝒮_u)`. -/
theorem categoricalEquivalences_functorToposOpEvalAlg_cospanOp :
    SSet.categoricalEquivalences (functorToposOpEvalAlg isInfinityTopos_spaces.{u} cospanOpNerve.{u}) := by
  let A := cospanOpNerve.{u}
  let E : U1.{u}.obj A.op ⟶ (algebraicMorphisms (functorToposOp spaces.{u} A) spaces.{u} : SSet.{u + 1}) :=
    (uliftOpIso1 A).inv ≫ functorToposOpEvalAlg isInfinityTopos_spaces.{u} A
  suffices hE : SSet.categoricalEquivalences E by
    have hEq : functorToposOpEvalAlg isInfinityTopos_spaces.{u} A = (uliftOpIso1 A).hom ≫ E := by
      dsimp only [E]; rw [Iso.hom_inv_id_assoc]
    rw [hEq]
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) hE
  let Φ : U1.{u}.obj A.op ⟶ presheaves cospanNerve.{u} := E ≫ algToPresheavesCospan.{u}
  let : (U1.{u}.obj A.op).Quasicategory :=
    (quasicategory_ulift_iff A.op).2 quasicategory_op
  let : (functorSimplicialSet (functorToposOp spaces.{u} A) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (algebraicMorphisms (functorToposOp spaces.{u} A) spaces.{u} : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  -- Step 1: Identify `Φ (cospanOpVertex v)` as subterminal with support `{w | w ≤ v}`
  have hΦ_props : ∀ v : CospanPoset.{u},
      IsTruncatedObject (-1) (Φ.app (op ⦋0⦌) (cospanOpVertex v)) ∧
      ∀ w : CospanPoset.{u},
        (presheaves.supportSieve (Φ.app (op ⦋0⦌) (cospanOpVertex v))).obj
          (HomotopyCategory.mk (nerveVertex w)) ↔ w ≤ v := by
    intro v
    have hVal : ∀ w : CospanPoset.{u},
        (evalAtVertex (printedYonedaEvaluationVertex (A := cospanNerve.{u}) (nerveVertex w)) spaces.{u}).app
            (op ⦋0⦌) (Φ.app (op ⦋0⦌) (cospanOpVertex v)) =
          (evalAtVertex (printedYonedaEvaluationVertex (A := A) (nerveVertex (op v))) spaces.{u}).app
            (op ⦋0⦌) (printedYonedaVertex (A := A) (nerveVertex (op w))) := by
      intro w
      rw [show Φ.app (op ⦋0⦌) (cospanOpVertex v) =
          algToPresheavesCospan.{u}.app (op ⦋0⦌) (E.app (op ⦋0⦌) (cospanOpVertex v)) from rfl,
        algToPresheavesCospan_eval]
      have hEv : functorSimplicialSetVertexEquiv (functorToposOp spaces.{u} A) spaces.{u}
          (E.app (op ⦋0⦌) (cospanOpVertex v)).val = evalAtVertex (cospanOpVertex v) spaces.{u} := by
        apply (functionSpaceVertexEquiv (functorToposOp spaces.{u} A) spaces.{u}).injective
        erw [Equiv.apply_symm_apply]
      rw [hEv, cospanOp_evalVertex_eq_lifted v]
      rfl
    have hTr : IsTruncatedObject (-1) (Φ.app (op ⦋0⦌) (cospanOpVertex v)) := by
      apply isTruncatedObject_presheaf_of_eval
      intro s
      let t : cospanNerve.{u}.op _⦋0⦌ := s.down
      let u0 : (nerve CospanPoset.{u}) _⦋0⦌ := opObjEquiv t
      obtain ⟨w, rfl⟩ : ∃ w : CospanPoset.{u},
          s = printedYonedaEvaluationVertex (A := cospanNerve.{u}) (nerveVertex w) :=
        ⟨nerveEquiv u0,
          ULift.ext (by
            change t = opObjEquiv.symm (nerveEquiv.symm (nerveEquiv u0))
            rw [Equiv.symm_apply_apply nerveEquiv u0]
            exact (Equiv.symm_apply_apply opObjEquiv t).symm)⟩
      rw [hVal w]
      exact isTruncatedObject_value_printedYonedaVertex (C := A)
        (fun a b ↦ isHomotopyTruncated_neg_one_rightMappingSpace_posetOp (P := CospanPoset.{u}) a b)
        (nerveVertex (op v)) (nerveVertex (op w))
    refine ⟨hTr, fun w ↦ ?_⟩
    erw [presheaves.supportSieve_obj_mk, nonempty_kanValue_iff_evalAtVertex]
    rw [hVal w]
    erw [← nonempty_kanValue_iff_evalAtVertex, ← presheaves.supportSieve_obj_mk]
    exact (printedYonedaVertex_cospanOp_props w).2 v
  -- Step 2: `Φ` is fully faithful (both mapping spaces are `(-1)`-truncated with identical nonemptiness)
  have hΦ_FF : SimplicialMap.IsFullyFaithful Φ := by
    refine (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).2
      fun s₁ s₂ ↦ ?_
    obtain ⟨v₁, rfl⟩ : ∃ v₁ : CospanPoset.{u}, s₁ = cospanOpVertex v₁ := by
      let w : cospanNerve.{u} _⦋0⦌ := cospanNerveIsoOpOp.{u}.inv.app (op ⦋0⦌) s₁.down
      refine ⟨nerveEquiv w, ULift.ext ?_⟩
      change s₁.down = cospanNerveIsoOpOp.{u}.hom.app (op ⦋0⦌) (nerveEquiv.symm (nerveEquiv w))
      rw [Equiv.symm_apply_apply nerveEquiv w]
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app cospanNerveIsoOpOp.{u}.inv_hom_id (op ⦋0⦌)) s₁.down).symm
    obtain ⟨v₂, rfl⟩ : ∃ v₂ : CospanPoset.{u}, s₂ = cospanOpVertex v₂ := by
      let w : cospanNerve.{u} _⦋0⦌ := cospanNerveIsoOpOp.{u}.inv.app (op ⦋0⦌) s₂.down
      refine ⟨nerveEquiv w, ULift.ext ?_⟩
      change s₂.down = cospanNerveIsoOpOp.{u}.hom.app (op ⦋0⦌) (nerveEquiv.symm (nerveEquiv w))
      rw [Equiv.symm_apply_apply nerveEquiv w]
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app cospanNerveIsoOpOp.{u}.inv_hom_id (op ⦋0⦌)) s₂.down).symm
    let : (rightMappingSpace (cospanOpVertex v₁) (cospanOpVertex v₂)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace (Φ.app (op ⦋0⦌) (cospanOpVertex v₁))
        (Φ.app (op ⦋0⦌) (cospanOpVertex v₂))).KanComplex := rightMappingSpace_kanComplex _ _
    let eDom : U1.{u}.obj cospanNerve.{u} ≅ U1.{u}.obj A.op := U1.{u}.mapIso cospanNerveIsoOpOp.{u}
    have hDomTr : IsHomotopyTruncated (-1) (rightMappingSpace (cospanOpVertex v₁) (cospanOpVertex v₂)) := by
      let : (U1.{u}.obj cospanNerve.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
      let : (rightMappingSpace (eDom.inv.app (op ⦋0⦌) (cospanOpVertex v₁))
          (eDom.inv.app (op ⦋0⦌) (cospanOpVertex v₂))).KanComplex := rightMappingSpace_kanComplex _ _
      have hFFInv : SimplicialMap.IsFullyFaithful eDom.inv :=
        ((SimplicialMap.isGeometricEquivalence_iff _).1
          (SimplicialMap.IsCategoricalEquivalence.of_isIso eDom.inv)).1
      have hInv := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).1
        hFFInv (cospanOpVertex v₁) (cospanOpVertex v₂)
      exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hInv (-1)).2
        (IsTruncatedObject.uliftFunctor
          (fun a ↦ isHomotopyTruncated_neg_one_rightMappingSpace_poset (P := CospanPoset.{u}) a _) _)
    apply homotopyInverse_of_subterminal _ hDomTr ((hΦ_props v₂).1 _)
    intro hNe2
    let f := HigherToposTheory.HomotopyVsCohomologicalDim.rightMappingComponentsEquiv
      (Φ.app (op ⦋0⦌) (cospanOpVertex v₁)) (Φ.app (op ⦋0⦌) (cospanOpVertex v₂)) (π₀.mk hNe2.some)
    have hle : presheaves.supportSieve (Φ.app (op ⦋0⦌) (cospanOpVertex v₁)) ≤
        presheaves.supportSieve (Φ.app (op ⦋0⦌) (cospanOpVertex v₂)) :=
      (presheaves.supportSieve_le_iff (hΦ_props v₁).1 (hΦ_props v₂).1).2 ⟨f⟩
    have hv12 : v₁ ≤ v₂ := ((hΦ_props v₂).2 v₁).1 (hle _ (((hΦ_props v₁).2 v₁).2 le_rfl))
    let edge : (nerve CospanPoset.{u}).Edge (nerveVertex v₁) (nerveVertex v₂) :=
      nerve.edgeMk (homOfLE hv12)
    let edgeOp : A.op.Edge (cospanNerveIsoOpOp.{u}.hom.app (op ⦋0⦌) (nerveVertex v₁))
        (cospanNerveIsoOpOp.{u}.hom.app (op ⦋0⦌) (nerveVertex v₂)) :=
      edge.map cospanNerveIsoOpOp.{u}.hom
    let edge' : (U1.{u}.obj A.op).Edge (cospanOpVertex v₁) (cospanOpVertex v₂) :=
      SSet.Edge.mk (ULift.up edgeOp.edge) (ULift.ext edgeOp.src_eq) (ULift.ext edgeOp.tgt_eq)
    have hHom : Nonempty (HomotopyCategory.mk (cospanOpVertex v₁) ⟶ HomotopyCategory.mk (cospanOpVertex v₂)) :=
      ⟨HomotopyCategory.homMk edge'⟩
    obtain ⟨v0, _⟩ := π₀.mk_surjective
      ((HigherToposTheory.HomotopyVsCohomologicalDim.rightMappingComponentsEquiv
        (cospanOpVertex v₁) (cospanOpVertex v₂)).symm hHom.some)
    exact ⟨v0⟩
  -- Step 3: Deduce `E` is fully faithful from `Φ = E ≫ algToPresheavesCospan`
  have hE_FF : SimplicialMap.IsFullyFaithful E := by
    refine (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
      fun s₁ s₂ ↦ ?_
    have h1 := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
      hΦ_FF s₁ s₂
    have h2 := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
      isFullyFaithful_algToPresheavesCospan (E.app (op ⦋0⦌) s₁) (E.app (op ⦋0⦌) s₂)
    let : (LeanFormalizations.Quasicategories.rightMappingSpace s₁ s₂).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace (E.app (op ⦋0⦌) s₁) (E.app (op ⦋0⦌) s₂)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace (Φ.app (op ⦋0⦌) s₁)
        (Φ.app (op ⦋0⦌) s₂)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (algToPresheavesCospan.{u}.app (op ⦋0⦌) (E.app (op ⦋0⦌) s₁))
        (algToPresheavesCospan.{u}.app (op ⦋0⦌) (E.app (op ⦋0⦌) s₂))).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have hIso1 : IsIso (toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap Φ s₁ s₂)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h1
    have hIso2 : IsIso (toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap algToPresheavesCospan.{u}
          (E.app (op ⦋0⦌) s₁) (E.app (op ⦋0⦌) s₂))) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h2
    have hComp : LeanFormalizations.Quasicategories.rightMappingSpaceMap E s₁ s₂ ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap algToPresheavesCospan.{u}
          (E.app (op ⦋0⦌) s₁) (E.app (op ⦋0⦌) s₂) =
        LeanFormalizations.Quasicategories.rightMappingSpaceMap Φ s₁ s₂ :=
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp E algToPresheavesCospan.{u} s₁ s₂).symm
    have hCompIso : IsIso (toKanHomotopyCategory.map
          (LeanFormalizations.Quasicategories.rightMappingSpaceMap E s₁ s₂) ≫
        toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap
          algToPresheavesCospan.{u} (E.app (op ⦋0⦌) s₁) (E.app (op ⦋0⦌) s₂))) := by
      rw [← toKanHomotopyCategory.map_comp, hComp]; exact hIso1
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      (IsIso.of_isIso_comp_right
        (toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap E s₁ s₂))
        (toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap
          algToPresheavesCospan.{u} (E.app (op ⦋0⦌) s₁) (E.app (op ⦋0⦌) s₂))))
  -- Step 4: Essential surjectivity of `E` via `cospanRepSquare`
  have hE_ES : (SSet.mapHomotopyCategory E).EssSurj := by
    let : (functorToposOp spaces.{u} A).Quasicategory := quasicategory_ihom _ _
    refine ⟨fun Xobj ↦ ?_⟩
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective Xobj
    let F : functorToposOp spaces.{u} A ⟶ spaces.{u} :=
      functorSimplicialSetVertexEquiv (functorToposOp spaces.{u} A) spaces.{u} x.val
    have hxAlg : IsAlgebraicMorphismMap F := (mem_fullSubcategory_obj_zero _ _).1 x.property
    obtain ⟨⟨Gadj, hAdj⟩, hLex⟩ := hxAlg
    let H : (presheaves cospanNerve.{u}) _⦋0⦌ := algToPresheavesCospan.{u}.app (op ⦋0⦌) x
    -- `H` is `(-1)`-truncated because `F` is left exact and preserves `(-1)`-truncated representables
    have hLimA : ∀ ⦃K : SSet.{u + 1}⦄, K.Finite → ∀ p : K ⟶ presheaves A, ∃ c, IsInfinityLimit p c := by
      intro K hK p
      let : K.Finite := hK
      let : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
      obtain ⟨c, hc, hLim⟩ := (exists_limitAndColimitDiagrams_presheaves p).1
      exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩,
        (isInfinityLimit_iff_isLimitDiagram _ _).2 (by simpa only [Equiv.apply_symm_apply] using hLim)⟩
    have hH_tr : IsTruncatedObject (-1) H := by
      apply isTruncatedObject_presheaf_of_eval
      intro s
      let t : cospanNerve.{u}.op _⦋0⦌ := s.down
      let u0 : (nerve CospanPoset.{u}) _⦋0⦌ := opObjEquiv t
      obtain ⟨w, rfl⟩ : ∃ w : CospanPoset.{u},
          s = printedYonedaEvaluationVertex (A := cospanNerve.{u}) (nerveVertex w) :=
        ⟨nerveEquiv u0,
          ULift.ext (by
            change t = opObjEquiv.symm (nerveEquiv.symm (nerveEquiv u0))
            rw [Equiv.symm_apply_apply nerveEquiv u0]
            exact (Equiv.symm_apply_apply opObjEquiv t).symm)⟩
      rw [algToPresheavesCospan_eval]
      exact hLex.isTruncatedObject_map hLimA (-1) (printedYonedaVertex_cospanOp_props w).1
    -- Apply `F` to `cospanRepSquare`: both a pullback square and a pushout square in `spaces.{u}`!
    let σF : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u} := cospanRepSquare.{u} ≫ F
    have hPbF : IsPullbackSquare σF := hLex.isPullbackSquare_comp cospanRepSquare.{u} isPullbackSquare_cospanRepSquare
    have hPoF : IsPushoutSquare σF := by
      unfold IsPushoutSquare
      change IsColimitDiagram (horn20RightConeIsoSquare.hom ≫ (cospanRepSquare.{u} ≫ F))
      erw [← Category.assoc]
      exact hAdj.isColimitDiagram_comp _ isPushoutSquare_cospanRepSquare
    obtain ⟨⟨e00⟩, ⟨e10⟩, ⟨e01⟩, hFin11⟩ := squareCorner_isos.{u}
    have hF11 : LeanFormalizations.Quasicategories.IsFinal spaces.{u}
        (F.app (op ⦋0⦌) (squareCorner.{u} 1 1)) :=
      SliceClassification.isFinal_app_of_isLeftExact hLex hFin11
    have hNeCorner : ∀ (i j : Fin 2) (w : CospanPoset.{u}),
        (HomotopyCategory.mk (squareCorner.{u} i j) ≅
          HomotopyCategory.mk (printedYonedaVertex (A := A) (nerveVertex (op w)))) →
        (Nonempty ((spaces.vertexEquiv (F.app (op ⦋0⦌) (squareCorner.{u} i j))).obj _⦋0⦌) ↔
          Nonempty ((presheaves.kanValue H (nerveVertex w)).obj _⦋0⦌)) := by
      intro i j w e
      have h1 := nonempty_space_iff_of_iso ((SSet.mapHomotopyCategory F).mapIso e)
      change Nonempty ((spaces.vertexEquiv (F.app (op ⦋0⦌) (squareCorner.{u} i j))).obj _⦋0⦌) ↔
        Nonempty ((spaces.vertexEquiv (F.app (op ⦋0⦌)
          (printedYonedaVertex (A := A) (nerveVertex (op w))))).obj _⦋0⦌) at h1
      rw [← algToPresheavesCospan_eval x w, ← nonempty_kanValue_iff_evalAtVertex] at h1
      exact h1
    have hNe00 := hNeCorner 0 0 .top e00
    have hNe10 := hNeCorner 1 0 .left e10
    have hNe01 := hNeCorner 0 1 .right e01
    have hTrCorner : ∀ i j : Fin 2, IsTruncatedObject (-1) (F.app (op ⦋0⦌) (squareCorner.{u} i j)) :=
      fun i j ↦ hLex.isTruncatedObject_map hLimA (-1) (squareCorner_isTruncated i j)
    have hδ_ι0_1 : spaces.{u}.δ 1 (SSet.yonedaEquiv (SSet.ι₀ ≫ σF)) =
        F.app (op ⦋0⦌) (squareCorner.{u} 0 0) := by
      rw [(delta_yonedaEquiv_interval (SSet.ι₀ ≫ σF)).1]
      change F.app (op ⦋0⦌) (cospanRepSquare.{u}.app (op ⦋0⦌) _) = _
      congr 2
    have hδ_ι0_0 : spaces.{u}.δ 0 (SSet.yonedaEquiv (SSet.ι₀ ≫ σF)) =
        F.app (op ⦋0⦌) (squareCorner.{u} 1 0) := by
      rw [(delta_yonedaEquiv_interval (SSet.ι₀ ≫ σF)).2]
      change F.app (op ⦋0⦌) (cospanRepSquare.{u}.app (op ⦋0⦌) _) = _
      congr 2
    have hδ_ι1_1 : spaces.{u}.δ 1 (SSet.yonedaEquiv (SSet.ι₁ ≫ σF)) =
        F.app (op ⦋0⦌) (squareCorner.{u} 0 1) := by
      rw [(delta_yonedaEquiv_interval (SSet.ι₁ ≫ σF)).1]
      change F.app (op ⦋0⦌) (cospanRepSquare.{u}.app (op ⦋0⦌) _) = _
      congr 2
    have hδ_ι1_0 : spaces.{u}.δ 0 (SSet.yonedaEquiv (SSet.ι₁ ≫ σF)) =
        F.app (op ⦋0⦌) (squareCorner.{u} 1 1) := by
      rw [(delta_yonedaEquiv_interval (SSet.ι₁ ≫ σF)).2]
      change F.app (op ⦋0⦌) (cospanRepSquare.{u}.app (op ⦋0⦌) _) = _
      congr 2
    -- Consequence 1 (from pullback): `Nonempty H(left) ∧ Nonempty H(right) → Nonempty H(top)`
    have hTopOfBoth : Nonempty ((presheaves.kanValue H (nerveVertex .left)).obj _⦋0⦌) →
        Nonempty ((presheaves.kanValue H (nerveVertex .right)).obj _⦋0⦌) →
        Nonempty ((presheaves.kanValue H (nerveVertex .top)).obj _⦋0⦌) := by
      intro hL hR
      have hEq1 : IsEquivalenceEdge (SSet.ι₁ ≫ σF) :=
        isEquivalenceEdge_of_isFinal _
          (hδ_ι1_1.symm ▸ isFinal_spaces_of_subterminal_nonempty (hTrCorner 0 1) (hNe01.2 hR))
          (hδ_ι1_0.symm ▸ hF11)
      have hEq0 : IsEquivalenceEdge (SSet.ι₀ ≫ σF) :=
        (isPullbackSquare_iff_isEquivalenceEdge_ι₀ σF hEq1).1 hPbF
      let eIso : HomotopyCategory.mk (F.app (op ⦋0⦌) (squareCorner.{u} 0 0)) ≅
          HomotopyCategory.mk (F.app (op ⦋0⦌) (squareCorner.{u} 1 0)) :=
        have : IsIso (HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.ι₀ ≫ σF)))) := hEq0
        eqToIso (congrArg HomotopyCategory.mk hδ_ι0_1.symm) ≪≫
          asIso (HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.ι₀ ≫ σF)))) ≪≫
          eqToIso (congrArg HomotopyCategory.mk hδ_ι0_0)
      exact hNe00.1 ((nonempty_space_iff_of_iso eIso).2 (hNe10.2 hL))
    -- Consequence 2 (from pushout): `Nonempty H(left) ∨ Nonempty H(right)`
    have hNotBothEmpty : ¬ (¬ Nonempty ((presheaves.kanValue H (nerveVertex .left)).obj _⦋0⦌) ∧
        ¬ Nonempty ((presheaves.kanValue H (nerveVertex .right)).obj _⦋0⦌)) := by
      rintro ⟨hNL, hNR⟩
      have hNT : ¬ Nonempty ((presheaves.kanValue H (nerveVertex .top)).obj _⦋0⦌) := fun hT ↦ by
        have hSieve := (presheaves.supportSieve H).closed
          (HomotopyCategory.homMk (nerve.edgeMk (homOfLE (Or.inr rfl : CospanPoset.left.{u} ≤ .top))))
          ((presheaves.supportSieve_obj_mk H _).2 hT)
        exact hNL ((presheaves.supportSieve_obj_mk H _).1 hSieve)
      have hEq0 : IsEquivalenceEdge (SSet.ι₀ ≫ σF) :=
        isEquivalenceEdge_of_isInitial _
          (hδ_ι0_1.symm ▸ isInitial_spaces_of_isEmpty (not_nonempty_iff.1 (fun h ↦ hNT (hNe00.1 h))))
          (hδ_ι0_0.symm ▸ isInitial_spaces_of_isEmpty (not_nonempty_iff.1 (fun h ↦ hNL (hNe10.1 h))))
      have hEq1 : IsEquivalenceEdge (SSet.ι₁ ≫ σF) :=
        (isPushoutSquare_iff_isEquivalenceEdge_ι₁ σF hEq0).1 hPoF
      let eIso : HomotopyCategory.mk (F.app (op ⦋0⦌) (squareCorner.{u} 0 1)) ≅
          HomotopyCategory.mk (F.app (op ⦋0⦌) (squareCorner.{u} 1 1)) :=
        have : IsIso (HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.ι₁ ≫ σF)))) := hEq1
        eqToIso (congrArg HomotopyCategory.mk hδ_ι1_1.symm) ≪≫
          asIso (HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.ι₁ ≫ σF)))) ≪≫
          eqToIso (congrArg HomotopyCategory.mk hδ_ι1_0)
      exact hNR (hNe01.1 ((nonempty_space_iff_of_iso eIso).2 (nonempty_vertex_of_isFinal_spaces hF11)))
    -- Consequence 3: Match `supportSieve H = supportSieve (Φ (cospanOpVertex v))` for some `v`
    have hMatch : ∃ v : CospanPoset.{u},
        presheaves.supportSieve H = presheaves.supportSieve (Φ.app (op ⦋0⦌) (cospanOpVertex v)) := by
      have hClosedL : Nonempty ((presheaves.kanValue H (nerveVertex .top)).obj _⦋0⦌) →
          Nonempty ((presheaves.kanValue H (nerveVertex .left)).obj _⦋0⦌) := fun hT ↦
        (presheaves.supportSieve_obj_mk H _).1
          ((presheaves.supportSieve H).closed
            (HomotopyCategory.homMk (nerve.edgeMk (homOfLE (Or.inr rfl : CospanPoset.left.{u} ≤ .top))))
            ((presheaves.supportSieve_obj_mk H _).2 hT))
      have hClosedR : Nonempty ((presheaves.kanValue H (nerveVertex .top)).obj _⦋0⦌) →
          Nonempty ((presheaves.kanValue H (nerveVertex .right)).obj _⦋0⦌) := fun hT ↦
        (presheaves.supportSieve_obj_mk H _).1
          ((presheaves.supportSieve H).closed
            (HomotopyCategory.homMk (nerve.edgeMk (homOfLE (Or.inr rfl : CospanPoset.right.{u} ≤ .top))))
            ((presheaves.supportSieve_obj_mk H _).2 hT))
      have hExt : ∀ v : CospanPoset.{u},
          (∀ w : CospanPoset.{u}, Nonempty ((presheaves.kanValue H (nerveVertex w)).obj _⦋0⦌) ↔ w ≤ v) →
          presheaves.supportSieve H = presheaves.supportSieve (Φ.app (op ⦋0⦌) (cospanOpVertex v)) := by
        intro v hiff
        apply InfinitySieve.ext; intro c
        obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective c
        obtain ⟨w, rfl⟩ : ∃ w : CospanPoset.{u}, y = nerveVertex w :=
          ⟨nerveEquiv y, (Equiv.symm_apply_apply nerveEquiv y).symm⟩
        erw [presheaves.supportSieve_obj_mk, (hΦ_props v).2 w]
        exact hiff w
      by_cases hL : Nonempty ((presheaves.kanValue H (nerveVertex .left)).obj _⦋0⦌)
      · by_cases hR : Nonempty ((presheaves.kanValue H (nerveVertex .right)).obj _⦋0⦌)
        · exact ⟨.top, hExt .top fun w ↦ CospanPoset.cases w
            ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hL⟩
            ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hR⟩
            ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hTopOfBoth hL hR⟩⟩
        · exact ⟨.left, hExt .left fun w ↦ CospanPoset.cases w
            ⟨fun _ ↦ le_rfl, fun _ ↦ hL⟩
            ⟨fun h ↦ (hR h).elim, fun h ↦ absurd h (by decide)⟩
            ⟨fun h ↦ (hR (hClosedR h)).elim, fun h ↦ absurd h (by decide)⟩⟩
      · by_cases hR : Nonempty ((presheaves.kanValue H (nerveVertex .right)).obj _⦋0⦌)
        · exact ⟨.right, hExt .right fun w ↦ CospanPoset.cases w
            ⟨fun h ↦ (hL h).elim, fun h ↦ absurd h (by decide)⟩
            ⟨fun _ ↦ le_rfl, fun _ ↦ hR⟩
            ⟨fun h ↦ (hL (hClosedL h)).elim, fun h ↦ absurd h (by decide)⟩⟩
        · exact (hNotBothEmpty ⟨hL, hR⟩).elim
    obtain ⟨v, hvSupp⟩ := hMatch
    obtain ⟨eH⟩ := iso_of_supportSieve_eq hH_tr (hΦ_props v).1 hvSupp
    obtain ⟨hHoFF⟩ := isFullyFaithful_algToPresheavesCospan.ordinary
    exact ⟨HomotopyCategory.mk (cospanOpVertex v), ⟨hHoFF.preimageIso eH.symm⟩⟩
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences E).1
    ((SimplicialMap.isGeometricEquivalence_iff E).2 ⟨hE_FF, hE_ES⟩)

/-! #### Step 4.3: Path-component counts (11 vs 9) and formal refutation of printed Remark 6.3.4.10 -/

private def piZeroEquivOfIso {X Y : SSet.{v}} (e : X ≅ Y) : π₀ X ≃ π₀ Y where
  toFun := mapπ₀ e.hom
  invFun := mapπ₀ e.inv
  left_inv c := by
    induction c using π₀.rec with
    | mk x =>
      change π₀.mk (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x)) = π₀.mk x
      exact congrArg π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x)
  right_inv c := by
    induction c using π₀.rec with
    | mk y =>
      change π₀.mk (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) y)) = π₀.mk y
      exact congrArg π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) y)

private def piZeroULiftEquiv (X : SSet.{v}) :
    π₀ ((SSet.uliftFunctor.{w, v}).obj X) ≃ π₀ X where
  toFun := π₀.lift (fun x ↦ π₀.mk x.down) fun _ _ e ↦
    π₀.sound (SSet.Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq))
  invFun := π₀.lift (fun x ↦ π₀.mk (ULift.up x)) fun _ _ e ↦
    π₀.sound (SSet.Edge.mk (ULift.up e.edge) (ULift.ext e.src_eq) (ULift.ext e.tgt_eq))
  left_inv c := by
    induction c using π₀.rec with
    | mk x => rfl
  right_inv c := by
    induction c using π₀.rec with
    | mk x => rfl

private def piZeroEquivOfKanHomotopyCategoryIso {X Y : SSet.{v}}
    (e : toKanHomotopyCategory.obj X ≅ toKanHomotopyCategory.obj Y) : π₀ X ≃ π₀ Y := by
  let F := Localization.lift π₀Functor simplicialGeometricWeakEquivalences_invertedBy_components
    toKanHomotopyCategory
  let fac := Localization.fac π₀Functor simplicialGeometricWeakEquivalences_invertedBy_components
    toKanHomotopyCategory
  exact ((fac.app X).symm ≪≫ F.mapIso e ≪≫ fac.app Y).toEquiv

private def piZeroEquivOfGeometricLocalizationIso {X Y : SSet.{v}}
    (e : simplicialGeometricWeakEquivalences.Q.obj X ≅ simplicialGeometricWeakEquivalences.Q.obj Y) :
    π₀ X ≃ π₀ Y := by
  let F := Localization.lift π₀Functor simplicialGeometricWeakEquivalences_invertedBy_components
    simplicialGeometricWeakEquivalences.Q
  let fac := Localization.fac π₀Functor simplicialGeometricWeakEquivalences_invertedBy_components
    simplicialGeometricWeakEquivalences.Q
  exact ((fac.app X).symm ≪≫ F.mapIso e ≪≫ fac.app Y).toEquiv

private def piZeroEquivOfSimplicialHomotopyInverse {X Y : SSet.{v}} [X.KanComplex] [Y.KanComplex]
    {f : X ⟶ Y} (hf : HasSimplicialHomotopyInverse f) : π₀ X ≃ π₀ Y :=
  Equiv.ofBijective _ (bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory f
    ((isIso_toKanHomotopyCategory_map_iff_of_kan f).2 hf))

private def piZeroEquivCoreOfCategoricalEquivalence {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    {f : X ⟶ Y} (hf : SSet.categoricalEquivalences f) :
    π₀ (equivalenceCore X : SSet.{v}) ≃ π₀ (equivalenceCore Y : SSet.{v}) := by
  let : (equivalenceCore X : SSet.{v}).KanComplex := equivalenceCore_kanComplex X
  let : (equivalenceCore Y : SSet.{v}).KanComplex := equivalenceCore_kanComplex Y
  exact piZeroEquivOfSimplicialHomotopyInverse
    (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hf)

private def piZeroEquivCoreNervePosetFunctor (P Q : Type u) [PartialOrder P] [PartialOrder Q] :
    π₀ (equivalenceCore (nerve (P ⥤ Q)) : SSet.{u}) ≃ (P →o Q) := by
  let toOrd : (P ⥤ Q) → (P →o Q) :=
    fun F ↦ ⟨F.obj, fun _ _ h ↦ leOfHom (F.map (homOfLE h))⟩
  let ofOrd : (P →o Q) → (P ⥤ Q) := fun f ↦ f.monotone.functor
  have hLeft : ∀ F : P ⥤ Q, ofOrd (toOrd F) = F := fun F ↦
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  have hRight : ∀ f : P →o Q, toOrd (ofOrd f) = f := fun _ ↦ rfl
  let toFun : π₀ (equivalenceCore (nerve (P ⥤ Q)) : SSet.{u}) → (P →o Q) :=
    π₀.lift (fun x ↦ toOrd (nerveEquiv x.val)) fun a b e ↦ by
      have hSame : π₀.mk (equivalenceCoreVertex a.val) = π₀.mk (equivalenceCoreVertex b.val) :=
        π₀.sound e
      obtain ⟨iso⟩ := (nonempty_iso_homotopyCategory_iff_π₀_equivalenceCore a.val b.val).2 hSame
      obtain ⟨eF, _⟩ := exists_edge_of_homotopyCategory_hom iso.hom
      obtain ⟨eG, _⟩ := exists_edge_of_homotopyCategory_hom iso.inv
      let α : nerveEquiv a.val ⟶ nerveEquiv b.val := CategoryTheory.nerve.homEquiv eF
      let β : nerveEquiv b.val ⟶ nerveEquiv a.val := CategoryTheory.nerve.homEquiv eG
      ext p
      exact le_antisymm (leOfHom (α.app p)) (leOfHom (β.app p))
  let invFun : (P →o Q) → π₀ (equivalenceCore (nerve (P ⥤ Q)) : SSet.{u}) :=
    fun f ↦ π₀.mk (equivalenceCoreVertex (nerveVertex (ofOrd f)))
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro c
    induction c using π₀.rec with
    | mk x =>
      change π₀.mk (equivalenceCoreVertex (nerveVertex (ofOrd (toOrd (nerveEquiv x.val))))) = π₀.mk x
      rw [hLeft]
      change π₀.mk (equivalenceCoreVertex (nerveEquiv.symm (nerveEquiv x.val))) = π₀.mk x
      erw [Equiv.symm_apply_apply]
      rfl
  · intro f
    change toOrd (nerveEquiv (nerveEquiv.symm (ofOrd f))) = f
    rw [Equiv.apply_symm_apply]
    exact hRight f

private theorem exists_geometricMorphisms_spaces_cospanEquiv :
    ∃ (Φ₁ : U1.{u}.obj cospanNerve.{u} ⟶ (algebraicMorphisms (functorTopos spaces.{u} cospanNerve.{u}) spaces.{u} : SSet.{u + 1}))
      (Φ₂ : (algebraicMorphisms (functorTopos spaces.{u} cospanNerve.{u}) spaces.{u} : SSet.{u + 1}) ⟶
        (geometricMorphisms spaces.{u} (functorTopos spaces.{u} cospanNerve.{u}) : SSet.{u + 1}).op),
      SSet.categoricalEquivalences Φ₁ ∧ SSet.categoricalEquivalences Φ₂ := by
  let Y := functorTopos spaces.{u} cospanNerve.{u}
  let P := functorToposOp spaces.{u} cospanOpNerve.{u}
  let : Y.Quasicategory := (isInfinityTopos_functorTopos_cospan.{u}).quasicategory
  let : P.Quasicategory := quasicategory_ihom _ _
  let eYP : Y ≅ P := functorToposCospanIsoPresheaves.{u}
  let ePre : (ihom P).obj spaces.{u} ≅ (ihom Y).obj spaces.{u} :=
    { hom := (MonoidalClosed.pre eYP.hom).app spaces.{u}
      inv := (MonoidalClosed.pre eYP.inv).app spaces.{u}
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id, MonoidalClosed.pre_id]; rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id, MonoidalClosed.pre_id]; rfl }
  have hAdjIso : ∀ {A B : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory] (e : A ≅ B),
      IsQuasicategoryLeftAdjoint e.hom e.inv := fun e ↦
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [e.hom_inv_id]; exact AreHomotopic.refl _)
      (by rw [e.inv_hom_id]; exact AreHomotopic.refl _)
  have hPreMem : ∀ (x : (algebraicMorphisms P spaces.{u} : SSet.{u + 1}) _⦋0⦌),
      IsAlgebraicMorphismMap ((functionSpaceVertexEquiv Y spaces.{u}).symm
        (ePre.hom.app (op ⦋0⦌) x.val)) := by
    intro x
    have hx : IsAlgebraicMorphismMap ((functionSpaceVertexEquiv P spaces.{u}).symm x.val) :=
      (mem_fullSubcategory_obj_zero _ _).1 x.property
    have hEq : (functionSpaceVertexEquiv Y spaces.{u}).symm (ePre.hom.app (op ⦋0⦌) x.val) =
        eYP.hom ≫ (functionSpaceVertexEquiv P spaces.{u}).symm x.val := by
      apply (functionSpaceVertexEquiv Y spaces.{u}).injective
      rw [Equiv.apply_symm_apply]
      obtain ⟨h, hh⟩ := (functionSpaceVertexEquiv P spaces.{u}).surjective x.val
      rw [← hh, Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.symm.injective
      apply uncurry_injective
      rw [← SSet.yonedaEquiv_symm_comp, uncurry_pre_app]
      simp only [functionSpaceVertexEquiv]
      congr 1
    rw [hEq]
    obtain ⟨⟨g, hadj⟩, hlex⟩ := hx
    exact ⟨⟨g ≫ eYP.inv, isQuasicategoryLeftAdjoint_comp _ _ _ _ (hAdjIso eYP) hadj⟩,
      (isLeftExact_of_isIso eYP.hom).comp hlex⟩
  have hPreInvMem : ∀ (y : (algebraicMorphisms Y spaces.{u} : SSet.{u + 1}) _⦋0⦌),
      IsAlgebraicMorphismMap ((functionSpaceVertexEquiv P spaces.{u}).symm
        (ePre.inv.app (op ⦋0⦌) y.val)) := by
    intro y
    have hy : IsAlgebraicMorphismMap ((functionSpaceVertexEquiv Y spaces.{u}).symm y.val) :=
      (mem_fullSubcategory_obj_zero _ _).1 y.property
    have hEq : (functionSpaceVertexEquiv P spaces.{u}).symm (ePre.inv.app (op ⦋0⦌) y.val) =
        eYP.inv ≫ (functionSpaceVertexEquiv Y spaces.{u}).symm y.val := by
      apply (functionSpaceVertexEquiv P spaces.{u}).injective
      rw [Equiv.apply_symm_apply]
      obtain ⟨h, hh⟩ := (functionSpaceVertexEquiv Y spaces.{u}).surjective y.val
      rw [← hh, Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.symm.injective
      apply uncurry_injective
      rw [← SSet.yonedaEquiv_symm_comp, uncurry_pre_app]
      simp only [functionSpaceVertexEquiv]
      congr 1
    rw [hEq]
    obtain ⟨⟨g, hadj⟩, hlex⟩ := hy
    exact ⟨⟨g ≫ eYP.hom, isQuasicategoryLeftAdjoint_comp _ _ _ _ (hAdjIso eYP.symm) hadj⟩,
      (isLeftExact_of_isIso eYP.inv).comp hlex⟩
  let eAlg : (algebraicMorphisms P spaces.{u} : SSet.{u + 1}) ≅
      (algebraicMorphisms Y spaces.{u} : SSet.{u + 1}) :=
    { hom := Subcomplex.lift ((algebraicMorphisms P spaces.{u}).ι ≫ ePre.hom)
        (range_le_fullSubcategory_of_vertices _ _ fun x ↦ hPreMem x)
      inv := Subcomplex.lift ((algebraicMorphisms Y spaces.{u}).ι ≫ ePre.inv)
        (range_le_fullSubcategory_of_vertices _ _ fun y ↦ hPreInvMem y)
      hom_inv_id := (cancel_mono (algebraicMorphisms P spaces.{u}).ι).1 (by
        erw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
          Category.assoc, ePre.hom_inv_id, Category.comp_id])
      inv_hom_id := (cancel_mono (algebraicMorphisms Y spaces.{u}).ι).1 (by
        erw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
          Category.assoc, ePre.inv_hom_id, Category.comp_id]) }
  let Φ₁ := U1.{u}.map cospanNerveIsoOpOp.{u}.hom ≫ (uliftOpIso1 cospanOpNerve.{u}).inv ≫
    functorToposOpEvalAlg isInfinityTopos_spaces.{u} cospanOpNerve.{u} ≫ eAlg.hom
  have : IsIso eAlg.hom := Iso.isIso_hom eAlg
  have hΦ₁ : SSet.categoricalEquivalences Φ₁ :=
    SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _
          categoricalEquivalences_functorToposOpEvalAlg_cospanOp.{u}
          (SSet.categoricalEquivalences.of_isIso _)))
  obtain ⟨Φ₂, hΦ₂⟩ := exists_algebraicToGeometricEquivalence spaces.{u} Y
  exact ⟨Φ₁, Φ₂, hΦ₁, hΦ₂⟩

/-- **Path-component equivalence for `Fun_*(𝒮_u, Fun(N(V), 𝒮_u))` vs `N(Vᵒᵖ)`**:
for any small quasicategory `D`, the maximal Kan subcomplex of `Fun(D↑, Fun_*(𝒮_u, Fun(N(V), 𝒮_u)))`
has the same `π₀` as `equivalenceCore (Fun(D, N(Vᵒᵖ)))`. -/
private theorem nonempty_piZero_fun_geometricMorphisms_cospan_equiv
    (D : SSet.{u}) [D.Quasicategory] :
    Nonempty (π₀ (equivalenceCore ((ihom (U1.{u}.obj D)).obj
        (geometricMorphisms spaces.{u} (functorTopos spaces.{u} cospanNerve.{u}) : SSet.{u + 1})) :
        SSet.{u + 1}) ≃
      π₀ (equivalenceCore ((ihom D).obj cospanOpNerve.{u}) : SSet.{u})) := by
  let Y := functorTopos spaces.{u} cospanNerve.{u}
  let : Y.Quasicategory := (isInfinityTopos_functorTopos_cospan.{u}).quasicategory
  let : (geometricMorphisms spaces.{u} Y : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (functorSimplicialSet Y spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (algebraicMorphisms Y spaces.{u} : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (U1.{u}.obj cospanNerve.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (U1.{u}.obj cospanOpNerve.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (U1.{u}.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  let : (geometricMorphisms spaces.{u} Y : SSet.{u + 1}).op.Quasicategory := quasicategory_op
  obtain ⟨Φ₁, Φ₂, hΦ₁, hΦ₂⟩ := exists_geometricMorphisms_spaces_cospanEquiv.{u}
  let Ψ : U1.{u}.obj cospanNerve.{u} ⟶ (geometricMorphisms spaces.{u} Y : SSet.{u + 1}).op :=
    Φ₁ ≫ Φ₂
  have hΨ : SSet.categoricalEquivalences Ψ := SSet.categoricalEquivalences.comp_mem _ _ hΦ₁ hΦ₂
  have hΨOp : SSet.categoricalEquivalences (SSet.opFunctor.map Ψ) :=
    (categoricalEquivalences_op_iff Ψ).2 hΨ
  let eUliftOp : U1.{u}.obj cospanNerve.{u}.op ≅ (U1.{u}.obj cospanNerve.{u}).op :=
    { hom := { app := fun _ ↦ TypeCat.ofHom fun x ↦ x, naturality := fun _ _ _ ↦ rfl }
      inv := { app := fun _ ↦ TypeCat.ofHom fun x ↦ x, naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let e1 : U1.{u}.obj cospanOpNerve.{u} ≅ (U1.{u}.obj cospanNerve.{u}).op :=
    U1.{u}.mapIso (nerveOpIso CospanPoset.{u}) ≪≫ eUliftOp
  let Ψ' : U1.{u}.obj cospanOpNerve.{u} ⟶ (geometricMorphisms spaces.{u} Y : SSet.{u + 1}) :=
    e1.hom ≫ SSet.opFunctor.map Ψ ≫ (SSet.opFunctorCompOpFunctorIso.app _).hom
  have : IsIso e1.hom := Iso.isIso_hom e1
  have hΨ' : SSet.categoricalEquivalences Ψ' :=
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hΨOp (SSet.categoricalEquivalences.of_isIso _))
  have hTFAE := categoricalEquivalence_functorSpaces_tfae Ψ'
  have hFun : SSet.categoricalEquivalences ((ihom (U1.{u}.obj D)).map Ψ') :=
    ((hTFAE.out 1 2
      (a := SimplicialMap.IsCategoricalEquivalence Ψ')
      (b := ∀ T : SSet.{u + 1}, SimplicialMap.IsCategoricalEquivalence ((ihom T).map Ψ'))
      rfl rfl).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hΨ')
      (U1.{u}.obj D)).categoricalEquivalences
  let eExp : U1.{u}.obj ((ihom D).obj cospanOpNerve.{u}) ≅
      (ihom (U1.{u}.obj D)).obj (U1.{u}.obj cospanOpNerve.{u}) :=
    @asIso _ _ _ _ (simplicialULiftExpComparison.{u, u + 1} D cospanOpNerve.{u})
      (isIso_simplicialULiftExpComparison.{u, u + 1} D cospanOpNerve.{u})
  let : ((ihom (U1.{u}.obj D)).obj (U1.{u}.obj cospanOpNerve.{u})).Quasicategory :=
    quasicategory_ihom _ _
  let : ((ihom (U1.{u}.obj D)).obj (geometricMorphisms spaces.{u} Y : SSet.{u + 1})).Quasicategory :=
    quasicategory_ihom _ _
  let : ((ihom D).obj cospanOpNerve.{u}).Quasicategory := quasicategory_ihom _ _
  let eq1 := (piZeroEquivCoreOfCategoricalEquivalence hFun).symm
  let eq2 := piZeroEquivOfIso (equivalenceCoreFunctor.mapIso eExp.symm)
  let eq3 := piZeroEquivOfIso (uliftEquivalenceCoreIso ((ihom D).obj cospanOpNerve.{u}))
  let eq4 := piZeroULiftEquiv.{u, u + 1} (equivalenceCore ((ihom D).obj cospanOpNerve.{u}) : SSet.{u})
  exact ⟨eq1.trans (eq2.trans (eq3.trans eq4))⟩

/-- **Exact `π₀` cardinality of the printed corepresenter mapping space**:
`π₀ (Map_{RTop}(Fun(N(V), 𝒮_u), Fun(N(V), 𝒮_u)))` is in bijection with `CospanPoset →o CospanPoset`,
hence has cardinality **11**. -/
theorem nonempty_piZero_printedCorep_cospan_equiv :
    Nonempty (π₀ (cospanFunctorToposObj.{u} ⟶[SSet.{u + 2}] cospanFunctorToposObj.{u}) ≃
      (CospanPoset.{0} →o CospanPoset.{0})) := by
  let Y := functorTopos spaces.{u} cospanNerve.{u}
  let P := functorToposOp spaces.{u} cospanOpNerve.{u}
  let : Y.Quasicategory := (isInfinityTopos_functorTopos_cospan.{u}).quasicategory
  let : P.Quasicategory := (isInfinityTopos_functorToposOp isInfinityTopos_spaces cospanOpNerve.{u}).quasicategory
  let eYP : Y ≅ P := functorToposCospanIsoPresheaves.{u}
  let ePre : (ihom P).obj Y ≅ (ihom Y).obj Y :=
    { hom := (MonoidalClosed.pre eYP.hom).app Y
      inv := (MonoidalClosed.pre eYP.inv).app Y
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id, MonoidalClosed.pre_id]; rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id, MonoidalClosed.pre_id]; rfl }
  have hAdjIso : ∀ {A B : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory] (e : A ≅ B),
      IsQuasicategoryLeftAdjoint e.hom e.inv := fun e ↦
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [e.hom_inv_id]; exact AreHomotopic.refl _)
      (by rw [e.inv_hom_id]; exact AreHomotopic.refl _)
  have hMem : ∀ (x : (geometricMorphisms P Y : SSet.{u + 1}) _⦋0⦌),
      IsGeometricMorphism ((functionSpaceVertexEquiv Y Y).symm (ePre.hom.app (op ⦋0⦌) x.val)) := by
    intro x
    have hx : IsGeometricMorphism ((functionSpaceVertexEquiv P Y).symm x.val) :=
      (mem_fullSubcategory_obj_zero _ _).1 x.property
    have hEq : (functionSpaceVertexEquiv Y Y).symm (ePre.hom.app (op ⦋0⦌) x.val) =
        eYP.hom ≫ (functionSpaceVertexEquiv P Y).symm x.val := by
      apply (functionSpaceVertexEquiv Y Y).injective
      rw [Equiv.apply_symm_apply]
      obtain ⟨h, hh⟩ := (functionSpaceVertexEquiv P Y).surjective x.val
      rw [← hh, Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.symm.injective
      apply uncurry_injective
      rw [← SSet.yonedaEquiv_symm_comp, uncurry_pre_app]
      simp only [functionSpaceVertexEquiv]
      congr 1
    rw [hEq]
    exact RTopPullbacks.isGeometricMorphism_comp
      ⟨eYP.inv, hAdjIso eYP.symm, isLeftExact_of_isIso eYP.inv⟩ hx
  have hInvMem : ∀ (y : (geometricMorphisms Y Y : SSet.{u + 1}) _⦋0⦌),
      IsGeometricMorphism ((functionSpaceVertexEquiv P Y).symm (ePre.inv.app (op ⦋0⦌) y.val)) := by
    intro y
    have hy : IsGeometricMorphism ((functionSpaceVertexEquiv Y Y).symm y.val) :=
      (mem_fullSubcategory_obj_zero _ _).1 y.property
    have hEq : (functionSpaceVertexEquiv P Y).symm (ePre.inv.app (op ⦋0⦌) y.val) =
        eYP.inv ≫ (functionSpaceVertexEquiv Y Y).symm y.val := by
      apply (functionSpaceVertexEquiv P Y).injective
      rw [Equiv.apply_symm_apply]
      obtain ⟨h, hh⟩ := (functionSpaceVertexEquiv Y Y).surjective y.val
      rw [← hh, Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.symm.injective
      apply uncurry_injective
      rw [← SSet.yonedaEquiv_symm_comp, uncurry_pre_app]
      simp only [functionSpaceVertexEquiv]
      congr 1
    rw [hEq]
    exact RTopPullbacks.isGeometricMorphism_comp
      ⟨eYP.hom, hAdjIso eYP, isLeftExact_of_isIso eYP.hom⟩ hy
  let eGeo : (geometricMorphisms P Y : SSet.{u + 1}) ≅ (geometricMorphisms Y Y : SSet.{u + 1}) :=
    { hom := Subcomplex.lift ((geometricMorphisms P Y).ι ≫ ePre.hom)
        (range_le_fullSubcategory_of_vertices _ _ fun x ↦ hMem x)
      inv := Subcomplex.lift ((geometricMorphisms Y Y).ι ≫ ePre.inv)
        (range_le_fullSubcategory_of_vertices _ _ fun y ↦ hInvMem y)
      hom_inv_id := (cancel_mono (geometricMorphisms P Y).ι).1 (by
        erw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
          Category.assoc, ePre.hom_inv_id, Category.comp_id])
      inv_hom_id := (cancel_mono (geometricMorphisms Y Y).ι).1 (by
        erw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
          Category.assoc, ePre.inv_hom_id, Category.comp_id]) }
  obtain ⟨r, hr⟩ := exists_functorToposOpRightMate isInfinityTopos_spaces cospanOpNerve.{u}
  have hPreCat := hr isInfinityTopos_functorTopos_cospan.{u}
  let : (geometricMorphisms P Y : SSet.{u + 1}).Quasicategory := geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms Y Y : SSet.{u + 1}).Quasicategory := geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms spaces.{u} Y : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (functorSimplicialSet (U1.{u}.obj cospanOpNerve.{u})
      (geometricMorphisms spaces.{u} Y : SSet.{u + 1})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨eqFun⟩ := nonempty_piZero_fun_geometricMorphisms_cospan_equiv.{u} cospanOpNerve.{u}
  let eDualNerve : nerve (OrderDual CospanPoset.{u}) ≅ cospanOpNerve.{u} :=
    { hom := nerveMap (orderDualOpEquiv CospanPoset.{u}).functor
      inv := nerveMap (orderDualOpEquiv CospanPoset.{u}).inverse
      hom_inv_id := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
      inv_hom_id := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _ }
  let ePreDual : (ihom cospanOpNerve.{u}).obj cospanOpNerve.{u} ≅
      (ihom (nerve (OrderDual CospanPoset.{u}))).obj cospanOpNerve.{u} :=
    { hom := (MonoidalClosed.pre eDualNerve.hom).app cospanOpNerve.{u}
      inv := (MonoidalClosed.pre eDualNerve.inv).app cospanOpNerve.{u}
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id, MonoidalClosed.pre_id]; rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id, MonoidalClosed.pre_id]; rfl }
  let eIhomDual : (ihom cospanOpNerve.{u}).obj cospanOpNerve.{u} ≅
      nerve (OrderDual CospanPoset.{u} ⥤ OrderDual CospanPoset.{u}) :=
    ePreDual ≪≫
      (ihom (nerve (OrderDual CospanPoset.{u}))).mapIso eDualNerve.symm ≪≫
      (nerveFunctorCategoryIso (OrderDual CospanPoset.{u}) (OrderDual CospanPoset.{u})).symm
  let eqOrdDual : (OrderDual CospanPoset.{u} →o OrderDual CospanPoset.{u}) ≃
      (CospanPoset.{0} →o CospanPoset.{0}) :=
    { toFun := fun f ↦
        ⟨fun x ↦ CospanPoset.downOrderIso.{u} (OrderDual.ofDual (f (OrderDual.toDual (CospanPoset.downOrderIso.{u}.symm x)))),
          fun a b h ↦ CospanPoset.downOrderIso.{u}.monotone
            (OrderDual.ofDual_le_ofDual.2 (f.monotone (OrderDual.toDual_le_toDual.2
              (CospanPoset.downOrderIso.{u}.symm.monotone h))))⟩
      invFun := fun g ↦
        ⟨fun x ↦ OrderDual.toDual (CospanPoset.downOrderIso.{u}.symm (g (CospanPoset.downOrderIso.{u} (OrderDual.ofDual x)))),
          fun a b h ↦ OrderDual.toDual_le_toDual.2
            (CospanPoset.downOrderIso.{u}.symm.monotone (g.monotone
              (CospanPoset.downOrderIso.{u}.monotone (OrderDual.ofDual_le_ofDual.2 h))))⟩
      left_inv := fun _ ↦ by ext x; rfl
      right_inv := fun _ ↦ by ext x; rfl }
  refine ⟨(piZeroEquivOfIso (rTopHomIso cospanFunctorToposObj.{u} cospanFunctorToposObj.{u})).trans
    ((piZeroULiftEquiv.{u + 1, u + 2} _).trans
      ((piZeroEquivOfIso (equivalenceCoreFunctor.mapIso eGeo.symm)).trans
        ((piZeroEquivCoreOfCategoricalEquivalence hPreCat).trans
          (eqFun.trans
            ((piZeroEquivOfIso (equivalenceCoreFunctor.mapIso eIhomDual)).trans
              ((piZeroEquivCoreNervePosetFunctor (OrderDual CospanPoset.{u}) (OrderDual CospanPoset.{u})).trans
                eqOrdDual))))))⟩

/-- **Exact `π₀` cardinality of `(e_{N(V)} ∘ θ_{𝒮_u})(Fun(N(V), 𝒮_u))`**:
`π₀ (Map_{Cat̂_∞}(N(V)↑, Fun_*(𝒮_u, Fun(N(V), 𝒮_u))))` is in bijection with
`CospanPoset →o OrderDual CospanPoset`, hence has cardinality **9**. -/
theorem nonempty_piZero_thetaEval_cospan_equiv :
    Nonempty (π₀ (smallCatObj cospanNerve.{u} ⟶[SSet.{u + 2}]
        thetaSimplicialObj spaces.{u} cospanFunctorToposObj.{u}) ≃
      (CospanPoset.{0} →o OrderDual CospanPoset.{0})) := by
  let Y := functorTopos spaces.{u} cospanNerve.{u}
  let : Y.Quasicategory := (isInfinityTopos_functorTopos_cospan.{u}).quasicategory
  let : (geometricMorphisms spaces.{u} Y : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  obtain ⟨eqFun⟩ := nonempty_piZero_fun_geometricMorphisms_cospan_equiv.{u} cospanNerve.{u}
  let eDualNerve : nerve (OrderDual CospanPoset.{u}) ≅ cospanOpNerve.{u} :=
    { hom := nerveMap (orderDualOpEquiv CospanPoset.{u}).functor
      inv := nerveMap (orderDualOpEquiv CospanPoset.{u}).inverse
      hom_inv_id := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
      inv_hom_id := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _ }
  let eIhomDual : (ihom cospanNerve.{u}).obj cospanOpNerve.{u} ≅
      nerve (CospanPoset.{u} ⥤ OrderDual CospanPoset.{u}) :=
    (ihom cospanNerve.{u}).mapIso eDualNerve.symm ≪≫
      (nerveFunctorCategoryIso CospanPoset.{u} (OrderDual CospanPoset.{u})).symm
  let eqOrd : (CospanPoset.{u} →o OrderDual CospanPoset.{u}) ≃
      (CospanPoset.{0} →o OrderDual CospanPoset.{0}) :=
    { toFun := fun f ↦
        ⟨fun x ↦ OrderDual.toDual (CospanPoset.downOrderIso.{u} (OrderDual.ofDual (f (CospanPoset.downOrderIso.{u}.symm x)))),
          fun a b h ↦ OrderDual.toDual_le_toDual.2
            (CospanPoset.downOrderIso.{u}.monotone
              (OrderDual.ofDual_le_ofDual.2 (f.monotone (CospanPoset.downOrderIso.{u}.symm.monotone h))))⟩
      invFun := fun g ↦
        ⟨fun x ↦ OrderDual.toDual (CospanPoset.downOrderIso.{u}.symm (OrderDual.ofDual (g (CospanPoset.downOrderIso.{u} x)))),
          fun a b h ↦ OrderDual.toDual_le_toDual.2
            (CospanPoset.downOrderIso.{u}.symm.monotone
              (OrderDual.ofDual_le_ofDual.2 (g.monotone (CospanPoset.downOrderIso.{u}.monotone h))))⟩
      left_inv := fun _ ↦ by ext x; rfl
      right_inv := fun _ ↦ by ext x; rfl }
  refine ⟨(piZeroEquivOfIso (catInfinity.homIsoULiftEquivalenceCore
      (smallCatObj cospanNerve.{u}) (thetaSimplicialObj spaces.{u} cospanFunctorToposObj.{u}))).trans
    ((piZeroULiftEquiv.{u + 1, u + 2} _).trans
      (eqFun.trans
        ((piZeroEquivOfIso (equivalenceCoreFunctor.mapIso eIhomDual)).trans
          ((piZeroEquivCoreNervePosetFunctor CospanPoset.{u} (OrderDual CospanPoset.{u})).trans
            eqOrd))))⟩

/-- **Exact cardinality of `π₀` of the printed corepresenter mapping space is 11**. -/
theorem natCard_piZero_printedCorep_cospan :
    Nat.card (π₀ (cospanFunctorToposObj.{u} ⟶[SSet.{u + 2}] cospanFunctorToposObj.{u})) = 11 := by
  obtain ⟨e⟩ := nonempty_piZero_printedCorep_cospan_equiv.{u}
  rw [Nat.card_congr e, CospanPoset.card_orderHom_self]

/-- **Exact cardinality of `π₀` of the `(e_{N(V)} ∘ θ_{𝒮_u})(Fun(N(V), 𝒮_u))` mapping space is 9**. -/
theorem natCard_piZero_thetaEval_cospan :
    Nat.card (π₀ (smallCatObj cospanNerve.{u} ⟶[SSet.{u + 2}]
      thetaSimplicialObj spaces.{u} cospanFunctorToposObj.{u})) = 9 := by
  obtain ⟨e⟩ := nonempty_piZero_thetaEval_cospan_equiv.{u}
  rw [Nat.card_congr e, CospanPoset.card_orderHom_op]

/-- **Refutation of printed HTT Remark 6.3.4.10 (homotopy category of spaces level)**:
the mapping space `Map_{RTop}(Fun(N(V), 𝒮_u), Fun(N(V), 𝒮_u))` (11 components) and
`Map_{Cat̂_∞}(N(V)↑, θ_{𝒮_u}(Fun(N(V), 𝒮_u)))` (9 components) are not isomorphic in `Ho(Kan)`. -/
theorem not_iso_printedCorep_thetaEval_cospan :
    IsEmpty (toKanHomotopyCategory.obj
        (cospanFunctorToposObj.{u} ⟶[SSet.{u + 2}] cospanFunctorToposObj.{u}) ≅
      toKanHomotopyCategory.obj
        (smallCatObj cospanNerve.{u} ⟶[SSet.{u + 2}]
          thetaSimplicialObj spaces.{u} cospanFunctorToposObj.{u})) := by
  refine ⟨fun e ↦ ?_⟩
  have h11 := natCard_piZero_printedCorep_cospan.{u}
  have h9 := natCard_piZero_thetaEval_cospan.{u}
  have hEq : Nat.card (π₀ (cospanFunctorToposObj.{u} ⟶[SSet.{u + 2}] cospanFunctorToposObj.{u})) =
      Nat.card (π₀ (smallCatObj cospanNerve.{u} ⟶[SSet.{u + 2}]
        thetaSimplicialObj spaces.{u} cospanFunctorToposObj.{u})) :=
    Nat.card_congr (piZeroEquivOfKanHomotopyCategoryIso e)
  omega

/-- **Refutation of printed HTT Remark 6.3.4.10 (simplicial homotopy equivalence level)**:
no simplicial map between the printed corepresenter mapping space and the evaluation mapping space
has a simplicial homotopy inverse. -/
theorem not_hasSimplicialHomotopyInverse_printedCorep_cospan
    (f : (cospanFunctorToposObj.{u} ⟶[SSet.{u + 2}] cospanFunctorToposObj.{u}) ⟶
      (smallCatObj cospanNerve.{u} ⟶[SSet.{u + 2}]
        thetaSimplicialObj spaces.{u} cospanFunctorToposObj.{u})) :
    ¬ HasSimplicialHomotopyInverse f := by
  intro hf
  let : (cospanFunctorToposObj.{u} ⟶[SSet.{u + 2}] cospanFunctorToposObj.{u}).KanComplex :=
    kanComplex_rTopSimplicial_hom _ _
  let : (smallCatObj cospanNerve.{u} ⟶[SSet.{u + 2}]
      thetaSimplicialObj spaces.{u} cospanFunctorToposObj.{u}).KanComplex :=
    catInfinity.kanComplex_hom _ _
  have : IsIso (toKanHomotopyCategory.map f) := (isIso_toKanHomotopyCategory_map_iff_of_kan f).2 hf
  exact not_iso_printedCorep_thetaEval_cospan.{u}.false (asIso (toKanHomotopyCategory.map f))

private theorem piZero_fiber_equiv_of_zigzag {S : SSet.{v}} {P Q : Over S}
    (h : LeftFibrationCovariantZigzag P Q) (w : (Δ[0] : SSet.{v}) ⟶ S) :
    Nonempty (π₀ (pullback P.hom w) ≃ π₀ (pullback Q.hom w)) := by
  induction h with
  | refl => exact ⟨Equiv.refl _⟩
  | symm _ _ _ ih => exact ih.map Equiv.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.some.trans ih₂.some⟩
  | rel P Q h =>
    obtain ⟨hp, hq, a, ha⟩ := h
    have hG := (covariantHEquivalences_iff_geometric_vertexFibres a hp hq).1 ha w
    exact ⟨Equiv.ofBijective _ (bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory _
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hG))⟩

private def piZeroLeftToRightMapping {C : SSet.{v}} [C.Quasicategory] (x y : C _⦋0⦌) :
    π₀ (LeanFormalizations.Quasicategories.leftMappingSpace x y) ≃
      π₀ (LeanFormalizations.Quasicategories.rightMappingSpace x y) := by
  let : (LeanFormalizations.Quasicategories.leftMappingSpace x y).KanComplex :=
    leftMappingSpace_kanComplex x y
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let : (LeanFormalizations.Quasicategories.cylinderMappingFiber x y).KanComplex :=
    cylinderMappingFiber_kanComplex x y
  exact (piZeroEquivOfSimplicialHomotopyInverse
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x y)).trans
    ((piZeroEquivOfSimplicialHomotopyInverse
      (hasSimplicialHomotopyInverse_rightMappingSpaceCylinderInclusion x y)).symm.trans
      (piZeroEquivOfIso (rightMappingSpaceIso x y)))

/-- **Refutation of printed HTT Remark 6.3.4.10 (left-fibration / corepresentability level)**:
the representable left fibration `RTop_{Fun(N(V), 𝒮_u)/} ⟶ RTop` is NOT covariantly equivalent
over `RTop` to the pullback along `θ_{𝒮_u}` of `(Cat̂_∞)_{N(V)↑/} ⟶ Cat̂_∞`. -/
theorem not_leftFibrationCovariantZigzag_printedCorep_cospan :
    ¬ LeftFibrationCovariantZigzag
        (Over.mk (simplicialUndercategoryProjection
          (SSet.const (toposVertex isInfinityTopos_functorTopos_cospan.{u}) :
            (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))))
        (Over.mk (pullback.snd
          (simplicialUndercategoryProjection
            (SSet.const (catInfinity.vertexEquiv.{u + 1}.symm (smallCatObj cospanNerve.{u})) :
              (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}))
          (theta spaces.{u}))) := by
  intro hZig
  let v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ := toposVertex isInfinityTopos_functorTopos_cospan.{u}
  let c : largeCatInfinity.{u} _⦋0⦌ :=
    catInfinity.vertexEquiv.{u + 1}.symm (smallCatObj cospanNerve.{u})
  let fv : largeCatInfinity.{u} _⦋0⦌ := (theta spaces.{u}).app (op ⦋0⦌) v
  obtain ⟨eFib⟩ := piZero_fiber_equiv_of_zigzag hZig (SSet.const v)
  let : ((simplicialNerveFunctor.{u + 2}).obj rTopSimplicial.{u}).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) _ _
      (fun a b ↦ kanComplex_rTopSimplicial_hom a b)
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := ProperGeometricMorphisms.quasicategory_rTop
  let : largeCatInfinity.{u}.Quasicategory := catInfinity.quasicategory
  let eL1 : pullback (simplicialUndercategoryProjection (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})))
      (SSet.const v) ≅ LeanFormalizations.Quasicategories.leftMappingSpace v v :=
    simplicialUndercategoryPointFiberIsoLeftMappingSpace v v
  let vN : ((simplicialNerveFunctor.{u + 2}).obj rTopSimplicial.{u}) _⦋0⦌ :=
    rTopNerveIso.{u}.inv.app (op ⦋0⦌) v
  have hvN : coherentNerveVertexEquiv rTopSimplicial.{u} vN = cospanFunctorToposObj.{u} := by
    apply (coherentNerveVertexEquiv rTopSimplicial.{u}).symm.injective
    rw [Equiv.symm_apply_apply]
    have hInj : Function.Injective (rTopNerveIso.{u}.hom.app (op ⦋0⦌)) := fun a b hab ↦ by
      have ha := ConcreteCategory.congr_hom (NatTrans.congr_app rTopNerveIso.{u}.hom_inv_id (op ⦋0⦌)) a
      have hb := ConcreteCategory.congr_hom (NatTrans.congr_app rTopNerveIso.{u}.hom_inv_id (op ⦋0⦌)) b
      exact ha.symm.trans ((congrArg (rTopNerveIso.{u}.inv.app (op ⦋0⦌)) hab).trans hb)
    apply hInj
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app rTopNerveIso.{u}.inv_hom_id (op ⦋0⦌)) v
    change rTopNerveIso.{u}.hom.app (op ⦋0⦌) vN = v at h1
    rw [h1]
    apply Subtype.ext
    apply Eq.symm
    change (rTopNerveIso.{u}.hom ≫ rTop.{u}.ι).app (op ⦋0⦌) _ = (toposVertex _).val
    rw [RTopPullbacks.rTopNerveIso_hom_ι]
    apply (coherentNerveVertexEquiv catInfinitySimplicial.{u + 1}).injective
    rw [coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply]
    exact (Equiv.apply_symm_apply (coherentNerveVertexEquiv catInfinitySimplicial.{u + 1}) _).symm
  have hLMapInv : HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap rTopNerveIso.{u}.inv v v) :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso rTopNerveIso.{u}.inv)).1 v v
  let : (LeanFormalizations.Quasicategories.rightMappingSpace v v).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace vN vN).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (coherentNerveVertexEquiv rTopSimplicial.{u} vN ⟶[SSet.{u + 2}]
      coherentNerveVertexEquiv rTopSimplicial.{u} vN).KanComplex :=
    kanComplex_rTopSimplicial_hom _ _
  have hIsoL : IsIso (coherentNerveRightMappingToHom (C := rTopSimplicial.{u}) vN vN) :=
    isIso_coherentNerveRightMappingToHom vN vN
  let eqLeft : π₀ (pullback (simplicialUndercategoryProjection
      (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))) (SSet.const v)) ≃
      π₀ (cospanFunctorToposObj.{u} ⟶[SSet.{u + 2}] cospanFunctorToposObj.{u}) :=
    (piZeroEquivOfIso eL1).trans
      ((piZeroLeftToRightMapping v v).trans
        ((piZeroEquivOfSimplicialHomotopyInverse hLMapInv).trans
          ((piZeroEquivOfGeometricLocalizationIso
            (@asIso _ _ _ _ (coherentNerveRightMappingToHom (C := rTopSimplicial.{u}) vN vN) hIsoL)).trans
            (piZeroEquivOfIso (eqToIso (by rw [hvN]))))))
  let pC := simplicialUndercategoryProjection
    (SSet.const c : (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
  let eR0 : pullback (pullback.snd pC (theta spaces.{u})) (SSet.const v) ≅
      pullback pC (SSet.const fv) :=
    { hom := pullback.lift
        (pullback.fst (pullback.snd pC (theta spaces.{u})) (SSet.const v) ≫ pullback.fst pC (theta spaces.{u}))
        (pullback.snd (pullback.snd pC (theta spaces.{u})) (SSet.const v))
        (by
          rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
            Category.assoc]
          exact congrArg (pullback.snd (pullback.snd pC (theta spaces.{u})) (SSet.const v) ≫ ·)
            (SSet.const_comp (X := Δ[0]) v (theta spaces.{u})))
      inv := pullback.lift
        (pullback.lift (pullback.fst pC (SSet.const fv))
          (pullback.snd pC (SSet.const fv) ≫ SSet.const v)
          (by
            rw [pullback.condition, Category.assoc]
            exact congrArg (pullback.snd pC (SSet.const fv) ≫ ·)
              (SSet.const_comp (X := Δ[0]) v (theta spaces.{u})).symm))
        (pullback.snd pC (SSet.const fv))
        (by simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · simp
          · simp [pullback.condition]
        · simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let eR1 : pullback (simplicialUndercategoryProjection
      (SSet.const c : (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})) (SSet.const fv) ≅
      LeanFormalizations.Quasicategories.leftMappingSpace c fv :=
    simplicialUndercategoryPointFiberIsoLeftMappingSpace c fv
  have hcEq : coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} c = smallCatObj cospanNerve.{u} :=
    Equiv.apply_symm_apply _ _
  have hfvEq : coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} fv =
      thetaSimplicialObj spaces.{u} cospanFunctorToposObj.{u} := by
    change coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} ((theta spaces.{u}).app (op ⦋0⦌) v) = _
    rw [theta_app_toposVertex isInfinityTopos_functorTopos_cospan.{u}]
    exact Equiv.apply_symm_apply _ _
  let : (coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} c ⟶[SSet.{u + 2}]
      coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} fv).KanComplex :=
    catInfinity.kanComplex_hom _ _
  have hIsoR : IsIso (coherentNerveRightMappingToHom (C := catInfinitySimplicial.{u + 1}) c fv) :=
    isIso_coherentNerveRightMappingToHom c fv
  let eqRight : π₀ (pullback (pullback.snd (simplicialUndercategoryProjection
      (SSet.const c : (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})) (theta spaces.{u}))
      (SSet.const v)) ≃
      π₀ (smallCatObj cospanNerve.{u} ⟶[SSet.{u + 2}]
        thetaSimplicialObj spaces.{u} cospanFunctorToposObj.{u}) :=
    (piZeroEquivOfIso (eR0 ≪≫ eR1)).trans
      ((piZeroLeftToRightMapping c fv).trans
        ((piZeroEquivOfGeometricLocalizationIso
          (@asIso _ _ _ _ (coherentNerveRightMappingToHom (C := catInfinitySimplicial.{u + 1}) c fv) hIsoR)).trans
          (piZeroEquivOfIso (eqToIso (by rw [hcEq, hfvEq])))))
  have h11 := natCard_piZero_printedCorep_cospan.{u}
  have h9 := natCard_piZero_thetaEval_cospan.{u}
  have hEq : Nat.card (π₀ (cospanFunctorToposObj.{u} ⟶[SSet.{u + 2}] cospanFunctorToposObj.{u})) =
      Nat.card (π₀ (smallCatObj cospanNerve.{u} ⟶[SSet.{u + 2}]
        thetaSimplicialObj spaces.{u} cospanFunctorToposObj.{u})) :=
    Nat.card_congr (eqLeft.symm.trans (eFib.trans eqRight))
  omega

/-- **Universally quantified refutation of literal printed HTT Remark 6.3.4.10**:
the printed claim that for every ∞-topos `X` and small quasicategory `C`, the functor
`e_C ∘ θ_X : RTop → Cat̂_∞` is corepresented by `Fun(C, X)` is false (witnessed by
`X = 𝒮_u`, `C = N(V)` with `V = {0, 1 < 2}`, and `Y = Fun(N(V), 𝒮_u)`). -/
theorem not_printed_remark_6_3_4_10_corepresentability :
    ¬ (∀ (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X)
        (C : SSet.{u}) [C.Quasicategory] (hF : IsInfinityTopos.{u, u + 1} (functorTopos X C)),
        letI : X.Quasicategory := hX.quasicategory
        LeftFibrationCovariantZigzag
          (Over.mk (simplicialUndercategoryProjection
            (SSet.const (toposVertex hF) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))))
          (Over.mk (pullback.snd
            (simplicialUndercategoryProjection
              (SSet.const (catInfinity.vertexEquiv.{u + 1}.symm (smallCatObj C)) :
                (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}))
            (theta X)))) :=
  fun h ↦ not_leftFibrationCovariantZigzag_printedCorep_cospan.{u}
    (h spaces.{u} isInfinityTopos_spaces cospanNerve.{u} isInfinityTopos_functorTopos_cospan.{u})

end

end HigherToposTheory.FunctorToposCorepresentability

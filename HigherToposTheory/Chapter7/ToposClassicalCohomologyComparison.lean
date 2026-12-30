module

public import HigherToposTheory.Chapter6.LocalModelStructure.ConnectivityComparison
public import HigherToposTheory.Chapter6.LocalModelStructure.DiagonalFibration
public import HigherToposTheory.Chapter6.LocalModelStructure.SieveComparison
public import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesTopologicalLocalization
public import HigherToposTheory.Chapter7.AbelianSheafCohomology
public import HigherToposTheory.Chapter7.CechNerveEilenbergMacLane
public import HigherToposTheory.Chapter7.ClassicalSheafCohomologyComplete
public import HigherToposTheory.Chapter7.EilenbergMacLaneClassification
public import HigherToposTheory.Chapter7.IteratedLoopObjects
public import HigherToposTheory.Chapter7.OrdinarySiteInternalTruncation
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.LeftExact

import HigherToposTheory.Chapter1.DiagramModelStructures
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.HomotopyPullback
import HigherToposTheory.Chapter1.KanJoyalLocalization
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import HigherToposTheory.Chapter1.SimplicialOvercategories
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter2.OvercategoryChange
import HigherToposTheory.Chapter2.RightMappingSpaces
import HigherToposTheory.Chapter3.EnrichedModel.ChunkPathObject
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import HigherToposTheory.Chapter5.DiagramsIntoTruncated
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import all HigherToposTheory.Chapter5.IndOrdinaryCategories
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.SpacesEdges
import HigherToposTheory.Chapter6.DiscretePresheaves
import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.HypercompleteModelPresentation
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.LocalModelStructure.InjectivePresheafComparison
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
import HigherToposTheory.Chapter6.OriginalHemispherePresheafExactness
import HigherToposTheory.Chapter6.PullbackObjects
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter6.TruncationConnectivityDescent
import all HigherToposTheory.Chapter7.ClassicalSheafCohomologyComplete
import HigherToposTheory.Chapter7.EckmannHiltonGroupObjects
import all HigherToposTheory.Chapter7.EilenbergMacLaneClassification
import HigherToposTheory.Chapter7.HomotopyCategorySheaves
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.OrdinarySieveComparison
import all HigherToposTheory.Chapter7.OrdinarySiteInternalTruncation
import all HigherToposTheory.Chapter7.OrdinarySiteSheaves
import HigherToposTheory.Chapter7.OrdinaryTruncatedPresheaves
import HigherToposTheory.Chapter7.PointedGroupEMDefinition
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.PointedObjects
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Comparison of ∞-topos cohomology with classical sheaf cohomology (HTT Remark 7.2.2.17)

This module proves [HTT Remark 7.2.2.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=747)
(Lurie, *Higher Topos Theory*, April 9, 2017, printed pp. 729–730 / PDF pp. 747–748) unconditionally
for every small category `C` equipped with a Grothendieck topology `J` (requiring no terminal object
in `C`, only `[HasSheafify J AddCommGrpCat.{u}]`).

## Main Results

Let `X = siteSheafTopos J = Shv(N(C))` (so `Disc(X) ≃ Sheaf J (Type u)` and
`CommGrp(Disc X) ≃ Sheaf J AddCommGrpCat.{u}` via `commGrpDiscSiteEquivSheafAddCommGrp J`).

1. **Clause (1) — Sheaf descent (`mem_siteSheafTopos_doldKanResolution_fibrantReplacement`)**:
   For any abelian sheaf `A : Sheaf J AddCommGrpCat.{u}`, any injective resolution `R` of `A`, and
   any `n : ℕ`, the Dold–Kan simplicial presheaf `F_n = doldKanResolutionPresheaf J R n` built from
   the truncated resolution chain `D_n(R)` has injective fibrant replacement `F_n^f` lying in
   `Shv(N(C))`.
2. **Clause (2) — Eilenberg–MacLane identification (`isEilenbergMacLaneObject_doldKanResolution_fibrantReplacement`,
   `doldKanResolutionTargetIso`)**:
   The canonical basepoint `p_n : 1_X ⟶ θ(F_n^f)` is an Eilenberg–MacLane object of degree `n` in
   `X = Shv(N(C))` whose `n`-fold loop object recovers `A`, yielding a canonical isomorphism
   `θ(F_n^f) ≅ K(A, n)` in `h(X)` for all `n : ℕ`.
3. **Clause (3) & Full Cohomology Comparison (`siteSheafToposCohomologySetIsoClassical`,
   `siteSheafToposCohomologyIsoClassical`, `siteSheafToposCohomologyMulEquiv`,
   `siteSheafToposCohomologyEquiv`, `siteSheafToposCohomologyCokernelEquiv`,
   `siteSheafToposCohomologyIsoClassical_canonical`,
   `hasAbelianCohomologicalDimensionLE_siteSheafTopos_iff`)**:
   For every `n : ℕ` and every final object `t` of `Shv(N(C))`, there is a natural isomorphism of
   commutative-group-valued functors
   `abelianCohomologyCommGrpFunctor (isInfinityTopos_siteSheafTopos J) t n ≅
     (commGrpDiscSiteEquivSheafAddCommGrp J).functor ⋙ Sheaf.functorH J n ⋙
       AddCommGrpCat.toCommGrp ⋙ CommGrpCat.uliftFunctor.{u + 1, u}`,
   and in degree `n + 1` an explicit bijection with the global-sections cokernel
   `cokernel (Γ_1(I^n ⟶ J'))` of any truncated injective resolution `R`.

## Attribution

The Dold–Kan truncated injective resolution descent strategy, arbitrary-site global sections `Γ_P`,
coinduced injective splitting `iI ⟶ ∏_v R_v(I(v))`, brutal truncation induction, and clause (2)
connectivity direction follow `@Yonoha`'s mathematical handoffs on Hub `#3920`:
* [`#3920#issuecomment-8021472441`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3920#issuecomment-8021472441)
* [`#3920#issuecomment-8021637646`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3920#issuecomment-8021637646)
* [`#3920#issuecomment-8040434721`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3920#issuecomment-8040434721)
building on `HigherToposTheory.Chapter7.SheafCohomologyInjectiveComparison` (Hub `#3920`, PR `#1712`),
`HigherToposTheory.Chapter7.ClassicalSheafCohomologyComplete` (Hub `#4153`, PR `#1987`), and
`HigherToposTheory.Chapter7.AbelianSheafCohomology` (Hub `#4553`, PR `#2234`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
  HomotopicalAlgebra
open HigherToposTheory.LocalModelStructure
open HigherToposTheory.OrdinarySiteSheaves
open HigherToposTheory.OrdinarySiteInternalTruncation
open HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.ClassicalSheafCohomologyComplete
open HigherToposTheory.SheafCohomologyInjectiveComparison
open HigherToposTheory.SiteSheaves
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint arrowVertexOfEdge)
open scoped Simplicial SSet.modelCategoryQuillen ZeroObject

universe u

namespace HigherToposTheory.ToposClassicalCohomologyComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Sections1To3


section SiteToposSetup

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

/-- The ∞-topos `Shv(N(C))` of sheaves of spaces on the small site `(C, J)`. -/
abbrev siteSheafTopos : SSet.{u + 1} :=
  SiteSheaves.sheavesOnSite (LocalModelStructure.nerveTopology J)

/-- Every small ordinary site `(C, J)` satisfies `IsSheafTopos` on `N(C)` unconditionally by
HTT Proposition 6.2.2.7 (`isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves`). -/
theorem isSheafTopos_nerveTopology :
    HomotopyCategorySheaves.IsSheafTopos (LocalModelStructure.nerveTopology J) := by
  have hPair := isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves
    (LocalModelStructure.nerveTopology J)
  have hEq : siteSheaves (LocalModelStructure.nerveTopology J) =
      SiteSheaves.sheavesOnSite (LocalModelStructure.nerveTopology J) :=
    siteSheaves_eq_sheavesOnSite (LocalModelStructure.nerveTopology J)
  obtain ⟨L, hL, hSat⟩ := hPair.1
  have hLex : IsLeftExact L :=
    (isLeftExact_iff_isPullbackStable_invertedArrows L (presheaves_hasFiniteLimits (nerve C))
      (isLocalizationFunctor_of_leftAdjoint_fullSubcategory _ hL)).2 hSat.pullbackStable
  have hGeomSite : ClosedComplementSubtopos.IsGeometricMorphism
      (siteSheaves (LocalModelStructure.nerveTopology J)).ι :=
    ⟨L, hL, hLex⟩
  refine ⟨hEq ▸ hPair.2, ?_⟩
  rw [← hEq]
  exact hGeomSite

/-- `Shv(N(C))` is an ∞-topos unconditionally (HTT Proposition 6.2.2.7). -/
theorem isInfinityTopos_siteSheafTopos :
    IsInfinityTopos.{u, u + 1} (siteSheafTopos J) :=
  (isSheafTopos_nerveTopology J).isInfinityTopos

/-- The underlying 1-topos `Disc(Shv(N(C)))` is equivalent to `Sheaf J (Type u)` unconditionally. -/
def discSiteSheafToposEquiv :
    discreteObjectsCategory (siteSheafTopos J) ≌ CategoryTheory.Sheaf J (Type u) :=
  OrdinarySiteInternalTruncation.internalOrdinarySiteEquivalence C J
    (isSheafTopos_nerveTopology J)

/-- Evaluation at `op U` on `Sheaf J (Type u)`. -/
private def sheafEvalFunctor (U : C) : CategoryTheory.Sheaf J (Type u) ⥤ Type u :=
  sheafToPresheaf J (Type u) ⋙ (evaluation Cᵒᵖ (Type u)).obj (op U)

private theorem preservesFiniteProducts_sheafEvalFunctor (U : C) :
    PreservesFiniteProducts (sheafEvalFunctor J U) := by
  dsimp [sheafEvalFunctor]
  infer_instance

section SheafCommGrpEquiv

variable [CartesianMonoidalCategory (CategoryTheory.Sheaf J (Type u))]
  [BraidedCategory (CategoryTheory.Sheaf J (Type u))]

omit [BraidedCategory (CategoryTheory.Sheaf J (Type u))] in
private def sheafEval_isLimit_pair (X Y : CategoryTheory.Sheaf J (Type u)) (U : C) :
    IsLimit (BinaryFan.mk ((sheafEvalFunctor J U).map (fst X Y))
      ((sheafEvalFunctor J U).map (snd X Y))) := by
  haveI : PreservesFiniteProducts (sheafEvalFunctor J U) :=
    preservesFiniteProducts_sheafEvalFunctor J U
  exact (Limits.isLimitMapConeBinaryFanEquiv (sheafEvalFunctor J U) (fst X Y) (snd X Y)).1
    (isLimitOfPreserves (sheafEvalFunctor J U) (tensorProductIsBinaryProduct X Y))

omit [BraidedCategory (CategoryTheory.Sheaf J (Type u))] in
private def sheafEval_isTerminal_unit (U : C) :
    IsTerminal ((sheafEvalFunctor J U).obj (𝟙_ (CategoryTheory.Sheaf J (Type u)))) := by
  haveI : PreservesFiniteProducts (sheafEvalFunctor J U) :=
    preservesFiniteProducts_sheafEvalFunctor J U
  exact (Limits.isLimitMapConeEmptyConeEquiv (sheafEvalFunctor J U)
    (𝟙_ (CategoryTheory.Sheaf J (Type u)))).1
    (isLimitOfPreserves (sheafEvalFunctor J U) isTerminalTensorUnit)

/-- Given `A : CommGrp (Sheaf J (Type u))`, the abelian group structure on sections over `U`. -/
@[instance_reducible]
private def commGrpSheafAddCommGroup (A : CommGrp (CategoryTheory.Sheaf J (Type u))) (U : C) :
    AddCommGroup (A.X.obj.obj (op U)) := by
  haveI : PreservesFiniteProducts (sheafEvalFunctor J U) :=
    preservesFiniteProducts_sheafEvalFunctor J U
  letI : (sheafEvalFunctor J U).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts (sheafEvalFunctor J U)
  letI : (sheafEvalFunctor J U).Braided :=
    Functor.Braided.ofChosenFiniteProducts (sheafEvalFunctor J U)
  letI : CommGroup (A.X.obj.obj (op U)) :=
    CommGrpTypeEquivalenceCommGrp.commGrpCommGroup
      ((sheafEvalFunctor J U).mapCommGrp.obj A).X
  exact inferInstanceAs (AddCommGroup (Additive (A.X.obj.obj (op U))))

private theorem commGrpSheafAddCommGroup_zero (A : CommGrp (CategoryTheory.Sheaf J (Type u)))
    (U : C) :
    haveI : PreservesFiniteProducts (sheafEvalFunctor J U) :=
      preservesFiniteProducts_sheafEvalFunctor J U
    letI : (sheafEvalFunctor J U).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts (sheafEvalFunctor J U)
    @Zero.zero _ (commGrpSheafAddCommGroup J A U).toZero =
      (MonObj.one (X := A.X)).hom.app (op U)
        (Functor.LaxMonoidal.ε (sheafEvalFunctor J U) PUnit.unit) :=
  rfl

private theorem commGrpSheafAddCommGroup_add (A : CommGrp (CategoryTheory.Sheaf J (Type u)))
    (U : C) (x y : A.X.obj.obj (op U)) :
    haveI : PreservesFiniteProducts (sheafEvalFunctor J U) :=
      preservesFiniteProducts_sheafEvalFunctor J U
    letI : (sheafEvalFunctor J U).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts (sheafEvalFunctor J U)
    @HAdd.hAdd _ _ _ (@instHAdd _ (commGrpSheafAddCommGroup J A U).toAdd) x y =
      (MonObj.mul (X := A.X)).hom.app (op U)
        (Functor.LaxMonoidal.μ (sheafEvalFunctor J U) A.X A.X (x, y)) :=
  rfl

omit [BraidedCategory (CategoryTheory.Sheaf J (Type u))] in
private theorem sheafEval_μ_fst {X Y : CategoryTheory.Sheaf J (Type u)} (U : C)
    (x : X.obj.obj (op U)) (y : Y.obj.obj (op U)) :
    haveI : PreservesFiniteProducts (sheafEvalFunctor J U) :=
      preservesFiniteProducts_sheafEvalFunctor J U
    letI : (sheafEvalFunctor J U).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts (sheafEvalFunctor J U)
    (fst X Y).hom.app (op U) (Functor.LaxMonoidal.μ (sheafEvalFunctor J U) X Y (x, y)) = x := by
  have : PreservesFiniteProducts (sheafEvalFunctor J U) :=
    preservesFiniteProducts_sheafEvalFunctor J U
  let : (sheafEvalFunctor J U).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts (sheafEvalFunctor J U)
  exact ConcreteCategory.congr_hom (Functor.Monoidal.μ_fst (sheafEvalFunctor J U) X Y)
    ((x, y) : (sheafEvalFunctor J U).obj X × (sheafEvalFunctor J U).obj Y)

omit [BraidedCategory (CategoryTheory.Sheaf J (Type u))] in
private theorem sheafEval_μ_snd {X Y : CategoryTheory.Sheaf J (Type u)} (U : C)
    (x : X.obj.obj (op U)) (y : Y.obj.obj (op U)) :
    haveI : PreservesFiniteProducts (sheafEvalFunctor J U) :=
      preservesFiniteProducts_sheafEvalFunctor J U
    letI : (sheafEvalFunctor J U).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts (sheafEvalFunctor J U)
    (snd X Y).hom.app (op U) (Functor.LaxMonoidal.μ (sheafEvalFunctor J U) X Y (x, y)) = y := by
  have : PreservesFiniteProducts (sheafEvalFunctor J U) :=
    preservesFiniteProducts_sheafEvalFunctor J U
  let : (sheafEvalFunctor J U).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts (sheafEvalFunctor J U)
  exact ConcreteCategory.congr_hom (Functor.Monoidal.μ_snd (sheafEvalFunctor J U) X Y)
    ((x, y) : (sheafEvalFunctor J U).obj X × (sheafEvalFunctor J U).obj Y)

omit [BraidedCategory (CategoryTheory.Sheaf J (Type u))] in
private theorem sheafEval_μ_eq {X Y : CategoryTheory.Sheaf J (Type u)} (U : C)
    (p : (X ⊗ Y).obj.obj (op U)) :
    haveI : PreservesFiniteProducts (sheafEvalFunctor J U) :=
      preservesFiniteProducts_sheafEvalFunctor J U
    letI : (sheafEvalFunctor J U).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts (sheafEvalFunctor J U)
    Functor.LaxMonoidal.μ (sheafEvalFunctor J U) X Y
      ((fst X Y).hom.app (op U) p, (snd X Y).hom.app (op U) p) = p := by
  have : PreservesFiniteProducts (sheafEvalFunctor J U) :=
    preservesFiniteProducts_sheafEvalFunctor J U
  let : (sheafEvalFunctor J U).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts (sheafEvalFunctor J U)
  have hEq :
      (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦
        Functor.LaxMonoidal.μ (sheafEvalFunctor J U) X Y
          ((fst X Y).hom.app (op U) p, (snd X Y).hom.app (op U) p)) =
      (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ p) := by
    refine BinaryFan.IsLimit.hom_ext (sheafEval_isLimit_pair J X Y U) ?_ ?_
    · ext _
      exact sheafEval_μ_fst J U _ _
    · ext _
      exact sheafEval_μ_snd J U _ _
  exact ConcreteCategory.congr_hom hEq PUnit.unit

omit [BraidedCategory (CategoryTheory.Sheaf J (Type u))] in
private theorem sheafEval_ε_eq (U : C)
    (t : (𝟙_ (CategoryTheory.Sheaf J (Type u))).obj.obj (op U)) :
    haveI : PreservesFiniteProducts (sheafEvalFunctor J U) :=
      preservesFiniteProducts_sheafEvalFunctor J U
    letI : (sheafEvalFunctor J U).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts (sheafEvalFunctor J U)
    Functor.LaxMonoidal.ε (sheafEvalFunctor J U) PUnit.unit = t := by
  have : PreservesFiniteProducts (sheafEvalFunctor J U) :=
    preservesFiniteProducts_sheafEvalFunctor J U
  let : (sheafEvalFunctor J U).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts (sheafEvalFunctor J U)
  exact ConcreteCategory.congr_hom ((sheafEval_isTerminal_unit J U).hom_ext
    (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦
      Functor.LaxMonoidal.ε (sheafEvalFunctor J U) PUnit.unit)
    (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ t)) PUnit.unit

/-- The underlying `AddCommGrpCat`-valued presheaf of `A : CommGrp (Sheaf J (Type u))`. -/
private def commGrpSheafToAddCommGrpPresheaf (A : CommGrp (CategoryTheory.Sheaf J (Type u))) :
    Cᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := @AddCommGrpCat.of (A.X.obj.obj U) (commGrpSheafAddCommGroup J A U.unop)
  map {U V} f :=
    letI := commGrpSheafAddCommGroup J A U.unop
    letI := commGrpSheafAddCommGroup J A V.unop
    AddCommGrpCat.ofHom
      { toFun := fun x ↦ A.X.obj.map f x
        map_zero' := by
          have : PreservesFiniteProducts (sheafEvalFunctor J U.unop) :=
            preservesFiniteProducts_sheafEvalFunctor J U.unop
          have : PreservesFiniteProducts (sheafEvalFunctor J V.unop) :=
            preservesFiniteProducts_sheafEvalFunctor J V.unop
          let : (sheafEvalFunctor J U.unop).Monoidal :=
            Functor.Monoidal.ofChosenFiniteProducts (sheafEvalFunctor J U.unop)
          let : (sheafEvalFunctor J V.unop).Monoidal :=
            Functor.Monoidal.ofChosenFiniteProducts (sheafEvalFunctor J V.unop)
          change A.X.obj.map f (@Zero.zero _ (commGrpSheafAddCommGroup J A U.unop).toZero) =
            @Zero.zero _ (commGrpSheafAddCommGroup J A V.unop).toZero
          rw [commGrpSheafAddCommGroup_zero, commGrpSheafAddCommGroup_zero]
          have hnat := ConcreteCategory.congr_hom ((MonObj.one (X := A.X)).hom.naturality f)
            (Functor.LaxMonoidal.ε (sheafEvalFunctor J U.unop) PUnit.unit)
          refine hnat.symm.trans ?_
          exact congrArg ((MonObj.one (X := A.X)).hom.app V)
            (sheafEval_ε_eq J V.unop _).symm
        map_add' := fun x y ↦ by
          have : PreservesFiniteProducts (sheafEvalFunctor J U.unop) :=
            preservesFiniteProducts_sheafEvalFunctor J U.unop
          have : PreservesFiniteProducts (sheafEvalFunctor J V.unop) :=
            preservesFiniteProducts_sheafEvalFunctor J V.unop
          let : (sheafEvalFunctor J U.unop).Monoidal :=
            Functor.Monoidal.ofChosenFiniteProducts (sheafEvalFunctor J U.unop)
          let : (sheafEvalFunctor J V.unop).Monoidal :=
            Functor.Monoidal.ofChosenFiniteProducts (sheafEvalFunctor J V.unop)
          change A.X.obj.map f (@HAdd.hAdd _ _ _ (@instHAdd _
              (commGrpSheafAddCommGroup J A U.unop).toAdd) x y) =
            @HAdd.hAdd _ _ _ (@instHAdd _ (commGrpSheafAddCommGroup J A V.unop).toAdd)
              (A.X.obj.map f x) (A.X.obj.map f y)
          rw [commGrpSheafAddCommGroup_add, commGrpSheafAddCommGroup_add]
          let p := Functor.LaxMonoidal.μ (sheafEvalFunctor J U.unop) A.X A.X (x, y)
          have hnat := ConcreteCategory.congr_hom ((MonObj.mul (X := A.X)).hom.naturality f) p
          refine hnat.symm.trans ?_
          have h1 : (fst A.X A.X).hom.app V ((A.X ⊗ A.X).obj.map f p) = A.X.obj.map f x := by
            have hn : (fst A.X A.X).hom.app V ((A.X ⊗ A.X).obj.map f p) =
                A.X.obj.map f ((fst A.X A.X).hom.app U p) :=
              ConcreteCategory.congr_hom ((fst A.X A.X).hom.naturality f) p
            exact hn.trans (congrArg (A.X.obj.map f) (sheafEval_μ_fst J U.unop x y))
          have h2 : (snd A.X A.X).hom.app V ((A.X ⊗ A.X).obj.map f p) = A.X.obj.map f y := by
            have hn : (snd A.X A.X).hom.app V ((A.X ⊗ A.X).obj.map f p) =
                A.X.obj.map f ((snd A.X A.X).hom.app U p) :=
              ConcreteCategory.congr_hom ((snd A.X A.X).hom.naturality f) p
            exact hn.trans (congrArg (A.X.obj.map f) (sheafEval_μ_snd J U.unop x y))
          have hq := sheafEval_μ_eq J V.unop ((A.X ⊗ A.X).obj.map f p)
          rw [h1, h2] at hq
          exact congrArg ((MonObj.mul (X := A.X)).hom.app V) hq.symm }
  map_id U := by
    let := commGrpSheafAddCommGroup J A U.unop
    ext x
    exact ConcreteCategory.congr_hom (A.X.obj.map_id U) x
  map_comp {U V W} f g := by
    let := commGrpSheafAddCommGroup J A U.unop
    let := commGrpSheafAddCommGroup J A W.unop
    ext x
    exact ConcreteCategory.congr_hom (A.X.obj.map_comp f g) x

/-- Functor `CommGrp (Sheaf J (Type u)) ⥤ Sheaf J AddCommGrpCat.{u}`. -/
def commGrpSheafTypeToSheafAddCommGrp :
    CommGrp (CategoryTheory.Sheaf J (Type u)) ⥤ CategoryTheory.Sheaf J AddCommGrpCat.{u} where
  obj A :=
    { obj := commGrpSheafToAddCommGrpPresheaf J A
      property := (Presheaf.isSheaf_iff_isSheaf_forget J
        (commGrpSheafToAddCommGrpPresheaf J A) (forget AddCommGrpCat.{u})).2 A.X.property }
  map {A B} φ :=
    ⟨{ app U :=
        letI := commGrpSheafAddCommGroup J A U.unop
        letI := commGrpSheafAddCommGroup J B U.unop
        haveI : PreservesFiniteProducts (sheafEvalFunctor J U.unop) :=
          preservesFiniteProducts_sheafEvalFunctor J U.unop
        letI : (sheafEvalFunctor J U.unop).Monoidal :=
          Functor.Monoidal.ofChosenFiniteProducts (sheafEvalFunctor J U.unop)
        letI : (sheafEvalFunctor J U.unop).Braided :=
          Functor.Braided.ofChosenFiniteProducts (sheafEvalFunctor J U.unop)
        let g := (CommGrpTypeEquivalenceCommGrp.functor.map
          ((sheafEvalFunctor J U.unop).mapCommGrp.map φ)).hom
        AddCommGrpCat.ofHom
          { toFun := fun x ↦ ((CommGrp.forget _).map φ).hom.app U x
            map_zero' := g.map_one
            map_add' := g.map_mul }
       naturality U V f := by
        let := commGrpSheafAddCommGroup J A U.unop
        let := commGrpSheafAddCommGroup J B V.unop
        ext x
        exact ConcreteCategory.congr_hom (((CommGrp.forget _).map φ).hom.naturality f) x }⟩
  map_id A := by
    ext U x; rfl
  map_comp φ ψ := by
    ext U x; rfl

private abbrev forgetAddCommGrpSheaf (A : CategoryTheory.Sheaf J AddCommGrpCat.{u}) :
    CategoryTheory.Sheaf J (Type u) :=
  (sheafCompose J (forget AddCommGrpCat.{u})).obj A

private abbrev sheafAdd {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} {U : Cᵒᵖ}
    (x y : (forgetAddCommGrpSheaf J A).obj.obj U) : (forgetAddCommGrpSheaf J A).obj.obj U :=
  @HAdd.hAdd (A.obj.obj U) (A.obj.obj U) (A.obj.obj U) _ x y

private abbrev sheafZero (A : CategoryTheory.Sheaf J AddCommGrpCat.{u}) (U : Cᵒᵖ) :
    (forgetAddCommGrpSheaf J A).obj.obj U :=
  (0 : A.obj.obj U)

private abbrev sheafNeg {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} {U : Cᵒᵖ}
    (x : (forgetAddCommGrpSheaf J A).obj.obj U) : (forgetAddCommGrpSheaf J A).obj.obj U :=
  @Neg.neg (A.obj.obj U) _ x

private def sheafAddCommGrpUnit (A : CategoryTheory.Sheaf J AddCommGrpCat.{u}) :
    𝟙_ (CategoryTheory.Sheaf J (Type u)) ⟶ forgetAddCommGrpSheaf J A :=
  ⟨{ app U := TypeCat.ofHom fun _ ↦ sheafZero J A U
     naturality _ _ f := by ext _; exact (A.obj.map f).hom.map_zero.symm }⟩

private def sheafAddCommGrpMul (A : CategoryTheory.Sheaf J AddCommGrpCat.{u}) :
    forgetAddCommGrpSheaf J A ⊗ forgetAddCommGrpSheaf J A ⟶ forgetAddCommGrpSheaf J A :=
  ⟨{ app U := TypeCat.ofHom fun p ↦
        sheafAdd J ((fst (forgetAddCommGrpSheaf J A) (forgetAddCommGrpSheaf J A)).hom.app U p)
          ((snd (forgetAddCommGrpSheaf J A) (forgetAddCommGrpSheaf J A)).hom.app U p)
     naturality U V f := by
      ext p
      let X := forgetAddCommGrpSheaf J A
      change sheafAdd J ((fst X X).hom.app V ((X ⊗ X).obj.map f p))
          ((snd X X).hom.app V ((X ⊗ X).obj.map f p)) =
        (A.obj.map f) (sheafAdd J ((fst X X).hom.app U p) ((snd X X).hom.app U p))
      have h1 : (fst X X).hom.app V ((X ⊗ X).obj.map f p) =
          (A.obj.map f) ((fst X X).hom.app U p) :=
        ConcreteCategory.congr_hom ((fst X X).hom.naturality f) p
      have h2 : (snd X X).hom.app V ((X ⊗ X).obj.map f p) =
          (A.obj.map f) ((snd X X).hom.app U p) :=
        ConcreteCategory.congr_hom ((snd X X).hom.naturality f) p
      rw [h1, h2]
      exact ((A.obj.map f).hom.map_add _ _).symm }⟩

private def sheafAddCommGrpInv (A : CategoryTheory.Sheaf J AddCommGrpCat.{u}) :
    forgetAddCommGrpSheaf J A ⟶ forgetAddCommGrpSheaf J A :=
  ⟨{ app U := TypeCat.ofHom fun x ↦ sheafNeg J x
     naturality _ _ f := by ext x; exact ((A.obj.map f).hom.map_neg x).symm }⟩

@[instance_reducible]
private def sheafAddCommGrpMonObj (A : CategoryTheory.Sheaf J AddCommGrpCat.{u}) :
    MonObj (forgetAddCommGrpSheaf J A) where
  one := sheafAddCommGrpUnit J A
  mul := sheafAddCommGrpMul J A
  one_mul := by
    let X := forgetAddCommGrpSheaf J A
    apply Sheaf.hom_ext; ext U p
    change sheafAdd J ((fst X X).hom.app U ((sheafAddCommGrpUnit J A ▷ X).hom.app U p))
        ((snd X X).hom.app U ((sheafAddCommGrpUnit J A ▷ X).hom.app U p)) =
      (λ_ X).hom.hom.app U p
    have h1 : (fst X X).hom.app U ((sheafAddCommGrpUnit J A ▷ X).hom.app U p) =
        sheafZero J A U :=
      congrArg (fun t : 𝟙_ _ ⊗ X ⟶ X ↦ t.hom.app U p)
        (whiskerRight_fst (sheafAddCommGrpUnit J A) X)
    have h2 : (snd X X).hom.app U ((sheafAddCommGrpUnit J A ▷ X).hom.app U p) =
        (snd (𝟙_ _) X).hom.app U p :=
      congrArg (fun t : 𝟙_ _ ⊗ X ⟶ X ↦ t.hom.app U p)
        (whiskerRight_snd (sheafAddCommGrpUnit J A) X)
    rw [h1, h2]
    exact (@zero_add (A.obj.obj U) _ ((snd (𝟙_ _) X).hom.app U p)).trans
      (congrArg (fun t : 𝟙_ _ ⊗ X ⟶ X ↦ t.hom.app U p) (leftUnitor_hom X).symm)
  mul_one := by
    let X := forgetAddCommGrpSheaf J A
    apply Sheaf.hom_ext; ext U p
    change sheafAdd J ((fst X X).hom.app U ((X ◁ sheafAddCommGrpUnit J A).hom.app U p))
        ((snd X X).hom.app U ((X ◁ sheafAddCommGrpUnit J A).hom.app U p)) =
      (ρ_ X).hom.hom.app U p
    have h1 : (fst X X).hom.app U ((X ◁ sheafAddCommGrpUnit J A).hom.app U p) =
        (fst X (𝟙_ _)).hom.app U p :=
      congrArg (fun t : X ⊗ 𝟙_ _ ⟶ X ↦ t.hom.app U p)
        (whiskerLeft_fst X (sheafAddCommGrpUnit J A))
    have h2 : (snd X X).hom.app U ((X ◁ sheafAddCommGrpUnit J A).hom.app U p) =
        sheafZero J A U :=
      congrArg (fun t : X ⊗ 𝟙_ _ ⟶ X ↦ t.hom.app U p)
        (whiskerLeft_snd X (sheafAddCommGrpUnit J A))
    rw [h1, h2]
    exact (@add_zero (A.obj.obj U) _ ((fst X (𝟙_ _)).hom.app U p)).trans
      (congrArg (fun t : X ⊗ 𝟙_ _ ⟶ X ↦ t.hom.app U p) (rightUnitor_hom X).symm)
  mul_assoc := by
    let X := forgetAddCommGrpSheaf J A
    apply Sheaf.hom_ext; ext U p
    change sheafAdd J ((fst X X).hom.app U ((sheafAddCommGrpMul J A ▷ X).hom.app U p))
        ((snd X X).hom.app U ((sheafAddCommGrpMul J A ▷ X).hom.app U p)) =
      sheafAdd J ((fst X X).hom.app U ((X ◁ sheafAddCommGrpMul J A).hom.app U
          ((α_ X X X).hom.hom.app U p)))
        ((snd X X).hom.app U ((X ◁ sheafAddCommGrpMul J A).hom.app U
          ((α_ X X X).hom.hom.app U p)))
    have hL1 : (fst X X).hom.app U ((sheafAddCommGrpMul J A ▷ X).hom.app U p) =
        sheafAdd J ((fst X X).hom.app U ((fst (X ⊗ X) X).hom.app U p))
          ((snd X X).hom.app U ((fst (X ⊗ X) X).hom.app U p)) :=
      congrArg (fun t : (X ⊗ X) ⊗ X ⟶ X ↦ t.hom.app U p)
        (whiskerRight_fst (sheafAddCommGrpMul J A) X)
    have hL2 : (snd X X).hom.app U ((sheafAddCommGrpMul J A ▷ X).hom.app U p) =
        (snd (X ⊗ X) X).hom.app U p :=
      congrArg (fun t : (X ⊗ X) ⊗ X ⟶ X ↦ t.hom.app U p)
        (whiskerRight_snd (sheafAddCommGrpMul J A) X)
    have hR1 : (fst X X).hom.app U
        ((X ◁ sheafAddCommGrpMul J A).hom.app U ((α_ X X X).hom.hom.app U p)) =
        (fst X X).hom.app U ((fst (X ⊗ X) X).hom.app U p) :=
      (congrArg (fun t : X ⊗ (X ⊗ X) ⟶ X ↦ t.hom.app U ((α_ X X X).hom.hom.app U p))
        (whiskerLeft_fst X (sheafAddCommGrpMul J A))).trans
        (congrArg (fun t : (X ⊗ X) ⊗ X ⟶ X ↦ t.hom.app U p) (associator_hom_fst X X X))
    have hR2 : (snd X X).hom.app U
        ((X ◁ sheafAddCommGrpMul J A).hom.app U ((α_ X X X).hom.hom.app U p)) =
        sheafAdd J ((snd X X).hom.app U ((fst (X ⊗ X) X).hom.app U p))
          ((snd (X ⊗ X) X).hom.app U p) := by
      have hstep := congrArg (fun t : X ⊗ (X ⊗ X) ⟶ X ↦ t.hom.app U ((α_ X X X).hom.hom.app U p))
        (whiskerLeft_snd X (sheafAddCommGrpMul J A))
      refine hstep.trans ?_
      have ha : (fst X X).hom.app U ((snd X (X ⊗ X)).hom.app U ((α_ X X X).hom.hom.app U p)) =
          (snd X X).hom.app U ((fst (X ⊗ X) X).hom.app U p) :=
        congrArg (fun t : (X ⊗ X) ⊗ X ⟶ X ↦ t.hom.app U p) (associator_hom_snd_fst X X X)
      have hb : (snd X X).hom.app U ((snd X (X ⊗ X)).hom.app U ((α_ X X X).hom.hom.app U p)) =
          (snd (X ⊗ X) X).hom.app U p :=
        congrArg (fun t : (X ⊗ X) ⊗ X ⟶ X ↦ t.hom.app U p) (associator_hom_snd_snd X X X)
      exact congrArg₂ (sheafAdd J) ha hb
    rw [hL1, hL2, hR1, hR2]
    exact @add_assoc (A.obj.obj U) _ ((fst X X).hom.app U ((fst (X ⊗ X) X).hom.app U p)) _ _

private theorem sheafAddCommGrpIsCommMonObj (A : CategoryTheory.Sheaf J AddCommGrpCat.{u}) :
    letI := sheafAddCommGrpMonObj J A
    IsCommMonObj (forgetAddCommGrpSheaf J A) :=
  letI := sheafAddCommGrpMonObj J A
  { mul_comm := by
      let X := forgetAddCommGrpSheaf J A
      apply Sheaf.hom_ext; ext U p
      change sheafAdd J ((fst X X).hom.app U ((β_ X X).hom.hom.app U p))
          ((snd X X).hom.app U ((β_ X X).hom.hom.app U p)) =
        sheafAdd J ((fst X X).hom.app U p) ((snd X X).hom.app U p)
      have h1 : (fst X X).hom.app U ((β_ X X).hom.hom.app U p) = (snd X X).hom.app U p :=
        congrArg (fun t : X ⊗ X ⟶ X ↦ t.hom.app U p) (braiding_hom_fst X X)
      have h2 : (snd X X).hom.app U ((β_ X X).hom.hom.app U p) = (fst X X).hom.app U p :=
        congrArg (fun t : X ⊗ X ⟶ X ↦ t.hom.app U p) (braiding_hom_snd X X)
      rw [h1, h2]
      exact @add_comm (A.obj.obj U) _ ((snd X X).hom.app U p) _ }

@[instance_reducible]
private def sheafAddCommGrpGrpObj (A : CategoryTheory.Sheaf J AddCommGrpCat.{u}) :
    GrpObj (forgetAddCommGrpSheaf J A) :=
  letI := sheafAddCommGrpMonObj J A
  { toMonObj := sheafAddCommGrpMonObj J A
    inv := sheafAddCommGrpInv J A
    left_inv := by
      let X := forgetAddCommGrpSheaf J A
      apply Sheaf.hom_ext; ext U x
      change sheafAdd J ((fst X X).hom.app U ((lift (sheafAddCommGrpInv J A) (𝟙 X)).hom.app U x))
          ((snd X X).hom.app U ((lift (sheafAddCommGrpInv J A) (𝟙 X)).hom.app U x)) =
        sheafZero J A U
      have h1 : (fst X X).hom.app U ((lift (sheafAddCommGrpInv J A) (𝟙 X)).hom.app U x) =
          sheafNeg J x :=
        congrArg (fun t : X ⟶ X ↦ t.hom.app U x) (lift_fst (sheafAddCommGrpInv J A) (𝟙 X))
      have h2 : (snd X X).hom.app U ((lift (sheafAddCommGrpInv J A) (𝟙 X)).hom.app U x) = x :=
        congrArg (fun t : X ⟶ X ↦ t.hom.app U x) (lift_snd (sheafAddCommGrpInv J A) (𝟙 X))
      rw [h1, h2]
      exact @neg_add_cancel (A.obj.obj U) _ x
    right_inv := by
      let X := forgetAddCommGrpSheaf J A
      apply Sheaf.hom_ext; ext U x
      change sheafAdd J ((fst X X).hom.app U ((lift (𝟙 X) (sheafAddCommGrpInv J A)).hom.app U x))
          ((snd X X).hom.app U ((lift (𝟙 X) (sheafAddCommGrpInv J A)).hom.app U x)) =
        sheafZero J A U
      have h1 : (fst X X).hom.app U ((lift (𝟙 X) (sheafAddCommGrpInv J A)).hom.app U x) = x :=
        congrArg (fun t : X ⟶ X ↦ t.hom.app U x) (lift_fst (𝟙 X) (sheafAddCommGrpInv J A))
      have h2 : (snd X X).hom.app U ((lift (𝟙 X) (sheafAddCommGrpInv J A)).hom.app U x) =
          sheafNeg J x :=
        congrArg (fun t : X ⟶ X ↦ t.hom.app U x) (lift_snd (𝟙 X) (sheafAddCommGrpInv J A))
      rw [h1, h2]
      exact @add_neg_cancel (A.obj.obj U) _ x }

/-- Given `A : Sheaf J AddCommGrpCat.{u}`, its underlying sheaf of sets equipped with pointwise
commutative group operations in `Sheaf J (Type u)`. -/
def sheafAddCommGrpToCommGrpSheafTypeObj (A : CategoryTheory.Sheaf J AddCommGrpCat.{u}) :
    CommGrp (CategoryTheory.Sheaf J (Type u)) :=
  letI := sheafAddCommGrpGrpObj J A
  letI := sheafAddCommGrpIsCommMonObj J A
  CommGrp.mk (forgetAddCommGrpSheaf J A)

/-- Functor `Sheaf J AddCommGrpCat.{u} ⥤ CommGrp (Sheaf J (Type u))`. -/
def sheafAddCommGrpToCommGrpSheafType :
    CategoryTheory.Sheaf J AddCommGrpCat.{u} ⥤ CommGrp (CategoryTheory.Sheaf J (Type u)) where
  obj := sheafAddCommGrpToCommGrpSheafTypeObj J
  map {A B} f :=
    letI := sheafAddCommGrpGrpObj J A
    letI := sheafAddCommGrpGrpObj J B
    letI := sheafAddCommGrpIsCommMonObj J A
    letI := sheafAddCommGrpIsCommMonObj J B
    haveI : IsMonHom ((sheafCompose J (forget AddCommGrpCat.{u})).map f) :=
      { one_hom := by
          apply Sheaf.hom_ext; ext U _
          exact (f.hom.app U).hom.map_zero
        mul_hom := by
          apply Sheaf.hom_ext; ext U p
          let X := forgetAddCommGrpSheaf J A
          let Y := forgetAddCommGrpSheaf J B
          let g : X ⟶ Y := (sheafCompose J (forget AddCommGrpCat.{u})).map f
          change (f.hom.app U) (sheafAdd J ((fst X X).hom.app U p) ((snd X X).hom.app U p)) =
            sheafAdd J ((fst Y Y).hom.app U ((g ⊗ₘ g).hom.app U p))
              ((snd Y Y).hom.app U ((g ⊗ₘ g).hom.app U p))
          have h1 : (fst Y Y).hom.app U ((g ⊗ₘ g).hom.app U p) = g.hom.app U ((fst X X).hom.app U p) :=
            congrArg (fun t : X ⊗ X ⟶ Y ↦ t.hom.app U p) (tensorHom_fst g g)
          have h2 : (snd Y Y).hom.app U ((g ⊗ₘ g).hom.app U p) = g.hom.app U ((snd X X).hom.app U p) :=
            congrArg (fun t : X ⊗ X ⟶ Y ↦ t.hom.app U p) (tensorHom_snd g g)
          rw [h1, h2]
          exact (f.hom.app U).hom.map_add _ _ }
    InducedCategory.homMk (InducedCategory.homMk (Mon.Hom.mk
      ((sheafCompose J (forget AddCommGrpCat.{u})).map f)))
  map_id A := by
    apply CommGrp.hom_ext
    apply Sheaf.hom_ext; ext U x; rfl
  map_comp f g := by
    apply CommGrp.hom_ext
    apply Sheaf.hom_ext; ext U x; rfl

/-- Equivalence `CommGrp (Sheaf J (Type u)) ≌ Sheaf J AddCommGrpCat.{u}`. -/
def commGrpSheafTypeEquivSheafAddCommGrp :
    CommGrp (CategoryTheory.Sheaf J (Type u)) ≌ CategoryTheory.Sheaf J AddCommGrpCat.{u} :=
  CategoryTheory.Equivalence.mk
    (commGrpSheafTypeToSheafAddCommGrp J)
    (sheafAddCommGrpToCommGrpSheafType J)
    (NatIso.ofComponents (fun A ↦
      CommGrp.mkIso (Iso.refl A.X)
        (by
          apply Sheaf.hom_ext; ext U t
          have : PreservesFiniteProducts (sheafEvalFunctor J U.unop) :=
            preservesFiniteProducts_sheafEvalFunctor J U.unop
          let : (sheafEvalFunctor J U.unop).Monoidal :=
            Functor.Monoidal.ofChosenFiniteProducts (sheafEvalFunctor J U.unop)
          change (MonObj.one (X := A.X)).hom.app U t =
            (MonObj.one (X := A.X)).hom.app U
              (Functor.LaxMonoidal.ε (sheafEvalFunctor J U.unop) PUnit.unit)
          exact congrArg ((MonObj.one (X := A.X)).hom.app U)
            (sheafEval_ε_eq J U.unop t).symm)
        (by
          apply Sheaf.hom_ext; ext U p
          have : PreservesFiniteProducts (sheafEvalFunctor J U.unop) :=
            preservesFiniteProducts_sheafEvalFunctor J U.unop
          let : (sheafEvalFunctor J U.unop).Monoidal :=
            Functor.Monoidal.ofChosenFiniteProducts (sheafEvalFunctor J U.unop)
          change (MonObj.mul (X := A.X)).hom.app U p =
            @HAdd.hAdd _ _ _ (@instHAdd _ (commGrpSheafAddCommGroup J A U.unop).toAdd)
              ((fst A.X A.X).hom.app U ((𝟙 A.X ⊗ₘ 𝟙 A.X).hom.app U p))
              ((snd A.X A.X).hom.app U ((𝟙 A.X ⊗ₘ 𝟙 A.X).hom.app U p))
          rw [tensorHom_id, id_whiskerRight, commGrpSheafAddCommGroup_add]
          exact congrArg ((MonObj.mul (X := A.X)).hom.app U)
            (sheafEval_μ_eq J U.unop p).symm))
      (fun {A B} f ↦ by
        apply CommGrp.hom_ext
        apply Sheaf.hom_ext; ext U x; rfl))
    (NatIso.ofComponents (fun A ↦
      (fullyFaithfulSheafToPresheaf J AddCommGrpCat.{u}).preimageIso
        (NatIso.ofComponents (fun U ↦
          letI := commGrpSheafAddCommGroup J (sheafAddCommGrpToCommGrpSheafTypeObj J A) U.unop
          AddEquiv.toAddCommGrpIso
            { toFun := id
              invFun := id
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_add' := fun x y ↦ by
                have : PreservesFiniteProducts (sheafEvalFunctor J U.unop) :=
                  preservesFiniteProducts_sheafEvalFunctor J U.unop
                let : (sheafEvalFunctor J U.unop).Monoidal :=
                  Functor.Monoidal.ofChosenFiniteProducts (sheafEvalFunctor J U.unop)
                have hadd := commGrpSheafAddCommGroup_add J
                  (sheafAddCommGrpToCommGrpSheafTypeObj J A) U.unop x y
                refine hadd.trans ?_
                let X := forgetAddCommGrpSheaf J A
                change sheafAdd J
                    ((fst X X).hom.app U (Functor.LaxMonoidal.μ (sheafEvalFunctor J U.unop) X X (x, y)))
                    ((snd X X).hom.app U (Functor.LaxMonoidal.μ (sheafEvalFunctor J U.unop) X X (x, y))) =
                  sheafAdd J x y
                exact congrArg₂ (sheafAdd J)
                  (sheafEval_μ_fst J (X := X) (Y := X) U.unop x y)
                  (sheafEval_μ_snd J (X := X) (Y := X) U.unop x y) })
          (fun f ↦ by ext x; rfl)))
      (fun {A B} f ↦ by
        apply Sheaf.hom_ext; ext U x; rfl))

end SheafCommGrpEquiv

/-- **Abelian group objects in `Disc(Shv(N(C)))` are equivalent to `Sheaf J AddCommGrpCat.{u}`.** -/
def commGrpDiscSiteEquivSheafAddCommGrp
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))] :
    CommGrp (discreteObjectsCategory (siteSheafTopos J)) ≌
      CategoryTheory.Sheaf J AddCommGrpCat.{u} := by
  letI : CartesianMonoidalCategory (CategoryTheory.Sheaf J (Type u)) :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      ⟨_, terminalIsTerminal⟩ (fun X Y ↦ ⟨_, prodIsProd X Y⟩)
  letI : BraidedCategory (CategoryTheory.Sheaf J (Type u)) :=
    BraidedCategory.ofCartesianMonoidalCategory
  let e := discSiteSheafToposEquiv J
  haveI : PreservesFiniteProducts e.functor :=
    ⟨fun _ ↦ inferInstance⟩
  haveI : PreservesFiniteProducts e.inverse :=
    ⟨fun _ ↦ inferInstance⟩
  letI : e.functor.Monoidal := Functor.Monoidal.ofChosenFiniteProducts e.functor
  letI : e.functor.Braided := Functor.Braided.ofChosenFiniteProducts e.functor
  letI : e.inverse.Monoidal := Functor.Monoidal.ofChosenFiniteProducts e.inverse
  letI : e.inverse.Braided := Functor.Braided.ofChosenFiniteProducts e.inverse
  exact e.mapCommGrp.trans (commGrpSheafTypeEquivSheafAddCommGrp J)

end SiteToposSetup

/-! ### Section 2A: Additive functor commutation with `DoldKan.Γ` -/

section DoldKanAdditiveCommutation

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]
variable {ℬ : Type*} [Category* ℬ] [Abelian ℬ]

private theorem map_doldKan_termwise_mapMono (F : 𝒜 ⥤ ℬ) [F.Additive]
    (K : ChainComplex 𝒜 ℕ) {Δ Δ' : SimplexCategory} (i : Δ' ⟶ Δ) [Mono i] :
    F.map (AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono K i) =
      AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K) i := by
  by_cases h₁ : Δ = Δ'
  · subst h₁
    have hi : i = 𝟙 Δ := SimplexCategory.eq_id_of_mono i
    subst hi
    rw [AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono_id,
      AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono_id, F.map_id]
    rfl
  · by_cases h₂ : AlgebraicTopology.DoldKan.Isδ₀ i
    · rw [AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono_δ₀' K i h₂,
        AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono_δ₀' _ i h₂]
      rfl
    · rw [AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono_eq_zero K i h₁ h₂,
        AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono_eq_zero _ i h₁ h₂, F.map_zero]

/-- Any additive functor `F : 𝒜 ⥤ ℬ` between abelian categories commutes naturally with
`Abelian.DoldKan.Γ`. -/
def additiveFunctorMapDoldKanΓIso (F : 𝒜 ⥤ ℬ) [F.Additive] (K : ChainComplex 𝒜 ℕ) :
    ((Functor.whiskeringRight SimplexCategoryᵒᵖ 𝒜 ℬ).obj F).obj (Abelian.DoldKan.Γ.obj K) ≅
      Abelian.DoldKan.Γ.obj ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K) := by
  let eDiag (Δ : SimplexCategoryᵒᵖ) :
      Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ) ⋙ F ≅
        Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand
          ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K) Δ) :=
    Discrete.natIso fun _ ↦ Iso.refl _
  let σ : (Δ : SimplexCategoryᵒᵖ) →
      F.obj ((Abelian.DoldKan.Γ.obj K).obj Δ) ≅
        (Abelian.DoldKan.Γ.obj ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K)).obj Δ :=
    fun Δ ↦
      preservesColimitIso F (Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ)) ≪≫
        HasColimit.isoOfNatIso (eDiag Δ)
  refine NatIso.ofComponents σ ?_
  intro Δ₁ Δ₂ θ
  dsimp only [σ, Functor.whiskeringRight_obj_obj, Functor.comp_obj, Functor.comp_map]
  rw [← Iso.inv_comp_eq]
  apply colimit.hom_ext
  rintro ⟨A⟩
  have hι (Δ : SimplexCategoryᵒᵖ) (B : SimplicialObject.Splitting.IndexSet Δ) :
      Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand
          ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K) Δ) B ≫
        (σ Δ).inv =
        F.map (Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ) B) := by
    dsimp only [σ, eDiag, Iso.trans_inv]
    rw [← Category.assoc]
    have hstep : Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand
          ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K) Δ) B ≫
        (HasColimit.isoOfNatIso (eDiag Δ)).inv =
        colimit.ι (Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ) ⋙ F) ⟨B⟩ := by
      change colimit.ι _ ⟨B⟩ ≫ colimMap (eDiag Δ).inv = _
      rw [ι_colimMap]
      exact Category.id_comp _
    rw [hstep, ι_preservesColimitIso_inv]
  have h1 : Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ₁) A ≫
      (AlgebraicTopology.DoldKan.Γ₀.obj K).map θ =
      AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono K (image.ι (θ.unop ≫ A.e)) ≫
        Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ₂) (A.pull θ) :=
    AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand₀' K A θ
  have h2 : Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand
        ((F.mapHomologicalComplex _).obj K) Δ₁) A ≫
      (AlgebraicTopology.DoldKan.Γ₀.obj ((F.mapHomologicalComplex _).obj K)).map θ =
      AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono ((F.mapHomologicalComplex _).obj K)
        (image.ι (θ.unop ≫ A.e)) ≫
        Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand
          ((F.mapHomologicalComplex _).obj K) Δ₂) (A.pull θ) :=
    AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand₀' ((F.mapHomologicalComplex _).obj K) A θ
  rw [← Category.assoc]
  have hι1 : colimit.ι (Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K) Δ₁)) ⟨A⟩ ≫ (σ Δ₁).inv =
      F.map (Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ₁) A) := hι Δ₁ A
  rw [show (preservesColimitIso F (Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ₁)) ≪≫
        HasColimit.isoOfNatIso (eDiag Δ₁)).inv = (σ Δ₁).inv from rfl,
    show (preservesColimitIso F (Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ₂)) ≪≫
        HasColimit.isoOfNatIso (eDiag Δ₂)).hom = (σ Δ₂).hom from rfl,
    hι1, ← Category.assoc, ← F.map_comp]
  change F.map (Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ₁) A ≫
      (AlgebraicTopology.DoldKan.Γ₀.obj K).map θ) ≫ (σ Δ₂).hom =
    Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand
        ((F.mapHomologicalComplex _).obj K) Δ₁) A ≫
      (AlgebraicTopology.DoldKan.Γ₀.obj ((F.mapHomologicalComplex _).obj K)).map θ
  rw [h1, h2, F.map_comp, map_doldKan_termwise_mapMono F K, Category.assoc]
  congr 1
  rw [← hι Δ₂ (A.pull θ), Category.assoc, Iso.inv_hom_id, Category.comp_id]

end DoldKanAdditiveCommutation

/-! ### Section 2B: Dold–Kan simplicial presheaves, coinduced splitting, and mapping-space equivalence -/

section DoldKanPresheafMapping

variable {C : Type u} [SmallCategory C]

/-- The objectwise-Kan simplicial presheaf `forget (DK(K))` associated to a chain complex `K` of
abelian presheaves on `C`. -/
def doldKanPresheaf (K : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) : Cᵒᵖ ⥤ SSet.{u} :=
  (Abelian.DoldKan.Γ.obj K).flip ⋙
    (Functor.whiskeringRight SimplexCategoryᵒᵖ AddCommGrpCat.{u} (Type u)).obj
      (forget AddCommGrpCat.{u})

/-- Functoriality of `doldKanPresheaf` on chain maps. -/
def doldKanPresheafMap {K L : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ} (f : K ⟶ L) :
    doldKanPresheaf K ⟶ doldKanPresheaf L where
  app c :=
    { app Δ := (forget AddCommGrpCat.{u}).map (((Abelian.DoldKan.Γ.map f).app Δ).app c)
      naturality Δ₁ Δ₂ θ := by
        ext x
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app ((Abelian.DoldKan.Γ.map f).naturality θ) c) x
        exact h }
  naturality c d g := by
    ext Δ x
    have h := ConcreteCategory.congr_hom (((Abelian.DoldKan.Γ.map f).app Δ).naturality g) x
    exact h

theorem doldKanPresheafMap_id (K : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) :
    doldKanPresheafMap (𝟙 K) = 𝟙 (doldKanPresheaf K) := by
  ext c Δ x
  have h := congrArg (fun φ : Abelian.DoldKan.Γ.obj K ⟶ Abelian.DoldKan.Γ.obj K ↦
    (φ.app Δ).app c x) (Abelian.DoldKan.Γ.map_id K)
  exact h

theorem doldKanPresheafMap_comp {K L M : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (f : K ⟶ L) (g : L ⟶ M) :
    doldKanPresheafMap (f ≫ g) = doldKanPresheafMap f ≫ doldKanPresheafMap g := by
  ext c Δ x
  have h := congrArg (fun φ : Abelian.DoldKan.Γ.obj K ⟶ Abelian.DoldKan.Γ.obj M ↦
    (φ.app Δ).app c x) (Abelian.DoldKan.Γ.map_comp f g)
  exact h

/-- Evaluation of `doldKanPresheaf K` at `c : Cᵒᵖ` is naturally isomorphic to `doldKanSSet` applied
to the evaluated chain complex `K(c)`. -/
def doldKanPresheafObjIso (K : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) (c : Cᵒᵖ) :
    (doldKanPresheaf K).obj c ≅
      doldKanSSet ((((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj c).mapHomologicalComplex _).obj K) :=
  ((Functor.whiskeringRight SimplexCategoryᵒᵖ AddCommGrpCat.{u} (Type u)).obj
    (forget AddCommGrpCat.{u})).mapIso
      (additiveFunctorMapDoldKanΓIso ((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj c) K)

private theorem kanComplex_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [X.KanComplex] : Y.KanComplex :=
  (kanComplex_iff_hornFilling Y).2 fun n i σ ↦ by
    obtain ⟨τ, hτ⟩ := (kanComplex_iff_hornFilling X).1 inferInstance n i (σ ≫ e.inv)
    refine ⟨τ ≫ e.hom, ?_⟩
    rw [← Category.assoc, hτ, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- `doldKanPresheaf K` is objectwise a Kan complex. -/
theorem kanComplex_doldKanPresheaf_obj (K : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) (c : Cᵒᵖ) :
    ((doldKanPresheaf K).obj c).KanComplex := by
  have : (doldKanSSet ((((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj c).mapHomologicalComplex _).obj K)).KanComplex :=
    kanComplex_doldKanSSet _
  exact kanComplex_of_iso (doldKanPresheafObjIso K c).symm

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `doldKanPresheafObjIso` in chain maps `f : K ⟶ L`. -/
theorem doldKanPresheafObjIso_naturality {K L : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (f : K ⟶ L) (c : Cᵒᵖ) :
    (doldKanPresheafMap f).app c ≫ (doldKanPresheafObjIso L c).hom =
      (doldKanPresheafObjIso K c).hom ≫
        doldKanSSetMap ((((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj c).mapHomologicalComplex _).map f) := by
  let E := (evaluation Cᵒᵖ AddCommGrpCat.{u}).obj c
  apply SSet.hom_ext; intro Δ
  suffices h : (E.map ((Abelian.DoldKan.Γ.map f).app Δ) ≫
      (additiveFunctorMapDoldKanΓIso E L).hom.app Δ) =
      (additiveFunctorMapDoldKanΓIso E K).hom.app Δ ≫
      (Abelian.DoldKan.Γ.map ((E.mapHomologicalComplex _).map f)).app Δ by
    apply ConcreteCategory.hom_ext; intro x
    have h' := congrArg (fun φ ↦ (forget AddCommGrpCat.{u}).map φ x) h
    exact h'
  apply (cancel_epi ((additiveFunctorMapDoldKanΓIso E K).inv.app Δ)).1
  have hinv : (additiveFunctorMapDoldKanΓIso E K).inv.app Δ ≫
      (additiveFunctorMapDoldKanΓIso E K).hom.app Δ = 𝟙 _ :=
    congrArg (fun η ↦ NatTrans.app η Δ) (additiveFunctorMapDoldKanΓIso E K).inv_hom_id
  rw [← Category.assoc _ ((additiveFunctorMapDoldKanΓIso E K).hom.app Δ), hinv, Category.id_comp]
  apply colimit.hom_ext
  rintro ⟨A⟩
  let eDiagK : Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ) ⋙ E ≅
      Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand ((E.mapHomologicalComplex _).obj K) Δ) :=
    Discrete.natIso fun _ ↦ Iso.refl _
  let eDiagL : Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand L Δ) ⋙ E ≅
      Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand ((E.mapHomologicalComplex _).obj L) Δ) :=
    Discrete.natIso fun _ ↦ Iso.refl _
  have hL : colimit.ι (Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand
        ((E.mapHomologicalComplex _).obj K) Δ)) ⟨A⟩ ≫
      (additiveFunctorMapDoldKanΓIso E K).inv.app Δ =
      E.map (Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ) A) := by
    change colimit.ι _ ⟨A⟩ ≫ (HasColimit.isoOfNatIso eDiagK).inv ≫
      (preservesColimitIso E (Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ))).inv = _
    rw [← Category.assoc]
    have hs : colimit.ι _ ⟨A⟩ ≫ (HasColimit.isoOfNatIso eDiagK).inv =
        colimit.ι (Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ) ⋙ E) ⟨A⟩ := by
      change colimit.ι _ ⟨A⟩ ≫ colimMap eDiagK.inv = _
      rw [ι_colimMap]; exact Category.id_comp _
    rw [hs, ι_preservesColimitIso_inv]
  rw [← Category.assoc, hL, ← Category.assoc, ← E.map_comp]
  have hΓ_inj (M : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) :
      ((AlgebraicTopology.DoldKan.Γ₀.splitting M).cofan Δ).inj A =
        Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand M Δ) A := by
    have h := AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand₀ M
      (SimplicialObject.Splitting.IndexSet.id A.1) (θ := A.e.op)
      (rfl : A.e ≫ 𝟙 A.1.unop = A.e ≫ (SimplicialObject.Splitting.IndexSet.id A.1).e)
    rw [AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono_id] at h
    exact h.trans (Category.id_comp _)
  have hΓ_inj' (M : ChainComplex AddCommGrpCat.{u} ℕ) :
      ((AlgebraicTopology.DoldKan.Γ₀.splitting M).cofan Δ).inj A =
        Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand M Δ) A := by
    have h := AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand₀ M
      (SimplicialObject.Splitting.IndexSet.id A.1) (θ := A.e.op)
      (rfl : A.e ≫ 𝟙 A.1.unop = A.e ≫ (SimplicialObject.Splitting.IndexSet.id A.1).e)
    rw [AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono_id] at h
    exact h.trans (Category.id_comp _)
  have hΓ : Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ) A ≫
      (Abelian.DoldKan.Γ.map f).app Δ =
      f.f A.1.unop.len ≫ Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand L Δ) A := by
    rw [← hΓ_inj K, ← hΓ_inj L]
    exact (AlgebraicTopology.DoldKan.Γ₀.splitting K).ι_desc Δ
      (fun A ↦ f.f A.1.unop.len ≫ ((AlgebraicTopology.DoldKan.Γ₀.splitting L).cofan Δ).inj A) A
  have hΓ' : Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand ((E.mapHomologicalComplex _).obj K) Δ) A ≫
      (Abelian.DoldKan.Γ.map ((E.mapHomologicalComplex _).map f)).app Δ =
      E.map (f.f A.1.unop.len) ≫
        Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand ((E.mapHomologicalComplex _).obj L) Δ) A := by
    rw [← hΓ_inj' ((E.mapHomologicalComplex _).obj K), ← hΓ_inj' ((E.mapHomologicalComplex _).obj L)]
    exact (AlgebraicTopology.DoldKan.Γ₀.splitting ((E.mapHomologicalComplex _).obj K)).ι_desc Δ
      (fun A ↦ E.map (f.f A.1.unop.len) ≫
        ((AlgebraicTopology.DoldKan.Γ₀.splitting ((E.mapHomologicalComplex _).obj L)).cofan Δ).inj A) A
  rw [hΓ, E.map_comp, Category.assoc]
  have hR : E.map (Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand L Δ) A) ≫
      (additiveFunctorMapDoldKanΓIso E L).hom.app Δ =
      Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand ((E.mapHomologicalComplex _).obj L) Δ) A := by
    change E.map (Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand L Δ) A) ≫
      (preservesColimitIso E (Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand L Δ))).hom ≫
      (HasColimit.isoOfNatIso eDiagL).hom = _
    rw [← Category.assoc, ι_preservesColimitIso_hom]
    change colimit.ι _ ⟨A⟩ ≫ colimMap eDiagL.hom = _
    rw [ι_colimMap]; exact Category.id_comp _
  rw [hR]
  exact hΓ'.symm

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `additiveFunctorMapDoldKanΓIso F` in chain maps `f : K ⟶ L`. -/
private theorem additiveFunctorMapDoldKanΓIso_naturality
    {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] [Abelian 𝒜] [Abelian ℬ]
    (F : 𝒜 ⥤ ℬ) [F.Additive] {K L : ChainComplex 𝒜 ℕ} (f : K ⟶ L) (Δ : SimplexCategoryᵒᵖ) :
    F.map ((Abelian.DoldKan.Γ.map f).app Δ) ≫ (additiveFunctorMapDoldKanΓIso F L).hom.app Δ =
      (additiveFunctorMapDoldKanΓIso F K).hom.app Δ ≫
        (Abelian.DoldKan.Γ.map ((F.mapHomologicalComplex _).map f)).app Δ := by
  apply (cancel_epi ((additiveFunctorMapDoldKanΓIso F K).inv.app Δ)).1
  have hinv : (additiveFunctorMapDoldKanΓIso F K).inv.app Δ ≫
      (additiveFunctorMapDoldKanΓIso F K).hom.app Δ = 𝟙 _ :=
    congrArg (fun η ↦ NatTrans.app η Δ) (additiveFunctorMapDoldKanΓIso F K).inv_hom_id
  rw [← Category.assoc _ ((additiveFunctorMapDoldKanΓIso F K).hom.app Δ), hinv, Category.id_comp]
  apply colimit.hom_ext
  rintro ⟨A⟩
  let eDiagK : Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ) ⋙ F ≅
      Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand ((F.mapHomologicalComplex _).obj K) Δ) :=
    Discrete.natIso fun _ ↦ Iso.refl _
  let eDiagL : Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand L Δ) ⋙ F ≅
      Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand ((F.mapHomologicalComplex _).obj L) Δ) :=
    Discrete.natIso fun _ ↦ Iso.refl _
  have hL : colimit.ι (Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand
        ((F.mapHomologicalComplex _).obj K) Δ)) ⟨A⟩ ≫
      (additiveFunctorMapDoldKanΓIso F K).inv.app Δ =
      F.map (Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ) A) := by
    change colimit.ι _ ⟨A⟩ ≫ (HasColimit.isoOfNatIso eDiagK).inv ≫
      (preservesColimitIso F (Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ))).inv = _
    rw [← Category.assoc]
    have hs : colimit.ι _ ⟨A⟩ ≫ (HasColimit.isoOfNatIso eDiagK).inv =
        colimit.ι (Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ) ⋙ F) ⟨A⟩ := by
      change colimit.ι _ ⟨A⟩ ≫ colimMap eDiagK.inv = _
      rw [ι_colimMap]; exact Category.id_comp _
    rw [hs, ι_preservesColimitIso_inv]
  rw [← Category.assoc, hL, ← Category.assoc, ← F.map_comp]
  have hΓ_injA (M : ChainComplex 𝒜 ℕ) :
      ((AlgebraicTopology.DoldKan.Γ₀.splitting M).cofan Δ).inj A =
        Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand M Δ) A := by
    have h := AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand₀ M
      (SimplicialObject.Splitting.IndexSet.id A.1) (θ := A.e.op)
      (rfl : A.e ≫ 𝟙 A.1.unop = A.e ≫ (SimplicialObject.Splitting.IndexSet.id A.1).e)
    rw [AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono_id] at h
    exact h.trans (Category.id_comp _)
  have hΓ_injB (M : ChainComplex ℬ ℕ) :
      ((AlgebraicTopology.DoldKan.Γ₀.splitting M).cofan Δ).inj A =
        Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand M Δ) A := by
    have h := AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand₀ M
      (SimplicialObject.Splitting.IndexSet.id A.1) (θ := A.e.op)
      (rfl : A.e ≫ 𝟙 A.1.unop = A.e ≫ (SimplicialObject.Splitting.IndexSet.id A.1).e)
    rw [AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono_id] at h
    exact h.trans (Category.id_comp _)
  have hΓ : Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ) A ≫
      (Abelian.DoldKan.Γ.map f).app Δ =
      f.f A.1.unop.len ≫ Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand L Δ) A := by
    rw [← hΓ_injA K, ← hΓ_injA L]
    exact (AlgebraicTopology.DoldKan.Γ₀.splitting K).ι_desc Δ
      (fun A ↦ f.f A.1.unop.len ≫ ((AlgebraicTopology.DoldKan.Γ₀.splitting L).cofan Δ).inj A) A
  have hΓ' : Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand ((F.mapHomologicalComplex _).obj K) Δ) A ≫
      (Abelian.DoldKan.Γ.map ((F.mapHomologicalComplex _).map f)).app Δ =
      F.map (f.f A.1.unop.len) ≫
        Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand ((F.mapHomologicalComplex _).obj L) Δ) A := by
    rw [← hΓ_injB ((F.mapHomologicalComplex _).obj K), ← hΓ_injB ((F.mapHomologicalComplex _).obj L)]
    exact (AlgebraicTopology.DoldKan.Γ₀.splitting ((F.mapHomologicalComplex _).obj K)).ι_desc Δ
      (fun A ↦ F.map (f.f A.1.unop.len) ≫
        ((AlgebraicTopology.DoldKan.Γ₀.splitting ((F.mapHomologicalComplex _).obj L)).cofan Δ).inj A) A
  rw [hΓ, F.map_comp, Category.assoc]
  have hR : F.map (Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand L Δ) A) ≫
      (additiveFunctorMapDoldKanΓIso F L).hom.app Δ =
      Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand ((F.mapHomologicalComplex _).obj L) Δ) A := by
    change F.map (Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand L Δ) A) ≫
      (preservesColimitIso F (Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand L Δ))).hom ≫
      (HasColimit.isoOfNatIso eDiagL).hom = _
    rw [← Category.assoc, ι_preservesColimitIso_hom]
    change colimit.ι _ ⟨A⟩ ≫ colimMap eDiagL.hom = _
    rw [ι_colimMap]; exact Category.id_comp _
  rw [hR]
  exact hΓ'.symm

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `additiveFunctorMapDoldKanΓIso` in natural transformations `η : F₁ ⟶ F₂` between
additive functors. -/
private theorem additiveFunctorMapDoldKanΓIso_naturality_functor
    {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] [Abelian 𝒜] [Abelian ℬ]
    {F₁ F₂ : 𝒜 ⥤ ℬ} [F₁.Additive] [F₂.Additive] (η : F₁ ⟶ F₂)
    (K : ChainComplex 𝒜 ℕ) (Δ : SimplexCategoryᵒᵖ) :
    η.app ((Abelian.DoldKan.Γ.obj K).obj Δ) ≫ (additiveFunctorMapDoldKanΓIso F₂ K).hom.app Δ =
      (additiveFunctorMapDoldKanΓIso F₁ K).hom.app Δ ≫
        (Abelian.DoldKan.Γ.map
          ({ f := fun k ↦ η.app (K.X k)
             comm' := fun i j _ ↦ (η.naturality (K.d i j)).symm } :
            (F₁.mapHomologicalComplex _).obj K ⟶ (F₂.mapHomologicalComplex _).obj K)).app Δ := by
  apply (cancel_epi ((additiveFunctorMapDoldKanΓIso F₁ K).inv.app Δ)).1
  have hinv : (additiveFunctorMapDoldKanΓIso F₁ K).inv.app Δ ≫
      (additiveFunctorMapDoldKanΓIso F₁ K).hom.app Δ = 𝟙 _ :=
    congrArg (fun ξ ↦ NatTrans.app ξ Δ) (additiveFunctorMapDoldKanΓIso F₁ K).inv_hom_id
  rw [← Category.assoc _ ((additiveFunctorMapDoldKanΓIso F₁ K).hom.app Δ), hinv, Category.id_comp]
  apply colimit.hom_ext; rintro ⟨A⟩
  let eDiag1 : Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ) ⋙ F₁ ≅
      Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand ((F₁.mapHomologicalComplex _).obj K) Δ) :=
    Discrete.natIso fun _ ↦ Iso.refl _
  let eDiag2 : Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ) ⋙ F₂ ≅
      Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand ((F₂.mapHomologicalComplex _).obj K) Δ) :=
    Discrete.natIso fun _ ↦ Iso.refl _
  have hL : colimit.ι (Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand
        ((F₁.mapHomologicalComplex _).obj K) Δ)) ⟨A⟩ ≫
      (additiveFunctorMapDoldKanΓIso F₁ K).inv.app Δ =
      F₁.map (Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ) A) := by
    change colimit.ι _ ⟨A⟩ ≫ (HasColimit.isoOfNatIso eDiag1).inv ≫
      (preservesColimitIso F₁ (Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ))).inv = _
    rw [← Category.assoc]
    have hs : colimit.ι _ ⟨A⟩ ≫ (HasColimit.isoOfNatIso eDiag1).inv =
        colimit.ι (Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ) ⋙ F₁) ⟨A⟩ := by
      change colimit.ι _ ⟨A⟩ ≫ colimMap eDiag1.inv = _
      rw [ι_colimMap]; exact Category.id_comp _
    rw [hs, ι_preservesColimitIso_inv]
  have hR : F₂.map (Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ) A) ≫
      (additiveFunctorMapDoldKanΓIso F₂ K).hom.app Δ =
      Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand ((F₂.mapHomologicalComplex _).obj K) Δ) A := by
    change F₂.map (Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ) A) ≫
      (preservesColimitIso F₂ (Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ))).hom ≫
      (HasColimit.isoOfNatIso eDiag2).hom = _
    rw [← Category.assoc, ι_preservesColimitIso_hom]
    change colimit.ι _ ⟨A⟩ ≫ colimMap eDiag2.hom = _
    rw [ι_colimMap]; exact Category.id_comp _
  have hΓ_inj (M : ChainComplex ℬ ℕ) :
      ((AlgebraicTopology.DoldKan.Γ₀.splitting M).cofan Δ).inj A =
        Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand M Δ) A := by
    have h := AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand₀ M
      (SimplicialObject.Splitting.IndexSet.id A.1) (θ := A.e.op)
      (rfl : A.e ≫ 𝟙 A.1.unop = A.e ≫ (SimplicialObject.Splitting.IndexSet.id A.1).e)
    rw [AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono_id] at h
    exact h.trans (Category.id_comp _)
  have hnat : F₁.map (Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ) A) ≫
      η.app ((Abelian.DoldKan.Γ.obj K).obj Δ) =
      η.app (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ A) ≫
        F₂.map (Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ) A) :=
    η.naturality (Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K Δ) A)
  rw [← Category.assoc, hL, ← Category.assoc, hnat, Category.assoc, hR]
  symm
  change Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand ((F₁.mapHomologicalComplex _).obj K) Δ) A ≫ _ = _
  rw [← hΓ_inj ((F₁.mapHomologicalComplex _).obj K), ← hΓ_inj ((F₂.mapHomologicalComplex _).obj K)]
  exact (AlgebraicTopology.DoldKan.Γ₀.splitting ((F₁.mapHomologicalComplex _).obj K)).ι_desc Δ
    (fun A ↦ η.app (K.X A.1.unop.len) ≫
      ((AlgebraicTopology.DoldKan.Γ₀.splitting ((F₂.mapHomologicalComplex _).obj K)).cofan Δ).inj A) A

/-- **Strict mapping space out of a discrete presheaf into `doldKanPresheaf K`.**
For every discrete presheaf `P : Cᵒᵖ ⥤ Type u` and chain complex `K` of abelian presheaves,
`Map(χ_P, forget(DK(K))) ≅ forget(DK(Γ_P K))`. -/
def simplicialPresheafMappingSpaceConstantDoldKanIso (P : Cᵒᵖ ⥤ Type u)
    (K : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) :
    letI := discretePresheafSectionsFunctor_additive P
    simplicialPresheafMappingSpace (constantSimplicialPresheaf P) (doldKanPresheaf K) ≅
      doldKanSSet (((discretePresheafSectionsFunctor P).mapHomologicalComplex _).obj K) := by
  letI := discretePresheafSectionsFunctor_additive P
  let step1 : simplicialPresheafMappingSpace (constantSimplicialPresheaf P) (doldKanPresheaf K) ≅
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ AddCommGrpCat.{u} (Type u)).obj
        (forget AddCommGrpCat.{u})).obj
          (((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj
            (discretePresheafSectionsFunctor P)).obj (Abelian.DoldKan.Γ.obj K)) :=
    NatIso.ofComponents (fun n ↦
      Equiv.toIso
        { toFun := fun α ↦
            { app := fun c x ↦ (α.app c).app n (x, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 n.unop))
              naturality := fun {c d} f x ↦
                (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality f) n)
                  ((x, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 n.unop)) :
                    P.obj c × (SSet.stdSimplex.obj n.unop).obj n)).symm }
          invFun := fun s ↦
            { app := fun c ↦
                { app := fun m ↦ TypeCat.ofHom fun p ↦
                    ((Abelian.DoldKan.Γ.obj K).map (SSet.stdSimplex.objEquiv.{u} p.2).op).app c
                      (s.app c p.1)
                  naturality := fun {m k} θ ↦ by
                    ext ⟨x, τ⟩
                    change ((Abelian.DoldKan.Γ.obj K).map
                        (θ.unop ≫ SSet.stdSimplex.objEquiv.{u} τ).op).app c (s.app c x) =
                      ((Abelian.DoldKan.Γ.obj K).map θ).app c
                        (((Abelian.DoldKan.Γ.obj K).map (SSet.stdSimplex.objEquiv.{u} τ).op).app c
                          (s.app c x))
                    rw [op_comp, (Abelian.DoldKan.Γ.obj K).map_comp]
                    rfl }
              naturality := fun {c d} f ↦ by
                ext m ⟨x, τ⟩
                have h1 := ConcreteCategory.congr_hom
                  (((Abelian.DoldKan.Γ.obj K).map (SSet.stdSimplex.objEquiv.{u} τ).op).naturality f)
                  (s.app c x)
                have h2 : (((Abelian.DoldKan.Γ.obj K).obj n).map f) (s.app c x) =
                    s.app d (P.map f x) := s.naturality f x
                change ((Abelian.DoldKan.Γ.obj K).map (SSet.stdSimplex.objEquiv.{u} τ).op).app d
                    (s.app d (P.map f x)) = _
                rw [← h2]
                exact h1 }
          left_inv := fun α ↦ by
            apply NatTrans.ext; funext c; ext m ⟨x, τ⟩
            have hnat := ConcreteCategory.congr_hom
              ((α.app c).naturality (SSet.stdSimplex.objEquiv.{u} τ).op)
              ((x, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 n.unop)) :
                P.obj c × (SSet.stdSimplex.obj n.unop).obj n)
            refine hnat.symm.trans ?_
            change (α.app c).app m (x, SSet.stdSimplex.objEquiv.{u}.symm (SSet.stdSimplex.objEquiv.{u} τ ≫ 𝟙 n.unop)) =
              (α.app c).app m (x, τ)
            rw [Category.comp_id, Equiv.symm_apply_apply]
          right_inv := fun s ↦ by
            apply DiscretePresheafSection.ext; funext c x
            change ((Abelian.DoldKan.Γ.obj K).map
              (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 n.unop))).op).app c
                (s.app c x) = s.app c x
            rw [Equiv.apply_symm_apply, op_id, (Abelian.DoldKan.Γ.obj K).map_id]
            rfl })
      (fun {n m} θ ↦ by
        ext α
        apply DiscretePresheafSection.ext; funext c x
        have hnat := ConcreteCategory.congr_hom ((α.app c).naturality θ)
          ((x, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 n.unop)) :
            P.obj c × (SSet.stdSimplex.obj n.unop).obj n)
        refine Eq.trans ?_ hnat
        change (α.app c).app m (x, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 m.unop ≫ θ.unop)) =
          (α.app c).app m (x, SSet.stdSimplex.objEquiv.{u}.symm (θ.unop ≫ 𝟙 n.unop))
        rw [Category.id_comp, Category.comp_id])
  exact step1 ≪≫ ((Functor.whiskeringRight SimplexCategoryᵒᵖ AddCommGrpCat.{u} (Type u)).obj
    (forget AddCommGrpCat.{u})).mapIso
      (additiveFunctorMapDoldKanΓIso (discretePresheafSectionsFunctor P) K)

/-- Simplicial homotopy equivalence between simplicial sets (explicit structure so products and
retracts of simplicial homotopy equivalences are immediate). -/
structure SimplicialHomotopyEquiv (X Y : SSet.{u}) where
  toFun : X ⟶ Y
  invFun : Y ⟶ X
  leftHomotopy : X ⊗ (Δ[1] : SSet.{u}) ⟶ X
  left_zero : lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ leftHomotopy = toFun ≫ invFun
  left_one : lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ leftHomotopy = 𝟙 X
  rightHomotopy : Y ⊗ (Δ[1] : SSet.{u}) ⟶ Y
  right_zero : lift (𝟙 Y) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ rightHomotopy = invFun ≫ toFun
  right_one : lift (𝟙 Y) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ rightHomotopy = 𝟙 Y

/-- Every simplicial homotopy equivalence is a geometric weak equivalence of simplicial sets. -/
theorem simplicialGeometricWeakEquivalences_of_simplicialHomotopyEquiv {X Y : SSet.{u}}
    (e : SimplicialHomotopyEquiv X Y) :
    simplicialGeometricWeakEquivalences e.toFun := by
  let Q := LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}
  have hpt (Z : SSet.{u}) :
      Q.map (lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) =
      Q.map (lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) := by
    have hfst : simplicialGeometricWeakEquivalences (fst Z (Δ[1] : SSet.{u})) := by
      let t : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
      have ht := simplicialGeometricWeakEquivalences_tensor (𝟙 Z) t
        (simplicialGeometricWeakEquivalences.id_mem Z)
        (simplicialGeometricWeakEquivalences_stdSimplex t)
      have : IsIso (fst Z (Δ[0] : SSet.{u})) := by
        refine ⟨lift (𝟙 Z) (stdSimplex.isTerminalObj₀.from Z), ?_, lift_fst _ _⟩
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have h : (𝟙 Z ⊗ₘ t) ≫ fst Z Δ[0] = fst Z (Δ[1] : SSet.{u}) := by
        rw [tensorHom_fst, Category.comp_id]
      rw [← h, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
      exact ht
    have : IsIso (Q.map (fst Z (Δ[1] : SSet.{u}))) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hfst
    apply (cancel_mono (Q.map (fst Z (Δ[1] : SSet.{u})))).1
    rw [← Q.map_comp, ← Q.map_comp, lift_fst, lift_fst]
  have h1 : Q.map e.toFun ≫ Q.map e.invFun = 𝟙 (Q.obj X) := by
    rw [← Q.map_comp, ← e.left_zero, Q.map_comp, hpt X, ← Q.map_comp, e.left_one, Q.map_id]
  have h2 : Q.map e.invFun ≫ Q.map e.toFun = 𝟙 (Q.obj Y) := by
    rw [← Q.map_comp, ← e.right_zero, Q.map_comp, hpt Y, ← Q.map_comp, e.right_one, Q.map_id]
  have : IsIso (Q.map e.toFun) := ⟨⟨Q.map e.invFun, h1, h2⟩⟩
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 this

/-- Every trivial Kan fibration `q : X ⟶ Y` of simplicial sets admits a simplicial homotopy
equivalence structure (using that every simplicial set is cofibrant). -/
def simplicialHomotopyEquiv_of_trivialFibration {X Y : SSet.{u}} (q : X ⟶ Y)
    (hq : letI := kanQuillenModelCategory.{u}; trivialFibrations SSet.{u} q) :
    SimplicialHomotopyEquiv X Y := by
  letI := kanQuillenModelCategory.{u}
  have hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp q := by
    rw [← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
    exact hq
  -- Section `s : Y ⟶ X` via lifting `∅ ↪ Y` against `q`.
  have hinit : Mono (initial.to Y) := initialIsInitial.mono_from (initial.to Y)
  have sqS : CommSq (initial.to X) (initial.to Y) q (𝟙 Y) := ⟨initial.hom_ext _ _⟩
  let lS := Classical.choice ((hrlp (initial.to Y) hinit).sq_hasLift sqS).exists_lift
  let s : Y ⟶ X := lS.l
  have hsq : s ≫ q = 𝟙 Y := lS.fac_right
  -- Left homotopy `H : X ⊗ Δ[1] ⟶ X` from `q ≫ s` to `𝟙 X` via `X ⊗ ∂Δ[1] ↪ X ⊗ Δ[1]`.
  let i : X ⊗ (SSet.boundary 1 : SSet.{u}) ⟶ X ⊗ (Δ[1] : SSet.{u}) := X ◁ (SSet.boundary 1).ι
  have hi : Mono i := by
    have (Δ : SimplexCategoryᵒᵖ) : Mono (i.app Δ) := by
      rw [mono_iff_injective]
      rintro ⟨x₁, ⟨s₁, hs₁⟩⟩ ⟨x₂, ⟨s₂, hs₂⟩⟩ h
      change (x₁, s₁) = (x₂, s₂) at h
      injection h with hx hs
      subst hx; subst hs; rfl
    exact NatTrans.mono_of_mono_app i
  have hbdry_const {Δ : SimplexCategoryᵒᵖ} (τ : (SSet.boundary 1 : SSet.{u}).obj Δ)
      (k : Fin (Δ.unop.len + 1)) :
      (SSet.stdSimplex.objEquiv.{u} τ.1).toOrderHom k =
        (SSet.stdSimplex.objEquiv.{u} τ.1).toOrderHom 0 := by
    have hmem : τ.1 ∈ (SSet.boundary 1 : (Δ[1] : SSet.{u}).Subcomplex).obj Δ := τ.2
    obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range τ.1).1 hmem
    have hne_k : (SSet.stdSimplex.objEquiv.{u} τ.1).toOrderHom k ≠ j := fun h ↦ hj ⟨k, h⟩
    have hne_0 : (SSet.stdSimplex.objEquiv.{u} τ.1).toOrderHom 0 ≠ j := fun h ↦ hj ⟨0, h⟩
    have hfin2 : ∀ a b c : Fin 2, a ≠ c → b ≠ c → a = b := by decide
    exact hfin2 _ _ j hne_k hne_0
  let u : X ⊗ (SSet.boundary 1 : SSet.{u}) ⟶ X :=
    { app := fun Δ ↦ TypeCat.ofHom fun p ↦
        if (SSet.stdSimplex.objEquiv.{u} p.2.1).toOrderHom 0 = 0 then (q ≫ s).app Δ p.1 else p.1
      naturality := fun {Δ₁ Δ₂} θ ↦ by
        ext ⟨x, τ⟩
        have hτ : (SSet.stdSimplex.objEquiv.{u} (((SSet.boundary 1 : SSet.{u}).map θ τ).1)).toOrderHom 0 =
            (SSet.stdSimplex.objEquiv.{u} τ.1).toOrderHom 0 :=
          hbdry_const τ (θ.unop.toOrderHom 0)
        change (if (SSet.stdSimplex.objEquiv.{u} (((SSet.boundary 1 : SSet.{u}).map θ τ).1)).toOrderHom 0 = 0
            then (q ≫ s).app Δ₂ (X.map θ x) else X.map θ x) =
          X.map θ (if (SSet.stdSimplex.objEquiv.{u} τ.1).toOrderHom 0 = 0
            then (q ≫ s).app Δ₁ x else x)
        rw [hτ]
        split_ifs
        · exact ConcreteCategory.congr_hom ((q ≫ s).naturality θ) x
        · rfl }
  let v : X ⊗ (Δ[1] : SSet.{u}) ⟶ Y := fst X (Δ[1] : SSet.{u}) ≫ q
  have sqH : CommSq u i q v := ⟨by
    apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; rintro ⟨x, τ⟩
    change q.app Δ (if (SSet.stdSimplex.objEquiv.{u} τ.1).toOrderHom 0 = 0
        then (q ≫ s).app Δ x else x) = q.app Δ x
    split_ifs
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (by rw [Category.assoc, hsq, Category.comp_id] :
        (q ≫ s) ≫ q = q) Δ) x
    · rfl⟩
  let lH := Classical.choice ((hrlp i hi).sq_hasLift sqH).exists_lift
  refine
    { toFun := q
      invFun := s
      leftHomotopy := lH.l
      left_zero := by
        apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro x
        let pt0 : (SSet.boundary 1 : SSet.{u}).obj Δ :=
          ⟨(SSet.const (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) : X ⟶ (Δ[1] : SSet.{u})).app Δ x,
            (SSet.mem_boundary_iff_notMem_range _).2 ⟨(1 : Fin 2), by
              rintro ⟨k, hk⟩
              change (0 : Fin 2) = 1 at hk
              exact absurd hk (by decide)⟩⟩
        have hf := ConcreteCategory.congr_hom (NatTrans.congr_app lH.fac_left Δ)
          ((x, pt0) : X.obj Δ × (SSet.boundary 1 : SSet.{u}).obj Δ)
        exact hf
      left_one := by
        apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro x
        let pt1 : (SSet.boundary 1 : SSet.{u}).obj Δ :=
          ⟨(SSet.const (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) : X ⟶ (Δ[1] : SSet.{u})).app Δ x,
            (SSet.mem_boundary_iff_notMem_range _).2 ⟨(0 : Fin 2), by
              rintro ⟨k, hk⟩
              change (1 : Fin 2) = 0 at hk
              exact absurd hk (by decide)⟩⟩
        have hf := ConcreteCategory.congr_hom (NatTrans.congr_app lH.fac_left Δ)
          ((x, pt1) : X.obj Δ × (SSet.boundary 1 : SSet.{u}).obj Δ)
        exact hf
      rightHomotopy := fst Y (Δ[1] : SSet.{u})
      right_zero := by rw [lift_fst, hsq]
      right_one := by rw [lift_fst] }

/-- Contravariant `ihom(-, Z)` carries a simplicial homotopy equivalence to a simplicial homotopy
equivalence. -/
def SimplicialHomotopyEquiv.ihom {X Y : SSet.{u}} (e : SimplicialHomotopyEquiv X Y) (Z : SSet.{u}) :
    SimplicialHomotopyEquiv ((CategoryTheory.ihom Y).obj Z) ((CategoryTheory.ihom X).obj Z) :=
  let mkHomotopy {A : SSet.{u}} (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ A) :
      ((CategoryTheory.ihom A).obj Z) ⊗ (Δ[1] : SSet.{u}) ⟶ (CategoryTheory.ihom A).obj Z :=
    MonoidalClosed.curry <|
      (lift (lift (fst A _) (snd _ _ ≫ snd _ _) ≫ H) (snd _ _ ≫ fst _ _)) ≫
        (CategoryTheory.ihom.ev A).app Z
  have hmk {A : SSet.{u}} (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ A) (j : Fin 2)
      {g : A ⟶ A} (hg : lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm j)) ≫ H = g) :
      lift (𝟙 ((CategoryTheory.ihom A).obj Z)) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm j)) ≫
        mkHomotopy H = (MonoidalClosed.pre g).app Z := by
    apply MonoidalClosed.uncurry_injective
    dsimp only [mkHomotopy]
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_pre]
    have hcomp : (A ◁ lift (𝟙 ((CategoryTheory.ihom A).obj Z))
          (SSet.const (stdSimplex.obj₀Equiv.{u}.symm j))) ≫
        lift (lift (fst A _) (snd _ _ ≫ snd _ _) ≫ H) (snd _ _ ≫ fst _ _) =
        g ▷ ((CategoryTheory.ihom A).obj Z) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ← Category.assoc, whiskerRight_fst]
        have h1 : (A ◁ lift (𝟙 ((CategoryTheory.ihom A).obj Z))
              (SSet.const (stdSimplex.obj₀Equiv.{u}.symm j))) ≫
            lift (fst A _) (snd _ _ ≫ snd _ _) =
            fst A _ ≫ lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm j)) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, SSet.comp_const]
        rw [h1, Category.assoc, hg]
      · simp
    rw [← Category.assoc, hcomp]
  { toFun := (MonoidalClosed.pre e.toFun).app Z
    invFun := (MonoidalClosed.pre e.invFun).app Z
    leftHomotopy := mkHomotopy e.rightHomotopy
    left_zero := (hmk e.rightHomotopy 0 e.right_zero).trans (by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_pre, comp_whiskerRight, Category.assoc,
        ← MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_eq, ← Category.assoc,
        ← MonoidalCategory.whisker_exchange, Category.assoc])
    left_one := (hmk e.rightHomotopy 1 e.right_one).trans (by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_pre, id_whiskerRight, Category.id_comp,
        MonoidalClosed.uncurry_id_eq_ev])
    rightHomotopy := mkHomotopy e.leftHomotopy
    right_zero := (hmk e.leftHomotopy 0 e.left_zero).trans (by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_pre, comp_whiskerRight, Category.assoc,
        ← MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_eq, ← Category.assoc,
        ← MonoidalCategory.whisker_exchange, Category.assoc])
    right_one := (hmk e.leftHomotopy 1 e.left_one).trans (by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_pre, id_whiskerRight, Category.id_comp,
        MonoidalClosed.uncurry_id_eq_ev]) }

/-- Arbitrary products of simplicial homotopy equivalences are simplicial homotopy equivalences. -/
def SimplicialHomotopyEquiv.pi {ι : Type u} {X Y : ι → SSet.{u}}
    (e : ∀ i, SimplicialHomotopyEquiv (X i) (Y i)) :
    SimplicialHomotopyEquiv (∏ᶜ X) (∏ᶜ Y) where
  toFun := Limits.Pi.map fun i ↦ (e i).toFun
  invFun := Limits.Pi.map fun i ↦ (e i).invFun
  leftHomotopy := Limits.Pi.lift fun i ↦
    ((Limits.Pi.π X i) ▷ (Δ[1] : SSet.{u})) ≫ (e i).leftHomotopy
  left_zero := by
    apply Limits.Pi.hom_ext; intro i
    rw [Category.assoc, limit.lift_π]
    change lift (𝟙 (∏ᶜ X)) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0)) ≫
      (Limits.Pi.π X i ▷ (Δ[1] : SSet.{u})) ≫ (e i).leftHomotopy = _
    have h : lift (𝟙 (∏ᶜ X)) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0)) ≫
        (Limits.Pi.π X i ▷ (Δ[1] : SSet.{u})) =
        Limits.Pi.π X i ≫ lift (𝟙 (X i)) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, h, Category.assoc, (e i).left_zero, Category.assoc,
      Limits.Pi.map_π, Limits.Pi.map_π_assoc]
  left_one := by
    apply Limits.Pi.hom_ext; intro i
    rw [Category.assoc, limit.lift_π, Category.id_comp]
    change lift (𝟙 (∏ᶜ X)) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1)) ≫
      (Limits.Pi.π X i ▷ (Δ[1] : SSet.{u})) ≫ (e i).leftHomotopy = _
    have h : lift (𝟙 (∏ᶜ X)) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1)) ≫
        (Limits.Pi.π X i ▷ (Δ[1] : SSet.{u})) =
        Limits.Pi.π X i ≫ lift (𝟙 (X i)) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, h, Category.assoc, (e i).left_one, Category.comp_id]
  rightHomotopy := Limits.Pi.lift fun i ↦
    ((Limits.Pi.π Y i) ▷ (Δ[1] : SSet.{u})) ≫ (e i).rightHomotopy
  right_zero := by
    apply Limits.Pi.hom_ext; intro i
    rw [Category.assoc, limit.lift_π]
    change lift (𝟙 (∏ᶜ Y)) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0)) ≫
      (Limits.Pi.π Y i ▷ (Δ[1] : SSet.{u})) ≫ (e i).rightHomotopy = _
    have h : lift (𝟙 (∏ᶜ Y)) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0)) ≫
        (Limits.Pi.π Y i ▷ (Δ[1] : SSet.{u})) =
        Limits.Pi.π Y i ≫ lift (𝟙 (Y i)) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, h, Category.assoc, (e i).right_zero, Category.assoc,
      Limits.Pi.map_π, Limits.Pi.map_π_assoc]
  right_one := by
    apply Limits.Pi.hom_ext; intro i
    rw [Category.assoc, limit.lift_π, Category.id_comp]
    change lift (𝟙 (∏ᶜ Y)) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1)) ≫
      (Limits.Pi.π Y i ▷ (Δ[1] : SSet.{u})) ≫ (e i).rightHomotopy = _
    have h : lift (𝟙 (∏ᶜ Y)) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1)) ≫
        (Limits.Pi.π Y i ▷ (Δ[1] : SSet.{u})) =
        Limits.Pi.π Y i ≫ lift (𝟙 (Y i)) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, h, Category.assoc, (e i).right_one, Category.comp_id]

/-- Geometric weak equivalences of simplicial sets are closed under retracts. -/
theorem simplicialGeometricWeakEquivalences_of_retract {X Y X' Y' : SSet.{u}}
    {f : X ⟶ Y} {g : X' ⟶ Y'}
    (iX : X ⟶ X') (rX : X' ⟶ X) (hX : iX ≫ rX = 𝟙 X)
    (iY : Y ⟶ Y') (rY : Y' ⟶ Y) (hY : iY ≫ rY = 𝟙 Y)
    (h1 : f ≫ iY = iX ≫ g) (h2 : g ≫ rY = rX ≫ f)
    (hg : simplicialGeometricWeakEquivalences g) :
    simplicialGeometricWeakEquivalences f := by
  let Q := LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}
  have : IsIso (Q.map g) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map g).1 hg
  let k : Q.obj Y ⟶ Q.obj X := Q.map iY ≫ inv (Q.map g) ≫ Q.map rX
  have hk1 : Q.map f ≫ k = 𝟙 (Q.obj X) := by
    dsimp only [k]
    rw [← Category.assoc, ← Q.map_comp, h1, Q.map_comp, Category.assoc, IsIso.hom_inv_id_assoc,
      ← Q.map_comp, hX, Q.map_id]
  have hk2 : k ≫ Q.map f = 𝟙 (Q.obj Y) := by
    dsimp only [k]
    rw [Category.assoc, Category.assoc, ← Q.map_comp, ← h2, Q.map_comp, IsIso.inv_hom_id_assoc,
      ← Q.map_comp, hY, Q.map_id]
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2 ⟨⟨k, hk1, hk2⟩⟩

/-- The coinduced simplicial presheaf `(R_v X)(W)_Δ = (v ⟶ W) → X_Δ` (explicit function space,
right adjoint to evaluation at `op v`). -/
def coinducedSSetPresheaf (v : C) (X : SSet.{u}) : Cᵒᵖ ⥤ SSet.{u} where
  obj W :=
    { obj := fun Δ ↦ (v ⟶ W.unop) → X.obj Δ
      map := fun θ ↦ TypeCat.ofHom fun φ f ↦ X.map θ (φ f)
      map_id := fun Δ ↦ by
        apply ConcreteCategory.hom_ext; intro φ; funext f
        exact ConcreteCategory.congr_hom (X.map_id Δ) (φ f)
      map_comp := fun θ₁ θ₂ ↦ by
        apply ConcreteCategory.hom_ext; intro φ; funext f
        exact ConcreteCategory.congr_hom (X.map_comp θ₁ θ₂) (φ f) }
  map {W₁ W₂} g :=
    { app := fun Δ ↦ TypeCat.ofHom fun φ f ↦ φ (f ≫ g.unop)
      naturality := fun _ _ _ ↦ rfl }
  map_id W := by
    apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro φ; funext f
    change φ (f ≫ 𝟙 W.unop) = φ f; rw [Category.comp_id]
  map_comp g₁ g₂ := by
    apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro φ; funext f
    change φ (f ≫ g₂.unop ≫ g₁.unop) = φ ((f ≫ g₂.unop) ≫ g₁.unop); rw [Category.assoc]

/-- Simplicial adjunction `Map(P, R_v X) ≅ ihom(P(v), X)` naturally in `P`. -/
def simplicialPresheafMappingSpaceCoinducedIso (P : Cᵒᵖ ⥤ SSet.{u}) (v : C) (X : SSet.{u}) :
    simplicialPresheafMappingSpace P (coinducedSSetPresheaf v X) ≅
      (CategoryTheory.ihom (P.obj (op v))).obj X :=
  NatIso.ofComponents (fun Δ ↦
    Equiv.toIso
      { toFun := fun α ↦
          { app := fun m g ↦ TypeCat.ofHom fun x ↦
              ((α.app (op v)).app m (x, SSet.stdSimplex.objEquiv.{u}.symm g.unop)) (𝟙 v)
            naturality := fun {m k} θ g ↦ by
              ext x
              have h1 := ConcreteCategory.congr_hom ((α.app (op v)).naturality θ)
                ((x, SSet.stdSimplex.objEquiv.{u}.symm g.unop) :
                  (P.obj (op v)).obj m × (SSet.stdSimplex.obj Δ.unop).obj m)
              exact congrFun h1 (𝟙 v) }
        invFun := fun β ↦
          { app := fun W ↦
              { app := fun m ↦ TypeCat.ofHom fun p f ↦
                  (β.app m (SSet.stdSimplex.objEquiv.{u} p.2).op) ((P.map f.op).app m p.1)
                naturality := fun {m k} θ ↦ by
                  ext ⟨x, τ⟩
                  funext f
                  have hP : (P.map f.op).app k ((P.obj W).map θ x) =
                      (P.obj (op v)).map θ ((P.map f.op).app m x) :=
                    ConcreteCategory.congr_hom ((P.map f.op).naturality θ) x
                  have hβ : (β.app k (((coyoneda.rightOp.obj Δ).unop.map θ)
                        (SSet.stdSimplex.objEquiv.{u} τ).op))
                      ((P.obj (op v)).map θ ((P.map f.op).app m x)) =
                      X.map θ ((β.app m (SSet.stdSimplex.objEquiv.{u} τ).op) ((P.map f.op).app m x)) :=
                    ConcreteCategory.congr_hom
                      (β.naturality θ (SSet.stdSimplex.objEquiv.{u} τ).op) ((P.map f.op).app m x)
                  change (β.app k (SSet.stdSimplex.objEquiv.{u}
                      ((SSet.stdSimplex.obj Δ.unop).map θ τ)).op)
                      ((P.map f.op).app k ((P.obj W).map θ x)) =
                    X.map θ ((β.app m (SSet.stdSimplex.objEquiv.{u} τ).op) ((P.map f.op).app m x))
                  rw [hP]
                  exact hβ }
            naturality := fun {W₁ W₂} g ↦ by
              apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨x, τ⟩
              funext f
              change (β.app m (SSet.stdSimplex.objEquiv.{u} τ).op)
                  ((P.map f.op).app m ((P.map g).app m x)) =
                (β.app m (SSet.stdSimplex.objEquiv.{u} τ).op)
                  ((P.map (f ≫ g.unop).op).app m x)
              rw [op_comp, P.map_comp]
              rfl }
        left_inv := fun α ↦ by
          apply NatTrans.ext; funext W
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨x, τ⟩
          funext f
          have hnat := ConcreteCategory.congr_hom
            (NatTrans.congr_app (α.naturality f.op) m)
            ((x, τ) : (P.obj W).obj m × (SSet.stdSimplex.obj Δ.unop).obj m)
          have h2 := congrFun hnat (𝟙 v)
          change ((α.app (op v)).app m ((P.map f.op).app m x,
              SSet.stdSimplex.objEquiv.{u}.symm (SSet.stdSimplex.objEquiv.{u} τ))) (𝟙 v) = _
          rw [Equiv.symm_apply_apply]
          refine h2.trans ?_
          change ((α.app W).app m (x, τ)) (𝟙 v ≫ f) = _
          rw [Category.id_comp]
        right_inv := fun β ↦ by
          apply Functor.HomObj.ext; funext m g; apply ConcreteCategory.hom_ext; intro x
          change (β.app m (SSet.stdSimplex.objEquiv.{u}
              (SSet.stdSimplex.objEquiv.{u}.symm g.unop)).op) ((P.map (𝟙 (op v))).app m x) =
            (β.app m g) x
          rw [Equiv.apply_symm_apply, P.map_id]
          rfl })
    (fun {Δ₁ Δ₂} θ ↦ by
      ext α; apply Functor.HomObj.ext; funext m g; ext x; rfl)

/-- Naturality of `simplicialPresheafMappingSpaceCoinducedIso` in `P`. -/
theorem simplicialPresheafMappingSpaceCoinducedIso_naturality {P Q : Cᵒᵖ ⥤ SSet.{u}} (q : Q ⟶ P)
    (v : C) (X : SSet.{u}) :
    simplicialPresheafMappingPrecomp (coinducedSSetPresheaf v X) q ≫
        (simplicialPresheafMappingSpaceCoinducedIso Q v X).hom =
      (simplicialPresheafMappingSpaceCoinducedIso P v X).hom ≫
        (MonoidalClosed.pre (q.app (op v))).app X := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre, ← Category.assoc, MonoidalCategory.whisker_exchange,
    Category.assoc, ← MonoidalClosed.uncurry_eq]
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; rintro ⟨x, α⟩
  rfl

/-- `doldKanPresheaf` commutes with `coinducedPresheafFunctor v` on single-degree complexes. -/
def doldKanPresheafSingleCoinducedIso (v : C) (M : AddCommGrpCat.{u}) (r : ℕ) :
    doldKanPresheaf (singleChainObj (coinducedPresheaf v M) r) ≅
      coinducedSSetPresheaf v (doldKanSSet (singleChainObj M r)) := by
  haveI : (coinducedPresheafFunctor v).Additive := ⟨by
    intro A B f g; ext W x; funext h; rfl⟩
  have hSingleIso : ((coinducedPresheafFunctor v).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (singleChainObj M r) ≅ singleChainObj (coinducedPresheaf v M) r :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k ↦ if h : k = r then
        (coinducedPresheafFunctor v).mapIso
          (eqToIso (by subst h; rfl) ≪≫
            HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) r M) ≪≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) r (coinducedPresheaf v M)).symm ≪≫
          eqToIso (by subst h; rfl)
      else
        Limits.IsZero.iso
          ((coinducedPresheafFunctor v).map_isZero
            (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) r M k h))
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) r (coinducedPresheaf v M) k h))
      (fun i j hij ↦ by
        by_cases hi : i = r
        · have hj : j ≠ r := by
            intro hj
            have hrel : r + 1 = r := by simp [hi, hj] at hij
            omega
          exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) r
            (coinducedPresheaf v M) j hj).eq_of_tgt _ _
        · exact ((coinducedPresheafFunctor v).map_isZero
            (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) r M i hi)).eq_of_src _ _)
  let step1 : doldKanPresheaf (singleChainObj (coinducedPresheaf v M) r) ≅
      doldKanPresheaf (((coinducedPresheafFunctor v).mapHomologicalComplex _).obj (singleChainObj M r)) :=
    { hom := doldKanPresheafMap hSingleIso.inv
      inv := doldKanPresheafMap hSingleIso.hom
      hom_inv_id := by rw [← doldKanPresheafMap_comp, hSingleIso.inv_hom_id, doldKanPresheafMap_id]
      inv_hom_id := by rw [← doldKanPresheafMap_comp, hSingleIso.hom_inv_id, doldKanPresheafMap_id] }
  let step2Iso := (additiveFunctorMapDoldKanΓIso (coinducedPresheafFunctor v) (singleChainObj M r)).symm
  let step2 : doldKanPresheaf (((coinducedPresheafFunctor v).mapHomologicalComplex _).obj (singleChainObj M r)) ≅
      coinducedSSetPresheaf v (doldKanSSet (singleChainObj M r)) :=
    NatIso.ofComponents (fun W ↦
      NatIso.ofComponents (fun Δ ↦
        (forget AddCommGrpCat.{u}).mapIso ((step2Iso.app Δ).app W))
        (fun {Δ₁ Δ₂} θ ↦ by
          apply ConcreteCategory.hom_ext; intro x
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (step2Iso.hom.naturality θ) W) x))
      (fun {W₁ W₂} g ↦ by
        apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro x
        exact ConcreteCategory.congr_hom ((step2Iso.hom.app Δ).naturality g) x)
  exact step1 ≪≫ step2

/-- `simplicialPresheafMappingSpace P -` preserves arbitrary products naturally in `P`. -/
def simplicialPresheafMappingSpacePiIso {ι : Type u} (P : Cᵒᵖ ⥤ SSet.{u})
    (F : ι → Cᵒᵖ ⥤ SSet.{u}) :
    simplicialPresheafMappingSpace P (∏ᶜ F) ≅ ∏ᶜ (fun i ↦ simplicialPresheafMappingSpace P (F i)) := by
  letI := diagramSimplicialEnrichment Cᵒᵖ
  haveI : PreservesLimitsOfShape (Discrete ι)
      ((eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op P)) :=
    ((diagramSimplicialTensorCotensor Cᵒᵖ).tensorHom.adj P).rightAdjoint_preservesLimits.preservesLimitsOfShape
  exact preservesLimitIso ((eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op P)) (Discrete.functor F) ≪≫
    HasLimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _)

/-- Naturality of `simplicialPresheafMappingSpacePiIso` in `P`. -/
theorem simplicialPresheafMappingSpacePiIso_naturality {ι : Type u} {P Q : Cᵒᵖ ⥤ SSet.{u}}
    (q : Q ⟶ P) (F : ι → Cᵒᵖ ⥤ SSet.{u}) :
    simplicialPresheafMappingPrecomp (∏ᶜ F) q ≫ (simplicialPresheafMappingSpacePiIso Q F).hom =
      (simplicialPresheafMappingSpacePiIso P F).hom ≫
        Limits.Pi.map (fun i ↦ simplicialPresheafMappingPrecomp (F i) q) := by
  let _ := diagramSimplicialEnrichment Cᵒᵖ
  apply Limits.Pi.hom_ext; intro i
  rw [Category.assoc, Category.assoc, Limits.Pi.map_π]
  have hπ (R : Cᵒᵖ ⥤ SSet.{u}) :
      (simplicialPresheafMappingSpacePiIso R F).hom ≫ Limits.Pi.π _ i =
        eHomWhiskerLeft SSet.{u} R (Limits.Pi.π F i) := by
    dsimp only [simplicialPresheafMappingSpacePiIso, Iso.trans_hom]
    rw [Category.assoc]
    let e : Discrete.functor F ⋙ (eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op R) ≅
        Discrete.functor (fun j ↦ simplicialPresheafMappingSpace R (F j)) :=
      Discrete.natIso fun _ ↦ Iso.refl _
    have h1 : (HasLimit.isoOfNatIso e).hom ≫
        Limits.Pi.π (fun j ↦ simplicialPresheafMappingSpace R (F j)) i =
        limit.π (Discrete.functor F ⋙ (eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op R)) ⟨i⟩ := by
      change (HasLimit.isoOfNatIso e).hom ≫
        limit.π (Discrete.functor fun j ↦ simplicialPresheafMappingSpace R (F j)) ⟨i⟩ = _
      rw [HasLimit.isoOfNatIso_hom_π]
      exact Category.comp_id _
    rw [h1, preservesLimitIso_hom_π]
    rfl
  rw [hπ Q, ← Category.assoc, hπ P]
  apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro α
  apply NatTrans.ext; funext W; apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro p
  rfl

/-- `doldKanPresheaf` of a product of single-degree complexes is isomorphic to the product of the
individual `doldKanPresheaf`s. -/
def doldKanPresheafSinglePiIso {ι : Type u} (B : ι → Cᵒᵖ ⥤ AddCommGrpCat.{u}) (r : ℕ) :
    doldKanPresheaf (singleChainObj (∏ᶜ B) r) ≅
      ∏ᶜ (fun i ↦ doldKanPresheaf (singleChainObj (B i) r)) := by
  -- Step 1: `singleChainObj (∏ᶜ B) r ≅ ∏ᶜ (fun i ↦ singleChainObj (B i) r)`
  let hSingle : singleChainObj (∏ᶜ B) r ≅ ∏ᶜ (fun i ↦ singleChainObj (B i) r) :=
    Limits.IsLimit.conePointUniqueUpToIso
      (by
        refine Limits.Fan.IsLimit.mk
          (Limits.Fan.mk (singleChainObj (∏ᶜ B) r)
            (fun i ↦ (HomologicalComplex.single _ _ r).map (Limits.Pi.π B i)))
          (fun s ↦
            { f := fun k ↦ if h : k = r then
                eqToHom (by subst h; rfl) ≫
                  (Limits.Pi.lift fun i ↦
                    (s.proj i).f r ≫
                      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) r (B i)).hom) ≫
                  (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) r (∏ᶜ B)).inv ≫
                  eqToHom (by subst h; rfl)
              else 0
              comm' := fun i j hij ↦ by
                by_cases hj : j = r
                · have hi : i ≠ r := by
                    intro hi; have hrel : r + 1 = r := by simp [hi, hj] at hij
                    omega
                  simp only [hi, ↓reduceDIte, zero_comp]
                  cases hj
                  have hzero : ∀ idx, (s.pt.d i r ≫ (s.proj idx).f r) = 0 := fun idx ↦ by
                    rw [← (s.proj idx).comm i r,
                      (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) r
                        (B idx) i hi).eq_of_tgt ((s.proj idx).f i) 0, zero_comp]
                  simp only [↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id]
                  rw [← Category.assoc]
                  have hl : s.pt.d i r ≫ Limits.Pi.lift (fun idx ↦
                      (s.proj idx).f r ≫
                        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) r (B idx)).hom) = 0 := by
                    apply Limits.Pi.hom_ext; intro idx
                    rw [zero_comp, Category.assoc, limit.lift_π]
                    change s.pt.d i r ≫ (s.proj idx).f r ≫ _ = 0
                    rw [← Category.assoc, hzero idx, zero_comp]
                  rw [hl, zero_comp]
                · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) r
                    (∏ᶜ B) j hj).eq_of_tgt _ _ })
          ?_ ?_
        · intro s i
          apply HomologicalComplex.hom_ext; intro k
          by_cases hk : k = r
          · cases hk
            simp only [HomologicalComplex.comp_f, ↓reduceDIte, eqToHom_refl, Category.id_comp,
              Category.comp_id]
            apply (cancel_mono (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) r (B i)).hom).1
            rw [Category.assoc, Category.assoc]
            have hnat : ((HomologicalComplex.single (Cᵒᵖ ⥤ AddCommGrpCat.{u}) (ComplexShape.down ℕ) r).map
                (Limits.Pi.π B i)).f r ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) r (B i)).hom =
                (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) r (∏ᶜ B)).hom ≫
                  Limits.Pi.π B i := by
              rw [HomologicalComplex.single_map_f_self, Category.assoc, Category.assoc,
                Iso.inv_hom_id, Category.comp_id]
            change (Limits.Pi.lift _) ≫ (HomologicalComplex.singleObjXSelf _ r (∏ᶜ B)).inv ≫
              (((HomologicalComplex.single _ _ r).map (Limits.Pi.π B i)).f r ≫
                (HomologicalComplex.singleObjXSelf _ r (B i)).hom) = _
            rw [hnat, Iso.inv_hom_id_assoc, limit.lift_π]
            rfl
          · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) r (B i) k hk).eq_of_tgt _ _
        · intro s m hm
          apply HomologicalComplex.hom_ext; intro k
          by_cases hk : k = r
          · cases hk
            simp only [↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id]
            apply (cancel_mono (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) r (∏ᶜ B)).hom).1
            rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
            apply Limits.Pi.hom_ext; intro i
            rw [limit.lift_π]
            change (m.f r ≫ (HomologicalComplex.singleObjXSelf _ r (∏ᶜ B)).hom) ≫ Limits.Pi.π B i =
              (s.proj i).f r ≫ (HomologicalComplex.singleObjXSelf _ r (B i)).hom
            have hi : m.f r ≫
                ((HomologicalComplex.single (Cᵒᵖ ⥤ AddCommGrpCat.{u}) (ComplexShape.down ℕ) r).map
                  (Limits.Pi.π B i)).f r = (s.proj i).f r := by
              simpa [HomologicalComplex.comp_f] using
                congrArg (fun φ : _ ⟶ singleChainObj (B i) r ↦ φ.f r) (hm i)
            rw [Category.assoc]
            have hnat : (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) r (∏ᶜ B)).hom ≫
                Limits.Pi.π B i =
                ((HomologicalComplex.single _ _ r).map (Limits.Pi.π B i)).f r ≫
                  (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) r (B i)).hom := by
              rw [HomologicalComplex.single_map_f_self, Category.assoc, Category.assoc,
                Iso.inv_hom_id, Category.comp_id]
            rw [hnat, ← Category.assoc, hi]
          · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) r (∏ᶜ B) k hk).eq_of_tgt _ _)
      (limit.isLimit _)
  -- Step 2: `doldKanPresheaf` preserves products (since `Γ` is an equivalence and `forget` preserves limits).
  have hDoldKanPi (K : ι → ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) :
      doldKanPresheaf (∏ᶜ K) ≅ ∏ᶜ (fun i ↦ doldKanPresheaf (K i)) := by
    let F : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ ⥤ Cᵒᵖ ⥤ SSet.{u} :=
      { obj := doldKanPresheaf
        map := doldKanPresheafMap
        map_id := doldKanPresheafMap_id
        map_comp := doldKanPresheafMap_comp }
    have hPres : PreservesLimitsOfShape (Discrete ι) F := by
      have : PreservesLimitsOfShape (Discrete ι)
          (Abelian.DoldKan.Γ (A := Cᵒᵖ ⥤ AddCommGrpCat.{u})) :=
        Abelian.DoldKan.equivalence.toAdjunction.rightAdjoint_preservesLimits.preservesLimitsOfShape
      refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
      refine evaluationJointlyReflectsLimits _ fun W ↦ ?_
      refine evaluationJointlyReflectsLimits _ fun Δ ↦ ?_
      have h1 : IsLimit (((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj W).mapCone
          (((evaluation SimplexCategoryᵒᵖ _).obj Δ).mapCone
            (Abelian.DoldKan.Γ.mapCone c))) :=
        isLimitOfPreserves ((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj W)
          (isLimitOfPreserves ((evaluation SimplexCategoryᵒᵖ _).obj Δ)
            (isLimitOfPreserves Abelian.DoldKan.Γ hc))
      exact isLimitOfPreserves (forget AddCommGrpCat.{u}) h1
    exact preservesLimitIso F (Discrete.functor K) ≪≫
      HasLimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _)
  exact
    { hom := doldKanPresheafMap hSingle.hom
      inv := doldKanPresheafMap hSingle.inv
      hom_inv_id := by rw [← doldKanPresheafMap_comp, hSingle.hom_inv_id, doldKanPresheafMap_id]
      inv_hom_id := by rw [← doldKanPresheafMap_comp, hSingle.inv_hom_id, doldKanPresheafMap_id] } ≪≫
    hDoldKanPi (fun i ↦ singleChainObj (B i) r)

/-- **Injective-sheaf mapping-space invariance (`#3920#issuecomment-8021472441` §1).**
For any injective abelian sheaf `E : Sheaf J AddCommGrpCat.{u}`, any degree `r : ℕ`, any discrete
presheaf `P : Cᵒᵖ ⥤ Type u`, and any projective trivial fibration `qP : QP ↠ χ_P`, precomposition
with `qP` induces a weak equivalence `Map(χ_P, K(iE, r)) ⟶ Map(QP, K(iE, r))`. -/
theorem weakEquivalence_mappingPrecomp_doldKan_single_of_injective
    (J : GrothendieckTopology C) (E : CategoryTheory.Sheaf J AddCommGrpCat.{u}) [Injective E]
    (r : ℕ) (P : Cᵒᵖ ⥤ Type u) {QP : Cᵒᵖ ⥤ SSet.{u}}
    (qP : QP ⟶ constantSimplicialPresheaf P)
    (hqP : letI := projectiveKanQuillenModelCategory Cᵒᵖ; trivialFibrations (Cᵒᵖ ⥤ SSet.{u}) qP) :
    simplicialGeometricWeakEquivalences
      (simplicialPresheafMappingPrecomp (doldKanPresheaf (singleChainObj E.obj r)) qP) := by
  -- Step 1: `qP.app (op v)` is a trivial Kan fibration at each `v : C`, hence a simplicial homotopy equivalence.
  have hqv (v : C) : letI := kanQuillenModelCategory.{u}; trivialFibrations SSet.{u} (qP.app (op v)) := by
    let _ := kanQuillenModelCategory.{u}
    have hfib : projectiveFibrations Cᵒᵖ SSet.{u} qP :=
      (projectiveKanQuillenModelCategory_fibrations Cᵒᵖ) ▸ hqP.1
    have hweq : diagramWeakEquivalences Cᵒᵖ SSet.{u} qP :=
      (projectiveKanQuillenModelCategory_weakEquivalences Cᵒᵖ) ▸ hqP.2
    exact ⟨hfib (op v), hweq (op v)⟩
  -- Step 2: For the product `∏_v R_v(E(v))`, precomposition with `qP` is a weak equivalence.
  let B : C → Cᵒᵖ ⥤ AddCommGrpCat.{u} := fun v ↦ coinducedPresheaf v (E.obj.obj (op v))
  let F : C → Cᵒᵖ ⥤ SSet.{u} := fun v ↦ doldKanPresheaf (singleChainObj (B v) r)
  let G : C → Cᵒᵖ ⥤ SSet.{u} := fun v ↦
    coinducedSSetPresheaf v (doldKanSSet (singleChainObj (E.obj.obj (op v)) r))
  let eFG : ∀ v, F v ≅ G v := fun v ↦ doldKanPresheafSingleCoinducedIso v (E.obj.obj (op v)) r
  have hProdWeq : simplicialGeometricWeakEquivalences
      (simplicialPresheafMappingPrecomp (doldKanPresheaf (singleChainObj (∏ᶜ B) r)) qP) := by
    let e1 : doldKanPresheaf (singleChainObj (∏ᶜ B) r) ≅ ∏ᶜ G :=
      doldKanPresheafSinglePiIso B r ≪≫ Limits.Pi.mapIso eFG
    -- Transport along `e1`
    have hnat1 : simplicialPresheafMappingPrecomp (doldKanPresheaf (singleChainObj (∏ᶜ B) r)) qP ≫
        (letI := diagramSimplicialEnrichment Cᵒᵖ; eHomWhiskerLeft SSet.{u} QP e1.hom) =
        (letI := diagramSimplicialEnrichment Cᵒᵖ; eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) e1.hom) ≫
        simplicialPresheafMappingPrecomp (∏ᶜ G) qP := by
      apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro α
      apply NatTrans.ext; funext W; apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro p
      rfl
    let _ := diagramSimplicialEnrichment Cᵒᵖ
    have : IsIso (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) e1.hom) :=
      ((eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op (constantSimplicialPresheaf P))).map_isIso e1.hom
    have : IsIso (eHomWhiskerLeft SSet.{u} QP e1.hom) :=
      ((eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op QP)).map_isIso e1.hom
    rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
      (eHomWhiskerLeft SSet.{u} QP e1.hom), hnat1,
      simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
    rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
      (simplicialPresheafMappingSpacePiIso QP G).hom,
      simplicialPresheafMappingSpacePiIso_naturality qP G,
      simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
    let eHomP : (∏ᶜ fun v ↦ simplicialPresheafMappingSpace (constantSimplicialPresheaf P) (G v)) ≅
        (∏ᶜ fun v ↦ (CategoryTheory.ihom ((constantSimplicialPresheaf P).obj (op v))).obj
          (doldKanSSet (singleChainObj (E.obj.obj (op v)) r))) :=
      Limits.Pi.mapIso fun v ↦
        simplicialPresheafMappingSpaceCoinducedIso (constantSimplicialPresheaf P) v _
    let eHomQP : (∏ᶜ fun v ↦ simplicialPresheafMappingSpace QP (G v)) ≅
        (∏ᶜ fun v ↦ (CategoryTheory.ihom (QP.obj (op v))).obj
          (doldKanSSet (singleChainObj (E.obj.obj (op v)) r))) :=
      Limits.Pi.mapIso fun v ↦ simplicialPresheafMappingSpaceCoinducedIso QP v _
    have hnat2 : Limits.Pi.map (fun v ↦ simplicialPresheafMappingPrecomp (G v) qP) ≫ eHomQP.hom =
        eHomP.hom ≫ Limits.Pi.map (fun v ↦ (MonoidalClosed.pre (qP.app (op v))).app
          (doldKanSSet (singleChainObj (E.obj.obj (op v)) r))) := by
      apply Limits.Pi.hom_ext; intro v
      have h1 : Limits.Pi.map (fun v ↦ simplicialPresheafMappingPrecomp (G v) qP) ≫
          eHomQP.hom ≫ Limits.Pi.π _ v =
          Limits.Pi.π _ v ≫ simplicialPresheafMappingPrecomp (G v) qP ≫
            (simplicialPresheafMappingSpaceCoinducedIso QP v _).hom := by
        have hπ : eHomQP.hom ≫ Limits.Pi.π _ v =
            Limits.Pi.π _ v ≫ (simplicialPresheafMappingSpaceCoinducedIso QP v _).hom := by
          change limMap _ ≫ limit.π _ (Discrete.mk v) = _
          rw [limMap_π]; rfl
        rw [hπ, ← Category.assoc, Limits.Pi.map_π, Category.assoc]
      have h2 : eHomP.hom ≫ Limits.Pi.map (fun v ↦ (MonoidalClosed.pre (qP.app (op v))).app
          (doldKanSSet (singleChainObj (E.obj.obj (op v)) r))) ≫ Limits.Pi.π _ v =
          Limits.Pi.π _ v ≫ (simplicialPresheafMappingSpaceCoinducedIso (constantSimplicialPresheaf P) v _).hom ≫
            (MonoidalClosed.pre (qP.app (op v))).app _ := by
        have hπ : eHomP.hom ≫ Limits.Pi.π _ v =
            Limits.Pi.π _ v ≫
              (simplicialPresheafMappingSpaceCoinducedIso (constantSimplicialPresheaf P) v _).hom := by
          change limMap _ ≫ limit.π _ (Discrete.mk v) = _
          rw [limMap_π]; rfl
        rw [Limits.Pi.map_π, ← Category.assoc, hπ, Category.assoc]
      rw [Category.assoc, h1, Category.assoc, h2,
        simplicialPresheafMappingSpaceCoinducedIso_naturality qP v _]
    rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ eHomQP.hom, hnat2,
      simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
    exact simplicialGeometricWeakEquivalences_of_simplicialHomotopyEquiv
      (SimplicialHomotopyEquiv.pi fun v ↦
        (simplicialHomotopyEquiv_of_trivialFibration (qP.app (op v)) (hqv v)).ihom _)
  -- Step 3: `E.obj` is a retract of `∏ᶜ B` via `splitMono_coinducedProductEmbedding_of_injective`.
  let sm := splitMono_coinducedProductEmbedding_of_injective J E
  let iD : doldKanPresheaf (singleChainObj E.obj r) ⟶ doldKanPresheaf (singleChainObj (∏ᶜ B) r) :=
    doldKanPresheafMap ((HomologicalComplex.single _ _ r).map (coinducedProductEmbedding E.obj))
  let rD : doldKanPresheaf (singleChainObj (∏ᶜ B) r) ⟶ doldKanPresheaf (singleChainObj E.obj r) :=
    doldKanPresheafMap ((HomologicalComplex.single _ _ r).map sm.retraction)
  have hir : iD ≫ rD = 𝟙 _ := by
    dsimp only [iD, rD]
    rw [← doldKanPresheafMap_comp, ← Functor.map_comp, sm.id, CategoryTheory.Functor.map_id,
      doldKanPresheafMap_id]
  let _ := diagramSimplicialEnrichment Cᵒᵖ
  refine simplicialGeometricWeakEquivalences_of_retract
    (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) iD)
    (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) rD)
    (by rw [← eHomWhiskerLeft_comp, hir, eHomWhiskerLeft_id]; rfl)
    (eHomWhiskerLeft SSet.{u} QP iD)
    (eHomWhiskerLeft SSet.{u} QP rD)
    (by rw [← eHomWhiskerLeft_comp, hir, eHomWhiskerLeft_id]; rfl)
    (by
      apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro α
      apply NatTrans.ext; funext W; apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro p
      rfl)
    (by
      apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro α
      apply NatTrans.ext; funext W; apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro p
      rfl)
    hProdWeq

/-! #### Part 2B.2: Fiberwise weak equivalences of Kan fibrations and brutal-truncation descent -/

attribute [local instance] kanQuillenModelCategory

/-- Helper: `spacesEdge f` is `(-2)`-truncated in `spaces.{u}` if and only if `f` is a geometric
weak equivalence of Kan complexes. -/
private theorem isTruncatedMorphism_neg_two_spacesEdge_iff
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    IsTruncatedMorphism (-2) (spacesEdge f) ↔ simplicialGeometricWeakEquivalences f := by
  rw [isTruncatedMorphism_neg_two_iff_isIso, spacesEdge_eq_spacesEdgeOfHom f,
    LocalModelStructure.isIso_homMk_spacesEdgeOfHom_iff]
  rfl

/-- Helper: universal simplicial colimits in `spaces.{u}`. -/
private theorem spaces_hasUniversalSimplicialColimits :
    HasUniversalColimitsOfShape (simplexCategoryNerve.{u + 1}).op spaces.{u} ∧
      ∀ d : (simplexCategoryNerve.{u + 1}).op ⟶ spaces.{u}, ∃ c, IsInfinityColimit d c := by
  have : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op := small_simplexCategoryNerve_op
  refine ⟨spaces_hasSmallUniversalColimits_original (simplexCategoryNerve.{u + 1}).op, fun d ↦ ?_⟩
  obtain ⟨q, hqBase, hqCol⟩ := exists_colimitDiagram_spaces d
  let c := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hqBase⟩
  refine ⟨c, (isInfinityColimit_iff_isColimitDiagram d c).2 ?_⟩
  have hval : (simplicialUndercategoryVertexEquiv d c).val = q :=
    congrArg Subtype.val ((simplicialUndercategoryVertexEquiv d).apply_symm_apply _)
  rwa [hval]

/-- The poset `Fin 3 × Fin 2` lifted to universe `u`, used to build pasting diagrams of two strict
pullback squares in `spaces.{u}`. -/
private abbrev PrismPoset : Type u := ULift.{u} (Fin 3 × Fin 2)

private def fiberPrismObj {E P B : SSet.{u}} (p : E ⟶ B) (snd : P ⟶ B) (b : B _⦋0⦌)
    (q : Fin 3 × Fin 2) : SSet.{u} :=
  match q with
  | (0, 0) => pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
  | (1, 0) => pullback snd (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
  | (2, 0) => Δ[0]
  | (0, 1) => E
  | (1, 1) => P
  | (2, 1) => B

private def fiberPrismMap {E P B : SSet.{u}} (p : E ⟶ B) (snd : P ⟶ B) (h : E ⟶ P)
    (hp : h ≫ snd = p) (b : B _⦋0⦌) {x y : Fin 3 × Fin 2} (hle : x ≤ y) :
    fiberPrismObj p snd b x ⟶ fiberPrismObj p snd b y :=
  match x, y, hle with
  | (0, 0), (0, 0), _ => 𝟙 _
  | (0, 0), (1, 0), _ =>
      pullback.lift (pullback.fst p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ≫ h)
        (pullback.snd p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))
        (by rw [Category.assoc, hp, pullback.condition])
  | (0, 0), (2, 0), _ => pullback.snd p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
  | (0, 0), (0, 1), _ => pullback.fst p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
  | (0, 0), (1, 1), _ => pullback.fst p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ≫ h
  | (0, 0), (2, 1), _ => pullback.fst p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ≫ p
  | (1, 0), (1, 0), _ => 𝟙 _
  | (1, 0), (2, 0), _ => pullback.snd snd (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
  | (1, 0), (1, 1), _ => pullback.fst snd (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
  | (1, 0), (2, 1), _ => pullback.fst snd (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ≫ snd
  | (2, 0), (2, 0), _ => 𝟙 _
  | (2, 0), (2, 1), _ => (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
  | (0, 1), (0, 1), _ => 𝟙 _
  | (0, 1), (1, 1), _ => h
  | (0, 1), (2, 1), _ => p
  | (1, 1), (1, 1), _ => 𝟙 _
  | (1, 1), (2, 1), _ => snd
  | (2, 1), (2, 1), _ => 𝟙 _
  | (1, 0), (0, 0), hle => False.elim (by exact absurd hle.1 (by decide))
  | (1, 0), (0, 1), hle => False.elim (by exact absurd hle.1 (by decide))
  | (2, 0), (0, 0), hle => False.elim (by exact absurd hle.1 (by decide))
  | (2, 0), (0, 1), hle => False.elim (by exact absurd hle.1 (by decide))
  | (2, 0), (1, 0), hle => False.elim (by exact absurd hle.1 (by decide))
  | (2, 0), (1, 1), hle => False.elim (by exact absurd hle.1 (by decide))
  | (0, 1), (0, 0), hle => False.elim (by exact absurd hle.2 (by decide))
  | (0, 1), (1, 0), hle => False.elim (by exact absurd hle.2 (by decide))
  | (0, 1), (2, 0), hle => False.elim (by exact absurd hle.2 (by decide))
  | (1, 1), (0, 0), hle => False.elim (by exact absurd hle.2 (by decide))
  | (1, 1), (1, 0), hle => False.elim (by exact absurd hle.2 (by decide))
  | (1, 1), (2, 0), hle => False.elim (by exact absurd hle.2 (by decide))
  | (2, 1), (0, 0), hle => False.elim (by exact absurd hle.2 (by decide))
  | (2, 1), (1, 0), hle => False.elim (by exact absurd hle.2 (by decide))
  | (2, 1), (2, 0), hle => False.elim (by exact absurd hle.2 (by decide))
  | (1, 1), (0, 1), hle => False.elim (by exact absurd hle.1 (by decide))
  | (2, 1), (0, 1), hle => False.elim (by exact absurd hle.1 (by decide))
  | (2, 1), (1, 1), hle => False.elim (by exact absurd hle.1 (by decide))

private theorem fiberPrismMap_id {E P B : SSet.{u}} (p : E ⟶ B) (snd : P ⟶ B) (h : E ⟶ P)
    (hp : h ≫ snd = p) (b : B _⦋0⦌) (x : Fin 3 × Fin 2) :
    fiberPrismMap p snd h hp b (le_refl x) = 𝟙 (fiberPrismObj p snd b x) := by
  rcases x with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> rfl

private theorem fiberPrismMap_comp {E P B : SSet.{u}} (p : E ⟶ B) (snd : P ⟶ B) (h : E ⟶ P)
    (hp : h ≫ snd = p) (b : B _⦋0⦌) {x y z : Fin 3 × Fin 2} (h1 : x ≤ y) (h2 : y ≤ z) :
    fiberPrismMap p snd h hp b (h1.trans h2) =
      fiberPrismMap p snd h hp b h1 ≫ fiberPrismMap p snd h hp b h2 := by
  by_cases hxy : x = y
  · subst hxy
    rw [fiberPrismMap_id, Category.id_comp]
  · by_cases hyz : y = z
    · subst hyz
      rw [fiberPrismMap_id, Category.comp_id]
    · rcases x with ⟨i₁, j₁⟩; rcases y with ⟨i₂, j₂⟩; rcases z with ⟨i₃, j₃⟩
      have h1i : i₁.val ≤ i₂.val := h1.1; have h1j : j₁.val ≤ j₂.val := h1.2
      have h2i : i₂.val ≤ i₃.val := h2.1; have h2j : j₂.val ≤ j₃.val := h2.2
      have hne1 : i₁.val ≠ i₂.val ∨ j₁.val ≠ j₂.val := by
        by_contra hall; push Not at hall
        exact hxy (Prod.ext (Fin.ext hall.1) (Fin.ext hall.2))
      have hne2 : i₂.val ≠ i₃.val ∨ j₂.val ≠ j₃.val := by
        by_contra hall; push Not at hall
        exact hyz (Prod.ext (Fin.ext hall.1) (Fin.ext hall.2))
      fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;> dsimp at h1j h2j <;> (try omega) <;>
        fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
        dsimp at h1i h1j h2i h2j hne1 hne2 <;>
        first
        | omega
        | exact (pullback.lift_snd _ _ _).symm
        | exact (pullback.lift_fst _ _ _).symm
        | exact pullback.condition
        | exact hp.symm
        | rfl
        | (change pullback.fst p _ ≫ p = pullback.lift _ _ _ ≫ pullback.fst snd _ ≫ snd;
           rw [pullback.lift_fst_assoc, Category.assoc, hp])
        | (change pullback.fst p _ ≫ p = (pullback.fst p _ ≫ h) ≫ snd;
           rw [Category.assoc, hp])

/-- Strict functor `PrismPoset ⥤ SSet.{u}` encoding a morphism `h : E ⟶ P` over `B` between two
Kan fibrations `p : E ⟶ B` and `snd : P ⟶ B`, together with their strict fibers over `b : B _⦋0⦌`. -/
private def fiberPrismDiagram {E P B : SSet.{u}} (p : E ⟶ B) (snd : P ⟶ B) (h : E ⟶ P)
    (hp : h ≫ snd = p) (b : B _⦋0⦌) : PrismPoset.{u} ⥤ SSet.{u} where
  obj x := fiberPrismObj p snd b x.down
  map {x y} f := fiberPrismMap p snd h hp b (show x.down ≤ y.down from f.le)
  map_id x := fiberPrismMap_id p snd h hp b x.down
  map_comp {x y z} f g :=
    fiberPrismMap_comp p snd h hp b (show x.down ≤ y.down from f.le) (show y.down ≤ z.down from g.le)

/-- Canonical map `(Δ[2] : SSet.{u+1}) ⊗ Δ[1] ⟶ UL.obj (nerve PrismPoset.{u})`. -/
private def prismTensorToNerve :
    (Δ[2] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve PrismPoset.{u}) where
  app Δ := TypeCat.ofHom fun p ↦ ULift.up
    { obj := fun i ↦ ULift.up
        (SSet.stdSimplex.objEquiv.{u + 1} p.1 |>.toOrderHom i,
         SSet.stdSimplex.objEquiv.{u + 1} p.2 |>.toOrderHom i)
      map := fun {i j} hij ↦ homOfLE (ULift.up_le.2
        ⟨(SSet.stdSimplex.objEquiv.{u + 1} p.1).toOrderHom.monotone hij.le,
         (SSet.stdSimplex.objEquiv.{u + 1} p.2).toOrderHom.monotone hij.le⟩)
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; rintro ⟨_, _⟩
    apply ULift.ext
    exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

/-- **Fiberwise weak equivalence of Kan fibrations over a path-connected base.**
Let `p : E ⟶ B` and `p' : E' ⟶ B'` be Kan fibrations between Kan complexes, and let `(f, g)`
form a commutative square `f ≫ p' = p ≫ g`. Suppose `g : B ⟶ B'` is a weak equivalence, `B'` is
path-connected, and for some vertex `b : B _⦋0⦌`, the induced map on strict fibers over `b` and
`g(b)` is a weak equivalence. Then `f : E ⟶ E'` is a weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_of_kanFibration_fiber
    {E B E' B' : SSet.{u}} [E.KanComplex] [B.KanComplex] [E'.KanComplex] [B'.KanComplex]
    (p : E ⟶ B) (p' : E' ⟶ B') [Fibration p] [Fibration p']
    (f : E ⟶ E') (g : B ⟶ B') (hsq : f ≫ p' = p ≫ g)
    (b : B _⦋0⦌) (hconn : ∀ y : SSet.π₀ B', y = SSet.π₀.mk (g.app (op ⦋0⦌) b))
    (hg : simplicialGeometricWeakEquivalences g)
    (hfiber : simplicialGeometricWeakEquivalences
      (pullback.lift
        (pullback.fst p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ≫ f)
        (pullback.snd p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))
        (by
          rw [Category.assoc, hsq, ← Category.assoc, pullback.condition, Category.assoc]
          exact congrArg (pullback.snd p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ≫ ·)
            (SSet.const_comp (X := (Δ[0] : SSet.{u})) b g)) :
        pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ⟶
          pullback p' (SSet.const (g.app (op ⦋0⦌) b) : (Δ[0] : SSet.{u}) ⟶ B'))) :
    simplicialGeometricWeakEquivalences f := by
  -- Step 1: Pull back `p'` along `g` to `P = pullback p' g`, reducing to a map over the same base `B`.
  let P := pullback p' g
  have hP_pb : IsPullback (pullback.fst p' g) (pullback.snd p' g) p' g :=
    IsPullback.of_hasPullback p' g
  have : P.KanComplex := kanComplex_of_isPullback hP_pb
  have : Fibration (pullback.snd p' g) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2
      ((SSet.modelCategoryQuillen.J.rlp).of_isPullback hP_pb
        ((SSet.modelCategoryQuillen.fibration_iff p').1 inferInstance))
  -- `pullback.fst p' g` is a weak equivalence (base change of `g` along `p'`).
  let φ₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let φ₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let φ₃ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let φ₄ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  have hsq_side_h (j : Fin 2) (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u}) :
      SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ s) =
        s.app (op ⦋1⦌) (squareTensorEdge 0 j 1 j (by decide) le_rfl) := by
    rw [SSet.yonedaEquiv_comp]
    congr 1
    let e1 : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := SSet.stdSimplex.objEquiv.{u + 1}.symm (𝟙 ⦋1⦌)
    apply Prod.ext
    · have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (lift_fst (𝟙 (Δ[1] : SSet.{u + 1}))
          (SSet.const (stdSimplex.obj₀Equiv.symm j))) (op ⦋1⦌)) e1
      refine h1.trans ?_
      apply stdSimplex.objEquiv.injective; ext k; fin_cases k <;> rfl
    · have h2 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (lift_snd (𝟙 (Δ[1] : SSet.{u + 1}))
          (SSet.const (stdSimplex.obj₀Equiv.symm j))) (op ⦋1⦌)) e1
      refine h2.trans ?_
      apply stdSimplex.objEquiv.injective; ext k; fin_cases j <;> fin_cases k <;> rfl
  have hfst_weq : simplicialGeometricWeakEquivalences (pullback.fst p' g) := by
    rw [← isTruncatedMorphism_neg_two_spacesEdge_iff]
    refine isTruncatedMorphism_of_pullbackSquare
      (isPullbackSquare_strictKanSquareNerve (pullback.fst p' g) (pullback.snd p' g) p' g hP_pb)
      ?_ ?_ ((isTruncatedMorphism_neg_two_spacesEdge_iff g).2 hg)
    · apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, hsq_side_h 0]
      exact strictKanSquareNerve_edge₁_eq_spacesEdge (pullback.fst p' g) (pullback.snd p' g) p' g hP_pb.w
    · apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, hsq_side_h 1]
      exact strictKanSquareNerve_edge₄_eq_spacesEdge (pullback.fst p' g) (pullback.snd p' g) p' g hP_pb.w
  -- Factor `f = h ≫ pullback.fst p' g` with `h : E ⟶ P`, `h ≫ pullback.snd p' g = p`.
  let h : E ⟶ P := pullback.lift f p hsq
  have hh_fst : h ≫ pullback.fst p' g = f := pullback.lift_fst f p hsq
  have hh_snd : h ≫ pullback.snd p' g = p := pullback.lift_snd f p hsq
  suffices hh_weq : simplicialGeometricWeakEquivalences h by
    rw [← hh_fst]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hh_weq hfst_weq
  -- Step 2: `B` is path-connected (since `g : B ⟶ B'` is a weak equivalence and `B'` is path-connected).
  have hB_conn : Function.Surjective (SSet.mapπ₀ (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) := by
    intro y
    have hIsoG : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}.map g) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map g).1 hg
    have hbij : Function.Bijective (SSet.mapπ₀ g) :=
      bijective_mapπ₀_of_localized_isIso LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u} g hIsoG
    refine ⟨SSet.π₀.mk (stdSimplex.obj₀Equiv.{u}.symm 0), ?_⟩
    apply hbij.1
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    have hcb : ((SSet.const b : (Δ[0] : SSet.{u}) ⟶ B).app (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.{u}.symm 0) = b := by
      simp [SSet.const]
    rw [hcb]
    exact (hconn (SSet.mapπ₀ g y)).symm
  -- Step 3: Build the prism `σ : Δ[2] ⊗ Δ[1] ⟶ spaces.{u}` for `(Fb → Pb → Δ[0])` over `(E → P → B)`.
  have : (Δ[0] : SSet.{u}).KanComplex :=
    (kanComplex_iff_hornFilling _).2 fun _ _ τ ↦
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have : (pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).KanComplex :=
    kanComplex_of_isPullback (IsPullback.of_hasPullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))
  have : (pullback (pullback.snd p' g) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).KanComplex :=
    kanComplex_of_isPullback
      (IsPullback.of_hasPullback (pullback.snd p' g) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))
  let D := fiberPrismDiagram p (pullback.snd p' g) h hh_snd b
  have hD : ∀ x, (D.obj x).KanComplex := fun ⟨⟨i, j⟩⟩ ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [D, fiberPrismDiagram, fiberPrismObj] <;> infer_instance
  let σ : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u} :=
    prismTensorToNerve ≫ strictKanDiagramNerve D hD
  let hb : pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ⟶
      pullback (pullback.snd p' g) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) :=
    pullback.lift (pullback.fst p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ≫ h)
      (pullback.snd p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) (by
      rw [Category.assoc, hh_snd, pullback.condition])
  let prismFaceObj : Fin 3 → Fin 2 → Fin 3 := fun k a ↦
    match k, a with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 0 => 0
    | 1, 1 => 2
    | 2, 0 => 0
    | 2, 1 => 1
  have hprismFaceObj (k : Fin 3) (a : Fin 2) :
      prismFaceObj k a = (SimplexCategory.δ k).toOrderHom a := by
    fin_cases k <;> fin_cases a <;> rfl
  let prismFaceFunctor (k : Fin 3) : SquarePoset.{u} ⥤ PrismPoset.{u} :=
    { obj := fun x ↦ ⟨(prismFaceObj k x.down.1, x.down.2)⟩
      map := fun {x y} f ↦ homOfLE (ULift.up_le.2
        ⟨by rw [hprismFaceObj, hprismFaceObj]
            exact (SimplexCategory.δ k).toOrderHom.monotone (show x.down.1 ≤ y.down.1 from f.le.1),
         show x.down.2 ≤ y.down.2 from f.le.2⟩)
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  have hFace (k : Fin 3) :
      (stdSimplex.δ k ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫ σ =
        horn22LeftConeIsoSquare.inv ≫ liftedSquareConeChart ≫
          strictKanDiagramNerve (prismFaceFunctor k ⋙ D) (fun x ↦ hD _) := by
    rw [← Category.assoc, ← strictKanDiagramNerve_restrict (prismFaceFunctor k) D hD,
      ← Category.assoc, ← Category.assoc]
    congr 1
    rw [squareChart_eq, Category.assoc]
    apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; rintro ⟨s, t⟩
    apply ULift.ext
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    exact congrArg ULift.up (Prod.ext (hprismFaceObj k _).symm rfl)
  have hRight_pb : IsPullbackSquare (rightSquareInclusion ≫ σ) := by
    change IsPullbackSquare ((stdSimplex.δ (0 : Fin 3) ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫ σ)
    rw [hFace 0]
    exact isPullbackSquare_strictKanDiagram (prismFaceFunctor 0 ⋙ D) (fun _ ↦ hD _)
      φ₁ φ₂ φ₃ φ₄
      (IsPullback.of_hasPullback (pullback.snd p' g) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).flip
      (Or.inr (show Fibration (pullback.snd p' g) from inferInstance))
  have hOuter_pb : IsPullbackSquare (outerSquareInclusion ≫ σ) := by
    change IsPullbackSquare ((stdSimplex.δ (1 : Fin 3) ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫ σ)
    rw [hFace 1]
    exact isPullbackSquare_strictKanDiagram (prismFaceFunctor 1 ⋙ D) (fun _ ↦ hD _)
      φ₁ φ₂ φ₃ φ₄
      (IsPullback.of_hasPullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).flip
      (Or.inr (show Fibration p from inferInstance))
  have hLeft_pb : IsPullbackSquare (leftSquareInclusion ≫ σ) :=
    (isPullbackSquare_left_iff_outer_of_right σ hRight_pb).2 hOuter_pb
  -- Step 4: `pullback.fst (pullback.snd p' g) (const b) : Pb ⟶ P` is an effective epimorphism in `spaces.{u}`.
  obtain ⟨hU, hColim⟩ := spaces_hasUniversalSimplicialColimits.{u}
  have hconst_eff : IsEffectiveEpimorphism (spacesEdge (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) :=
    (isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀ _).2 hB_conn
  have hPb_eff : IsEffectiveEpimorphism
      (spacesEdge (pullback.fst (pullback.snd p' g) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))) := by
    refine hconst_eff.baseChange_of_isPullbackSquare hU hColim
      (isPullbackSquare_strictKanSquareNerve
        (pullback.fst (pullback.snd p' g) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))
        (pullback.snd (pullback.snd p' g) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))
        (pullback.snd p' g) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
        (IsPullback.of_hasPullback (pullback.snd p' g) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))) ?_ ?_
    · apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, hsq_side_h 1]
      exact strictKanSquareNerve_edge₄_eq_spacesEdge _ _ _ _
        (IsPullback.of_hasPullback (pullback.snd p' g) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).w
    · apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, hsq_side_h 0]
      exact strictKanSquareNerve_edge₁_eq_spacesEdge _ _ _ _
        (IsPullback.of_hasPullback (pullback.snd p' g) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).w
  -- Step 5: `hb` is a weak equivalence (isomorphic to `hfiber` via pullback pasting).
  have hhb_weq : simplicialGeometricWeakEquivalences hb := by
    let ePb : pullback (pullback.snd p' g) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ≅
        pullback p' (SSet.const (g.app (op ⦋0⦌) b) : (Δ[0] : SSet.{u}) ⟶ B') :=
      pullbackLeftPullbackSndIso p' g (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ≪≫
        pullback.congrHom rfl (SSet.const_comp (X := (Δ[0] : SSet.{u})) b g)
    have hcomp : hb ≫ ePb.hom =
        pullback.lift (pullback.fst p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ≫ f)
          (pullback.snd p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))
          (by
            rw [Category.assoc, hsq, ← Category.assoc, pullback.condition, Category.assoc]
            exact congrArg (pullback.snd p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ≫ ·)
              (SSet.const_comp (X := (Δ[0] : SSet.{u})) b g)) := by
      apply pullback.hom_ext
      · simp [ePb, hb, hh_fst]
      · simp [ePb, hb]
    rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso hb ePb.hom, hcomp]
    exact hfiber
  -- Step 6: Descend `(-2)`-truncatedness from `hb` to `h` along the effective epimorphism `Pb → P`.
  rw [← isTruncatedMorphism_neg_two_spacesEdge_iff]
  have hLeft_side : ∀ {x y : SquarePoset.{u}} (φ : x ⟶ y)
      (l : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1])
      (hl : SSet.yonedaEquiv (l ≫ squareIsoNerve.hom ≫ squareNerveLift) =
        ULift.up (ComposableArrows.mk₁ φ)),
      l ≫ (leftSquareInclusion ≫ σ) =
        SSet.yonedaEquiv.symm
          (@spacesEdge _ _ (hD _) (hD _) ((prismFaceFunctor 2 ⋙ D).map φ)).edge := by
    intro x y φ l hl
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change SSet.yonedaEquiv (l ≫ ((stdSimplex.δ (2 : Fin 3) ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫ σ)) = _
    rw [hFace 2, ← Category.assoc horn22LeftConeIsoSquare.inv, squareChart_eq,
      ← Category.assoc l, SSet.yonedaEquiv_comp, hl]
    exact strictKanDiagramNerve_edge_eq_spacesEdge (prismFaceFunctor 2 ⋙ D) (fun _ ↦ hD _) φ
  refine (isTruncatedMorphism_iff_of_pullbackSquare_effectiveEpimorphism hU hColim hLeft_pb
    (hLeft_side φ₁ _ (ULift.ext (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))))
    (hLeft_side φ₂ _ (ULift.ext (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))))
    (hLeft_side φ₃ _ (ULift.ext (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))))
    (hLeft_side φ₄ _ (ULift.ext (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))))
    hPb_eff (-2)).2 ((isTruncatedMorphism_neg_two_spacesEdge_iff hb).2 hhb_weq)

/-- Precomposition along any objectwise weak equivalence `q : Q ⟶ χ_P` induces an **isomorphism**
on simplicial mapping spaces into any discrete simplicial presheaf `χ_M`. -/
theorem isIso_simplicialPresheafMappingPrecomp_constant
    (P M : Cᵒᵖ ⥤ Type u) {Q : Cᵒᵖ ⥤ SSet.{u}} (q : Q ⟶ constantSimplicialPresheaf P)
    (hq : diagramWeakEquivalences Cᵒᵖ SSet.{u} q) :
    IsIso (simplicialPresheafMappingPrecomp (constantSimplicialPresheaf M) q) := by
  have hfst_weq : ∀ (X : SSet.{u}) (Δ : SimplexCategoryᵒᵖ),
      simplicialGeometricWeakEquivalences (fst X (SSet.stdSimplex.obj Δ.unop)) := by
    intro X Δ
    -- Explicit contraction of `Δ[n]` to vertex `0`: `H(σ, τ)(i) = if τ(i) = 0 then 0 else σ(i)`.
    let v0 : (SSet.stdSimplex.obj Δ.unop) _⦋0⦌ :=
      SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.Hom.mk ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩)
    let eΔ : SimplicialHomotopyEquiv (SSet.stdSimplex.obj Δ.unop) (Δ[0] : SSet.{u}) :=
      { toFun := stdSimplex.isTerminalObj₀.from _
        invFun := SSet.const v0
        leftHomotopy :=
          { app := fun m ↦ TypeCat.ofHom fun p ↦
              SSet.stdSimplex.objEquiv.{u}.symm
                (SimplexCategory.Hom.mk
                  ⟨fun i ↦ if (SSet.stdSimplex.objEquiv.{u} p.2).toOrderHom i = 0 then 0
                    else (SSet.stdSimplex.objEquiv.{u} p.1).toOrderHom i,
                   fun i j hij ↦ by
                     dsimp only
                     have hτ := (SSet.stdSimplex.objEquiv.{u} p.2).toOrderHom.monotone hij
                     have hσ := (SSet.stdSimplex.objEquiv.{u} p.1).toOrderHom.monotone hij
                     split_ifs with h1 h2 h2
                     · exact le_rfl
                     · exact Fin.zero_le _
                     · exfalso; apply h1
                       exact Fin.le_zero_iff.1 (hτ.trans (le_of_eq h2))
                     · exact hσ⟩)
            naturality := fun {m k} θ ↦ by
              apply ConcreteCategory.hom_ext; rintro ⟨σ, τ⟩
              apply SSet.stdSimplex.objEquiv.{u}.injective
              change SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm _) =
                θ.unop ≫ SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm _)
              rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              rfl }
        left_zero := by
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro σ
          apply SSet.stdSimplex.objEquiv.{u}.injective
          let c0 : SSet.stdSimplex.obj Δ.unop ⟶ (Δ[1] : SSet.{u}) :=
            SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0)
          let p := (lift (𝟙 (SSet.stdSimplex.obj Δ.unop)) c0).app m σ
          have hp2 : p.2 = c0.app m σ :=
            ConcreteCategory.congr_hom (NatTrans.congr_app (lift_snd (𝟙 (SSet.stdSimplex.obj Δ.unop)) c0) m) σ
          change SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
            (SimplexCategory.Hom.mk ⟨fun i ↦ if (SSet.stdSimplex.objEquiv.{u} p.2).toOrderHom i = 0
              then 0 else (SSet.stdSimplex.objEquiv.{u} p.1).toOrderHom i, _⟩)) =
            SSet.stdSimplex.objEquiv.{u}
              ((stdSimplex.isTerminalObj₀.from (SSet.stdSimplex.obj Δ.unop) ≫ SSet.const v0).app m σ)
          rw [Equiv.apply_symm_apply]
          ext i
          dsimp only [SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk]
          rw [hp2]
          change (if (0 : Fin 2) = 0 then (0 : Fin (Δ.unop.len + 1)) else _).val = 0
          simp
        left_one := by
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro σ
          apply SSet.stdSimplex.objEquiv.{u}.injective
          let c1 : SSet.stdSimplex.obj Δ.unop ⟶ (Δ[1] : SSet.{u}) :=
            SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1)
          let p := (lift (𝟙 (SSet.stdSimplex.obj Δ.unop)) c1).app m σ
          have hp1 : p.1 = σ := by
            have h := ConcreteCategory.congr_hom
              (NatTrans.congr_app (lift_fst (𝟙 (SSet.stdSimplex.obj Δ.unop)) c1) m) σ
            exact h
          have hp2 : p.2 = c1.app m σ :=
            ConcreteCategory.congr_hom (NatTrans.congr_app (lift_snd (𝟙 (SSet.stdSimplex.obj Δ.unop)) c1) m) σ
          change SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
            (SimplexCategory.Hom.mk ⟨fun i ↦ if (SSet.stdSimplex.objEquiv.{u} p.2).toOrderHom i = 0
              then 0 else (SSet.stdSimplex.objEquiv.{u} p.1).toOrderHom i, _⟩)) =
            SSet.stdSimplex.objEquiv.{u} σ
          rw [Equiv.apply_symm_apply]
          ext i
          dsimp only [SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk]
          rw [hp1, hp2]
          change (if (1 : Fin 2) = 0 then (0 : Fin (Δ.unop.len + 1))
            else (SSet.stdSimplex.objEquiv.{u} σ).toOrderHom i).val = _
          simp
        rightHomotopy := fst (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})
        right_zero := stdSimplex.isTerminalObj₀.hom_ext _ _
        right_one := stdSimplex.isTerminalObj₀.hom_ext _ _ }
    let eX : SimplicialHomotopyEquiv (X ⊗ SSet.stdSimplex.obj Δ.unop) X :=
      { toFun := fst X _
        invFun := lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X ≫ eΔ.invFun)
        leftHomotopy := lift (fst (X ⊗ _) _ ≫ fst X _)
          ((snd X _ ▷ (Δ[1] : SSet.{u})) ≫ eΔ.leftHomotopy)
        left_zero := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp only [Category.assoc, lift_snd]
            have h1 : lift (𝟙 (X ⊗ SSet.stdSimplex.obj Δ.unop))
                (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0)) ≫
                (snd X _ ▷ (Δ[1] : SSet.{u})) =
                snd X _ ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0)) := by
              apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
            rw [← Category.assoc, h1, Category.assoc, eΔ.left_zero,
              ← Category.assoc (snd X _), ← Category.assoc (fst X _)]
            exact congrArg (· ≫ eΔ.invFun) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        left_one := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp only [Category.assoc, lift_snd, Category.id_comp]
            have h1 : lift (𝟙 (X ⊗ SSet.stdSimplex.obj Δ.unop))
                (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1)) ≫
                (snd X _ ▷ (Δ[1] : SSet.{u})) =
                snd X _ ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1)) := by
              apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
            rw [← Category.assoc, h1, Category.assoc, eΔ.left_one, Category.comp_id]
        rightHomotopy := fst X _
        right_zero := by simp
        right_one := by simp }
    exact simplicialGeometricWeakEquivalences_of_simplicialHomotopyEquiv eX
  refine (NatTrans.isIso_iff_isIso_app _).2 fun Δ ↦ ?_
  rw [isIso_iff_bijective]
  let presheafTensorMap (f : Q ⟶ constantSimplicialPresheaf P) (K : SSet.{u}) :
      (Q ⋙ MonoidalCategory.tensorRight K) ⟶
        ((constantSimplicialPresheaf P) ⋙ MonoidalCategory.tensorRight K) :=
    { app := fun c ↦ f.app c ▷ K
      naturality := fun {c d} g ↦ by
        change (Q.map g ▷ K) ≫ (f.app d ▷ K) = (f.app c ▷ K) ≫ ((constantSimplicialPresheaf P).map g ▷ K)
        rw [← comp_whiskerRight, ← comp_whiskerRight, f.naturality] }
  have hqΔ : ∀ c : Cᵒᵖ, simplicialGeometricWeakEquivalences
      ((presheafTensorMap q (SSet.stdSimplex.obj Δ.unop)).app c) := by
    intro c
    have hcomm : (presheafTensorMap q (SSet.stdSimplex.obj Δ.unop)).app c ≫
        fst ((constantSimplicialPresheaf P).obj c) (SSet.stdSimplex.obj Δ.unop) =
        fst (Q.obj c) (SSet.stdSimplex.obj Δ.unop) ≫ q.app c := by
      apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨x, τ⟩; rfl
    have hcomp : simplicialGeometricWeakEquivalences
        ((presheafTensorMap q (SSet.stdSimplex.obj Δ.unop)).app c ≫
          fst ((constantSimplicialPresheaf P).obj c) (SSet.stdSimplex.obj Δ.unop)) := by
      rw [hcomm]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _ (hfst_weq (Q.obj c) Δ) (hq c)
    have hPost := hfst_weq ((constantSimplicialPresheaf P).obj c) Δ
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hPost hcomp ⊢
    rw [CategoryTheory.Functor.map_comp] at hcomp
    exact IsIso.of_isIso_comp_right
      (LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}.map
        ((presheafTensorMap q (SSet.stdSimplex.obj Δ.unop)).app c))
      (LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}.map
        (fst ((constantSimplicialPresheaf P).obj c) (SSet.stdSimplex.obj Δ.unop)))
  exact bijective_precomp_constantSimplicialPresheaf_of_weakEquivalence
    (presheafTensorMap q (SSet.stdSimplex.obj Δ.unop)) hqΔ M

/-! #### Part 2B.3: Brutal-truncation descent and `I`-fibrant replacement mapping-space invariance -/

/-- The unique morphism `Δ ⟶ ⦋0⦌` in `SimplexCategory`, which is an epimorphism. -/
private def simplexToZero (Δ : SimplexCategory) : Δ ⟶ ⦋0⦌ :=
  SimplexCategory.Hom.mk ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩

private instance (Δ : SimplexCategory) : Epi (simplexToZero Δ) :=
  SimplexCategory.epi_iff_surjective.2 fun y ↦ ⟨0, (Fin.eq_zero y).symm⟩

private theorem simplexToZero_unique {Δ : SimplexCategory} (f : Δ ⟶ ⦋0⦌) :
    f = simplexToZero Δ := by
  ext i; exact congrArg Fin.val (Fin.eq_zero _)

set_option backward.isDefEq.respectTransparency false in
/-- For any chain complex `K` of abelian presheaves, `Abelian.DoldKan.Γ (brutalTrunc K 0)` is
naturally isomorphic to the constant simplicial object at `K.X 0`. -/
private def doldKanΓBrutalTruncZeroIso (K : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) :
    Abelian.DoldKan.Γ.obj (brutalTrunc K 0) ≅
      (SimplicialObject.const (Cᵒᵖ ⥤ AddCommGrpCat.{u})).obj (K.X 0) := by
  let A₀ (Δ : SimplexCategoryᵒᵖ) : SimplicialObject.Splitting.IndexSet Δ :=
    SimplicialObject.Splitting.IndexSet.mk (simplexToZero Δ.unop)
  have hA₀_eq : ∀ (Δ : SimplexCategoryᵒᵖ) (A : SimplicialObject.Splitting.IndexSet Δ),
      A.1.unop.len = 0 → A = A₀ Δ := by
    intro Δ A hlen
    rcases A with ⟨⟨n⟩, ⟨e, he⟩⟩
    have hn : n = ⦋0⦌ := by
      cases n with | mk m =>
      change m = 0 at hlen; subst hlen; rfl
    subst hn
    have heq : e = simplexToZero Δ.unop := simplexToZero_unique e
    subst heq
    rfl
  let homApp (Δ : SimplexCategoryᵒᵖ) :
      (Abelian.DoldKan.Γ.obj (brutalTrunc K 0)).obj Δ ⟶ K.X 0 :=
    Sigma.desc fun A ↦
      if h : A.1.unop.len = 0 then
        eqToHom (by simp [AlgebraicTopology.DoldKan.Γ₀.Obj.summand, brutalTrunc, brutalTruncObj, h])
      else 0
  let invApp (Δ : SimplexCategoryᵒᵖ) :
      K.X 0 ⟶ (Abelian.DoldKan.Γ.obj (brutalTrunc K 0)).obj Δ :=
    eqToHom (by
      change K.X 0 = if (0 : ℕ) ≤ 0 then K.X 0 else 0
      simp) ≫
      Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand (brutalTrunc K 0) Δ) (A₀ Δ)
  have hinv_hom (Δ : SimplexCategoryᵒᵖ) : invApp Δ ≫ homApp Δ = 𝟙 (K.X 0) := by
    dsimp only [invApp, homApp]
    rw [Category.assoc, colimit.ι_desc]
    have h0 : (A₀ Δ).1.unop.len = 0 := rfl
    change eqToHom _ ≫ (if h : (A₀ Δ).1.unop.len = 0 then
      eqToHom (by change (if (A₀ Δ).1.unop.len ≤ 0 then K.X (A₀ Δ).1.unop.len else 0) = K.X 0; simp [h])
    else 0) = 𝟙 (K.X 0)
    simp [h0]
  have hhom_inv (Δ : SimplexCategoryᵒᵖ) :
      homApp Δ ≫ invApp Δ = 𝟙 ((Abelian.DoldKan.Γ.obj (brutalTrunc K 0)).obj Δ) := by
    apply colimit.hom_ext; rintro ⟨A⟩
    change (Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand (brutalTrunc K 0) Δ) A ≫
      homApp Δ) ≫ invApp Δ =
      Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand (brutalTrunc K 0) Δ) A
    dsimp only [homApp]
    rw [colimit.ι_desc]
    change (if h : A.1.unop.len = 0 then eqToHom _ else 0) ≫ invApp Δ = _
    by_cases h0 : A.1.unop.len = 0
    · obtain rfl := hA₀_eq Δ A h0
      simp only [h0, ↓reduceDIte, invApp, eqToHom_refl, Category.id_comp]
    · simp only [h0, ↓reduceDIte, zero_comp]
      have hzero : IsZero (AlgebraicTopology.DoldKan.Γ₀.Obj.summand (brutalTrunc K 0) Δ A) := by
        change IsZero (if A.1.unop.len ≤ 0 then K.X A.1.unop.len else 0)
        have hnot : ¬ A.1.unop.len ≤ 0 := by omega
        simp only [hnot, ↓reduceIte]
        exact Limits.isZero_zero _
      exact hzero.eq_of_src _ _
  have hnat_inv {Δ₁ Δ₂ : SimplexCategoryᵒᵖ} (θ : Δ₁ ⟶ Δ₂) :
      invApp Δ₁ ≫ (Abelian.DoldKan.Γ.obj (brutalTrunc K 0)).map θ = invApp Δ₂ := by
    dsimp only [invApp]
    rw [Category.assoc]
    have hfac : simplexToZero Δ₂.unop ≫ 𝟙 ⦋0⦌ = θ.unop ≫ (A₀ Δ₁).e :=
      simplexToZero_unique _ |>.trans (simplexToZero_unique _).symm
    have h := AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand₀ (brutalTrunc K 0) (A₀ Δ₁)
      (θ := θ) hfac
    rw [AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono_id] at h
    exact congrArg (eqToHom _ ≫ ·) (h.trans (Category.id_comp _))
  refine (NatIso.ofComponents (fun Δ ↦
    { hom := invApp Δ
      inv := homApp Δ
      hom_inv_id := hinv_hom Δ
      inv_hom_id := hhom_inv Δ })
    (fun {Δ₁ Δ₂} θ ↦ by
      change 𝟙 (K.X 0) ≫ invApp Δ₂ = invApp Δ₁ ≫ (Abelian.DoldKan.Γ.obj (brutalTrunc K 0)).map θ
      rw [Category.id_comp, hnat_inv θ])).symm

/-- `doldKanPresheaf (brutalTrunc K 0)` is naturally isomorphic to the constant simplicial presheaf
at `K.X 0 ⋙ forget AddCommGrpCat`. -/
def doldKanPresheafBrutalTruncZeroIso (K : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) :
    doldKanPresheaf (brutalTrunc K 0) ≅
      constantSimplicialPresheaf (K.X 0 ⋙ forget AddCommGrpCat.{u}) :=
  let e := doldKanΓBrutalTruncZeroIso K
  NatIso.ofComponents (fun W ↦
    NatIso.ofComponents (fun Δ ↦ (forget AddCommGrpCat.{u}).mapIso ((e.app Δ).app W))
      (fun {Δ₁ Δ₂} θ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (e.hom.naturality θ) W) x))
    (fun {W₁ W₂} g ↦ by
      apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro x
      exact ConcreteCategory.congr_hom ((e.hom.app Δ).naturality g) x)

/-- Natural isomorphism between applying `sheafToPresheaf` to `singleChainObj M r` and taking
`singleChainObj M.obj r`. -/
private def sheafToPresheafSingleIso (J : GrothendieckTopology C)
    (M : CategoryTheory.Sheaf J AddCommGrpCat.{u}) (r : ℕ) :
    ((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (singleChainObj M r) ≅ singleChainObj M.obj r :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k ↦ if h : k = r then
      (sheafToPresheaf J AddCommGrpCat.{u}).mapIso
        (eqToIso (by subst h; rfl) ≪≫
          HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) r M) ≪≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) r M.obj).symm ≪≫
        eqToIso (by subst h; rfl)
    else
      Limits.IsZero.iso
        ((sheafToPresheaf J AddCommGrpCat.{u}).map_isZero
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) r M k h))
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) r M.obj k h))
    (fun i j hij ↦ by
      by_cases hi : i = r
      · have hj : j ≠ r := by
          intro hj
          have hrel : r + 1 = r := by simp [hi, hj] at hij
          omega
        exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) r M.obj j hj).eq_of_tgt _ _
      · exact ((sheafToPresheaf J AddCommGrpCat.{u}).map_isZero
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) r M i hi)).eq_of_src _ _)

/-- `doldKanPresheaf` preserves all small limits (hence pullbacks and terminal objects). -/
private def doldKanPresheafFunctor :
    ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ ⥤ Cᵒᵖ ⥤ SSet.{u} where
  obj := doldKanPresheaf
  map := doldKanPresheafMap
  map_id := doldKanPresheafMap_id
  map_comp := doldKanPresheafMap_comp

private instance preservesLimits_doldKanPresheafFunctor :
    PreservesLimitsOfSize.{0, 0} (doldKanPresheafFunctor (C := C)) := by
  have : PreservesLimitsOfSize.{0, 0} (Abelian.DoldKan.Γ (A := Cᵒᵖ ⥤ AddCommGrpCat.{u})) :=
    Abelian.DoldKan.equivalence.toAdjunction.rightAdjoint_preservesLimits
  refine ⟨fun {J'} _ ↦ ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩
  refine evaluationJointlyReflectsLimits _ fun W ↦ ?_
  refine evaluationJointlyReflectsLimits _ fun Δ ↦ ?_
  have h1 : IsLimit (((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj W).mapCone
      (((evaluation SimplexCategoryᵒᵖ _).obj Δ).mapCone
        (Abelian.DoldKan.Γ.mapCone c))) :=
    isLimitOfPreserves ((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj W)
      (isLimitOfPreserves ((evaluation SimplexCategoryᵒᵖ _).obj Δ)
        (isLimitOfPreserves Abelian.DoldKan.Γ hc))
  exact isLimitOfPreserves (forget AddCommGrpCat.{u}) h1

/-- Strict pullback square in `ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ`:
`brutalTrunc K j` is the strict pullback of `brutalTruncProj K j : brutalTrunc K (j+1) ⟶ K_{j+1}[j+1]`
along `0 : 0 ⟶ K_{j+1}[j+1]`. -/
private theorem isPullback_brutalTrunc (K : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) (j : ℕ) :
    IsPullback (brutalTruncIncl K j) (0 : brutalTrunc K j ⟶ 0)
      (brutalTruncProj K j) (0 : (0 : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) ⟶
        singleChainObj (K.X (j + 1)) (j + 1)) := by
  have hw : brutalTruncIncl K j ≫ brutalTruncProj K j =
      (0 : brutalTrunc K j ⟶ 0) ≫ (0 : (0 : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) ⟶
        singleChainObj (K.X (j + 1)) (j + 1)) := by
    apply HomologicalComplex.hom_ext; intro k
    simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f_apply, zero_comp]
    by_cases hk : k = j + 1
    · subst hk
      change (if h : j + 1 ≤ j then _ else 0) ≫ _ = 0
      have hnot : ¬ j + 1 ≤ j := by omega
      simp [hnot]
    · change _ ≫ (if h : k = j + 1 then _ else 0) = 0
      simp [hk]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s ↦
      { f := fun k ↦ if h : k ≤ j then
          s.fst.f k ≫ eqToHom (by simp [brutalTrunc, brutalTruncObj, h, show k ≤ j + 1 by omega])
        else 0
        comm' := fun k₁ k₂ hrel ↦ by
          have hk : k₂ + 1 = k₁ := hrel
          subst hk
          by_cases h1 : k₂ + 1 ≤ j
          · have h2 : k₂ ≤ j := by omega
            have h1' : k₂ + 1 ≤ j + 1 := by omega
            have h2' : k₂ ≤ j + 1 := by omega
            simp only [h1, h2, ↓reduceDIte, brutalTrunc_d, brutalTruncD, Category.assoc]
            have hcomm := s.fst.comm (k₂ + 1) k₂
            simp only [brutalTrunc_d, brutalTruncD, h1', ↓reduceDIte] at hcomm
            have e1j : (brutalTrunc K j).X (k₂ + 1) = K.X (k₂ + 1) := by
              simp [brutalTrunc_X, brutalTruncObj, h1]
            have e1 : (brutalTrunc K (j + 1)).X (k₂ + 1) = K.X (k₂ + 1) := by
              simp [brutalTrunc_X, brutalTruncObj, h1']
            have e2j : (brutalTrunc K j).X k₂ = K.X k₂ := by
              simp [brutalTrunc_X, brutalTruncObj, h2]
            have e2 : (brutalTrunc K (j + 1)).X k₂ = K.X k₂ := by
              simp [brutalTrunc_X, brutalTruncObj, h2']
            calc s.fst.f (k₂ + 1) ≫ eqToHom (e1.trans e1j.symm) ≫ eqToHom e1j ≫
                  K.d (k₂ + 1) k₂ ≫ eqToHom e2j.symm
                = (s.fst.f (k₂ + 1) ≫ eqToHom e1 ≫ K.d (k₂ + 1) k₂ ≫ eqToHom e2.symm) ≫
                    eqToHom (e2.trans e2j.symm) := by
                    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
              _ = (s.pt.d (k₂ + 1) k₂ ≫ s.fst.f k₂) ≫ eqToHom (e2.trans e2j.symm) := by
                    rw [← hcomm]
              _ = s.pt.d (k₂ + 1) k₂ ≫ s.fst.f k₂ ≫ eqToHom (e2.trans e2j.symm) :=
                    Category.assoc _ _ _
          · simp only [h1, ↓reduceDIte, zero_comp]
            by_cases h2 : k₂ ≤ j
            · simp only [h2, ↓reduceDIte]
              have hjk : j = k₂ := by omega
              subst hjk
              -- `s.fst.f (j + 1) = 0` because `s.fst ≫ brutalTruncProj K j = 0`!
              have hcond : s.fst.f (j + 1) ≫ (brutalTruncProj K j).f (j + 1) = 0 := by
                have hc := congrArg (fun φ : _ ⟶ singleChainObj (K.X (j + 1)) (j + 1) ↦ φ.f (j + 1))
                  s.condition
                simpa [HomologicalComplex.comp_f] using hc
              have hfst0 : s.fst.f (j + 1) = 0 := by
                have : IsIso ((brutalTruncProj K j).f (j + 1)) := by
                  change IsIso (if h : j + 1 = j + 1 then _ else 0)
                  simp only [↓reduceDIte]; infer_instance
                exact (cancel_mono ((brutalTruncProj K j).f (j + 1))).1 (by simp [hcond])
              have hcomm := s.fst.comm (j + 1) j
              rw [hfst0, zero_comp] at hcomm
              rw [← Category.assoc, ← hcomm, zero_comp]
            · simp only [h2, ↓reduceDIte, comp_zero] })
    (fun s ↦ by
      apply HomologicalComplex.hom_ext; intro k
      simp only [HomologicalComplex.comp_f]
      by_cases hk : k ≤ j
      · change (if h : k ≤ j then _ else 0) ≫ (if h : k ≤ j then _ else 0) = s.fst.f k
        simp only [hk, ↓reduceDIte, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      · simp only [hk, ↓reduceDIte, zero_comp]
        by_cases hk1 : k = j + 1
        · subst hk1
          have hcond : s.fst.f (j + 1) ≫ (brutalTruncProj K j).f (j + 1) = 0 := by
            have hc := congrArg (fun φ : _ ⟶ singleChainObj (K.X (j + 1)) (j + 1) ↦ φ.f (j + 1))
              s.condition
            simpa [HomologicalComplex.comp_f] using hc
          have : IsIso ((brutalTruncProj K j).f (j + 1)) := by
            change IsIso (if h : j + 1 = j + 1 then _ else 0)
            simp only [↓reduceDIte]; infer_instance
          exact ((cancel_mono ((brutalTruncProj K j).f (j + 1))).1 (by simp [hcond])).symm
        · have hnot : ¬ k ≤ j + 1 := by omega
          have hz : IsZero ((brutalTrunc K (j + 1)).X k) := by
            change IsZero (if k ≤ j + 1 then K.X k else 0)
            simp only [hnot, ↓reduceIte]; exact Limits.isZero_zero _
          exact hz.eq_of_tgt _ _)
    (fun s ↦ (Limits.isZero_zero _).eq_of_tgt _ _)
    (fun s m hm1 _ ↦ by
      apply HomologicalComplex.hom_ext; intro k
      by_cases hk : k ≤ j
      · have hk1 := congrArg (fun φ : _ ⟶ brutalTrunc K (j + 1) ↦ φ.f k) hm1
        simp only [HomologicalComplex.comp_f] at hk1
        change m.f k = (if h : k ≤ j then _ else 0)
        simp only [hk, ↓reduceDIte]
        rw [← hk1]
        change m.f k = (m.f k ≫ (if h : k ≤ j then _ else 0)) ≫ eqToHom _
        simp only [hk, ↓reduceDIte, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      · have hz : IsZero ((brutalTrunc K j).X k) := by
          change IsZero (if k ≤ j then K.X k else 0)
          simp only [hk, ↓reduceIte]; exact Limits.isZero_zero _
        exact hz.eq_of_tgt _ _))

/-- Helper: in `projectiveKanQuillenModelCategory Cᵒᵖ`, if `QP` is projectively cofibrant and
`p : E ⟶ B` is a projective fibration (objectwise Kan fibration), then `eHomWhiskerLeft SSet QP p`
is a Kan fibration. -/
private theorem fibration_eHomWhiskerLeft_of_projective
    {QP E B : Cᵒᵖ ⥤ SSet.{u}}
    (hQP : letI := projectiveKanQuillenModelCategory Cᵒᵖ; IsCofibrant QP)
    (p : E ⟶ B) (hp : ∀ c : Cᵒᵖ, Fibration (p.app c)) :
    letI := diagramSimplicialEnrichment Cᵒᵖ
    Fibration (eHomWhiskerLeft SSet.{u} QP p) := by
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := projectiveKanQuillenModelCategory Cᵒᵖ
  let : EnrichedOrdinaryCategory SSet.{u} (Cᵒᵖ ⥤ SSet.{u}) := diagramSimplicialEnrichment Cᵒᵖ
  have : IsCofibrant QP := hQP
  have hpfib : fibrations (Cᵒᵖ ⥤ SSet.{u}) p := by
    rw [projectiveKanQuillenModelCategory_fibrations]
    exact fun c ↦ (fibration_iff (p.app c)).1 (hp c)
  let T := diagramSimplicialTensorCotensor Cᵒᵖ
  have hT : T.IsModelCompatible := diagramSimplicialTensorCotensor_isModelCompatible_projective Cᵒᵖ
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro K L i hi
  exact (((T.enrichedModelTensors hT).tensorHom QP).hasLiftingProperty_iff i p).1
    (((trivialCofibrations_rlp (Cᵒᵖ ⥤ SSet.{u})).symm ▸ hpfib) _
      (((T.enrichedModelTensors hT).tensorHomQuillen QP).map_trivialCofibration i hi))

/-- **Brutal-truncation mapping-space invariance (`#3920#issuecomment-8021472441` §2).**
For any chain complex `D` of abelian sheaves whose degrees `1 ≤ k ≤ j` are injective sheaves,
any discrete presheaf `P : Cᵒᵖ ⥤ Type u`, and any projective cofibrant replacement `qP : QP ↠ χ_P`,
precomposition with `qP` induces a weak equivalence
`Map(χ_P, DK(i (D_{\le j}))) ⟶ Map(QP, DK(i (D_{\le j})))`. -/
theorem weakEquivalence_mappingPrecomp_doldKan_brutalTrunc
    (J : GrothendieckTopology C) (D : ChainComplex (CategoryTheory.Sheaf J AddCommGrpCat.{u}) ℕ)
    (j : ℕ) (hInj : ∀ k, 1 ≤ k → k ≤ j → Injective (D.X k))
    (P : Cᵒᵖ ⥤ Type u) {QP : Cᵒᵖ ⥤ SSet.{u}}
    (hQP : letI := projectiveKanQuillenModelCategory Cᵒᵖ; IsCofibrant QP)
    (qP : QP ⟶ constantSimplicialPresheaf P)
    (hqP : letI := projectiveKanQuillenModelCategory Cᵒᵖ; trivialFibrations (Cᵒᵖ ⥤ SSet.{u}) qP) :
    simplicialGeometricWeakEquivalences
      (simplicialPresheafMappingPrecomp
        (doldKanPresheaf (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
          (brutalTrunc D j))) qP) := by
  let _ := diagramSimplicialEnrichment Cᵒᵖ
  let iF := sheafToPresheaf J AddCommGrpCat.{u}
  -- Note `iF (brutalTrunc D j)` is canonically isomorphic to `brutalTrunc (iF D) j`.
  have hBrutalIso (m : ℕ) :
      ((iF.mapHomologicalComplex (ComplexShape.down ℕ)).obj (brutalTrunc D m)) ≅
        brutalTrunc ((iF.mapHomologicalComplex (ComplexShape.down ℕ)).obj D) m :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k ↦ if hk : k ≤ m then
        eqToIso (by simp [brutalTrunc, brutalTruncObj, hk])
      else
        Limits.IsZero.iso
          (iF.map_isZero (by
            change IsZero (if k ≤ m then D.X k else 0)
            simp only [hk, ↓reduceIte]; exact Limits.isZero_zero _))
          (by
            change IsZero (if k ≤ m then (D.X k).obj else 0)
            simp only [hk, ↓reduceIte]; exact Limits.isZero_zero _))
      (fun k₁ k₂ hrel ↦ by
        have hk : k₂ + 1 = k₁ := hrel; subst hk
        by_cases h1 : k₂ + 1 ≤ m
        · have h2 : k₂ ≤ m := by omega
          simp [brutalTrunc_d, brutalTruncD, h1, h2, eqToHom_map]
        · exact (iF.map_isZero (by
            change IsZero (if k₂ + 1 ≤ m then D.X (k₂ + 1) else 0)
            simp only [h1, ↓reduceIte]; exact Limits.isZero_zero _)).eq_of_src _ _)
  let eB := hBrutalIso j
  have hnatB : simplicialPresheafMappingPrecomp (doldKanPresheaf ((iF.mapHomologicalComplex _).obj
        (brutalTrunc D j))) qP ≫
      eHomWhiskerLeft SSet.{u} QP (doldKanPresheafMap eB.hom) =
      eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) (doldKanPresheafMap eB.hom) ≫
      simplicialPresheafMappingPrecomp
        (doldKanPresheaf (brutalTrunc ((iF.mapHomologicalComplex _).obj D) j)) qP := by
    apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro α
    apply NatTrans.ext; funext W; apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro p
    rfl
  have : IsIso (doldKanPresheafMap eB.hom) :=
    doldKanPresheafFunctor.map_isIso eB.hom
  have : IsIso (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) (doldKanPresheafMap eB.hom)) :=
    ((eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op (constantSimplicialPresheaf P))).map_isIso _
  have : IsIso (eHomWhiskerLeft SSet.{u} QP (doldKanPresheafMap eB.hom)) :=
    ((eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op QP)).map_isIso _
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
    (eHomWhiskerLeft SSet.{u} QP (doldKanPresheafMap eB.hom)), hnatB,
    simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  -- Now induct on `m` for `K := (iF.mapHomologicalComplex _).obj D`.
  let K := (iF.mapHomologicalComplex (ComplexShape.down ℕ)).obj D
  suffices hMain : ∀ (m : ℕ), (∀ k, 1 ≤ k → k ≤ m → Injective (D.X k)) →
      simplicialGeometricWeakEquivalences
        (simplicialPresheafMappingPrecomp (doldKanPresheaf (brutalTrunc K m)) qP) from
    hMain j hInj
  intro m hmInj
  induction m with
  | zero =>
    let e0 := doldKanPresheafBrutalTruncZeroIso K
    have hnat0 : simplicialPresheafMappingPrecomp (doldKanPresheaf (brutalTrunc K 0)) qP ≫
        eHomWhiskerLeft SSet.{u} QP e0.hom =
        eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) e0.hom ≫
        simplicialPresheafMappingPrecomp (constantSimplicialPresheaf (K.X 0 ⋙ forget AddCommGrpCat.{u})) qP := by
      apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro α
      apply NatTrans.ext; funext W; apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro p
      rfl
    have : IsIso (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) e0.hom) :=
      ((eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op (constantSimplicialPresheaf P))).map_isIso _
    have : IsIso (eHomWhiskerLeft SSet.{u} QP e0.hom) :=
      ((eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op QP)).map_isIso _
    rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
      (eHomWhiskerLeft SSet.{u} QP e0.hom), hnat0,
      simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
    have hqW : diagramWeakEquivalences Cᵒᵖ SSet.{u} qP :=
      (projectiveKanQuillenModelCategory_weakEquivalences Cᵒᵖ) ▸ hqP.2
    have : IsIso (simplicialPresheafMappingPrecomp
        (constantSimplicialPresheaf (K.X 0 ⋙ forget AddCommGrpCat.{u})) qP) :=
      isIso_simplicialPresheafMappingPrecomp_constant P (K.X 0 ⋙ forget AddCommGrpCat.{u}) qP hqW
    exact MorphismProperty.of_isIso _ _
  | succ j ih =>
    have hInj_le : ∀ k, 1 ≤ k → k ≤ j → Injective (D.X k) :=
      fun k h1 hk ↦ hmInj k h1 (Nat.le_succ_of_le hk)
    have : Injective (D.X (j + 1)) := hmInj (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) le_rfl
    have hIH := ih hInj_le
    -- Apply `simplicialGeometricWeakEquivalences_of_kanFibration_fiber` to
    -- `Map(χ_P, DK(K_{≤j+1})) → Map(χ_P, DK(K_{j+1}[j+1]))` and `Map(QP, DK(K_{≤j+1})) → Map(QP, DK(K_{j+1}[j+1]))`.
    let pPresheaf : doldKanPresheaf (brutalTrunc K (j + 1)) ⟶
        doldKanPresheaf (singleChainObj (D.X (j + 1)).obj (j + 1)) :=
      doldKanPresheafMap (brutalTruncProj K j)
    let pP := eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) pPresheaf
    let pQP := eHomWhiskerLeft SSet.{u} QP pPresheaf
    let fMap := simplicialPresheafMappingPrecomp (doldKanPresheaf (brutalTrunc K (j + 1))) qP
    let gMap := simplicialPresheafMappingPrecomp
      (doldKanPresheaf (singleChainObj (D.X (j + 1)).obj (j + 1))) qP
    have hsq : fMap ≫ pQP = pP ≫ gMap := by
      apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro α
      apply NatTrans.ext; funext W; apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro p
      rfl
    -- (a) `gMap` is a weak equivalence by `weakEquivalence_mappingPrecomp_doldKan_single_of_injective`.
    have hgWeq : simplicialGeometricWeakEquivalences gMap :=
      weakEquivalence_mappingPrecomp_doldKan_single_of_injective J (D.X (j + 1)) (j + 1) P qP hqP
    -- (b) `pPresheaf` is an objectwise Kan fibration (by `brutalTruncProj_splitEpi` + `fibration_doldKanSSetMap_of_pos_surjective`).
    have hpObjFib : ∀ c : Cᵒᵖ, Fibration (pPresheaf.app c) := by
      intro c
      let e1 := doldKanPresheafObjIso (brutalTrunc K (j + 1)) c
      let e2 := doldKanPresheafObjIso (singleChainObj (D.X (j + 1)).obj (j + 1)) c
      have hnat : pPresheaf.app c ≫ e2.hom = e1.hom ≫
          doldKanSSetMap ((((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj c).mapHomologicalComplex _).map
            (brutalTruncProj K j)) :=
        doldKanPresheafObjIso_naturality (brutalTruncProj K j) c
      have hsurj : ∀ k : ℕ, Function.Surjective
          (((((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj c).mapHomologicalComplex _).map
            (brutalTruncProj K j)).f (k + 1)) := by
        intro k
        let sp := brutalTruncProj_splitEpi K j (k + 1)
        exact fun y ↦ ⟨(sp.section_.app c) y, by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app sp.id c) y
          exact h⟩
      have hfib : Fibration (doldKanSSetMap
          ((((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj c).mapHomologicalComplex _).map
            (brutalTruncProj K j))) :=
        fibration_doldKanSSetMap_of_pos_surjective _ hsurj
      have hcomp : Fibration (e1.hom ≫ doldKanSSetMap
          ((((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj c).mapHomologicalComplex _).map
            (brutalTruncProj K j)) ≫ e2.inv) := inferInstance
      have heq : pPresheaf.app c = e1.hom ≫ doldKanSSetMap
          ((((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj c).mapHomologicalComplex _).map
            (brutalTruncProj K j)) ≫ e2.inv := by
        rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [heq]; exact hcomp
    -- (c) `pQP` is a Kan fibration between Kan complexes.
    have : Fibration pQP := fibration_eHomWhiskerLeft_of_projective hQP pPresheaf hpObjFib
    have : (simplicialPresheafMappingSpace QP (doldKanPresheaf (brutalTrunc K (j + 1)))).KanComplex := by
      let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := projectiveKanQuillenModelCategory Cᵒᵖ
      have : IsCofibrant QP := hQP
      have : IsFibrant (doldKanPresheaf (brutalTrunc K (j + 1))) := by
        rw [isFibrant_iff, fibration_iff, projectiveKanQuillenModelCategory_fibrations]
        intro c
        have : ((doldKanPresheaf (brutalTrunc K (j + 1))).obj c).KanComplex :=
          kanComplex_doldKanPresheaf_obj _ c
        exact (fibration_iff _).1 ((isFibrant_iff_of_isTerminal _
          (terminalIsTerminal.isTerminalObj ((evaluation Cᵒᵖ SSet.{u}).obj c) _)).1 this)
      exact IsSimplicialModelCategory.kanComplex_eHom
        (projective_isSimplicialModelCategory Cᵒᵖ) QP _
    have : (simplicialPresheafMappingSpace QP
        (doldKanPresheaf (singleChainObj (D.X (j + 1)).obj (j + 1)))).KanComplex := by
      let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := projectiveKanQuillenModelCategory Cᵒᵖ
      have : IsCofibrant QP := hQP
      have : IsFibrant (doldKanPresheaf (singleChainObj (D.X (j + 1)).obj (j + 1))) := by
        rw [isFibrant_iff, fibration_iff, projectiveKanQuillenModelCategory_fibrations]
        intro c
        have : ((doldKanPresheaf (singleChainObj (D.X (j + 1)).obj (j + 1))).obj c).KanComplex :=
          kanComplex_doldKanPresheaf_obj _ c
        exact (fibration_iff _).1 ((isFibrant_iff_of_isTerminal _
          (terminalIsTerminal.isTerminalObj ((evaluation Cᵒᵖ SSet.{u}).obj c) _)).1 this)
      exact IsSimplicialModelCategory.kanComplex_eHom
        (projective_isSimplicialModelCategory Cᵒᵖ) QP _
    -- (d) `pP` is a Kan fibration between Kan complexes (via `simplicialPresheafMappingSpaceConstantDoldKanIso P`).
    let _ := discretePresheafSectionsFunctor_additive P
    let eP1 := simplicialPresheafMappingSpaceConstantDoldKanIso P (brutalTrunc K (j + 1))
    let eP2 := simplicialPresheafMappingSpaceConstantDoldKanIso P
      (singleChainObj (D.X (j + 1)).obj (j + 1))
    have hKanP1 : (simplicialPresheafMappingSpace (constantSimplicialPresheaf P)
        (doldKanPresheaf (brutalTrunc K (j + 1)))).KanComplex := by
      have := kanComplex_doldKanSSet (((discretePresheafSectionsFunctor P).mapHomologicalComplex _).obj
        (brutalTrunc K (j + 1)))
      exact kanComplex_of_iso eP1.symm
    have hKanP2 : (simplicialPresheafMappingSpace (constantSimplicialPresheaf P)
        (doldKanPresheaf (singleChainObj (D.X (j + 1)).obj (j + 1)))).KanComplex := by
      have := kanComplex_doldKanSSet (((discretePresheafSectionsFunctor P).mapHomologicalComplex _).obj
        (singleChainObj (D.X (j + 1)).obj (j + 1)))
      exact kanComplex_of_iso eP2.symm
    have : Fibration pP := by
      have hnat : pP ≫ eP2.hom = eP1.hom ≫
          doldKanSSetMap (((discretePresheafSectionsFunctor P).mapHomologicalComplex _).map
            (brutalTruncProj K j)) := by
        apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro α
        have h := ConcreteCategory.congr_hom
          (additiveFunctorMapDoldKanΓIso_naturality (discretePresheafSectionsFunctor P)
            (brutalTruncProj K j) Δ)
          { app := fun c x ↦ (α.app c).app Δ (x, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 Δ.unop))
            naturality := fun {c d} f x ↦
              (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality f) Δ)
                ((x, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 Δ.unop)) :
                  P.obj c × (SSet.stdSimplex.obj Δ.unop).obj Δ)).symm }
        exact h
      have hsurj : ∀ k : ℕ, Function.Surjective
          ((((discretePresheafSectionsFunctor P).mapHomologicalComplex _).map
            (brutalTruncProj K j)).f (k + 1)) := by
        intro k
        let sp := brutalTruncProj_splitEpi K j (k + 1)
        exact fun y ↦ ⟨(discretePresheafSectionsFunctor P).map sp.section_ y, by
          have h := ConcreteCategory.congr_hom
            (show (discretePresheafSectionsFunctor P).map sp.section_ ≫
                (discretePresheafSectionsFunctor P).map ((brutalTruncProj K j).f (k + 1)) = 𝟙 _ by
              rw [← CategoryTheory.Functor.map_comp, sp.id, CategoryTheory.Functor.map_id]) y
          exact h⟩
      have hfib : Fibration (doldKanSSetMap
          (((discretePresheafSectionsFunctor P).mapHomologicalComplex _).map
            (brutalTruncProj K j))) :=
        fibration_doldKanSSetMap_of_pos_surjective _ hsurj
      have hcomp : Fibration (eP1.hom ≫ doldKanSSetMap
          (((discretePresheafSectionsFunctor P).mapHomologicalComplex _).map
            (brutalTruncProj K j)) ≫ eP2.inv) := inferInstance
      have heq : pP = eP1.hom ≫ doldKanSSetMap
          (((discretePresheafSectionsFunctor P).mapHomologicalComplex _).map
            (brutalTruncProj K j)) ≫ eP2.inv := by
        rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [heq]; exact hcomp
    -- (e) Identify the strict fibers of `pP` and `pQP` over the zero vertex `b0`!
    have hpbPresheaf : IsPullback (doldKanPresheafMap (brutalTruncIncl K j))
        (doldKanPresheafMap (0 : brutalTrunc K j ⟶ 0)) pPresheaf
        (doldKanPresheafMap (0 : (0 : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) ⟶
          singleChainObj (D.X (j + 1)).obj (j + 1))) :=
      (isPullback_brutalTrunc K j).map doldKanPresheafFunctor
    have hPresP : PreservesLimitsOfSize.{0, 0}
        ((eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op (constantSimplicialPresheaf P))) :=
      ((diagramSimplicialTensorCotensor Cᵒᵖ).tensorHom.adj (constantSimplicialPresheaf P)).rightAdjoint_preservesLimits
    have hPresQP : PreservesLimitsOfSize.{0, 0}
        ((eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op QP)) :=
      ((diagramSimplicialTensorCotensor Cᵒᵖ).tensorHom.adj QP).rightAdjoint_preservesLimits
    have hTermZero : IsTerminal (doldKanPresheaf (0 : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)) := by
      have hsub : ∀ W Δ, Subsingleton (((doldKanPresheaf (0 : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)).obj W).obj Δ) := by
        intro W Δ
        have h0 : IsZero (((Abelian.DoldKan.Γ.obj (0 : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)).obj Δ).obj W) :=
          ((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj W).map_isZero
            (((evaluation SimplexCategoryᵒᵖ _).obj Δ).map_isZero
              (Abelian.DoldKan.equivalence.inverse.map_isZero (Limits.isZero_zero _)))
        exact AddCommGrpCat.subsingleton_of_isZero h0
      exact IsTerminal.ofUniqueHom
        (fun X ↦
          { app := fun W ↦
              { app := fun Δ ↦ TypeCat.ofHom fun _ ↦
                  (0 : (((Abelian.DoldKan.Γ.obj (0 : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)).obj Δ).obj W))
                naturality := fun _ _ _ ↦ by
                  apply ConcreteCategory.hom_ext; intro _; exact (hsub W _).elim _ _ }
            naturality := fun _ _ _ ↦ by
              apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro _
              exact (hsub _ Δ).elim _ _ })
        (fun X m ↦ by
          apply NatTrans.ext; funext W; apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro x
          exact (hsub W Δ).elim _ _)
    have hTermP : IsTerminal (simplicialPresheafMappingSpace (constantSimplicialPresheaf P)
        (doldKanPresheaf (0 : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ))) :=
      hTermZero.isTerminalObj ((eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op (constantSimplicialPresheaf P))) _
    have hTermQP : IsTerminal (simplicialPresheafMappingSpace QP
        (doldKanPresheaf (0 : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ))) :=
      hTermZero.isTerminalObj ((eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op QP)) _
    let eZeroP : simplicialPresheafMappingSpace (constantSimplicialPresheaf P)
        (doldKanPresheaf (0 : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)) ≅ (Δ[0] : SSet.{u}) :=
      hTermP.uniqueUpToIso stdSimplex.isTerminalObj₀
    let eZeroQP : simplicialPresheafMappingSpace QP
        (doldKanPresheaf (0 : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)) ≅ (Δ[0] : SSet.{u}) :=
      hTermQP.uniqueUpToIso stdSimplex.isTerminalObj₀
    let zeroMapP : (Δ[0] : SSet.{u}) ⟶
        simplicialPresheafMappingSpace (constantSimplicialPresheaf P)
          (doldKanPresheaf (singleChainObj (D.X (j + 1)).obj (j + 1))) :=
      eZeroP.inv ≫ eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P)
        (doldKanPresheafMap (0 : (0 : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) ⟶
          singleChainObj (D.X (j + 1)).obj (j + 1)))
    let b0 := SSet.yonedaEquiv zeroMapP
    have hZeroMapP : zeroMapP = (SSet.const b0 : (Δ[0] : SSet.{u}) ⟶ _) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    have hconnP : ∀ y : SSet.π₀ (simplicialPresheafMappingSpace (constantSimplicialPresheaf P)
        (doldKanPresheaf (singleChainObj (D.X (j + 1)).obj (j + 1)))), y = SSet.π₀.mk b0 := by
      have hSub : Subsingleton (SSet.π₀ (doldKanSSet
          (((discretePresheafSectionsFunctor P).mapHomologicalComplex _).obj
            (singleChainObj (D.X (j + 1)).obj (j + 1))))) := by
        refine (doldKanPiZeroEquivHomologyZero _).subsingleton_congr.2 ?_
        have hz : IsZero ((((discretePresheafSectionsFunctor P).mapHomologicalComplex _).obj
            (singleChainObj (D.X (j + 1)).obj (j + 1))).X 0) :=
          (discretePresheafSectionsFunctor P).map_isZero
            (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) (j + 1) _ 0
              (Nat.succ_ne_zero j).symm)
        have hzH : IsZero ((((discretePresheafSectionsFunctor P).mapHomologicalComplex _).obj
            (singleChainObj (D.X (j + 1)).obj (j + 1))).homology 0) := by
          let M := (((discretePresheafSectionsFunctor P).mapHomologicalComplex _).obj
            (singleChainObj (D.X (j + 1)).obj (j + 1)))
          exact (HomologicalComplex.exactAt_iff_isZero_homology M 0).1
            ((HomologicalComplex.exactAt_iff M 0).2 (ShortComplex.exact_of_isZero_X₂ _ hz))
        exact AddCommGrpCat.subsingleton_of_isZero hzH
      have hSub' : Subsingleton (SSet.π₀ (simplicialPresheafMappingSpace (constantSimplicialPresheaf P)
          (doldKanPresheaf (singleChainObj (D.X (j + 1)).obj (j + 1))))) :=
        (Equiv.ofBijective (SSet.mapπ₀ eP2.hom)
          (bijective_mapπ₀_of_localized_isIso LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}
            eP2.hom inferInstance)).subsingleton_congr.2 hSub
      intro y; exact Subsingleton.elim y (SSet.π₀.mk b0)
    have hconnQP : ∀ y : SSet.π₀ (simplicialPresheafMappingSpace QP
        (doldKanPresheaf (singleChainObj (D.X (j + 1)).obj (j + 1)))),
        y = SSet.π₀.mk (gMap.app (op ⦋0⦌) b0) := by
      have hIsoG : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}.map gMap) :=
        (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map gMap).1 hgWeq
      have hbij := bijective_mapπ₀_of_localized_isIso
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u} gMap hIsoG
      intro y
      obtain ⟨x, rfl⟩ := hbij.2 y
      rw [hconnP x, SSet.mapπ₀_mk]
    -- (f) Apply `simplicialGeometricWeakEquivalences_of_kanFibration_fiber`!
    refine simplicialGeometricWeakEquivalences_of_kanFibration_fiber pP pQP fMap gMap hsq b0
      hconnQP hgWeq ?_
    have hpbP := hpbPresheaf.map ((eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op (constantSimplicialPresheaf P)))
    have hpbQP := hpbPresheaf.map ((eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op QP))
    have hZeroMapQP : eZeroQP.inv ≫ eHomWhiskerLeft SSet.{u} QP
        (doldKanPresheafMap (0 : (0 : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) ⟶
          singleChainObj (D.X (j + 1)).obj (j + 1))) =
        (SSet.const (gMap.app (op ⦋0⦌) b0) : (Δ[0] : SSet.{u}) ⟶ _) := by
      have hcomm : zeroMapP ≫ gMap =
          eZeroQP.inv ≫ eHomWhiskerLeft SSet.{u} QP
          (doldKanPresheafMap (0 : (0 : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) ⟶
            singleChainObj (D.X (j + 1)).obj (j + 1))) := by
        have h1 : eZeroP.inv ≫ simplicialPresheafMappingPrecomp (doldKanPresheaf 0) qP = eZeroQP.inv :=
          hTermQP.hom_ext _ _
        dsimp only [zeroMapP]
        rw [← h1, Category.assoc, Category.assoc]
        congr 1
      rw [← hcomm, hZeroMapP, SSet.const_comp]
    let eFibP : simplicialPresheafMappingSpace (constantSimplicialPresheaf P)
        (doldKanPresheaf (brutalTrunc K j)) ≅
        pullback pP (SSet.const b0 : (Δ[0] : SSet.{u}) ⟶ _) :=
      (IsPullback.of_iso hpbP (Iso.refl _) (Iso.refl _) eZeroP (Iso.refl _)
        (fst' := eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P)
          (doldKanPresheafMap (brutalTruncIncl K j)))
        (snd' := stdSimplex.isTerminalObj₀.from _)
        (f' := pP) (g' := SSet.const b0)
        (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl)
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl)
        (by
          change eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) (doldKanPresheafMap 0) ≫
            𝟙 _ = eZeroP.hom ≫ SSet.const b0
          rw [Category.comp_id, ← hZeroMapP, Iso.hom_inv_id_assoc])).isoPullback
    let eFibQP : simplicialPresheafMappingSpace QP (doldKanPresheaf (brutalTrunc K j)) ≅
        pullback pQP (SSet.const (gMap.app (op ⦋0⦌) b0) : (Δ[0] : SSet.{u}) ⟶ _) :=
      (IsPullback.of_iso hpbQP (Iso.refl _) (Iso.refl _) eZeroQP (Iso.refl _)
        (fst' := eHomWhiskerLeft SSet.{u} QP
          (doldKanPresheafMap (brutalTruncIncl K j)))
        (snd' := stdSimplex.isTerminalObj₀.from _)
        (f' := pQP) (g' := SSet.const (gMap.app (op ⦋0⦌) b0))
        (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl)
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl)
        (by
          change eHomWhiskerLeft SSet.{u} QP (doldKanPresheafMap 0) ≫ 𝟙 _ =
            eZeroQP.hom ≫ SSet.const (gMap.app (op ⦋0⦌) b0)
          rw [Category.comp_id, ← hZeroMapQP, Iso.hom_inv_id_assoc])).isoPullback
    rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso eFibP.hom _]
    convert (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ eFibQP.hom).2 hIH using 1
    apply pullback.hom_ext
    · have hFstP : eFibP.hom ≫ pullback.fst pP (SSet.const b0) =
          eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P)
            (doldKanPresheafMap (brutalTruncIncl K j)) :=
        IsPullback.isoPullback_hom_fst _
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hFstP, Category.assoc]
      trans (simplicialPresheafMappingPrecomp (doldKanPresheaf (brutalTrunc K j)) qP ≫
          eHomWhiskerLeft SSet.{u} QP (doldKanPresheafMap (brutalTruncIncl K j)))
      · apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro α
        apply NatTrans.ext; funext W; apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro p
        rfl
      · exact congrArg (simplicialPresheafMappingPrecomp (doldKanPresheaf (brutalTrunc K j)) qP ≫ ·)
          (IsPullback.isoPullback_hom_fst _).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The Dold–Kan simplicial presheaf `DK(i D_n(R))` associated to a truncated injective resolution
`D_n(R) = truncatedResolutionChain R n` of an abelian sheaf `A`. -/
abbrev doldKanResolutionPresheaf (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u}] {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}}
    (R : InjectiveResolution A) (n : ℕ) : Cᵒᵖ ⥤ SSet.{u} :=
  doldKanPresheaf (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
    (truncatedResolutionChain R n))

/-- Helper: in an injective model structure `I` on `Cᵒᵖ ⥤ SSet.{u}`, precomposition
`eHomWhiskerRight SSet q Z` along an objectwise weak equivalence `q : Q ⟶ P` into an `I`-fibrant
object `Z` is a weak equivalence (Ken Brown's lemma). -/
private theorem weakEquivalence_eHomWhiskerRight_injective
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {Q P Z : Cᵒᵖ ⥤ SSet.{u}} (q : Q ⟶ P) (hq : diagramWeakEquivalences Cᵒᵖ SSet.{u} q)
    (hZ : letI := I; IsFibrant Z) :
    letI := diagramSimplicialEnrichment Cᵒᵖ
    simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{u} q Z) := by
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := I
  let : EnrichedOrdinaryCategory SSet.{u} (Cᵒᵖ ⥤ SSet.{u}) := diagramSimplicialEnrichment Cᵒᵖ
  have : IsFibrant Z := hZ
  let T := diagramSimplicialTensorCotensor Cᵒᵖ
  have hT : T.IsModelCompatible := isModelCompatible_injective I hIcof hIw
  have hTrivCof : ∀ {A B : Cᵒᵖ ⥤ SSet.{u}} (j : A ⟶ B),
      Cofibration j → WeakEquivalence j →
      simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{u} j Z) := by
    intro A B j hjC hjW
    have : ∀ W : Cᵒᵖ ⥤ SSet.{u},
        ((eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op W)).IsRightAdjoint :=
      fun W ↦ (T.tensorHom.adj W).isRightAdjoint
    -- Show `eHomWhiskerRight j Z` is a trivial Kan fibration (`cofibrations.rlp`)!
    have htriv : trivialFibrations SSet.{u} (eHomWhiskerRight SSet.{u} j Z) := by
      rw [← cofibrations_rlp]
      intro K L u hu
      have huMono : Mono u :=
        (MorphismProperty.monomorphisms.iff u).1 (SSet.modelCategoryQuillen.cofibrations_eq ▸ hu)
      have hppT : trivialCofibrations (Cᵒᵖ ⥤ SSet.{u}) (T.pushoutProduct j u) :=
        hT.2 j u hjC huMono (Or.inl hjW)
      have hlp : HasLiftingProperty (T.pushoutProduct j u) (terminal.from Z) :=
        ((trivialCofibrations_rlp (Cᵒᵖ ⥤ SSet.{u})).symm ▸
          ((fibration_iff _).1 (inferInstance : Fibration (terminal.from Z)))) _ hppT
      let P0 := Functor.PullbackObjObj.ofIsTerminal (eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u}))
        j (terminal.from Z) terminalIsTerminal
      exact (T.tensorHom.hasLiftingProperty_iff
        (Functor.PushoutObjObj.ofHasPushout T.tensor j u) P0).1 hlp
    exact htriv.2
  have hqW : WeakEquivalence q := (weakEquivalence_iff q).2 (hIw ▸ hq)
  let d := MorphismProperty.factorizationData (cofibrations (Cᵒᵖ ⥤ SSet.{u}))
    (trivialFibrations (Cᵒᵖ ⥤ SSet.{u})) (coprod.desc q (𝟙 P))
  have hd_i_cof : Cofibration d.i := (cofibration_iff _).2 d.hi
  obtain ⟨_, hd_p_weq⟩ := (mem_trivialFibrations_iff d.p).1 d.hp
  have hInl_cof : Cofibration (coprod.inl : Q ⟶ Q ⨿ P) := by
    rw [cofibration_iff, hIcof]; intro c
    exact ((evaluation Cᵒᵖ SSet.{u}).obj c).map_mono (coprod.inl : Q ⟶ Q ⨿ P)
  have hInr_cof : Cofibration (coprod.inr : P ⟶ Q ⨿ P) := by
    rw [cofibration_iff, hIcof]; intro c
    exact ((evaluation Cᵒᵖ SSet.{u}).obj c).map_mono (coprod.inr : P ⟶ Q ⨿ P)
  have h1 : (coprod.inr ≫ d.i) ≫ d.p = 𝟙 P := by
    rw [Category.assoc, d.fac, coprod.inr_desc]
  have h2 : (coprod.inl ≫ d.i) ≫ d.p = q := by
    rw [Category.assoc, d.fac, coprod.inl_desc]
  have hInrI_weq : WeakEquivalence (coprod.inr ≫ d.i) := by
    have : WeakEquivalence ((coprod.inr ≫ d.i) ≫ d.p) := by rw [h1]; infer_instance
    exact weakEquivalence_of_postcomp (coprod.inr ≫ d.i) d.p
  have hInlI_weq : WeakEquivalence (coprod.inl ≫ d.i) := by
    have : WeakEquivalence ((coprod.inl ≫ d.i) ≫ d.p) := by rw [h2]; exact hqW
    exact weakEquivalence_of_postcomp (coprod.inl ≫ d.i) d.p
  have hW1 : simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{u} (coprod.inr ≫ d.i) Z) :=
    hTrivCof (coprod.inr ≫ d.i) inferInstance hInrI_weq
  have hW2 : simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{u} (coprod.inl ≫ d.i) Z) :=
    hTrivCof (coprod.inl ≫ d.i) inferInstance hInlI_weq
  have hWp : simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{u} d.p Z) := by
    have hcomp : eHomWhiskerRight SSet.{u} d.p Z ≫
        eHomWhiskerRight SSet.{u} (coprod.inr ≫ d.i) Z = 𝟙 _ := by
      rw [← eHomWhiskerRight_comp, h1, eHomWhiskerRight_id]
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hW1 ⊢
    have hcompQ : LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}.map
        (eHomWhiskerRight SSet.{u} d.p Z) ≫
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}.map
        (eHomWhiskerRight SSet.{u} (coprod.inr ≫ d.i) Z) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, hcomp, CategoryTheory.Functor.map_id]
    have : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}.map
        (eHomWhiskerRight SSet.{u} d.p Z) ≫
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}.map
        (eHomWhiskerRight SSet.{u} (coprod.inr ≫ d.i) Z)) := by rw [hcompQ]; infer_instance
    exact IsIso.of_isIso_comp_right
      (LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}.map
        (eHomWhiskerRight SSet.{u} d.p Z))
      (LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}.map
        (eHomWhiskerRight SSet.{u} (coprod.inr ≫ d.i) Z))
  have hWq : eHomWhiskerRight SSet.{u} d.p Z ≫
      eHomWhiskerRight SSet.{u} (coprod.inl ≫ d.i) Z = eHomWhiskerRight SSet.{u} q Z := by
    rw [← eHomWhiskerRight_comp, h2]
  rw [← hWq]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hWp hW2

/-- **Fibrant-replacement mapping-space invariance (`#3920#issuecomment-8021472441` §2).**
For any small site `(C, J)`, any abelian sheaf `A`, any injective resolution `R : InjectiveResolution A`,
any `n : ℕ`, any injective model structure `I` on `Cᵒᵖ ⥤ SSet.{u}`, any `I`-fibrant replacement
`j : doldKanResolutionPresheaf J R n ⟶ Ff` (`BifibrantFor I Ff`, `diagramWeakEquivalences j`), and
any discrete presheaf `P : Cᵒᵖ ⥤ Type u`, postcomposition with `j` induces a weak equivalence
`Map(χ_P, DK(i D_n(R))) ⟶ Map(χ_P, Ff)`. -/
theorem weakEquivalence_mappingPrecomp_doldKanResolution_fibrantReplacement
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A) (n : ℕ)
    {Ff : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
    (j : doldKanResolutionPresheaf J R n ⟶ Ff)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j)
    (P : Cᵒᵖ ⥤ Type u) :
    letI := diagramSimplicialEnrichment Cᵒᵖ
    simplicialGeometricWeakEquivalences
      (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) j) := by
  let _ := diagramSimplicialEnrichment Cᵒᵖ
  -- Step 1: Take a projective cofibrant replacement `qP : QP ↠ χ_P`.
  let := projectiveKanQuillenModelCategory Cᵒᵖ
  let d := @MorphismProperty.factorizationData (Cᵒᵖ ⥤ SSet.{u}) _
    (cofibrations (Cᵒᵖ ⥤ SSet.{u}))
    (trivialFibrations (Cᵒᵖ ⥤ SSet.{u})) _ _ _
    (initial.to (constantSimplicialPresheaf P))
  let QP := d.Z
  let qP : QP ⟶ constantSimplicialPresheaf P := d.p
  have hQP_cof : letI := projectiveKanQuillenModelCategory Cᵒᵖ; IsCofibrant QP := by
    let := projectiveKanQuillenModelCategory Cᵒᵖ
    rw [isCofibrant_iff, cofibration_iff]
    have hInit : d.i = initial.to QP := initial.hom_ext _ _
    rw [← hInit]
    exact d.hi
  have hqP_triv : letI := projectiveKanQuillenModelCategory Cᵒᵖ;
      trivialFibrations (Cᵒᵖ ⥤ SSet.{u}) qP := d.hp
  -- Step 2: `brutalTrunc (truncatedResolutionChain R n) n ≅ truncatedResolutionChain R n`.
  let eTrunc : brutalTrunc (truncatedResolutionChain R n) n ≅ truncatedResolutionChain R n :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k ↦ if hk : k ≤ n then
        eqToIso (by simp [brutalTrunc, brutalTruncObj, hk])
      else
        Limits.IsZero.iso
          (by change IsZero (if k ≤ n then _ else 0); simp only [hk, ↓reduceIte]; exact Limits.isZero_zero _)
          (by
            cases k with
            | zero => omega
            | succ k =>
              change IsZero (if k + 1 ≤ n then _ else 0)
              simp only [hk, ↓reduceIte]
              exact Limits.isZero_zero _))
      (fun k₁ k₂ hrel ↦ by
        have hk : k₂ + 1 = k₁ := hrel; subst hk
        by_cases h1 : k₂ + 1 ≤ n
        · have h2 : k₂ ≤ n := by omega
          simp [brutalTrunc_d, brutalTruncD, h1, h2]
        · exact (show IsZero ((brutalTrunc (truncatedResolutionChain R n) n).X (k₂ + 1)) by
            change IsZero (if k₂ + 1 ≤ n then _ else 0)
            simp only [h1, ↓reduceIte]
            exact Limits.isZero_zero _).eq_of_src _ _)
  have hInj : ∀ k, 1 ≤ k → k ≤ n → Injective ((truncatedResolutionChain R n).X k) := by
    intro k h1 hkn
    cases k with
    | zero => omega
    | succ k =>
      change Injective (if k + 1 ≤ n then R.cocomplex.X (n - (k + 1)) else 0)
      simp only [hkn, ↓reduceIte]
      exact R.injective (n - (k + 1))
  -- Step 3: Left vertical `qP* : Map(χ_P, F) ⟶ Map(QP, F)` is a weak equivalence.
  have hLeft : simplicialGeometricWeakEquivalences
      (simplicialPresheafMappingPrecomp (doldKanResolutionPresheaf J R n) qP) := by
    have hBrut := weakEquivalence_mappingPrecomp_doldKan_brutalTrunc J
      (truncatedResolutionChain R n) n hInj P hQP_cof qP hqP_triv
    let eF : doldKanPresheaf (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
        (brutalTrunc (truncatedResolutionChain R n) n)) ≅ doldKanResolutionPresheaf J R n :=
      doldKanPresheafFunctor.mapIso
        (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).mapIso eTrunc)
    have hnat : simplicialPresheafMappingPrecomp _ qP ≫ eHomWhiskerLeft SSet.{u} QP eF.hom =
        eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) eF.hom ≫
        simplicialPresheafMappingPrecomp (doldKanResolutionPresheaf J R n) qP := by
      apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro α
      apply NatTrans.ext; funext W; apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro p
      rfl
    have : IsIso (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) eF.hom) :=
      ((eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op (constantSimplicialPresheaf P))).map_isIso _
    have : IsIso (eHomWhiskerLeft SSet.{u} QP eF.hom) :=
      ((eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op QP)).map_isIso _
    rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso
      (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) eF.hom) _,
      ← hnat, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
    exact hBrut
  -- Step 4: Bottom horizontal `j_* : Map(QP, F) ⟶ Map(QP, Ff)` is a weak equivalence.
  have hBottom : simplicialGeometricWeakEquivalences (eHomWhiskerLeft SSet.{u} QP j) := by
    let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := projectiveKanQuillenModelCategory Cᵒᵖ
    have : IsCofibrant QP := hQP_cof
    have : IsFibrant (doldKanResolutionPresheaf J R n) := by
      rw [isFibrant_iff, fibration_iff, projectiveKanQuillenModelCategory_fibrations]
      intro c
      have : ((doldKanResolutionPresheaf J R n).obj c).KanComplex :=
        kanComplex_doldKanPresheaf_obj _ c
      exact (fibration_iff _).1 ((isFibrant_iff_of_isTerminal _
        (terminalIsTerminal.isTerminalObj ((evaluation Cᵒᵖ SSet.{u}).obj c) _)).1 this)
    have : IsFibrant Ff := by
      rw [isFibrant_iff, fibration_iff, projectiveKanQuillenModelCategory_fibrations]
      intro c
      have : (Ff.obj c).KanComplex := pointwise_kanComplex_of_bifibrantFor I hIcof hIw hFf c
      exact (fibration_iff _).1 ((isFibrant_iff_of_isTerminal _
        (terminalIsTerminal.isTerminalObj ((evaluation Cᵒᵖ SSet.{u}).obj c) _)).1 this)
    have : WeakEquivalence j := (weakEquivalence_iff j).2
      ((projectiveKanQuillenModelCategory_weakEquivalences Cᵒᵖ).symm ▸ hj)
    let T := diagramSimplicialTensorCotensor Cᵒᵖ
    have hT := diagramSimplicialTensorCotensor_isModelCompatible_projective Cᵒᵖ
    exact (weakEquivalence_iff _).1
      (((T.enrichedModelTensors hT).tensorHomQuillen QP).map_fibrant_weakEquivalence j)
  -- Step 5: Right vertical `qP* : Map(χ_P, Ff) ⟶ Map(QP, Ff)` is a weak equivalence.
  have hRight : simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp Ff qP) :=
    weakEquivalence_eHomWhiskerRight_injective I hIcof hIw qP
      ((projectiveKanQuillenModelCategory_weakEquivalences Cᵒᵖ) ▸ hqP_triv.2) hFf.2
  -- Step 6: Conclude by 2-out-of-3 on the commutative square!
  have hsq : eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) j ≫
      simplicialPresheafMappingPrecomp Ff qP =
      simplicialPresheafMappingPrecomp (doldKanResolutionPresheaf J R n) qP ≫
      eHomWhiskerLeft SSet.{u} QP j := by
    apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro α
    apply NatTrans.ext; funext W; apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro p
    rfl
  have hComp : simplicialGeometricWeakEquivalences
      (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) j ≫
        simplicialPresheafMappingPrecomp Ff qP) := by
    rw [hsq]; exact simplicialGeometricWeakEquivalences.comp_mem _ _ hLeft hBottom
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hRight hComp ⊢
  rw [CategoryTheory.Functor.map_comp] at hComp
  exact IsIso.of_isIso_comp_right
    (LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}.map
      (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) j))
    (LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}.map
      (simplicialPresheafMappingPrecomp Ff qP))

end DoldKanPresheafMapping

/-! ### Section 3: Clause (1) of HTT Remark 7.2.2.17 — `F_n = DK(D_n)` lies in `Shv(N(C))` -/

section ClauseOne

variable {C : Type u} [SmallCategory C]

attribute [local instance] kanQuillenModelCategory

/-- Naturality of `simplicialPresheafMappingSpaceConstantDoldKanIso` in `P : Cᵒᵖ ⥤ Type u`. -/
private theorem simplicialPresheafMappingSpaceConstantDoldKanIso_naturality_left
    {P Q : Cᵒᵖ ⥤ Type u} (α : P ⟶ Q) (K : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) :
    letI := discretePresheafSectionsFunctor_additive P
    letI := discretePresheafSectionsFunctor_additive Q
    simplicialPresheafMappingPrecomp (doldKanPresheaf K)
        (Functor.whiskerRight α (SimplicialObject.const (Type u))) ≫
        (simplicialPresheafMappingSpaceConstantDoldKanIso P K).hom =
      (simplicialPresheafMappingSpaceConstantDoldKanIso Q K).hom ≫
        doldKanSSetMap
          ({ f := fun k ↦ discretePresheafSectionsPrecomp α (K.X k)
             comm' := fun i j _ ↦ by ext s; rfl } :
            ((discretePresheafSectionsFunctor Q).mapHomologicalComplex _).obj K ⟶
            ((discretePresheafSectionsFunctor P).mapHomologicalComplex _).obj K) := by
  let _ := discretePresheafSectionsFunctor_additive P
  let _ := discretePresheafSectionsFunctor_additive Q
  let η : discretePresheafSectionsFunctor Q ⟶ discretePresheafSectionsFunctor P :=
    { app := fun B ↦ discretePresheafSectionsPrecomp α B
      naturality := fun _ _ _ ↦ by ext s; rfl }
  apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro β
  exact ConcreteCategory.congr_hom
    (additiveFunctorMapDoldKanΓIso_naturality_functor η K Δ)
    { app := fun c x ↦ (β.app c).app Δ (x, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 Δ.unop))
      naturality := fun {c d} f x ↦
        (ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality f) Δ)
          ((x, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 Δ.unop)) :
            Q.obj c × (SSet.stdSimplex.obj Δ.unop).obj Δ)).symm }

/-- Existence of the injective model structure on `Cᵒᵖ ⥤ SSet.{u}` (from `Assembly.lean` /
`exists_injectiveDiagramModelCategory`). -/
theorem exists_injectivePresheafModel (C : Type u) [SmallCategory C] :
    ∃ I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}),
      (letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u}) ∧
      (letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) := by
  let : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
  let : MorphismProperty.IsSmall.{u} SSet.modelCategoryQuillen.I.{u} :=
    KanModelStructure.combinatorial.2.1
  have hI : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  obtain ⟨N, _, _, _, _, hcN, hwN, -, -, -, -⟩ :=
    exists_injectiveDiagramModelCategory Cᵒᵖ SSet.{u} SSet.modelCategoryQuillen.I
      SSet.modelCategoryQuillen.J hI SSet.modelCategoryQuillen.fibrations_eq.symm
  exact ⟨N, hcN, hwN⟩

/-- **HTT Remark 7.2.2.17 (1): `F_n = DK(i D_n(R))` lies in `Shv(N(C))`.**
For any small site `(C, J)`, any abelian sheaf `A : Sheaf J AddCommGrpCat.{u}`, any injective
resolution `R : InjectiveResolution A`, any `n : ℕ`, any injective model structure `I` on
`Cᵒᵖ ⥤ SSet.{u}`, and any `I`-fibrant replacement `j : doldKanResolutionPresheaf J R n ⟶ Ff`
(`BifibrantFor I Ff`, `diagramWeakEquivalences j`), the image
`θ(Ff) ∈ presheaves (nerve C)` belongs to `siteSheafTopos J = sheavesOnSite (nerveTopology J)`. -/
theorem mem_siteSheafTopos_doldKanResolution_fibrantReplacement
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A) (n : ℕ)
    {Ff : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
    (j : doldKanResolutionPresheaf J R n ⟶ Ff)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j) :
    (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (bifibrantVertex I hFf) ∈
      (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌) := by
  let _ := diagramSimplicialEnrichment Cᵒᵖ
  let θ := injectivePresheafComparison C I hIcof hIw
  have : (bifibrantNerve I).Quasicategory := bifibrantNerve_quasicategory C I hIcof hIw
  have hθff : SimplicialMap.IsFullyFaithful θ :=
    ((SimplicialMap.isGeometricEquivalence_iff θ).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences θ
        (injectivePresheafComparison_categoricalEquivalence C I hIcof hIw))).1
  rw [← siteSheaves_eq_sheavesOnSite (nerveTopology J), mem_fullSubcategory_obj_zero]
  change IsSiteSheaf (nerveTopology J) (θ.app (op ⦋0⦌) (bifibrantVertex I hFf))
  rw [isSiteSheaf_iff_isLocal_coveringSubobjectMaps, HypercompletePresentation.isLocal_iff]
  intro t ht
  obtain ⟨c, S, hS, ⟨e⟩⟩ := exists_arrowIso_sieveEdge_injectivePresheafComparison I hIcof hIw J ht
  refine (HypercompletePresentation.isEquivalenceEdge_representedEdge_iff_of_arrowIso e _).1 ?_
  refine (HypercompletePresentation.isEquivalenceEdge_representedEdge_comp_iff hθff _ _).1 ?_
  refine (nerveMappingComparison I hIcof hIw (bifibrantVertex I hFf) (sieveEdge I hIcof hIw S)).2 ?_
  rw [vertexPresheaf_bifibrantVertex]
  have hSieve : ∀ (σ : (bifibrantNerve I) _⦋1⦌), σ = sieveSimplex I hIcof hIw S →
      simplicialGeometricWeakEquivalences
        (eHomWhiskerRight SSet.{u} (simplexPresheafMap I σ) Ff) := by
    rintro _ rfl
    rw [simplexPresheafMap_sieveSimplex]
    -- Now prove `Map(χ_c, Ff) ⟶ Map(χ_S, Ff)` is a weak equivalence via `j` and `isIso_doldKan_sieve_restriction`!
    have hjc := weakEquivalence_mappingPrecomp_doldKanResolution_fibrantReplacement
      J I hIcof hIw R n hFf j hj (yoneda.obj c)
    have hjS := weakEquivalence_mappingPrecomp_doldKanResolution_fibrantReplacement
      J I hIcof hIw R n hFf j hj S.functor
    have hsq : eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf (yoneda.obj c)) j ≫
        eHomWhiskerRight SSet.{u} (sieveSimplicialInclusion S) Ff =
        eHomWhiskerRight SSet.{u} (sieveSimplicialInclusion S) (doldKanResolutionPresheaf J R n) ≫
        eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf S.functor) j := by
      apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro α
      apply NatTrans.ext; funext W; apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro p
      rfl
    have hF_weq : simplicialGeometricWeakEquivalences
        (eHomWhiskerRight SSet.{u} (sieveSimplicialInclusion S) (doldKanResolutionPresheaf J R n)) := by
      let _ := discretePresheafSectionsFunctor_additive (yoneda.obj c)
      let _ := discretePresheafSectionsFunctor_additive S.functor
      have hnat := simplicialPresheafMappingSpaceConstantDoldKanIso_naturality_left
        S.functorInclusion (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
          (truncatedResolutionChain R n))
      have hIsoRes : IsIso (doldKanSSetMap (truncatedResolutionSieveRestriction J S R n)) :=
        isIso_doldKan_sieve_restriction J hS R n
      rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
        (simplicialPresheafMappingSpaceConstantDoldKanIso S.functor _).hom]
      change simplicialGeometricWeakEquivalences
        (simplicialPresheafMappingPrecomp (doldKanResolutionPresheaf J R n)
            (Functor.whiskerRight S.functorInclusion (SimplicialObject.const (Type u))) ≫ _)
      rw [hnat, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
      have : IsIso (doldKanSSetMap (truncatedResolutionSieveRestriction J S R n)) := hIsoRes
      exact MorphismProperty.of_isIso simplicialGeometricWeakEquivalences
        (doldKanSSetMap (truncatedResolutionSieveRestriction J S R n))
    have hComp : simplicialGeometricWeakEquivalences
        (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf (yoneda.obj c)) j ≫
          eHomWhiskerRight SSet.{u} (sieveSimplicialInclusion S) Ff) := by
      rw [hsq]; exact simplicialGeometricWeakEquivalences.comp_mem _ _ hF_weq hjS
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hjc hComp ⊢
    rw [CategoryTheory.Functor.map_comp] at hComp
    exact IsIso.of_isIso_comp_left
      (LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}.map
        (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf (yoneda.obj c)) j))
      (LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}.map
        (eHomWhiskerRight SSet.{u} (sieveSimplicialInclusion S) Ff))
  exact hSieve _ (Equiv.apply_symm_apply SSet.yonedaEquiv (sieveSimplex I hIcof hIw S))

end ClauseOne

end Sections1To3

/-! ### Part A: Strict chain-complex loop pullback `D_n ≅ ker(P(D_{n+1}) ↠ D_{n+1})` -/

section ChainLoopPullback

set_option backward.isDefEq.respectTransparency false

variable {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜]

/-- Alternating sign `(-1)^k` as a `ℤ` scalar. -/
private def loopSign (k : ℕ) : ℤ := if Even k then 1 else -1

private theorem loopSign_succ (k : ℕ) : loopSign (k + 1) = -loopSign k := by
  unfold loopSign
  by_cases h : Even k
  · have h' : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr h
    simp [h, h']
  · have h' : Even (k + 1) := by rw [Nat.even_add_one]; exact h
    simp [h, h']

private theorem loopSign_mul_self (k : ℕ) : loopSign k * loopSign k = 1 := by
  unfold loopSign; split_ifs <;> norm_num

private theorem truncatedResolutionObj_succ_succ {A : 𝒜} (R : InjectiveResolution A) (n k : ℕ) :
    truncatedResolutionObj R n (k + 1) = truncatedResolutionObj R (n + 1) (k + 2) := by
  change (if k + 1 ≤ n then R.cocomplex.X (n - (k + 1)) else 0) =
    (if k + 2 ≤ n + 1 then R.cocomplex.X (n + 1 - (k + 2)) else 0)
  by_cases h : k + 1 ≤ n
  · have h' : k + 2 ≤ n + 1 := by omega
    have hsub : n - (k + 1) = n + 1 - (k + 2) := by omega
    simp only [h, h', ↓reduceIte, hsub]
  · have h' : ¬ k + 2 ≤ n + 1 := by omega
    simp only [h, h', ↓reduceIte]

/-- Canonical chain map `truncatedResolutionChain R n ⟶ pathComplex (truncatedResolutionChain R (n + 1))`
identifying `D_n(R)` with the strict kernel of `pathComplexProj (D_{n+1}(R))`. -/
def truncatedResolutionLoopIncl {A : 𝒜} (R : InjectiveResolution A) (n : ℕ) :
    truncatedResolutionChain R n ⟶ pathComplex (truncatedResolutionChain R (n + 1)) :=
  ChainComplex.ofHom
    (fun k ↦ match k with
      | 0 =>
        R.cocomplex.iCycles n ≫
          eqToHom (by
            change R.cocomplex.X n = (if 1 ≤ n + 1 then R.cocomplex.X (n + 1 - 1) else 0)
            simp)
      | k + 1 =>
        loopSign (k + 1) • (eqToHom (truncatedResolutionObj_succ_succ R n k) ≫ biprod.inr))
    (fun k ↦ by
      have hd1 : (truncatedResolutionChain R n).d (k + 1) k = truncatedResolutionD R n k :=
        truncatedResolutionChain_d R n k
      have hd2 : (pathComplex (truncatedResolutionChain R (n + 1))).d (k + 1) k =
          pathComplexD (truncatedResolutionChain R (n + 1)) k := by
        dsimp only [pathComplex]; exact ChainComplex.of_d _ _ _
      rw [hd1, hd2]
      cases k with
      | zero =>
        change (loopSign 1 • (eqToHom (truncatedResolutionObj_succ_succ R n 0) ≫ biprod.inr)) ≫
            pathComplexD (truncatedResolutionChain R (n + 1)) 0 =
          truncatedResolutionD R n 0 ≫ R.cocomplex.iCycles n ≫ eqToHom _
        rw [Preadditive.zsmul_comp, Category.assoc, pathComplexD, biprod.inr_desc,
          Preadditive.comp_neg, show loopSign 1 = -1 from rfl, neg_one_zsmul, neg_neg]
        have hdT : (truncatedResolutionChain R (n + 1)).d 2 1 =
            truncatedResolutionD R (n + 1) 1 := truncatedResolutionChain_d R (n + 1) 1
        rw [hdT]
        dsimp only [truncatedResolutionD]
        by_cases hn : 1 ≤ n
        · have hn2 : 2 ≤ n + 1 := by omega
          have hn1 : 1 ≤ n + 1 := by omega
          simp only [hn, hn2, ↓reduceDIte, Category.assoc]
          have hsub1 : n - 1 = n + 1 - 2 := by omega
          have hsub1 : n - 1 = n + 1 - (0 + 2) := by omega
          have hsub2 : n = n + 1 - (0 + 1) := by omega
          have hcyc : R.cocomplex.toCycles (n - 1) n ≫ R.cocomplex.iCycles n =
              R.cocomplex.d (n - 1) n := HomologicalComplex.toCycles_i _ _ _
          rw [reassoc_of% hcyc]
          have htrans : ∀ {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
              {X Y : 𝒜} (hX : X = R.cocomplex.X a) (hY : R.cocomplex.X b = Y),
              eqToHom hX ≫ R.cocomplex.d a b ≫ eqToHom hY =
                eqToHom (hX.trans (by rw [ha])) ≫ R.cocomplex.d a' b' ≫
                  eqToHom ((by rw [hb] : R.cocomplex.X b' = R.cocomplex.X b).trans hY) := by
            rintro _ _ _ _ rfl rfl _ _ rfl rfl; simp
          have h := htrans hsub1 hsub2
            (X := if 1 ≤ n then R.cocomplex.X (n - 1) else 0)
            (Y := if 0 + 1 ≤ n + 1 then R.cocomplex.X (n + 1 - (0 + 1)) else 0)
            (by simp only [hn, ↓reduceIte])
            (by simp only [hn1, ↓reduceIte, ← hsub2])
          rw [eqToHom_trans_assoc]
          exact h.symm
        · have hn2 : ¬ 2 ≤ n + 1 := by omega
          simp only [hn, hn2, ↓reduceDIte, zero_comp, comp_zero]
      | succ k =>
        change (loopSign (k + 2) • (eqToHom (truncatedResolutionObj_succ_succ R n (k + 1)) ≫ biprod.inr)) ≫
            pathComplexD (truncatedResolutionChain R (n + 1)) (k + 1) =
          truncatedResolutionD R n (k + 1) ≫
            (loopSign (k + 1) • (eqToHom (truncatedResolutionObj_succ_succ R n k) ≫ biprod.inr))
        rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc, pathComplexD,
          biprod.inr_desc, Preadditive.comp_neg, smul_neg, loopSign_succ (k + 1), neg_zsmul, neg_neg]
        congr 1
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        have hdT : (truncatedResolutionChain R (n + 1)).d (k + 3) (k + 2) =
            truncatedResolutionD R (n + 1) (k + 2) := truncatedResolutionChain_d R (n + 1) (k + 2)
        rw [hdT]
        dsimp only [truncatedResolutionD]
        by_cases hle : k + 2 ≤ n
        · have hle' : k + 3 ≤ n + 1 := by omega
          have hk1 : k + 1 ≤ n := by omega
          have hk2 : k + 2 ≤ n + 1 := by omega
          simp only [hle, hle', ↓reduceDIte, Category.assoc]
          have hsub1 : n - (k + 2) = n + 1 - (k + 1 + 2) := by omega
          have hsub2 : n - (k + 1) = n + 1 - (k + 1 + 1) := by omega
          have htrans : ∀ {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
              {X Y : 𝒜} (hX : X = R.cocomplex.X a) (hY : R.cocomplex.X b = Y),
              eqToHom hX ≫ R.cocomplex.d a b ≫ eqToHom hY =
                eqToHom (hX.trans (by rw [ha])) ≫ R.cocomplex.d a' b' ≫
                  eqToHom ((by rw [hb] : R.cocomplex.X b' = R.cocomplex.X b).trans hY) := by
            rintro _ _ _ _ rfl rfl _ _ rfl rfl; simp
          have h := htrans hsub1 hsub2
            (X := if k + 2 ≤ n then R.cocomplex.X (n - (k + 2)) else 0)
            (Y := if k + 1 + 1 ≤ n + 1 then R.cocomplex.X (n + 1 - (k + 1 + 1)) else 0)
            (by simp only [hle, ↓reduceIte])
            (by simp only [hk2, ↓reduceIte, ← hsub2])
          rw [eqToHom_trans_assoc, eqToHom_trans]
          exact h.symm
        · have hle' : ¬ k + 3 ≤ n + 1 := by omega
          simp only [hle, hle', ↓reduceDIte, zero_comp, comp_zero])

/-- **Strict chain-complex loop pullback.** For every `R : InjectiveResolution A` and every `n : ℕ`,
`D_n(R)` is the strict pullback of `pathComplexProj (D_{n+1}(R)) : P(D_{n+1}(R)) ⟶ D_{n+1}(R)`
along `0 : 0 ⟶ D_{n+1}(R)`. -/
theorem isPullback_truncatedResolutionChain_pathComplex {A : 𝒜}
    (R : InjectiveResolution A) (n : ℕ) :
    IsPullback (truncatedResolutionLoopIncl R n)
      (0 : truncatedResolutionChain R n ⟶ 0)
      (pathComplexProj (truncatedResolutionChain R (n + 1)))
      (0 : (0 : ChainComplex 𝒜 ℕ) ⟶ truncatedResolutionChain R (n + 1)) := by
  let T := truncatedResolutionChain R (n + 1)
  have hX1 : R.cocomplex.X n = T.X 1 := by
    change R.cocomplex.X n = (if 1 ≤ n + 1 then R.cocomplex.X (n + 1 - 1) else 0)
    simp
  have hw : truncatedResolutionLoopIncl R n ≫ pathComplexProj T =
      (0 : truncatedResolutionChain R n ⟶ 0) ≫ (0 : (0 : ChainComplex 𝒜 ℕ) ⟶ T) := by
    apply HomologicalComplex.hom_ext; intro k
    simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f_apply, zero_comp]
    cases k with
    | zero =>
      change (R.cocomplex.iCycles n ≫ eqToHom hX1) ≫ T.d 1 0 = 0
      have hd : T.d 1 0 = truncatedResolutionD R (n + 1) 0 := truncatedResolutionChain_d R (n + 1) 0
      rw [hd]; dsimp only [truncatedResolutionD]
      have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      simp only [h1, ↓reduceDIte]
      rw [← cancel_mono (R.cocomplex.iCycles (n + 1)), zero_comp, Category.assoc, Category.assoc,
        Category.assoc, HomologicalComplex.toCycles_i]
      have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
      have hcomp : R.cocomplex.iCycles n ≫ eqToHom (by rw [hsub]) ≫
          R.cocomplex.d (n + 1 - 1) (n + 1) = 0 := by
        have h : ∀ {m : ℕ} (hm : m = n),
            R.cocomplex.iCycles n ≫ eqToHom (by rw [hm]) ≫ R.cocomplex.d m (n + 1) = 0 := by
          rintro _ rfl; simp
        exact h hsub
      simpa only [Category.assoc, eqToHom_trans_assoc] using hcomp
    | succ k =>
      change (loopSign (k + 1) • (eqToHom (truncatedResolutionObj_succ_succ R n k) ≫
          (biprod.inr : (truncatedResolutionChain R (n + 1)).X (k + 2) ⟶
            (truncatedResolutionChain R (n + 1)).X (k + 1) ⊞
              (truncatedResolutionChain R (n + 1)).X (k + 2)))) ≫
          (biprod.fst : (truncatedResolutionChain R (n + 1)).X (k + 1) ⊞
            (truncatedResolutionChain R (n + 1)).X (k + 2) ⟶
            (truncatedResolutionChain R (n + 1)).X (k + 1)) = 0
      rw [Preadditive.zsmul_comp, Category.assoc]
      have h0 : (biprod.inr : (truncatedResolutionChain R (n + 1)).X (k + 2) ⟶
            (truncatedResolutionChain R (n + 1)).X (k + 1) ⊞
              (truncatedResolutionChain R (n + 1)).X (k + 2)) ≫
          biprod.fst = 0 := biprod.inr_fst
      rw [h0, comp_zero, smul_zero]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s ↦
      have hs0_d : s.fst.f 0 ≫ eqToHom hX1.symm ≫ R.cocomplex.d n (n + 1) = 0 := by
        have hc0 : s.fst.f 0 ≫ (pathComplexProj T).f 0 = 0 := by
          have hc := congrArg (fun φ : s.pt ⟶ T ↦ φ.f 0) s.condition
          simpa [HomologicalComplex.comp_f] using hc
        change s.fst.f 0 ≫ T.d 1 0 = 0 at hc0
        have hd : T.d 1 0 = truncatedResolutionD R (n + 1) 0 := truncatedResolutionChain_d R (n + 1) 0
        rw [hd] at hc0; dsimp only [truncatedResolutionD] at hc0
        have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
        simp only [h1, ↓reduceDIte] at hc0
        have hc0' := congrArg (· ≫ R.cocomplex.iCycles (n + 1)) hc0
        simp only [zero_comp, Category.assoc, HomologicalComplex.toCycles_i] at hc0'
        have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
        have hfix : ∀ {m : ℕ} (hm : m = n) (e : T.X 1 = R.cocomplex.X m),
            s.fst.f 0 ≫ eqToHom e ≫ R.cocomplex.d m (n + 1) = 0 →
            s.fst.f 0 ≫ eqToHom (e.trans (by rw [hm])) ≫ R.cocomplex.d n (n + 1) = 0 := by
          rintro _ rfl e h; exact h
        exact hfix hsub _ hc0'
      have hs_fst : ∀ k : ℕ, s.fst.f (k + 1) ≫ (biprod.fst : T.X (k + 1) ⊞ T.X (k + 2) ⟶ T.X (k + 1)) = 0 :=
        fun k ↦ by
          have hc := congrArg (fun φ : s.pt ⟶ T ↦ φ.f (k + 1)) s.condition
          simpa [HomologicalComplex.comp_f, pathComplexProj] using hc
      let lift0 : s.pt.X 0 ⟶ R.cocomplex.cycles n :=
        R.cocomplex.liftCycles (s.fst.f 0 ≫ eqToHom hX1.symm) (n + 1) (by simp)
          (by rw [Category.assoc]; exact hs0_d)
      { f := fun k ↦ match k with
          | 0 => lift0
          | k + 1 =>
            loopSign (k + 1) • (s.fst.f (k + 1) ≫
              (biprod.snd : T.X (k + 1) ⊞ T.X (k + 2) ⟶ T.X (k + 2)) ≫
              eqToHom (truncatedResolutionObj_succ_succ R n k).symm)
        comm' := fun k₁ k₂ hrel ↦ by
          have hk : k₂ + 1 = k₁ := hrel; subst hk
          have hs_eq : ∀ m : ℕ, s.fst.f (m + 1) =
              (s.fst.f (m + 1) ≫ (biprod.snd : T.X (m + 1) ⊞ T.X (m + 2) ⟶ T.X (m + 2))) ≫
                biprod.inr :=
            fun m ↦ by
              apply biprod.hom_ext
              · rw [hs_fst m, Category.assoc, biprod.inr_fst, comp_zero]
              · rw [Category.assoc, biprod.inr_snd, Category.comp_id]
          cases k₂ with
          | zero =>
            change (loopSign 1 • (s.fst.f 1 ≫
                (biprod.snd : T.X 1 ⊞ T.X 2 ⟶ T.X 2) ≫
                eqToHom (truncatedResolutionObj_succ_succ R n 0).symm)) ≫
                (truncatedResolutionChain R n).d 1 0 = s.pt.d 1 0 ≫ lift0
            apply (cancel_mono (R.cocomplex.iCycles n ≫ eqToHom hX1)).1
            have hfac0 : lift0 ≫ R.cocomplex.iCycles n = s.fst.f 0 ≫ eqToHom hX1.symm :=
              R.cocomplex.liftCycles_i _ _ _ _
            have hcomm0 := (truncatedResolutionLoopIncl R n).comm 1 0
            have hL0 : ((loopSign 1 • (s.fst.f 1 ≫
                  (biprod.snd : T.X 1 ⊞ T.X 2 ⟶ T.X 2) ≫
                  eqToHom (truncatedResolutionObj_succ_succ R n 0).symm)) ≫
                (truncatedResolutionChain R n).d 1 0) ≫ (R.cocomplex.iCycles n ≫ eqToHom hX1) =
                s.fst.f 1 ≫ (pathComplex T).d 1 0 := by
              calc _
                  = (loopSign 1 • (s.fst.f 1 ≫
                      (biprod.snd : T.X 1 ⊞ T.X 2 ⟶ T.X 2) ≫
                      eqToHom (truncatedResolutionObj_succ_succ R n 0).symm)) ≫
                    ((truncatedResolutionLoopIncl R n).f 1 ≫ (pathComplex T).d 1 0) := by
                      rw [Category.assoc]; exact congrArg (_ ≫ ·) hcomm0.symm
                _ = ((loopSign 1 • (s.fst.f 1 ≫
                      (biprod.snd : T.X 1 ⊞ T.X 2 ⟶ T.X 2) ≫
                      eqToHom (truncatedResolutionObj_succ_succ R n 0).symm)) ≫
                    (loopSign 1 • (eqToHom (truncatedResolutionObj_succ_succ R n 0) ≫
                      (biprod.inr : T.X 2 ⟶ T.X 1 ⊞ T.X 2)))) ≫
                    (pathComplex T).d 1 0 := (Category.assoc _ _ _).symm
                _ = s.fst.f 1 ≫ (pathComplex T).d 1 0 := by
                    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
                      loopSign_mul_self, one_zsmul]
                    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
                    rw [← Category.assoc (s.fst.f 1), ← Category.assoc (s.fst.f 1 ≫ biprod.snd), ← hs_eq 0]
            have hR0 : (s.pt.d 1 0 ≫ lift0) ≫ (R.cocomplex.iCycles n ≫ eqToHom hX1) =
                s.pt.d 1 0 ≫ s.fst.f 0 := by
              rw [Category.assoc, reassoc_of% hfac0, eqToHom_trans, eqToHom_refl, Category.comp_id]
            exact hL0.trans ((s.fst.comm 1 0).trans hR0.symm)
          | succ k =>
            change (loopSign (k + 2) • (s.fst.f (k + 2) ≫
                (biprod.snd : T.X (k + 2) ⊞ T.X (k + 3) ⟶ T.X (k + 3)) ≫
                eqToHom (truncatedResolutionObj_succ_succ R n (k + 1)).symm)) ≫
                (truncatedResolutionChain R n).d (k + 2) (k + 1) =
              s.pt.d (k + 2) (k + 1) ≫ (loopSign (k + 1) • (s.fst.f (k + 1) ≫
                (biprod.snd : T.X (k + 1) ⊞ T.X (k + 2) ⟶ T.X (k + 2)) ≫
                eqToHom (truncatedResolutionObj_succ_succ R n k).symm))
            have hmono_inr : Mono (loopSign (k + 1) •
                (eqToHom (truncatedResolutionObj_succ_succ R n k) ≫
                  (biprod.inr : T.X (k + 2) ⟶ T.X (k + 1) ⊞ T.X (k + 2)))) := by
              have hinv : (loopSign (k + 1) •
                  (eqToHom (truncatedResolutionObj_succ_succ R n k) ≫
                    (biprod.inr : T.X (k + 2) ⟶ T.X (k + 1) ⊞ T.X (k + 2)))) ≫
                  (loopSign (k + 1) • ((biprod.snd : T.X (k + 1) ⊞ T.X (k + 2) ⟶ T.X (k + 2)) ≫
                    eqToHom (truncatedResolutionObj_succ_succ R n k).symm)) = 𝟙 _ := by
                rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, loopSign_mul_self,
                  one_zsmul, Category.assoc]
                have h1 : (biprod.inr : T.X (k + 2) ⟶ T.X (k + 1) ⊞ T.X (k + 2)) ≫
                    (biprod.snd : T.X (k + 1) ⊞ T.X (k + 2) ⟶ T.X (k + 2)) = 𝟙 _ := biprod.inr_snd
                rw [← Category.assoc (biprod.inr : T.X (k + 2) ⟶ T.X (k + 1) ⊞ T.X (k + 2)),
                  h1, Category.id_comp, eqToHom_trans, eqToHom_refl]
              exact (SplitMono.mk _ hinv).mono
            apply (cancel_mono (loopSign (k + 1) •
                (eqToHom (truncatedResolutionObj_succ_succ R n k) ≫
                  (biprod.inr : T.X (k + 2) ⟶ T.X (k + 1) ⊞ T.X (k + 2))))).1
            have hcommk := (truncatedResolutionLoopIncl R n).comm (k + 2) (k + 1)
            have hL : (loopSign (k + 2) • (s.fst.f (k + 2) ≫
                  (biprod.snd : T.X (k + 2) ⊞ T.X (k + 3) ⟶ T.X (k + 3)) ≫
                  eqToHom (truncatedResolutionObj_succ_succ R n (k + 1)).symm)) ≫
                (truncatedResolutionChain R n).d (k + 2) (k + 1) ≫
                (loopSign (k + 1) • (eqToHom (truncatedResolutionObj_succ_succ R n k) ≫
                  (biprod.inr : T.X (k + 2) ⟶ T.X (k + 1) ⊞ T.X (k + 2)))) =
                s.fst.f (k + 2) ≫ (pathComplex T).d (k + 2) (k + 1) := by
              calc _
                  = (loopSign (k + 2) • (s.fst.f (k + 2) ≫
                      (biprod.snd : T.X (k + 2) ⊞ T.X (k + 3) ⟶ T.X (k + 3)) ≫
                      eqToHom (truncatedResolutionObj_succ_succ R n (k + 1)).symm)) ≫
                    ((truncatedResolutionLoopIncl R n).f (k + 2) ≫ (pathComplex T).d (k + 2) (k + 1)) :=
                      congrArg (_ ≫ ·) hcommk.symm
                _ = ((loopSign (k + 2) • (s.fst.f (k + 2) ≫
                      (biprod.snd : T.X (k + 2) ⊞ T.X (k + 3) ⟶ T.X (k + 3)) ≫
                      eqToHom (truncatedResolutionObj_succ_succ R n (k + 1)).symm)) ≫
                    (loopSign (k + 2) • (eqToHom (truncatedResolutionObj_succ_succ R n (k + 1)) ≫
                      (biprod.inr : T.X (k + 3) ⟶ T.X (k + 2) ⊞ T.X (k + 3))))) ≫
                    (pathComplex T).d (k + 2) (k + 1) := (Category.assoc _ _ _).symm
                _ = s.fst.f (k + 2) ≫ (pathComplex T).d (k + 2) (k + 1) := by
                    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
                      loopSign_mul_self, one_zsmul]
                    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
                    rw [← Category.assoc (s.fst.f (k + 2)),
                      ← Category.assoc (s.fst.f (k + 2) ≫ biprod.snd), ← hs_eq (k + 1)]
            have hR : (s.pt.d (k + 2) (k + 1) ≫
                (loopSign (k + 1) • (s.fst.f (k + 1) ≫
                  (biprod.snd : T.X (k + 1) ⊞ T.X (k + 2) ⟶ T.X (k + 2)) ≫
                  eqToHom (truncatedResolutionObj_succ_succ R n k).symm))) ≫
                (loopSign (k + 1) • (eqToHom (truncatedResolutionObj_succ_succ R n k) ≫
                  (biprod.inr : T.X (k + 2) ⟶ T.X (k + 1) ⊞ T.X (k + 2)))) =
                s.pt.d (k + 2) (k + 1) ≫ s.fst.f (k + 1) := by
              rw [Preadditive.comp_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_smul,
                loopSign_mul_self, one_zsmul]
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
              rw [← Category.assoc (s.fst.f (k + 1)), ← hs_eq k]
            rw [Category.assoc]
            exact hL.trans ((s.fst.comm (k + 2) (k + 1)).trans hR.symm) })
    (fun s ↦ by
      apply HomologicalComplex.hom_ext; intro k
      simp only [HomologicalComplex.comp_f]
      cases k with
      | zero =>
        change R.cocomplex.liftCycles _ _ _ _ ≫ R.cocomplex.iCycles n ≫ eqToHom hX1 = s.fst.f 0
        rw [← Category.assoc, R.cocomplex.liftCycles_i, Category.assoc, eqToHom_trans,
          eqToHom_refl, Category.comp_id]
      | succ k =>
        change (loopSign (k + 1) • (s.fst.f (k + 1) ≫ biprod.snd ≫ eqToHom _)) ≫
            (loopSign (k + 1) • (eqToHom _ ≫ biprod.inr)) = s.fst.f (k + 1)
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, loopSign_mul_self,
          one_zsmul, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        have hs_fst : s.fst.f (k + 1) ≫ (biprod.fst : T.X (k + 1) ⊞ T.X (k + 2) ⟶ T.X (k + 1)) = 0 := by
          have hc := congrArg (fun φ : s.pt ⟶ T ↦ φ.f (k + 1)) s.condition
          simpa [HomologicalComplex.comp_f, pathComplexProj] using hc
        apply biprod.hom_ext
        · rw [Category.assoc, Category.assoc, biprod.inr_fst, comp_zero, comp_zero, hs_fst]
        · rw [Category.assoc, Category.assoc, biprod.inr_snd, Category.comp_id] )
    (fun s ↦ (Limits.isZero_zero _).eq_of_tgt _ _)
    (fun s m hm1 _ ↦ by
      apply HomologicalComplex.hom_ext; intro k
      have hmk := congrArg (fun φ : s.pt ⟶ pathComplex T ↦ φ.f k) hm1
      simp only [HomologicalComplex.comp_f] at hmk
      cases k with
      | zero =>
        apply (cancel_mono (R.cocomplex.iCycles n ≫ eqToHom hX1)).1
        have hlift0 : R.cocomplex.liftCycles (s.fst.f 0 ≫ eqToHom hX1.symm) (n + 1) (by simp)
            (by
              have hc := congrArg (fun φ : s.pt ⟶ T ↦ φ.f 0) s.condition
              simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, comp_zero] at hc
              change s.fst.f 0 ≫ T.d 1 0 = 0 at hc
              have hd : T.d 1 0 = truncatedResolutionD R (n + 1) 0 := truncatedResolutionChain_d R (n + 1) 0
              have hd' : eqToHom hX1 ≫ T.d 1 0 = R.cocomplex.toCycles n (n + 1) := by
                rw [hd]; dsimp only [truncatedResolutionD]
                have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
                simp only [h1, ↓reduceDIte]
                have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
                have hfix : ∀ {m' : ℕ} (hm : m' = n) (e : R.cocomplex.X n = R.cocomplex.X m'),
                    eqToHom e ≫ R.cocomplex.toCycles m' (n + 1) = R.cocomplex.toCycles n (n + 1) := by
                  rintro _ rfl _; simp
                rw [eqToHom_trans_assoc]
                exact hfix hsub _
              rw [← R.cocomplex.toCycles_i n (n + 1), ← hd']
              simp only [Category.assoc, eqToHom_refl, Category.id_comp]
              rw [← Category.assoc, hc, zero_comp]) ≫
            R.cocomplex.iCycles n = s.fst.f 0 ≫ eqToHom hX1.symm :=
          R.cocomplex.liftCycles_i _ _ _ _
        change m.f 0 ≫ (truncatedResolutionLoopIncl R n).f 0 =
          _ ≫ R.cocomplex.iCycles n ≫ eqToHom hX1
        rw [hmk, ← Category.assoc, hlift0, Category.assoc, eqToHom_trans,
          eqToHom_refl, Category.comp_id]
      | succ k =>
        change m.f (k + 1) = loopSign (k + 1) • (s.fst.f (k + 1) ≫ biprod.snd ≫ eqToHom _)
        rw [← hmk]
        change m.f (k + 1) = loopSign (k + 1) •
          ((m.f (k + 1) ≫ (loopSign (k + 1) • (eqToHom _ ≫ biprod.inr))) ≫ biprod.snd ≫ eqToHom _)
        rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_smul, loopSign_mul_self,
          one_zsmul, Category.assoc, Category.assoc, biprod.inr_snd_assoc, eqToHom_trans,
          eqToHom_refl, Category.comp_id]))

end ChainLoopPullback

/-! ### Part B: Terminal object of `siteSheafTopos J` and strict bifibrant pullback squares -/

section TerminalAndStrictPullbacks

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C]

attribute [local instance] kanQuillenModelCategory

/-- The terminal simplicial presheaf `(Functor.const Cᵒᵖ).obj Δ[0]`. -/
abbrev terminalSimplicialPresheaf (C : Type u) [SmallCategory C] : Cᵒᵖ ⥤ SSet.{u} :=
  (Functor.const Cᵒᵖ).obj (Δ[0] : SSet.{u})

/-- `terminalSimplicialPresheaf C` is terminal in `Cᵒᵖ ⥤ SSet.{u}`. -/
def isTerminal_terminalSimplicialPresheaf : IsTerminal (terminalSimplicialPresheaf C) :=
  IsTerminal.ofUniqueHom
    (fun F ↦
      { app := fun c ↦ stdSimplex.isTerminalObj₀.from (F.obj c)
        naturality := fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _ })
    (fun _ _ ↦ by
      apply NatTrans.ext; funext c; exact stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Every presheaf in `Cᵒᵖ ⥤ SSet.{u}` is `I`-cofibrant for an injective model structure `I`. -/
theorem isCofibrant_injective (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (F : Cᵒᵖ ⥤ SSet.{u}) :
    letI := I; IsCofibrant F := by
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := I
  rw [isCofibrant_iff, cofibration_iff, hIcof]
  intro c
  change Mono ((initial.to F).app c)
  have hInit : IsInitial ((⊥_ (Cᵒᵖ ⥤ SSet.{u})).obj c) :=
    initialIsInitial.isInitialObj ((evaluation Cᵒᵖ SSet.{u}).obj c) _
  have hEmpty : ∀ Δ, IsEmpty (((⊥_ (Cᵒᵖ ⥤ SSet.{u})).obj c).obj Δ) := fun Δ ↦ by
    have hE : IsInitial ((((⊥_ (Cᵒᵖ ⥤ SSet.{u})).obj c)).obj Δ) :=
      hInit.isInitialObj ((evaluation SimplexCategoryᵒᵖ (Type u)).obj Δ) _
    exact ⟨fun x ↦ (hE.to PEmpty.{u + 1} x).elim⟩
  have : ∀ Δ, Mono (((initial.to F).app c).app Δ) := fun Δ ↦ by
    rw [mono_iff_injective]; intro x; exact (hEmpty Δ).elim x
  exact NatTrans.mono_of_mono_app _

/-- `terminalSimplicialPresheaf C` is automatically `I`-bifibrant. -/
theorem bifibrantFor_terminalSimplicialPresheaf (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u}) :
    BifibrantFor I (terminalSimplicialPresheaf C) := by
  refine ⟨isCofibrant_injective I hIcof _, ?_⟩
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := I
  rw [isFibrant_iff, fibration_iff]
  have : IsIso (terminal.from (terminalSimplicialPresheaf C)) := by
    have heq : terminal.from (terminalSimplicialPresheaf C) =
        (isTerminal_terminalSimplicialPresheaf.uniqueUpToIso terminalIsTerminal).hom :=
      terminalIsTerminal.hom_ext _ _
    rw [heq]; infer_instance
  exact MorphismProperty.of_isIso _ _

/-- `θ(terminalSimplicialPresheaf C)` lies in `sheavesOnSite (nerveTopology J)`. -/
theorem mem_sheavesOnSite_terminalSimplicialPresheaf (J : GrothendieckTopology C)
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) :
    (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
        (strictBifibrantVertex I (terminalSimplicialPresheaf C)
          (bifibrantFor_terminalSimplicialPresheaf I hIcof)) ∈
      (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌) := by
  let _ := diagramSimplicialEnrichment Cᵒᵖ
  let θ := injectivePresheafComparison C I hIcof hIw
  have : (bifibrantNerve I).Quasicategory := bifibrantNerve_quasicategory C I hIcof hIw
  have hθff : SimplicialMap.IsFullyFaithful θ :=
    ((SimplicialMap.isGeometricEquivalence_iff θ).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences θ
        (injectivePresheafComparison_categoricalEquivalence C I hIcof hIw))).1
  rw [← siteSheaves_eq_sheavesOnSite (nerveTopology J), mem_fullSubcategory_obj_zero]
  change IsSiteSheaf (nerveTopology J) (θ.app (op ⦋0⦌) (bifibrantVertex I _))
  rw [isSiteSheaf_iff_isLocal_coveringSubobjectMaps, HypercompletePresentation.isLocal_iff]
  intro t ht
  obtain ⟨c, S, _, ⟨e⟩⟩ := exists_arrowIso_sieveEdge_injectivePresheafComparison I hIcof hIw J ht
  refine (HypercompletePresentation.isEquivalenceEdge_representedEdge_iff_of_arrowIso e _).1 ?_
  refine (HypercompletePresentation.isEquivalenceEdge_representedEdge_comp_iff hθff _ _).1 ?_
  refine (nerveMappingComparison I hIcof hIw (bifibrantVertex I _) (sieveEdge I hIcof hIw S)).2 ?_
  rw [vertexPresheaf_bifibrantVertex]
  have hSieve : ∀ (σ : (bifibrantNerve I) _⦋1⦌), σ = sieveSimplex I hIcof hIw S →
      simplicialGeometricWeakEquivalences
        (eHomWhiskerRight SSet.{u} (simplexPresheafMap I σ) (terminalSimplicialPresheaf C)) := by
    rintro _ rfl
    rw [simplexPresheafMap_sieveSimplex]
    have hT (X : Cᵒᵖ ⥤ SSet.{u}) : IsTerminal (X ⟶[SSet.{u}] terminalSimplicialPresheaf C) := by
      let T := diagramSimplicialTensorCotensor Cᵒᵖ
      have : ((eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op X)).IsRightAdjoint :=
        (T.tensorHom.adj X).isRightAdjoint
      exact isTerminal_terminalSimplicialPresheaf.isTerminalObj
        ((eHomFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).obj (op X)) _
    have : IsIso (eHomWhiskerRight SSet.{u} (sieveSimplicialInclusion S) (terminalSimplicialPresheaf C)) := by
      have heq : eHomWhiskerRight SSet.{u} (sieveSimplicialInclusion S) (terminalSimplicialPresheaf C) =
          ((hT _).uniqueUpToIso (hT _)).hom := (hT _).hom_ext _ _
      rw [heq]; infer_instance
    exact MorphismProperty.of_isIso _ _
  exact hSieve _ (Equiv.apply_symm_apply SSet.yonedaEquiv (sieveSimplex I hIcof hIw S))

/-- The canonical terminal vertex `1_X` of `sheavesOnSite (nerveTopology J)` represented by
`terminalSimplicialPresheaf C`. -/
def siteTerminalVertex (J : GrothendieckTopology C)
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) :
    (sheavesOnSite (nerveTopology J) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
    (strictBifibrantVertex I (terminalSimplicialPresheaf C)
      (bifibrantFor_terminalSimplicialPresheaf I hIcof)),
    mem_sheavesOnSite_terminalSimplicialPresheaf J I hIcof hIw⟩

/-- `siteTerminalVertex J I hIcof hIw` is a final object of `sheavesOnSite (nerveTopology J)`. -/
theorem isFinal_siteTerminalVertex (J : GrothendieckTopology C)
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) :
    IsFinal (sheavesOnSite (nerveTopology J) : SSet.{u + 1})
      (siteTerminalVertex J I hIcof hIw) := by
  have : (sheavesOnSite (nerveTopology J) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hAmb : IsFinal (presheaves (nerve C)) (siteTerminalVertex J I hIcof hIw).val := by
    rw [← isTruncatedObject_neg_two_iff_isFinal]
    let g := (functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C).op) spaces.{u}).symm
      (siteTerminalVertex J I hIcof hIw).val
    have hg : functionSpaceVertexEquiv _ _ g = (siteTerminalVertex J I hIcof hIw).val :=
      Equiv.apply_symm_apply _ _
    rw [← hg]
    refine isTruncatedObject_functionSpaceVertexEquiv g fun v ↦ ?_
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : (nerve C) _⦋0⦌,
        v = ULift.up (SSet.opObjEquiv.symm c₀) :=
      ⟨SSet.opObjEquiv v.down, by cases v; simp⟩
    subst hc₀
    have hc₀_eq : c₀ = nerveObj (c₀.obj 0) := ComposableArrows.ext₀ rfl
    rw [hc₀_eq]
    let c : C := c₀.obj 0
    have hVal : (presheaves.kanValue (siteTerminalVertex J I hIcof hIw).val (nerveObj c)).obj =
        (terminalSimplicialPresheaf C).obj (op c) :=
      kanValue_injectivePresheafComparison_obj I hIcof hIw _ c
    have hEqV : g.app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm (nerveObj c))) =
        spaces.ofKan (presheaves.kanValue (siteTerminalVertex J I hIcof hIw).val (nerveObj c)) :=
      (spaces.ofKan_vertexEquiv _).symm
    rw [hEqV]
    have hTerm : IsTerminal ((terminalSimplicialPresheaf C).obj (op c)) :=
      isTerminal_terminalSimplicialPresheaf.isTerminalObj ((evaluation Cᵒᵖ SSet.{u}).obj (op c)) _
    have hIso : (presheaves.kanValue (siteTerminalVertex J I hIcof hIw).val (nerveObj c)).obj ≅
        (onePointSpace.{u}).obj :=
      eqToIso hVal ≪≫ hTerm.uniqueUpToIso (Functor.isTerminalConst _ Types.isTerminalPUnit)
    let hIsoKan : presheaves.kanValue (siteTerminalVertex J I hIcof hIw).val (nerveObj c) ⟶
        onePointSpace.{u} := ObjectProperty.homMk hIso.hom
    have : IsIso (SSet.HomotopyCategory.homMk (spacesEdgeOfHom hIsoKan)) :=
      (isIso_homMk_spacesEdgeOfHom_iff hIsoKan).2
        (simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map hIso.hom
          inferInstance)
    exact (isTruncatedObject_iff_of_iso
      (asIso (SSet.HomotopyCategory.homMk (spacesEdgeOfHom hIsoKan))) (-2)).2
      ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_onePointSpace)
  rw [← isTruncatedObject_neg_two_iff_isFinal] at hAmb ⊢
  exact IsTruncatedObject.of_fullSubcategory hAmb

/-- Helper functor `ULift (Fin 2) ⥤ SquarePoset` picking out a single morphism `hab : a ⟶ b`. -/
private def squareEdgeInclusion {a b : SquarePoset.{u}} (hab : a ⟶ b) :
    ULift.{u} (Fin 2) ⥤ SquarePoset.{u} where
  obj k := match k.down with
    | 0 => a
    | 1 => b
  map {x y} h :=
    match x, y, leOfHom h with
    | ⟨0⟩, ⟨0⟩, _ => 𝟙 a
    | ⟨0⟩, ⟨1⟩, _ => hab
    | ⟨1⟩, ⟨1⟩, _ => 𝟙 b
    | ⟨1⟩, ⟨0⟩, hle => False.elim (absurd hle (by decide))
  map_id := fun ⟨x⟩ ↦ by fin_cases x <;> rfl
  map_comp := fun {x y z} h₁ h₂ ↦ by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    have h1 : x ≤ y := ULift.up_le.1 (leOfHom h₁)
    have h2 : y ≤ z := ULift.up_le.1 (leOfHom h₂)
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      first | (exfalso; exact absurd h1 (by decide))
            | (exfalso; exact absurd h2 (by decide))
            | simp

private theorem squareEdgeInclusion_comp_lift {a b : SquarePoset.{u}} (hab : a ⟶ b)
    (q : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1])
    (h0 : q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = squareShapeVertex a.down.1 a.down.2)
    (h1 : q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = squareShapeVertex b.down.1 b.down.2) :
    q ≫ squareIsoNerve.hom ≫ squareNerveLift =
      uliftFin2NerveLift ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (squareEdgeInclusion hab)) := by
  ext ⟨⟨n⟩⟩ σ
  apply ULift.ext
  refine ComposableArrows.ext (fun k ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  have hnat := ConcreteCategory.congr_hom (q.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op) σ
  set v := (Δ[1] : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op σ
  have hv_eq : stdSimplex.obj₀Equiv v = (stdSimplex.objEquiv σ).toOrderHom k := rfl
  have hqv : (stdSimplex.objEquiv (q.app (op ⦋n⦌) σ).1).toOrderHom k =
      stdSimplex.obj₀Equiv (q.app (op ⦋0⦌) v).1 := by
    have := congrArg (fun p ↦ stdSimplex.obj₀Equiv p.1) hnat; exact this.symm
  have hqv2 : (stdSimplex.objEquiv (q.app (op ⦋n⦌) σ).2).toOrderHom k =
      stdSimplex.obj₀Equiv (q.app (op ⦋0⦌) v).2 := by
    have := congrArg (fun p ↦ stdSimplex.obj₀Equiv p.2) hnat; exact this.symm
  have hv_cases : v = stdSimplex.obj₀Equiv.symm 0 ∨ v = stdSimplex.obj₀Equiv.symm 1 := by
    generalize hu : stdSimplex.obj₀Equiv v = u
    fin_cases u
    · left; exact stdSimplex.obj₀Equiv.injective (by rw [hu, Equiv.apply_symm_apply]; rfl)
    · right; exact stdSimplex.obj₀Equiv.injective (by rw [hu, Equiv.apply_symm_apply]; rfl)
  rcases hv_cases with hv0 | hv1
  · have hk0 : (stdSimplex.objEquiv σ).toOrderHom k = 0 := by
      rw [← hv_eq, hv0, Equiv.apply_symm_apply]
    apply ULift.ext; apply Prod.ext
    · change (stdSimplex.objEquiv (q.app (op ⦋n⦌) σ).1).toOrderHom k =
        ((squareEdgeInclusion hab).obj ⟨(stdSimplex.objEquiv σ).toOrderHom k⟩).down.1
      rw [hqv, hv0, h0, hk0]; rfl
    · change (stdSimplex.objEquiv (q.app (op ⦋n⦌) σ).2).toOrderHom k =
        ((squareEdgeInclusion hab).obj ⟨(stdSimplex.objEquiv σ).toOrderHom k⟩).down.2
      rw [hqv2, hv0, h0, hk0]; rfl
  · have hk1 : (stdSimplex.objEquiv σ).toOrderHom k = 1 := by
      rw [← hv_eq, hv1, Equiv.apply_symm_apply]
    apply ULift.ext; apply Prod.ext
    · change (stdSimplex.objEquiv (q.app (op ⦋n⦌) σ).1).toOrderHom k =
        ((squareEdgeInclusion hab).obj ⟨(stdSimplex.objEquiv σ).toOrderHom k⟩).down.1
      rw [hqv, hv1, h1, hk1]; rfl
    · change (stdSimplex.objEquiv (q.app (op ⦋n⦌) σ).2).toOrderHom k =
        ((squareEdgeInclusion hab).obj ⟨(stdSimplex.objEquiv σ).toOrderHom k⟩).down.2
      rw [hqv2, hv1, h1, hk1]; rfl

private def strictBifibrantSquareDiagram
    {P A B S : Cᵒᵖ ⥤ SSet.{u}} {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}
    (hw : fst ≫ f = snd ≫ g) : SquarePoset.{u} ⥤ Cᵒᵖ ⥤ SSet.{u} :=
  squarePosetDiagram (ComposableArrows.mk₁ (ComposableArrows.homMk₁ fst g hw.symm :
    ComposableArrows.mk₁ snd ⟶ ComposableArrows.mk₁ f))

private theorem strictBifibrantSquareDiagram_bifibrant
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    {P A B S : Cᵒᵖ ⥤ SSet.{u}}
    (hP : BifibrantFor I P) (hA : BifibrantFor I A) (hB : BifibrantFor I B) (hS : BifibrantFor I S)
    {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S} (hw : fst ≫ f = snd ≫ g)
    (a : SquarePoset.{u}) :
    BifibrantFor I ((strictBifibrantSquareDiagram hw).obj a) := by
  rcases a with ⟨⟨i, j⟩⟩; fin_cases i <;> fin_cases j
  · exact hP
  · exact hB
  · exact hA
  · exact hS

private theorem isPullbackSquare_strictBifibrantSquareP
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {P A B S : Cᵒᵖ ⥤ SSet.{u}}
    (hP : BifibrantFor I P) (hA : BifibrantFor I A) (hB : BifibrantFor I B) (hS : BifibrantFor I S)
    {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}
    (hpb : IsPullback fst snd f g) (hg : letI := I; Fibration g) :
    IsPullbackSquare (horn22LeftConeIsoSquare.inv ≫ liftedSquareConeChart ≫
      strictBifibrantNerve I (strictBifibrantSquareDiagram hpb.w)
        (strictBifibrantSquareDiagram_bifibrant I hP hA hB hS hpb.w) ≫
      injectivePresheafComparison C I hIcof hIw) := by
  let θ := injectivePresheafComparison C I hIcof hIw
  let D := strictBifibrantSquareDiagram hpb.w
  let hD := strictBifibrantSquareDiagram_bifibrant I hP hA hB hS hpb.w
  let sqP : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ presheaves (nerve C) :=
    horn22LeftConeIsoSquare.inv ≫ liftedSquareConeChart ≫ strictBifibrantNerve I D hD ≫ θ
  change IsPullbackSquare sqP
  rw [IsPullbackSquare]
  have hcomp : horn22LeftConeIsoSquare.hom ≫ sqP =
      liftedSquareConeChart ≫ strictBifibrantNerve I D hD ≫ θ := by
    dsimp only [sqP]; rw [Iso.hom_inv_id_assoc]
  rw [hcomp]
  refine (RelativeHomotopyBoundary.isLimitDiagram_functorSpaces_iff _).2 fun v ↦ ?_
  let c_op : Cᵒᵖ :=
    ((SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)).inv.app (op ⦋0⦌) v).down.obj 0
  have hD_ev : (D ⋙ (evaluation Cᵒᵖ SSet.{u}).obj c_op) =
      strictSquareDiagram (fst.app c_op) (snd.app c_op) (f.app c_op) (g.app c_op)
        (NatTrans.congr_app hpb.w c_op) := by
    refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun {a b} h ↦ ?_)
    · rcases a with ⟨⟨i, j⟩⟩; fin_cases i <;> fin_cases j <;> rfl
    · rcases a with ⟨⟨i, j⟩⟩; rcases b with ⟨⟨i', j'⟩⟩
      have h1 : i ≤ i' := (leOfHom h).1
      have h2 : j ≤ j' := (leOfHom h).2
      fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
        first | (exfalso; exact absurd h1 (by decide)) | (exfalso; exact absurd h2 (by decide))
              | simp [D, strictBifibrantSquareDiagram, strictSquareDiagram, squarePosetDiagram]
  have : (P.obj c_op).KanComplex := pointwise_kanComplex_of_bifibrantFor I hIcof hIw hP c_op
  have : (A.obj c_op).KanComplex := pointwise_kanComplex_of_bifibrantFor I hIcof hIw hA c_op
  have : (B.obj c_op).KanComplex := pointwise_kanComplex_of_bifibrantFor I hIcof hIw hB c_op
  have : (S.obj c_op).KanComplex := pointwise_kanComplex_of_bifibrantFor I hIcof hIw hS c_op
  have : Fibration (g.app c_op) := pointwise_fibration_of_injectiveFibration I hIcof hIw hg c_op
  have hpb_c : IsPullback (fst.app c_op) (snd.app c_op) (f.app c_op) (g.app c_op) :=
    hpb.map ((evaluation Cᵒᵖ SSet.{u}).obj c_op)
  have hev : (liftedSquareConeChart ≫ strictBifibrantNerve I D hD ≫ θ) ≫
      evalAtVertex v spaces.{u} =
      liftedSquareConeChart ≫ strictKanDiagramNerve
        (strictSquareDiagram (fst.app c_op) (snd.app c_op) (f.app c_op) (g.app c_op)
          (NatTrans.congr_app hpb.w c_op))
        (strictSquareDiagram_kanComplex _ _ _ _ _) := by
    rw [Category.assoc, Category.assoc,
      strictBifibrantNerve_comp_theta_evalAtVertex I hIcof hIw D hD v]
    exact congrArg (liftedSquareConeChart ≫ ·) (strictKanDiagramNerve_congr _ _ hD_ev)
  rw [hev]
  have hpbSq := isPullbackSquare_strictKanDiagram
    (strictSquareDiagram (fst.app c_op) (snd.app c_op) (f.app c_op) (g.app c_op)
      (NatTrans.congr_app hpb.w c_op))
    (strictSquareDiagram_kanComplex _ _ _ _ _)
    (homOfLE (ULift.up_le.2 (by decide))) (homOfLE (ULift.up_le.2 (by decide)))
    (homOfLE (ULift.up_le.2 (by decide))) (homOfLE (ULift.up_le.2 (by decide)))
    (by simpa [strictSquareDiagram_map₁, strictSquareDiagram_map₂, strictSquareDiagram_map₃,
          strictSquareDiagram_map₄] using hpb_c)
    (Or.inr (by simpa [strictSquareDiagram_map₄] using ‹Fibration (g.app c_op)›))
  simpa only [IsPullbackSquare, Iso.hom_inv_id_assoc] using hpbSq

private theorem strictBifibrantSquareP_side_eq
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (D : SquarePoset.{u} ⥤ Cᵒᵖ ⥤ SSet.{u}) (hD : ∀ a, BifibrantFor I (D.obj a))
    (a b : SquarePoset.{u}) (hab : a ⟶ b) (q : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1])
    (hq : q ≫ squareIsoNerve.hom ≫ squareNerveLift =
      uliftFin2NerveLift ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (squareEdgeInclusion hab))) :
    let θ := injectivePresheafComparison C I hIcof hIw
    let sqP := horn22LeftConeIsoSquare.inv ≫ liftedSquareConeChart ≫ strictBifibrantNerve I D hD ≫ θ
    SSet.yonedaEquiv (q ≫ sqP) =
      ((strictBifibrantEdge I (hD a) (hD b) (D.map hab)).map θ).edge := by
  intro θ sqP
  have hsqP_eq : sqP = squareIsoNerve.hom ≫ squareNerveLift ≫ strictBifibrantNerve I D hD ≫ θ := by
    dsimp only [sqP]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ strictBifibrantNerve I D hD ≫ θ) squareChart_eq).trans (Category.assoc _ _ _))
  have hq_sqP : q ≫ sqP =
      uliftFin2NerveLift ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (squareEdgeInclusion hab)) ≫
        strictBifibrantNerve I D hD ≫ θ := by
    calc q ≫ sqP
        = (q ≫ squareIsoNerve.hom ≫ squareNerveLift) ≫ strictBifibrantNerve I D hD ≫ θ := by
            rw [hsqP_eq]; simp only [Category.assoc]
      _ = (uliftFin2NerveLift ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (squareEdgeInclusion hab))) ≫
            strictBifibrantNerve I D hD ≫ θ := congrArg (· ≫ strictBifibrantNerve I D hD ≫ θ) hq
      _ = _ := by simp only [Category.assoc]
  rw [hq_sqP]
  have hfun : squareEdgeInclusion hab ⋙ D = arrPresheafFunctor (D.map hab) := by
    refine CategoryTheory.Functor.ext (fun ⟨x⟩ ↦ by fin_cases x <;> rfl) (fun {x y} h ↦ ?_)
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    fin_cases x <;> fin_cases y
    · simp [squareEdgeInclusion, arrPresheafFunctor]
    · simp [squareEdgeInclusion, arrPresheafFunctor]
    · exact False.elim (absurd (leOfHom h) (by decide))
    · simp [squareEdgeInclusion, arrPresheafFunctor]
  rw [Edge.map_edge]
  change SSet.yonedaEquiv _ =
    θ.app (op ⦋1⦌) (SSet.yonedaEquiv (strictBifibrantArrow I (hD a) (hD b) (D.map hab)))
  rw [← SSet.yonedaEquiv_comp, strictBifibrantArrow]
  congr 1
  rw [Category.assoc]
  congr 1
  rw [← Category.assoc _ (strictBifibrantNerve I D hD), strictBifibrantNerve_restrict]
  refine congrArg (· ≫ θ) ?_
  have hcongr : ∀ {D₁ D₂ : ULift.{u} (Fin 2) ⥤ Cᵒᵖ ⥤ SSet.{u}}
      (h₁ : ∀ x, BifibrantFor I (D₁.obj x)) (h₂ : ∀ x, BifibrantFor I (D₂.obj x)),
      D₁ = D₂ → strictBifibrantNerve I D₁ h₁ = strictBifibrantNerve I D₂ h₂ := by
    rintro D₁ _ h₁ h₂ rfl; rfl
  exact hcongr _ _ hfun

/-- Strict pullback square of `I`-bifibrant presheaves whose vertices lie in `sheavesOnSite` and
whose right leg is an `I`-fibration yields a pullback square in `sheavesOnSite (nerveTopology J)`
whose 4 sides are the lifted `strictBifibrantEdge`s. -/
theorem exists_isPullbackSquare_of_strictBifibrantPullback (J : GrothendieckTopology C)
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {P A B S : Cᵒᵖ ⥤ SSet.{u}}
    (hP : BifibrantFor I P) (hA : BifibrantFor I A) (hB : BifibrantFor I B) (hS : BifibrantFor I S)
    {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}
    (hpb : IsPullback fst snd f g) (hg : letI := I; Fibration g)
    (hP_sh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I P hP) ∈
      (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌))
    (hA_sh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I A hA) ∈
      (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌))
    (hB_sh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I B hB) ∈
      (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌))
    (hS_sh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I S hS) ∈
      (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌)) :
    let θ := injectivePresheafComparison C I hIcof hIw
    let vP : (sheavesOnSite (nerveTopology J) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨θ.app (op ⦋0⦌) (strictBifibrantVertex I P hP), hP_sh⟩
    let vA : (sheavesOnSite (nerveTopology J) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨θ.app (op ⦋0⦌) (strictBifibrantVertex I A hA), hA_sh⟩
    let vB : (sheavesOnSite (nerveTopology J) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨θ.app (op ⦋0⦌) (strictBifibrantVertex I B hB), hB_sh⟩
    let vS : (sheavesOnSite (nerveTopology J) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨θ.app (op ⦋0⦌) (strictBifibrantVertex I S hS), hS_sh⟩
    ∃ (sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (sheavesOnSite (nerveTopology J) : SSet.{u + 1}))
      (e₁ : (sheavesOnSite (nerveTopology J) : SSet.{u + 1}).Edge vP vA)
      (e₂ : (sheavesOnSite (nerveTopology J) : SSet.{u + 1}).Edge vP vB)
      (e₃ : (sheavesOnSite (nerveTopology J) : SSet.{u + 1}).Edge vA vS)
      (e₄ : (sheavesOnSite (nerveTopology J) : SSet.{u + 1}).Edge vB vS),
      IsPullbackSquare sq ∧
      IsSquareWithSides sq e₁ e₂ e₃ e₄ ∧
      (e₁.map (sheavesOnSite (nerveTopology J)).ι).edge = ((strictBifibrantEdge I hP hA fst).map θ).edge ∧
      (e₂.map (sheavesOnSite (nerveTopology J)).ι).edge = ((strictBifibrantEdge I hP hB snd).map θ).edge ∧
      (e₃.map (sheavesOnSite (nerveTopology J)).ι).edge = ((strictBifibrantEdge I hA hS f).map θ).edge ∧
      (e₄.map (sheavesOnSite (nerveTopology J)).ι).edge = ((strictBifibrantEdge I hB hS g).map θ).edge := by
  let θ := injectivePresheafComparison C I hIcof hIw
  let D := strictBifibrantSquareDiagram hpb.w
  let hD := strictBifibrantSquareDiagram_bifibrant I hP hA hB hS hpb.w
  let sqP : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ presheaves (nerve C) :=
    horn22LeftConeIsoSquare.inv ≫ liftedSquareConeChart ≫ strictBifibrantNerve I D hD ≫ θ
  have hpbP : IsPullbackSquare sqP :=
    isPullbackSquare_strictBifibrantSquareP I hIcof hIw hP hA hB hS hpb hg
  have hsqP_eq : sqP = squareIsoNerve.hom ≫ squareNerveLift ≫ strictBifibrantNerve I D hD ≫ θ := by
    dsimp only [sqP]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ strictBifibrantNerve I D hD ≫ θ) squareChart_eq).trans (Category.assoc _ _ _))
  have hvertex_eq (i j : Fin 2) :
      sqP.app (op ⦋0⦌) (squareShapeVertex i j) =
        θ.app (op ⦋0⦌) (strictBifibrantVertex I (D.obj ⟨(i, j)⟩) (hD ⟨(i, j)⟩)) := by
    rw [hsqP_eq]
    have h1 : (squareNerveLift.app (op ⦋0⦌) (squareIsoNerve.hom.app (op ⦋0⦌) (squareShapeVertex i j))) =
        ULift.up (nerveEquiv.symm (⟨(i, j)⟩ : SquarePoset.{u})) := by
      apply ULift.ext; exact ComposableArrows.ext₀ rfl
    exact congrArg (θ.app (op ⦋0⦌))
      ((congrArg ((strictBifibrantNerve I D hD).app (op ⦋0⦌)) h1).trans
        (strictBifibrantNerve_vertex I D hD ⟨(i, j)⟩))
  have hrange : Subcomplex.range sqP ≤ sheavesOnSite (nerveTopology J) := by
    rw [← siteSheaves_eq_sheavesOnSite (nerveTopology J)]
    refine range_le_fullSubcategory_of_vertices _ sqP fun y ↦ ?_
    generalize hi : stdSimplex.obj₀Equiv y.1 = i
    generalize hj : stdSimplex.obj₀Equiv y.2 = j
    have hy : y = squareShapeVertex i j :=
      Prod.ext (by rw [← hi]; exact (stdSimplex.obj₀Equiv.symm_apply_apply _).symm)
        (by rw [← hj]; exact (stdSimplex.obj₀Equiv.symm_apply_apply _).symm)
    have hmem : sqP.app (op ⦋0⦌) y ∈ (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌) := by
      rw [hy, hvertex_eq i j]
      fin_cases i <;> fin_cases j
      · exact hP_sh
      · exact hB_sh
      · exact hA_sh
      · exact hS_sh
    rw [← siteSheaves_eq_sheavesOnSite (nerveTopology J), mem_fullSubcategory_obj_zero] at hmem
    exact hmem
  let sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (sheavesOnSite (nerveTopology J) : SSet.{u + 1}) :=
    Subcomplex.lift sqP hrange
  have hsq_ι : sq ≫ (sheavesOnSite (nerveTopology J)).ι = sqP := Subcomplex.lift_ι sqP hrange
  have hpb_sh : IsPullbackSquare sq := by
    rw [IsPullbackSquare]
    have hlim : IsLimitDiagram ((horn22LeftConeIsoSquare.hom ≫ sq) ≫
        (sheavesOnSite (nerveTopology J)).ι) := by
      rw [Category.assoc, hsq_ι]; exact hpbP
    have hsubEq : sheavesOnSite (nerveTopology J) =
        fullSubcategory (presheaves (nerve C))
          (fun F ↦ IsSiteSheaf (nerveTopology J) (HomotopyCategory.objEquiv F)) :=
      (siteSheaves_eq_sheavesOnSite (nerveTopology J)).symm
    have hCast : ∀ (U : Subcomplex (presheaves (nerve C))) (hU : U = fullSubcategory (presheaves (nerve C))
        (fun F ↦ IsSiteSheaf (nerveTopology J) (HomotopyCategory.objEquiv F)))
        (d : simplicialLeftCone (Λ[2, 2] : SSet.{u + 1}) ⟶ (U : SSet.{u + 1})),
        IsLimitDiagram (d ≫ U.ι) → IsLimitDiagram d := by
      rintro _ rfl d hd
      exact isLimitDiagram_of_fullSubcategory _ d hd
    exact hCast (sheavesOnSite (nerveTopology J)) hsubEq _ hlim
  let q₁ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1] := lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  let q₂ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1] := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)
  let q₃ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1] := lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)
  let q₄ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1] := lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))
  have he₁_val : SSet.yonedaEquiv (q₁ ≫ sqP) = ((strictBifibrantEdge I hP hA fst).map θ).edge := by
    have h := strictBifibrantSquareP_side_eq I hIcof hIw D hD ⟨(0, 0)⟩ ⟨(1, 0)⟩
      (homOfLE (ULift.up_le.2 (by decide))) q₁ (squareEdgeInclusion_comp_lift _ q₁ rfl rfl)
    have hmap : D.map (homOfLE (ULift.up_le.2 (by decide)) : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩) = fst := by
      simp [D, strictBifibrantSquareDiagram, squarePosetDiagram]
    simpa only [hmap] using h
  have he₂_val : SSet.yonedaEquiv (q₂ ≫ sqP) = ((strictBifibrantEdge I hP hB snd).map θ).edge := by
    have h := strictBifibrantSquareP_side_eq I hIcof hIw D hD ⟨(0, 0)⟩ ⟨(0, 1)⟩
      (homOfLE (ULift.up_le.2 (by decide))) q₂ (squareEdgeInclusion_comp_lift _ q₂ rfl rfl)
    have hmap : D.map (homOfLE (ULift.up_le.2 (by decide)) : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩) = snd := by
      simp [D, strictBifibrantSquareDiagram, squarePosetDiagram]
    simpa only [hmap] using h
  have he₃_val : SSet.yonedaEquiv (q₃ ≫ sqP) = ((strictBifibrantEdge I hA hS f).map θ).edge := by
    have h := strictBifibrantSquareP_side_eq I hIcof hIw D hD ⟨(1, 0)⟩ ⟨(1, 1)⟩
      (homOfLE (ULift.up_le.2 (by decide))) q₃ (squareEdgeInclusion_comp_lift _ q₃ rfl rfl)
    have hmap : D.map (homOfLE (ULift.up_le.2 (by decide)) : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) = f := by
      simp [D, strictBifibrantSquareDiagram, squarePosetDiagram]
    simpa only [hmap] using h
  have he₄_val : SSet.yonedaEquiv (q₄ ≫ sqP) = ((strictBifibrantEdge I hB hS g).map θ).edge := by
    have h := strictBifibrantSquareP_side_eq I hIcof hIw D hD ⟨(0, 1)⟩ ⟨(1, 1)⟩
      (homOfLE (ULift.up_le.2 (by decide))) q₄ (squareEdgeInclusion_comp_lift _ q₄ rfl rfl)
    have hmap : D.map (homOfLE (ULift.up_le.2 (by decide)) : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) = g := by
      simp [D, strictBifibrantSquareDiagram, squarePosetDiagram]
    simpa only [hmap] using h
  have hmap_edge (q : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]) :
      (sheavesOnSite (nerveTopology J)).ι.app (op ⦋1⦌) (SSet.yonedaEquiv (q ≫ sq)) =
        SSet.yonedaEquiv (q ≫ sqP) := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hsq_ι]
  have hδ_val : ∀ (q : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]) (k : Fin 2),
      ((sheavesOnSite (nerveTopology J) : SSet.{u + 1}).δ k (SSet.yonedaEquiv (q ≫ sq))).val =
        (presheaves (nerve C)).δ k (SSet.yonedaEquiv (q ≫ sqP)) := fun q k ↦ by
    have hnat := ConcreteCategory.congr_hom
      ((sheavesOnSite (nerveTopology J)).ι.naturality (SimplexCategory.δ k).op)
      (SSet.yonedaEquiv (q ≫ sq))
    exact hnat.symm.trans (congrArg ((presheaves (nerve C)).δ k) (hmap_edge q))
  let e₁ : (sheavesOnSite (nerveTopology J) : SSet.{u + 1}).Edge
      ⟨θ.app (op ⦋0⦌) (strictBifibrantVertex I P hP), hP_sh⟩
      ⟨θ.app (op ⦋0⦌) (strictBifibrantVertex I A hA), hA_sh⟩ :=
    Edge.mk (SSet.yonedaEquiv (q₁ ≫ sq))
      (Subtype.ext (by rw [hδ_val q₁ 1, he₁_val, ((strictBifibrantEdge I hP hA fst).map θ).src_eq]))
      (Subtype.ext (by rw [hδ_val q₁ 0, he₁_val, ((strictBifibrantEdge I hP hA fst).map θ).tgt_eq]))
  let e₂ : (sheavesOnSite (nerveTopology J) : SSet.{u + 1}).Edge
      ⟨θ.app (op ⦋0⦌) (strictBifibrantVertex I P hP), hP_sh⟩
      ⟨θ.app (op ⦋0⦌) (strictBifibrantVertex I B hB), hB_sh⟩ :=
    Edge.mk (SSet.yonedaEquiv (q₂ ≫ sq))
      (Subtype.ext (by rw [hδ_val q₂ 1, he₂_val, ((strictBifibrantEdge I hP hB snd).map θ).src_eq]))
      (Subtype.ext (by rw [hδ_val q₂ 0, he₂_val, ((strictBifibrantEdge I hP hB snd).map θ).tgt_eq]))
  let e₃ : (sheavesOnSite (nerveTopology J) : SSet.{u + 1}).Edge
      ⟨θ.app (op ⦋0⦌) (strictBifibrantVertex I A hA), hA_sh⟩
      ⟨θ.app (op ⦋0⦌) (strictBifibrantVertex I S hS), hS_sh⟩ :=
    Edge.mk (SSet.yonedaEquiv (q₃ ≫ sq))
      (Subtype.ext (by rw [hδ_val q₃ 1, he₃_val, ((strictBifibrantEdge I hA hS f).map θ).src_eq]))
      (Subtype.ext (by rw [hδ_val q₃ 0, he₃_val, ((strictBifibrantEdge I hA hS f).map θ).tgt_eq]))
  let e₄ : (sheavesOnSite (nerveTopology J) : SSet.{u + 1}).Edge
      ⟨θ.app (op ⦋0⦌) (strictBifibrantVertex I B hB), hB_sh⟩
      ⟨θ.app (op ⦋0⦌) (strictBifibrantVertex I S hS), hS_sh⟩ :=
    Edge.mk (SSet.yonedaEquiv (q₄ ≫ sq))
      (Subtype.ext (by rw [hδ_val q₄ 1, he₄_val, ((strictBifibrantEdge I hB hS g).map θ).src_eq]))
      (Subtype.ext (by rw [hδ_val q₄ 0, he₄_val, ((strictBifibrantEdge I hB hS g).map θ).tgt_eq]))
  refine ⟨sq, e₁, e₂, e₃, e₄, hpb_sh,
    { left := Equiv.symm_apply_apply _ _
      top := Equiv.symm_apply_apply _ _
      bottom := Equiv.symm_apply_apply _ _
      right := Equiv.symm_apply_apply _ _ },
    (hmap_edge q₁).trans he₁_val,
    (hmap_edge q₂).trans he₂_val,
    (hmap_edge q₃).trans he₃_val,
    (hmap_edge q₄).trans he₄_val⟩

end TerminalAndStrictPullbacks


section ClauseTwoPart1

variable {C : Type u} [SmallCategory C]

attribute [local instance] kanQuillenModelCategory

private def doldKanΓZeroEvalIso (K : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) :
    K.X 0 ≅ (Abelian.DoldKan.Γ.obj K).obj (op ⦋0⦌) := by
  let A₀ : SimplicialObject.Splitting.IndexSet (op ⦋0⦌) :=
    SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)
  have huniq : ∀ A : SimplicialObject.Splitting.IndexSet (op ⦋0⦌), A = A₀ := by
    intro A
    rcases A with ⟨⟨n⟩, ⟨e, he⟩⟩
    have hsurj := SimplexCategory.epi_iff_surjective.1 he
    have hle : n.len = 0 := by
      by_contra hne
      have h1 : ∃ i : Fin (n.len + 1), i ≠ 0 :=
        ⟨⟨1, by omega⟩, by intro h; have h' := congrArg Fin.val h; simp at h'⟩
      obtain ⟨i, hi⟩ := h1
      obtain ⟨j0, hj0⟩ := hsurj 0
      obtain ⟨ji, hji⟩ := hsurj i
      have hjj : j0 = ji := (Fin.eq_zero j0).trans (Fin.eq_zero ji).symm
      rw [hjj] at hj0
      exact hi (hji.symm.trans hj0)
    have hn : n = ⦋0⦌ := SimplexCategory.ext hle
    subst hn
    have heq : e = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    subst heq
    rfl
  exact
    { hom := Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K (op ⦋0⦌)) A₀
      inv := Sigma.desc fun A ↦ eqToHom (by rw [huniq A]; rfl)
      hom_inv_id := by
        change Sigma.ι _ A₀ ≫ Sigma.desc _ = 𝟙 _
        rw [colimit.ι_desc]; simp
      inv_hom_id := by
        apply colimit.hom_ext; rintro ⟨A⟩
        change (Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K (op ⦋0⦌)) A ≫
          Sigma.desc _) ≫ Sigma.ι _ A₀ = Sigma.ι _ A
        rw [colimit.ι_desc]
        obtain rfl := huniq A
        simp }

private theorem doldKanΓZeroEvalIso_naturality {K L : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (f : K ⟶ L) :
    (doldKanΓZeroEvalIso K).hom ≫ (Abelian.DoldKan.Γ.map f).app (op ⦋0⦌) =
      f.f 0 ≫ (doldKanΓZeroEvalIso L).hom := by
  let A₀ : SimplicialObject.Splitting.IndexSet (op ⦋0⦌) :=
    SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)
  have hΓ_inj (M : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) :
      ((AlgebraicTopology.DoldKan.Γ₀.splitting M).cofan (op ⦋0⦌)).inj A₀ =
        Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand M (op ⦋0⦌)) A₀ := by
    have h := AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand₀ M A₀ (θ := 𝟙 (op ⦋0⦌))
      (e := 𝟙 ⦋0⦌) (i := 𝟙 ⦋0⦌) (by change _ = 𝟙 ⦋0⦌; simp)
    rw [AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono_id] at h
    exact h.trans (Category.id_comp _)
  change Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K (op ⦋0⦌)) A₀ ≫
      (Abelian.DoldKan.Γ.map f).app (op ⦋0⦌) =
    f.f 0 ≫ Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand L (op ⦋0⦌)) A₀
  rw [← hΓ_inj K, ← hΓ_inj L]
  exact (AlgebraicTopology.DoldKan.Γ₀.splitting K).ι_desc (op ⦋0⦌)
    (fun A ↦ f.f A.1.unop.len ≫ ((AlgebraicTopology.DoldKan.Γ₀.splitting L).cofan (op ⦋0⦌)).inj A) A₀

/-- Canonical zero section `terminalSimplicialPresheaf C ⟶ doldKanPresheaf K`. -/
def doldKanPresheafZeroMap (K : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) :
    terminalSimplicialPresheaf C ⟶ doldKanPresheaf K where
  app c := SSet.const (0 : (((Abelian.DoldKan.Γ.obj K).obj (op ⦋0⦌)).obj c : Type u))
  naturality c₁ c₂ f := by
    apply SSet.hom_ext; intro n; ext u
    change (((Abelian.DoldKan.Γ.obj K).map (SimplexCategory.const n.unop ⦋0⦌ 0).op).app c₂ 0) =
      (((Abelian.DoldKan.Γ.obj K).obj n).map f)
        (((Abelian.DoldKan.Γ.obj K).map (SimplexCategory.const n.unop ⦋0⦌ 0).op).app c₁ 0)
    rw [map_zero, map_zero, map_zero]

private theorem doldKanPresheafZeroMap_comp {K L : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (f : K ⟶ L) :
    doldKanPresheafZeroMap K ≫ doldKanPresheafMap f = doldKanPresheafZeroMap L := by
  apply NatTrans.ext; funext c; apply SSet.hom_ext; intro n; ext u
  change ((Abelian.DoldKan.Γ.map f).app n).app c
      (((Abelian.DoldKan.Γ.obj K).map (SimplexCategory.const n.unop ⦋0⦌ 0).op).app c 0) =
    ((Abelian.DoldKan.Γ.obj L).map (SimplexCategory.const n.unop ⦋0⦌ 0).op).app c 0
  rw [map_zero, map_zero, map_zero]

private theorem exists_edge_of_sameComponent_kan {X : SSet.{u}} [X.KanComplex] {x x' : X _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk x') : Nonempty (SSet.Edge x x') := by
  let : IsGroupoid X.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  have hRel := (SSet.π₀.mk_eq_mk_iff x x').1 h
  clear h
  have hHom : Nonempty (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk x') := by
    induction hRel with
    | rel _ _ he =>
      obtain ⟨e⟩ := he; exact ⟨SSet.HomotopyCategory.homMk e⟩
    | refl _ => exact ⟨𝟙 _⟩
    | symm _ _ _ he =>
      obtain ⟨e⟩ := he; exact ⟨inv e⟩
    | trans _ _ _ _ _ h₁ h₂ =>
      obtain ⟨e⟩ := h₁; obtain ⟨f⟩ := h₂; exact ⟨e ≫ f⟩
  obtain ⟨f⟩ := hHom
  obtain ⟨e, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
  exact ⟨e⟩

/-- **Local `0`-simplex lifting for the `I`-fibrant path-complex projection `q : Pf ↠ Ff`.**
Uses surjectivity of `π₀(j)` (since `j` is an objectwise weak equivalence of Kan complexes),
local surjectivity of the sheaf epimorphism `R.cocomplex.toCycles n (n + 1) : I^n ↠ Z^{n+1}`
(`Sheaf.isLocallySurjective_iff_epi'`), and Kan path-lifting along `q(c)`. -/
theorem hasLocalZeroLifts_pathComplexFibrantProj
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A) (n : ℕ)
    {Ff Pf : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
    (j : doldKanResolutionPresheaf J R (n + 1) ⟶ Ff)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j)
    (u : doldKanPresheaf (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
      (pathComplex (truncatedResolutionChain R (n + 1)))) ⟶ Pf)
    (q : Pf ⟶ Ff) (hq : letI := I; Fibration q)
    (hfac : u ≫ q = doldKanPresheafMap
      (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
        (pathComplexProj (truncatedResolutionChain R (n + 1)))) ≫ j) :
    HasLocalZeroLifts J q := by
  let iF := sheafToPresheaf J AddCommGrpCat.{u}
  let T := truncatedResolutionChain R (n + 1)
  let KT := (iF.mapHomologicalComplex (ComplexShape.down ℕ)).obj T
  let KPT := (iF.mapHomologicalComplex (ComplexShape.down ℕ)).obj (pathComplex T)
  let q₀ : doldKanPresheaf KPT ⟶ doldKanPresheaf KT :=
    doldKanPresheafMap ((iF.mapHomologicalComplex (ComplexShape.down ℕ)).map (pathComplexProj T))
  -- Step 1: `R.cocomplex.toCycles n (n + 1) : I^n ⟶ Z^{n+1}` is an epimorphism in `Sheaf J AddCommGrpCat`,
  -- hence locally surjective on sections (`Sheaf.isLocallySurjective_iff_epi'`).
  have hEpi : Epi (R.cocomplex.toCycles n (n + 1)) := by
    cases n with
    | zero =>
      exact (SheafCohomologyInjectiveComparison.TruncatedInjectiveResolution.shortExact_headShortComplex R).epi_g
    | succ m =>
      exact (SheafCohomologyInjectiveComparison.TruncatedInjectiveResolution.shortExact_stepShortComplex R m).epi_g
  have hLocSurj : CategoryTheory.Sheaf.IsLocallySurjective (R.cocomplex.toCycles n (n + 1)) :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' (A := AddCommGrpCat.{u})
      (R.cocomplex.toCycles n (n + 1))).2 hEpi
  intro c y
  -- Step 2: Lift `π₀.mk y` along the weak equivalence `j.app (op c)`.
  have hIsoJ : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}.map (j.app (op c))) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map (j.app (op c))).1
      (hj (op c))
  have hbij := bijective_mapπ₀_of_localized_isIso
    LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u} (j.app (op c)) hIsoJ
  obtain ⟨z₀, hz₀⟩ := hbij.2 (SSet.π₀.mk y)
  obtain ⟨y₀, rfl⟩ := SSet.π₀.mk_surjective z₀
  rw [SSet.mapπ₀_mk] at hz₀
  -- Step 3: Under `doldKanΓZeroEvalIso KT`, `y₀` corresponds to a section `s₀` of `Z^{n+1}(c)`.
  let s₀ : (R.cocomplex.cycles (n + 1)).obj.obj (op c) :=
    ((doldKanΓZeroEvalIso KT).inv.app (op c)) y₀
  have hS_cov : Presheaf.imageSieve (R.cocomplex.toCycles n (n + 1)).hom s₀ ∈ J c :=
    hLocSurj.imageSieve_mem s₀
  refine J.superset_covering ?_ hS_cov
  intro d g hg
  obtain ⟨t_d, ht_d⟩ := hg
  -- Transport `t_d : (I^n)(d)` to a `0`-simplex `x₀ : (doldKanPresheaf KPT).obj (op d) _⦋0⦌`.
  have hX1 : R.cocomplex.X n = T.X 1 := by
    change R.cocomplex.X n = (if 1 ≤ n + 1 then R.cocomplex.X (n + 1 - 1) else 0); simp
  let t_d' : (KPT.X 0).obj (op d) := (iF.map (eqToHom hX1)).app (op d) t_d
  let x₀ : ((doldKanPresheaf KPT).obj (op d)) _⦋0⦌ :=
    ((doldKanΓZeroEvalIso KPT).hom.app (op d)) t_d'
  -- Verify `(q₀.app (op d)).app (op ⦋0⦌) x₀ = ((doldKanPresheaf KT).map g.op).app (op ⦋0⦌) y₀`!
  have hq₀_x₀ : (q₀.app (op d)).app (op ⦋0⦌) x₀ =
      ((doldKanPresheaf KT).map g.op).app (op ⦋0⦌) y₀ := by
    have hnat0 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (doldKanΓZeroEvalIso_naturality
        ((iF.mapHomologicalComplex (ComplexShape.down ℕ)).map (pathComplexProj T))) (op d)) t_d'
    have hstep1 : (q₀.app (op d)).app (op ⦋0⦌) x₀ =
        ((doldKanΓZeroEvalIso KT).hom.app (op d))
          ((iF.map (T.d 1 0)).app (op d) t_d') := hnat0
    rw [hstep1]
    have hd_eq : eqToHom hX1 ≫ T.d 1 0 = R.cocomplex.toCycles n (n + 1) := by
      have hd : T.d 1 0 = truncatedResolutionD R (n + 1) 0 := truncatedResolutionChain_d R (n + 1) 0
      rw [hd]; dsimp only [truncatedResolutionD]
      have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      simp only [h1, ↓reduceDIte]
      have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
      have hfix : ∀ {m : ℕ} (hm : m = n) (e : R.cocomplex.X n = R.cocomplex.X m),
          eqToHom e ≫ R.cocomplex.toCycles m (n + 1) = R.cocomplex.toCycles n (n + 1) := by
        rintro _ rfl _; simp
      rw [eqToHom_trans_assoc]
      exact hfix hsub _
    have htd : (iF.map (T.d 1 0)).app (op d) t_d' =
        (R.cocomplex.cycles (n + 1)).obj.map g.op s₀ := by
      change (iF.map (eqToHom hX1) ≫ iF.map (T.d 1 0)).app (op d) t_d = _
      rw [← iF.map_comp, hd_eq]
      exact ht_d
    rw [htd]
    have hnat_g := ConcreteCategory.congr_hom ((doldKanΓZeroEvalIso KT).hom.naturality g.op) s₀
    have hy₀_eq : ((doldKanΓZeroEvalIso KT).hom.app (op c)) s₀ = y₀ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (doldKanΓZeroEvalIso KT).inv_hom_id (op c)) y₀
    exact hnat_g.trans (congrArg (fun z ↦ (((doldKanPresheaf KT).map g.op).app (op ⦋0⦌)) z) hy₀_eq)
  -- Step 4: Now `q(d) (u(d) x₀)` and `y|_d` lie in the same `π₀`-component of `Ff.obj (op d)`!
  have hsame : SSet.π₀.mk ((q.app (op d)).app (op ⦋0⦌) ((u.app (op d)).app (op ⦋0⦌) x₀)) =
      SSet.π₀.mk ((Ff.map g.op).app (op ⦋0⦌) y) := by
    have h1 : (q.app (op d)).app (op ⦋0⦌) ((u.app (op d)).app (op ⦋0⦌) x₀) =
        (Ff.map g.op).app (op ⦋0⦌) ((j.app (op c)).app (op ⦋0⦌) y₀) := by
      have hfac_d := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hfac (op d)) (op ⦋0⦌)) x₀
      change (q.app (op d)).app (op ⦋0⦌) ((u.app (op d)).app (op ⦋0⦌) x₀) =
        (j.app (op d)).app (op ⦋0⦌) ((q₀.app (op d)).app (op ⦋0⦌) x₀) at hfac_d
      rw [hfac_d, hq₀_x₀]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (j.naturality g.op) (op ⦋0⦌)) y₀
    rw [h1]
    have hmap := congrArg (SSet.mapπ₀ (Ff.map g.op)) hz₀
    simpa only [SSet.mapπ₀_mk] using hmap
  -- Step 5: Lift the connecting 1-simplex in `Ff.obj (op d)` along the Kan fibration `q.app (op d)`!
  have hKanFf : (Ff.obj (op d)).KanComplex := pointwise_kanComplex_of_bifibrantFor I hIcof hIw hFf (op d)
  have hfib_d : Fibration (q.app (op d)) := pointwise_fibration_of_injectiveFibration I hIcof hIw hq (op d)
  obtain ⟨e⟩ := exists_edge_of_sameComponent_kan hsame
  have hδ1_anod : anodyneExtensions (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).2
      ⟨inferInstance, simplicialGeometricWeakEquivalences_stdSimplex _⟩
  have hlp : HasLiftingProperty (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (q.app (op d)) :=
    (SSet.anodyneExtensions_eq_llp_rlp ▸ hδ1_anod) (q.app (op d))
      ((SSet.modelCategoryQuillen.fibration_iff _).1 hfib_d)
  have hsq : CommSq (SSet.yonedaEquiv.symm ((u.app (op d)).app (op ⦋0⦌) x₀))
      (stdSimplex.δ (1 : Fin 2)) (q.app (op d)) (SSet.yonedaEquiv.symm e.edge) := by
    refine ⟨SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
    exact e.src_eq.symm
  refine ⟨SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ hsq.lift), ?_⟩
  have hfac_r := congrArg (fun φ ↦ SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ φ)) hsq.fac_right
  rw [← Category.assoc, SSet.yonedaEquiv_comp] at hfac_r
  rw [hfac_r, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact e.tgt_eq

end ClauseTwoPart1


section ClauseTwoEMCore

variable {C : Type u} [SmallCategory C]

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

private theorem doldKanPresheafMap_zero (K L : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) :
    doldKanPresheafMap (0 : K ⟶ L) =
      isTerminal_terminalSimplicialPresheaf.from (doldKanPresheaf K) ≫ doldKanPresheafZeroMap L := by
  apply NatTrans.ext; funext W; apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro x
  have hzΔ : (Abelian.DoldKan.Γ.map (0 : K ⟶ L)).app Δ = 0 := by
    apply (AlgebraicTopology.DoldKan.Γ₀.splitting K).hom_ext'
    intro A
    change ((AlgebraicTopology.DoldKan.Γ₀.splitting K).cofan Δ).inj A ≫
        (AlgebraicTopology.DoldKan.Γ₀.splitting K).desc Δ _ = _
    rw [(AlgebraicTopology.DoldKan.Γ₀.splitting K).ι_desc, HomologicalComplex.zero_f, zero_comp,
      comp_zero]
  have hz' := NatTrans.congr_app hzΔ W
  change (((Abelian.DoldKan.Γ.map (0 : K ⟶ L)).app Δ).app W) x =
    ((Abelian.DoldKan.Γ.obj L).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op).app W 0
  rw [hz', map_zero]; rfl

/-! ### Helper: `I`-weak equivalence between `I`-bifibrant presheaves induces `h(presheaves)` iso -/

private theorem isIso_strictBifibrantEdge_of_weakEquivalence
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {F G : Cᵒᵖ ⥤ SSet.{u}} (hF : BifibrantFor I F) (hG : BifibrantFor I G)
    (f : F ⟶ G) (hf : diagramWeakEquivalences Cᵒᵖ SSet.{u} f) :
    IsIso (SSet.HomotopyCategory.homMk
      ((strictBifibrantEdge I hF hG f).map (injectivePresheafComparison C I hIcof hIw))) :=
  let θ := injectivePresheafComparison C I hIcof hIw
  let s := strictBifibrantArrow I hF hG f
  isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (s ≫ θ))) _
    (by rw [Edge.map_edge, SSet.yonedaEquiv_comp]; rfl)
    (isEquivalenceEdge_strictBifibrantArrow_comp_theta I hIcof hIw hF hG hf)

/-- Lift a morphism `f : F ⟶ G` between `I`-bifibrant sheaves to an edge in `siteSheafTopos J`. -/
def siteSheafEdge (J : GrothendieckTopology C)
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {F G : Cᵒᵖ ⥤ SSet.{u}} (hF : BifibrantFor I F) (hG : BifibrantFor I G)
    (hF_sh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I F hF) ∈
      (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌))
    (hG_sh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I G hG) ∈
      (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌))
    (f : F ⟶ G) :
    (siteSheafTopos J).Edge
      ⟨(injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I F hF), hF_sh⟩
      ⟨(injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I G hG), hG_sh⟩ :=
  let eP := (strictBifibrantEdge I hF hG f).map (injectivePresheafComparison C I hIcof hIw)
  { edge := ⟨eP.edge, by
      have hsrc : (presheaves (nerve C)).δ 1 eP.edge ∈ (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌) := by
        rw [eP.src_eq]; exact hF_sh
      have htgt : (presheaves (nerve C)).δ 0 eP.edge ∈ (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌) := by
        rw [eP.tgt_eq]; exact hG_sh
      have hrange : Subcomplex.range (SSet.yonedaEquiv.symm eP.edge) ≤ sheavesOnSite (nerveTopology J) := by
        refine range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
        obtain ⟨k, rfl⟩ : ∃ k : Fin 2, v = stdSimplex.obj₀Equiv.symm k :=
          ⟨stdSimplex.obj₀Equiv v, (Equiv.symm_apply_apply _ _).symm⟩
        fin_cases k
        · have h0 : (SSet.yonedaEquiv.symm eP.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
              (presheaves (nerve C)).δ 1 eP.edge := by
            have hδ1 : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
                stdSimplex.δ (1 : Fin 2) := by
              apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
              apply stdSimplex.obj₀Equiv.injective; rfl
            have hcomp := SSet.yonedaEquiv_comp (stdSimplex.δ (1 : Fin 2))
              (SSet.yonedaEquiv.symm eP.edge)
            rw [← hδ1, Equiv.apply_symm_apply] at hcomp
            rw [← hcomp, hδ1, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
          change LocalEquivalences.IsLocal _
            ((SSet.yonedaEquiv.symm eP.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
          rw [h0]
          exact (mem_fullSubcategory_obj_zero _ _).1 hsrc
        · have h1 : (SSet.yonedaEquiv.symm eP.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
              (presheaves (nerve C)).δ 0 eP.edge := by
            have hδ0 : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
                stdSimplex.δ (0 : Fin 2) := by
              apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
              apply stdSimplex.obj₀Equiv.injective; rfl
            have hcomp := SSet.yonedaEquiv_comp (stdSimplex.δ (0 : Fin 2))
              (SSet.yonedaEquiv.symm eP.edge)
            rw [← hδ0, Equiv.apply_symm_apply] at hcomp
            rw [← hcomp, hδ0, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
          change LocalEquivalences.IsLocal _
            ((SSet.yonedaEquiv.symm eP.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
          rw [h1]
          exact (mem_fullSubcategory_obj_zero _ _).1 htgt
      exact hrange (op ⦋1⦌) ⟨SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})), by simp⟩⟩
    src_eq := Subtype.ext eP.src_eq
    tgt_eq := Subtype.ext eP.tgt_eq }

private theorem mem_sheavesOnSite_of_weakEquivalence
    (J : GrothendieckTopology C)
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {F G : Cᵒᵖ ⥤ SSet.{u}} (hF : BifibrantFor I F) (hG : BifibrantFor I G)
    (f : F ⟶ G) (hf : diagramWeakEquivalences Cᵒᵖ SSet.{u} f)
    (hF_sh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I F hF) ∈
      (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌)) :
    (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I G hG) ∈
      (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌) := by
  have : (presheaves (nerve C)).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : IsIso (SSet.HomotopyCategory.homMk
      ((strictBifibrantEdge I hF hG f).map (injectivePresheafComparison C I hIcof hIw))) :=
    isIso_strictBifibrantEdge_of_weakEquivalence I hIcof hIw hF hG f hf
  have hIso := asIso (SSet.HomotopyCategory.homMk
    ((strictBifibrantEdge I hF hG f).map (injectivePresheafComparison C I hIcof hIw)))
  exact (mem_fullSubcategory_obj_zero _ _).2
    (isLocal_of_iso hIso ((mem_fullSubcategory_obj_zero _ _).1 hF_sh))

private theorem isFinal_of_weakEquivalence_from_final
    (J : GrothendieckTopology C)
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {F G : Cᵒᵖ ⥤ SSet.{u}} (hF : BifibrantFor I F) (hG : BifibrantFor I G)
    (f : F ⟶ G) (hf : diagramWeakEquivalences Cᵒᵖ SSet.{u} f)
    (hF_sh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I F hF) ∈
      (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌))
    (hG_sh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I G hG) ∈
      (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌))
    (hF_fin : IsFinal (siteSheafTopos J) ⟨_, hF_sh⟩) :
    IsFinal (siteSheafTopos J) ⟨_, hG_sh⟩ := by
  have : (presheaves (nerve C)).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (siteSheafTopos J).Quasicategory := fullSubcategory_quasicategory _
  have : IsIso (SSet.HomotopyCategory.homMk
      ((strictBifibrantEdge I hF hG f).map (injectivePresheafComparison C I hIcof hIw))) :=
    isIso_strictBifibrantEdge_of_weakEquivalence I hIcof hIw hF hG f hf
  have hIsoP := asIso (SSet.HomotopyCategory.homMk
    ((strictBifibrantEdge I hF hG f).map (injectivePresheafComparison C I hIcof hIw)))
  have hff : SimplicialMap.IsFullyFaithful (sheavesOnSite (nerveTopology J)).ι := by
    have heq : sheavesOnSite (nerveTopology J) = siteSheaves (nerveTopology J) :=
      (siteSheaves_eq_sheavesOnSite (nerveTopology J)).symm
    have hCast : ∀ (U : Subcomplex (presheaves (nerve C))),
        U = siteSheaves (nerveTopology J) → SimplicialMap.IsFullyFaithful U.ι := by
      rintro _ rfl
      exact isFullyFaithful_fullSubcategory_ι _
    exact hCast _ heq
  let hIsoP' :
      (mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι).obj
        (HomotopyCategory.mk (⟨_, hF_sh⟩ : (siteSheafTopos J) _⦋0⦌)) ≅
      (mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι).obj
        (HomotopyCategory.mk (⟨_, hG_sh⟩ : (siteSheafTopos J) _⦋0⦌)) := hIsoP
  let hIsoSh :
      HomotopyCategory.mk (⟨_, hF_sh⟩ : (siteSheafTopos J) _⦋0⦌) ≅
      HomotopyCategory.mk (⟨_, hG_sh⟩ : (siteSheafTopos J) _⦋0⦌) :=
    hff.ordinary.some.preimageIso hIsoP'
  rw [← isTruncatedObject_neg_two_iff_isFinal] at hF_fin ⊢
  exact (isTruncatedObject_iff_of_iso hIsoSh (-2)).1 hF_fin

/-- Helper: pointwise weak equivalence `w : D_n(R) ⟶ pullback q q` via `FibrantCospanResolution`
and `fibration_doldKanSSetMap_of_pos_surjective`. -/
private theorem weakEquivalence_loopComparison
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A) (n : ℕ)
    (hPresLim : PreservesLimitsOfShape WalkingCospan (doldKanPresheafFunctor (C := C)))
    (hEvalIso : ∀ (K : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) (c : C),
      (doldKanPresheaf K).obj (op c) ≅
        doldKanSSet ((((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op c)).mapHomologicalComplex _).obj K))
    (hEvalIso_nat : ∀ {K L : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ} (φ : K ⟶ L) (c : C),
      (doldKanPresheafMap φ).app (op c) ≫ (hEvalIso L c).hom =
        (hEvalIso K c).hom ≫
          doldKanSSetMap ((((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op c)).mapHomologicalComplex _).map φ))
    {incl : truncatedResolutionChain R n ⟶ pathComplex (truncatedResolutionChain R (n + 1))}
    (hpb_ch : IsPullback incl (0 : truncatedResolutionChain R n ⟶ 0)
      (pathComplexProj (truncatedResolutionChain R (n + 1)))
      (0 : (0 : ChainComplex (CategoryTheory.Sheaf J AddCommGrpCat.{u}) ℕ) ⟶
        truncatedResolutionChain R (n + 1)))
    {Ff Pf : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
    (j : doldKanResolutionPresheaf J R (n + 1) ⟶ Ff)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j)
    (u : doldKanPresheaf (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
      (pathComplex (truncatedResolutionChain R (n + 1)))) ⟶ Pf)
    (hu_weq : diagramWeakEquivalences Cᵒᵖ SSet.{u} u)
    (hzPu_weq : diagramWeakEquivalences Cᵒᵖ SSet.{u} (doldKanPresheafZeroMap _ ≫ u))
    (q : Pf ⟶ Ff) (hq_fib : letI := I; Fibration q)
    (hfac : u ≫ q = doldKanPresheafMap
      (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
        (pathComplexProj (truncatedResolutionChain R (n + 1)))) ≫ j)
    (w : doldKanResolutionPresheaf J R n ⟶ pullback q q)
    (hw_fst : w ≫ pullback.fst q q = doldKanPresheafMap
      (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map incl) ≫ u)
    (hw_snd : w ≫ pullback.snd q q = isTerminal_terminalSimplicialPresheaf.from _ ≫
      doldKanPresheafZeroMap _ ≫ u) :
    diagramWeakEquivalences Cᵒᵖ SSet.{u} w := by
  let iF := sheafToPresheaf J AddCommGrpCat.{u}
  let T := truncatedResolutionChain R (n + 1)
  let KT := (iF.mapHomologicalComplex (ComplexShape.down ℕ)).obj T
  let KPT := (iF.mapHomologicalComplex (ComplexShape.down ℕ)).obj (pathComplex T)
  let q₀ : doldKanPresheaf KPT ⟶ doldKanPresheaf KT :=
    doldKanPresheafMap ((iF.mapHomologicalComplex (ComplexShape.down ℕ)).map (pathComplexProj T))
  let i_incl : doldKanResolutionPresheaf J R n ⟶ doldKanPresheaf KPT :=
    doldKanPresheafMap ((iF.mapHomologicalComplex (ComplexShape.down ℕ)).map incl)
  let toTerm : doldKanResolutionPresheaf J R n ⟶ terminalSimplicialPresheaf C :=
    isTerminal_terminalSimplicialPresheaf.from _
  rintro ⟨c⟩
  have hpb_pr : IsPullback i_incl toTerm q₀ (doldKanPresheafZeroMap KT) := by
    have hpb1 := (iF.mapHomologicalComplex (ComplexShape.down ℕ)).map_isPullback hpb_ch
    have hpb2 := doldKanPresheafFunctor.map_isPullback hpb1
    have hZeroTerm : IsTerminal (doldKanPresheaf ((iF.mapHomologicalComplex _).obj
        (0 : ChainComplex (CategoryTheory.Sheaf J AddCommGrpCat.{u}) ℕ))) := by
      let Z0 := (iF.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (0 : ChainComplex (CategoryTheory.Sheaf J AddCommGrpCat.{u}) ℕ)
      have hz : IsZero Z0 :=
        (iF.mapHomologicalComplex (ComplexShape.down ℕ)).map_isZero (Limits.isZero_zero _)
      refine IsTerminal.ofUniqueHom (fun F ↦ isTerminal_terminalSimplicialPresheaf.from F ≫
          doldKanPresheafZeroMap Z0) (fun F f ↦ ?_)
      apply NatTrans.ext; funext W; apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext
      intro x
      have hzΓ : IsZero ((Abelian.DoldKan.Γ.obj Z0).obj Δ) := by
        refine (Limits.IsZero.iff_id_eq_zero _).2 ?_
        have h0id : (𝟙 Z0 : Z0 ⟶ Z0) = 0 := hz.eq_of_src _ _
        have hmap0 : (Abelian.DoldKan.Γ.map (0 : Z0 ⟶ Z0)).app Δ = 0 := by
          apply (AlgebraicTopology.DoldKan.Γ₀.splitting Z0).hom_ext'
          intro A
          change ((AlgebraicTopology.DoldKan.Γ₀.splitting Z0).cofan Δ).inj A ≫
              (AlgebraicTopology.DoldKan.Γ₀.splitting Z0).desc Δ _ = _
          rw [(AlgebraicTopology.DoldKan.Γ₀.splitting Z0).ι_desc, HomologicalComplex.zero_f,
            zero_comp, comp_zero]
        have h1 := NatTrans.congr_app (Abelian.DoldKan.Γ.map_id Z0) Δ
        rw [h0id, hmap0] at h1
        exact h1.symm
      have hzΔ : IsZero (((Abelian.DoldKan.Γ.obj Z0).obj Δ).obj W) :=
        ((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj W).map_isZero hzΓ
      have hsub : Subsingleton (((Abelian.DoldKan.Γ.obj Z0).obj Δ).obj W) :=
        AddCommGrpCat.isZero_iff_subsingleton.1 hzΔ
      exact @Subsingleton.elim _ hsub _ _
    let eZ : doldKanPresheaf ((iF.mapHomologicalComplex _).obj
        (0 : ChainComplex (CategoryTheory.Sheaf J AddCommGrpCat.{u}) ℕ)) ≅
        terminalSimplicialPresheaf C :=
      hZeroTerm.uniqueUpToIso isTerminal_terminalSimplicialPresheaf
    have h1 : doldKanPresheafFunctor.map ((iF.mapHomologicalComplex _).map
        (0 : truncatedResolutionChain R n ⟶ 0)) ≫ eZ.hom = toTerm :=
      isTerminal_terminalSimplicialPresheaf.hom_ext _ _
    have h2 : doldKanPresheafFunctor.map ((iF.mapHomologicalComplex _).map
        (0 : 0 ⟶ T)) = eZ.hom ≫ doldKanPresheafZeroMap KT := by
      have h2' : eZ.inv ≫ doldKanPresheafFunctor.map ((iF.mapHomologicalComplex _).map
          (0 : 0 ⟶ T)) = doldKanPresheafZeroMap KT := by
        rw [Functor.map_zero]
        change eZ.inv ≫ doldKanPresheafMap 0 = _
        rw [doldKanPresheafMap_zero, ← Category.assoc]
        have : eZ.inv ≫ isTerminal_terminalSimplicialPresheaf.from _ = 𝟙 _ :=
          isTerminal_terminalSimplicialPresheaf.hom_ext _ _
        rw [this, Category.id_comp]
      rw [← h2', Iso.hom_inv_id_assoc]
    exact hpb2.of_iso (Iso.refl _) (Iso.refl _) eZ (Iso.refl _)
      (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl)
      (by rw [Iso.refl_hom, Category.id_comp]; exact h1)
      (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl)
      (by rw [Iso.refl_hom, Category.comp_id]; exact h2)
  have hpb_c := ((evaluation Cᵒᵖ SSet.{u}).obj (op c)).map_isPullback hpb_pr
  have hq0_fib : HomotopicalAlgebra.Fibration (q₀.app (op c)) := by
    let G : CategoryTheory.Sheaf J AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
      iF ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op c)
    have hfib_dk : HomotopicalAlgebra.Fibration (doldKanSSetMap
        ((G.mapHomologicalComplex (ComplexShape.down ℕ)).map (pathComplexProj T))) := by
      apply fibration_doldKanSSetMap_of_pos_surjective
      intro k
      have hse : SplitEpi (((G.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (pathComplexProj T)).f (k + 1)) := (pathComplexProj_splitEpi_succ T k).map G
      exact (AddCommGrpCat.epi_iff_surjective _).1 hse.epi
    have hnat := hEvalIso_nat ((iF.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (pathComplexProj T)) c
    have hq0_eq : q₀.app (op c) = (hEvalIso KPT c).hom ≫
        doldKanSSetMap ((G.mapHomologicalComplex (ComplexShape.down ℕ)).map (pathComplexProj T)) ≫
        (hEvalIso KT c).inv := by
      change (doldKanPresheafMap ((iF.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (pathComplexProj T))).app (op c) = _
      rw [← Category.assoc]
      change _ = ((hEvalIso KPT c).hom ≫ doldKanSSetMap
        ((((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op c)).mapHomologicalComplex _).map
          ((iF.mapHomologicalComplex _).map (pathComplexProj T)))) ≫ (hEvalIso KT c).inv
      rw [← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hq0_eq]
    infer_instance
  let R_c : FibrantCospanResolution (q₀.app (op c)) ((doldKanPresheafZeroMap KT).app (op c)) :=
    { base := Ff.obj (op c)
      left := Pf.obj (op c)
      right := Pf.obj (op c)
      f := q.app (op c)
      g := q.app (op c)
      k := j.app (op c)
      i := u.app (op c)
      j := (doldKanPresheafZeroMap KPT ≫ u).app (op c)
      i_f := NatTrans.congr_app hfac (op c)
      j_g := by
        change ((doldKanPresheafZeroMap KPT).app (op c) ≫ u.app (op c)) ≫ q.app (op c) = _
        rw [Category.assoc]
        have hfac_c : u.app (op c) ≫ q.app (op c) = q₀.app (op c) ≫ j.app (op c) :=
          NatTrans.congr_app hfac (op c)
        rw [hfac_c, ← Category.assoc]
        exact congrArg (· ≫ j.app (op c)) (NatTrans.congr_app (doldKanPresheafZeroMap_comp _) (op c))
      fibrant_base := (kanQuillen_isFibrant_iff_kanComplex _).2
        (pointwise_kanComplex_of_bifibrantFor I hIcof hIw hFf (op c))
      fibration_f := pointwise_fibration_of_injectiveFibration I hIcof hIw hq_fib (op c)
      fibration_g := pointwise_fibration_of_injectiveFibration I hIcof hIw hq_fib (op c)
      weakEquivalence_k := ⟨hj (op c)⟩
      weakEquivalence_i := ⟨hu_weq (op c)⟩
      weakEquivalence_j := ⟨hzPu_weq (op c)⟩ }
  have : HomotopicalAlgebra.Fibration (((evaluation Cᵒᵖ SSet.{u}).obj (op c)).map q₀) := hq0_fib
  have hhp : IsHomotopyPullback hpb_c.toCommSq :=
    isHomotopyPullback_of_isPullback hpb_c (Or.inr KanModelStructure.rightProper)
  have hcomp_weq : WeakEquivalence (R_c.comparison hpb_c.toCommSq) :=
    (isHomotopyPullback_iff hpb_c.toCommSq R_c).1 hhp
  let ePb : (pullback q q).obj (op c) ≅ pullback (q.app (op c)) (q.app (op c)) :=
    Limits.PreservesPullback.iso ((evaluation Cᵒᵖ SSet.{u}).obj (op c)) q q
  have hw_eq : w.app (op c) ≫ ePb.hom = R_c.comparison hpb_c.toCommSq := by
    have hfst : ePb.hom ≫ pullback.fst (q.app (op c)) (q.app (op c)) =
        (pullback.fst q q).app (op c) :=
      Limits.PreservesPullback.iso_hom_fst ((evaluation Cᵒᵖ SSet.{u}).obj (op c)) q q
    have hsnd : ePb.hom ≫ pullback.snd (q.app (op c)) (q.app (op c)) =
        (pullback.snd q q).app (op c) :=
      Limits.PreservesPullback.iso_hom_snd ((evaluation Cᵒᵖ SSet.{u}).obj (op c)) q q
    apply pullback.hom_ext
    · rw [Category.assoc, hfst, FibrantCospanResolution.comparison_fst]
      exact NatTrans.congr_app hw_fst (op c)
    · rw [Category.assoc, hsnd, FibrantCospanResolution.comparison_snd]
      change (w ≫ pullback.snd q q).app (op c) =
        toTerm.app (op c) ≫ (doldKanPresheafZeroMap KPT ≫ u).app (op c)
      rw [hw_snd]
      rfl
  have hw_c : WeakEquivalence (w.app (op c)) := by
    have hcomp' : WeakEquivalence (w.app (op c) ≫ ePb.hom) := hw_eq.symm ▸ hcomp_weq
    exact (weakEquivalence_postcomp_iff _ ePb.hom).1 hcomp'
  exact hw_c.mem

/-- **HTT Remark 7.2.2.17, Clause (2) core (inductive Eilenberg–MacLane proof):**
For every `n : ℕ` and every `I`-bifibrant replacement `j : doldKanResolutionPresheaf J R n ⟶ Ff`,
the canonical basepoint `p_n : 1_X ⟶ θ(Ff)` in `X = Shv(N(C))` is an Eilenberg–MacLane object of
degree `n`. -/
private theorem isEilenbergMacLaneObject_doldKanResolutionBasepoint_core
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A)
    (hTerm_bif : BifibrantFor I (terminalSimplicialPresheaf C))
    (hTerm_sh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
      (strictBifibrantVertex I (terminalSimplicialPresheaf C) hTerm_bif) ∈
      (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌))
    (hTerm_fin : IsFinal (siteSheafTopos J) ⟨_, hTerm_sh⟩)
    (hPresLim : PreservesLimitsOfShape WalkingCospan (doldKanPresheafFunctor (C := C)))
    (hEvalIso : ∀ (K : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) (c : C),
      (doldKanPresheaf K).obj (op c) ≅
        doldKanSSet ((((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op c)).mapHomologicalComplex _).obj K))
    (hEvalIso_nat : ∀ {K L : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ} (φ : K ⟶ L) (c : C),
      (doldKanPresheafMap φ).app (op c) ≫ (hEvalIso L c).hom =
        (hEvalIso K c).hom ≫
          doldKanSSetMap ((((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op c)).mapHomologicalComplex _).map φ))
    (hLoopPb : ∀ (n : ℕ), ∃ (incl : truncatedResolutionChain R n ⟶
        pathComplex (truncatedResolutionChain R (n + 1))),
      IsPullback incl (0 : truncatedResolutionChain R n ⟶ 0)
        (pathComplexProj (truncatedResolutionChain R (n + 1)))
        (0 : (0 : ChainComplex (CategoryTheory.Sheaf J AddCommGrpCat.{u}) ℕ) ⟶
          truncatedResolutionChain R (n + 1)))
    (hMem : ∀ (n : ℕ) {Ff : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
      (j : doldKanResolutionPresheaf J R n ⟶ Ff),
      diagramWeakEquivalences Cᵒᵖ SSet.{u} j →
      (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I Ff hFf) ∈
        (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌))
    (hLocalLifts : ∀ (n : ℕ) {Ff Pf : Cᵒᵖ ⥤ SSet.{u}}, BifibrantFor I Ff →
      ∀ (j : doldKanResolutionPresheaf J R (n + 1) ⟶ Ff),
      diagramWeakEquivalences Cᵒᵖ SSet.{u} j →
      ∀ (u : doldKanPresheaf (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
        (pathComplex (truncatedResolutionChain R (n + 1)))) ⟶ Pf)
      (q : Pf ⟶ Ff), (letI := I; Fibration q) →
      u ≫ q = doldKanPresheafMap
        (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
          (pathComplexProj (truncatedResolutionChain R (n + 1)))) ≫ j →
      HasLocalZeroLifts J q)
    (hStrictPb : ∀ {P A' B' S' : Cᵒᵖ ⥤ SSet.{u}}
      (hP : BifibrantFor I P) (hA' : BifibrantFor I A')
      (hB' : BifibrantFor I B') (hS' : BifibrantFor I S')
      (fst : P ⟶ A') (snd : P ⟶ B') (f : A' ⟶ S') (g : B' ⟶ S'),
      IsPullback fst snd f g → (letI := I; Fibration g) →
      ∀ (hP_sh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I P hP) ∈
          (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌))
        (hA'_sh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I A' hA') ∈
          (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌))
        (hB'_sh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I B' hB') ∈
          (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌))
        (hS'_sh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I S' hS') ∈
          (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌)),
      ∃ (sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ siteSheafTopos J),
        IsPullbackSquare sq ∧
        IsSquareWithSides sq
          (siteSheafEdge J I hIcof hIw hP hA' hP_sh hA'_sh fst)
          (siteSheafEdge J I hIcof hIw hP hB' hP_sh hB'_sh snd)
          (siteSheafEdge J I hIcof hIw hA' hS' hA'_sh hS'_sh f)
          (siteSheafEdge J I hIcof hIw hB' hS' hB'_sh hS'_sh g)) :
    ∀ (n : ℕ) {Ff : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
      (j : doldKanResolutionPresheaf J R n ⟶ Ff)
      (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j),
      letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
      IsEilenbergMacLaneObject n (arrowVertexOfEdge
        (siteSheafEdge J I hIcof hIw hTerm_bif hFf hTerm_sh (hMem n hFf j hj)
          (doldKanPresheafZeroMap _ ≫ j))) := by
  let θ := injectivePresheafComparison C I hIcof hIw
  let iF := sheafToPresheaf J AddCommGrpCat.{u}
  have : (presheaves (nerve C)).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (siteSheafTopos J).Quasicategory := fullSubcategory_quasicategory _
  intro n
  induction n with
  | zero =>
    intro Ff hFf j hj
    rw [(isInfinityTopos_siteSheafTopos J).connectivityAmbient.isEilenbergMacLaneObject_zero_iff]
    refine ⟨?_, ?_⟩
    · rw [LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero]
      exact hTerm_fin
    · simp only [LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one]
      apply IsTruncatedObject.of_fullSubcategory
      change IsTruncatedObject 0 (θ.app (op ⦋0⦌) (strictBifibrantVertex I Ff hFf))
      let g : (SSet.uliftFunctor.{u + 1, u}).obj (nerve C).op ⟶ spaces.{u} :=
        (functionSpaceVertexEquiv _ _).symm (θ.app (op ⦋0⦌) (strictBifibrantVertex I Ff hFf))
      have hg : functionSpaceVertexEquiv _ _ g = θ.app (op ⦋0⦌) (strictBifibrantVertex I Ff hFf) :=
        Equiv.apply_symm_apply _ _
      rw [← hg]
      refine isTruncatedObject_functionSpaceVertexEquiv g fun v ↦ ?_
      obtain ⟨c₀, hc₀⟩ : ∃ c₀ : (nerve C) _⦋0⦌, v = ULift.up (SSet.opObjEquiv.symm c₀) :=
        ⟨SSet.opObjEquiv v.down, by cases v; simp⟩
      subst hc₀
      have hc₀_eq : c₀ = nerveObj (c₀.obj 0) := ComposableArrows.ext₀ rfl
      rw [hc₀_eq]
      let c : C := c₀.obj 0
      have hVal : (presheaves.kanValue (θ.app (op ⦋0⦌) (strictBifibrantVertex I Ff hFf))
          (nerveObj c)).obj = Ff.obj (op c) :=
        kanValue_injectivePresheafComparison_obj I hIcof hIw _ c
      have hEqV : g.app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm (nerveObj c))) =
          spaces.ofKan (presheaves.kanValue (θ.app (op ⦋0⦌) (strictBifibrantVertex I Ff hFf))
            (nerveObj c)) :=
        (spaces.ofKan_vertexEquiv _).symm
      rw [hEqV]
      let Kc : ChainComplex AddCommGrpCat.{u} ℕ :=
        (((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op c)).mapHomologicalComplex _).obj
          ((iF.mapHomologicalComplex _).obj (truncatedResolutionChain R 0))
      have : (doldKanSSet Kc).KanComplex := kanComplex_doldKanSSet Kc
      let K_kan : KanCat.{u} := KanCat.of (doldKanSSet Kc)
      let f_kan : K_kan ⟶ presheaves.kanValue (θ.app (op ⦋0⦌) (strictBifibrantVertex I Ff hFf))
          (nerveObj c) :=
        ObjectProperty.homMk ((hEvalIso _ c).inv ≫ j.app (op c) ≫ eqToHom hVal.symm)
      have hf_weq : simplicialGeometricWeakEquivalences f_kan.hom :=
        MorphismProperty.comp_mem _ _ _
          (simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance)
          (MorphismProperty.comp_mem _ _ _ (hj (op c))
            (simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance))
      have : IsIso (SSet.HomotopyCategory.homMk (spacesEdgeOfHom f_kan)) :=
        (isIso_homMk_spacesEdgeOfHom_iff f_kan).2 hf_weq
      refine (isTruncatedObject_iff_of_iso
        (asIso (SSet.HomotopyCategory.homMk (spacesEdgeOfHom f_kan))).symm 0).2 ?_
      have hKc_zero : ∀ k : ℕ, IsZero (Kc.X (k + 1)) := fun k ↦ by
        have hzero : IsZero ((truncatedResolutionChain R 0).X (k + 1)) := by
          change IsZero (if k + 1 ≤ 0 then R.cocomplex.X (0 - (k + 1)) else 0)
          rw [ite_eq_right (fun h ↦ False.elim (Nat.not_succ_le_zero k h))]
          exact Limits.isZero_zero _
        exact ((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op c)).map_isZero (iF.map_isZero hzero)
      have hKc_tr : IsHomotopyTruncated (0 : ℤ) (doldKanSSet Kc) := by
        refine isHomotopyTruncated_doldKanSSet_of_vanishing_homology Kc 0 fun m hm ↦ ?_
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
        exact isZero_homology_of_isZero_X Kc (k + 1) (hKc_zero k)
      exact (isTruncatedObject_spaces_iff 0 (doldKanSSet Kc)).2 hKc_tr
  | succ n ih =>
    intro Ff hFf j hj
    let T := truncatedResolutionChain R (n + 1)
    let KT := (iF.mapHomologicalComplex (ComplexShape.down ℕ)).obj T
    let KPT := (iF.mapHomologicalComplex (ComplexShape.down ℕ)).obj (pathComplex T)
    let q₀ : doldKanPresheaf KPT ⟶ doldKanPresheaf KT :=
      doldKanPresheafMap ((iF.mapHomologicalComplex (ComplexShape.down ℕ)).map (pathComplexProj T))
    let _ : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := I
    let fac := MorphismProperty.factorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u}))
      (fibrations (Cᵒᵖ ⥤ SSet.{u})) (q₀ ≫ j)
    let Pf : Cᵒᵖ ⥤ SSet.{u} := fac.Z
    let u : doldKanPresheaf KPT ⟶ Pf := fac.i
    let q : Pf ⟶ Ff := fac.p
    have hu_weq : diagramWeakEquivalences Cᵒᵖ SSet.{u} u := by
      have hw : weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) u := fac.hi.2
      rwa [hIw] at hw
    have hq_fib : Fibration q := ⟨fac.hp⟩
    have hfac : u ≫ q = q₀ ≫ j := fac.fac
    have hPf_fib : IsFibrant Pf := by
      have := hFf.2
      have := hq_fib
      rw [isFibrant_iff]
      have hterm : terminal.from Pf = q ≫ terminal.from Ff := terminal.hom_ext _ _
      rw [hterm]
      infer_instance
    have hPf_cof : IsCofibrant Pf := by
      rw [isCofibrant_iff, cofibration_iff, hIcof]
      intro W; exact (cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)
    have hPf : BifibrantFor I Pf := ⟨hPf_cof, hPf_fib⟩
    let zP : terminalSimplicialPresheaf C ⟶ doldKanPresheaf KPT := doldKanPresheafZeroMap KPT
    have hzP_weq : diagramWeakEquivalences Cᵒᵖ SSet.{u} zP := by
      rintro ⟨c⟩
      let KPTc : ChainComplex AddCommGrpCat.{u} ℕ :=
        (((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op c)).mapHomologicalComplex _).obj KPT
      have : (doldKanSSet KPTc).KanComplex := kanComplex_doldKanSSet KPTc
      let PT_kan : KanCat.{u} := KanCat.of (doldKanSSet KPTc)
      have hAcyc : ∀ m : ℕ, IsZero (KPTc.homology m) := fun m ↦ by
        let G : CategoryTheory.Sheaf J AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
          iF ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op c)
        have hcomp : KPTc = (G.mapHomologicalComplex (ComplexShape.down ℕ)).obj (pathComplex T) := rfl
        rw [hcomp]
        have hh := (G.mapHomotopy (pathComplexContraction T)).homologyMap_eq m
        have hmid : (G.mapHomologicalComplex (ComplexShape.down ℕ)).map (𝟙 (pathComplex T)) = 𝟙 _ :=
          (G.mapHomologicalComplex (ComplexShape.down ℕ)).map_id _
        have hm0 : (G.mapHomologicalComplex (ComplexShape.down ℕ)).map (0 : pathComplex T ⟶ pathComplex T) = 0 :=
          (G.mapHomologicalComplex (ComplexShape.down ℕ)).map_zero _ _
        rw [hmid, hm0, HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] at hh
        exact (Limits.IsZero.iff_id_eq_zero _).2 hh
      have hContr : IsHomotopyTruncated (-2 : ℤ) (doldKanSSet KPTc) :=
        isHomotopyTruncated_neg_two_doldKanSSet_of_acyclic KPTc hAcyc
      have hPT_final : IsFinal spaces.{u} (spaces.ofKan PT_kan) :=
        (isTruncatedObject_neg_two_iff_isFinal _).1 ((isTruncatedObject_spaces_iff (-2) _).2 hContr)
      let eTerm : onePointSpace.{u}.obj ≅ (terminalSimplicialPresheaf C).obj (op c) :=
        (Functor.isTerminalConst _ Types.isTerminalPUnit).uniqueUpToIso
          (isTerminal_terminalSimplicialPresheaf.isTerminalObj ((evaluation Cᵒᵖ SSet.{u}).obj (op c)) _)
      let a_kan : onePointSpace.{u} ⟶ PT_kan :=
        ObjectProperty.homMk (eTerm.hom ≫ zP.app (op c) ≫ (hEvalIso KPT c).hom)
      have ha_iso : IsIso (SSet.HomotopyCategory.homMk (spacesEdgeOfHom a_kan)) := by
        let t1 : IsTerminal (SSet.HomotopyCategory.mk (spaces.ofKan onePointSpace.{u})) :=
          (((isTruncatedObject_neg_two_iff_isHFinal _).1
            ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_onePointSpace)).isTerminal_homotopyCategory).some
        let t2 : IsTerminal (SSet.HomotopyCategory.mk (spaces.ofKan PT_kan)) :=
          (((isTruncatedObject_neg_two_iff_isHFinal _).1
            ((isTruncatedObject_neg_two_iff_isFinal _).2 hPT_final)).isTerminal_homotopyCategory).some
        have heq : SSet.HomotopyCategory.homMk (spacesEdgeOfHom a_kan) = (t1.uniqueUpToIso t2).hom :=
          t2.hom_ext _ _
        rw [heq]; infer_instance
      have ha_weq : simplicialGeometricWeakEquivalences a_kan.hom :=
        (isIso_homMk_spacesEdgeOfHom_iff a_kan).1 ha_iso
      have hzP_eq : zP.app (op c) = eTerm.inv ≫ a_kan.hom ≫ (hEvalIso KPT c).inv := by
        simp [a_kan, Category.assoc]
      rw [hzP_eq]
      exact MorphismProperty.comp_mem _ _ _
        (simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance)
        (MorphismProperty.comp_mem _ _ _ ha_weq
          (simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance))
    have hzPu_weq : diagramWeakEquivalences Cᵒᵖ SSet.{u} (zP ≫ u) :=
      fun W ↦ MorphismProperty.comp_mem _ _ _ (hzP_weq W) (hu_weq W)
    have hPf_sh := mem_sheavesOnSite_of_weakEquivalence J I hIcof hIw hTerm_bif hPf (zP ≫ u)
      hzPu_weq hTerm_sh
    have hPf_fin : IsFinal (siteSheafTopos J) ⟨_, hPf_sh⟩ :=
      isFinal_of_weakEquivalence_from_final J I hIcof hIw hTerm_bif hPf (zP ≫ u) hzPu_weq
        hTerm_sh hPf_sh hTerm_fin
    have hFf_sh := hMem (n + 1) hFf j hj
    let q_sh := siteSheafEdge J I hIcof hIw hPf hFf hPf_sh hFf_sh q
    have hq_eff : IsEffectiveEpimorphism q_sh := by
      apply SiteSheaves.isEffectiveEpimorphism_of_isLocallySurjective
      have hLoc := hLocalLifts n hFf j hj u q hq_fib hfac
      let s_q := strictBifibrantArrow I hPf hFf q
      have hfib_c : ∀ c : C, Fibration ((edgePresheafMap I s_q).app (op c)) := fun c ↦ by
        rw [edgePresheafMap_strictBifibrantArrow]
        exact pointwise_fibration_of_injectiveFibration I hIcof hIw hq_fib (op c)
      have hLoc' : HasLocalZeroLifts J (edgePresheafMap I s_q) := by
        rwa [edgePresheafMap_strictBifibrantArrow]
      have hLS := (hasLocalZeroLifts_iff_isLocallySurjective I hIcof hIw J s_q hfib_c).1 hLoc'
      have hEdge_eq : (q_sh.map (sheavesOnSite (nerveTopology J)).ι).edge =
          (edgeOfMap (s_q ≫ θ)).edge := by
        rw [Edge.map_edge]
        change (θ.app (op ⦋1⦌)) (SSet.yonedaEquiv s_q) = SSet.yonedaEquiv (s_q ≫ θ)
        rw [← SSet.yonedaEquiv_comp]
      have hLS_eq : ∀ {x₁ y₁ x₂ y₂ : (presheaves (nerve C)) _⦋0⦌}
          (e₁ : (presheaves (nerve C)).Edge x₁ y₁) (e₂ : (presheaves (nerve C)).Edge x₂ y₂),
          e₁.edge = e₂.edge → SiteSheaves.IsLocallySurjective (nerveTopology J) e₂ →
            SiteSheaves.IsLocallySurjective (nerveTopology J) e₁ := by
        intro x₁ y₁ x₂ y₂ e₁ e₂ heq h2
        have hx : x₁ = x₂ := by rw [← e₁.src_eq, heq, e₂.src_eq]
        have hy : y₁ = y₂ := by rw [← e₁.tgt_eq, heq, e₂.tgt_eq]
        subst hx; subst hy
        have : e₁ = e₂ := SSet.Edge.ext heq
        rwa [this]
      exact hLS_eq _ _ hEdge_eq hLS
    let L' : Cᵒᵖ ⥤ SSet.{u} := pullback q q
    have hL'_fib : IsFibrant L' := by
      have := hPf_fib
      have := hq_fib
      have : Fibration (pullback.fst q q) := inferInstance
      rw [isFibrant_iff]
      have hterm : terminal.from L' = pullback.fst q q ≫ terminal.from Pf := terminal.hom_ext _ _
      rw [hterm]
      infer_instance
    have hL'_cof : IsCofibrant L' := by
      rw [isCofibrant_iff, cofibration_iff, hIcof]
      intro W; exact (cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)
    have hL' : BifibrantFor I L' := ⟨hL'_cof, hL'_fib⟩
    obtain ⟨incl, hpb_ch⟩ := hLoopPb n
    let i_incl : doldKanResolutionPresheaf J R n ⟶ doldKanPresheaf KPT :=
      doldKanPresheafMap ((iF.mapHomologicalComplex (ComplexShape.down ℕ)).map incl)
    let toTerm : doldKanResolutionPresheaf J R n ⟶ terminalSimplicialPresheaf C :=
      isTerminal_terminalSimplicialPresheaf.from _
    have hi_q0 : i_incl ≫ q₀ = toTerm ≫ doldKanPresheafZeroMap KT := by
      have h0 : incl ≫ pathComplexProj T = 0 := by simpa using hpb_ch.w
      calc i_incl ≫ q₀
          = doldKanPresheafMap ((iF.mapHomologicalComplex _).map (incl ≫ pathComplexProj T)) := by
              change doldKanPresheafFunctor.map _ ≫ doldKanPresheafFunctor.map _ =
                doldKanPresheafFunctor.map _
              rw [← doldKanPresheafFunctor.map_comp, ← Functor.map_comp]
        _ = doldKanPresheafMap (0 : _ ⟶ KT) := by rw [h0, Functor.map_zero]
        _ = toTerm ≫ doldKanPresheafZeroMap KT := doldKanPresheafMap_zero _ _
    let w : doldKanResolutionPresheaf J R n ⟶ L' :=
      pullback.lift (i_incl ≫ u) (toTerm ≫ zP ≫ u) (by
        rw [Category.assoc, hfac, ← Category.assoc, hi_q0, Category.assoc,
          Category.assoc, Category.assoc, hfac, ← Category.assoc zP,
          doldKanPresheafZeroMap_comp])
    have hw_weq : diagramWeakEquivalences Cᵒᵖ SSet.{u} w :=
      weakEquivalence_loopComparison J I hIcof hIw R n hPresLim hEvalIso hEvalIso_nat hpb_ch
        hFf j hj u hu_weq hzPu_weq q hq_fib hfac w (pullback.lift_fst _ _ _)
        (pullback.lift_snd _ _ _)
    have hL'_sh := hMem n hL' w hw_weq
    have hL'_em := ih hL' w hw_weq
    have hL'_tr_conn : IsTruncatedObject (C := siteSheafTopos J) (n : ℤ)
          (⟨θ.app (op ⦋0⦌) (strictBifibrantVertex I L' hL'), hL'_sh⟩ : (siteSheafTopos J) _⦋0⦌) ∧
        IsNConnectiveObject (C := siteSheafTopos J) ((n : WithTop ℕ) : WithBot (WithTop ℕ))
          (⟨θ.app (op ⦋0⦌) (strictBifibrantVertex I L' hL'), hL'_sh⟩ : (siteSheafTopos J) _⦋0⦌) := by
      have h := (isEilenbergMacLaneObject_arrowVertexOfEdge_iff _).1 hL'_em
      exact ⟨h.2.1, h.2.2⟩
    obtain ⟨sq, hsq_pb, hsq_sides⟩ := hStrictPb hL' hPf hPf hFf
      (pullback.fst q q) (pullback.snd q q) q q (IsPullback.of_hasPullback q q) hq_fib
      hL'_sh hPf_sh hPf_sh hFf_sh
    have hq_em : IsEilenbergMacLaneObject (n + 1) (arrowVertexOfEdge q_sh) :=
      ((isInfinityTopos_siteSheafTopos J).isEilenbergMacLaneObject_succ_iff_of_isPullbackSquare
        hPf_fin hq_eff hsq_pb hsq_sides n).2 hL'_tr_conn
    have hq_parts := (isEilenbergMacLaneObject_arrowVertexOfEdge_iff q_sh).1 hq_em
    exact (isEilenbergMacLaneObject_arrowVertexOfEdge_iff _).2 ⟨hTerm_fin, hq_parts.2.1, hq_parts.2.2⟩


/-- **HTT Remark 7.2.2.17, Clause (2) (Eilenberg–MacLane object property):**
For every `n : ℕ` and every `I`-bifibrant replacement `j : doldKanResolutionPresheaf J R n ⟶ Ff`,
the canonical basepoint `p_n : 1_X ⟶ θ(Ff)` in `X = Shv(N(C))` is an Eilenberg–MacLane object of
degree `n`. -/
theorem isEilenbergMacLaneObject_doldKanResolution_fibrantReplacement
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A) (n : ℕ)
    {Ff : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
    (j : doldKanResolutionPresheaf J R n ⟶ Ff)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j) :
    let hTerm_bif := bifibrantFor_terminalSimplicialPresheaf I hIcof
    let hTerm_sh := mem_sheavesOnSite_terminalSimplicialPresheaf J I hIcof hIw
    let hFf_sh := mem_siteSheafTopos_doldKanResolution_fibrantReplacement J I hIcof hIw R n hFf j hj
    IsEilenbergMacLaneObject n
      (arrowVertexOfEdge
        (siteSheafEdge J I hIcof hIw hTerm_bif hFf hTerm_sh hFf_sh (doldKanPresheafZeroMap _ ≫ j))) := by
  let hTerm_bif := bifibrantFor_terminalSimplicialPresheaf I hIcof
  let hTerm_sh := mem_sheavesOnSite_terminalSimplicialPresheaf J I hIcof hIw
  let hTerm_fin : IsFinal (siteSheafTopos J) ⟨_, hTerm_sh⟩ := isFinal_siteTerminalVertex J I hIcof hIw
  have hPresLim : PreservesLimitsOfShape WalkingCospan (doldKanPresheafFunctor (C := C)) :=
    inferInstance
  exact isEilenbergMacLaneObject_doldKanResolutionBasepoint_core J I hIcof hIw R
    hTerm_bif hTerm_sh hTerm_fin hPresLim
    (fun K c ↦ doldKanPresheafObjIso K (op c))
    (fun {K L} φ c ↦ doldKanPresheafObjIso_naturality φ (op c))
    (fun m ↦ ⟨truncatedResolutionLoopIncl R m, isPullback_truncatedResolutionChain_pathComplex R m⟩)
    (fun m {G} hG jG hjG ↦
      mem_siteSheafTopos_doldKanResolution_fibrantReplacement J I hIcof hIw R m hG jG hjG)
    (fun m {G PG} hG jG hjG u q hq hu ↦
      hasLocalZeroLifts_pathComplexFibrantProj J I hIcof hIw R m hG jG hjG u q hq hu)
    (fun {P A B S} hP hA hB hS {fst snd f g} hpb hg hP_sh hA_sh hB_sh hS_sh ↦ by
      obtain ⟨sq, e₁, e₂, e₃, e₄, hPb, hSides, h1, h2, h3, h4⟩ :=
        exists_isPullbackSquare_of_strictBifibrantPullback J I hIcof hIw hP hA hB hS hpb hg
          hP_sh hA_sh hB_sh hS_sh
      have he1 : e₁ = siteSheafEdge J I hIcof hIw hP hA hP_sh hA_sh fst := Edge.ext (Subtype.ext h1)
      have he2 : e₂ = siteSheafEdge J I hIcof hIw hP hB hP_sh hB_sh snd := Edge.ext (Subtype.ext h2)
      have he3 : e₃ = siteSheafEdge J I hIcof hIw hA hS hA_sh hS_sh f := Edge.ext (Subtype.ext h3)
      have he4 : e₄ = siteSheafEdge J I hIcof hIw hB hS hB_sh hS_sh g := Edge.ext (Subtype.ext h4)
      exact ⟨sq, hPb, he1 ▸ he2 ▸ he3 ▸ he4 ▸ hSides⟩)
    n hFf j hj

end ClauseTwoEMCore


section Sec4DPart1

open CategoryTheory.Functor MonoidalClosed AlgebraicTopology.DoldKan LeanFormalizations.Quasicategories

variable {C : Type u} [SmallCategory C]

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory


/-- Functoriality of `truncatedResolutionChain` on morphisms of injective resolutions. -/
private def truncatedResolutionChainMap {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]
    {A B : 𝒜} {RA : InjectiveResolution A} {RB : InjectiveResolution B}
    (φ : RA.cocomplex ⟶ RB.cocomplex) (n : ℕ) :
    truncatedResolutionChain RA n ⟶ truncatedResolutionChain RB n :=
  ChainComplex.ofHom
    (fun k ↦ match k with
      | 0 => HomologicalComplex.cyclesMap φ n
      | k + 1 =>
        if h : k + 1 ≤ n then
          eqToHom (by simp [truncatedResolutionObj, h]) ≫
            φ.f (n - (k + 1)) ≫
            eqToHom (by simp [truncatedResolutionObj, h])
        else 0)
    (fun k ↦ by
      rw [truncatedResolutionChain_d, truncatedResolutionChain_d]
      cases k with
      | zero =>
        dsimp only [truncatedResolutionD]
        by_cases hn : 1 ≤ n
        · simp only [hn, ↓reduceDIte]
          rw [← cancel_mono (RB.cocomplex.iCycles n)]
          simp only [Category.assoc, HomologicalComplex.toCycles_i, HomologicalComplex.cyclesMap_i,
            HomologicalComplex.toCycles_i_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          exact congrArg (eqToHom _ ≫ ·) (φ.comm (n - 1) n)
        · simp [hn]
      | succ k =>
        dsimp only [truncatedResolutionD]
        by_cases hle : k + 2 ≤ n
        · have hk : k + 1 ≤ n := by omega
          simp only [hle, hk, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp]
          rw [reassoc_of% (φ.comm (n - (k + 2)) (n - (k + 1)))]
        · by_cases hk : k + 1 ≤ n <;> simp [hle, hk])

/-! ### Part 1: Strict Path & Loop Spaces on `Cᵒᵖ ⥤ SSet.{u}` via `DiagonalFibration` -/

/-- Evaluation of `X^{Δ[1]}` at vertex `0` (`stdSimplex.δ 1`). -/
private def cotensorEval0SSet (X : SSet.{u}) : (ihom (Δ[1] : SSet.{u})).obj X ⟶ X :=
  CartesianMonoidalCategory.lift
    (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌))
    (𝟙 ((ihom (Δ[1] : SSet.{u})).obj X)) ≫
  (ihom.ev (Δ[1] : SSet.{u})).app X

/-- Evaluation of `X^{Δ[1]}` at vertex `1` (`stdSimplex.δ 0`). -/
private def cotensorEval1SSet (X : SSet.{u}) : (ihom (Δ[1] : SSet.{u})).obj X ⟶ X :=
  CartesianMonoidalCategory.lift
    (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌))
    (𝟙 ((ihom (Δ[1] : SSet.{u})).obj X)) ≫
  (ihom.ev (Δ[1] : SSet.{u})).app X

private theorem cotensorEval0SSet_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    (ihom (Δ[1] : SSet.{u})).map f ≫ cotensorEval0SSet Y = cotensorEval0SSet X ≫ f := by
  dsimp only [cotensorEval0SSet]
  have h1 : (ihom (Δ[1] : SSet.{u})).map f ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) ≫
        ((Δ[1] : SSet.{u}) ◁ (ihom (Δ[1] : SSet.{u})).map f) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, whiskerLeft_fst, SSet.comp_const]
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
        ← Category.assoc, lift_snd, Category.id_comp]
  rw [← Category.assoc, h1, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((ihom.ev (Δ[1] : SSet.{u})).naturality f)

private theorem cotensorEval1SSet_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    (ihom (Δ[1] : SSet.{u})).map f ≫ cotensorEval1SSet Y = cotensorEval1SSet X ≫ f := by
  dsimp only [cotensorEval1SSet]
  have h1 : (ihom (Δ[1] : SSet.{u})).map f ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫
        ((Δ[1] : SSet.{u}) ◁ (ihom (Δ[1] : SSet.{u})).map f) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, whiskerLeft_fst, SSet.comp_const]
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
        ← Category.assoc, lift_snd, Category.id_comp]
  rw [← Category.assoc, h1, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((ihom.ev (Δ[1] : SSet.{u})).naturality f)

private theorem constPathMapSSet_cotensorEval0 (X : SSet.{u}) :
    constPathMapSSet X ≫ cotensorEval0SSet X = 𝟙 X := by
  dsimp only [cotensorEval0SSet]
  have h1 : constPathMapSSet X ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 X) ≫
        ((Δ[1] : SSet.{u}) ◁ constPathMapSSet X) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, whiskerLeft_fst, SSet.comp_const]
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
        ← Category.assoc, lift_snd, Category.id_comp]
  rw [← Category.assoc, h1, Category.assoc]
  change lift _ (𝟙 X) ≫ MonoidalClosed.uncurry (constPathMapSSet X) = _
  rw [constPathMapSSet, MonoidalClosed.uncurry_curry, lift_snd]

private theorem constPathMapSSet_cotensorEval1 (X : SSet.{u}) :
    constPathMapSSet X ≫ cotensorEval1SSet X = 𝟙 X := by
  dsimp only [cotensorEval1SSet]
  have h1 : constPathMapSSet X ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 X) ≫
        ((Δ[1] : SSet.{u}) ◁ constPathMapSSet X) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, whiskerLeft_fst, SSet.comp_const]
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
        ← Category.assoc, lift_snd, Category.id_comp]
  rw [← Category.assoc, h1, Category.assoc]
  change lift _ (𝟙 X) ≫ MonoidalClosed.uncurry (constPathMapSSet X) = _
  rw [constPathMapSSet, MonoidalClosed.uncurry_curry, lift_snd]

/-- Evaluation at vertex `0` of `cotensorObj Δ[1] F`. -/
private def cotensorEval0 (F : Cᵒᵖ ⥤ SSet.{u}) : cotensorObj (Δ[1] : SSet.{u}) F ⟶ F where
  app c := cotensorEval0SSet (F.obj c)
  naturality _ _ f := (cotensorEval0SSet_naturality (F.map f)).symm

/-- Evaluation at vertex `1` of `cotensorObj Δ[1] F`. -/
private def cotensorEval1 (F : Cᵒᵖ ⥤ SSet.{u}) : cotensorObj (Δ[1] : SSet.{u}) F ⟶ F where
  app c := cotensorEval1SSet (F.obj c)
  naturality _ _ f := (cotensorEval1SSet_naturality (F.map f)).symm

@[reassoc]
private theorem cotensorEval0_naturality {F G : Cᵒᵖ ⥤ SSet.{u}} (φ : F ⟶ G) :
    ((diagramCotensorBifunctor Cᵒᵖ).obj (op (Δ[1] : SSet.{u}))).map φ ≫ cotensorEval0 G =
      cotensorEval0 F ≫ φ := by
  apply NatTrans.ext; funext c
  exact cotensorEval0SSet_naturality (φ.app c)

@[reassoc]
private theorem cotensorEval1_naturality {F G : Cᵒᵖ ⥤ SSet.{u}} (φ : F ⟶ G) :
    ((diagramCotensorBifunctor Cᵒᵖ).obj (op (Δ[1] : SSet.{u}))).map φ ≫ cotensorEval1 G =
      cotensorEval1 F ≫ φ := by
  apply NatTrans.ext; funext c
  exact cotensorEval1SSet_naturality (φ.app c)

private theorem constPathMap_cotensorEval0 (F : Cᵒᵖ ⥤ SSet.{u}) :
    constPathMap F ≫ cotensorEval0 F = 𝟙 F := by
  apply NatTrans.ext; funext c
  exact constPathMapSSet_cotensorEval0 (F.obj c)

private theorem constPathMap_cotensorEval1 (F : Cᵒᵖ ⥤ SSet.{u}) :
    constPathMap F ≫ cotensorEval1 F = 𝟙 F := by
  apply NatTrans.ext; funext c
  exact constPathMapSSet_cotensorEval1 (F.obj c)

/-- Joint endpoint evaluation `(ev₀, ev₁) : F^{Δ[1]} ⟶ F × F`. -/
private def cotensorEval01 (F : Cᵒᵖ ⥤ SSet.{u}) :
    cotensorObj (Δ[1] : SSet.{u}) F ⟶ Limits.prod F F :=
  Limits.prod.lift (cotensorEval0 F) (cotensorEval1 F)

/-- `cotensorEval01 F : F^{Δ[1]} ⟶ F × F` is an injective fibration whenever `F` is injective-fibrant. -/
private theorem fibration_cotensorEval01
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {F : Cᵒᵖ ⥤ SSet.{u}} (hF : BifibrantFor I F) :
    letI := I
    Fibration (cotensorEval01 F) := by
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := I
  let p := terminal.from F
  have hp : Fibration p := hF.2
  have hfibDiag : Fibration (fibrantDiagonal p) :=
    fibration_fibrantDiagonal I hIcof hIw hp
  let P := PullbackObjObj.ofHasPullback (diagramCotensorBifunctor Cᵒᵖ)
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι p
  have : ((diagramCotensorBifunctor Cᵒᵖ).obj (op (∂Δ[1] : SSet.{u}))).IsRightAdjoint :=
    ((diagramSimplicialTensorCotensor Cᵒᵖ).tensorCotensor.adj (∂Δ[1] : SSet.{u})).isRightAdjoint
  have : ((diagramCotensorBifunctor Cᵒᵖ).obj (op (Δ[1] : SSet.{u}))).IsRightAdjoint :=
    ((diagramSimplicialTensorCotensor Cᵒᵖ).tensorCotensor.adj (Δ[1] : SSet.{u})).isRightAdjoint
  have hTermBd : IsTerminal (cotensorObj (∂Δ[1] : SSet.{u}) (⊤_ (Cᵒᵖ ⥤ SSet.{u}))) :=
    terminalIsTerminal.isTerminalObj _ _
  have hTermΔ1 : IsTerminal (cotensorObj (Δ[1] : SSet.{u}) (⊤_ (Cᵒᵖ ⥤ SSet.{u}))) :=
    terminalIsTerminal.isTerminalObj _ _
  have hIsoRight : IsIso (((diagramCotensorBifunctor Cᵒᵖ).map
      (op (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι)).app (⊤_ (Cᵒᵖ ⥤ SSet.{u}))) :=
    ⟨hTermΔ1.from _, hTermΔ1.hom_ext _ _, hTermBd.hom_ext _ _⟩
  have hIsoFst : IsIso P.fst :=
    (MorphismProperty.isomorphisms (Cᵒᵖ ⥤ SSet.{u})).of_isPullback P.isPullback.flip hIsoRight
  let eProd : cotensorObj (∂Δ[1] : SSet.{u}) F ≅ Limits.prod F F :=
    NatIso.ofComponents
      (fun c ↦
        (pairIsoBoundaryOneHom (F.obj c)).symm ≪≫
          (tensorProductIsBinaryProduct (F.obj c) (F.obj c)).conePointUniqueUpToIso
            (Limits.prodIsProd (F.obj c) (F.obj c)) ≪≫
          (Limits.PreservesLimitPair.iso ((evaluation Cᵒᵖ SSet.{u}).obj c) F F).symm)
      (fun {c d} f ↦ by
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
        have hnat1 : (ihom (∂Δ[1] : SSet.{u})).map (F.map f) ≫
            (pairIsoBoundaryOneHom (F.obj d)).inv =
          (pairIsoBoundaryOneHom (F.obj c)).inv ≫ (F.map f ⊗ₘ F.map f) := by
          rw [Iso.comp_inv_eq, Category.assoc]
          change (ihom (∂Δ[1] : SSet.{u})).map (F.map f) =
            (pairIsoBoundaryOneHom (F.obj c)).inv ≫ (F.map f ⊗ₘ F.map f) ≫
              pairToBoundaryOneHom (F.obj d)
          rw [pairToBoundaryOneHom_naturality (F.map f)]
          change (ihom (∂Δ[1] : SSet.{u})).map (F.map f) =
            (pairIsoBoundaryOneHom (F.obj c)).inv ≫ (pairIsoBoundaryOneHom (F.obj c)).hom ≫
              (ihom (∂Δ[1] : SSet.{u})).map (F.map f)
          rw [Iso.inv_hom_id_assoc]
        change (ihom (∂Δ[1] : SSet.{u})).map (F.map f) ≫ _ = _
        rw [reassoc_of% hnat1]
        have hnat2 : (F.map f ⊗ₘ F.map f) ≫
            ((tensorProductIsBinaryProduct (F.obj d) (F.obj d)).conePointUniqueUpToIso
              (Limits.prodIsProd (F.obj d) (F.obj d))).hom =
          ((tensorProductIsBinaryProduct (F.obj c) (F.obj c)).conePointUniqueUpToIso
            (Limits.prodIsProd (F.obj c) (F.obj c))).hom ≫
            Limits.prod.map (F.map f) (F.map f) := by
          apply Limits.prod.hom_ext
          · rw [Category.assoc, Category.assoc, Limits.prod.map_fst]
            have h1 : ((tensorProductIsBinaryProduct (F.obj d) (F.obj d)).conePointUniqueUpToIso
                (Limits.prodIsProd (F.obj d) (F.obj d))).hom ≫ Limits.prod.fst =
                CartesianMonoidalCategory.fst (F.obj d) (F.obj d) :=
              IsLimit.conePointUniqueUpToIso_hom_comp
                (tensorProductIsBinaryProduct (F.obj d) (F.obj d))
                (Limits.prodIsProd (F.obj d) (F.obj d)) ⟨WalkingPair.left⟩
            have h2 : ((tensorProductIsBinaryProduct (F.obj c) (F.obj c)).conePointUniqueUpToIso
                (Limits.prodIsProd (F.obj c) (F.obj c))).hom ≫ Limits.prod.fst =
                CartesianMonoidalCategory.fst (F.obj c) (F.obj c) :=
              IsLimit.conePointUniqueUpToIso_hom_comp
                (tensorProductIsBinaryProduct (F.obj c) (F.obj c))
                (Limits.prodIsProd (F.obj c) (F.obj c)) ⟨WalkingPair.left⟩
            rw [h1, CartesianMonoidalCategory.tensorHom_fst]
            exact (congrArg (· ≫ F.map f) h2).symm.trans (Category.assoc _ _ _)
          · rw [Category.assoc, Category.assoc, Limits.prod.map_snd]
            have h1 : ((tensorProductIsBinaryProduct (F.obj d) (F.obj d)).conePointUniqueUpToIso
                (Limits.prodIsProd (F.obj d) (F.obj d))).hom ≫ Limits.prod.snd =
                CartesianMonoidalCategory.snd (F.obj d) (F.obj d) :=
              IsLimit.conePointUniqueUpToIso_hom_comp
                (tensorProductIsBinaryProduct (F.obj d) (F.obj d))
                (Limits.prodIsProd (F.obj d) (F.obj d)) ⟨WalkingPair.right⟩
            have h2 : ((tensorProductIsBinaryProduct (F.obj c) (F.obj c)).conePointUniqueUpToIso
                (Limits.prodIsProd (F.obj c) (F.obj c))).hom ≫ Limits.prod.snd =
                CartesianMonoidalCategory.snd (F.obj c) (F.obj c) :=
              IsLimit.conePointUniqueUpToIso_hom_comp
                (tensorProductIsBinaryProduct (F.obj c) (F.obj c))
                (Limits.prodIsProd (F.obj c) (F.obj c)) ⟨WalkingPair.right⟩
            rw [h1, CartesianMonoidalCategory.tensorHom_snd]
            exact (congrArg (· ≫ F.map f) h2).symm.trans (Category.assoc _ _ _)
        rw [reassoc_of% hnat2]
        congr 1; congr 1
        rw [Iso.comp_inv_eq, Category.assoc]
        apply Limits.prod.hom_ext
        · have hHomFst : (Limits.PreservesLimitPair.iso ((evaluation Cᵒᵖ SSet.{u}).obj d) F F).hom ≫
              Limits.prod.fst = (Limits.prod.fst : Limits.prod F F ⟶ F).app d := by
            rw [← Limits.PreservesLimitPair.iso_inv_fst ((evaluation Cᵒᵖ SSet.{u}).obj d) F F,
              Iso.hom_inv_id_assoc]
            rfl
          have hInvFst : (Limits.PreservesLimitPair.iso ((evaluation Cᵒᵖ SSet.{u}).obj c) F F).inv ≫
              (Limits.prod.fst : Limits.prod F F ⟶ F).app c = Limits.prod.fst :=
            Limits.PreservesLimitPair.iso_inv_fst ((evaluation Cᵒᵖ SSet.{u}).obj c) F F
          have hNatFst := (Limits.prod.fst : Limits.prod F F ⟶ F).naturality f
          calc Limits.prod.map (F.map f) (F.map f) ≫ Limits.prod.fst
              = Limits.prod.fst ≫ F.map f := Limits.prod.map_fst _ _
            _ = (Limits.PreservesLimitPair.iso ((evaluation Cᵒᵖ SSet.{u}).obj c) F F).inv ≫
                  (Limits.prod.fst : Limits.prod F F ⟶ F).app c ≫ F.map f := by
                rw [← Category.assoc, hInvFst]; rfl
            _ = (Limits.PreservesLimitPair.iso ((evaluation Cᵒᵖ SSet.{u}).obj c) F F).inv ≫
                  (Limits.prod F F).map f ≫ (Limits.prod.fst : Limits.prod F F ⟶ F).app d := by
                rw [hNatFst]
            _ = ((Limits.PreservesLimitPair.iso ((evaluation Cᵒᵖ SSet.{u}).obj c) F F).inv ≫
                  (Limits.prod F F).map f ≫
                  (Limits.PreservesLimitPair.iso ((evaluation Cᵒᵖ SSet.{u}).obj d) F F).hom) ≫
                  Limits.prod.fst := by
                simp only [Category.assoc, hHomFst]
        · have hHomSnd : (Limits.PreservesLimitPair.iso ((evaluation Cᵒᵖ SSet.{u}).obj d) F F).hom ≫
              Limits.prod.snd = (Limits.prod.snd : Limits.prod F F ⟶ F).app d := by
            rw [← Limits.PreservesLimitPair.iso_inv_snd ((evaluation Cᵒᵖ SSet.{u}).obj d) F F,
              Iso.hom_inv_id_assoc]
            rfl
          have hInvSnd : (Limits.PreservesLimitPair.iso ((evaluation Cᵒᵖ SSet.{u}).obj c) F F).inv ≫
              (Limits.prod.snd : Limits.prod F F ⟶ F).app c = Limits.prod.snd :=
            Limits.PreservesLimitPair.iso_inv_snd ((evaluation Cᵒᵖ SSet.{u}).obj c) F F
          have hNatSnd := (Limits.prod.snd : Limits.prod F F ⟶ F).naturality f
          calc Limits.prod.map (F.map f) (F.map f) ≫ Limits.prod.snd
              = Limits.prod.snd ≫ F.map f := Limits.prod.map_snd _ _
            _ = (Limits.PreservesLimitPair.iso ((evaluation Cᵒᵖ SSet.{u}).obj c) F F).inv ≫
                  (Limits.prod.snd : Limits.prod F F ⟶ F).app c ≫ F.map f := by
                rw [← Category.assoc, hInvSnd]; rfl
            _ = (Limits.PreservesLimitPair.iso ((evaluation Cᵒᵖ SSet.{u}).obj c) F F).inv ≫
                  (Limits.prod F F).map f ≫ (Limits.prod.snd : Limits.prod F F ⟶ F).app d := by
                rw [hNatSnd]
            _ = ((Limits.PreservesLimitPair.iso ((evaluation Cᵒᵖ SSet.{u}).obj c) F F).inv ≫
                  (Limits.prod F F).map f ≫
                  (Limits.PreservesLimitPair.iso ((evaluation Cᵒᵖ SSet.{u}).obj d) F F).hom) ≫
                  Limits.prod.snd := by
                simp only [Category.assoc, hHomSnd])
  have hEq : cotensorEval01 F = fibrantDiagonal p ≫ P.fst ≫ eProd.hom := by
    apply Limits.prod.hom_ext
    · rw [cotensorEval01, Limits.prod.lift_fst]
      apply NatTrans.ext; funext c
      change cotensorEval0SSet (F.obj c) =
        (((fibrantDiagonal p ≫ P.fst).app c) ≫ (eProd.hom.app c)) ≫
          (Limits.prod.fst : Limits.prod F F ⟶ F).app c
      rw [P.π_fst]
      have hfst : (eProd.hom.app c) ≫ (Limits.prod.fst : Limits.prod F F ⟶ F).app c =
          (pairIsoBoundaryOneHom (F.obj c)).inv ≫ CartesianMonoidalCategory.fst (F.obj c) (F.obj c) := by
        have hInvFst : (Limits.PreservesLimitPair.iso ((evaluation Cᵒᵖ SSet.{u}).obj c) F F).inv ≫
            (Limits.prod.fst : Limits.prod F F ⟶ F).app c = Limits.prod.fst :=
          Limits.PreservesLimitPair.iso_inv_fst ((evaluation Cᵒᵖ SSet.{u}).obj c) F F
        change ((pairIsoBoundaryOneHom (F.obj c)).inv ≫
            ((tensorProductIsBinaryProduct (F.obj c) (F.obj c)).conePointUniqueUpToIso
              (Limits.prodIsProd (F.obj c) (F.obj c))).hom ≫
            (Limits.PreservesLimitPair.iso ((evaluation Cᵒᵖ SSet.{u}).obj c) F F).inv) ≫
            (Limits.prod.fst : Limits.prod F F ⟶ F).app c = _
        rw [Category.assoc, Category.assoc, hInvFst]
        congr 1
        exact IsLimit.conePointUniqueUpToIso_hom_comp
          (tensorProductIsBinaryProduct (F.obj c) (F.obj c))
          (Limits.prodIsProd (F.obj c) (F.obj c)) ⟨WalkingPair.left⟩
      rw [Category.assoc, hfst]
      change cotensorEval0SSet (F.obj c) =
        (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (F.obj c) ≫
          boundaryOneHomToPair (F.obj c) ≫ CartesianMonoidalCategory.fst _ _
      rw [boundaryOneHomToPair, lift_fst]
      dsimp only [cotensorEval0SSet]
      have h1 : (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (F.obj c) ≫
          lift (SSet.const (SSet.yonedaEquiv boundaryOneVertex0)) (𝟙 _) =
          lift (SSet.const (SSet.yonedaEquiv boundaryOneVertex0)) (𝟙 _) ≫
            ((∂Δ[1] : SSet.{u}) ◁
              (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (F.obj c)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst, whiskerLeft_fst, SSet.comp_const]
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
            ← Category.assoc, lift_snd, Category.id_comp]
      rw [← Category.assoc, h1, Category.assoc, ← MonoidalClosed.uncurry_eq,
        ← Category.id_comp ((MonoidalClosed.pre _).app _), MonoidalClosed.uncurry_pre_app,
        MonoidalClosed.uncurry_id_eq_ev, ← Category.assoc]
      exact congrArg (· ≫ (ihom.ev (Δ[1] : SSet.{u})).app (F.obj c)) (by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]; rfl
        · simp)
    · rw [cotensorEval01, Limits.prod.lift_snd]
      apply NatTrans.ext; funext c
      change cotensorEval1SSet (F.obj c) =
        (((fibrantDiagonal p ≫ P.fst).app c) ≫ (eProd.hom.app c)) ≫
          (Limits.prod.snd : Limits.prod F F ⟶ F).app c
      rw [P.π_fst]
      have hsnd : (eProd.hom.app c) ≫ (Limits.prod.snd : Limits.prod F F ⟶ F).app c =
          (pairIsoBoundaryOneHom (F.obj c)).inv ≫ CartesianMonoidalCategory.snd (F.obj c) (F.obj c) := by
        have hInvSnd : (Limits.PreservesLimitPair.iso ((evaluation Cᵒᵖ SSet.{u}).obj c) F F).inv ≫
            (Limits.prod.snd : Limits.prod F F ⟶ F).app c = Limits.prod.snd :=
          Limits.PreservesLimitPair.iso_inv_snd ((evaluation Cᵒᵖ SSet.{u}).obj c) F F
        change ((pairIsoBoundaryOneHom (F.obj c)).inv ≫
            ((tensorProductIsBinaryProduct (F.obj c) (F.obj c)).conePointUniqueUpToIso
              (Limits.prodIsProd (F.obj c) (F.obj c))).hom ≫
            (Limits.PreservesLimitPair.iso ((evaluation Cᵒᵖ SSet.{u}).obj c) F F).inv) ≫
            (Limits.prod.snd : Limits.prod F F ⟶ F).app c = _
        rw [Category.assoc, Category.assoc, hInvSnd]
        congr 1
        exact IsLimit.conePointUniqueUpToIso_hom_comp
          (tensorProductIsBinaryProduct (F.obj c) (F.obj c))
          (Limits.prodIsProd (F.obj c) (F.obj c)) ⟨WalkingPair.right⟩
      rw [Category.assoc, hsnd]
      change cotensorEval1SSet (F.obj c) =
        (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (F.obj c) ≫
          boundaryOneHomToPair (F.obj c) ≫ CartesianMonoidalCategory.snd _ _
      rw [boundaryOneHomToPair, lift_snd]
      dsimp only [cotensorEval1SSet]
      have h1 : (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (F.obj c) ≫
          lift (SSet.const (SSet.yonedaEquiv boundaryOneVertex1)) (𝟙 _) =
          lift (SSet.const (SSet.yonedaEquiv boundaryOneVertex1)) (𝟙 _) ≫
            ((∂Δ[1] : SSet.{u}) ◁
              (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (F.obj c)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst, whiskerLeft_fst, SSet.comp_const]
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
            ← Category.assoc, lift_snd, Category.id_comp]
      rw [← Category.assoc, h1, Category.assoc, ← MonoidalClosed.uncurry_eq,
        ← Category.id_comp ((MonoidalClosed.pre _).app _), MonoidalClosed.uncurry_pre_app,
        MonoidalClosed.uncurry_id_eq_ev, ← Category.assoc]
      exact congrArg (· ≫ (ihom.ev (Δ[1] : SSet.{u})).app (F.obj c)) (by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]; rfl
        · simp)
  rw [hEq]
  have : Fibration P.fst := (fibration_iff _).2 ((fibrations _).of_isIso _)
  have : Fibration eProd.hom := (fibration_iff _).2 ((fibrations _).of_isIso _)
  infer_instance

/-- `cotensorEval1 F : F^{Δ[1]} ⟶ F` is an injective fibration whenever `F` is injective-bifibrant. -/
private theorem fibration_cotensorEval1
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {F : Cᵒᵖ ⥤ SSet.{u}} (hF : BifibrantFor I F) :
    letI := I
    Fibration (cotensorEval1 F) := by
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := I
  have h01 : Fibration (cotensorEval01 F) := fibration_cotensorEval01 I hIcof hIw hF
  have hsnd : Fibration (Limits.prod.snd : Limits.prod F F ⟶ F) := by
    have hpb : IsPullback (Limits.prod.fst : Limits.prod F F ⟶ F)
        (Limits.prod.snd : Limits.prod F F ⟶ F) (terminal.from F) (terminal.from F) :=
      IsPullback.of_isLimit_binaryFan_of_isTerminal (Limits.prodIsProd F F) terminalIsTerminal
    exact (fibration_iff _).2 ((fibrations _).of_isPullback hpb ((fibration_iff _).1 hF.2))
  have hEq : cotensorEval1 F = cotensorEval01 F ≫ Limits.prod.snd := by
    simp [cotensorEval01]
  rw [hEq]
  infer_instance

/-- The strict path presheaf `Path(F, z) := pullback (cotensorEval1 F) z`. -/
private abbrev strictPathSpace (F : Cᵒᵖ ⥤ SSet.{u})
    (z : terminalSimplicialPresheaf C ⟶ F) : Cᵒᵖ ⥤ SSet.{u} :=
  pullback (cotensorEval1 F) z

/-- Evaluation at vertex `0` on `Path(F, z)`. -/
private def strictPathEval0 (F : Cᵒᵖ ⥤ SSet.{u})
    (z : terminalSimplicialPresheaf C ⟶ F) : strictPathSpace F z ⟶ F :=
  pullback.fst (cotensorEval1 F) z ≫ cotensorEval0 F

/-- Projection `Path(F, z) ⟶ T₁`. -/
private def strictPathToTerminal (F : Cᵒᵖ ⥤ SSet.{u})
    (z : terminalSimplicialPresheaf C ⟶ F) :
    strictPathSpace F z ⟶ terminalSimplicialPresheaf C :=
  pullback.snd (cotensorEval1 F) z

/-- Constant path `T₁ ⟶ Path(F, z)` at `z`. -/
private def strictPathConst (F : Cᵒᵖ ⥤ SSet.{u})
    (z : terminalSimplicialPresheaf C ⟶ F) :
    terminalSimplicialPresheaf C ⟶ strictPathSpace F z :=
  pullback.lift (z ≫ constPathMap F) (𝟙 (terminalSimplicialPresheaf C)) (by
    rw [Category.assoc, constPathMap_cotensorEval1, Category.comp_id, Category.id_comp])

private theorem strictPathConst_eval0 (F : Cᵒᵖ ⥤ SSet.{u})
    (z : terminalSimplicialPresheaf C ⟶ F) :
    strictPathConst F z ≫ strictPathEval0 F z = z := by
  dsimp only [strictPathConst, strictPathEval0]
  rw [pullback.lift_fst_assoc, Category.assoc, constPathMap_cotensorEval0, Category.comp_id]

private theorem strictPathConst_toTerminal (F : Cᵒᵖ ⥤ SSet.{u})
    (z : terminalSimplicialPresheaf C ⟶ F) :
    strictPathConst F z ≫ strictPathToTerminal F z = 𝟙 (terminalSimplicialPresheaf C) :=
  pullback.lift_snd _ _ _

/-- Strict functoriality of `strictPathSpace` on pointed presheaf morphisms. -/
private def strictPathMap {F G : Cᵒᵖ ⥤ SSet.{u}}
    {z : terminalSimplicialPresheaf C ⟶ F} {z' : terminalSimplicialPresheaf C ⟶ G}
    (φ : F ⟶ G) (hφ : z ≫ φ = z') : strictPathSpace F z ⟶ strictPathSpace G z' :=
  pullback.lift
    (pullback.fst (cotensorEval1 F) z ≫
      ((diagramCotensorBifunctor Cᵒᵖ).obj (op (Δ[1] : SSet.{u}))).map φ)
    (pullback.snd (cotensorEval1 F) z)
    (by
      rw [Category.assoc, cotensorEval1_naturality, ← Category.assoc, pullback.condition,
        Category.assoc, hφ])

private theorem strictPathMap_eval0 {F G : Cᵒᵖ ⥤ SSet.{u}}
    {z : terminalSimplicialPresheaf C ⟶ F} {z' : terminalSimplicialPresheaf C ⟶ G}
    (φ : F ⟶ G) (hφ : z ≫ φ = z') :
    strictPathMap φ hφ ≫ strictPathEval0 G z' = strictPathEval0 F z ≫ φ := by
  dsimp only [strictPathMap, strictPathEval0]
  rw [pullback.lift_fst_assoc, Category.assoc, cotensorEval0_naturality, ← Category.assoc]

private theorem strictPathMap_toTerminal {F G : Cᵒᵖ ⥤ SSet.{u}}
    {z : terminalSimplicialPresheaf C ⟶ F} {z' : terminalSimplicialPresheaf C ⟶ G}
    (φ : F ⟶ G) (hφ : z ≫ φ = z') :
    strictPathMap φ hφ ≫ strictPathToTerminal G z' = strictPathToTerminal F z :=
  pullback.lift_snd _ _ _

private theorem strictPathConst_comp_strictPathMap {F G : Cᵒᵖ ⥤ SSet.{u}}
    {z : terminalSimplicialPresheaf C ⟶ F} {z' : terminalSimplicialPresheaf C ⟶ G}
    (φ : F ⟶ G) (hφ : z ≫ φ = z') :
    strictPathConst F z ≫ strictPathMap φ hφ = strictPathConst G z' := by
  apply pullback.hom_ext
  · dsimp only [strictPathConst, strictPathMap]
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
      Category.assoc, ← constPathMap_naturality, ← Category.assoc, hφ]
  · dsimp only [strictPathConst, strictPathMap]
    rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]

/-- `strictPathEval0 F z : Path(F, z) ⟶ F` is an injective fibration whenever `F` is injective-bifibrant. -/
private theorem fibration_strictPathEval0
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {F : Cᵒᵖ ⥤ SSet.{u}} (hF : BifibrantFor I F)
    (z : terminalSimplicialPresheaf C ⟶ F) :
    letI := I
    Fibration (strictPathEval0 F z) := by
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := I
  have h01 : Fibration (cotensorEval01 F) := fibration_cotensorEval01 I hIcof hIw hF
  let g : F ⟶ Limits.prod F F :=
    Limits.prod.lift (𝟙 F) ((isTerminal_terminalSimplicialPresheaf (C := C)).from F ≫ z)
  have hpb : IsPullback (pullback.fst (cotensorEval1 F) z) (strictPathEval0 F z)
      (cotensorEval01 F) g := by
    have hComm : pullback.fst (cotensorEval1 F) z ≫ cotensorEval01 F = strictPathEval0 F z ≫ g := by
      apply Limits.prod.hom_ext
      · simp only [Category.assoc, cotensorEval01, Limits.prod.lift_fst, g, strictPathEval0,
          Category.comp_id]
      · simp only [Category.assoc, cotensorEval01, Limits.prod.lift_snd, g, pullback.condition]
        rw [← Category.assoc]
        congr 1
        exact (isTerminal_terminalSimplicialPresheaf (C := C)).hom_ext _ _
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk (pullback.fst (cotensorEval1 F) z) (strictPathEval0 F z) hComm) fun s ↦ ?_)
    have hcond : s.fst ≫ cotensorEval1 F =
        ((isTerminal_terminalSimplicialPresheaf (C := C)).from s.pt) ≫ z := by
      have h := congrArg (· ≫ (Limits.prod.snd : Limits.prod F F ⟶ F)) s.condition
      simp only [Category.assoc, cotensorEval01, Limits.prod.lift_snd, g] at h
      rw [h, ← Category.assoc]
      exact congrArg (· ≫ z) ((isTerminal_terminalSimplicialPresheaf (C := C)).hom_ext _ _)
    have hfst : s.fst ≫ cotensorEval0 F = s.snd := by
      have h := congrArg (· ≫ (Limits.prod.fst : Limits.prod F F ⟶ F)) s.condition
      simp only [Category.assoc, cotensorEval01, Limits.prod.lift_fst, g, Category.comp_id] at h
      exact h
    refine ⟨pullback.lift s.fst ((isTerminal_terminalSimplicialPresheaf (C := C)).from s.pt) hcond,
      pullback.lift_fst _ _ _, ?_, fun {m} hm1 _ ↦ ?_⟩
    · change pullback.lift s.fst ((isTerminal_terminalSimplicialPresheaf (C := C)).from s.pt) hcond ≫
          pullback.fst (cotensorEval1 F) z ≫ cotensorEval0 F = s.snd
      rw [pullback.lift_fst_assoc, hfst]
    · have hm1' : m ≫ pullback.fst (cotensorEval1 F) z = s.fst := hm1
      exact pullback.hom_ext (hm1'.trans (pullback.lift_fst _ _ _).symm)
        ((isTerminal_terminalSimplicialPresheaf (C := C)).hom_ext _ _)
  exact (fibration_iff _).2 ((fibrations _).of_isPullback hpb ((fibration_iff _).1 h01))

private theorem bifibrantFor_strictPathSpace
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {F : Cᵒᵖ ⥤ SSet.{u}} (hF : BifibrantFor I F)
    (z : terminalSimplicialPresheaf C ⟶ F) :
    BifibrantFor I (strictPathSpace F z) := by
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := I
  have h1 : Fibration (cotensorEval1 F) := fibration_cotensorEval1 I hIcof hIw hF
  have hsnd : Fibration (strictPathToTerminal F z) :=
    (fibration_iff _).2 ((fibrations _).of_isPullback (IsPullback.of_hasPullback _ _)
      ((fibration_iff _).1 h1))
  have : IsFibrant (terminalSimplicialPresheaf C) :=
    (bifibrantFor_terminalSimplicialPresheaf I hIcof).2
  exact ⟨isCofibrant_of_injectiveCofibrations Cᵒᵖ hIcof _,
    isFibrant_of_fibration (strictPathToTerminal F z)⟩

/-- `strictPathToTerminal F z : Path(F, z) ⟶ T₁` is an objectwise weak equivalence whenever `F`
is injective-bifibrant. -/
private theorem diagramWeakEquivalences_strictPathToTerminal
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {F : Cᵒᵖ ⥤ SSet.{u}} (hF : BifibrantFor I F)
    (z : terminalSimplicialPresheaf C ⟶ F) :
    diagramWeakEquivalences Cᵒᵖ SSet.{u} (strictPathToTerminal F z) := by
  rw [diagramWeakEquivalences_iff]
  intro c
  have hKan : ∀ d, (F.obj d).KanComplex :=
    pointwise_kanComplex_of_bifibrantFor I hIcof hIw hF
  have hConstWeq : WeakEquivalence ((constPathMap F).app c) :=
    (diagramWeakEquivalences_iff _).1 (diagramWeakEquivalences_constPathMap hKan) c
  have hEval1Weq : WeakEquivalence ((cotensorEval1 F).app c) :=
    weakEquivalence_of_precomp_of_fac (f := (constPathMap F).app c)
      (g := (cotensorEval1 F).app c) (fg := 𝟙 (F.obj c))
      (NatTrans.congr_app (constPathMap_cotensorEval1 F) c)
  have hEval1Fib : Fibration ((cotensorEval1 F).app c) :=
    pointwise_fibration_of_injectiveFibration I hIcof hIw
      (fibration_cotensorEval1 I hIcof hIw hF) c
  have hTriv : trivialFibrations SSet.{u} ((cotensorEval1 F).app c) :=
    ⟨(fibration_iff _).1 hEval1Fib, (weakEquivalence_iff _).1 hEval1Weq⟩
  have hPb : IsPullback ((pullback.fst (cotensorEval1 F) z).app c)
      ((strictPathToTerminal F z).app c) ((cotensorEval1 F).app c) (z.app c) :=
    (IsPullback.of_hasPullback (cotensorEval1 F) z).map ((evaluation Cᵒᵖ SSet.{u}).obj c)
  exact (weakEquivalence_iff _).2 ((trivialFibrations SSet.{u}).of_isPullback hPb hTriv).2

/-- The strict loop presheaf `Ω₁(F, z) := pullback (strictPathEval0 F z) z`. -/
private abbrev strictLoopSpace (F : Cᵒᵖ ⥤ SSet.{u})
    (z : terminalSimplicialPresheaf C ⟶ F) : Cᵒᵖ ⥤ SSet.{u} :=
  pullback (strictPathEval0 F z) z

/-- Canonical basepoint `T₁ ⟶ Ω₁(F, z)` (the constant loop at `z`). -/
private def strictLoopBasepoint (F : Cᵒᵖ ⥤ SSet.{u})
    (z : terminalSimplicialPresheaf C ⟶ F) :
    terminalSimplicialPresheaf C ⟶ strictLoopSpace F z :=
  pullback.lift (strictPathConst F z) (𝟙 (terminalSimplicialPresheaf C))
    (by rw [strictPathConst_eval0, Category.id_comp])

/-- Strict functoriality of `strictLoopSpace` on pointed presheaf morphisms. -/
private def strictLoopMap {F G : Cᵒᵖ ⥤ SSet.{u}}
    {z : terminalSimplicialPresheaf C ⟶ F} {z' : terminalSimplicialPresheaf C ⟶ G}
    (φ : F ⟶ G) (hφ : z ≫ φ = z') : strictLoopSpace F z ⟶ strictLoopSpace G z' :=
  pullback.lift
    (pullback.fst (strictPathEval0 F z) z ≫ strictPathMap φ hφ)
    (pullback.snd (strictPathEval0 F z) z)
    (by
      rw [Category.assoc, strictPathMap_eval0, ← Category.assoc, pullback.condition,
        Category.assoc, hφ])

private theorem strictLoopMap_id (F : Cᵒᵖ ⥤ SSet.{u})
    (z : terminalSimplicialPresheaf C ⟶ F) :
    strictLoopMap (𝟙 F) (Category.comp_id z) = 𝟙 (strictLoopSpace F z) := by
  apply pullback.hom_ext
  · rw [strictLoopMap, pullback.lift_fst, Category.id_comp]
    have hp : strictPathMap (𝟙 F) (Category.comp_id z) = 𝟙 (strictPathSpace F z) := by
      apply pullback.hom_ext
      · rw [strictPathMap, pullback.lift_fst, CategoryTheory.Functor.map_id, Category.comp_id,
          Category.id_comp]
      · rw [strictPathMap, pullback.lift_snd, Category.id_comp]
    rw [hp, Category.comp_id]
  · rw [strictLoopMap, pullback.lift_snd, Category.id_comp]

private theorem strictLoopMap_comp {F G H : Cᵒᵖ ⥤ SSet.{u}}
    {z : terminalSimplicialPresheaf C ⟶ F} {z' : terminalSimplicialPresheaf C ⟶ G}
    {z'' : terminalSimplicialPresheaf C ⟶ H}
    (φ : F ⟶ G) (hφ : z ≫ φ = z') (ψ : G ⟶ H) (hψ : z' ≫ ψ = z'') :
    strictLoopMap (φ ≫ ψ) (by rw [← Category.assoc, hφ, hψ]) =
      strictLoopMap φ hφ ≫ strictLoopMap ψ hψ := by
  have hp : strictPathMap (φ ≫ ψ) (by rw [← Category.assoc, hφ, hψ]) =
      strictPathMap φ hφ ≫ strictPathMap ψ hψ := by
    apply pullback.hom_ext
    · dsimp only [strictPathMap]
      rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Functor.whiskerRight_comp, Category.assoc]
    · dsimp only [strictPathMap]
      rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]
  apply pullback.hom_ext
  · have hL : strictLoopMap (φ ≫ ψ) (by rw [← Category.assoc, hφ, hψ]) ≫
        pullback.fst (strictPathEval0 H z'') z'' =
      pullback.fst (strictPathEval0 F z) z ≫ strictPathMap (φ ≫ ψ) (by rw [← Category.assoc, hφ, hψ]) :=
      pullback.lift_fst _ _ _
    have hR : (strictLoopMap φ hφ ≫ strictLoopMap ψ hψ) ≫
        pullback.fst (strictPathEval0 H z'') z'' =
      pullback.fst (strictPathEval0 F z) z ≫ strictPathMap φ hφ ≫ strictPathMap ψ hψ := by
      dsimp only [strictLoopMap]
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc]
    rw [hL, hR, hp]
  · dsimp only [strictLoopMap]
    rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]

private theorem strictLoopBasepoint_comp_strictLoopMap {F G : Cᵒᵖ ⥤ SSet.{u}}
    {z : terminalSimplicialPresheaf C ⟶ F} {z' : terminalSimplicialPresheaf C ⟶ G}
    (φ : F ⟶ G) (hφ : z ≫ φ = z') :
    strictLoopBasepoint F z ≫ strictLoopMap φ hφ = strictLoopBasepoint G z' := by
  apply pullback.hom_ext
  · dsimp only [strictLoopBasepoint, strictLoopMap]
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
      strictPathConst_comp_strictPathMap]
  · dsimp only [strictLoopBasepoint, strictLoopMap]
    rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]

private theorem bifibrantFor_strictLoopSpace
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {F : Cᵒᵖ ⥤ SSet.{u}} (hF : BifibrantFor I F)
    (z : terminalSimplicialPresheaf C ⟶ F) :
    BifibrantFor I (strictLoopSpace F z) := by
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := I
  have h0 : Fibration (strictPathEval0 F z) := fibration_strictPathEval0 I hIcof hIw hF z
  have hsnd : Fibration (pullback.snd (strictPathEval0 F z) z) :=
    (fibration_iff _).2 ((fibrations _).of_isPullback (IsPullback.of_hasPullback _ _)
      ((fibration_iff _).1 h0))
  have : IsFibrant (terminalSimplicialPresheaf C) :=
    (bifibrantFor_terminalSimplicialPresheaf I hIcof).2
  exact ⟨isCofibrant_of_injectiveCofibrations Cᵒᵖ hIcof _,
    isFibrant_of_fibration (pullback.snd (strictPathEval0 F z) z)⟩

/-! ### Part 2: Pointed Décalage `Dec₀(X, x₀)` and Strictly Natural `Dec₀(X, x₀) ⟶ Path(X, x₀)` -/

/-- `f⁺ : ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌` extending `f : m ⟶ n` by fixing the last vertex. -/
private abbrev simplexSuccMap {m n : SimplexCategory} (f : m ⟶ n) :
    ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
  AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)

/-- The last-vertex inclusion `⦋0⦌ ⟶ ⦋n.len + 1⦌`. -/
private abbrev simplexLastVertex (n : SimplexCategory) : ⦋0⦌ ⟶ ⦋n.len + 1⦌ :=
  AugmentedSimplexCategory.inr' n ⦋0⦌

/-- The last-face inclusion `n ⟶ ⦋n.len + 1⦌` (`Fin.castSucc`). -/
private abbrev simplexInclLast (n : SimplexCategory) : n ⟶ ⦋n.len + 1⦌ :=
  AugmentedSimplexCategory.inl' n ⦋0⦌

private theorem simplexSuccMap_id (n : SimplexCategory) :
    simplexSuccMap (𝟙 n) = 𝟙 ⦋n.len + 1⦌ := by
  rcases n with ⟨k⟩
  ext i
  refine Fin.lastCases ?_ ?_ i
  · exact congrArg Fin.val (joinPointMap_last (𝟙 ⦋k⦌))
  · intro j; exact congrArg Fin.val (joinPointMap_castSucc (𝟙 ⦋k⦌) j)

private theorem simplexSuccMap_comp {l m n : SimplexCategory} (f : l ⟶ m) (g : m ⟶ n) :
    simplexSuccMap (f ≫ g) = simplexSuccMap f ≫ simplexSuccMap g := by
  rcases l with ⟨a⟩; rcases m with ⟨b⟩; rcases n with ⟨c⟩
  ext i
  refine Fin.lastCases ?_ ?_ i
  · exact congrArg Fin.val ((joinPointMap_last (f ≫ g)).trans
      ((joinPointMap_last g).symm.trans (congrArg _ (joinPointMap_last f).symm)))
  · intro j
    exact congrArg Fin.val ((joinPointMap_castSucc (f ≫ g) j).trans
      ((joinPointMap_castSucc g _).symm.trans (congrArg _ (joinPointMap_castSucc f j).symm)))

private theorem simplexLastVertex_comp_succ {m n : SimplexCategory} (f : m ⟶ n) :
    simplexLastVertex m ≫ simplexSuccMap f = simplexLastVertex n := by
  have h := congrArg WithInitial.down (AugmentedSimplexCategory.inr_comp_tensorHom
    (AugmentedSimplexCategory.inclusion.map f) (𝟙 (WithInitial.of ⦋0⦌)))
  change simplexLastVertex m ≫ simplexSuccMap f = 𝟙 ⦋0⦌ ≫ simplexLastVertex n at h
  rw [Category.id_comp] at h
  exact h

private theorem simplexInclLast_comp_succ {m n : SimplexCategory} (f : m ⟶ n) :
    simplexInclLast m ≫ simplexSuccMap f = f ≫ simplexInclLast n :=
  congrArg WithInitial.down (AugmentedSimplexCategory.inl_comp_tensorHom
    (AugmentedSimplexCategory.inclusion.map f) (𝟙 (WithInitial.of ⦋0⦌)))

/-- Pointed décalage `Dec₀(X, x₀)`: `k`-simplices are `(k + 1)`-simplices of `X` whose last vertex
is `x₀`. -/
private def decalagePointed (X : SSet.{u}) (x₀ : X _⦋0⦌) : SSet.{u} where
  obj n := { σ : X.obj (op ⦋n.unop.len + 1⦌) // X.map (simplexLastVertex n.unop).op σ = x₀ }
  map {m n} f := ↾fun σ ↦ ⟨X.map (simplexSuccMap f.unop).op σ.1, by
    rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp, simplexLastVertex_comp_succ]
    exact σ.2⟩
  map_id n := by
    ext ⟨σ, hσ⟩
    change X.map (simplexSuccMap (𝟙 n.unop)).op σ = σ
    rw [simplexSuccMap_id, op_id, X.map_id]; rfl
  map_comp {l m n} f g := by
    ext ⟨σ, hσ⟩
    change X.map (simplexSuccMap (g.unop ≫ f.unop)).op σ =
      X.map (simplexSuccMap g.unop).op (X.map (simplexSuccMap f.unop).op σ)
    rw [simplexSuccMap_comp, op_comp, X.map_comp]; rfl

/-- Last face map `d_last : Dec₀(X, x₀) ⟶ X`. -/
private def decalageLastFace (X : SSet.{u}) (x₀ : X _⦋0⦌) : decalagePointed X x₀ ⟶ X where
  app n := ↾fun σ ↦ X.map (simplexInclLast n.unop).op σ.1
  naturality m n f := by
    ext ⟨σ, hσ⟩
    change X.map (simplexInclLast n.unop).op (X.map (simplexSuccMap f.unop).op σ) =
      X.map f (X.map (simplexInclLast m.unop).op σ)
    rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp,
      ← ConcreteCategory.comp_apply, ← X.map_comp]
    have hEq : (simplexInclLast m.unop).op ≫ f = (f.unop ≫ simplexInclLast m.unop).op := rfl
    rw [hEq, simplexInclLast_comp_succ]

/-- Strictly functorial action of a pointed map `g : (X, x₀) ⟶ (Y, y₀)` on `Dec₀`. -/
private def decalagePointedMap {X Y : SSet.{u}} {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (g : X ⟶ Y) (hg : g.app (op ⦋0⦌) x₀ = y₀) :
    decalagePointed X x₀ ⟶ decalagePointed Y y₀ where
  app n := ↾fun ⟨σ, hσ⟩ ↦ ⟨g.app (op ⦋n.unop.len + 1⦌) σ, by
    have hnat := ConcreteCategory.congr_hom (g.naturality (simplexLastVertex n.unop).op) σ
    change (g.app (op ⦋n.unop.len + 1⦌) ≫ Y.map (simplexLastVertex n.unop).op) σ = y₀
    rw [← hnat]
    change g.app (op ⦋0⦌) (X.map (simplexLastVertex n.unop).op σ) = y₀
    rw [hσ, hg]⟩
  naturality m n f := by
    ext ⟨σ, hσ⟩
    apply Subtype.ext
    change g.app (op ⦋n.unop.len + 1⦌) (X.map (simplexSuccMap f.unop).op σ) =
      Y.map (simplexSuccMap f.unop).op (g.app (op ⦋m.unop.len + 1⦌) σ)
    exact ConcreteCategory.congr_hom (g.naturality (simplexSuccMap f.unop).op) σ

/-- `Dec₀(X, x₀)` is strictly isomorphic to the simplicial overcategory `X_{/x₀}`, intertwining
`decalageLastFace` with `simplicialOvercategoryProjection`. -/
private def decalagePointedIsoOvercategory (X : SSet.{u}) (x₀ : X _⦋0⦌) :
    decalagePointed X x₀ ≅ simplicialOvercategoryAtSimplex x₀ :=
  NatIso.ofComponents
    (fun n ↦
      Equiv.toIso
        { toFun := fun ⟨σ, hσ⟩ ↦
            (simplicialOvercategorySimplexEquiv (SSet.yonedaEquiv.symm x₀) n.unop).symm
              ⟨(simplicialJoinStdIso n.unop.len 0).hom ≫ SSet.yonedaEquiv.symm σ, by
                rw [← Category.assoc, simplicialJoinStdIso_inr]
                apply SSet.yonedaEquiv.injective
                rw [Equiv.apply_symm_apply]
                have h := SSet.yonedaEquiv_naturality (simplexLastVertex n.unop)
                  (SSet.yonedaEquiv.symm σ)
                rw [Equiv.apply_symm_apply] at h
                exact h.symm.trans hσ⟩
          invFun := fun τ ↦
            let t := simplicialOvercategorySimplexEquiv (SSet.yonedaEquiv.symm x₀) n.unop τ
            ⟨SSet.yonedaEquiv ((simplicialJoinStdIso n.unop.len 0).inv ≫ t.1), by
              have h1 := t.2
              have h2 : SSet.stdSimplex.map (simplexLastVertex n.unop) ≫
                  ((simplicialJoinStdIso n.unop.len 0).inv ≫ t.1) =
                  SSet.yonedaEquiv.symm x₀ := by
                rw [← Category.assoc]
                have hinr := simplicialJoinStdIso_inr n.unop.len 0
                change SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n.unop.len⦌ ⦋0⦌) ≫
                    (simplicialJoinStdIso n.unop.len 0).inv ≫ t.1 = _
                rw [← hinr, Category.assoc, Iso.hom_inv_id_assoc]
                exact h1
              have h3 := congrArg SSet.yonedaEquiv h2
              rw [Equiv.apply_symm_apply] at h3
              exact (SSet.yonedaEquiv_naturality (simplexLastVertex n.unop)
                ((simplicialJoinStdIso n.unop.len 0).inv ≫ t.1)).trans h3⟩
          left_inv := fun ⟨σ, hσ⟩ ↦ by
            apply Subtype.ext
            simp
          right_inv := fun τ ↦ by
            apply (simplicialOvercategorySimplexEquiv _ n.unop).injective
            apply Subtype.ext
            simp })
    (fun {m n} f ↦ by
      rcases m with ⟨m⟩; rcases n with ⟨n⟩; rcases f with ⟨f⟩
      ext ⟨σ, hσ⟩
      apply (simplicialOvercategorySimplexEquiv _ n).injective
      apply Subtype.ext
      change (simplicialJoinStdIso n.len 0).hom ≫
          SSet.yonedaEquiv.symm (X.map (simplexSuccMap f).op σ) =
        (simplicialOvercategorySimplexEquiv _ n
          ((simplicialOvercategory (SSet.yonedaEquiv.symm x₀)).map f.op
            ((simplicialOvercategorySimplexEquiv _ m).symm _))).val
      rw [simplicialOvercategorySimplexEquiv_naturality, Equiv.apply_symm_apply, ← Category.assoc]
      have hid : (𝟙 (Δ[0] : SSet.{u})) = SSet.stdSimplex.map (𝟙 ⦋0⦌) :=
        (SSet.stdSimplex.map_id ⦋0⦌).symm
      rw [hid, simplicialJoinStdIso_naturality, Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      have h := SSet.yonedaEquiv_naturality (simplexSuccMap f) (SSet.yonedaEquiv.symm σ)
      rw [Equiv.apply_symm_apply] at h
      exact h)

private theorem decalagePointedIsoOvercategory_proj (X : SSet.{u}) (x₀ : X _⦋0⦌) :
    (decalagePointedIsoOvercategory X x₀).hom ≫
      simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x₀) =
    decalageLastFace X x₀ := by
  apply SSet.hom_ext; intro n; ext ⟨σ, hσ⟩
  have hproj := simplicialOvercategoryProjection_homEquiv (SSet.yonedaEquiv.symm x₀)
    (SSet.yonedaEquiv.symm ((decalagePointedIsoOvercategory X x₀).hom.app n ⟨σ, hσ⟩))
  have h1 := congrArg SSet.yonedaEquiv hproj
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
  have h2 : (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x₀)
      (SSet.stdSimplex.obj n.unop)
      (SSet.yonedaEquiv.symm ((decalagePointedIsoOvercategory X x₀).hom.app n ⟨σ, hσ⟩))).val =
    (simplicialJoinStdIso n.unop.len 0).hom ≫ SSet.yonedaEquiv.symm σ := by
    rw [simplicialOvercategoryHomEquiv_stdSimplex]
    dsimp only [simplicialOvercategoryStdHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
      decalagePointedIsoOvercategory]
    simp
  change (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x₀)).app n
      ((decalagePointedIsoOvercategory X x₀).hom.app n ⟨σ, hσ⟩) =
    X.map (simplexInclLast n.unop).op σ
  rw [h1, h2, ← Category.assoc, simplicialJoinStdIso_inl]
  have h := SSet.yonedaEquiv_naturality (simplexInclLast n.unop) (SSet.yonedaEquiv.symm σ)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- For every Kan complex `X`, `d_last : Dec₀(X, x₀) ⟶ X` is a Kan fibration. -/
private theorem fibration_decalageLastFace {X : SSet.{u}} [X.KanComplex] (x₀ : X _⦋0⦌) :
    Fibration (decalageLastFace X x₀) := by
  have hrf : IsRightFibration (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x₀)) :=
    isRightFibration_simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x₀)
  have hfib : Fibration (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x₀)) :=
    fibration_of_isRightFibration_of_kanComplex _ hrf
  rw [← decalagePointedIsoOvercategory_proj X x₀]
  have : Fibration (decalagePointedIsoOvercategory X x₀).hom :=
    (fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  infer_instance

/-- Explicit simplicial contraction proving `Dec₀(X, x₀) ⟶ Δ[0]` is a weak equivalence. -/
private theorem weakEquivalence_decalagePointed_to_point (X : SSet.{u}) (x₀ : X _⦋0⦌) :
    WeakEquivalence (stdSimplex.isTerminalObj₀.from (decalagePointed X x₀)) := by
  let D := decalagePointed X x₀
  let pt : D _⦋0⦌ :=
    ⟨X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₀, by
      rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp]
      have h : simplexLastVertex ⦋0⦌ ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ :=
        Subsingleton.elim _ _
      rw [h, op_id, X.map_id]; rfl⟩
  let s : (Δ[0] : SSet.{u}) ⟶ D := SSet.yonedaEquiv.symm pt
  let p : D ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from D
  let β {k : ℕ} (t : (Δ[1] : SSet.{u}) _⦋k⦌) : ⦋k + 1⦌ ⟶ ⦋k + 1⦌ :=
    SimplexCategory.Hom.mk
      { toFun := Fin.lastCases (Fin.last (k + 1)) fun i ↦
          if (stdSimplex.objEquiv t).toOrderHom i = 0 then i.castSucc else Fin.last (k + 1)
        monotone' := fun a b hab ↦ by
          revert hab
          refine Fin.lastCases ?_ ?_ a
          · intro hab
            have hb : b = Fin.last (k + 1) := le_antisymm (Fin.le_last b) hab
            subst hb; exact le_rfl
          · intro ia
            refine Fin.lastCases ?_ ?_ b
            · intro _
              simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
              exact Fin.le_last _
            · intro ib hab
              simp only [Fin.lastCases_castSucc]
              have hiab : ia ≤ ib := Fin.castSucc_le_castSucc_iff.1 hab
              by_cases ha0 : (stdSimplex.objEquiv t).toOrderHom ia = 0
              · by_cases hb0 : (stdSimplex.objEquiv t).toOrderHom ib = 0
                · simp only [ha0, hb0, ↓reduceIte]; exact hab
                · simp only [ha0, hb0, ↓reduceIte]; exact Fin.le_last _
              · have hb0 : (stdSimplex.objEquiv t).toOrderHom ib ≠ 0 := fun h ↦ ha0 (le_antisymm
                  (by rw [← h]; exact (stdSimplex.objEquiv t).toOrderHom.monotone hiab) (Fin.zero_le _))
                simp only [ha0, hb0, ↓reduceIte]; exact le_rfl }
  have hβ_last {k : ℕ} (t : (Δ[1] : SSet.{u}) _⦋k⦌) :
      simplexLastVertex ⦋k⦌ ≫ β t = simplexLastVertex ⦋k⦌ := by
    ext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    change ((β t).toOrderHom (Fin.last (k + 1))).val = (Fin.last (k + 1)).val
    simp [β]
  have hβ_nat {k' k : ℕ} (f : ⦋k'⦌ ⟶ ⦋k⦌) (t : (Δ[1] : SSet.{u}) _⦋k⦌) :
      β ((Δ[1] : SSet.{u}).map f.op t) ≫ simplexSuccMap f =
        simplexSuccMap f ≫ β t := by
    ext a
    refine Fin.lastCases ?_ ?_ a
    · apply congrArg Fin.val
      change (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom
          ((β _).toOrderHom (Fin.last (k' + 1))) =
        (β t).toOrderHom ((AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom
          (Fin.last (k' + 1)))
      rw [joinPointMap_last]
      simp only [β, SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk, Fin.lastCases_last]
      exact joinPointMap_last f
    · intro i
      apply congrArg Fin.val
      change (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom
          ((β _).toOrderHom i.castSucc) =
        (β t).toOrderHom ((AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom i.castSucc)
      rw [joinPointMap_castSucc]
      simp only [β, SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk, Fin.lastCases_castSucc]
      have htf : (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f.op t)).toOrderHom i =
          (stdSimplex.objEquiv t).toOrderHom (f.toOrderHom i) := rfl
      change (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom
          (if (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f.op t)).toOrderHom i = 0
            then i.castSucc else Fin.last (k' + 1)) = _
      rw [htf]
      split_ifs
      · exact joinPointMap_castSucc f i
      · exact joinPointMap_last f
  let cyl : D ⊗ (Δ[1] : SSet.{u}) ⟶ D :=
    { app := fun n ↦ ↾fun q ↦
        ⟨X.map (β q.2).op q.1.1, by
          rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp, hβ_last]
          exact q.1.2⟩
      naturality := fun {m n} f ↦ by
        rcases m with ⟨⟨k⟩⟩; rcases n with ⟨⟨k'⟩⟩
        ext ⟨⟨σ, hσ⟩, t⟩
        apply Subtype.ext
        change X.map (β ((Δ[1] : SSet.{u}).map f t)).op (X.map (simplexSuccMap f.unop).op σ) =
          X.map (simplexSuccMap f.unop).op (X.map (β t).op σ)
        rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp,
          ← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp]
        have h1 : β ((Δ[1] : SSet.{u}).map f t) ≫ simplexSuccMap f.unop =
            simplexSuccMap f.unop ≫ β t := hβ_nat f.unop t
        rw [h1] }
  have hH1 : SSet.Homotopy (𝟙 D) (p ≫ s) :=
    simplicialHomotopyOfCylinder cyl
      (by
        apply SSet.hom_ext; intro n; rcases n with ⟨⟨k⟩⟩; ext ⟨σ, hσ⟩
        apply Subtype.ext
        let d : D _⦋k⦌ := ⟨σ, hσ⟩
        have hβid : β ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋k⦌) d) =
            𝟙 ⦋k + 1⦌ := by
          ext a
          refine Fin.lastCases ?_ ?_ a
          · simp [β]
          · intro i; simp [β]; rfl
        change X.map (β ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋k⦌) d)).op σ = σ
        rw [hβid, op_id, X.map_id]; rfl)
      (by
        apply SSet.hom_ext; intro n; rcases n with ⟨⟨k⟩⟩; ext ⟨σ, hσ⟩
        apply Subtype.ext
        let d : D _⦋k⦌ := ⟨σ, hσ⟩
        have hβconst : β ((SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋k⦌) d) =
            SimplexCategory.const ⦋k + 1⦌ ⦋0⦌ 0 ≫ simplexLastVertex ⦋k⦌ := by
          ext a
          refine Fin.lastCases ?_ ?_ a
          · simp [β]; rfl
          · intro i
            simp only [β, SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk, Fin.lastCases_castSucc]
            have h1 : (stdSimplex.objEquiv ((SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app
                (op ⦋k⦌) d)).toOrderHom i = 1 := rfl
            rw [h1]
            rfl
        change X.map (β ((SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋k⦌) d)).op σ =
            ((p ≫ s).app (op ⦋k⦌) d).1
        rw [hβconst, op_comp, X.map_comp, ConcreteCategory.comp_apply, hσ]
        change X.map (SimplexCategory.const ⦋k + 1⦌ ⦋0⦌ 0).op x₀ =
          X.map (simplexSuccMap (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0)).op
            (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₀)
        rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp]
        exact congrArg (fun g : ⦋k + 1⦌ ⟶ ⦋0⦌ ↦ X.map g.op x₀) (Subsingleton.elim _ _))
  have hReal1 : ((toTop.map s).hom.comp (toTop.map p).hom).Homotopy (ContinuousMap.id _) := by
    have h := (realizeHomotopy hH1).symm
    rw [toTop.map_comp, toTop.map_id] at h
    exact h
  have hReal2 : ((toTop.map p).hom.comp (toTop.map s).hom).Homotopy (ContinuousMap.id _) := by
    have hsp : s ≫ p = 𝟙 (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.hom_ext _ _
    have h : (toTop.map p).hom.comp (toTop.map s).hom = ContinuousMap.id _ := by
      have h1 := congrArg (fun f ↦ (toTop.map f).hom) hsp
      rw [toTop.map_comp, toTop.map_id] at h1
      exact h1
    rw [h]
    exact ContinuousMap.Homotopy.refl (ContinuousMap.id (toTop.obj (Δ[0] : SSet.{u})))
  exact (weakEquivalence_iff _).2
    (isWeakHomotopyEquivalence_of_homotopyInverse (toTop.map p).hom (toTop.map s).hom
      hReal1 hReal2)

/-- The monotone map `α(t) : ⦋k⦌ ⟶ ⦋k + 1⦌` associated to `t : Δ[1]_⦋k⦌`. -/
private def decalageAlpha {k : ℕ} (t : (Δ[1] : SSet.{u}) _⦋k⦌) : ⦋k⦌ ⟶ ⦋k + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun i ↦ if (stdSimplex.objEquiv t).toOrderHom i = 0 then i.castSucc else Fin.last (k + 1)
      monotone' := fun i j hij ↦ by
        by_cases hi : (stdSimplex.objEquiv t).toOrderHom i = 0
        · by_cases hj : (stdSimplex.objEquiv t).toOrderHom j = 0
          · simp only [hi, hj, ↓reduceIte]; exact Fin.castSucc_le_castSucc_iff.2 hij
          · simp only [hi, hj, ↓reduceIte]; exact Fin.le_last _
        · have hj : (stdSimplex.objEquiv t).toOrderHom j ≠ 0 := fun h ↦ hi (le_antisymm
            (by rw [← h]; exact (stdSimplex.objEquiv t).toOrderHom.monotone hij) (Fin.zero_le _))
          simp only [hi, hj, ↓reduceIte]; exact le_rfl }

/-- Strictly natural map `Dec₀(X, x₀) ⟶ X^{Δ[1]}` sending `σ ∈ X_{k+1}` to the path from
`d_{k+1}(σ)` to `const x₀`. -/
private def decalageToIhom (X : SSet.{u}) (x₀ : X _⦋0⦌) :
    decalagePointed X x₀ ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
  MonoidalClosed.curry
    { app := fun n ↦ ↾fun q ↦ X.map (decalageAlpha q.1).op q.2.1
      naturality := fun {m n} f ↦ by
        rcases m with ⟨⟨k⟩⟩; rcases n with ⟨⟨k'⟩⟩
        ext ⟨t, ⟨σ, hσ⟩⟩
        change X.map (decalageAlpha ((Δ[1] : SSet.{u}).map f t)).op (X.map (simplexSuccMap f.unop).op σ) =
          X.map f (X.map (decalageAlpha t).op σ)
        rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp,
          ← ConcreteCategory.comp_apply, ← X.map_comp]
        have hEq : (decalageAlpha t).op ≫ f = (f.unop ≫ decalageAlpha t).op := rfl
        rw [hEq]
        have hSimp : decalageAlpha ((Δ[1] : SSet.{u}).map f t) ≫ simplexSuccMap f.unop =
            f.unop ≫ decalageAlpha t := by
          ext i
          apply congrArg Fin.val
          change (AugmentedSimplexCategory.tensorHomOf f.unop (𝟙 ⦋0⦌)).toOrderHom
              ((decalageAlpha ((Δ[1] : SSet.{u}).map f t)).toOrderHom i) =
            (decalageAlpha t).toOrderHom (f.unop.toOrderHom i)
          simp only [decalageAlpha, SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk]
          have htf : (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f t)).toOrderHom i =
              (stdSimplex.objEquiv t).toOrderHom (f.unop.toOrderHom i) := rfl
          rw [htf]
          split_ifs
          · exact joinPointMap_castSucc f.unop i
          · exact joinPointMap_last f.unop
        rw [hSimp] }

private theorem decalageToIhom_eval0 (X : SSet.{u}) (x₀ : X _⦋0⦌) :
    decalageToIhom X x₀ ≫ cotensorEval0SSet X = decalageLastFace X x₀ := by
  dsimp only [cotensorEval0SSet]
  have h1 : decalageToIhom X x₀ ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) ≫
        ((Δ[1] : SSet.{u}) ◁ decalageToIhom X x₀) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, whiskerLeft_fst, SSet.comp_const]
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
        ← Category.assoc, lift_snd, Category.id_comp]
  rw [← Category.assoc, h1, Category.assoc]
  change lift _ (𝟙 _) ≫ MonoidalClosed.uncurry (decalageToIhom X x₀) = decalageLastFace X x₀
  rw [decalageToIhom, MonoidalClosed.uncurry_curry]
  apply SSet.hom_ext; intro n; rcases n with ⟨⟨k⟩⟩; ext ⟨σ, hσ⟩
  let d : (decalagePointed X x₀) _⦋k⦌ := ⟨σ, hσ⟩
  have hα0 : decalageAlpha ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋k⦌) d) =
      simplexInclLast ⦋k⦌ := by
    ext i; rfl
  change X.map (decalageAlpha ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋k⦌) d)).op σ =
    X.map (simplexInclLast ⦋k⦌).op σ
  rw [hα0]

private theorem decalageToIhom_eval1 (X : SSet.{u}) (x₀ : X _⦋0⦌) :
    decalageToIhom X x₀ ≫ cotensorEval1SSet X = SSet.const x₀ := by
  dsimp only [cotensorEval1SSet]
  have h1 : decalageToIhom X x₀ ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫
        ((Δ[1] : SSet.{u}) ◁ decalageToIhom X x₀) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, whiskerLeft_fst, SSet.comp_const]
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
        ← Category.assoc, lift_snd, Category.id_comp]
  rw [← Category.assoc, h1, Category.assoc]
  change lift _ (𝟙 _) ≫ MonoidalClosed.uncurry (decalageToIhom X x₀) = SSet.const x₀
  rw [decalageToIhom, MonoidalClosed.uncurry_curry]
  apply SSet.hom_ext; intro n; rcases n with ⟨⟨k⟩⟩; ext ⟨σ, hσ⟩
  let d : (decalagePointed X x₀) _⦋k⦌ := ⟨σ, hσ⟩
  have hα1 : decalageAlpha ((SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋k⦌) d) =
      SimplexCategory.const ⦋k⦌ ⦋0⦌ 0 ≫ simplexLastVertex ⦋k⦌ := by
    ext i
    change (if (1 : Fin 2) = 0 then i.castSucc else Fin.last (k + 1)).val = (Fin.last (k + 1)).val
    simp
  change X.map (decalageAlpha ((SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋k⦌) d)).op σ =
    X.map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op x₀
  rw [hα1, op_comp, X.map_comp, ConcreteCategory.comp_apply, hσ]

private theorem decalageToIhom_naturality {X Y : SSet.{u}} {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (g : X ⟶ Y) (hg : g.app (op ⦋0⦌) x₀ = y₀) :
    decalagePointedMap g hg ≫ decalageToIhom Y y₀ =
      decalageToIhom X x₀ ≫ (ihom (Δ[1] : SSet.{u})).map g := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
    decalageToIhom, decalageToIhom, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  apply SSet.hom_ext; intro n; rcases n with ⟨⟨k⟩⟩; ext ⟨t, ⟨σ, hσ⟩⟩
  exact (ConcreteCategory.congr_hom (g.naturality (decalageAlpha t).op) σ).symm

/-! ### Part 3: Strictly Natural Dold–Kan Summand Inclusion `D_n(R) ⟶ Dec₀(D_{n+1}(R), 0)` -/

/-- Helper: applying a finite sum of morphisms in `AddCommGrpCat` pointwise. -/
private theorem addCommGrpCat_sum_apply {X Y : AddCommGrpCat.{u}} {ι : Type*}
    (s : Finset ι) (f : ι → (X ⟶ Y)) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a) x + (∑ i ∈ s, f i) x = (f a) x + ∑ i ∈ s, (f i) x
    rw [ih]

/-- Helper: reindexing `HomologicalComplex.d` with `eqToHom` without `subst` motive issues. -/
private theorem homologicalComplex_d_eqToHom {𝒜 : Type*} [Category* 𝒜] [HasZeroMorphisms 𝒜]
    {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex 𝒜 c)
    {i i' j j' : ι} (hi : i = i') (hj : j = j') :
    K.d i j = eqToHom (by rw [hi]) ≫ K.d i' j' ≫ eqToHom (by rw [hj]) := by
  subst hi hj; simp

/-- Helper: reindexing `HomologicalComplex.Hom.f` with `eqToHom`. -/
private theorem homologicalComplex_hom_f_eqToHom {𝒜 : Type*} [Category* 𝒜] [HasZeroMorphisms 𝒜]
    {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex 𝒜 c} (φ : K ⟶ L)
    {i j : ι} (h : i = j) :
    φ.f i = eqToHom (by rw [h]) ≫ φ.f j ≫ eqToHom (by rw [h]) := by
  subst h; simp

/-- Lift an index `A = (e : ⦋k⦌ ↠ ⦋m⦌)` to `A⁺ = (e⁺ : ⦋k + 1⦌ ↠ ⦋m + 1⦌)`. -/
private def indexSetSucc {k : ℕ} (A : SimplicialObject.Splitting.IndexSet (op ⦋k⦌)) :
    SimplicialObject.Splitting.IndexSet (op ⦋k + 1⦌) :=
  have : Epi (simplexSuccMap A.e) := by
    rw [SimplexCategory.epi_iff_surjective]
    intro y
    refine Fin.lastCases ?_ ?_ y
    · exact ⟨Fin.last (k + 1), joinPointMap_last A.e⟩
    · intro j
      obtain ⟨i, hi⟩ := (SimplexCategory.epi_iff_surjective (f := A.e)).1 A.2.2 j
      exact ⟨i.castSucc, (joinPointMap_castSucc A.e i).trans (congrArg Fin.castSucc hi)⟩
  SimplicialObject.Splitting.IndexSet.mk (simplexSuccMap A.e)

private theorem mono_simplexSuccMap {m n : SimplexCategory} (i : m ⟶ n) [Mono i] :
    Mono (simplexSuccMap i) := by
  rw [SimplexCategory.mono_iff_injective]
  rcases m with ⟨p⟩; rcases n with ⟨q⟩
  intro a b hab
  revert hab
  refine Fin.lastCases ?_ ?_ a
  · refine Fin.lastCases ?_ ?_ b
    · intro _; rfl
    · intro j hab
      change (AugmentedSimplexCategory.tensorHomOf i (𝟙 ⦋0⦌)).toOrderHom (Fin.last (p + 1)) =
        (AugmentedSimplexCategory.tensorHomOf i (𝟙 ⦋0⦌)).toOrderHom j.castSucc at hab
      rw [joinPointMap_last, joinPointMap_castSucc] at hab
      exact absurd hab.symm (Fin.castSucc_ne_last _)
  · intro ia
    refine Fin.lastCases ?_ ?_ b
    · intro hab
      change (AugmentedSimplexCategory.tensorHomOf i (𝟙 ⦋0⦌)).toOrderHom ia.castSucc =
        (AugmentedSimplexCategory.tensorHomOf i (𝟙 ⦋0⦌)).toOrderHom (Fin.last (p + 1)) at hab
      rw [joinPointMap_castSucc, joinPointMap_last] at hab
      exact absurd hab (Fin.castSucc_ne_last _)
    · intro ib hab
      change (AugmentedSimplexCategory.tensorHomOf i (𝟙 ⦋0⦌)).toOrderHom ia.castSucc =
        (AugmentedSimplexCategory.tensorHomOf i (𝟙 ⦋0⦌)).toOrderHom ib.castSucc at hab
      rw [joinPointMap_castSucc, joinPointMap_castSucc] at hab
      have h' : ia = ib := (SimplexCategory.mono_iff_injective (f := i)).1 inferInstance
        (Fin.castSucc_inj.1 hab)
      rw [h']

private theorem isδ₀_simplexSuccMap_iff {m n : SimplexCategory} (i : m ⟶ n) [Mono i] :
    @Isδ₀ _ _ (simplexSuccMap i) (mono_simplexSuccMap i) ↔ Isδ₀ i := by
  rcases m with ⟨p⟩; rcases n with ⟨q⟩
  constructor
  · rintro ⟨hlen, h0⟩
    refine ⟨by simpa using hlen, fun h ↦ h0 ?_⟩
    change (AugmentedSimplexCategory.tensorHomOf i (𝟙 ⦋0⦌)).toOrderHom (0 : Fin (p + 1)).castSucc =
      (0 : Fin (q + 1)).castSucc
    rw [joinPointMap_castSucc, h]
  · rintro ⟨hlen, h0⟩
    refine ⟨by simpa using hlen, fun h ↦ h0 ?_⟩
    change (AugmentedSimplexCategory.tensorHomOf i (𝟙 ⦋0⦌)).toOrderHom (0 : Fin (p + 1)).castSucc =
      (0 : Fin (q + 1)).castSucc at h
    rw [joinPointMap_castSucc] at h
    exact Fin.castSucc_inj.1 h

/-- Abstract degree-shift data `τ : K_m ⟶ L_{m+1}` between chain complexes of abelian presheaves. -/
private structure ChainLoopShift (K L : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) where
  τ : ∀ m : ℕ, K.X m ⟶ L.X (m + 1)
  comm_d : ∀ m : ℕ, K.d (m + 1) m ≫ τ m = τ (m + 1) ≫ L.d (m + 2) (m + 1)
  d_zero : τ 0 ≫ L.d 1 0 = 0

/-- Degree-`k` component `(Γ₀.obj K)_⦋k⦌ ⟶ (Γ₀.obj L)_⦋k+1⦌` of the shift inclusion, built
directly on `(Γ₀.splitting K).isColimit` so it is definitionally compatible with `Abelian.DoldKan.Γ`. -/
private def doldKanLoopShiftComp {K L : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (S : ChainLoopShift K L) (k : ℕ) :
    (Abelian.DoldKan.Γ.obj K).obj (op ⦋k⦌) ⟶ (Abelian.DoldKan.Γ.obj L).obj (op ⦋k + 1⦌) :=
  ((Γ₀.splitting K).isColimit (op ⦋k⦌)).desc
    (Cofan.mk ((Abelian.DoldKan.Γ.obj L).obj (op ⦋k + 1⦌))
      fun A : SimplicialObject.Splitting.IndexSet (op ⦋k⦌) ↦
        S.τ A.1.unop.len ≫ ((Γ₀.splitting L).cofan (op ⦋k + 1⦌)).inj (indexSetSucc A))

private theorem doldKanLoopShiftComp_inj {K L : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (S : ChainLoopShift K L) (k : ℕ) (A : SimplicialObject.Splitting.IndexSet (op ⦋k⦌)) :
    ((Γ₀.splitting K).cofan (op ⦋k⦌)).inj A ≫ doldKanLoopShiftComp S k =
      S.τ A.1.unop.len ≫ ((Γ₀.splitting L).cofan (op ⦋k + 1⦌)).inj (indexSetSucc A) :=
  ((Γ₀.splitting K).isColimit (op ⦋k⦌)).fac _ ⟨A⟩

private theorem doldKanLoopShiftComp_lastVertex {K L : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (S : ChainLoopShift K L) (k : ℕ) :
    doldKanLoopShiftComp S k ≫ (Abelian.DoldKan.Γ.obj L).map (simplexLastVertex ⦋k⦌).op = 0 := by
  refine ((Γ₀.splitting K).isColimit (op ⦋k⦌)).hom_ext fun ⟨A⟩ ↦ ?_
  rcases A with ⟨⟨⟨m⟩⟩, e, he⟩
  let A : SimplicialObject.Splitting.IndexSet (op ⦋k⦌) := ⟨op ⦋m⦌, e, he⟩
  rw [comp_zero]
  change (((Γ₀.splitting K).cofan (op ⦋k⦌)).inj A ≫ doldKanLoopShiftComp S k) ≫
      (Γ₀.obj L).map (simplexLastVertex ⦋k⦌).op = 0
  rw [doldKanLoopShiftComp_inj, Category.assoc]
  let i0 : ⦋0⦌ ⟶ ⦋m + 1⦌ := simplexLastVertex ⦋m⦌
  have : Mono i0 := by
    rw [SimplexCategory.mono_iff_injective]
    intro a b _
    exact Fin.ext (by have ha := a.isLt; have hb := b.isLt; simp only [SimplexCategory.len_mk] at ha hb; omega)
  have hfac : 𝟙 ⦋0⦌ ≫ i0 = (simplexLastVertex ⦋k⦌).op.unop ≫ (indexSetSucc A).e := by
    rw [Category.id_comp]
    exact (simplexLastVertex_comp_succ A.e).symm
  rw [Γ₀.Obj.map_on_summand L (indexSetSucc A) (simplexLastVertex ⦋k⦌).op hfac]
  cases m with
  | zero =>
    have hδ0 : Isδ₀ i0 := ⟨rfl, by decide⟩
    rw [Γ₀.Obj.Termwise.mapMono_δ₀' L i0 hδ0, ← Category.assoc, S.d_zero, zero_comp]
  | succ m =>
    have hne : (⦋m + 1 + 1⦌ : SimplexCategory) ≠ ⦋0⦌ := fun h ↦ by
      have := congrArg SimplexCategory.len h; simp at this
    have hnot : ¬ Isδ₀ i0 := fun h ↦ by
      have := h.1; simp at this
    rw [Γ₀.Obj.Termwise.mapMono_eq_zero L i0 hne hnot, zero_comp, comp_zero]

private theorem doldKanLoopShiftComp_lastFace {K L : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (S : ChainLoopShift K L) (k : ℕ) :
    doldKanLoopShiftComp S k ≫ (Abelian.DoldKan.Γ.obj L).map (simplexInclLast ⦋k⦌).op = 0 := by
  refine ((Γ₀.splitting K).isColimit (op ⦋k⦌)).hom_ext fun ⟨A⟩ ↦ ?_
  rw [comp_zero]
  change (((Γ₀.splitting K).cofan (op ⦋k⦌)).inj A ≫ doldKanLoopShiftComp S k) ≫
      (Γ₀.obj L).map (simplexInclLast ⦋k⦌).op = 0
  rw [doldKanLoopShiftComp_inj, Category.assoc]
  have : Mono (simplexInclLast A.1.unop) := by
    rw [SimplexCategory.mono_iff_injective]; intro a b hab; exact Fin.castSucc_inj.1 hab
  have hfac : A.e ≫ simplexInclLast A.1.unop =
      (simplexInclLast ⦋k⦌).op.unop ≫ (indexSetSucc A).e :=
    (simplexInclLast_comp_succ A.e).symm
  rw [Γ₀.Obj.map_on_summand L (indexSetSucc A) (simplexInclLast ⦋k⦌).op hfac]
  have hne : (⦋A.1.unop.len + 1⦌ : SimplexCategory) ≠ A.1.unop := fun h ↦ by
    have := congrArg SimplexCategory.len h; simp at this
  have hnot : ¬ Isδ₀ (simplexInclLast A.1.unop) := fun h ↦ h.2 rfl
  rw [Γ₀.Obj.Termwise.mapMono_eq_zero L _ hne hnot, zero_comp, comp_zero]

private theorem doldKanLoopShiftComp_naturality {K L : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (S : ChainLoopShift K L) {k' k : ℕ} (θ : ⦋k'⦌ ⟶ ⦋k⦌) :
    (Abelian.DoldKan.Γ.obj K).map θ.op ≫ doldKanLoopShiftComp S k' =
      doldKanLoopShiftComp S k ≫ (Abelian.DoldKan.Γ.obj L).map (simplexSuccMap θ).op := by
  have hTerm {m n : SimplexCategory} (i : m ⟶ n) [Mono i] :
      Γ₀.Obj.Termwise.mapMono K i ≫ S.τ m.len =
        S.τ n.len ≫ @Γ₀.Obj.Termwise.mapMono _ _ _ L _ _ (simplexSuccMap i) (mono_simplexSuccMap i) := by
    have : Mono (simplexSuccMap i) := mono_simplexSuccMap i
    by_cases hmn : n = m
    · subst hmn
      have hi : i = 𝟙 n := SimplexCategory.eq_id_of_mono i
      subst hi
      rw [Γ₀.Obj.Termwise.mapMono_id, Category.id_comp]
      have hmap : @Γ₀.Obj.Termwise.mapMono _ _ _ L _ _ (simplexSuccMap (𝟙 n))
          (mono_simplexSuccMap (𝟙 n)) = 𝟙 (L.X (n.len + 1)) := by
        have hEqId : ∀ (j : ⦋n.len + 1⦌ ⟶ ⦋n.len + 1⦌) [Mono j],
            Γ₀.Obj.Termwise.mapMono L j = 𝟙 (L.X (n.len + 1)) := fun j _ ↦ by
          have hj := SimplexCategory.eq_id_of_mono j
          subst hj
          exact Γ₀.Obj.Termwise.mapMono_id L ⦋n.len + 1⦌
        exact hEqId (simplexSuccMap (𝟙 n))
      rw [hmap, Category.comp_id]
    · by_cases hδ : Isδ₀ i
      · have hδ' : Isδ₀ (simplexSuccMap i) := (isδ₀_simplexSuccMap_iff i).2 hδ
        rw [Γ₀.Obj.Termwise.mapMono_δ₀' K i hδ, Γ₀.Obj.Termwise.mapMono_δ₀' L _ hδ']
        rcases m with ⟨p⟩; rcases n with ⟨q⟩
        have hq : q = p + 1 := hδ.1
        subst hq
        exact S.comm_d p
      · have hmn' : (⦋n.len + 1⦌ : SimplexCategory) ≠ ⦋m.len + 1⦌ := fun h ↦
          hmn (SimplexCategory.ext (Nat.succ.inj (congrArg SimplexCategory.len h)))
        have hδ' : ¬ Isδ₀ (simplexSuccMap i) := mt (isδ₀_simplexSuccMap_iff i).1 hδ
        rw [Γ₀.Obj.Termwise.mapMono_eq_zero K i hmn hδ,
          Γ₀.Obj.Termwise.mapMono_eq_zero L _ hmn' hδ', zero_comp, comp_zero]
  refine ((Γ₀.splitting K).isColimit (op ⦋k⦌)).hom_ext fun ⟨A⟩ ↦ ?_
  have hfacK : (A.pull θ.op).e ≫ image.ι (θ ≫ A.e) = θ ≫ A.e := A.fac_pull θ.op
  have : Mono (simplexSuccMap (image.ι (θ ≫ A.e))) := mono_simplexSuccMap _
  have : Epi (simplexSuccMap (A.pull θ.op).e) := (indexSetSucc (A.pull θ.op)).2.2
  have hfacL : simplexSuccMap (A.pull θ.op).e ≫ simplexSuccMap (image.ι (θ ≫ A.e)) =
      (simplexSuccMap θ).op.unop ≫ (indexSetSucc A).e := by
    rw [← simplexSuccMap_comp, hfacK, simplexSuccMap_comp]; rfl
  change (((Γ₀.splitting K).cofan (op ⦋k⦌)).inj A ≫ (Γ₀.obj K).map θ.op) ≫
      doldKanLoopShiftComp S k' =
    (((Γ₀.splitting K).cofan (op ⦋k⦌)).inj A ≫ doldKanLoopShiftComp S k) ≫
      (Γ₀.obj L).map (simplexSuccMap θ).op
  rw [Γ₀.Obj.map_on_summand K A θ.op hfacK, Category.assoc, doldKanLoopShiftComp_inj,
    doldKanLoopShiftComp_inj, Category.assoc,
    Γ₀.Obj.map_on_summand L (indexSetSucc A) (simplexSuccMap θ).op hfacL,
    ← Category.assoc]
  have hT := hTerm (image.ι (θ ≫ A.e))
  change (Γ₀.Obj.Termwise.mapMono K (image.ι (θ ≫ A.e)) ≫ S.τ (image (θ ≫ A.e)).len) ≫ _ = _
  rw [hT, Category.assoc]
  rfl

/-- Evaluated at `c : Cᵒᵖ`, the simplicial map `(doldKanPresheaf K).obj c ⟶ Dec₀((doldKanPresheaf L).obj c, 0)`. -/
private def doldKanLoopInclAt {K L : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (S : ChainLoopShift K L) (c : Cᵒᵖ) :
    (doldKanPresheaf K).obj c ⟶
      decalagePointed ((doldKanPresheaf L).obj c)
        (0 : (((Abelian.DoldKan.Γ.obj L).obj (op ⦋0⦌)).obj c : Type u)) where
  app n := ↾fun x ↦
    ⟨(doldKanLoopShiftComp S n.unop.len).app c x, by
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (doldKanLoopShiftComp_lastVertex S n.unop.len) c) x
      exact h⟩
  naturality {m n} f := by
    rcases m with ⟨⟨k⟩⟩; rcases n with ⟨⟨k'⟩⟩
    ext x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (doldKanLoopShiftComp_naturality S f.unop) c) x

private theorem doldKanLoopInclAt_comp_lastFace {K L : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (S : ChainLoopShift K L) (c : Cᵒᵖ) :
    doldKanLoopInclAt S c ≫ decalageLastFace ((doldKanPresheaf L).obj c)
        (0 : (((Abelian.DoldKan.Γ.obj L).obj (op ⦋0⦌)).obj c : Type u)) =
      SSet.const (0 : (((Abelian.DoldKan.Γ.obj L).obj (op ⦋0⦌)).obj c : Type u)) := by
  apply SSet.hom_ext; intro n; rcases n with ⟨⟨k⟩⟩; ext x
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (doldKanLoopShiftComp_lastFace S k) c) x
  change (((Abelian.DoldKan.Γ.obj L).map (simplexInclLast ⦋k⦌).op).app c)
      ((doldKanLoopShiftComp S k).app c x) =
    (((Abelian.DoldKan.Γ.obj L).map _).app c) 0
  rw [map_zero]
  exact h

/-- If `(S.τ 0).app c` is a kernel of `(L.d 1 0).app c` and `S.τ (m + 1)` is an isomorphism for
every `m`, then `doldKanLoopInclAt S c` is the strict pullback of `decalageLastFace` along `0`. -/
private theorem isPullback_doldKanLoopInclAt {K L : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (S : ChainLoopShift K L) (c : Cᵒᵖ)
    (hKer0 : IsLimit (KernelFork.ofι ((S.τ 0).app c) (NatTrans.congr_app S.d_zero c)))
    (hIsoSucc : ∀ m : ℕ, IsIso ((S.τ (m + 1)).app c)) :
    IsPullback (doldKanLoopInclAt S c) (stdSimplex.isTerminalObj₀.from _)
      (decalageLastFace ((doldKanPresheaf L).obj c)
        (0 : (((Abelian.DoldKan.Γ.obj L).obj (op ⦋0⦌)).obj c : Type u)))
      (SSet.yonedaEquiv.symm
        (0 : (((Abelian.DoldKan.Γ.obj L).obj (op ⦋0⦌)).obj c : Type u))) := by
  have hSq : CommSq (doldKanLoopInclAt S c) (stdSimplex.isTerminalObj₀.from _)
      (decalageLastFace ((doldKanPresheaf L).obj c)
        (0 : (((Abelian.DoldKan.Γ.obj L).obj (op ⦋0⦌)).obj c : Type u)))
      (SSet.yonedaEquiv.symm
        (0 : (((Abelian.DoldKan.Γ.obj L).obj (op ⦋0⦌)).obj c : Type u))) := by
    refine ⟨(doldKanLoopInclAt_comp_lastFace S c).trans ?_⟩
    apply SSet.hom_ext; intro n; ext x; rfl
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk (doldKanLoopInclAt S c) (stdSimplex.isTerminalObj₀.from _) hSq.w) fun s ↦ ?_)
  have hBij (k : ℕ) : Function.Bijective
      (fun x : (((Abelian.DoldKan.Γ.obj K).obj (op ⦋k⦌)).obj c : Type u) ↦
        (⟨(doldKanLoopInclAt S c).app (op ⦋k⦌) x, by
          have h := ConcreteCategory.congr_hom
            (NatTrans.congr_app (doldKanLoopInclAt_comp_lastFace S c) (op ⦋k⦌)) x
          change (((Abelian.DoldKan.Γ.obj L).map (simplexInclLast ⦋k⦌).op).app c)
              ((doldKanLoopShiftComp S k).app c x) = 0
          have hz : (((Abelian.DoldKan.Γ.obj L).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op).app c) 0 = 0 :=
            map_zero _
          exact h.trans hz⟩ :
          { σ : (decalagePointed ((doldKanPresheaf L).obj c)
              (0 : (((Abelian.DoldKan.Γ.obj L).obj (op ⦋0⦌)).obj c : Type u))) _⦋k⦌ //
            (((Abelian.DoldKan.Γ.obj L).map (simplexInclLast ⦋k⦌).op).app c) σ.1 = 0 })) := by
    classical
    let ιK (A : SimplicialObject.Splitting.IndexSet (op ⦋k⦌)) :
        K.X A.1.unop.len ⟶ (Abelian.DoldKan.Γ.obj K).obj (op ⦋k⦌) :=
      ((Γ₀.splitting K).cofan (op ⦋k⦌)).inj A
    let πK (A : SimplicialObject.Splitting.IndexSet (op ⦋k⦌)) :
        (Abelian.DoldKan.Γ.obj K).obj (op ⦋k⦌) ⟶ K.X A.1.unop.len :=
      ((Γ₀.splitting K).isColimit (op ⦋k⦌)).desc
        (Cofan.mk (K.X A.1.unop.len) fun A' ↦ if h : A' = A then eqToHom (by subst h; rfl) else 0)
    let ιL (B : SimplicialObject.Splitting.IndexSet (op ⦋k + 1⦌)) :
        L.X B.1.unop.len ⟶ (Abelian.DoldKan.Γ.obj L).obj (op ⦋k + 1⦌) :=
      ((Γ₀.splitting L).cofan (op ⦋k + 1⦌)).inj B
    let πL (B : SimplicialObject.Splitting.IndexSet (op ⦋k + 1⦌)) :
        (Abelian.DoldKan.Γ.obj L).obj (op ⦋k + 1⦌) ⟶ L.X B.1.unop.len :=
      ((Γ₀.splitting L).isColimit (op ⦋k + 1⦌)).desc
        (Cofan.mk (L.X B.1.unop.len) fun B' ↦ if h : B' = B then eqToHom (by subst h; rfl) else 0)
    let πL0 (A : SimplicialObject.Splitting.IndexSet (op ⦋k⦌)) :
        (Abelian.DoldKan.Γ.obj L).obj (op ⦋k⦌) ⟶ L.X A.1.unop.len :=
      ((Γ₀.splitting L).isColimit (op ⦋k⦌)).desc
        (Cofan.mk (L.X A.1.unop.len) fun A' ↦ if h : A' = A then eqToHom (by subst h; rfl) else 0)
    have hπK_ιK (A A' : SimplicialObject.Splitting.IndexSet (op ⦋k⦌)) :
        ιK A' ≫ πK A = if h : A' = A then eqToHom (by subst h; rfl) else 0 :=
      ((Γ₀.splitting K).isColimit (op ⦋k⦌)).fac _ ⟨A'⟩
    have hπL_ιL (B B' : SimplicialObject.Splitting.IndexSet (op ⦋k + 1⦌)) :
        ιL B' ≫ πL B = if h : B' = B then eqToHom (by subst h; rfl) else 0 :=
      ((Γ₀.splitting L).isColimit (op ⦋k + 1⦌)).fac _ ⟨B'⟩
    have hπL0_ιL0 (A A' : SimplicialObject.Splitting.IndexSet (op ⦋k⦌)) :
        ((Γ₀.splitting L).cofan (op ⦋k⦌)).inj A' ≫ πL0 A =
          if h : A' = A then eqToHom (by subst h; rfl) else 0 :=
      ((Γ₀.splitting L).isColimit (op ⦋k⦌)).fac _ ⟨A'⟩
    have hsumK : ∑ A : SimplicialObject.Splitting.IndexSet (op ⦋k⦌), πK A ≫ ιK A = 𝟙 _ := by
      refine ((Γ₀.splitting K).isColimit (op ⦋k⦌)).hom_ext fun ⟨A'⟩ ↦ ?_
      change ιK A' ≫ (∑ A, πK A ≫ ιK A) = ιK A' ≫ 𝟙 _
      rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single A']
      · rw [← Category.assoc, hπK_ιK]; simp only [↓reduceDIte, eqToHom_refl, Category.id_comp]
      · intro A _ hne
        rw [← Category.assoc, hπK_ιK]; simp only [hne.symm, ↓reduceDIte, zero_comp]
      · intro h; exact absurd (Finset.mem_univ A') h
    have hsumL : ∑ B : SimplicialObject.Splitting.IndexSet (op ⦋k + 1⦌), πL B ≫ ιL B = 𝟙 _ := by
      refine ((Γ₀.splitting L).isColimit (op ⦋k + 1⦌)).hom_ext fun ⟨B'⟩ ↦ ?_
      change ιL B' ≫ (∑ B, πL B ≫ ιL B) = ιL B' ≫ 𝟙 _
      rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single B']
      · rw [← Category.assoc, hπL_ιL]; simp only [↓reduceDIte, eqToHom_refl, Category.id_comp]
      · intro B _ hne
        rw [← Category.assoc, hπL_ιL]; simp only [hne.symm, ↓reduceDIte, zero_comp]
      · intro h; exact absurd (Finset.mem_univ B') h
    have hSuccInj : Function.Injective (indexSetSucc (k := k)) := by
      intro A₁ A₂ h
      have hlen : A₁.1.unop.len = A₂.1.unop.len :=
        Nat.succ.inj (congrArg (fun B : SimplicialObject.Splitting.IndexSet (op ⦋k + 1⦌) ↦ B.1.unop.len) h)
      have h1 : A₁.1 = A₂.1 := congrArg op (SimplexCategory.ext hlen)
      cases A₁ with | mk d₁ e₁ =>
      cases A₂ with | mk d₂ e₂ =>
      dsimp only at h1; subst h1
      congr 1
      have he : simplexSuccMap e₁.1 = simplexSuccMap e₂.1 :=
        congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
      apply Subtype.ext
      rcases d₁ with ⟨⟨m⟩⟩
      ext i
      have hi := congrArg (fun f : ⦋k + 1⦌ ⟶ ⦋m + 1⦌ ↦ f.toOrderHom i.castSucc) he
      change (AugmentedSimplexCategory.tensorHomOf e₁.1 (𝟙 ⦋0⦌)).toOrderHom i.castSucc =
        (AugmentedSimplexCategory.tensorHomOf e₂.1 (𝟙 ⦋0⦌)).toOrderHom i.castSucc at hi
      rw [joinPointMap_castSucc, joinPointMap_castSucc] at hi
      exact congrArg Fin.val (Fin.castSucc_inj.1 hi)
    have hSplit (B : SimplicialObject.Splitting.IndexSet (op ⦋k + 1⦌)) :
        Epi (simplexInclLast ⦋k⦌ ≫ B.e) ∨ ∃ A, indexSetSucc A = B := by
      by_cases hEpi : Epi (simplexInclLast ⦋k⦌ ≫ B.e)
      · exact Or.inl hEpi
      · right
        rcases B with ⟨⟨⟨s⟩⟩, eB, heB⟩
        have hSurj := (SimplexCategory.epi_iff_surjective (f := eB)).1 heB
        have hLast : eB.toOrderHom (Fin.last (k + 1)) = Fin.last s := by
          obtain ⟨a, ha⟩ := hSurj (Fin.last s)
          exact le_antisymm (Fin.le_last _) (ha ▸ eB.toOrderHom.monotone (Fin.le_last a))
        have hNotLast : ∀ i : Fin (k + 1), eB.toOrderHom i.castSucc ≠ Fin.last s := by
          intro i hi
          apply hEpi
          rw [SimplexCategory.epi_iff_surjective]
          intro y
          by_cases hy : y = Fin.last s
          · exact ⟨i, hy ▸ hi⟩
          · obtain ⟨a, ha⟩ := hSurj y
            revert ha
            refine Fin.lastCases ?_ ?_ a
            · intro h; exact absurd (h.symm.trans hLast) hy
            · intro j hj; exact ⟨j, hj⟩
        cases s with
        | zero => exact absurd (Fin.eq_zero _) (hNotLast 0)
        | succ m =>
          let eA : ⦋k⦌ ⟶ ⦋m⦌ :=
            SimplexCategory.Hom.mk
              { toFun := fun i ↦ (eB.toOrderHom i.castSucc).castPred (hNotLast i)
                monotone' := fun i j hij ↦ by
                  change (eB.toOrderHom i.castSucc).val ≤ (eB.toOrderHom j.castSucc).val
                  exact eB.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.2 hij) }
          have : Epi eA := by
            rw [SimplexCategory.epi_iff_surjective]
            intro y
            obtain ⟨a, ha⟩ := hSurj y.castSucc
            revert ha
            refine Fin.lastCases ?_ ?_ a
            · intro h; exact absurd (hLast.symm.trans h) (Fin.castSucc_ne_last y).symm
            · intro j hj
              refine ⟨j, Fin.ext ?_⟩
              change (eB.toOrderHom j.castSucc).val = y.val
              exact congrArg Fin.val hj
          refine ⟨SimplicialObject.Splitting.IndexSet.mk eA, ?_⟩
          dsimp only [indexSetSucc, SimplicialObject.Splitting.IndexSet.mk]
          congr 1
          apply Subtype.ext
          ext a
          refine Fin.lastCases ?_ ?_ a
          · exact congrArg Fin.val ((joinPointMap_last eA).trans hLast.symm)
          · intro i
            apply congrArg Fin.val
            change (AugmentedSimplexCategory.tensorHomOf eA (𝟙 ⦋0⦌)).toOrderHom i.castSucc =
              eB.toOrderHom i.castSucc
            rw [joinPointMap_castSucc]
            exact Fin.castSucc_castPred (eB.toOrderHom i.castSucc) (hNotLast i)
    have hmapK_πL (A : SimplicialObject.Splitting.IndexSet (op ⦋k⦌)) :
        doldKanLoopShiftComp S k ≫ πL (indexSetSucc A) = πK A ≫ S.τ A.1.unop.len := by
      refine ((Γ₀.splitting K).isColimit (op ⦋k⦌)).hom_ext fun ⟨A'⟩ ↦ ?_
      change (ιK A' ≫ doldKanLoopShiftComp S k) ≫ πL (indexSetSucc A) =
        (ιK A' ≫ πK A) ≫ S.τ A.1.unop.len
      rw [doldKanLoopShiftComp_inj, Category.assoc, hπL_ιL, hπK_ιK]
      by_cases h : A' = A
      · subst h; simp only [↓reduceDIte, eqToHom_refl, Category.id_comp]; exact Category.comp_id _
      · have h' : indexSetSucc A' ≠ indexSetSucc A := fun heq ↦ h (hSuccInj heq)
        simp only [h, h', ↓reduceDIte, comp_zero, zero_comp]
    have hInj : Function.Injective ((doldKanLoopShiftComp S k).app c) := by
      intro x y hxy
      have hcomp (A : SimplicialObject.Splitting.IndexSet (op ⦋k⦌)) :
          (πK A).app c x = (πK A).app c y := by
        have hτ : (S.τ A.1.unop.len).app c ((πK A).app c x) =
            (S.τ A.1.unop.len).app c ((πK A).app c y) := by
          have := congrArg ((πL (indexSetSucc A)).app c) hxy
          have h1 := NatTrans.congr_app (hmapK_πL A) c
          have h2 := ConcreteCategory.congr_hom h1 x
          have h3 := ConcreteCategory.congr_hom h1 y
          exact h2.symm.trans (this.trans h3)
        have hMono (m : ℕ) : Mono ((S.τ m).app c) := by
          cases m with
          | zero => exact Limits.mono_of_isLimit_fork hKer0
          | succ m =>
            have : IsIso ((S.τ (m + 1)).app c) := hIsoSucc m
            infer_instance
        have := hMono A.1.unop.len
        exact ((AddCommGrpCat.mono_iff_injective ((S.τ A.1.unop.len).app c)).1 inferInstance) hτ
      have hsumK_c : ∑ A, (πK A).app c ≫ (ιK A).app c = 𝟙 _ := by
        have h := NatTrans.congr_app hsumK c
        rw [NatTrans.app_sum] at h
        exact h
      have hx := ConcreteCategory.congr_hom hsumK_c x
      have hy := ConcreteCategory.congr_hom hsumK_c y
      simp only [ConcreteCategory.id_apply] at hx hy
      rw [← hx, ← hy, addCommGrpCat_sum_apply, addCommGrpCat_sum_apply]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      change (ιK A).app c ((πK A).app c x) = (ιK A).app c ((πK A).app c y)
      rw [hcomp A]
    refine ⟨fun x y hxy ↦ hInj (congrArg (fun z ↦ z.1.1) hxy), ?_⟩
    rintro ⟨⟨σ, hLastV⟩, hLastF⟩
    have hTypeI (B : SimplicialObject.Splitting.IndexSet (op ⦋k + 1⦌))
        (hB : Epi (simplexInclLast ⦋k⦌ ≫ B.e)) : (πL B).app c σ = 0 := by
      let A₀ : SimplicialObject.Splitting.IndexSet (op ⦋k⦌) :=
        SimplicialObject.Splitting.IndexSet.mk (simplexInclLast ⦋k⦌ ≫ B.e)
      have hProj : (Abelian.DoldKan.Γ.obj L).map (simplexInclLast ⦋k⦌).op ≫ πL0 A₀ = πL B := by
        refine ((Γ₀.splitting L).isColimit (op ⦋k + 1⦌)).hom_ext fun ⟨B'⟩ ↦ ?_
        change (ιL B' ≫ (Γ₀.obj L).map (simplexInclLast ⦋k⦌).op) ≫ πL0 A₀ = ιL B' ≫ πL B
        rcases hSplit B' with hEpi' | ⟨A', rfl⟩
        · have hfac : (simplexInclLast ⦋k⦌ ≫ B'.e) ≫ 𝟙 B'.1.unop =
              (simplexInclLast ⦋k⦌).op.unop ≫ B'.e := Category.comp_id _
          rw [Γ₀.Obj.map_on_summand L B' (simplexInclLast ⦋k⦌).op hfac,
            Γ₀.Obj.Termwise.mapMono_id, Category.id_comp, hπL0_ιL0, hπL_ιL]
          have hIff : SimplicialObject.Splitting.IndexSet.mk (simplexInclLast ⦋k⦌ ≫ B'.e) = A₀ ↔
              B' = B := by
            constructor
            · intro heq
              have h1 : B'.1 = B.1 := congrArg (·.1) heq
              cases B' with | mk d₁ e₁ =>
              cases B with | mk d₂ e₂ =>
              dsimp only at h1; subst h1
              congr 1
              apply Subtype.ext
              have h2 : simplexInclLast ⦋k⦌ ≫ e₁.1 = simplexInclLast ⦋k⦌ ≫ e₂.1 :=
                congrArg Subtype.val (eq_of_heq (Sigma.mk.inj heq).2)
              ext a
              refine Fin.lastCases ?_ ?_ a
              · have hs1 : e₁.1.toOrderHom (Fin.last (k + 1)) = Fin.last d₁.unop.len := by
                  obtain ⟨x, hx⟩ := (SimplexCategory.epi_iff_surjective (f := e₁.1)).1 e₁.2
                    (Fin.last d₁.unop.len)
                  exact le_antisymm (Fin.le_last _) (hx ▸ e₁.1.toOrderHom.monotone (Fin.le_last x))
                have hs2 : e₂.1.toOrderHom (Fin.last (k + 1)) = Fin.last d₁.unop.len := by
                  obtain ⟨x, hx⟩ := (SimplexCategory.epi_iff_surjective (f := e₂.1)).1 e₂.2
                    (Fin.last d₁.unop.len)
                  exact le_antisymm (Fin.le_last _) (hx ▸ e₂.1.toOrderHom.monotone (Fin.le_last x))
                exact congrArg Fin.val (hs1.trans hs2.symm)
              · intro i; exact congrArg (fun f : ⦋k⦌ ⟶ d₁.unop ↦ (f.toOrderHom i).val) h2
            · rintro rfl; rfl
          by_cases hB' : B' = B
          · subst hB'; dsimp only [A₀]; simp only [↓reduceDIte]
          · have h1 : SimplicialObject.Splitting.IndexSet.mk (simplexInclLast ⦋k⦌ ≫ B'.e) ≠ A₀ :=
              fun h ↦ hB' (hIff.1 h)
            simp only [h1, hB', ↓reduceDIte]
        · have hne : indexSetSucc A' ≠ B := by
            rintro rfl
            have : Epi (simplexInclLast ⦋k⦌ ≫ (indexSetSucc A').e) := hB
            obtain ⟨i, hi⟩ := (SimplexCategory.epi_iff_surjective
              (f := simplexInclLast ⦋k⦌ ≫ (indexSetSucc A').e)).1 inferInstance
              (Fin.last (A'.1.unop.len + 1))
            change (AugmentedSimplexCategory.tensorHomOf A'.e (𝟙 ⦋0⦌)).toOrderHom i.castSucc =
              Fin.last (A'.1.unop.len + 1) at hi
            rw [joinPointMap_castSucc] at hi
            exact Fin.castSucc_ne_last _ hi
          have : Mono (simplexInclLast A'.1.unop) := by
            rw [SimplexCategory.mono_iff_injective]; intro a b hab; exact Fin.castSucc_inj.1 hab
          have hfac : A'.e ≫ simplexInclLast A'.1.unop =
              (simplexInclLast ⦋k⦌).op.unop ≫ (indexSetSucc A').e :=
            (simplexInclLast_comp_succ A'.e).symm
          rw [Γ₀.Obj.map_on_summand L (indexSetSucc A') (simplexInclLast ⦋k⦌).op hfac]
          have hne2 : (⦋A'.1.unop.len + 1⦌ : SimplexCategory) ≠ A'.1.unop := fun h ↦ by
            have := congrArg SimplexCategory.len h; simp at this
          have hnot : ¬ Isδ₀ (simplexInclLast A'.1.unop) := fun h ↦ h.2 rfl
          rw [Γ₀.Obj.Termwise.mapMono_eq_zero L _ hne2 hnot, zero_comp, zero_comp, hπL_ιL]
          simp only [hne, ↓reduceDIte]
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hProj c) σ
      change (πL0 A₀).app c (((Abelian.DoldKan.Γ.obj L).map (simplexInclLast ⦋k⦌).op).app c σ) =
        (πL B).app c σ at h
      rw [hLastF, map_zero] at h
      exact h.symm
    have hEpiConst : Epi (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0) :=
      (SimplexCategory.epi_iff_surjective (f := SimplexCategory.const ⦋k⦌ ⦋0⦌ 0)).2 fun y ↦
        ⟨0, by
          ext
          have hy := y.isLt
          have h0 := ((SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).toOrderHom 0).isLt
          simp only [SimplexCategory.len_mk] at hy h0
          omega⟩
    let A₀ : SimplicialObject.Splitting.IndexSet (op ⦋k⦌) :=
      SimplicialObject.Splitting.IndexSet.mk (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0)
    have hA₀_uniq (A : SimplicialObject.Splitting.IndexSet (op ⦋k⦌)) (h0 : A.1.unop.len = 0) :
        A = A₀ := by
      cases A with | mk d e =>
      have hd : d = op ⦋0⦌ := congrArg op (SimplexCategory.ext h0)
      subst hd
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      ext i
      have hi1 := (e.1.toOrderHom i).isLt
      have hi2 := ((SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).toOrderHom i).isLt
      simp only [SimplexCategory.len_mk] at hi1 hi2
      omega
    have hsumL_c : ∑ B, (πL B).app c ≫ (ιL B).app c = 𝟙 _ := by
      have h := NatTrans.congr_app hsumL c
      rw [NatTrans.app_sum] at h
      exact h
    have hLastV_A₀ : (L.d 1 0).app c ((πL (indexSetSucc A₀)).app c σ) = 0 := by
      have hσ := ConcreteCategory.congr_hom hsumL_c σ
      simp only [ConcreteCategory.id_apply] at hσ
      have hV : (((Abelian.DoldKan.Γ.obj L).map (simplexLastVertex ⦋k⦌).op).app c) σ = 0 := hLastV
      rw [← hσ, addCommGrpCat_sum_apply, _root_.map_sum] at hV
      have hTermEq (B : SimplicialObject.Splitting.IndexSet (op ⦋k + 1⦌)) :
          (((Abelian.DoldKan.Γ.obj L).map (simplexLastVertex ⦋k⦌).op).app c)
              (((πL B).app c ≫ (ιL B).app c) σ) =
            if B = indexSetSucc A₀ then
              (((Γ₀.splitting L).cofan (op ⦋0⦌)).inj
                (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌))).app c
                ((L.d 1 0).app c ((πL (indexSetSucc A₀)).app c σ))
            else 0 := by
        rcases hSplit B with hEpi | ⟨A, rfl⟩
        · have hne : B ≠ indexSetSucc A₀ := by
            rintro rfl
            have : Epi (simplexInclLast ⦋k⦌ ≫ (indexSetSucc A₀).e) := hEpi
            obtain ⟨i, hi⟩ := (SimplexCategory.epi_iff_surjective
              (f := simplexInclLast ⦋k⦌ ≫ (indexSetSucc A₀).e)).1 inferInstance (Fin.last 1)
            have hi' : (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0)
                (𝟙 ⦋0⦌)).toOrderHom i.castSucc = Fin.last 1 := hi
            rw [joinPointMap_castSucc] at hi'
            exact Fin.castSucc_ne_last _ hi'
          simp only [hne, ↓reduceIte]
          change (((Abelian.DoldKan.Γ.obj L).map (simplexLastVertex ⦋k⦌).op).app c)
            ((ιL B).app c ((πL B).app c σ)) = 0
          rw [hTypeI B hEpi, map_zero, map_zero]
        · let i0 : ⦋0⦌ ⟶ ⦋A.1.unop.len + 1⦌ := simplexLastVertex A.1.unop
          have : Mono i0 := by
            rw [SimplexCategory.mono_iff_injective]; intro a b _
            exact Fin.ext (by have ha := a.isLt; have hb := b.isLt; simp only [SimplexCategory.len_mk] at ha hb; omega)
          have hfac : 𝟙 ⦋0⦌ ≫ i0 =
              (simplexLastVertex ⦋k⦌).op.unop ≫ (indexSetSucc A).e := by
            rw [Category.id_comp]; exact (simplexLastVertex_comp_succ A.e).symm
          have hComp : ιL (indexSetSucc A) ≫ (Abelian.DoldKan.Γ.obj L).map (simplexLastVertex ⦋k⦌).op =
              Γ₀.Obj.Termwise.mapMono L i0 ≫
                ((Γ₀.splitting L).cofan (op ⦋0⦌)).inj
                  (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)) :=
            Γ₀.Obj.map_on_summand L (indexSetSucc A) (simplexLastVertex ⦋k⦌).op hfac
          have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hComp c)
            ((πL (indexSetSucc A)).app c σ)
          change ((ιL (indexSetSucc A) ≫ (Abelian.DoldKan.Γ.obj L).map
              (simplexLastVertex ⦋k⦌).op).app c) ((πL (indexSetSucc A)).app c σ) = _
          rw [hApp]
          by_cases h0 : A.1.unop.len = 0
          · have hA : A = A₀ := hA₀_uniq A h0
            subst hA
            simp only [↓reduceIte]
            have hδ0 : Isδ₀ i0 := ⟨rfl, by
              intro h
              have h1 : (simplexLastVertex ⦋0⦌).toOrderHom 0 = (1 : Fin 2) := rfl
              exact Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0) (h1.symm.trans h)⟩
            rw [Γ₀.Obj.Termwise.mapMono_δ₀' L i0 hδ0]; rfl
          · have hne : indexSetSucc A ≠ indexSetSucc A₀ := fun h ↦ by
              have hlen := congrArg
                (fun X : SimplicialObject.Splitting.IndexSet (op ⦋k + 1⦌) ↦ X.1.unop.len) h
              change A.1.unop.len + 1 = 0 + 1 at hlen
              omega
            simp only [hne, ↓reduceIte]
            have hne' : (⦋A.1.unop.len + 1⦌ : SimplexCategory) ≠ ⦋0⦌ := fun h ↦ by
              have := congrArg SimplexCategory.len h; simp at this
            have hnot : ¬ Isδ₀ i0 := fun h ↦ by
              have h1 : A.1.unop.len + 1 = 0 + 1 := h.1
              omega
            rw [Γ₀.Obj.Termwise.mapMono_eq_zero L i0 hne' hnot, zero_comp]; rfl
      simp only [hTermEq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hV
      have : Mono ((((Γ₀.splitting L).cofan (op ⦋0⦌)).inj
          (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌))).app c) := by
        let inv0 : (Abelian.DoldKan.Γ.obj L).obj (op ⦋0⦌) ⟶ L.X 0 :=
          ((Γ₀.splitting L).isColimit (op ⦋0⦌)).desc
            (Cofan.mk (L.X 0) fun A' ↦ eqToHom (by
              have : A'.1.unop.len = 0 := by
                have hsurj := (SimplexCategory.epi_iff_surjective (f := A'.e)).1 A'.2.2
                have hcard := Fintype.card_le_of_surjective _ hsurj
                simp only [Fintype.card_fin] at hcard; omega
              change L.X A'.1.unop.len = L.X 0
              rw [this]))
        have hsec : (((Γ₀.splitting L).cofan (op ⦋0⦌)).inj
            (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌))).app c ≫ inv0.app c = 𝟙 _ := by
          have h : ((Γ₀.splitting L).cofan (op ⦋0⦌)).inj
              (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)) ≫ inv0 = 𝟙 _ := by
            dsimp only [inv0]
            have hfac := ((Γ₀.splitting L).isColimit (op ⦋0⦌)).fac
              (Cofan.mk (L.X 0) fun A' ↦ eqToHom (by
                have : A'.1.unop.len = 0 := by
                  have hsurj := (SimplexCategory.epi_iff_surjective (f := A'.e)).1 A'.2.2
                  have hcard := Fintype.card_le_of_surjective _ hsurj
                  simp only [Fintype.card_fin] at hcard; omega
                change L.X A'.1.unop.len = L.X 0
                rw [this]))
              ⟨SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)⟩
            exact hfac.trans (eqToHom_refl (L.X 0) rfl)
          exact NatTrans.congr_app h c
        exact SplitMono.mono ⟨inv0.app c, hsec⟩
      exact ((AddCommGrpCat.mono_iff_injective _).1 inferInstance) (hV.trans (map_zero _).symm)
    have hLift (A : SimplicialObject.Splitting.IndexSet (op ⦋k⦌)) :
        ∃ y : (K.X A.1.unop.len).obj c,
          (S.τ A.1.unop.len).app c y = (πL (indexSetSucc A)).app c σ := by
      by_cases h0 : A.1.unop.len = 0
      · have hA : A = A₀ := hA₀_uniq A h0
        subst hA
        exact (ShortComplex.ab_exact_iff
          (ShortComplex.mk ((S.τ 0).app c) ((L.d 1 0).app c) (NatTrans.congr_app S.d_zero c))).1
          (ShortComplex.exact_of_f_is_kernel _ hKer0) _ hLastV_A₀
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have : IsIso ((S.τ A.1.unop.len).app c) := hm.symm ▸ hIsoSucc m
        refine ⟨(inv ((S.τ A.1.unop.len).app c)) ((πL (indexSetSucc A)).app c σ), ?_⟩
        have h1 : (inv ((S.τ A.1.unop.len).app c) ≫ (S.τ A.1.unop.len).app c)
            ((πL (indexSetSucc A)).app c σ) = (πL (indexSetSucc A)).app c σ := by
          rw [IsIso.inv_hom_id]; rfl
        exact h1
    choose y hy using hLift
    let x : (((Abelian.DoldKan.Γ.obj K).obj (op ⦋k⦌)).obj c : Type u) := ∑ A, (ιK A).app c (y A)
    refine ⟨x, Subtype.ext (Subtype.ext ?_)⟩
    change (doldKanLoopShiftComp S k).app c x = σ
    have hσ := ConcreteCategory.congr_hom hsumL_c σ
    simp only [ConcreteCategory.id_apply] at hσ
    rw [← hσ, addCommGrpCat_sum_apply]
    change (doldKanLoopShiftComp S k).app c (∑ A, (ιK A).app c (y A)) =
      ∑ B, (ιL B).app c ((πL B).app c σ)
    rw [_root_.map_sum]
    have hLHS (A : SimplicialObject.Splitting.IndexSet (op ⦋k⦌)) :
        (doldKanLoopShiftComp S k).app c ((ιK A).app c (y A)) =
          (ιL (indexSetSucc A)).app c ((πL (indexSetSucc A)).app c σ) := by
      have h1 : ιK A ≫ doldKanLoopShiftComp S k = S.τ A.1.unop.len ≫ ιL (indexSetSucc A) :=
        doldKanLoopShiftComp_inj S k A
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 c) (y A)
      exact h2.trans (congrArg ((ιL (indexSetSucc A)).app c) (hy A))
    simp_rw [hLHS]
    rw [← Finset.sum_image (g := indexSetSucc)
      (f := fun B ↦ (ιL B).app c ((πL B).app c σ)) (fun a _ b _ h ↦ hSuccInj h)]
    refine Finset.sum_subset (Finset.subset_univ _) fun B _ hBnot ↦ ?_
    rcases hSplit B with hEpi | ⟨A, rfl⟩
    · rw [hTypeI B hEpi, map_zero]
    · exact absurd (Finset.mem_image_of_mem indexSetSucc (Finset.mem_univ A)) hBnot
  let e (k : ℕ) := Equiv.ofBijective _ (hBij k)
  let lift : s.pt ⟶ (doldKanPresheaf K).obj c :=
    { app := fun n ↦ ↾fun z ↦ (e n.unop.len).symm ⟨s.fst.app n z, by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition n) z
        let z0L : (((Abelian.DoldKan.Γ.obj L).obj (op ⦋0⦌)).obj c : Type u) := 0
        let f0 : (Δ[0] : SSet.{u}) ⟶ (doldKanPresheaf L).obj c :=
          SSet.yonedaEquiv.symm (z0L : ((doldKanPresheaf L).obj c) _⦋0⦌)
        have hconst : f0 = SSet.const (z0L : ((doldKanPresheaf L).obj c) _⦋0⦌) :=
          SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const])
        have hrhs : (s.snd ≫ f0).app n z =
            (0 : (((Abelian.DoldKan.Γ.obj L).obj n).obj c : Type u)) := by
          rw [hconst]
          exact map_zero
            (((Abelian.DoldKan.Γ.obj L).map (SimplexCategory.const n.unop ⦋0⦌ 0).op).app c).hom
        exact h.trans hrhs⟩
      naturality := fun {m n} f ↦ by
        rcases m with ⟨⟨k⟩⟩; rcases n with ⟨⟨k'⟩⟩
        ext z
        apply (e k').injective
        apply Subtype.ext
        change ((e k') ((e k').symm _)).val =
          ((e k') (((doldKanPresheaf K).obj c).map f ((e k).symm _))).val
        rw [Equiv.apply_symm_apply]
        change s.fst.app (op ⦋k'⦌) (s.pt.map f z) =
          (((doldKanPresheaf K).obj c).map f ≫ (doldKanLoopInclAt S c).app (op ⦋k'⦌)) ((e k).symm _)
        rw [(doldKanLoopInclAt S c).naturality f]
        change s.fst.app (op ⦋k'⦌) (s.pt.map f z) =
          (decalagePointed ((doldKanPresheaf L).obj c)
            (0 : (((Abelian.DoldKan.Γ.obj L).obj (op ⦋0⦌)).obj c : Type u))).map f
            ((doldKanLoopInclAt S c).app (op ⦋k⦌) ((e k).symm _))
        have hEq : ∀ w, (doldKanLoopInclAt S c).app (op ⦋k⦌) ((e k).symm w) = w.1 := fun w ↦
          congrArg Subtype.val ((e k).apply_symm_apply w)
        rw [hEq]
        exact ConcreteCategory.congr_hom (s.fst.naturality f) z }
  refine ⟨lift, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _, fun {m} hm1 _ ↦ ?_⟩
  · apply SSet.hom_ext; intro n; rcases n with ⟨⟨k⟩⟩; ext z
    exact congrArg Subtype.val ((e k).apply_symm_apply _)
  · apply SSet.hom_ext; intro n; rcases n with ⟨⟨k⟩⟩; ext z
    apply (e k).injective
    apply Subtype.ext
    change ((e k) (m.app (op ⦋k⦌) z)).val = ((e k) ((e k).symm _)).val
    rw [Equiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hm1 (op ⦋k⦌)) z

/-- The `ChainLoopShift` for `D_n(R) ⟶ D_{n+1}(R)` in `Cᵒᵖ ⥤ AddCommGrpCat.{u}`. -/
private def truncatedResolutionLoopShift (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u}]
    {A : Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A) (n : ℕ) :
    ChainLoopShift
      (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
        (truncatedResolutionChain R n))
      (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
        (truncatedResolutionChain R (n + 1))) where
  τ m :=
    match m with
    | 0 => (sheafToPresheaf J AddCommGrpCat.{u}).map (R.cocomplex.iCycles n)
    | m + 1 =>
      eqToHom (by
        change (truncatedResolutionObj R n (m + 1)).obj =
          (truncatedResolutionObj R (n + 1) (m + 2)).obj
        dsimp only [truncatedResolutionObj]
        by_cases h : m + 1 ≤ n
        · have h2 : m + 2 ≤ n + 1 := by omega
          have hsub : n - (m + 1) = n + 1 - (m + 2) := by omega
          simp only [h, h2, ↓reduceIte, hsub]
        · have h2 : ¬ m + 2 ≤ n + 1 := by omega
          simp only [h, h2, ↓reduceIte])
  comm_d m := by
    cases m with
    | zero =>
      change ((truncatedResolutionChain R n).d 1 0).hom ≫ (R.cocomplex.iCycles n).hom =
        eqToHom _ ≫ ((truncatedResolutionChain R (n + 1)).d 2 1).hom
      rw [truncatedResolutionChain_d, truncatedResolutionChain_d]
      dsimp only [truncatedResolutionD]
      by_cases hn : 1 ≤ n
      · have h2 : 2 ≤ n + 1 := by omega
        have h1 : 1 ≤ n + 1 := by omega
        simp only [hn, h2, ↓reduceDIte]
        have hsub : n - 1 = n + 1 - 2 := by omega
        have hsub2 : n = n + 1 - 1 := by omega
        have htc : R.cocomplex.toCycles (n - 1) n ≫ R.cocomplex.iCycles n =
            R.cocomplex.d (n - 1) n := HomologicalComplex.toCycles_i R.cocomplex (n - 1) n
        have hEq :
            (eqToHom (by simp [truncatedResolutionObj, hn] :
                truncatedResolutionObj R n 1 = R.cocomplex.X (n - 1)) ≫
                R.cocomplex.toCycles (n - 1) n) ≫
              R.cocomplex.iCycles n =
            eqToHom (by
                dsimp only [truncatedResolutionObj]
                simp only [hn, h2, ↓reduceIte, hsub] :
                truncatedResolutionObj R n 1 = truncatedResolutionObj R (n + 1) 2) ≫
              eqToHom (by simp [truncatedResolutionObj, h2] :
                truncatedResolutionObj R (n + 1) 2 = R.cocomplex.X (n + 1 - 2)) ≫
              R.cocomplex.d (n + 1 - 2) (n + 1 - 1) ≫
              eqToHom (by simp [truncatedResolutionObj, h1] :
                R.cocomplex.X (n + 1 - 1) = truncatedResolutionObj R (n + 1) 1) := by
          rw [Category.assoc, htc, homologicalComplex_d_eqToHom R.cocomplex hsub hsub2]
          simp only [eqToHom_trans_assoc]
        have h_eqToHom : ∀ {X Y : Sheaf J AddCommGrpCat.{u}} (h : X = Y),
            (eqToHom h).hom = eqToHom (congrArg (·.obj) h) := by rintro _ _ rfl; rfl
        have h1 := congrArg (fun g ↦ g.hom) hEq
        simpa only [ObjectProperty.FullSubcategory.comp_hom, h_eqToHom] using h1
      · have h2 : ¬ 2 ≤ n + 1 := by omega
        simp [hn, h2]
    | succ m =>
      change ((truncatedResolutionChain R n).d (m + 2) (m + 1)).hom ≫ eqToHom _ =
        eqToHom _ ≫ ((truncatedResolutionChain R (n + 1)).d (m + 3) (m + 2)).hom
      rw [truncatedResolutionChain_d, truncatedResolutionChain_d]
      dsimp only [truncatedResolutionD]
      by_cases hle : m + 2 ≤ n
      · have hle' : m + 3 ≤ n + 1 := by omega
        have hk : m + 1 ≤ n := by omega
        have hk' : m + 2 ≤ n + 1 := by omega
        simp only [hle, hle', ↓reduceDIte]
        have hsub1 : n - (m + 2) = n + 1 - (m + 3) := by omega
        have hsub2 : n - (m + 1) = n + 1 - (m + 2) := by omega
        have hEq :
            (eqToHom (by simp [truncatedResolutionObj, hle] :
                truncatedResolutionObj R n (m + 2) = R.cocomplex.X (n - (m + 2))) ≫
                R.cocomplex.d (n - (m + 2)) (n - (m + 1)) ≫
                eqToHom (by simp [truncatedResolutionObj, hk] :
                  R.cocomplex.X (n - (m + 1)) = truncatedResolutionObj R n (m + 1))) ≫
              eqToHom (by
                dsimp only [truncatedResolutionObj]; simp only [hk, hk', ↓reduceIte, hsub2] :
                truncatedResolutionObj R n (m + 1) = truncatedResolutionObj R (n + 1) (m + 2)) =
            eqToHom (by
                dsimp only [truncatedResolutionObj]; simp only [hle, hle', ↓reduceIte, hsub1] :
                truncatedResolutionObj R n (m + 2) = truncatedResolutionObj R (n + 1) (m + 3)) ≫
              (eqToHom (by simp [truncatedResolutionObj, hle'] :
                truncatedResolutionObj R (n + 1) (m + 3) = R.cocomplex.X (n + 1 - (m + 3))) ≫
                R.cocomplex.d (n + 1 - (m + 3)) (n + 1 - (m + 2)) ≫
                eqToHom (by simp [truncatedResolutionObj, hk'] :
                  R.cocomplex.X (n + 1 - (m + 2)) = truncatedResolutionObj R (n + 1) (m + 2))) := by
          rw [homologicalComplex_d_eqToHom R.cocomplex hsub1 hsub2]
          simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
        have h_eqToHom : ∀ {X Y : Sheaf J AddCommGrpCat.{u}} (h : X = Y),
            (eqToHom h).hom = eqToHom (congrArg (·.obj) h) := by rintro _ _ rfl; rfl
        have h1 := congrArg (fun g ↦ g.hom) hEq
        simpa only [ObjectProperty.FullSubcategory.comp_hom, h_eqToHom] using h1
      · have hle' : ¬ m + 3 ≤ n + 1 := by omega
        simp [hle, hle']
  d_zero := by
    change (R.cocomplex.iCycles n).hom ≫ ((truncatedResolutionChain R (n + 1)).d 1 0).hom = 0
    rw [truncatedResolutionChain_d]
    dsimp only [truncatedResolutionD]
    have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    simp only [h1, ↓reduceDIte]
    have hzero : R.cocomplex.iCycles n ≫
        eqToHom (by simp : (R.cocomplex.X n) = R.cocomplex.X (n + 1 - 1)) ≫
        R.cocomplex.toCycles (n + 1 - 1) (n + 1) = 0 := by
      rw [← cancel_mono (R.cocomplex.iCycles (n + 1)), Category.assoc, Category.assoc,
        HomologicalComplex.toCycles_i, zero_comp]
      have hsub : n = n + 1 - 1 := (Nat.add_sub_cancel n 1).symm
      have hd := homologicalComplex_d_eqToHom R.cocomplex hsub (rfl : n + 1 = n + 1)
      rw [← Category.assoc]
      have h2 : eqToHom (by simp : R.cocomplex.X n = R.cocomplex.X (n + 1 - 1)) ≫
          R.cocomplex.d (n + 1 - 1) (n + 1) = R.cocomplex.d n (n + 1) := by
        rw [hd]; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rw [Category.assoc, h2]
      exact R.cocomplex.iCycles_d n (n + 1)
    simpa [Category.assoc] using congrArg (sheafToPresheaf J AddCommGrpCat.{u}).map hzero

/-- Strictly natural presheaf map `D_n(R) ⟶ strictLoopSpace (D_{n+1}(R)) 0`. -/
private def doldKanResolutionLoopMap (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u}]
    {A : Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A) (n : ℕ) :
    doldKanResolutionPresheaf J R n ⟶
      strictLoopSpace (doldKanResolutionPresheaf J R (n + 1))
        (doldKanPresheafZeroMap
          (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
            (truncatedResolutionChain R (n + 1)))) :=
  let L := ((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
    (truncatedResolutionChain R (n + 1))
  let S := truncatedResolutionLoopShift J R n
  let toPath : doldKanResolutionPresheaf J R n ⟶
      strictPathSpace (doldKanResolutionPresheaf J R (n + 1))
        (doldKanPresheafZeroMap L) :=
    pullback.lift
      { app := fun c ↦
          doldKanLoopInclAt S c ≫
            decalageToIhom ((doldKanResolutionPresheaf J R (n + 1)).obj c)
              (0 : (((Abelian.DoldKan.Γ.obj L).obj (op ⦋0⦌)).obj c : Type u))
        naturality := fun c d f ↦ by
          have hDecNat :
              (doldKanResolutionPresheaf J R n).map f ≫ doldKanLoopInclAt S d =
              doldKanLoopInclAt S c ≫
                decalagePointedMap ((doldKanResolutionPresheaf J R (n + 1)).map f) (by
                  change (((Abelian.DoldKan.Γ.obj L).obj (op ⦋0⦌)).map f) 0 = 0
                  exact map_zero _) := by
            apply SSet.hom_ext; intro m; rcases m with ⟨⟨k⟩⟩; ext x
            apply Subtype.ext
            exact ConcreteCategory.congr_hom ((doldKanLoopShiftComp S k).naturality f) x
          change (doldKanResolutionPresheaf J R n).map f ≫
              doldKanLoopInclAt S d ≫ decalageToIhom _ _ =
            (doldKanLoopInclAt S c ≫ decalageToIhom _ _) ≫
              (ihom (Δ[1] : SSet.{u})).map ((doldKanResolutionPresheaf J R (n + 1)).map f)
          rw [← Category.assoc, hDecNat, Category.assoc, decalageToIhom_naturality,
            ← Category.assoc] }
      ((isTerminal_terminalSimplicialPresheaf (C := C)).from _)
      (by
        apply NatTrans.ext; funext c
        change (doldKanLoopInclAt S c ≫ decalageToIhom _ _) ≫ cotensorEval1SSet _ =
          stdSimplex.isTerminalObj₀.from _ ≫ SSet.const _
        rw [Category.assoc, decalageToIhom_eval1]
        apply SSet.hom_ext; intro m; ext x; rfl)
  pullback.lift toPath ((isTerminal_terminalSimplicialPresheaf (C := C)).from _) (by
    change toPath ≫ pullback.fst (cotensorEval1 (doldKanResolutionPresheaf J R (n + 1)))
        (doldKanPresheafZeroMap L) ≫ cotensorEval0 (doldKanResolutionPresheaf J R (n + 1)) = _
    rw [← Category.assoc, pullback.lift_fst]
    apply NatTrans.ext; funext c
    change (doldKanLoopInclAt S c ≫ decalageToIhom _ _) ≫ cotensorEval0SSet _ =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const _
    rw [Category.assoc, decalageToIhom_eval0, doldKanLoopInclAt_comp_lastFace]
    apply SSet.hom_ext; intro m; ext x; rfl)

/-- **Strict naturality** of `doldKanResolutionLoopMap` in every morphism of injective resolutions
`φ : RA.cocomplex ⟶ RB.cocomplex`. -/
private theorem doldKanResolutionLoopMap_naturality (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u}]
    {A B : Sheaf J AddCommGrpCat.{u}}
    (RA : InjectiveResolution A) (RB : InjectiveResolution B)
    (φ : RA.cocomplex ⟶ RB.cocomplex) (n : ℕ) :
    doldKanResolutionLoopMap J RA n ≫
      strictLoopMap
        (doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
          (truncatedResolutionChainMap φ (n + 1))))
        (doldKanPresheafZeroMap_comp _) =
      doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
        (truncatedResolutionChainMap φ n)) ≫
      doldKanResolutionLoopMap J RB n := by
  let φn := ((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
    (truncatedResolutionChainMap φ n)
  let φn1 := ((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
    (truncatedResolutionChainMap φ (n + 1))
  let SA := truncatedResolutionLoopShift J RA n
  let SB := truncatedResolutionLoopShift J RB n
  have hComm (m : ℕ) : φn.f m ≫ SB.τ m = SA.τ m ≫ φn1.f (m + 1) := by
    cases m with
    | zero =>
      dsimp only [φn, φn1, SA, SB, truncatedResolutionLoopShift]
      have h0 : (truncatedResolutionChainMap φ n).f 0 = HomologicalComplex.cyclesMap φ n := rfl
      have h1 : HomologicalComplex.cyclesMap φ n ≫ RB.cocomplex.iCycles n =
          RA.cocomplex.iCycles n ≫ φ.f n := HomologicalComplex.cyclesMap_i φ n
      have h2 : (truncatedResolutionChainMap φ (n + 1)).f 1 =
          eqToHom (by simp [truncatedResolutionObj]) ≫ φ.f n ≫
            eqToHom (by simp [truncatedResolutionObj]) := by
        dsimp only [truncatedResolutionChainMap]
        simp
      have hEq : (truncatedResolutionChainMap φ n).f 0 ≫ RB.cocomplex.iCycles n =
          RA.cocomplex.iCycles n ≫ (truncatedResolutionChainMap φ (n + 1)).f 1 := by
        rw [h0, h1, h2]; simp
      have hMap := congrArg (sheafToPresheaf J AddCommGrpCat.{u}).map hEq
      simp only [Functor.map_comp] at hMap
      exact hMap
    | succ r =>
      dsimp only [SA, SB, truncatedResolutionLoopShift, φn, φn1]
      change ((truncatedResolutionChainMap φ n).f (r + 1)).hom ≫ eqToHom _ =
        eqToHom _ ≫ ((truncatedResolutionChainMap φ (n + 1)).f (r + 2)).hom
      dsimp only [truncatedResolutionChainMap]
      by_cases hle : r + 1 ≤ n
      · have hle2 : r + 2 ≤ n + 1 := by omega
        have hsub : n - (r + 1) = n + 1 - (r + 2) := by omega
        simp only [hle, hle2, ↓reduceDIte]
        have hEq :
            (eqToHom (by simp [truncatedResolutionObj, hle] :
                truncatedResolutionObj RA n (r + 1) = RA.cocomplex.X (n - (r + 1))) ≫
                φ.f (n - (r + 1)) ≫
                eqToHom (by simp [truncatedResolutionObj, hle] :
                  RB.cocomplex.X (n - (r + 1)) = truncatedResolutionObj RB n (r + 1))) ≫
              eqToHom (by
                dsimp only [truncatedResolutionObj]; simp only [hle, hle2, ↓reduceIte, hsub] :
                truncatedResolutionObj RB n (r + 1) = truncatedResolutionObj RB (n + 1) (r + 2)) =
            eqToHom (by
                dsimp only [truncatedResolutionObj]; simp only [hle, hle2, ↓reduceIte, hsub] :
                truncatedResolutionObj RA n (r + 1) = truncatedResolutionObj RA (n + 1) (r + 2)) ≫
              (eqToHom (by simp [truncatedResolutionObj, hle2] :
                truncatedResolutionObj RA (n + 1) (r + 2) = RA.cocomplex.X (n + 1 - (r + 2))) ≫
                φ.f (n + 1 - (r + 2)) ≫
                eqToHom (by simp [truncatedResolutionObj, hle2] :
                  RB.cocomplex.X (n + 1 - (r + 2)) = truncatedResolutionObj RB (n + 1) (r + 2))) := by
          rw [homologicalComplex_hom_f_eqToHom φ hsub]
          simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
        have h_eqToHom : ∀ {X Y : Sheaf J AddCommGrpCat.{u}} (h : X = Y),
            (eqToHom h).hom = eqToHom (congrArg (·.obj) h) := by rintro _ _ rfl; rfl
        have h1 := congrArg (fun g ↦ g.hom) hEq
        simpa only [ObjectProperty.FullSubcategory.comp_hom, h_eqToHom] using h1
      · have hle2 : ¬ r + 2 ≤ n + 1 := by omega
        simp [hle, hle2]
  have hMapInj {K₁ K₂ : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ} (ψ : K₁ ⟶ K₂)
      (k : ℕ) (A' : SimplicialObject.Splitting.IndexSet (op ⦋k⦌)) :
      ((Γ₀.splitting K₁).cofan (op ⦋k⦌)).inj A' ≫ (Abelian.DoldKan.Γ.map ψ).app (op ⦋k⦌) =
        ψ.f A'.1.unop.len ≫ ((Γ₀.splitting K₂).cofan (op ⦋k⦌)).inj A' :=
    (Γ₀.splitting K₁).ι_desc _ _ A'
  have hShiftNat (k : ℕ) :
      ((Abelian.DoldKan.Γ.map φn).app (op ⦋k⦌)) ≫ doldKanLoopShiftComp SB k =
        doldKanLoopShiftComp SA k ≫ ((Abelian.DoldKan.Γ.map φn1).app (op ⦋k + 1⦌)) := by
    refine ((Γ₀.splitting _).isColimit (op ⦋k⦌)).hom_ext fun ⟨A'⟩ ↦ ?_
    change (((Γ₀.splitting _).cofan (op ⦋k⦌)).inj A' ≫ (Abelian.DoldKan.Γ.map φn).app (op ⦋k⦌)) ≫
        doldKanLoopShiftComp SB k =
      (((Γ₀.splitting _).cofan (op ⦋k⦌)).inj A' ≫ doldKanLoopShiftComp SA k) ≫
        (Abelian.DoldKan.Γ.map φn1).app (op ⦋k + 1⦌)
    rw [hMapInj φn k A', Category.assoc, doldKanLoopShiftComp_inj, doldKanLoopShiftComp_inj,
      Category.assoc, hMapInj φn1 (k + 1) (indexSetSucc A'), ← Category.assoc]
    have hc : φn.f A'.1.unop.len ≫ SB.τ A'.1.unop.len =
        SA.τ A'.1.unop.len ≫ φn1.f (indexSetSucc A').1.unop.len := hComm A'.1.unop.len
    rw [hc, Category.assoc]
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · apply NatTrans.ext; funext c
      dsimp only [doldKanResolutionLoopMap, strictLoopMap, strictPathMap]
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      change (doldKanLoopInclAt SA c ≫ decalageToIhom _ _) ≫
          (ihom (Δ[1] : SSet.{u})).map ((doldKanPresheafMap φn1).app c) =
        (doldKanPresheafMap φn).app c ≫ (doldKanLoopInclAt SB c ≫ decalageToIhom _ _)
      rw [Category.assoc, ← decalageToIhom_naturality _ (by
        change (((Abelian.DoldKan.Γ.map φn1).app (op ⦋0⦌)).app c) 0 = 0; exact map_zero _),
        ← Category.assoc, ← Category.assoc]
      congr 1
      apply SSet.hom_ext; intro m; rcases m with ⟨⟨k⟩⟩; ext x
      apply Subtype.ext
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hShiftNat k) c) x).symm
    · exact (isTerminal_terminalSimplicialPresheaf (C := C)).hom_ext _ _
  · exact (isTerminal_terminalSimplicialPresheaf (C := C)).hom_ext _ _

/-- The strictly natural loop comparison `w_path (R, j) : D_n(R) ⟶ Ω₁(Ff, z)` for any
fibrant replacement `j : D_{n+1}(R) ⟶ Ff`. -/
private def w_path (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u}]
    {A : Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A) (n : ℕ)
    {Ff : Cᵒᵖ ⥤ SSet.{u}} (j : doldKanResolutionPresheaf J R (n + 1) ⟶ Ff) :
    doldKanResolutionPresheaf J R n ⟶
      strictLoopSpace Ff
        (doldKanPresheafZeroMap
          (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
            (truncatedResolutionChain R (n + 1))) ≫ j) :=
  doldKanResolutionLoopMap J R n ≫ strictLoopMap j rfl

/-- **100% strict naturality** of `w_path` for any morphism of resolutions `φ` and any map
`Fφ : FfA ⟶ FfB` compatible with `jA, jB`. -/
private theorem w_path_naturality (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u}]
    {A B : Sheaf J AddCommGrpCat.{u}}
    (RA : InjectiveResolution A) (RB : InjectiveResolution B)
    (φ : RA.cocomplex ⟶ RB.cocomplex) (n : ℕ)
    {FfA FfB : Cᵒᵖ ⥤ SSet.{u}}
    (jA : doldKanResolutionPresheaf J RA (n + 1) ⟶ FfA)
    (jB : doldKanResolutionPresheaf J RB (n + 1) ⟶ FfB)
    (Fφ : FfA ⟶ FfB)
    (hSq : jA ≫ Fφ =
      doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
        (truncatedResolutionChainMap φ (n + 1))) ≫ jB) :
    w_path J RA n jA ≫ strictLoopMap Fφ (by
      rw [Category.assoc, hSq, ← Category.assoc, doldKanPresheafZeroMap_comp]) =
    doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
      (truncatedResolutionChainMap φ n)) ≫ w_path J RB n jB := by
  dsimp only [w_path]
  rw [Category.assoc, ← strictLoopMap_comp]
  have h1 : strictLoopMap (jA ≫ Fφ)
      (by rw [← Category.assoc, Category.assoc, hSq, ← Category.assoc, doldKanPresheafZeroMap_comp]) =
      strictLoopMap
        (doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
          (truncatedResolutionChainMap φ (n + 1))) ≫ jB)
        (by rw [← Category.assoc, doldKanPresheafZeroMap_comp]) := by
    congr 1
  rw [h1, strictLoopMap_comp _ (doldKanPresheafZeroMap_comp _) jB rfl, ← Category.assoc,
    doldKanResolutionLoopMap_naturality, Category.assoc]

/-- `w_path J R n j` is an objectwise weak equivalence whenever `Ff` is injective-bifibrant and
`j : D_{n+1}(R) ⟶ Ff` is an objectwise weak equivalence. -/
private theorem diagramWeakEquivalences_w_path (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {A : Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A) (n : ℕ)
    {Ff : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
    (j : doldKanResolutionPresheaf J R (n + 1) ⟶ Ff)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j)
    (hKanDn1 : ∀ c, ((doldKanResolutionPresheaf J R (n + 1)).obj c).KanComplex) :
    diagramWeakEquivalences Cᵒᵖ SSet.{u} (w_path J R n j) := by
  rw [diagramWeakEquivalences_iff]
  intro c
  let L := ((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
    (truncatedResolutionChain R (n + 1))
  let z0 := doldKanPresheafZeroMap L
  let z := z0 ≫ j
  let Dn := (doldKanResolutionPresheaf J R n).obj c
  let Dn1 := (doldKanResolutionPresheaf J R (n + 1)).obj c
  let pt0 : Dn1 _⦋0⦌ := (0 : (((Abelian.DoldKan.Γ.obj L).obj (op ⦋0⦌)).obj c : Type u))
  let Dec := decalagePointed Dn1 pt0
  let Pf := (strictPathSpace Ff z).obj c
  let Ωf := (strictLoopSpace Ff z).obj c
  have : Dn1.KanComplex := hKanDn1 c
  have : (Ff.obj c).KanComplex := pointwise_kanComplex_of_bifibrantFor I hIcof hIw hFf c
  have hFibDec : Fibration (decalageLastFace Dn1 pt0) := fibration_decalageLastFace pt0
  have hFibPf : Fibration ((strictPathEval0 Ff z).app c) :=
    pointwise_fibration_of_injectiveFibration I hIcof hIw
      (fibration_strictPathEval0 I hIcof hIw hFf z) c
  let S := truncatedResolutionLoopShift J R n
  have hKer0 : IsLimit (KernelFork.ofι ((S.τ 0).app c) (NatTrans.congr_app S.d_zero c)) := by
    let F_eval := sheafToPresheaf J AddCommGrpCat.{u} ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{u}).obj c
    have hLim : IsLimit (KernelFork.ofι ((R.cocomplex.iCycles n).hom.app c)
        (congrArg (fun g ↦ g.hom.app c) (R.cocomplex.iCycles_d n (n + 1)))) :=
      (isLimitMapConeForkEquiv F_eval (R.cocomplex.iCycles_d n (n + 1))).1
        (isLimitOfPreserves F_eval (R.cocomplex.cyclesIsKernel n (n + 1) (by simp)))
    have hf_d : ∀ {W : AddCommGrpCat.{u}}
        (f : W ⟶ ((((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
          (truncatedResolutionChain R (n + 1))).X (0 + 1)).obj c),
        f ≫ ((((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
          (truncatedResolutionChain R (n + 1))).d 1 0).app c = 0 →
        f ≫ (R.cocomplex.d n (n + 1)).hom.app c = 0 := by
      intro W f hf
      have h1 : (R.cocomplex.toCycles n (n + 1)).hom.app c ≫
          (R.cocomplex.iCycles (n + 1)).hom.app c =
          (R.cocomplex.d n (n + 1)).hom.app c :=
        congrArg (fun g ↦ g.hom.app c) (HomologicalComplex.toCycles_i R.cocomplex n (n + 1))
      have hf' : f ≫ (R.cocomplex.toCycles n (n + 1)).hom.app c = 0 := by
        change f ≫ ((truncatedResolutionChain R (n + 1)).d 1 0).hom.app c = 0 at hf
        rw [truncatedResolutionChain_d] at hf
        dsimp only [truncatedResolutionD] at hf
        have h1' : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
        simp only [h1', ↓reduceDIte] at hf
        have htc : eqToHom (by simp :
            R.cocomplex.X n = R.cocomplex.X (n + 1 - 1)) ≫
            R.cocomplex.toCycles (n + 1 - 1) (n + 1) =
            R.cocomplex.toCycles n (n + 1) := by
          rw [← cancel_mono (R.cocomplex.iCycles (n + 1)), Category.assoc,
            HomologicalComplex.toCycles_i, HomologicalComplex.toCycles_i]
          have hd := homologicalComplex_d_eqToHom R.cocomplex
            (Nat.add_sub_cancel n 1).symm (rfl : n + 1 = n + 1)
          rw [hd]; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        have htc' := congrArg (fun g ↦ g.hom.app c) htc
        simpa [Category.assoc, htc'] using hf
      rw [← h1, ← Category.assoc, hf', zero_comp]
    refine KernelFork.IsLimit.ofι _ _
      (fun {W} f hf ↦ (KernelFork.IsLimit.lift' hLim f (hf_d f hf)).1)
      (fun {W} f hf ↦ by
        dsimp only [S, truncatedResolutionLoopShift]
        simpa [KernelFork.ι_ofι] using (KernelFork.IsLimit.lift' hLim f (hf_d f hf)).2)
      (fun {W} f hf m hm ↦ by
        dsimp only [S, truncatedResolutionLoopShift] at hm
        have : Mono ((R.cocomplex.iCycles n).hom.app c) := Limits.mono_of_isLimit_fork hLim
        rw [← cancel_mono ((R.cocomplex.iCycles n).hom.app c)]
        have hm' : m ≫ (R.cocomplex.iCycles n).hom.app c = f := hm
        have h2 : (KernelFork.IsLimit.lift' hLim f (hf_d f hf)).1 ≫
            (R.cocomplex.iCycles n).hom.app c = f := by
          simpa [KernelFork.ι_ofι] using (KernelFork.IsLimit.lift' hLim f (hf_d f hf)).2
        exact hm'.trans h2.symm)
  have hIsoSucc (m : ℕ) : IsIso ((S.τ (m + 1)).app c) := by
    dsimp only [S, truncatedResolutionLoopShift]
    infer_instance
  have hPbLeft : IsPullback (doldKanLoopInclAt S c) (stdSimplex.isTerminalObj₀.from Dn)
      (decalageLastFace Dn1 pt0) (SSet.yonedaEquiv.symm pt0) :=
    isPullback_doldKanLoopInclAt S c hKer0 hIsoSucc
  have hPbRight : IsPullback ((pullback.fst (strictPathEval0 Ff z) z).app c)
      ((pullback.snd (strictPathEval0 Ff z) z).app c)
      ((strictPathEval0 Ff z).app c) (z.app c) :=
    (IsPullback.of_hasPullback (strictPathEval0 Ff z) z).map ((evaluation Cᵒᵖ SSet.{u}).obj c)
  have hPbPf : IsPullback ((pullback.fst (cotensorEval1 Ff) z).app c)
      ((strictPathToTerminal Ff z).app c) ((cotensorEval1 Ff).app c) (z.app c) :=
    (IsPullback.of_hasPullback (cotensorEval1 Ff) z).map ((evaluation Cᵒᵖ SSet.{u}).obj c)
  have hz0_c : z0.app c = SSet.yonedaEquiv.symm pt0 := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact SSet.yonedaEquiv_const pt0
  let gPath : Dec ⟶ Pf :=
    hPbPf.lift
      (decalageToIhom Dn1 pt0 ≫ (ihom (Δ[1] : SSet.{u})).map (j.app c))
      (stdSimplex.isTerminalObj₀.from Dec)
      (by
        change decalageToIhom Dn1 pt0 ≫ (ihom (Δ[1] : SSet.{u})).map (j.app c) ≫
            cotensorEval1SSet (Ff.obj c) =
          stdSimplex.isTerminalObj₀.from Dec ≫ z0.app c ≫ j.app c
        rw [cotensorEval1SSet_naturality, ← Category.assoc, decalageToIhom_eval1, hz0_c,
          ← Category.assoc]
        congr 1)
  have hgPath_weq : WeakEquivalence gPath := by
    have : WeakEquivalence (stdSimplex.isTerminalObj₀.from Dec) :=
      weakEquivalence_decalagePointed_to_point Dn1 pt0
    have : WeakEquivalence ((strictPathToTerminal Ff z).app c) :=
      (diagramWeakEquivalences_iff _).1
        (diagramWeakEquivalences_strictPathToTerminal I hIcof hIw hFf z) c
    exact weakEquivalence_of_postcomp_of_fac (f := gPath)
      (g := (strictPathToTerminal Ff z).app c)
      (fg := stdSimplex.isTerminalObj₀.from Dec) (hPbPf.lift_snd _ _ _)
  have hj_weq : WeakEquivalence (j.app c) := (diagramWeakEquivalences_iff _).1 hj c
  have hCommL : gPath ≫ (strictPathEval0 Ff z).app c = decalageLastFace Dn1 pt0 ≫ j.app c := by
    change gPath ≫ (pullback.fst (cotensorEval1 Ff) z).app c ≫ cotensorEval0SSet (Ff.obj c) = _
    rw [← Category.assoc, hPbPf.lift_fst, Category.assoc, cotensorEval0SSet_naturality,
      ← Category.assoc, decalageToIhom_eval0]
  have hCommR : (strictPathConst Ff z).app c ≫ (strictPathEval0 Ff z).app c =
      SSet.yonedaEquiv.symm pt0 ≫ j.app c := by
    change (strictPathConst Ff z ≫ strictPathEval0 Ff z).app c = _
    rw [strictPathConst_eval0]
    change z0.app c ≫ j.app c = SSet.yonedaEquiv.symm pt0 ≫ j.app c
    rw [hz0_c]
  have hConstWeq : WeakEquivalence ((strictPathConst Ff z).app c) := by
    have : WeakEquivalence ((strictPathToTerminal Ff z).app c) :=
      (diagramWeakEquivalences_iff _).1
        (diagramWeakEquivalences_strictPathToTerminal I hIcof hIw hFf z) c
    have : WeakEquivalence (𝟙 (Δ[0] : SSet.{u})) :=
      (weakEquivalence_iff _).2 (MorphismProperty.id_mem _ _)
    exact weakEquivalence_of_postcomp_of_fac
      (f := (strictPathConst Ff z).app c)
      (g := (strictPathToTerminal Ff z).app c)
      (fg := 𝟙 (Δ[0] : SSet.{u}))
      (NatTrans.congr_app (strictPathConst_toTerminal Ff z) c)
  have hMapEq : (w_path J R n j).app c ≫ (pullback.fst (strictPathEval0 Ff z) z).app c =
      doldKanLoopInclAt S c ≫ gPath := by
    apply hPbPf.hom_ext
    · rw [Category.assoc, Category.assoc, hPbPf.lift_fst]
      let topMap : doldKanResolutionPresheaf J R n ⟶
          cotensorObj (Δ[1] : SSet.{u}) (doldKanResolutionPresheaf J R (n + 1)) :=
        { app := fun d ↦
            doldKanLoopInclAt S d ≫
              decalageToIhom ((doldKanResolutionPresheaf J R (n + 1)).obj d)
                (0 : (((Abelian.DoldKan.Γ.obj L).obj (op ⦋0⦌)).obj d : Type u))
          naturality := fun d₁ d₂ f ↦ by
            have hDecNat :
                (doldKanResolutionPresheaf J R n).map f ≫ doldKanLoopInclAt S d₂ =
                doldKanLoopInclAt S d₁ ≫
                  decalagePointedMap ((doldKanResolutionPresheaf J R (n + 1)).map f) (by
                    change (((Abelian.DoldKan.Γ.obj L).obj (op ⦋0⦌)).map f) 0 = 0
                    exact map_zero _) := by
              apply SSet.hom_ext; intro m; rcases m with ⟨⟨k⟩⟩; ext x
              apply Subtype.ext
              exact ConcreteCategory.congr_hom ((doldKanLoopShiftComp S k).naturality f) x
            change (doldKanResolutionPresheaf J R n).map f ≫
                doldKanLoopInclAt S d₂ ≫ decalageToIhom _ _ =
              (doldKanLoopInclAt S d₁ ≫ decalageToIhom _ _) ≫
                (ihom (Δ[1] : SSet.{u})).map ((doldKanResolutionPresheaf J R (n + 1)).map f)
            rw [← Category.assoc, hDecNat, Category.assoc, decalageToIhom_naturality,
              ← Category.assoc] }
      have hPre : w_path J R n j ≫ pullback.fst (strictPathEval0 Ff z) z ≫
          pullback.fst (cotensorEval1 Ff) z =
          topMap ≫ Functor.whiskerRight j (internalHom.obj (op Δ[1])) := by
        dsimp only [w_path, strictLoopMap, strictPathMap]
        rw [Category.assoc, pullback.lift_fst_assoc, Category.assoc, pullback.lift_fst,
          ← Category.assoc]
        dsimp only [doldKanResolutionLoopMap]
        rw [pullback.lift_fst, pullback.lift_fst_assoc]
      exact NatTrans.congr_app hPre c
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let R₁ : FibrantCospanResolution (decalageLastFace Dn1 pt0) (SSet.yonedaEquiv.symm pt0) :=
    { base := Ff.obj c
      left := Pf
      right := Pf
      f := (strictPathEval0 Ff z).app c
      g := (strictPathEval0 Ff z).app c
      k := j.app c
      i := gPath
      j := (strictPathConst Ff z).app c
      i_f := hCommL
      j_g := hCommR
      fibrant_base := (kanQuillen_isFibrant_iff_kanComplex _).2 inferInstance
      fibration_f := hFibPf
      fibration_g := hFibPf
      weakEquivalence_k := hj_weq
      weakEquivalence_i := hgPath_weq
      weakEquivalence_j := hConstWeq }
  let R₂ : FibrantCospanResolution ((strictPathEval0 Ff z).app c) (z.app c) :=
    { base := Ff.obj c
      left := Pf
      right := Pf
      f := (strictPathEval0 Ff z).app c
      g := (strictPathEval0 Ff z).app c
      k := 𝟙 (Ff.obj c)
      i := 𝟙 Pf
      j := (strictPathConst Ff z).app c
      i_f := by rw [Category.id_comp, Category.comp_id]
      j_g := by
        rw [Category.comp_id]
        exact NatTrans.congr_app (strictPathConst_eval0 Ff z) c
      fibrant_base := (kanQuillen_isFibrant_iff_kanComplex _).2 inferInstance
      fibration_f := hFibPf
      fibration_g := hFibPf
      weakEquivalence_k := inferInstance
      weakEquivalence_i := inferInstance
      weakEquivalence_j := hConstWeq }
  have : Fibration (decalageLastFace Dn1 pt0) := hFibDec
  have : Fibration ((strictPathEval0 Ff z).app c) := hFibPf
  have hhp1 : IsHomotopyPullback hPbLeft.toCommSq :=
    isHomotopyPullback_of_isPullback hPbLeft (Or.inr KanModelStructure.rightProper)
  have hhp2 : IsHomotopyPullback hPbRight.toCommSq :=
    isHomotopyPullback_of_isPullback hPbRight (Or.inr KanModelStructure.rightProper)
  have hweq1 : WeakEquivalence (R₁.comparison hPbLeft.toCommSq) :=
    (isHomotopyPullback_iff hPbLeft.toCommSq R₁).1 hhp1
  have hweq2 : WeakEquivalence (R₂.comparison hPbRight.toCommSq) :=
    (isHomotopyPullback_iff hPbRight.toCommSq R₂).1 hhp2
  have hFac : (w_path J R n j).app c ≫ R₂.comparison hPbRight.toCommSq =
      R₁.comparison hPbLeft.toCommSq := by
    apply pullback.hom_ext
    · rw [Category.assoc, FibrantCospanResolution.comparison_fst,
        FibrantCospanResolution.comparison_fst, Category.comp_id]
      exact hMapEq
    · rw [Category.assoc, FibrantCospanResolution.comparison_snd,
        FibrantCospanResolution.comparison_snd, ← Category.assoc]
      congr 1
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact weakEquivalence_of_postcomp_of_fac (f := (w_path J R n j).app c)
    (g := R₂.comparison hPbRight.toCommSq) (fg := R₁.comparison hPbLeft.toCommSq) hFac

end Sec4DPart1


section Sec4DPart2A_All

set_option backward.isDefEq.respectTransparency true

open HigherToposTheory.OrdinarySieveComparison
open HigherToposTheory.OrdinaryTruncatedPresheaves
open HigherToposTheory.HomotopyCategorySheaves
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open MonObj

/-! ### Part 1: Categorical Eckmann–Hilton in any Cartesian Monoidal Category -/

section EckmannHilton

variable {𝒟 : Type*} [Category 𝒟] [CartesianMonoidalCategory 𝒟] [BraidedCategory 𝒟]

/-- **Categorical Eckmann–Hilton (unit and multiplication compatibility)**: if `G : Grp 𝒟`,
`A : CommGrp 𝒟`, `e : G.X ≅ A.X` in `𝒟`, and `m : G ⊗ G ⟶ G` is a `Grp 𝒟`-morphism whose
underlying morphism equals `(e.hom ⊗ₘ e.hom) ≫ μ[A.X] ≫ e.inv`, then `e.hom` preserves both the
unit and the multiplication. -/
private theorem eckmannHilton_one_mul
    {G : Grp 𝒟} {A : CommGrp 𝒟} (e : G.X ≅ A.X)
    (m : G ⊗ G ⟶ G)
    (hm : m.hom.hom = (e.hom ⊗ₘ e.hom) ≫ μ[A.X] ≫ e.inv) :
    η[G.X] ≫ e.hom = η[A.X] ∧ μ[G.X] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ μ[A.X] := by
  let u : 𝟙_ 𝒟 ⟶ G.X := η[A.X] ≫ e.inv
  have h1 : u ▷ G.X ≫ m.hom.hom = (λ_ G.X).hom := by
    rw [hm, ← Category.assoc]
    have hcomp : u ▷ G.X ≫ (e.hom ⊗ₘ e.hom) = (𝟙_ 𝒟 ◁ e.hom) ≫ (η[A.X] ▷ A.X) := by
      dsimp only [u]
      rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp, Category.assoc, e.inv_hom_id, Category.comp_id,
        MonoidalCategory.tensorHom_def']
    rw [hcomp, Category.assoc, MonObj.one_mul_assoc, leftUnitor_naturality_assoc, e.hom_inv_id,
      Category.comp_id]
  have h2 : G.X ◁ u ≫ m.hom.hom = (ρ_ G.X).hom := by
    rw [hm, ← Category.assoc]
    have hcomp : G.X ◁ u ≫ (e.hom ⊗ₘ e.hom) = (e.hom ▷ 𝟙_ 𝒟) ≫ (A.X ◁ η[A.X]) := by
      dsimp only [u]
      rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp, Category.assoc, e.inv_hom_id, Category.comp_id,
        MonoidalCategory.tensorHom_def]
    rw [hcomp, Category.assoc, MonObj.mul_one_assoc, rightUnitor_naturality_assoc, e.hom_inv_id,
      Category.comp_id]
  have hOne : u = η[G.X] := eckmannHilton_eq_one (m := m.hom.hom) h1 h2
  have hMul : m.hom.hom = μ[G.X] := eckmannHilton_eq_mul h1 h2
  refine ⟨?_, ?_⟩
  · rw [← hOne]; dsimp only [u]; rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  · rw [← hMul, hm, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- **Categorical Eckmann–Hilton (for `Grp 𝒟`)**. -/
private def eckmannHilton_grp_iso
    {G : Grp 𝒟} {A : CommGrp 𝒟} (e : G.X ≅ A.X)
    (m : G ⊗ G ⟶ G)
    (hm : m.hom.hom = (e.hom ⊗ₘ e.hom) ≫ μ[A.X] ≫ e.inv) :
    G ≅ (CommGrp.forget₂Grp 𝒟).obj A :=
  let h := eckmannHilton_one_mul e m hm
  Grp.mkIso e h.1 h.2

/-- **Categorical Eckmann–Hilton (for `CommGrp 𝒟`)**. -/
private def eckmannHilton_commGrp_iso
    {G A : CommGrp 𝒟} (e : G.X ≅ A.X)
    (m : G ⊗ G ⟶ G)
    (hm : m.hom.hom.hom = (e.hom ⊗ₘ e.hom) ≫ μ[A.X] ≫ e.inv) :
    G ≅ A :=
  let h := eckmannHilton_one_mul (G := G.toGrp) (A := A) e m.hom hm
  CommGrp.mkIso e h.1 h.2

end EckmannHilton


section DiscPiZeroComparison

variable {C : Type u} [SmallCategory C]

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

private theorem mapHomotopyCategory_obj_mk_eq {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    (mapHomotopyCategory f).obj (HomotopyCategory.mk x) =
      HomotopyCategory.mk (f.app (op ⦋0⦌) x) := rfl


private def printedEvalOpEdge {I : Type u} [SmallCategory I] {c' c : I} (f : c' ⟶ c) :
    Edge (printedYonedaEvaluationVertex (nerveVertex c))
      (printedYonedaEvaluationVertex (nerveVertex c')) :=
  let eOp : Edge (X := (SSet.uliftFunctor.{u + 1, u}).obj (nerve Iᵒᵖ))
      (ULift.up (nerveVertex (op c))) (ULift.up (nerveVertex (op c'))) :=
    Edge.mk (ULift.up (nerve.edgeMk f.op).edge)
      (congrArg ULift.up (nerve.edgeMk f.op).src_eq)
      (congrArg ULift.up (nerve.edgeMk f.op).tgt_eq)
  (eOp.map ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).hom)).ofEq
    (by apply ULift.ext; apply opObjEquiv.injective; exact ComposableArrows.ext₀ rfl)
    (by apply ULift.ext; apply opObjEquiv.injective; exact ComposableArrows.ext₀ rfl)

private theorem indexIso_inv_nerveVertex {I : Type u} [SmallCategory I] (c : I) :
    (indexIso I).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (op c))) =
      printedYonedaEvaluationVertex (nerveVertex c) := by
  apply ULift.ext; apply opObjEquiv.injective; exact ComposableArrows.ext₀ rfl

private theorem homMk_eq_of_edge_eq_eqToHom {S : SSet.{u}} {x₁ y₁ x₂ y₂ : S _⦋0⦌}
    {e₁ : Edge x₁ y₁} {e₂ : Edge x₂ y₂} (he : e₁.edge = e₂.edge)
    (hx : HomotopyCategory.mk x₁ = HomotopyCategory.mk x₂)
    (hy : HomotopyCategory.mk y₁ = HomotopyCategory.mk y₂) :
    homMk e₁ = eqToHom hx ≫ homMk e₂ ≫ eqToHom hy.symm := by
  have hx' : x₁ = x₂ := e₁.src_eq.symm.trans ((congrArg (S.δ 1) he).trans e₂.src_eq)
  have hy' : y₁ = y₂ := e₁.tgt_eq.symm.trans ((congrArg (S.δ 0) he).trans e₂.tgt_eq)
  subst hx' hy'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg homMk (Edge.ext he)

private theorem nerveAdjunction_unit_edge_eq {S : SSet.{u}} (s : S _⦋1⦌) :
    (nerveAdjunction.unit.app S).app (op ⦋1⦌) s =
      ComposableArrows.mk₁ (homMk (Edge.mk' s)) := by
  have hSub : ∀ a b : (Δ[1] : SSet.{u}).HomotopyCategory, Subsingleton (a ⟶ b) := by
    refine fun a b ↦ ⟨fun f g ↦ ?_⟩
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective a
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective b
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    obtain ⟨e', rfl⟩ := exists_edge_of_homotopyCategory_hom g
    congr 1; apply Edge.ext; refine SSet.stdSimplex.ext _ _ fun j ↦ ?_
    match j with
    | 0 => exact congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ v 0) (e.src_eq.trans e'.src_eq.symm)
    | 1 => exact congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ v 0) (e.tgt_eq.trans e'.tgt_eq.symm)
  let eι : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  let p : (Δ[1] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm s
  have hp : p.app (op ⦋1⦌) eι = s := SSet.yonedaEquiv_symm_app_id s
  have hObj (u : (Δ[1] : SSet.{u}) _⦋1⦌) (i : Fin 2) :
      ((nerveAdjunction.unit.app (Δ[1] : SSet.{u})).app (op ⦋1⦌) u).obj i =
        HomotopyCategory.mk ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op u) := by
    have hnat := (nerveAdjunction.unit.app (Δ[1] : SSet.{u})).naturality_apply
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op u
    exact (congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) hnat).symm.trans
      (nerveAdjunction_unit_vertex ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op u))
  have hΔ : (nerveAdjunction.unit.app (Δ[1] : SSet.{u})).app (op ⦋1⦌) eι =
      ComposableArrows.mk₁ (homMk (Edge.mk' eι)) := by
    refine ComposableArrows.ext₁ ?_ ?_ ((hSub _ _).elim _ _)
    · refine (hObj eι 0).trans ?_
      rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) from by
        ext i; fin_cases i; rfl]
      rfl
    · refine (hObj eι 1).trans ?_
      rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2) from by
        ext i; fin_cases i; rfl]
      rfl
  have hNat : (nerveAdjunction.unit.app S).app (op ⦋1⦌) (p.app (op ⦋1⦌) eι) =
      (nerveMap (mapHomotopyCategory p)).app (op ⦋1⦌)
        ((nerveAdjunction.unit.app (Δ[1] : SSet.{u})).app (op ⦋1⦌) eι) :=
    congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ nerve S.HomotopyCategory ↦ φ.app (op ⦋1⦌) eι)
      (nerveAdjunction.unit.naturality p)
  rw [← hp, hNat, hΔ]
  change (ComposableArrows.mk₁ (homMk (Edge.mk' eι))) ⋙ mapHomotopyCategory p =
    ComposableArrows.mk₁ (homMk (Edge.mk' (p.app (op ⦋1⦌) eι)))
  refine ComposableArrows.ext₁
    (mapHomotopyCategory_obj_mk_eq p _ |>.trans (congrArg HomotopyCategory.mk
      (NatTrans.naturality_apply p (SimplexCategory.δ (1 : Fin 2)).op eι)))
    (mapHomotopyCategory_obj_mk_eq p _ |>.trans (congrArg HomotopyCategory.mk
      (NatTrans.naturality_apply p (SimplexCategory.δ (0 : Fin 2)).op eι))) ?_
  change (mapHomotopyCategory p).map (homMk (Edge.mk' eι)) = _
  rw [mapHomotopyCategory_map_homMk]
  exact homMk_eq_of_edge_eq_eqToHom (e₁ := (Edge.mk' eι).map p)
    (e₂ := Edge.mk' (p.app (op ⦋1⦌) eι)) rfl
    (congrArg HomotopyCategory.mk (NatTrans.naturality_apply p (SimplexCategory.δ (1 : Fin 2)).op eι))
    (congrArg HomotopyCategory.mk (NatTrans.naturality_apply p (SimplexCategory.δ (0 : Fin 2)).op eι))

private def toNerveHomotopyCategoryIso (I : Type u) [SmallCategory I] :
    toNerveHomotopyCategory I ≅ (nerveOrdinaryEquivalence I).inverse := by
  let ε := (nerveOrdinaryEquivalence I).functor
  have hTri : nerveAdjunction.unit.app (nerve I) ≫ nerveMap ε = 𝟙 (nerve I) :=
    nerveAdjunction.right_triangle_components (Cat.of I)
  have hObj (a : I) : (toNerveHomotopyCategory I ⋙ ε).obj a = (𝟭 I).obj a := by
    have h := congrArg (fun F : nerve I ⟶ nerve I ↦ (F.app (op ⦋0⦌) (nerveVertex a)).obj 0) hTri
    have hu : ((nerveAdjunction.unit.app (nerve I)).app (op ⦋0⦌) (nerveVertex a)).obj 0 =
        HomotopyCategory.mk (nerveVertex a) :=
      nerveAdjunction_unit_vertex (C := nerve I) (nerveVertex a)
    change ε.obj (((nerveAdjunction.unit.app (nerve I)).app (op ⦋0⦌) (nerveVertex a)).obj 0) = a at h
    rw [hu] at h
    exact h
  have hComp : toNerveHomotopyCategory I ⋙ ε = 𝟭 I := by
    refine CategoryTheory.Functor.ext hObj (fun {a b} f ↦ ?_)
    have h := congrArg (fun F : nerve I ⟶ nerve I ↦ F.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) hTri
    have hu := nerveAdjunction_unit_edge_eq (S := nerve I) (ComposableArrows.mk₁ f)
    have h1 : (ComposableArrows.mk₁ (homMk (Edge.mk' (ComposableArrows.mk₁ f))) ⋙ ε) =
        ComposableArrows.mk₁ f := by
      change ((nerveAdjunction.unit.app (nerve I)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) ⋙ ε = _ at h
      rw [hu] at h
      exact h
    have h2 : ε.map (homMk (Edge.mk' (ComposableArrows.mk₁ f))) =
        eqToHom (congrArg (fun c : ComposableArrows I 1 ↦ c.obj 0) h1) ≫ f ≫
        eqToHom (congrArg (fun c : ComposableArrows I 1 ↦ c.obj 1) h1).symm := by
      have key : ∀ {c₁ c₂ : ComposableArrows I 1} (hc : c₁ = c₂),
          c₁.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) =
          eqToHom (congrArg (fun c : ComposableArrows I 1 ↦ c.obj 0) hc) ≫
            c₂.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
            eqToHom (congrArg (fun c : ComposableArrows I 1 ↦ c.obj 1) hc).symm := by
        intro c₁ c₂ hc; subst hc; simp
      exact key h1
    have hEdge : homMk (nerve.edgeMk f) =
        eqToHom (congrArg HomotopyCategory.mk (nerve.edgeMk f).src_eq.symm) ≫
        homMk (Edge.mk' (ComposableArrows.mk₁ f)) ≫
        eqToHom (congrArg HomotopyCategory.mk (nerve.edgeMk f).tgt_eq.symm).symm :=
      homMk_eq_of_edge_eq_eqToHom (e₁ := nerve.edgeMk f) (e₂ := Edge.mk' (ComposableArrows.mk₁ f))
        rfl (congrArg HomotopyCategory.mk (nerve.edgeMk f).src_eq.symm)
        (congrArg HomotopyCategory.mk (nerve.edgeMk f).tgt_eq.symm)
    change ε.map (homMk (nerve.edgeMk f)) = eqToHom (hObj a) ≫ f ≫ eqToHom (hObj b).symm
    rw [hEdge, ε.map_comp, ε.map_comp, h2]
    simp only [eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rfl
  exact Functor.isoWhiskerLeft (toNerveHomotopyCategory I) (nerveOrdinaryEquivalence I).unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (eqToIso hComp) (nerveOrdinaryEquivalence I).inverse ≪≫
    Functor.leftUnitor _

private def presheafπ₀EvalEquiv (I : Type u) [SmallCategory I]
    (P : (printedPresheaves (nerve I)) _⦋0⦌) (c : I) :
    ((presheafπ₀ I).obj (HomotopyCategory.mk P)).obj (op c) ≃
      π₀ (spaces.vertexEquiv ((evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c))
        spaces.{u}).app (op ⦋0⦌) P)).obj :=
  Equiv.cast (congrArg (fun v ↦ π₀ (spaces.vertexEquiv v).obj)
    ((congrArg ((diagramOf P).app (op ⦋0⦌)) (indexIso_inv_nerveVertex c)).trans
      (eval_vertex P _).symm))

private theorem presheafπ₀EvalEquiv_map_edge (I : Type u) [SmallCategory I]
    {P Q : (printedPresheaves (nerve I)) _⦋0⦌} (φ : Edge P Q) (c : I)
    (x : ((presheafπ₀ I).obj (HomotopyCategory.mk P)).obj (op c)) :
    presheafπ₀EvalEquiv I Q c (((presheafπ₀ I).map (homMk φ)).app (op c) x) =
      mapπ₀ (spacesHom (φ.map (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c))
        spaces.{u}))).hom (presheafπ₀EvalEquiv I P c x) := by
  let v₀ := (indexIso I).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (op c)))
  have hv : v₀ = printedYonedaEvaluationVertex (nerveVertex c) := indexIso_inv_nerveVertex c
  have key {v₁ v₂ : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op) _⦋0⦌} (h : v₁ = v₂)
      (y : π₀ (spaces.vertexEquiv ((diagramOf P).app (op ⦋0⦌) v₁)).obj) :
      Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj)
        ((congrArg ((diagramOf Q).app (op ⦋0⦌)) h).trans (eval_vertex Q v₂).symm))
        (spacesπ₀.map (((valuesFunctor _ _).map (homMk φ)).app (HomotopyCategory.mk v₁)) y) =
      mapπ₀ (spacesHom (φ.map (evalAtVertex v₂ spaces.{u}))).hom
        (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj)
          ((congrArg ((diagramOf P).app (op ⦋0⦌)) h).trans (eval_vertex P v₂).symm)) y) := by
    subst h
    have key2 {a a' b b' : spaces.{u} _⦋0⦌} (ha : a = a') (hb : b = b') (e : Edge a' b')
        (z : π₀ (spaces.vertexEquiv a).obj) :
        Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) hb)
          (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk ha) ≫
            homMk e ≫
            eqToHom (congrArg HomotopyCategory.mk hb.symm)) z) =
        mapπ₀ (spacesHom e).hom
          (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) ha) z) := by
      subst ha hb
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Equiv.cast_refl, Equiv.refl_apply]
      exact spacesπ₀_map_homMk e z
    change Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) (eval_vertex Q v₁).symm)
        (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (eval_vertex P v₁).symm) ≫
          (mapHomotopyCategory (evalAtVertex v₁ spaces.{u})).map (homMk φ) ≫
          eqToHom (congrArg HomotopyCategory.mk (eval_vertex Q v₁))) y) = _
    rw [mapHomotopyCategory_map_homMk]
    exact key2 (eval_vertex P v₁).symm (eval_vertex Q v₁).symm (φ.map (evalAtVertex v₁ spaces.{u})) y
  exact key hv x

private theorem presheafπ₀EvalEquiv_map_mor (I : Type u) [SmallCategory I]
    (P : (printedPresheaves (nerve I)) _⦋0⦌) {c' c : I} (f : c' ⟶ c)
    (x : ((presheafπ₀ I).obj (HomotopyCategory.mk P)).obj (op c)) :
    presheafπ₀EvalEquiv I P c' (((presheafπ₀ I).obj (HomotopyCategory.mk P)).map f.op x) =
      mapπ₀ (spacesHom (((printedEvalOpEdge f).map (diagramOf P)).ofEq
        (eval_vertex P _).symm (eval_vertex P _).symm)).hom
        (presheafπ₀EvalEquiv I P c x) := by
  let v₀ := (indexIso I).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (op c)))
  let v₁ := (indexIso I).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (op c')))
  have hv₀ : v₀ = printedYonedaEvaluationVertex (nerveVertex c) := indexIso_inv_nerveVertex c
  have hv₁ : v₁ = printedYonedaEvaluationVertex (nerveVertex c') := indexIso_inv_nerveVertex c'
  let e_idx : Edge v₀ v₁ := (nerve.edgeMk (AsSmall.up.map f.op)).map (indexIso I).inv
  have hEdgeEq : e_idx.edge = (printedEvalOpEdge f).edge := by
    apply ULift.ext; apply opObjEquiv.injective
    refine ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun i hi ↦ ?_)
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    change f = 𝟙 _ ≫ f ≫ 𝟙 _
    simp
  have hMap : ((presheafπ₀ I).obj (HomotopyCategory.mk P)).map f.op =
      spacesπ₀.map (homMk (e_idx.map (diagramOf P))) := by
    let e_op : Edge (X := nerve (LiftedOp I)) (nerveVertex (AsSmall.up.obj (op c)))
        (nerveVertex (AsSmall.up.obj (op c'))) := nerve.edgeMk (AsSmall.up.map f.op)
    have h1 : (mapHomotopyCategory (indexIso I).inv ⋙ mapHomotopyCategory (diagramOf P)).map
        (homMk e_op) = homMk (e_idx.map (diagramOf P)) := by
      have h2 : (mapHomotopyCategory (indexIso I).inv).map (homMk e_op) = homMk e_idx :=
        mapHomotopyCategory_map_homMk (indexIso I).inv e_op
      change (mapHomotopyCategory (diagramOf P)).map
        ((mapHomotopyCategory (indexIso I).inv).map (homMk e_op)) = _
      rw [h2]
      exact mapHomotopyCategory_map_homMk (diagramOf P) e_idx
    exact congrArg spacesπ₀.map h1
  rw [hMap]
  have key {a₁ a₂ b₁ b₂ : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op) _⦋0⦌}
      (ha : a₁ = a₂) (hb : b₁ = b₂) (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₂) (he : e₁.edge = e₂.edge)
      (y : π₀ (spaces.vertexEquiv ((diagramOf P).app (op ⦋0⦌) a₁)).obj) :
      Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj)
        ((congrArg ((diagramOf P).app (op ⦋0⦌)) hb).trans (eval_vertex P b₂).symm))
        (spacesπ₀.map (homMk (e₁.map (diagramOf P))) y) =
      mapπ₀ (spacesHom ((e₂.map (diagramOf P)).ofEq
          (eval_vertex P a₂).symm (eval_vertex P b₂).symm)).hom
        (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj)
          ((congrArg ((diagramOf P).app (op ⦋0⦌)) ha).trans (eval_vertex P a₂).symm)) y) := by
    subst ha hb
    obtain rfl : e₁ = e₂ := Edge.ext he
    have key2 {x₁ x₂ y₁ y₂ : spaces.{u} _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂) (e : Edge x₁ y₁)
        (z : π₀ (spaces.vertexEquiv x₁).obj) :
        Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) hy)
          (spacesπ₀.map (homMk e) z) =
        mapπ₀ (spacesHom (e.ofEq hx hy)).hom
          (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) hx) z) := by
      subst hx hy
      exact spacesπ₀_map_homMk e z
    exact key2 (eval_vertex P a₁).symm (eval_vertex P b₁).symm (e₁.map (diagramOf P)) y
  exact key hv₀ hv₁ e_idx (printedEvalOpEdge f) hEdgeEq x

private def presheafπ₀KanValueEquiv (I : Type u) [SmallCategory I]
    (P : (presheaves (nerve I)) _⦋0⦌) (c : I) :
    ((presheafπ₀ I).obj (HomotopyCategory.mk P)).obj (op c) ≃
      π₀ (presheaves.kanValue P (nerveVertex c)).obj :=
  (presheafπ₀EvalEquiv I P c).trans
    (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj)
      (eval_vertex P (printedYonedaEvaluationVertex (nerveVertex c)))))

private theorem presheafπ₀KanValueEquiv_map_mor (I : Type u) [SmallCategory I]
    (P : (presheaves (nerve I)) _⦋0⦌) {c' c : I} (g : c' ⟶ c)
    (x : ((presheafπ₀ I).obj (HomotopyCategory.mk P)).obj (op c)) :
    presheafπ₀KanValueEquiv I P c' (((presheafπ₀ I).obj (HomotopyCategory.mk P)).map g.op x) =
      mapπ₀ (presheaves.kanRestriction P (nerve.edgeMk g)).hom (presheafπ₀KanValueEquiv I P c x) := by
  dsimp only [presheafπ₀KanValueEquiv, Equiv.trans_apply]
  rw [presheafπ₀EvalEquiv_map_mor I P g x]
  let eG : Edge (spaces.ofKan (presheaves.kanValue P (nerveVertex c)))
      (spaces.ofKan (presheaves.kanValue P (nerveVertex c'))) :=
    spacesEdgeOfHom (presheaves.kanRestriction P (nerve.edgeMk g))
  have hEdgeEq : (((printedEvalOpEdge g).map (diagramOf P)).ofEq
      (eval_vertex P _).symm (eval_vertex P _).symm).edge = eG.edge := by
    refine Eq.trans ?_ (presheaves.spacesEdgeOfHom_kanRestriction P (nerve.edgeMk g)).symm
    change (diagramOf P).app (op ⦋1⦌) (printedEvalOpEdge g).edge =
      (diagramOf P).app (op ⦋1⦌) (ULift.up (opEdge (nerve.edgeMk g)).edge)
    congr 1; apply ULift.ext; apply opObjEquiv.injective
    refine ComposableArrows.ext (fun m ↦ by fin_cases m <;> rfl) (fun m hm ↦ ?_)
    have hm0 : m = 0 := Nat.lt_one_iff.mp hm
    subst hm0; change g = 𝟙 _ ≫ g ≫ 𝟙 _; simp
  have hA : (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c)) spaces.{u}).app (op ⦋0⦌) P =
      spaces.ofKan (presheaves.kanValue P (nerveVertex c)) :=
    (eval_vertex P _).trans (spaces.ofKan_vertexEquiv _).symm
  have hB : (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c')) spaces.{u}).app (op ⦋0⦌) P =
      spaces.ofKan (presheaves.kanValue P (nerveVertex c')) :=
    (eval_vertex P _).trans (spaces.ofKan_vertexEquiv _).symm
  have hMap : (spacesHom eG).hom = (presheaves.kanRestriction P (nerve.edgeMk g)).hom :=
    congrArg InducedCategory.Hom.hom (spacesHom_spacesEdgeOfHom (presheaves.kanRestriction P (nerve.edgeMk g)))
  have key {a₁ a₂ b₁ b₂ : spaces.{u} _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₂) (he : e₁.edge = e₂.edge)
      (z : π₀ (spaces.vertexEquiv a₁).obj) :
      Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) hb)
        (mapπ₀ (spacesHom e₁).hom z) =
      mapπ₀ (spacesHom e₂).hom
        (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) ha) z) := by
    subst ha hb; rw [Edge.ext he]; rfl
  rw [← hMap]
  exact key hA hB _ eG hEdgeEq _

private theorem presheafπ₀KanValueEquiv_map_edge (I : Type u) [SmallCategory I]
    {P Q : (presheaves (nerve I)) _⦋0⦌} (p : Edge P Q) (c : I)
    (x : ((presheafπ₀ I).obj (HomotopyCategory.mk P)).obj (op c)) :
    presheafπ₀KanValueEquiv I Q c (((presheafπ₀ I).map (homMk p)).app (op c) x) =
      mapπ₀ (presheaves.kanValueMap p (nerveVertex c)).hom (presheafπ₀KanValueEquiv I P c x) := by
  dsimp only [presheafπ₀KanValueEquiv, Equiv.trans_apply]
  rw [presheafπ₀EvalEquiv_map_edge I p c x]
  let eP : Edge (spaces.ofKan (presheaves.kanValue P (nerveVertex c)))
      (spaces.ofKan (presheaves.kanValue Q (nerveVertex c))) :=
    spacesEdgeOfHom (presheaves.kanValueMap p (nerveVertex c))
  have hEdgeEq : (p.map (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c))
      spaces.{u})).edge = eP.edge :=
    (presheaves.spacesEdgeOfHom_kanValueMap p (nerveVertex c)).symm
  have hA : (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c)) spaces.{u}).app (op ⦋0⦌) P =
      spaces.ofKan (presheaves.kanValue P (nerveVertex c)) :=
    (eval_vertex P _).trans (spaces.ofKan_vertexEquiv _).symm
  have hB : (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c)) spaces.{u}).app (op ⦋0⦌) Q =
      spaces.ofKan (presheaves.kanValue Q (nerveVertex c)) :=
    (eval_vertex Q _).trans (spaces.ofKan_vertexEquiv _).symm
  have hMap : (spacesHom eP).hom = (presheaves.kanValueMap p (nerveVertex c)).hom :=
    congrArg InducedCategory.Hom.hom (spacesHom_spacesEdgeOfHom (presheaves.kanValueMap p (nerveVertex c)))
  have key {a₁ a₂ b₁ b₂ : spaces.{u} _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₂) (he : e₁.edge = e₂.edge)
      (z : π₀ (spaces.vertexEquiv a₁).obj) :
      Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) hb)
        (mapπ₀ (spacesHom e₁).hom z) =
      mapπ₀ (spacesHom e₂).hom
        (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) ha) z) := by
    subst ha hb; rw [Edge.ext he]; rfl
  rw [← hMap]
  exact key hA hB _ eP hEdgeEq _

set_option backward.isDefEq.respectTransparency false in
private def toNerveRepresentableComponentsObjIso (I : Type u) [SmallCategory I] (i : I) :
    (toNerveHomotopyCategory I ⋙ representableComponents I).obj i ≅ yoneda.obj i := by
  letI : (toNerveHomotopyCategory I).IsEquivalence :=
    Functor.isEquivalence_of_iso (toNerveHomotopyCategoryIso I).symm
  let ffTo : (toNerveHomotopyCategory I).FullyFaithful :=
    (toNerveHomotopyCategory I).asEquivalence.fullyFaithfulFunctor
  let P : (presheaves (nerve I)) _⦋0⦌ := printedYonedaVertex (nerveVertex i)
  let compEquiv (c : I) :
      ((toNerveHomotopyCategory I ⋙ representableComponents I).obj i).obj (op c) ≃ (c ⟶ i) :=
    (presheafπ₀KanValueEquiv I P c).trans <|
    (presheaves.yonedaClassEquiv (nerveVertex c) P).symm.trans <|
    ((homotopyYonedaFullyFaithful (nerve I)).homEquiv
      (X := HomotopyCategory.mk (nerveVertex c))
      (Y := HomotopyCategory.mk (nerveVertex i))).symm.trans <|
    (ffTo.homEquiv (X := c) (Y := i)).symm
  refine NatIso.ofComponents (fun c ↦ Equiv.toIso (compEquiv c.unop)) (fun {c₁ c₂} g ↦ ?_)
  apply ConcreteCategory.hom_ext; intro x
  let e_g : Edge (nerveVertex c₂.unop) (nerveVertex c₁.unop) := nerve.edgeMk g.unop
  apply (ffTo.homEquiv (X := c₂.unop) (Y := i)).injective
  apply ((homotopyYonedaFullyFaithful (nerve I)).homEquiv
    (X := HomotopyCategory.mk (nerveVertex c₂.unop))
    (Y := HomotopyCategory.mk (nerveVertex i))).injective
  apply (presheaves.yonedaClassEquiv (nerveVertex c₂.unop) P).injective
  change (presheaves.yonedaClassEquiv (nerveVertex c₂.unop) P)
      (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
        (X := HomotopyCategory.mk (nerveVertex c₂.unop))
        (Y := HomotopyCategory.mk (nerveVertex i)))
        ((ffTo.homEquiv (X := c₂.unop) (Y := i))
          (compEquiv c₂.unop (((presheafπ₀ I).obj (HomotopyCategory.mk P)).map g x)))) =
    (presheaves.yonedaClassEquiv (nerveVertex c₂.unop) P)
      (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
        (X := HomotopyCategory.mk (nerveVertex c₂.unop))
        (Y := HomotopyCategory.mk (nerveVertex i)))
        ((ffTo.homEquiv (X := c₂.unop) (Y := i)) (g.unop ≫ compEquiv c₁.unop x)))
  have hLHS : (presheaves.yonedaClassEquiv (nerveVertex c₂.unop) P)
      (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
        (X := HomotopyCategory.mk (nerveVertex c₂.unop))
        (Y := HomotopyCategory.mk (nerveVertex i)))
        ((ffTo.homEquiv (X := c₂.unop) (Y := i))
          (compEquiv c₂.unop (((presheafπ₀ I).obj (HomotopyCategory.mk P)).map g x)))) =
      presheafπ₀KanValueEquiv I P c₂.unop (((presheafπ₀ I).obj (HomotopyCategory.mk P)).map g x) := by
    let z := presheafπ₀KanValueEquiv I P c₂.unop
      (((presheafπ₀ I).obj (HomotopyCategory.mk P)).map g x)
    calc _ = (presheaves.yonedaClassEquiv (nerveVertex c₂.unop) P)
              (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
                (X := HomotopyCategory.mk (nerveVertex c₂.unop))
                (Y := HomotopyCategory.mk (nerveVertex i)))
                (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
                  (X := HomotopyCategory.mk (nerveVertex c₂.unop))
                  (Y := HomotopyCategory.mk (nerveVertex i))).symm
                  ((presheaves.yonedaClassEquiv (nerveVertex c₂.unop) P).symm z))) :=
            congrArg _ (congrArg _ (Equiv.apply_symm_apply _ _))
      _ = (presheaves.yonedaClassEquiv (nerveVertex c₂.unop) P)
            ((presheaves.yonedaClassEquiv (nerveVertex c₂.unop) P).symm z) :=
            congrArg _ (Equiv.apply_symm_apply _ _)
      _ = z := Equiv.apply_symm_apply _ _
  let k : HomotopyCategory.mk (X := presheaves (nerve I))
      (printedYonedaVertex (nerveVertex c₁.unop)) ⟶ HomotopyCategory.mk P :=
    (presheaves.yonedaClassEquiv (nerveVertex c₁.unop) P).symm
      (presheafπ₀KanValueEquiv I P c₁.unop x)
  have hComp : ((homotopyYonedaFullyFaithful (nerve I)).homEquiv
      (X := HomotopyCategory.mk (nerveVertex c₂.unop))
      (Y := HomotopyCategory.mk (nerveVertex i)))
      ((ffTo.homEquiv (X := c₂.unop) (Y := i)) (g.unop ≫ compEquiv c₁.unop x)) =
      homMk (SiteSheaves.yonedaEdge e_g) ≫ k := by
    have hToComp : (ffTo.homEquiv (X := c₂.unop) (Y := i))
        (g.unop ≫ (ffTo.homEquiv (X := c₁.unop) (Y := i)).symm
          (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
            (X := HomotopyCategory.mk (nerveVertex c₁.unop))
            (Y := HomotopyCategory.mk (nerveVertex i))).symm k)) =
        homMk e_g ≫ ((homotopyYonedaFullyFaithful (nerve I)).homEquiv
          (X := HomotopyCategory.mk (nerveVertex c₁.unop))
          (Y := HomotopyCategory.mk (nerveVertex i))).symm k := by
      change (toNerveHomotopyCategory I).map (g.unop ≫ ffTo.preimage _) = _
      rw [Functor.map_comp, ffTo.map_preimage]; rfl
    change (homotopyYoneda (nerve I)).map ((ffTo.homEquiv (X := c₂.unop) (Y := i))
      (g.unop ≫ (ffTo.homEquiv (X := c₁.unop) (Y := i)).symm
        (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
          (X := HomotopyCategory.mk (nerveVertex c₁.unop))
          (Y := HomotopyCategory.mk (nerveVertex i))).symm k))) = _
    rw [hToComp, Functor.map_comp, homotopyYoneda_map_homMk]
    exact congrArg (homMk (SiteSheaves.yonedaEdge e_g) ≫ ·)
      (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
        (X := HomotopyCategory.mk (nerveVertex c₁.unop))
        (Y := HomotopyCategory.mk (nerveVertex i))).apply_symm_apply k)
  have hRHS : (presheaves.yonedaClassEquiv (nerveVertex c₂.unop) P)
      (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
        (X := HomotopyCategory.mk (nerveVertex c₂.unop))
        (Y := HomotopyCategory.mk (nerveVertex i)))
        ((ffTo.homEquiv (X := c₂.unop) (Y := i)) (g.unop ≫ compEquiv c₁.unop x))) =
      presheafπ₀KanValueEquiv I P c₂.unop (((presheafπ₀ I).obj (HomotopyCategory.mk P)).map g x) := by
    have h1 : presheaves.yonedaClass (homMk (SiteSheaves.yonedaEdge e_g) ≫ k) =
        mapπ₀ (presheaves.kanRestriction P e_g).hom (presheaves.yonedaClass k) :=
      presheaves.yonedaClass_yonedaEdge_comp e_g k
    have hK : presheaves.yonedaClass k = presheafπ₀KanValueEquiv I P c₁.unop x :=
      (presheaves.yonedaClassEquiv _ _).apply_symm_apply _
    rw [hComp, presheaves.yonedaClassEquiv_apply, h1, hK]
    exact (presheafπ₀KanValueEquiv_map_mor I P g.unop x).symm
  exact hLHS.trans hRHS.symm

set_option backward.isDefEq.respectTransparency false in
private def toNerveRepresentableComponentsIso (I : Type u) [SmallCategory I] :
    toNerveHomotopyCategory I ⋙ representableComponents I ≅ yoneda := by
  letI : (toNerveHomotopyCategory I).IsEquivalence :=
    Functor.isEquivalence_of_iso (toNerveHomotopyCategoryIso I).symm
  let ffTo : (toNerveHomotopyCategory I).FullyFaithful :=
    (toNerveHomotopyCategory I).asEquivalence.fullyFaithfulFunctor
  let P (i : I) : (presheaves (nerve I)) _⦋0⦌ := printedYonedaVertex (nerveVertex i)
  let compEquiv (i c : I) :
      ((toNerveHomotopyCategory I ⋙ representableComponents I).obj i).obj (op c) ≃ (c ⟶ i) :=
    (presheafπ₀KanValueEquiv I (P i) c).trans <|
    (presheaves.yonedaClassEquiv (nerveVertex c) (P i)).symm.trans <|
    ((homotopyYonedaFullyFaithful (nerve I)).homEquiv
      (X := HomotopyCategory.mk (nerveVertex c))
      (Y := HomotopyCategory.mk (nerveVertex i))).symm.trans <|
    (ffTo.homEquiv (X := c) (Y := i)).symm
  refine NatIso.ofComponents (toNerveRepresentableComponentsObjIso I) (fun {i₁ i₂} f ↦ ?_)
  ext c x
  let e_f : Edge (nerveVertex i₁) (nerveVertex i₂) := nerve.edgeMk f
  apply (ffTo.homEquiv (X := c.unop) (Y := i₂)).injective
  apply ((homotopyYonedaFullyFaithful (nerve I)).homEquiv
    (X := HomotopyCategory.mk (nerveVertex c.unop))
    (Y := HomotopyCategory.mk (nerveVertex i₂))).injective
  apply (presheaves.yonedaClassEquiv (nerveVertex c.unop) (P i₂)).injective
  change (presheaves.yonedaClassEquiv (nerveVertex c.unop) (P i₂))
      (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
        (X := HomotopyCategory.mk (nerveVertex c.unop))
        (Y := HomotopyCategory.mk (nerveVertex i₂)))
        ((ffTo.homEquiv (X := c.unop) (Y := i₂))
          (compEquiv i₂ c.unop
            (((presheafπ₀ I).map ((homotopyYoneda (nerve I)).map (homMk e_f))).app
              (op c.unop) x)))) =
    (presheaves.yonedaClassEquiv (nerveVertex c.unop) (P i₂))
      (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
        (X := HomotopyCategory.mk (nerveVertex c.unop))
        (Y := HomotopyCategory.mk (nerveVertex i₂)))
        ((ffTo.homEquiv (X := c.unop) (Y := i₂)) (compEquiv i₁ c.unop x ≫ f)))
  have hLHS : (presheaves.yonedaClassEquiv (nerveVertex c.unop) (P i₂))
      (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
        (X := HomotopyCategory.mk (nerveVertex c.unop))
        (Y := HomotopyCategory.mk (nerveVertex i₂)))
        ((ffTo.homEquiv (X := c.unop) (Y := i₂))
          (compEquiv i₂ c.unop
            (((presheafπ₀ I).map ((homotopyYoneda (nerve I)).map (homMk e_f))).app
              (op c.unop) x)))) =
      presheafπ₀KanValueEquiv I (P i₂) c.unop
        (((presheafπ₀ I).map ((homotopyYoneda (nerve I)).map (homMk e_f))).app
          (op c.unop) x) := by
    let z := presheafπ₀KanValueEquiv I (P i₂) c.unop
      (((presheafπ₀ I).map ((homotopyYoneda (nerve I)).map (homMk e_f))).app (op c.unop) x)
    calc _ = (presheaves.yonedaClassEquiv (nerveVertex c.unop) (P i₂))
              (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
                (X := HomotopyCategory.mk (nerveVertex c.unop))
                (Y := HomotopyCategory.mk (nerveVertex i₂)))
                (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
                  (X := HomotopyCategory.mk (nerveVertex c.unop))
                  (Y := HomotopyCategory.mk (nerveVertex i₂))).symm
                  ((presheaves.yonedaClassEquiv (nerveVertex c.unop) (P i₂)).symm z))) :=
            congrArg _ (congrArg _ (Equiv.apply_symm_apply _ _))
      _ = (presheaves.yonedaClassEquiv (nerveVertex c.unop) (P i₂))
            ((presheaves.yonedaClassEquiv (nerveVertex c.unop) (P i₂)).symm z) :=
            congrArg _ (Equiv.apply_symm_apply _ _)
      _ = z := Equiv.apply_symm_apply _ _
  let k : HomotopyCategory.mk (X := presheaves (nerve I))
      (printedYonedaVertex (nerveVertex c.unop)) ⟶ HomotopyCategory.mk (P i₁) :=
    (presheaves.yonedaClassEquiv (nerveVertex c.unop) (P i₁)).symm
      (presheafπ₀KanValueEquiv I (P i₁) c.unop x)
  let yf : Edge (P i₁) (P i₂) := SieveSubobjects.yonedaEdge e_f
  have hComp : ((homotopyYonedaFullyFaithful (nerve I)).homEquiv
      (X := HomotopyCategory.mk (nerveVertex c.unop))
      (Y := HomotopyCategory.mk (nerveVertex i₂)))
      ((ffTo.homEquiv (X := c.unop) (Y := i₂)) (compEquiv i₁ c.unop x ≫ f)) =
      k ≫ homMk yf := by
    have hToComp : (ffTo.homEquiv (X := c.unop) (Y := i₂))
        ((ffTo.homEquiv (X := c.unop) (Y := i₁)).symm
          (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
            (X := HomotopyCategory.mk (nerveVertex c.unop))
            (Y := HomotopyCategory.mk (nerveVertex i₁))).symm k) ≫ f) =
        ((homotopyYonedaFullyFaithful (nerve I)).homEquiv
          (X := HomotopyCategory.mk (nerveVertex c.unop))
          (Y := HomotopyCategory.mk (nerveVertex i₁))).symm k ≫ homMk e_f := by
      change (toNerveHomotopyCategory I).map (ffTo.preimage _ ≫ f) = _
      rw [Functor.map_comp, ffTo.map_preimage]; rfl
    change (homotopyYoneda (nerve I)).map ((ffTo.homEquiv (X := c.unop) (Y := i₂))
      ((ffTo.homEquiv (X := c.unop) (Y := i₁)).symm
        (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
          (X := HomotopyCategory.mk (nerveVertex c.unop))
          (Y := HomotopyCategory.mk (nerveVertex i₁))).symm k) ≫ f)) = _
    rw [hToComp, Functor.map_comp, homotopyYoneda_map_homMk]
    exact congrArg (· ≫ homMk yf)
      (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
        (X := HomotopyCategory.mk (nerveVertex c.unop))
        (Y := HomotopyCategory.mk (nerveVertex i₁))).apply_symm_apply k)
  have hRHS : (presheaves.yonedaClassEquiv (nerveVertex c.unop) (P i₂))
      (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
        (X := HomotopyCategory.mk (nerveVertex c.unop))
        (Y := HomotopyCategory.mk (nerveVertex i₂)))
        ((ffTo.homEquiv (X := c.unop) (Y := i₂)) (compEquiv i₁ c.unop x ≫ f))) =
      presheafπ₀KanValueEquiv I (P i₂) c.unop
        (((presheafπ₀ I).map ((homotopyYoneda (nerve I)).map (homMk e_f))).app
          (op c.unop) x) := by
    rw [hComp, presheaves.yonedaClassEquiv_apply, presheaves.yonedaClass_comp]
    have hK : presheaves.yonedaClass k = presheafπ₀KanValueEquiv I (P i₁) c.unop x :=
      (presheaves.yonedaClassEquiv _ _).apply_symm_apply _
    rw [hK, homotopyYoneda_map_homMk]
    exact (presheafπ₀KanValueEquiv_map_edge I yf c.unop x).symm
  exact hLHS.trans hRHS.symm

private def toNerveHomotopyCategoryCompCoordinatesIso (I : Type u) [SmallCategory I] :
    toNerveHomotopyCategory I ⋙ coordinates I ≅ 𝟭 I := by
  let hYon : (toNerveHomotopyCategory I ⋙ coordinates I) ⋙ yoneda ≅ 𝟭 I ⋙ yoneda :=
    (Functor.associator _ _ _).trans <|
    (Functor.isoWhiskerLeft (toNerveHomotopyCategory I) (coordinateNatIso I).symm).trans
      (toNerveRepresentableComponentsIso I)
  exact NatIso.ofComponents (fun i ↦ yoneda.preimageIso (hYon.app i)) (fun {i₁ i₂} f ↦ by
    apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_comp, Functor.preimageIso_hom, Functor.preimageIso_hom,
      Functor.map_preimage, Functor.map_preimage]
    exact hYon.hom.naturality f)

/-- Natural isomorphism identifying `(discSiteSheafToposEquiv J).functor ⋙ sheafToPresheaf J (Type u)`
with `mapHomotopyCategory (internalInclusion C _) ⋙ presheafπ₀ C`. -/
private def discSiteSheafToposFunctorToPresheafIso (J : GrothendieckTopology C) :
    (discSiteSheafToposEquiv J).functor ⋙ sheafToPresheaf J (Type u) ≅
      mapHomotopyCategory (internalInclusion C (ordinaryTopologyOnHomotopy C J)) ⋙ presheafπ₀ C := by
  let e1 : (discSiteSheafToposEquiv J).functor ⋙ sheafToPresheaf J (Type u) ≅
      (mapHomotopyCategory (internalInclusion C (ordinaryTopologyOnHomotopy C J)) ⋙ presheafπ₀ C) ⋙
        (Functor.whiskeringLeft _ _ _).obj
          ((nerveOrdinaryEquivalence C).inverse ⋙ coordinates C).op :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp; rfl)
  let α : (nerveOrdinaryEquivalence C).inverse ⋙ coordinates C ≅ 𝟭 C :=
    Functor.isoWhiskerRight (toNerveHomotopyCategoryIso C).symm (coordinates C) ≪≫
      toNerveHomotopyCategoryCompCoordinatesIso C
  let wIso : (Functor.whiskeringLeft Cᵒᵖ Cᵒᵖ (Type u)).obj
      ((nerveOrdinaryEquivalence C).inverse ⋙ coordinates C).op ≅
      𝟭 (Cᵒᵖ ⥤ Type u) :=
    ((Functor.whiskeringLeft Cᵒᵖ Cᵒᵖ (Type u)).mapIso (NatIso.op α.symm)).trans
      (NatIso.ofComponents (fun P ↦ Functor.leftUnitor P) (fun _ ↦ by ext; rfl))
  exact e1 ≪≫
    Functor.isoWhiskerLeft
      (mapHomotopyCategory (internalInclusion C (ordinaryTopologyOnHomotopy C J)) ⋙ presheafπ₀ C)
      wIso ≪≫
    Functor.rightUnitor _

private theorem mapπ₀_id_apply {X : SSet.{u}} (x : π₀ X) : mapπ₀ (𝟙 X) x = x := by
  obtain ⟨v, rfl⟩ := π₀.mk_surjective x
  rw [mapπ₀_mk]; rfl

private theorem mapπ₀_comp_apply {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : π₀ X) :
    mapπ₀ (f ≫ g) x = mapπ₀ g (mapπ₀ f x) := by
  obtain ⟨v, rfl⟩ := π₀.mk_surjective x
  rw [mapπ₀_mk, mapπ₀_mk, mapπ₀_mk]; rfl

/-- Direct functor `F ↦ (c ↦ π₀ (F.obj (op c)))` from `Cᵒᵖ ⥤ SSet.{u}` to `Cᵒᵖ ⥤ Type u`. -/
private def presheafPiZero (F : Cᵒᵖ ⥤ SSet.{u}) : Cᵒᵖ ⥤ Type u where
  obj c := π₀ (F.obj c)
  map f := TypeCat.ofHom (mapπ₀ (F.map f))
  map_id c := by
    ext x
    change mapπ₀ (F.map (𝟙 c)) x = x
    rw [F.map_id]
    exact mapπ₀_id_apply x
  map_comp f g := by
    ext x
    change mapπ₀ (F.map (f ≫ g)) x = mapπ₀ (F.map g) (mapπ₀ (F.map f) x)
    rw [F.map_comp]
    exact mapπ₀_comp_apply (F.map f) (F.map g) x

private def presheafPiZeroMap {F G : Cᵒᵖ ⥤ SSet.{u}} (φ : F ⟶ G) :
    presheafPiZero F ⟶ presheafPiZero G where
  app c := TypeCat.ofHom (mapπ₀ (φ.app c))
  naturality c d g := by
    ext x
    change mapπ₀ (φ.app d) (mapπ₀ (F.map g) x) = mapπ₀ (G.map g) (mapπ₀ (φ.app c) x)
    have hx : mapπ₀ (F.map g ≫ φ.app d) x = mapπ₀ (φ.app c ≫ G.map g) x :=
      congrArg (fun k ↦ mapπ₀ k x) (φ.naturality g)
    exact (mapπ₀_comp_apply (F.map g) (φ.app d) x).symm.trans
      (hx.trans (mapπ₀_comp_apply (φ.app c) (G.map g) x))

/-- Natural isomorphism `(presheafπ₀ C).obj (mk (θ F)) ≅ presheafPiZero F` for any `I`-bifibrant `F`. -/
private def presheafπ₀ThetaIso
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (F : Cᵒᵖ ⥤ SSet.{u}) (hF : BifibrantFor I F) :
    (presheafπ₀ C).obj
      (HomotopyCategory.mk ((injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
        (strictBifibrantVertex I F hF))) ≅
      presheafPiZero F := by
  let x := strictBifibrantVertex I F hF
  let θ := injectivePresheafComparison C I hIcof hIw
  have hObj (c : C) : (presheaves.kanValue (θ.app (op ⦋0⦌) x) (nerveVertex c)).obj = F.obj (op c) :=
    kanValue_injectivePresheafComparison_obj I hIcof hIw x c
  refine NatIso.ofComponents
    (fun c ↦ Equiv.toIso ((presheafπ₀KanValueEquiv C (θ.app (op ⦋0⦌) x) c.unop).trans
      (Equiv.cast (congrArg π₀ (hObj c.unop)))))
    (fun {c₁ c₂} g ↦ ?_)
  ext z
  change Equiv.cast (congrArg π₀ (hObj c₂.unop))
      (presheafπ₀KanValueEquiv C (θ.app (op ⦋0⦌) x) c₂.unop
        (((presheafπ₀ C).obj (HomotopyCategory.mk (θ.app (op ⦋0⦌) x))).map g z)) =
    mapπ₀ (F.map g) (Equiv.cast (congrArg π₀ (hObj c₁.unop))
      (presheafπ₀KanValueEquiv C (θ.app (op ⦋0⦌) x) c₁.unop z))
  rw [show g = g.unop.op from rfl, presheafπ₀KanValueEquiv_map_mor C (θ.app (op ⦋0⦌) x) g.unop z]
  have hRes := kanRestriction_injectivePresheafComparison_hom I hIcof hIw x g.unop
  have key {A B A' B' : SSet.{u}} (hA : A = A') (hB : B = B') (f : A ⟶ B) (f' : A' ⟶ B')
      (hf : f = eqToHom hA ≫ f' ≫ eqToHom hB.symm) (w : π₀ A) :
      Equiv.cast (congrArg π₀ hB) (mapπ₀ f w) = mapπ₀ f' (Equiv.cast (congrArg π₀ hA) w) := by
    subst hA hB
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Equiv.cast_refl, Equiv.refl_apply] at hf ⊢
    rw [hf]
  exact key (hObj c₁.unop) (hObj c₂.unop) _ (F.map g.unop.op) hRes _

set_option maxHeartbeats 1600000 in
/-- Naturality of `presheafπ₀ThetaIso` with respect to any strict morphism `φ : F ⟶ G`. -/
private theorem presheafπ₀ThetaIso_naturality
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {F G : Cᵒᵖ ⥤ SSet.{u}} (hF : BifibrantFor I F) (hG : BifibrantFor I G) (φ : F ⟶ G) :
    (presheafπ₀ C).map (homMk ((strictBifibrantEdge I hF hG φ).map
        (injectivePresheafComparison C I hIcof hIw))) ≫
      (presheafπ₀ThetaIso I hIcof hIw G hG).hom =
      (presheafπ₀ThetaIso I hIcof hIw F hF).hom ≫ presheafPiZeroMap φ := by
  let θ := injectivePresheafComparison C I hIcof hIw
  let s := strictBifibrantArrow I hF hG φ
  ext c z
  have hSrc : edgeVertex (s ≫ θ) 0 = θ.app (op ⦋0⦌) (strictBifibrantVertex I F hF) :=
    congrArg (θ.app (op ⦋0⦌)) (strictBifibrantArrow_source I hF hG φ)
  have hTgt : edgeVertex (s ≫ θ) 1 = θ.app (op ⦋0⦌) (strictBifibrantVertex I G hG) :=
    congrArg (θ.app (op ⦋0⦌)) (strictBifibrantArrow_target I hF hG φ)
  have hEdgeComp : ((strictBifibrantEdge I hF hG φ).map θ).edge = (edgeOfMap (s ≫ θ)).edge := by
    change θ.app (op ⦋1⦌) (strictBifibrantEdge I hF hG φ).edge = SSet.yonedaEquiv (s ≫ θ)
    rw [SSet.yonedaEquiv_comp]; rfl
  have hKanMapEq : ∀ {P₁ Q₁ P₂ Q₂ : (presheaves (nerve C)) _⦋0⦌}
      (hP : P₁ = P₂) (hQ : Q₁ = Q₂) (p₁ : Edge P₁ Q₁) (p₂ : Edge P₂ Q₂)
      (_ : p₁.edge = p₂.edge),
      (presheaves.kanValueMap p₁ (nerveObj c.unop)).hom =
        eqToHom (congrArg (fun X ↦ (presheaves.kanValue X (nerveObj c.unop)).obj) hP) ≫
          (presheaves.kanValueMap p₂ (nerveObj c.unop)).hom ≫
          eqToHom (congrArg (fun X ↦ (presheaves.kanValue X (nerveObj c.unop)).obj) hQ.symm) := by
    intro P₁ Q₁ P₂ Q₂ hP hQ p₁ p₂ hp
    subst hP hQ
    have : p₁ = p₂ := Edge.ext hp
    subst this
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change Equiv.cast (congrArg π₀ (kanValue_injectivePresheafComparison_obj I hIcof hIw _ c.unop))
      (presheafπ₀KanValueEquiv C (θ.app (op ⦋0⦌) (strictBifibrantVertex I G hG)) c.unop
        (((presheafπ₀ C).map (homMk ((strictBifibrantEdge I hF hG φ).map θ))).app c z)) =
    mapπ₀ (φ.app c) (Equiv.cast (congrArg π₀ (kanValue_injectivePresheafComparison_obj I hIcof hIw _ c.unop))
      (presheafπ₀KanValueEquiv C (θ.app (op ⦋0⦌) (strictBifibrantVertex I F hF)) c.unop z))
  rw [presheafπ₀KanValueEquiv_map_edge C ((strictBifibrantEdge I hF hG φ).map θ) c.unop z]
  have hMap := kanValueMap_injectivePresheafComparison_hom I hIcof hIw s c.unop
  have hEdgeMap : (edgePresheafMap I s).app c = φ.app c :=
    NatTrans.congr_app (edgePresheafMap_strictBifibrantArrow I hF hG φ) c
  have key {A B A' B' : SSet.{u}} (hA : A = A') (hB : B = B') (f : A ⟶ B) (f' : A' ⟶ B')
      (hf : f = eqToHom hA ≫ f' ≫ eqToHom hB.symm) (w : π₀ A) :
      Equiv.cast (congrArg π₀ hB) (mapπ₀ f w) = mapπ₀ f' (Equiv.cast (congrArg π₀ hA) w) := by
    subst hA hB
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Equiv.cast_refl, Equiv.refl_apply] at hf ⊢
    rw [hf]
  refine key (kanValue_injectivePresheafComparison_obj I hIcof hIw (strictBifibrantVertex I F hF) c.unop)
    (kanValue_injectivePresheafComparison_obj I hIcof hIw (strictBifibrantVertex I G hG) c.unop) _ (φ.app c) ?_ _
  change (presheaves.kanValueMap ((strictBifibrantEdge I hF hG φ).map θ) (nerveObj c.unop)).hom = _
  rw [hKanMapEq hSrc.symm hTgt.symm ((strictBifibrantEdge I hF hG φ).map θ) (edgeOfMap (s ≫ θ)) hEdgeComp]
  dsimp only [θ]
  rw [hMap, hEdgeMap]
  have aux {A B C D E F : SSet.{u}} (h1 : A = B) (h2 : B = C) (f : C ⟶ D) (h3 : D = E) (h4 : E = F) :
      eqToHom h1 ≫ (eqToHom h2 ≫ f ≫ eqToHom h3) ≫ eqToHom h4 =
        eqToHom (h1.trans h2) ≫ f ≫ eqToHom (h3.trans h4) := by
    subst h1 h2 h3 h4
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact aux _ _ (φ.app c) _ _

end DiscPiZeroComparison

end Sec4DPart2A_All


section Sec4DPart2B

open HigherToposTheory.HomotopyCategorySheaves
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod

variable {C : Type u} [SmallCategory C]

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

private def strictBifibrantFunctorLarge (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    {A : Type (u + 1)} [Category.{u} A]
    (D : A ⥤ Cᵒᵖ ⥤ SSet.{u}) (hD : ∀ a, BifibrantFor I (D.obj a)) :
    A ⥤ ForgetEnrichment SSet.{u} (BifibrantSubcategory I) where
  obj a := ForgetEnrichment.of SSet.{u} ⟨D.obj a, hD a⟩
  map f := ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} (D.map f))
  map_id a := by
    rw [← ForgetEnrichment.homOf_homTo SSet.{u} (𝟙 _), ForgetEnrichment.homTo_id]
    congr 1
    change eHomEquiv SSet.{u} (D.map (𝟙 a)) = eId SSet.{u} (D.obj a)
    rw [D.map_id, eHomEquiv_id]
  map_comp f g := by
    rw [← ForgetEnrichment.homOf_homTo SSet.{u} (_ ≫ _), ForgetEnrichment.homTo_comp,
      ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_homOf]
    congr 1
    change eHomEquiv SSet.{u} (D.map (f ≫ g)) =
      (λ_ (𝟙_ SSet.{u})).inv ≫ (eHomEquiv SSet.{u} (D.map f) ⊗ₘ eHomEquiv SSet.{u} (D.map g)) ≫
        eComp SSet.{u} (D.obj _) (D.obj _) (D.obj _)
    rw [D.map_comp, eHomEquiv_comp]

/-- Coherent nerve map `nerve A ⟶ bifibrantNerve I` for a `Category.{u}` on `A : Type (u + 1)`. -/
private def strictBifibrantNerveLarge (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    {A : Type (u + 1)} [Category.{u} A]
    (D : A ⥤ Cᵒᵖ ⥤ SSet.{u}) (hD : ∀ a, BifibrantFor I (D.obj a)) :
    nerve A ⟶ bifibrantNerve I :=
  nerveMap (strictBifibrantFunctorLarge I D hD) ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} (BifibrantSubcategory I))

private theorem strictBifibrantNerveLarge_restrict (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    {A A' : Type (u + 1)} [Category.{u} A] [Category.{u} A']
    (G : A' ⥤ A) (D : A ⥤ Cᵒᵖ ⥤ SSet.{u}) (hD : ∀ a, BifibrantFor I (D.obj a)) :
    nerveMap G ≫ strictBifibrantNerveLarge I D hD =
      strictBifibrantNerveLarge I (G ⋙ D) (fun a ↦ hD (G.obj a)) := by
  dsimp only [strictBifibrantNerveLarge]
  rw [← Category.assoc]
  congr 1

private theorem strictBifibrantNerveLarge_vertex (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    {A : Type (u + 1)} [Category.{u} A]
    (D : A ⥤ Cᵒᵖ ⥤ SSet.{u}) (hD : ∀ a, BifibrantFor I (D.obj a)) (a : A) :
    (strictBifibrantNerveLarge I D hD).app (op ⦋0⦌) (ComposableArrows.mk₀ a) =
      strictBifibrantVertex I (D.obj a) (hD a) := by
  apply (simplicialNerveVertexEquiv _).injective
  change (simplicialNerveVertexEquiv _) ((strictBifibrantNerveLarge I D hD).app (op ⦋0⦌) _) =
    (simplicialNerveVertexEquiv _) ((simplicialNerveVertexEquiv _).symm _)
  rw [Equiv.apply_symm_apply]
  rfl

/-- The walking arrow category `0 ≤ 1` living in `Type (u + 1)` with `Category.{u}` hom-sets, so
`Fin2Cat.{u} × A` has `Category.{u}` for any `Category.{u}` on `A : Type (u + 1)`. -/
private inductive Fin2Cat : Type (u + 1) where
  | zero
  | one

private def Fin2Cat.le (a b : Fin2Cat.{u}) : Prop :=
  match a, b with
  | .zero, _ => True
  | .one, .one => True
  | .one, .zero => False

private def Fin2Cat.toFin (a : Fin2Cat.{u}) : Fin 2 :=
  match a with
  | .zero => 0
  | .one => 1

private def Fin2Cat.ofFin (i : Fin 2) : Fin2Cat.{u} :=
  if i.val = 0 then .zero else .one

private theorem Fin2Cat.toFin_ofFin (i : Fin 2) : (Fin2Cat.ofFin.{u} i).toFin = i := by
  fin_cases i <;> rfl

private theorem Fin2Cat.ofFin_toFin (a : Fin2Cat.{u}) : Fin2Cat.ofFin a.toFin = a := by
  cases a <;> rfl

private theorem Fin2Cat.le_iff_toFin (a b : Fin2Cat.{u}) : a.le b ↔ a.toFin ≤ b.toFin := by
  cases a <;> cases b <;> simp [Fin2Cat.le, Fin2Cat.toFin]

private instance : Category.{u} Fin2Cat.{u} where
  Hom a b := ULift.{u} (PLift (a.le b))
  id a := ULift.up ⟨by cases a <;> trivial⟩
  comp {a b c} f g := ULift.up ⟨by
    cases a <;> cases b <;> cases c
    · trivial
    · trivial
    · exact g.down.down.elim
    · trivial
    · exact f.down.down.elim
    · exact f.down.down.elim
    · exact g.down.down.elim
    · trivial⟩

private instance (a b : Fin2Cat.{u}) : Subsingleton (a ⟶ b) :=
  ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ↦ rfl⟩

/-- Canonical isomorphism `Δ[1] ≅ nerve Fin2Cat.{u}` in `SSet.{u + 1}`. -/
private def deltaOneIsoNerveFin2Cat :
    (Δ[1] : SSet.{u + 1}) ≅ nerve Fin2Cat.{u} :=
  { hom :=
      { app := fun n ↦ ↾fun σ ↦
          { obj := fun i ↦ Fin2Cat.ofFin ((stdSimplex.objEquiv σ).toOrderHom i)
            map := fun h ↦ ULift.up ⟨(Fin2Cat.le_iff_toFin _ _).2 (by
              rw [Fin2Cat.toFin_ofFin, Fin2Cat.toFin_ofFin]
              exact (stdSimplex.objEquiv σ).toOrderHom.monotone (leOfHom h))⟩ }
        naturality := fun _ _ _ ↦ by ext _; rfl }
    inv :=
      { app := fun n ↦ ↾fun c ↦
          stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
            { toFun := fun i ↦ (c.obj i).toFin
              monotone' := fun _ _ h ↦ (Fin2Cat.le_iff_toFin _ _).1 (c.map (homOfLE h)).down.down })
        naturality := fun _ _ _ ↦ by ext _; rfl }
    hom_inv_id := by
      apply SSet.hom_ext; intro n; ext σ
      apply stdSimplex.objEquiv.injective
      change stdSimplex.objEquiv (stdSimplex.objEquiv.symm _) = stdSimplex.objEquiv σ
      rw [Equiv.apply_symm_apply]
      apply SimplexCategory.Hom.ext; ext i
      exact congrArg Fin.val (Fin2Cat.toFin_ofFin _)
    inv_hom_id := by
      apply SSet.hom_ext; intro n; ext c i
      change Fin2Cat.ofFin ((stdSimplex.objEquiv (stdSimplex.objEquiv.symm _)).toOrderHom i) = c.obj i
      rw [Equiv.apply_symm_apply]
      exact Fin2Cat.ofFin_toFin (c.obj i) }

/-- Canonical isomorphism `nerve (A × B) ≅ nerve A ⊗ nerve B` for `Category.{u}` on `Type (u + 1)`. -/
private def nerveProdIso (A B : Type (u + 1)) [Category.{u} A] [Category.{u} B] :
    nerve (A × B) ≅ nerve A ⊗ nerve B :=
  { hom := CartesianMonoidalCategory.lift
      (nerveMap (CategoryTheory.Prod.fst A B)) (nerveMap (CategoryTheory.Prod.snd A B))
    inv :=
      { app := fun n ↦ ↾fun p ↦ p.1.prod' p.2
        naturality := fun _ _ _ ↦ by ext _; rfl }
    hom_inv_id := by
      apply SSet.hom_ext; intro n; ext c
      refine ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by simp; rfl)
    inv_hom_id := by
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.hom_ext; intro n; ext p; rfl
      · apply SSet.hom_ext; intro n; ext p; rfl }

/-- The strict square functor `Fin2Cat × Fin2Cat ⥤ Cᵒᵖ ⥤ SSet.{u}` for a commutative
square `fst ≫ f = snd ≫ g` (`(0,0) ↦ P`, `(1,0) ↦ A`, `(0,1) ↦ B`, `(1,1) ↦ S`). -/
private def squareFunctorLarge {P A B S : Cᵒᵖ ⥤ SSet.{u}}
    {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S} (hw : fst ≫ f = snd ≫ g) :
    Fin2Cat.{u} × Fin2Cat.{u} ⥤ Cᵒᵖ ⥤ SSet.{u} where
  obj p := match p.1, p.2 with
    | .zero, .zero => P
    | .one, .zero => A
    | .zero, .one => B
    | .one, .one => S
  map {p q} h := by
    rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
    cases i₁ <;> cases i₂
    · cases j₁ <;> cases j₂
      · exact 𝟙 P
      · exact snd
      · exact h.2.down.down.elim
      · exact 𝟙 B
    · cases j₁ <;> cases j₂
      · exact fst
      · exact fst ≫ f
      · exact h.2.down.down.elim
      · exact g
    · exact h.1.down.down.elim
    · cases j₁ <;> cases j₂
      · exact 𝟙 A
      · exact f
      · exact h.2.down.down.elim
      · exact 𝟙 S
  map_id p := by
    rcases p with ⟨i, j⟩; cases i <;> cases j <;> rfl
  map_comp {p q r} h₁ h₂ := by
    rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩; rcases r with ⟨i₃, j₃⟩
    cases i₁ <;> cases i₂ <;> cases i₃
    all_goals try exact h₁.1.down.down.elim
    all_goals try exact h₂.1.down.down.elim
    all_goals
      cases j₁ <;> cases j₂ <;> cases j₃
      all_goals try exact h₁.2.down.down.elim
      all_goals try exact h₂.2.down.down.elim
      all_goals simp [hw]

private theorem squareFunctorLarge_bifibrant (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    {P A B S : Cᵒᵖ ⥤ SSet.{u}}
    (hP : BifibrantFor I P) (hA : BifibrantFor I A) (hB : BifibrantFor I B) (hS : BifibrantFor I S)
    {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S} (hw : fst ≫ f = snd ≫ g)
    (p : Fin2Cat.{u} × Fin2Cat.{u}) :
    BifibrantFor I ((squareFunctorLarge hw).obj p) := by
  rcases p with ⟨i, j⟩; cases i <;> cases j
  · exact hP
  · exact hB
  · exact hA
  · exact hS

/-! ### Abstracted Strict Loop Data (instantiated directly from `Sec4DPart1` & `Sec4Draft`) -/

/-- Bundled interface for the strict bifibrant path/loop construction verified in `Sec4Draft` and
`Sec4DPart1`. -/
private structure StrictLoopData (J : GrothendieckTopology C)
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) where
  hTermBif : BifibrantFor I (terminalSimplicialPresheaf C)
  hTermSh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
      (strictBifibrantVertex I (terminalSimplicialPresheaf C) hTermBif) ∈
    (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌)
  hTermFin : IsFinal (siteSheafTopos J) ⟨_, hTermSh⟩
  pathSpace : (F : Cᵒᵖ ⥤ SSet.{u}) → (terminalSimplicialPresheaf C ⟶ F) → (Cᵒᵖ ⥤ SSet.{u})
  loopSpace : (F : Cᵒᵖ ⥤ SSet.{u}) → (terminalSimplicialPresheaf C ⟶ F) → (Cᵒᵖ ⥤ SSet.{u})
  pathEval0 : (F : Cᵒᵖ ⥤ SSet.{u}) → (z : terminalSimplicialPresheaf C ⟶ F) → (pathSpace F z ⟶ F)
  pathToTerm : (F : Cᵒᵖ ⥤ SSet.{u}) → (z : terminalSimplicialPresheaf C ⟶ F) →
    (pathSpace F z ⟶ terminalSimplicialPresheaf C)
  pathConst : (F : Cᵒᵖ ⥤ SSet.{u}) → (z : terminalSimplicialPresheaf C ⟶ F) →
    (terminalSimplicialPresheaf C ⟶ pathSpace F z)
  loopFst : (F : Cᵒᵖ ⥤ SSet.{u}) → (z : terminalSimplicialPresheaf C ⟶ F) →
    (loopSpace F z ⟶ pathSpace F z)
  loopSnd : (F : Cᵒᵖ ⥤ SSet.{u}) → (z : terminalSimplicialPresheaf C ⟶ F) →
    (loopSpace F z ⟶ terminalSimplicialPresheaf C)
  loopBase : (F : Cᵒᵖ ⥤ SSet.{u}) → (z : terminalSimplicialPresheaf C ⟶ F) →
    (terminalSimplicialPresheaf C ⟶ loopSpace F z)
  pathMap : ∀ {F G : Cᵒᵖ ⥤ SSet.{u}} {zF : terminalSimplicialPresheaf C ⟶ F}
    {zG : terminalSimplicialPresheaf C ⟶ G} (f : F ⟶ G),
    zF ≫ f = zG → (pathSpace F zF ⟶ pathSpace G zG)
  loopMap : ∀ {F G : Cᵒᵖ ⥤ SSet.{u}} {zF : terminalSimplicialPresheaf C ⟶ F}
    {zG : terminalSimplicialPresheaf C ⟶ G} (f : F ⟶ G),
    zF ≫ f = zG → (loopSpace F zF ⟶ loopSpace G zG)
  pathMap_id : ∀ F z, pathMap (𝟙 F) (Category.comp_id z) = 𝟙 (pathSpace F z)
  pathMap_comp : ∀ {F G H zF zG zH} (f : F ⟶ G) (hf : zF ≫ f = zG)
    (g : G ⟶ H) (hg : zG ≫ g = zH),
    pathMap (f ≫ g) (by rw [← Category.assoc, hf, hg]) = pathMap f hf ≫ pathMap g hg
  loopMap_id : ∀ F z, loopMap (𝟙 F) (Category.comp_id z) = 𝟙 (loopSpace F z)
  loopMap_comp : ∀ {F G H zF zG zH} (f : F ⟶ G) (hf : zF ≫ f = zG)
    (g : G ⟶ H) (hg : zG ≫ g = zH),
    loopMap (f ≫ g) (by rw [← Category.assoc, hf, hg]) = loopMap f hf ≫ loopMap g hg
  pathConst_eval0 : ∀ F z, pathConst F z ≫ pathEval0 F z = z
  pathConst_toTerm : ∀ F z, pathConst F z ≫ pathToTerm F z = 𝟙 _
  loopBase_fst : ∀ F z, loopBase F z ≫ loopFst F z = pathConst F z
  loopBase_snd : ∀ F z, loopBase F z ≫ loopSnd F z = 𝟙 _
  loopSq_comm : ∀ F z, loopFst F z ≫ pathEval0 F z = loopSnd F z ≫ z
  pathMap_eval0 : ∀ {F G zF zG} (f : F ⟶ G) (hf : zF ≫ f = zG),
    pathMap f hf ≫ pathEval0 G zG = pathEval0 F zF ≫ f
  pathMap_const : ∀ {F G zF zG} (f : F ⟶ G) (hf : zF ≫ f = zG),
    pathConst F zF ≫ pathMap f hf = pathConst G zG
  loopMap_fst : ∀ {F G zF zG} (f : F ⟶ G) (hf : zF ≫ f = zG),
    loopMap f hf ≫ loopFst G zG = loopFst F zF ≫ pathMap f hf
  loopMap_snd : ∀ {F G zF zG} (f : F ⟶ G) (hf : zF ≫ f = zG),
    loopMap f hf ≫ loopSnd G zG = loopSnd F zF
  loopMap_base : ∀ {F G zF zG} (f : F ⟶ G) (hf : zF ≫ f = zG),
    loopBase F zF ≫ loopMap f hf = loopBase G zG
  hPathBif : ∀ {F}, BifibrantFor I F → ∀ z, BifibrantFor I (pathSpace F z)
  hLoopBif : ∀ {F}, BifibrantFor I F → ∀ z, BifibrantFor I (loopSpace F z)
  hPathToTermWeq : ∀ {F}, BifibrantFor I F → ∀ z,
    diagramWeakEquivalences Cᵒᵖ SSet.{u} (pathToTerm F z)
  hLoopPullback : ∀ {F}, BifibrantFor I F → ∀ (z : terminalSimplicialPresheaf C ⟶ F),
    IsPullback (loopSnd F z) (loopFst F z) z (pathEval0 F z)
  hPathEval0Fib : ∀ {F}, BifibrantFor I F → ∀ (z : terminalSimplicialPresheaf C ⟶ F),
    letI := I; Fibration (pathEval0 F z)
  hStrictPullbackSquare :
    ∀ {P A B S : Cᵒᵖ ⥤ SSet.{u}}
      (hP : BifibrantFor I P) (hA : BifibrantFor I A) (hB : BifibrantFor I B) (hS : BifibrantFor I S)
      {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}
      (hpb : IsPullback fst snd f g), (letI := I; Fibration g) →
      IsPullbackSquare
        ((deltaOneIsoNerveFin2Cat.hom ⊗ₘ deltaOneIsoNerveFin2Cat.hom) ≫
          (nerveProdIso Fin2Cat.{u} Fin2Cat.{u}).inv ≫
          strictBifibrantNerveLarge I (squareFunctorLarge hpb.w)
            (squareFunctorLarge_bifibrant I hP hA hB hS hpb.w) ≫
          injectivePresheafComparison C I hIcof hIw)
  hMemShOfWeq :
    ∀ {F G : Cᵒᵖ ⥤ SSet.{u}} (hF : BifibrantFor I F) (hG : BifibrantFor I G)
      (f : F ⟶ G), diagramWeakEquivalences Cᵒᵖ SSet.{u} f →
      (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I F hF) ∈
        (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌) →
      (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I G hG) ∈
        (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌)
  hFinalOfWeq :
    ∀ {F G : Cᵒᵖ ⥤ SSet.{u}} (hF : BifibrantFor I F) (hG : BifibrantFor I G)
      (f : F ⟶ G), diagramWeakEquivalences Cᵒᵖ SSet.{u} f →
      (hF_sh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I F hF) ∈
        (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌)) →
      (hG_sh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I G hG) ∈
        (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌)) →
      IsFinal (siteSheafTopos J) ⟨_, hF_sh⟩ → IsFinal (siteSheafTopos J) ⟨_, hG_sh⟩

/-! ### Category `PointedEMPresheaf`, `Φ_n`, `strictLoopFunctor`, and Global `strictLoopNatIso` -/

section GlobalLoopComparison

variable (J : GrothendieckTopology C)
  (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})

/-- A pointed `I`-bifibrant simplicial presheaf `(F, z : 1 ⟶ F)` whose image `θ(z)` is a pointed
sheaf in `siteSheafTopos J`. -/
private structure PointedSheafPresheaf where
  F : Cᵒᵖ ⥤ SSet.{u}
  hF : BifibrantFor I F
  z : terminalSimplicialPresheaf C ⟶ F
  hSh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
      (strictBifibrantVertex I F hF) ∈ (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌)

/-- Morphism of pointed `I`-bifibrant sheaves preserving the strict basepoint `z`. -/
@[ext]
private structure PointedSheafPresheafHom
    (X Y : PointedSheafPresheaf J I hIcof hIw) where
  hom : X.F ⟶ Y.F
  comm : X.z ≫ hom = Y.z

private instance : Category.{u} (PointedSheafPresheaf J I hIcof hIw) where
  Hom X Y := PointedSheafPresheafHom J I hIcof hIw X Y
  id X := ⟨𝟙 X.F, Category.comp_id X.z⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [← Category.assoc, f.comm, g.comm]⟩
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by cases f; cases g; cases h; simp

/-- The strict functor `Fin2Cat × PointedSheafPresheaf ⥤ Cᵒᵖ ⥤ SSet.{u}` sending
`(0, X) ↦ 1`, `(1, X) ↦ X.F`. -/
private def pointedSheafPresheafArrowFunctor :
    Fin2Cat.{u} × PointedSheafPresheaf J I hIcof hIw ⥤ Cᵒᵖ ⥤ SSet.{u} where
  obj p := match p.1 with
    | .zero => terminalSimplicialPresheaf C
    | .one => p.2.F
  map {p q} h := by
    rcases p with ⟨i₁, X⟩; rcases q with ⟨i₂, Y⟩
    cases i₁ <;> cases i₂
    · exact 𝟙 (terminalSimplicialPresheaf C)
    · exact Y.z
    · exact h.1.down.down.elim
    · exact h.2.hom
  map_id p := by rcases p with ⟨i, X⟩; cases i <;> rfl
  map_comp {p q r} h₁ h₂ := by
    rcases p with ⟨i₁, X⟩; rcases q with ⟨i₂, Y⟩; rcases r with ⟨i₃, Z⟩
    cases i₁ <;> cases i₂ <;> cases i₃
    all_goals try exact h₁.1.down.down.elim
    all_goals try exact h₂.1.down.down.elim
    all_goals first | rfl | (simp [h₂.2.comm])

private theorem pointedSheafPresheafArrowFunctor_bifibrant
    (SL : StrictLoopData J I hIcof hIw)
    (p : Fin2Cat.{u} × PointedSheafPresheaf J I hIcof hIw) :
    BifibrantFor I ((pointedSheafPresheafArrowFunctor J I hIcof hIw).obj p) := by
  rcases p with ⟨i, X⟩; cases i
  · exact SL.hTermBif
  · exact X.hF

/-- Helper: lift any map `f : A ⟶ presheaves (nerve C)` whose `0`-simplices are local into
`siteSheafTopos J`. -/
private def liftToSiteSheafTopos {A : SSet.{u + 1}} (f : A ⟶ presheaves (nerve C))
    (hf : ∀ v : A _⦋0⦌, f.app (op ⦋0⦌) v ∈ (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌)) :
    A ⟶ siteSheafTopos J :=
  Subcomplex.lift f (by
    rw [show sheavesOnSite (nerveTopology J) = siteSheaves (nerveTopology J) from
      (siteSheaves_eq_sheavesOnSite _).symm]
    refine range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
    have hv := hf v
    rw [show sheavesOnSite (nerveTopology J) = siteSheaves (nerveTopology J) from
      (siteSheaves_eq_sheavesOnSite _).symm] at hv
    exact (mem_fullSubcategory_obj_zero _ _).1 hv)

/-- The canonical simplicial map `nerve (PointedSheafPresheaf) ⟶ pointedObjects (siteSheafTopos J)`. -/
private def pointedSheafPresheafToPointed (SL : StrictLoopData J I hIcof hIw) :
    nerve (PointedSheafPresheaf J I hIcof hIw) ⟶ (pointedObjects (siteSheafTopos J) : SSet.{u + 1}) :=
  let raw : (Δ[1] : SSet.{u + 1}) ⊗ nerve (PointedSheafPresheaf J I hIcof hIw) ⟶ siteSheafTopos J :=
    liftToSiteSheafTopos J
      ((deltaOneIsoNerveFin2Cat.hom ▷ _) ≫
        (nerveProdIso Fin2Cat.{u} (PointedSheafPresheaf J I hIcof hIw)).inv ≫
        strictBifibrantNerveLarge I (pointedSheafPresheafArrowFunctor J I hIcof hIw)
          (pointedSheafPresheafArrowFunctor_bifibrant J I hIcof hIw SL) ≫
        injectivePresheafComparison C I hIcof hIw)
      (fun ⟨v, x⟩ ↦ by
        obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
        let A := x.obj 0
        have hx : x = ComposableArrows.mk₀ A := ComposableArrows.ext₀ rfl
        rw [hx]
        have hEq :
            (nerveProdIso Fin2Cat.{u} (PointedSheafPresheaf J I hIcof hIw)).inv.app (op ⦋0⦌)
              ((deltaOneIsoNerveFin2Cat.hom ▷ _).app (op ⦋0⦌)
                (stdSimplex.obj₀Equiv.symm k, ComposableArrows.mk₀ A)) =
              ComposableArrows.mk₀ (Fin2Cat.ofFin k, A) :=
          ComposableArrows.ext₀ rfl
        have hVal : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
            ((strictBifibrantNerveLarge I (pointedSheafPresheafArrowFunctor J I hIcof hIw)
              (pointedSheafPresheafArrowFunctor_bifibrant J I hIcof hIw SL)).app (op ⦋0⦌)
                (((nerveProdIso Fin2Cat.{u} (PointedSheafPresheaf J I hIcof hIw)).inv.app (op ⦋0⦌))
                  (((deltaOneIsoNerveFin2Cat.hom ▷ _).app (op ⦋0⦌))
                    (stdSimplex.obj₀Equiv.symm k, ComposableArrows.mk₀ A)))) =
            (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
              (strictBifibrantVertex I
                ((pointedSheafPresheafArrowFunctor J I hIcof hIw).obj (Fin2Cat.ofFin k, A))
                (pointedSheafPresheafArrowFunctor_bifibrant J I hIcof hIw SL (Fin2Cat.ofFin k, A))) :=
          (congrArg (fun u ↦ (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
            ((strictBifibrantNerveLarge I _ _).app (op ⦋0⦌) u)) hEq).trans
              (congrArg ((injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌))
                (strictBifibrantNerveLarge_vertex I _ _ _))
        change (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
            ((strictBifibrantNerveLarge I _ _).app (op ⦋0⦌) _) ∈ _
        refine hVal.symm ▸ ?_
        fin_cases k
        · exact SL.hTermSh
        · exact A.hSh)
  Subcomplex.lift (MonoidalClosed.curry raw) (by
    rw [pointedObjects_eq_fullSubcategory]
    refine range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_
    have : (siteSheafTopos J).Quasicategory :=
      (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    rw [stronglyFinal_iff_isFinal]
    change IsFinal (siteSheafTopos J) ((arrowEndpoint (siteSheafTopos J) 0).app (op ⦋0⦌)
      ((MonoidalClosed.curry raw).app (op ⦋0⦌) x))
    have h0 : (arrowEndpoint (siteSheafTopos J) 0).app (op ⦋0⦌)
        ((MonoidalClosed.curry raw).app (op ⦋0⦌) x) =
        raw.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, x) := by
      have hcomp := ConcreteCategory.congr_hom
        (NatTrans.congr_app (comp_evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
          (MonoidalClosed.curry raw)) (op ⦋0⦌)) x
      rw [MonoidalClosed.uncurry_curry] at hcomp
      exact hcomp
    rw [h0]
    let A := x.obj 0
    have hx : x = ComposableArrows.mk₀ A := ComposableArrows.ext₀ rfl
    rw [hx]
    have hVal : raw.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, ComposableArrows.mk₀ A) =
        ⟨(injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
          (strictBifibrantVertex I (terminalSimplicialPresheaf C) SL.hTermBif), SL.hTermSh⟩ := by
      apply Subtype.ext
      have hEq :
          (nerveProdIso Fin2Cat.{u} (PointedSheafPresheaf J I hIcof hIw)).inv.app (op ⦋0⦌)
            ((deltaOneIsoNerveFin2Cat.hom ▷ _).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0, ComposableArrows.mk₀ A)) =
            ComposableArrows.mk₀ (Fin2Cat.zero, A) :=
        ComposableArrows.ext₀ rfl
      exact (congrArg (fun u ↦ (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
        ((strictBifibrantNerveLarge I _ _).app (op ⦋0⦌) u)) hEq).trans
          (congrArg ((injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌))
            (strictBifibrantNerveLarge_vertex I _ _ (Fin2Cat.zero, A)))
    rw [hVal]
    exact SL.hTermFin)

/-- Pullback squares preserve `LocalEquivalences.IsLocal` objects. -/
private theorem isLocal_of_isPullbackSquare {D : SSet.{u + 1}} [D.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ D)) {σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ D}
    (hσ : IsPullbackSquare σ)
    (h10 : LocalEquivalences.IsLocal S (squareVertex σ 1 0))
    (h01 : LocalEquivalences.IsLocal S (squareVertex σ 0 1))
    (h11 : LocalEquivalences.IsLocal S (squareVertex σ 1 1)) :
    LocalEquivalences.IsLocal S (squareVertex σ 0 0) := by
  have hInlNeInr (a : (Δ[0] : SSet.{u + 1}) _⦋0⦌) (b : (horn 2 (2 : Fin 3) : SSet.{u + 1}) _⦋0⦌) :
      (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3) : SSet.{u + 1})).app (op ⦋0⦌) a ≠
      (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3) : SSet.{u + 1})).app (op ⦋0⦌) b := by
    let tA := stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u + 1})
    let tB := stdSimplex.isTerminalObj₀.from (horn 2 (2 : Fin 3) : SSet.{u + 1})
    let π : simplicialJoin (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3) : SSet.{u + 1}) ⟶
        (Δ[1] : SSet.{u + 1}) :=
      simplicialJoinBifunctor.map (tA ×ₘ tB) ≫ (simplicialJoinStdIso 0 0).hom
    intro hEq
    have hπ := congrArg (stdSimplex.obj₀Equiv ∘ π.app (op ⦋0⦌)) hEq
    have hL : stdSimplex.obj₀Equiv (π.app (op ⦋0⦌)
        ((simplicialJoinInl _ _).app (op ⦋0⦌) a)) = 0 := by
      change stdSimplex.obj₀Equiv ((simplicialJoinInl _ _ ≫
        simplicialJoinBifunctor.map (tA ×ₘ tB) ≫
          (simplicialJoinStdIso 0 0).hom).app (op ⦋0⦌) a) = 0
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, simplicialJoinStdIso_inl]
      have hx : tA.app (op ⦋0⦌) a = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      change stdSimplex.obj₀Equiv ((stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (tA.app (op ⦋0⦌) a)) = 0
      rw [hx]; rfl
    have hR : stdSimplex.obj₀Equiv (π.app (op ⦋0⦌)
        ((simplicialJoinInr _ _).app (op ⦋0⦌) b)) = 1 := by
      change stdSimplex.obj₀Equiv ((simplicialJoinInr _ _ ≫
        simplicialJoinBifunctor.map (tA ×ₘ tB) ≫
          (simplicialJoinStdIso 0 0).hom).app (op ⦋0⦌) b) = 1
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, simplicialJoinStdIso_inr]
      have hx : tB.app (op ⦋0⦌) b = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      change stdSimplex.obj₀Equiv ((stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (tB.app (op ⦋0⦌) b)) = 1
      rw [hx]; rfl
    exact absurd (hL.symm.trans (hπ.trans hR)) (by decide)
  have hHit : ∀ (a b : Fin 2), (a, b) ≠ (0, 0) →
      (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b) ∈
        Set.range ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3)) ≫
          horn22LeftConeIsoSquare.hom).app (op ⦋0⦌)) := by
    intro a b hab
    have hEq : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3)) ≫
        horn22LeftConeIsoSquare.hom = productSquareCospan ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom := by
      rw [horn22LeftConeIsoSquare_hom_eq]
      change LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3)) ≫
        cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom = _
      rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _)
        cospanConeProductIso.hom, productSquareCospan_eq]
    rw [hEq]
    fin_cases a <;> fin_cases b
    · exact False.elim (hab rfl)
    · refine ⟨(stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0), ?_⟩
      change ((stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂) ≫ productSquareCospan ≫
        (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
      rw [Category.assoc (stdSimplex.δ (1 : Fin 2)), ← Category.assoc SSet.horn₂₂.ι₁₂,
        productSquareCospan_second]
      rfl
    · refine ⟨(stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0), ?_⟩
      change ((stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂) ≫ productSquareCospan ≫
        (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
      rw [Category.assoc (stdSimplex.δ (1 : Fin 2)), ← Category.assoc SSet.horn₂₂.ι₀₂,
        productSquareCospan_first]
      rfl
    · refine ⟨(stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0), ?_⟩
      change ((stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂) ≫ productSquareCospan ≫
        (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
      rw [Category.assoc (stdSimplex.δ (0 : Fin 2)), ← Category.assoc SSet.horn₂₂.ι₀₂,
        productSquareCospan_first]
      rfl
  have hApex : horn22LeftConeIsoSquare.hom.app (op ⦋0⦌) (simplicialLeftConeVertex _) =
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
    let v := horn22LeftConeIsoSquare.hom.app (op ⦋0⦌) (simplicialLeftConeVertex _)
    obtain ⟨a, ha⟩ := stdSimplex.obj₀Equiv.symm.surjective v.1
    obtain ⟨b, hb⟩ := stdSimplex.obj₀Equiv.symm.surjective v.2
    have hv : v = (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b) :=
      Prod.ext ha.symm hb.symm
    change v = _
    rw [hv]
    by_contra hne
    have hab : (a, b) ≠ (0, 0) := fun h ↦ hne (by cases h; rfl)
    obtain ⟨y, hy⟩ := hHit a b hab
    have hinj := (ConcreteCategory.bijective_of_isIso
      (horn22LeftConeIsoSquare.{u + 1}.hom.app (op ⦋0⦌))).1
    have hEq := hinj (hv.trans hy.symm)
    exact hInlNeInr _ y hEq
  have h00_eq : (horn22LeftConeIsoSquare.hom ≫ σ).app (op ⦋0⦌) (simplicialLeftConeVertex _) =
      squareVertex σ 0 0 := by
    change σ.app (op ⦋0⦌) (horn22LeftConeIsoSquare.hom.app (op ⦋0⦌) (simplicialLeftConeVertex _)) = _
    rw [hApex]
    rfl
  rw [← h00_eq]
  refine LocalEquivalences.isLocal_of_isLimitDiagram S hσ fun k ↦ ?_
  let w := horn22LeftConeIsoSquare.hom.app (op ⦋0⦌)
    ((simplicialLeftConeDiagram.app _).app (op ⦋0⦌) k)
  have hNe : w ≠ (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
    intro heq
    have hinj := (ConcreteCategory.bijective_of_isIso
      (horn22LeftConeIsoSquare.{u + 1}.hom.app (op ⦋0⦌))).1
    exact hInlNeInr _ k (hinj (hApex.trans heq.symm))
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective w.1
  obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective w.2
  have hw : w = (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) :=
    Prod.ext hi.symm hj.symm
  change LocalEquivalences.IsLocal S (σ.app (op ⦋0⦌) w)
  rw [hw]
  fin_cases i <;> fin_cases j
  · exfalso; exact hNe hw
  · exact h01
  · exact h10
  · exact h11

/-- The strict loop functor on `PointedSheafPresheaf`: sends `(F, z)` to `(Ω₁(F, z), loopBase)`. -/
private def strictLoopPresheafFunctor (SL : StrictLoopData J I hIcof hIw) :
    PointedSheafPresheaf J I hIcof hIw ⥤ PointedSheafPresheaf J I hIcof hIw where
  obj X :=
    { F := SL.loopSpace X.F X.z
      hF := SL.hLoopBif X.hF X.z
      z := SL.loopBase X.F X.z
      hSh := by
        have hConstWeq : diagramWeakEquivalences Cᵒᵖ SSet.{u} (SL.pathConst X.F X.z) := by
          rw [diagramWeakEquivalences_iff]; intro c
          have : WeakEquivalence ((SL.pathToTerm X.F X.z).app c) :=
            (diagramWeakEquivalences_iff _).1 (SL.hPathToTermWeq X.hF X.z) c
          have : WeakEquivalence (𝟙 ((terminalSimplicialPresheaf C).obj c)) :=
            (weakEquivalence_iff _).2 (MorphismProperty.id_mem _ _)
          exact weakEquivalence_of_postcomp_of_fac (f := (SL.pathConst X.F X.z).app c)
            (g := (SL.pathToTerm X.F X.z).app c) (fg := 𝟙 _)
            (NatTrans.congr_app (SL.pathConst_toTerm X.F X.z) c)
        have hPSh := SL.hMemShOfWeq SL.hTermBif (SL.hPathBif X.hF X.z) (SL.pathConst X.F X.z)
          hConstWeq SL.hTermSh
        have hPb := SL.hStrictPullbackSquare (SL.hLoopBif X.hF X.z) SL.hTermBif
          (SL.hPathBif X.hF X.z) X.hF (SL.hLoopPullback X.hF X.z) (SL.hPathEval0Fib X.hF X.z)
        have hLoc : LocalEquivalences.IsLocal (coveringSubobjectMaps (nerveTopology J))
            ((injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
              (strictBifibrantVertex I (SL.loopSpace X.F X.z) (SL.hLoopBif X.hF X.z))) := by
          have : (presheaves (nerve C)).Quasicategory := functorSimplicialSet_quasicategory _ _
          let sqX := (deltaOneIsoNerveFin2Cat.hom ⊗ₘ deltaOneIsoNerveFin2Cat.hom) ≫
            (nerveProdIso Fin2Cat.{u} Fin2Cat.{u}).inv ≫
            strictBifibrantNerveLarge I (squareFunctorLarge (SL.hLoopPullback X.hF X.z).w)
              (squareFunctorLarge_bifibrant I (SL.hLoopBif X.hF X.z) SL.hTermBif
                (SL.hPathBif X.hF X.z) X.hF (SL.hLoopPullback X.hF X.z).w) ≫
            injectivePresheafComparison C I hIcof hIw
          have hSqPt (i j : Fin 2) :
              (nerveProdIso Fin2Cat.{u} Fin2Cat.{u}).inv.app (op ⦋0⦌)
                ((deltaOneIsoNerveFin2Cat.hom ⊗ₘ deltaOneIsoNerveFin2Cat.hom).app (op ⦋0⦌)
                  (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)) =
                ComposableArrows.mk₀ (Fin2Cat.ofFin i, Fin2Cat.ofFin j) :=
            ComposableArrows.ext₀ rfl
          have hSqEval (i j : Fin 2) :
              squareVertex sqX i j =
                (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
                  (strictBifibrantVertex I
                    ((squareFunctorLarge (SL.hLoopPullback X.hF X.z).w).obj
                      (Fin2Cat.ofFin i, Fin2Cat.ofFin j))
                    (squareFunctorLarge_bifibrant I (SL.hLoopBif X.hF X.z) SL.hTermBif
                      (SL.hPathBif X.hF X.z) X.hF (SL.hLoopPullback X.hF X.z).w
                      (Fin2Cat.ofFin i, Fin2Cat.ofFin j))) :=
            (congrArg (fun u ↦ (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
              ((strictBifibrantNerveLarge I _ _).app (op ⦋0⦌) u)) (hSqPt i j)).trans
                (congrArg ((injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌))
                  (strictBifibrantNerveLarge_vertex I _ _ _))
          have h00 : squareVertex sqX 0 0 =
              (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
                (strictBifibrantVertex I (SL.loopSpace X.F X.z) (SL.hLoopBif X.hF X.z)) :=
            hSqEval 0 0
          have h10 : LocalEquivalences.IsLocal (coveringSubobjectMaps (nerveTopology J))
              (squareVertex sqX 1 0) := by
            rw [hSqEval 1 0]; exact (mem_sheavesOnSite_iff (nerveTopology J) _).1 SL.hTermSh
          have h01 : LocalEquivalences.IsLocal (coveringSubobjectMaps (nerveTopology J))
              (squareVertex sqX 0 1) := by
            rw [hSqEval 0 1]; exact (mem_sheavesOnSite_iff (nerveTopology J) _).1 hPSh
          have h11 : LocalEquivalences.IsLocal (coveringSubobjectMaps (nerveTopology J))
              (squareVertex sqX 1 1) := by
            rw [hSqEval 1 1]; exact (mem_sheavesOnSite_iff (nerveTopology J) _).1 X.hSh
          rw [← h00]
          exact isLocal_of_isPullbackSquare (coveringSubobjectMaps (nerveTopology J)) hPb h10 h01 h11
        exact (mem_sheavesOnSite_iff (nerveTopology J) _).2 hLoc }
  map {X Y} f := ⟨SL.loopMap f.hom f.comm, SL.loopMap_base f.hom f.comm⟩
  map_id X := by apply PointedSheafPresheafHom.ext; exact SL.loopMap_id X.F X.z
  map_comp {X Y Z} f g := by apply PointedSheafPresheafHom.ext; exact SL.loopMap_comp f.hom f.comm g.hom g.comm

/-- Explicit object action of `globalLoopSquareFunctor`. -/
private def globalLoopSquareObj (SL : StrictLoopData J I hIcof hIw)
    (t i j : Fin2Cat.{u}) (X : PointedSheafPresheaf J I hIcof hIw) : Cᵒᵖ ⥤ SSet.{u} :=
  match t, i, j with
  | .zero, _, _ => terminalSimplicialPresheaf C
  | .one, .zero, .zero => SL.loopSpace X.F X.z
  | .one, .one, .zero => terminalSimplicialPresheaf C
  | .one, .zero, .one => SL.pathSpace X.F X.z
  | .one, .one, .one => X.F

/-- Explicit morphism action of `globalLoopSquareFunctor` avoiding tuple-eliminator bloat. -/
private def globalLoopSquareMap (SL : StrictLoopData J I hIcof hIw)
    {t₁ t₂ i₁ i₂ j₁ j₂ : Fin2Cat.{u}} {X Y : PointedSheafPresheaf J I hIcof hIw}
    (ht : t₁ ⟶ t₂) (hi : i₁ ⟶ i₂) (hj : j₁ ⟶ j₂) (f : X ⟶ Y) :
    globalLoopSquareObj J I hIcof hIw SL t₁ i₁ j₁ X ⟶
      globalLoopSquareObj J I hIcof hIw SL t₂ i₂ j₂ Y :=
  match t₁, t₂, i₁, i₂, j₁, j₂ with
  | .zero, .zero, _, _, _, _ => 𝟙 (terminalSimplicialPresheaf C)
  | .zero, .one, _, .zero, _, .zero => SL.loopBase Y.F Y.z
  | .zero, .one, _, .zero, _, .one => SL.pathConst Y.F Y.z
  | .zero, .one, _, .one, _, .zero => 𝟙 (terminalSimplicialPresheaf C)
  | .zero, .one, _, .one, _, .one => Y.z
  | .one, .zero, _, _, _, _ => ht.down.down.elim
  | .one, .one, .zero, .zero, .zero, .zero => SL.loopMap f.hom f.comm
  | .one, .one, .zero, .zero, .zero, .one => SL.loopFst X.F X.z ≫ SL.pathMap f.hom f.comm
  | .one, .one, .zero, .zero, .one, .zero => hj.down.down.elim
  | .one, .one, .zero, .zero, .one, .one => SL.pathMap f.hom f.comm
  | .one, .one, .zero, .one, .zero, .zero => SL.loopSnd X.F X.z
  | .one, .one, .zero, .one, .zero, .one => SL.loopSnd X.F X.z ≫ Y.z
  | .one, .one, .zero, .one, .one, .zero => hj.down.down.elim
  | .one, .one, .zero, .one, .one, .one => SL.pathEval0 X.F X.z ≫ f.hom
  | .one, .one, .one, .zero, _, _ => hi.down.down.elim
  | .one, .one, .one, .one, .zero, .zero => 𝟙 (terminalSimplicialPresheaf C)
  | .one, .one, .one, .one, .zero, .one => Y.z
  | .one, .one, .one, .one, .one, .zero => hj.down.down.elim
  | .one, .one, .one, .one, .one, .one => f.hom

/-- The global strict pointed pullback square functor
`Fin2Cat × ((Fin2Cat × Fin2Cat) × PointedSheafPresheaf) ⥤ Cᵒᵖ ⥤ SSet.{u}`
encoding the loop pullback square naturally on ALL pointed `I`-bifibrant sheaves at once. -/
private def globalLoopSquareFunctor (SL : StrictLoopData J I hIcof hIw) :
    Fin2Cat.{u} × ((Fin2Cat.{u} × Fin2Cat.{u}) × PointedSheafPresheaf J I hIcof hIw) ⥤ Cᵒᵖ ⥤ SSet.{u} where
  obj p := globalLoopSquareObj J I hIcof hIw SL p.1 p.2.1.1 p.2.1.2 p.2.2
  map h := globalLoopSquareMap J I hIcof hIw SL h.1 h.2.1.1 h.2.1.2 h.2.2
  map_id p := by
    rcases p with ⟨t, ⟨i, j⟩, X⟩
    cases t
    · rfl
    · cases i <;> cases j
      · exact SL.loopMap_id X.F X.z
      · exact SL.pathMap_id X.F X.z
      · rfl
      · rfl
  map_comp {p q r} h₁ h₂ := by
    rcases p with ⟨t₁, ⟨i₁, j₁⟩, X⟩
    rcases q with ⟨t₂, ⟨i₂, j₂⟩, Y⟩
    rcases r with ⟨t₃, ⟨i₃, j₃⟩, Z⟩
    rcases h₁ with ⟨ht1, ⟨hi1, hj1⟩, f⟩
    rcases h₂ with ⟨ht2, ⟨hi2, hj2⟩, g⟩
    cases t₁ <;> cases t₂ <;> cases t₃
    all_goals try exact ht1.down.down.elim
    all_goals try exact ht2.down.down.elim
    · exact (Category.id_comp _).symm
    · cases i₃ <;> cases j₃ <;> exact (Category.id_comp _).symm
    · cases i₂ <;> cases i₃
      all_goals try exact hi2.down.down.elim
      · cases j₂ <;> cases j₃
        all_goals try exact hj2.down.down.elim
        · exact (SL.loopMap_base g.hom g.comm).symm
        · dsimp only [globalLoopSquareMap]
          rw [← Category.assoc, SL.loopBase_fst, SL.pathMap_const]
        · exact (SL.pathMap_const g.hom g.comm).symm
      · cases j₂ <;> cases j₃
        all_goals try exact hj2.down.down.elim
        · exact (SL.loopBase_snd Y.F Y.z).symm
        · dsimp only [globalLoopSquareMap]
          rw [← Category.assoc, SL.loopBase_snd]
          exact (Category.id_comp Z.z).symm
        · dsimp only [globalLoopSquareMap]
          rw [← Category.assoc, SL.pathConst_eval0, g.comm]
      · cases j₂ <;> cases j₃
        all_goals try exact hj2.down.down.elim
        · exact (Category.id_comp _).symm
        · exact (Category.id_comp _).symm
        · exact g.comm.symm
    · cases i₁ <;> cases i₂ <;> cases i₃
      all_goals try exact hi1.down.down.elim
      all_goals try exact hi2.down.down.elim
      · cases j₁ <;> cases j₂ <;> cases j₃
        all_goals try exact hj1.down.down.elim
        all_goals try exact hj2.down.down.elim
        · exact SL.loopMap_comp f.hom f.comm g.hom g.comm
        · dsimp only [globalLoopSquareMap]
          rw [← Category.assoc, SL.loopMap_fst, Category.assoc, ← SL.pathMap_comp]; rfl
        · dsimp only [globalLoopSquareMap]
          rw [Category.assoc, ← SL.pathMap_comp]; rfl
        · exact SL.pathMap_comp f.hom f.comm g.hom g.comm
      · cases j₁ <;> cases j₂ <;> cases j₃
        all_goals try exact hj1.down.down.elim
        all_goals try exact hj2.down.down.elim
        · exact (SL.loopMap_snd f.hom f.comm).symm
        · dsimp only [globalLoopSquareMap]
          rw [← Category.assoc, SL.loopMap_snd]
        · dsimp only [globalLoopSquareMap]
          rw [Category.assoc, ← Category.assoc (SL.pathMap f.hom f.comm), SL.pathMap_eval0]
          change SL.loopSnd X.F X.z ≫ Z.z = (SL.loopFst X.F X.z ≫ SL.pathEval0 X.F X.z ≫ f.hom) ≫ g.hom
          rw [← Category.assoc, SL.loopSq_comm, Category.assoc, Category.assoc, ← Category.assoc X.z,
            f.comm, g.comm]
        · dsimp only [globalLoopSquareMap]
          rw [← Category.assoc, SL.pathMap_eval0, Category.assoc]; rfl
      · cases j₁ <;> cases j₂ <;> cases j₃
        all_goals try exact hj1.down.down.elim
        all_goals try exact hj2.down.down.elim
        · exact (Category.comp_id _).symm
        · rfl
        · dsimp only [globalLoopSquareMap]
          rw [Category.assoc, g.comm]
        · dsimp only [globalLoopSquareMap]
          rw [Category.assoc]; rfl
      · cases j₁ <;> cases j₂ <;> cases j₃
        all_goals try exact hj1.down.down.elim
        all_goals try exact hj2.down.down.elim
        · exact (Category.id_comp _).symm
        · exact (Category.id_comp _).symm
        · exact g.comm.symm
        · rfl

/-- **Global strict-to-∞ loop comparison**: on ALL pointed `I`-bifibrant sheaves simultaneously,
`nerveMap strictLoopPresheafFunctor ≫ pointedSheafPresheafToPointed` is homotopic to
`pointedSheafPresheafToPointed ≫ loopObject (siteSheafTopos J) _`. -/
private theorem areHomotopic_strictLoopPresheafFunctor (SL : StrictLoopData J I hIcof hIw) :
    let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    AreHomotopic
      (nerveMap (strictLoopPresheafFunctor J I hIcof hIw SL) ≫
        pointedSheafPresheafToPointed J I hIcof hIw SL)
      (pointedSheafPresheafToPointed J I hIcof hIw SL ≫
        loopObject (siteSheafTopos J)
          (isInfinityTopos_siteSheafTopos J).connectivityAmbient.hasZeroTruncationLimits) := by
  let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  let X := siteSheafTopos J
  let hX := isInfinityTopos_siteSheafTopos J
  let 𝒞 := PointedSheafPresheaf J I hIcof hIw
  let G : nerve 𝒞 ⟶ (pointedObjects X : SSet.{u + 1}) :=
    pointedSheafPresheafToPointed J I hIcof hIw SL
  let ΩG : nerve 𝒞 ⟶ (pointedObjects X : SSet.{u + 1}) :=
    nerveMap (strictLoopPresheafFunctor J I hIcof hIw SL) ≫ G
  have hBif (p : Fin2Cat.{u} × ((Fin2Cat.{u} × Fin2Cat.{u}) × 𝒞)) :
      BifibrantFor I ((globalLoopSquareFunctor J I hIcof hIw SL).obj p) := by
    rcases p with ⟨t, ⟨i, j⟩, A⟩
    cases t
    · exact SL.hTermBif
    · cases i <;> cases j
      · exact SL.hLoopBif A.hF A.z
      · exact SL.hPathBif A.hF A.z
      · exact SL.hTermBif
      · exact A.hF
  have hPathSh (A : 𝒞) :
      (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
        (strictBifibrantVertex I (SL.pathSpace A.F A.z) (SL.hPathBif A.hF A.z)) ∈
        (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌) := by
    have hConstWeq : diagramWeakEquivalences Cᵒᵖ SSet.{u} (SL.pathConst A.F A.z) := by
      rw [diagramWeakEquivalences_iff]; intro c
      have : WeakEquivalence ((SL.pathToTerm A.F A.z).app c) :=
        (diagramWeakEquivalences_iff _).1 (SL.hPathToTermWeq A.hF A.z) c
      have : WeakEquivalence (𝟙 ((terminalSimplicialPresheaf C).obj c)) :=
        (weakEquivalence_iff _).2 (MorphismProperty.id_mem _ _)
      exact weakEquivalence_of_postcomp_of_fac (f := (SL.pathConst A.F A.z).app c)
        (g := (SL.pathToTerm A.F A.z).app c) (fg := 𝟙 _)
        (NatTrans.congr_app (SL.pathConst_toTerm A.F A.z) c)
    exact SL.hMemShOfWeq SL.hTermBif (SL.hPathBif A.hF A.z) (SL.pathConst A.F A.z)
      hConstWeq SL.hTermSh
  let raw : (Δ[1] : SSet.{u + 1}) ⊗ (((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ nerve 𝒞) ⟶ X :=
    liftToSiteSheafTopos J
      ((deltaOneIsoNerveFin2Cat.hom ⊗ₘ
          (((deltaOneIsoNerveFin2Cat.hom ⊗ₘ deltaOneIsoNerveFin2Cat.hom) ≫
            (nerveProdIso Fin2Cat.{u} Fin2Cat.{u}).inv) ▷ nerve 𝒞)) ≫
        ((nerve Fin2Cat.{u}) ◁ (nerveProdIso (Fin2Cat.{u} × Fin2Cat.{u}) 𝒞).inv) ≫
        (nerveProdIso Fin2Cat.{u} ((Fin2Cat.{u} × Fin2Cat.{u}) × 𝒞)).inv ≫
        strictBifibrantNerveLarge I (globalLoopSquareFunctor J I hIcof hIw SL) hBif ≫
        injectivePresheafComparison C I hIcof hIw)
      (fun ⟨vt, ⟨vi, vj⟩, x⟩ ↦ by
        obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective vt
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective vi
        obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective vj
        let A := x.obj 0
        have hx : x = ComposableArrows.mk₀ A := ComposableArrows.ext₀ rfl
        rw [hx]
        have hEq :
            (nerveProdIso Fin2Cat.{u} ((Fin2Cat.{u} × Fin2Cat.{u}) × 𝒞)).inv.app (op ⦋0⦌)
              (((nerve Fin2Cat.{u}) ◁ (nerveProdIso (Fin2Cat.{u} × Fin2Cat.{u}) 𝒞).inv).app (op ⦋0⦌)
                ((deltaOneIsoNerveFin2Cat.hom ⊗ₘ
                    (((deltaOneIsoNerveFin2Cat.hom ⊗ₘ deltaOneIsoNerveFin2Cat.hom) ≫
                      (nerveProdIso Fin2Cat.{u} Fin2Cat.{u}).inv) ▷ nerve 𝒞)).app (op ⦋0⦌)
                  (stdSimplex.obj₀Equiv.symm t,
                    ((stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j),
                      ComposableArrows.mk₀ A)))) =
              ComposableArrows.mk₀ (Fin2Cat.ofFin t, ((Fin2Cat.ofFin i, Fin2Cat.ofFin j), A)) :=
          ComposableArrows.ext₀ rfl
        have hVal : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
            ((strictBifibrantNerveLarge I (globalLoopSquareFunctor J I hIcof hIw SL) hBif).app (op ⦋0⦌)
              ((nerveProdIso Fin2Cat.{u} ((Fin2Cat.{u} × Fin2Cat.{u}) × 𝒞)).inv.app (op ⦋0⦌)
                (((nerve Fin2Cat.{u}) ◁ (nerveProdIso (Fin2Cat.{u} × Fin2Cat.{u}) 𝒞).inv).app (op ⦋0⦌)
                  ((deltaOneIsoNerveFin2Cat.hom ⊗ₘ
                      (((deltaOneIsoNerveFin2Cat.hom ⊗ₘ deltaOneIsoNerveFin2Cat.hom) ≫
                        (nerveProdIso Fin2Cat.{u} Fin2Cat.{u}).inv) ▷ nerve 𝒞)).app (op ⦋0⦌)
                    (stdSimplex.obj₀Equiv.symm t,
                      ((stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j),
                        ComposableArrows.mk₀ A)))))) =
            (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
              (strictBifibrantVertex I
                ((globalLoopSquareFunctor J I hIcof hIw SL).obj
                  (Fin2Cat.ofFin t, ((Fin2Cat.ofFin i, Fin2Cat.ofFin j), A)))
                (hBif (Fin2Cat.ofFin t, ((Fin2Cat.ofFin i, Fin2Cat.ofFin j), A)))) :=
          (congrArg (fun u ↦ (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
            ((strictBifibrantNerveLarge I _ _).app (op ⦋0⦌) u)) hEq).trans
              (congrArg ((injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌))
                (strictBifibrantNerveLarge_vertex I _ _ _))
        change (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
            ((strictBifibrantNerveLarge I _ _).app (op ⦋0⦌) _) ∈ _
        refine hVal.symm ▸ ?_
        fin_cases t
        · exact SL.hTermSh
        · fin_cases i <;> fin_cases j
          · exact ((strictLoopPresheafFunctor J I hIcof hIw SL).obj A).hSh
          · exact hPathSh A
          · exact SL.hTermSh
          · exact A.hSh)
  let rawPt : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ nerve 𝒞 ⟶ (pointedObjects X : SSet.{u + 1}) :=
    Subcomplex.lift (MonoidalClosed.curry raw) (by
      rw [pointedObjects_eq_fullSubcategory]
      refine range_le_fullSubcategory_of_vertices _ _ fun p ↦ ?_
      rw [stronglyFinal_iff_isFinal]
      change IsFinal X ((arrowEndpoint X 0).app (op ⦋0⦌)
        ((MonoidalClosed.curry raw).app (op ⦋0⦌) p))
      have h0 : (arrowEndpoint X 0).app (op ⦋0⦌)
          ((MonoidalClosed.curry raw).app (op ⦋0⦌) p) =
          raw.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, p) := by
        have hcomp := ConcreteCategory.congr_hom
          (NatTrans.congr_app (comp_evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
            (MonoidalClosed.curry raw)) (op ⦋0⦌)) p
        rw [MonoidalClosed.uncurry_curry] at hcomp
        exact hcomp
      rw [h0]
      rcases p with ⟨⟨vi, vj⟩, x⟩
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective vi
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective vj
      let A := x.obj 0
      have hx : x = ComposableArrows.mk₀ A := ComposableArrows.ext₀ rfl
      rw [hx]
      have hVal : raw.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0,
          ((stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j),
            ComposableArrows.mk₀ A)) =
          ⟨(injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
            (strictBifibrantVertex I (terminalSimplicialPresheaf C) SL.hTermBif), SL.hTermSh⟩ := by
        apply Subtype.ext
        have hEq :
            (nerveProdIso Fin2Cat.{u} ((Fin2Cat.{u} × Fin2Cat.{u}) × 𝒞)).inv.app (op ⦋0⦌)
              (((nerve Fin2Cat.{u}) ◁ (nerveProdIso (Fin2Cat.{u} × Fin2Cat.{u}) 𝒞).inv).app (op ⦋0⦌)
                ((deltaOneIsoNerveFin2Cat.hom ⊗ₘ
                    (((deltaOneIsoNerveFin2Cat.hom ⊗ₘ deltaOneIsoNerveFin2Cat.hom) ≫
                      (nerveProdIso Fin2Cat.{u} Fin2Cat.{u}).inv) ▷ nerve 𝒞)).app (op ⦋0⦌)
                  (stdSimplex.obj₀Equiv.symm 0,
                    ((stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j),
                      ComposableArrows.mk₀ A)))) =
              ComposableArrows.mk₀ (Fin2Cat.zero, ((Fin2Cat.ofFin i, Fin2Cat.ofFin j), A)) :=
          ComposableArrows.ext₀ rfl
        exact (congrArg (fun u ↦ (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
          ((strictBifibrantNerveLarge I _ _).app (op ⦋0⦌) u)) hEq).trans
            (congrArg ((injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌))
              (strictBifibrantNerveLarge_vertex I _ _
                (Fin2Cat.zero, ((Fin2Cat.ofFin i, Fin2Cat.ofFin j), A))))
      rw [hVal]
      exact SL.hTermFin)
  let sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom (nerve 𝒞)).obj (pointedObjects X : SSet.{u + 1}) :=
    MonoidalClosed.curry ((β_ _ _).hom ≫ rawPt)
  have hSqPb : IsPullbackSquare sq := by
    refine SliceClassification.isPullbackSquare_functor_of_pointwise fun x ↦ ?_
    have hred (A : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Subcomplex)
        (P : ObjectProperty ((ihom (Δ[1] : SSet.{u + 1})).obj X).HomotopyCategory)
        (hA : A = fullSubcategory _ P)
        (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (A : SSet.{u + 1})) (hs : IsPullbackSquare (s ≫ A.ι)) :
        IsPullbackSquare s := by
      subst hA; exact isLimitDiagram_of_fullSubcategory P _ hs
    refine hred _ _ (pointedObjects_eq_fullSubcategory X) _ ?_
    refine SliceClassification.isPullbackSquare_functor_of_pointwise fun vt ↦ ?_
    obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective vt
    let A := x.obj 0
    have hx : x = ComposableArrows.mk₀ A := ComposableArrows.ext₀ rfl
    rw [hx]
    have hEv : ((sq ≫ evalAtVertex (ComposableArrows.mk₀ A) _) ≫ (pointedObjects X).ι) ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm t) X =
        CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm t))
          (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ A))) ≫ raw := by
      have h1 : sq ≫ evalAtVertex (ComposableArrows.mk₀ A) (pointedObjects X : SSet.{u + 1}) =
          CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ A)) ≫ rawPt := by
        rw [comp_evalAtVertex]
        dsimp only [sq]
        rw [MonoidalClosed.uncurry_curry, ← Category.assoc]
        exact congrArg (· ≫ rawPt) (by
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro p; rfl)
      rw [h1, Category.assoc, Category.assoc, ← Category.assoc rawPt]
      dsimp only [rawPt]
      rw [Subcomplex.lift_ι, comp_evalAtVertex, ← Category.assoc,
        Category.assoc (CartesianMonoidalCategory.lift _ _), MonoidalClosed.uncurry_curry,
        ← Category.assoc]
      exact congrArg (· ≫ raw) (by
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro p; rfl)
    rw [hEv]
    have ht : t = 0 ∨ t = 1 := by fin_cases t <;> simp
    rcases ht with rfl | rfl
    · let vTerm : X _⦋0⦌ :=
        ⟨(injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
          (strictBifibrantVertex I (terminalSimplicialPresheaf C) SL.hTermBif), SL.hTermSh⟩
      have hConst : CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
          (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ A))) ≫ raw =
          SSet.const vTerm := by
        apply SSet.hom_ext; intro n; ext p
        apply Subtype.ext
        let cF : Fin2Cat.{u} × Fin2Cat.{u} ⥤
            Fin2Cat.{u} × ((Fin2Cat.{u} × Fin2Cat.{u}) × 𝒞) :=
          { obj := fun q ↦ (Fin2Cat.zero, (q, A))
            map := fun h ↦ (𝟙 _, (h, 𝟙 A)) }
        have hFac : CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
            (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ A))) ≫
            (raw ≫ (sheavesOnSite (nerveTopology J)).ι) =
            (deltaOneIsoNerveFin2Cat.hom ⊗ₘ deltaOneIsoNerveFin2Cat.hom) ≫
              (nerveProdIso Fin2Cat.{u} Fin2Cat.{u}).inv ≫
              strictBifibrantNerveLarge I (cF ⋙ globalLoopSquareFunctor J I hIcof hIw SL)
                (fun q ↦ hBif (cF.obj q)) ≫
              injectivePresheafComparison C I hIcof hIw := by
          dsimp only [raw, liftToSiteSheafTopos]
          rw [Subcomplex.lift_ι]
          simp only [← Category.assoc]
          have hStep0 : CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
              (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ A))) ≫
              (deltaOneIsoNerveFin2Cat.hom ⊗ₘ
                  (((deltaOneIsoNerveFin2Cat.hom ⊗ₘ deltaOneIsoNerveFin2Cat.hom) ≫
                    (nerveProdIso Fin2Cat.{u} Fin2Cat.{u}).inv) ▷ nerve 𝒞)) ≫
              ((nerve Fin2Cat.{u}) ◁ (nerveProdIso (Fin2Cat.{u} × Fin2Cat.{u}) 𝒞).inv) ≫
              (nerveProdIso Fin2Cat.{u} ((Fin2Cat.{u} × Fin2Cat.{u}) × 𝒞)).inv =
              (deltaOneIsoNerveFin2Cat.hom ⊗ₘ deltaOneIsoNerveFin2Cat.hom) ≫
                (nerveProdIso Fin2Cat.{u} Fin2Cat.{u}).inv ≫ nerveMap cF := by
            apply SSet.hom_ext; intro m
            apply ConcreteCategory.hom_ext; intro ⟨σ₁, σ₂⟩
            exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦
              Prod.ext (Subsingleton.elim _ _)
                (Prod.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) rfl))
          simp only [Category.assoc]
          rw [reassoc_of% hStep0, reassoc_of% (strictBifibrantNerveLarge_restrict I cF
            (globalLoopSquareFunctor J I hIcof hIw SL) hBif)]
        have hConstNerve : strictBifibrantNerveLarge I (cF ⋙ globalLoopSquareFunctor J I hIcof hIw SL)
            (fun q ↦ hBif (cF.obj q)) =
            SSet.const (strictBifibrantVertex I (terminalSimplicialPresheaf C) SL.hTermBif) := by
          let : Category.{u} (ULift.{u + 1} PUnit.{1}) :=
            { Hom := fun _ _ ↦ ULift.{u} PUnit.{1}
              id := fun _ ↦ ULift.up PUnit.unit
              comp := fun _ _ ↦ ULift.up PUnit.unit }
          let K : Fin2Cat.{u} × Fin2Cat.{u} ⥤ ULift.{u + 1} PUnit.{1} :=
            { obj := fun _ ↦ ULift.up PUnit.unit, map := fun _ ↦ ULift.up PUnit.unit }
          let T : ULift.{u + 1} PUnit.{1} ⥤ Cᵒᵖ ⥤ SSet.{u} :=
            { obj := fun _ ↦ terminalSimplicialPresheaf C, map := fun _ ↦ 𝟙 _ }
          have hEqD : cF ⋙ globalLoopSquareFunctor J I hIcof hIw SL = K ⋙ T :=
            CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {_ _} _ ↦ by
              simp [cF, K, T, globalLoopSquareFunctor, globalLoopSquareMap]; rfl)
          have h1 : strictBifibrantNerveLarge I (cF ⋙ globalLoopSquareFunctor J I hIcof hIw SL)
              (fun q ↦ hBif (cF.obj q)) =
              nerveMap K ≫ strictBifibrantNerveLarge I T (fun _ ↦ SL.hTermBif) := by
            rw [strictBifibrantNerveLarge_restrict I K T (fun _ ↦ SL.hTermBif)]
            congr 1
          rw [h1]
          have hT : strictBifibrantNerveLarge I T (fun _ ↦ SL.hTermBif) =
              SSet.const (strictBifibrantVertex I (terminalSimplicialPresheaf C) SL.hTermBif) := by
            have hIso : (Δ[0] : SSet.{u + 1}) ≅ nerve (ULift.{u + 1} PUnit.{1}) :=
              { hom := { app := fun _ ↦ ↾fun _ ↦ { obj := fun _ ↦ ULift.up PUnit.unit, map := fun _ ↦ ULift.up PUnit.unit } }
                inv := { app := fun _ ↦ ↾fun _ ↦ stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0) }
                hom_inv_id := by
                  apply SSet.hom_ext; intro _; ext x
                  exact stdSimplex.objEquiv.injective (by
                    apply SimplexCategory.Hom.ext; ext i
                    exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))
                inv_hom_id := by apply SSet.hom_ext; intro _; ext _; exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl) }
            apply (cancel_epi hIso.hom).1
            rw [SSet.comp_const]
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
            exact strictBifibrantNerveLarge_vertex I T (fun _ ↦ SL.hTermBif) (ULift.up PUnit.unit)
          rw [hT, SSet.comp_const]
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app hFac n) p
        rw [hConstNerve, SSet.const_comp, SSet.comp_const, SSet.comp_const] at h
        exact h
      rw [hConst]
      have hConstId : (SSet.const vTerm : (Δ[1] : SSet.{u + 1}) ⟶ X) =
          SSet.yonedaEquiv.symm (Edge.id vTerm).edge := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op vTerm =
          X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op vTerm
        rfl
      have hs : IsSquareWithSides (SSet.const vTerm : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X)
          (Edge.id vTerm) (Edge.id vTerm) (Edge.id vTerm) (Edge.id vTerm) := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [SSet.comp_const, hConstId]
      have hIsoId : IsIso (HomotopyCategory.homMk (Edge.id vTerm)) := by
        rw [HomotopyCategory.homMk_id]; exact IsIso.id _
      exact hs.isPullbackSquare_of_isIso hIsoId hIsoId
    · have hFac : (CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
          (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ A))) ≫ raw) ≫
          (sheavesOnSite (nerveTopology J)).ι =
          (deltaOneIsoNerveFin2Cat.hom ⊗ₘ deltaOneIsoNerveFin2Cat.hom) ≫
            (nerveProdIso Fin2Cat.{u} Fin2Cat.{u}).inv ≫
            strictBifibrantNerveLarge I (squareFunctorLarge (SL.hLoopPullback A.hF A.z).w)
              (squareFunctorLarge_bifibrant I (SL.hLoopBif A.hF A.z) SL.hTermBif
                (SL.hPathBif A.hF A.z) A.hF (SL.hLoopPullback A.hF A.z).w) ≫
            injectivePresheafComparison C I hIcof hIw := by
        let cF : Fin2Cat.{u} × Fin2Cat.{u} ⥤
            Fin2Cat.{u} × ((Fin2Cat.{u} × Fin2Cat.{u}) × 𝒞) :=
          { obj := fun q ↦ (Fin2Cat.one, (q, A))
            map := fun h ↦ (𝟙 _, (h, 𝟙 A)) }
        have hEqD : cF ⋙ globalLoopSquareFunctor J I hIcof hIw SL =
            squareFunctorLarge (SL.hLoopPullback A.hF A.z).w := by
          refine CategoryTheory.Functor.ext
            (fun ⟨i, j⟩ ↦ by cases i <;> cases j <;> rfl)
            (fun {p q} h ↦ ?_)
          rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
          cases i₁ <;> cases i₂
          all_goals try exact h.1.down.down.elim
          · cases j₁ <;> cases j₂
            all_goals try exact h.2.down.down.elim
            · dsimp only [Functor.comp_map, cF, globalLoopSquareFunctor, globalLoopSquareMap,
                squareFunctorLarge, eqToHom_refl, Category.id_comp, Category.comp_id]
              exact SL.loopMap_id A.F A.z
            · change SL.loopFst A.F A.z ≫ SL.pathMap (𝟙 A.F) (Category.comp_id A.z) =
                𝟙 _ ≫ SL.loopFst A.F A.z ≫ 𝟙 _
              rw [SL.pathMap_id A.F A.z, Category.comp_id, Category.id_comp]
            · change SL.pathMap (𝟙 A.F) (Category.comp_id A.z) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
              rw [SL.pathMap_id A.F A.z, Category.id_comp, Category.comp_id]
          · cases j₁ <;> cases j₂
            all_goals try exact h.2.down.down.elim
            · change SL.loopSnd A.F A.z = 𝟙 _ ≫ SL.loopSnd A.F A.z ≫ 𝟙 _; simp
            · change SL.loopSnd A.F A.z ≫ A.z = 𝟙 _ ≫ (SL.loopSnd A.F A.z ≫ A.z) ≫ 𝟙 _; simp
            · change SL.pathEval0 A.F A.z ≫ 𝟙 A.F = 𝟙 _ ≫ SL.pathEval0 A.F A.z ≫ 𝟙 _; simp
          · cases j₁ <;> cases j₂
            all_goals try exact h.2.down.down.elim
            · change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _; simp
            · change A.z = 𝟙 _ ≫ A.z ≫ 𝟙 _; simp
            · change 𝟙 A.F = 𝟙 _ ≫ 𝟙 A.F ≫ 𝟙 _; simp
        dsimp only [raw, liftToSiteSheafTopos]
        rw [Category.assoc, Subcomplex.lift_ι]
        have hStep : CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
            (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ A))) ≫
            (deltaOneIsoNerveFin2Cat.hom ⊗ₘ
                (((deltaOneIsoNerveFin2Cat.hom ⊗ₘ deltaOneIsoNerveFin2Cat.hom) ≫
                  (nerveProdIso Fin2Cat.{u} Fin2Cat.{u}).inv) ▷ nerve 𝒞)) ≫
            ((nerve Fin2Cat.{u}) ◁ (nerveProdIso (Fin2Cat.{u} × Fin2Cat.{u}) 𝒞).inv) ≫
            (nerveProdIso Fin2Cat.{u} ((Fin2Cat.{u} × Fin2Cat.{u}) × 𝒞)).inv =
            (deltaOneIsoNerveFin2Cat.hom ⊗ₘ deltaOneIsoNerveFin2Cat.hom) ≫
              (nerveProdIso Fin2Cat.{u} Fin2Cat.{u}).inv ≫ nerveMap cF := by
          apply SSet.hom_ext; intro m
          apply ConcreteCategory.hom_ext; intro ⟨σ₁, σ₂⟩
          exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦
            Prod.ext (Subsingleton.elim _ _)
              (Prod.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) rfl))
        rw [reassoc_of% hStep, reassoc_of% (strictBifibrantNerveLarge_restrict I cF
          (globalLoopSquareFunctor J I hIcof hIw SL) hBif)]
        have hN : strictBifibrantNerveLarge I (cF ⋙ globalLoopSquareFunctor J I hIcof hIw SL)
            (fun q ↦ hBif (cF.obj q)) =
            strictBifibrantNerveLarge I (squareFunctorLarge (SL.hLoopPullback A.hF A.z).w)
              (squareFunctorLarge_bifibrant I (SL.hLoopBif A.hF A.z) SL.hTermBif
                (SL.hPathBif A.hF A.z) A.hF (SL.hLoopPullback A.hF A.z).w) := by
          congr 1
        rw [hN]
      have hAmb := SL.hStrictPullbackSquare (SL.hLoopBif A.hF A.z) SL.hTermBif
        (SL.hPathBif A.hF A.z) A.hF (SL.hLoopPullback A.hF A.z) (SL.hPathEval0Fib A.hF A.z)
      rw [← hFac] at hAmb
      have hShEq : sheavesOnSite (nerveTopology J) = siteSheaves (nerveTopology J) :=
        (siteSheaves_eq_sheavesOnSite _).symm
      have hLift (U : (presheaves (nerve C)).Subcomplex)
          (P : ObjectProperty (presheaves (nerve C)).HomotopyCategory)
          (hU : U = fullSubcategory _ P)
          (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (U : SSet.{u + 1})) (hs : IsPullbackSquare (s ≫ U.ι)) :
          IsPullbackSquare s := by
        subst hU; exact isLimitDiagram_of_fullSubcategory P _ hs
      exact hLift _ _ hShEq _ hAmb
  -- Identify the 4 vertices of `sq` cleanly:
  have hSq00 : squareVertex sq 0 0 = functionSpaceVertexEquiv (nerve 𝒞) _ ΩG := by
    apply (functionSpaceVertexEquiv (nerve 𝒞) _).symm.injective
    rw [Equiv.symm_apply_apply]
    apply (cancel_mono (pointedObjects X).ι).1
    apply MonoidalClosed.uncurry_injective
    apply (cancel_mono (sheavesOnSite (nerveTopology J)).ι).1
    let ι₀₀ : Fin2Cat.{u} × 𝒞 ⥤ Fin2Cat.{u} × ((Fin2Cat.{u} × Fin2Cat.{u}) × 𝒞) :=
      { obj := fun p ↦ (p.1, ((Fin2Cat.zero, Fin2Cat.zero), p.2))
        map := fun h ↦ (h.1, ((𝟙 _, 𝟙 _), h.2)) }
    let L₀₀ : Fin2Cat.{u} × 𝒞 ⥤ Fin2Cat.{u} × 𝒞 :=
      { obj := fun p ↦ (p.1, (strictLoopPresheafFunctor J I hIcof hIw SL).obj p.2)
        map := fun h ↦ (h.1, (strictLoopPresheafFunctor J I hIcof hIw SL).map h.2) }
    have hEqF : ι₀₀ ⋙ globalLoopSquareFunctor J I hIcof hIw SL =
        L₀₀ ⋙ pointedSheafPresheafArrowFunctor J I hIcof hIw := by
      refine CategoryTheory.Functor.ext (fun ⟨t, A⟩ ↦ by cases t <;> rfl) (fun {p q} h ↦ ?_)
      rcases p with ⟨t₁, A⟩; rcases q with ⟨t₂, B⟩; rcases h with ⟨ht, f⟩
      cases t₁ <;> cases t₂
      · rfl
      · rfl
      · exact ht.down.down.elim
      · rfl
    have hLhs : MonoidalClosed.uncurry
        ((functionSpaceVertexEquiv (nerve 𝒞) _).symm (squareVertex sq 0 0) ≫ (pointedObjects X).ι) ≫
        (sheavesOnSite (nerveTopology J)).ι =
        (deltaOneIsoNerveFin2Cat.hom ▷ nerve 𝒞) ≫ (nerveProdIso Fin2Cat.{u} 𝒞).inv ≫
          nerveMap ι₀₀ ≫ strictBifibrantNerveLarge I (globalLoopSquareFunctor J I hIcof hIw SL) hBif ≫
          injectivePresheafComparison C I hIcof hIw := by
      dsimp only [sq, rawPt, raw, liftToSiteSheafTopos]
      apply SSet.hom_ext; intro n; ext ⟨σt, σc⟩
      change (injectivePresheafComparison C I hIcof hIw).app n
        ((strictBifibrantNerveLarge I _ _).app n _) =
        (injectivePresheafComparison C I hIcof hIw).app n
        ((strictBifibrantNerveLarge I _ _).app n _)
      exact congrArg (fun x ↦ (injectivePresheafComparison C I hIcof hIw).app n
        ((strictBifibrantNerveLarge I _ _).app n x))
        (ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl))
    have hRhs : MonoidalClosed.uncurry (ΩG ≫ (pointedObjects X).ι) ≫
        (sheavesOnSite (nerveTopology J)).ι =
        (deltaOneIsoNerveFin2Cat.hom ▷ nerve 𝒞) ≫ (nerveProdIso Fin2Cat.{u} 𝒞).inv ≫
          nerveMap L₀₀ ≫ strictBifibrantNerveLarge I (pointedSheafPresheafArrowFunctor J I hIcof hIw)
            (pointedSheafPresheafArrowFunctor_bifibrant J I hIcof hIw SL) ≫
          injectivePresheafComparison C I hIcof hIw := by
      dsimp only [ΩG, G, pointedSheafPresheafToPointed, liftToSiteSheafTopos]
      apply SSet.hom_ext; intro n; ext ⟨σt, σc⟩
      change (injectivePresheafComparison C I hIcof hIw).app n
        ((strictBifibrantNerveLarge I _ _).app n _) =
        (injectivePresheafComparison C I hIcof hIw).app n
        ((strictBifibrantNerveLarge I _ _).app n _)
      exact congrArg (fun x ↦ (injectivePresheafComparison C I hIcof hIw).app n
        ((strictBifibrantNerveLarge I _ _).app n x))
        (ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl))
    rw [hLhs, hRhs, reassoc_of% (strictBifibrantNerveLarge_restrict I ι₀₀
      (globalLoopSquareFunctor J I hIcof hIw SL) hBif),
      reassoc_of% (strictBifibrantNerveLarge_restrict I L₀₀
      (pointedSheafPresheafArrowFunctor J I hIcof hIw)
      (pointedSheafPresheafArrowFunctor_bifibrant J I hIcof hIw SL))]
    congr 2
    have hN : strictBifibrantNerveLarge I (ι₀₀ ⋙ globalLoopSquareFunctor J I hIcof hIw SL)
        (fun a ↦ hBif (ι₀₀.obj a)) =
        strictBifibrantNerveLarge I (L₀₀ ⋙ pointedSheafPresheafArrowFunctor J I hIcof hIw)
          (fun a ↦ pointedSheafPresheafArrowFunctor_bifibrant J I hIcof hIw SL (L₀₀.obj a)) := by
      congr 1
    rw [hN]
  have hSq11 : squareVertex sq 1 1 = functionSpaceVertexEquiv (nerve 𝒞) _ G := by
    apply (functionSpaceVertexEquiv (nerve 𝒞) _).symm.injective
    rw [Equiv.symm_apply_apply]
    apply (cancel_mono (pointedObjects X).ι).1
    apply MonoidalClosed.uncurry_injective
    apply (cancel_mono (sheavesOnSite (nerveTopology J)).ι).1
    let ι₁₁ : Fin2Cat.{u} × 𝒞 ⥤ Fin2Cat.{u} × ((Fin2Cat.{u} × Fin2Cat.{u}) × 𝒞) :=
      { obj := fun p ↦ (p.1, ((Fin2Cat.one, Fin2Cat.one), p.2))
        map := fun h ↦ (h.1, ((𝟙 _, 𝟙 _), h.2)) }
    have hEqF : ι₁₁ ⋙ globalLoopSquareFunctor J I hIcof hIw SL =
        pointedSheafPresheafArrowFunctor J I hIcof hIw := by
      refine CategoryTheory.Functor.ext (fun ⟨t, A⟩ ↦ by cases t <;> rfl) (fun {p q} h ↦ ?_)
      rcases p with ⟨t₁, A⟩; rcases q with ⟨t₂, B⟩; rcases h with ⟨ht, f⟩
      cases t₁ <;> cases t₂
      · rfl
      · rfl
      · exact ht.down.down.elim
      · rfl
    have hLhs : MonoidalClosed.uncurry
        ((functionSpaceVertexEquiv (nerve 𝒞) _).symm (squareVertex sq 1 1) ≫ (pointedObjects X).ι) ≫
        (sheavesOnSite (nerveTopology J)).ι =
        (deltaOneIsoNerveFin2Cat.hom ▷ nerve 𝒞) ≫ (nerveProdIso Fin2Cat.{u} 𝒞).inv ≫
          nerveMap ι₁₁ ≫ strictBifibrantNerveLarge I (globalLoopSquareFunctor J I hIcof hIw SL) hBif ≫
          injectivePresheafComparison C I hIcof hIw := by
      dsimp only [sq, rawPt, raw, liftToSiteSheafTopos]
      apply SSet.hom_ext; intro n; ext ⟨σt, σc⟩
      change (injectivePresheafComparison C I hIcof hIw).app n
        ((strictBifibrantNerveLarge I _ _).app n _) =
        (injectivePresheafComparison C I hIcof hIw).app n
        ((strictBifibrantNerveLarge I _ _).app n _)
      exact congrArg (fun x ↦ (injectivePresheafComparison C I hIcof hIw).app n
        ((strictBifibrantNerveLarge I _ _).app n x))
        (ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl))
    have hRhs : MonoidalClosed.uncurry (G ≫ (pointedObjects X).ι) ≫
        (sheavesOnSite (nerveTopology J)).ι =
        (deltaOneIsoNerveFin2Cat.hom ▷ nerve 𝒞) ≫ (nerveProdIso Fin2Cat.{u} 𝒞).inv ≫
          strictBifibrantNerveLarge I (pointedSheafPresheafArrowFunctor J I hIcof hIw)
            (pointedSheafPresheafArrowFunctor_bifibrant J I hIcof hIw SL) ≫
          injectivePresheafComparison C I hIcof hIw := by
      dsimp only [G, pointedSheafPresheafToPointed, liftToSiteSheafTopos]
      apply SSet.hom_ext; intro n; ext ⟨σt, σc⟩
      rfl
    rw [hLhs, hRhs, reassoc_of% (strictBifibrantNerveLarge_restrict I ι₁₁
      (globalLoopSquareFunctor J I hIcof hIw SL) hBif)]
    congr 2
    have hN : strictBifibrantNerveLarge I (ι₁₁ ⋙ globalLoopSquareFunctor J I hIcof hIw SL)
        (fun a ↦ hBif (ι₁₁.obj a)) =
        strictBifibrantNerveLarge I (pointedSheafPresheafArrowFunctor J I hIcof hIw)
          (pointedSheafPresheafArrowFunctor_bifibrant J I hIcof hIw SL) := by
      congr 1
    rw [hN]
  have hSq10_fin : IsFinal ((ihom (nerve 𝒞)).obj (pointedObjects X : SSet.{u + 1}))
      (squareVertex sq 1 0) := by
    refine SliceClassification.isFinal_functor_of_pointwise fun x ↦ ?_
    rw [isFinal_pointedObjects_iff]
    have hx : x = ComposableArrows.mk₀ (x.obj 0) := ComposableArrows.ext₀ rfl
    rw [hx]
    have hEq : (pointedObjectsTarget X).app (op ⦋0⦌)
        ((evalAtVertex (ComposableArrows.mk₀ (x.obj 0)) _).app (op ⦋0⦌) (squareVertex sq 1 0)) =
        ⟨(injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
          (strictBifibrantVertex I (terminalSimplicialPresheaf C) SL.hTermBif), SL.hTermSh⟩ := by
      apply Subtype.ext
      change (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
        ((strictBifibrantNerveLarge I _ _).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (Fin2Cat.one, ((Fin2Cat.one, Fin2Cat.zero), x.obj 0)))) = _
      rw [strictBifibrantNerveLarge_vertex]; rfl
    rw [hEq]
    exact SL.hTermFin
  have hSq01_fin : IsFinal ((ihom (nerve 𝒞)).obj (pointedObjects X : SSet.{u + 1}))
      (squareVertex sq 0 1) := by
    refine SliceClassification.isFinal_functor_of_pointwise fun x ↦ ?_
    rw [isFinal_pointedObjects_iff]
    have hx : x = ComposableArrows.mk₀ (x.obj 0) := ComposableArrows.ext₀ rfl
    rw [hx]
    let A := x.obj 0
    have hEq : (pointedObjectsTarget X).app (op ⦋0⦌)
        ((evalAtVertex (ComposableArrows.mk₀ A) _).app (op ⦋0⦌) (squareVertex sq 0 1)) =
        ⟨(injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
          (strictBifibrantVertex I (SL.pathSpace A.F A.z) (SL.hPathBif A.hF A.z)), hPathSh A⟩ := by
      apply Subtype.ext
      change (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
        ((strictBifibrantNerveLarge I _ _).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (Fin2Cat.one, ((Fin2Cat.zero, Fin2Cat.one), A)))) = _
      rw [strictBifibrantNerveLarge_vertex]; rfl
    rw [hEq]
    have hConstWeq : diagramWeakEquivalences Cᵒᵖ SSet.{u} (SL.pathConst A.F A.z) := by
      rw [diagramWeakEquivalences_iff]; intro c
      have : WeakEquivalence ((SL.pathToTerm A.F A.z).app c) :=
        (diagramWeakEquivalences_iff _).1 (SL.hPathToTermWeq A.hF A.z) c
      have : WeakEquivalence (𝟙 ((terminalSimplicialPresheaf C).obj c)) :=
        (weakEquivalence_iff _).2 (MorphismProperty.id_mem _ _)
      exact weakEquivalence_of_postcomp_of_fac (f := (SL.pathConst A.F A.z).app c)
        (g := (SL.pathToTerm A.F A.z).app c) (fg := 𝟙 _)
        (NatTrans.congr_app (SL.pathConst_toTerm A.F A.z) c)
    exact SL.hFinalOfWeq SL.hTermBif (SL.hPathBif A.hF A.z) (SL.pathConst A.F A.z)
      hConstWeq SL.hTermSh (hPathSh A) SL.hTermFin
  obtain ⟨o₀, ho₀⟩ := exists_isZeroObject_pointedObjects (C := X) ⟨⟨_, SL.hTermSh⟩, SL.hTermFin⟩
  let o : ((ihom (nerve 𝒞)).obj (pointedObjects X : SSet.{u + 1})) _⦋0⦌ :=
    functionSpaceVertexEquiv (nerve 𝒞) _ (SSet.const o₀)
  have ho_fin : IsFinal ((ihom (nerve 𝒞)).obj (pointedObjects X : SSet.{u + 1})) o :=
    SliceClassification.isFinal_functor_of_pointwise fun x ↦ by
      have hev : (evalAtVertex x _).app (op ⦋0⦌) o = o₀ := by
        dsimp only [o]; rw [evalAtVertex_functionSpaceVertexEquiv]
        have h : (SSet.const o₀).app (op ⦋0⦌) x =
            SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ SSet.const o₀) := by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rw [h, SSet.comp_const, SSet.yonedaEquiv_const]
      rw [hev]; exact ho₀.2
  have ho_init : LeanFormalizations.Quasicategories.IsInitial
      ((ihom (nerve 𝒞)).obj (pointedObjects X : SSet.{u + 1})) o := by
    have key (Y : SSet.{u + 1}) [Y.Quasicategory] (y : Y _⦋0⦌) :
        IsColimitDiagram (SSet.const y : simplicialJoin (⊥_ SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ⟶ Y) ↔
          LeanFormalizations.Quasicategories.IsInitial Y y := by
      refine (isColimitDiagram_iff_isInitial_of_isInitial
        (initialIsInitial : Limits.IsInitial (⊥_ SSet.{u + 1}))
        (SSet.const y : simplicialJoin (⊥_ SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ⟶ Y)).trans ?_
      rw [SSet.comp_const, SSet.yonedaEquiv_const]
    have key' (x : (nerve 𝒞) _⦋0⦌) :
        IsColimitDiagram ((SSet.const o : simplicialJoin (⊥_ SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ⟶
          (ihom (nerve 𝒞)).obj (pointedObjects X : SSet.{u + 1})) ≫ evalAtVertex x _) := by
      rw [SSet.const_comp]
      have hev : (evalAtVertex x _).app (op ⦋0⦌) o = o₀ := by
        dsimp only [o]; rw [evalAtVertex_functionSpaceVertexEquiv]
        have h : (SSet.const o₀).app (op ⦋0⦌) x =
            SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ SSet.const o₀) := by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rw [h, SSet.comp_const, SSet.yonedaEquiv_const]
      rw [hev]; exact (key _ _).2 ho₀.1
    rw [← key]
    exact (isColimitDiagram_functorSimplicialSet_iff _ fun x ↦
      ⟨_, (Category.assoc _ _ _).symm, key' x⟩).2 key'
  have ho : IsZeroObject ((ihom (nerve 𝒞)).obj (pointedObjects X : SSet.{u + 1})) o := ⟨ho_init, ho_fin⟩
  obtain ⟨φ₁, ψ₁, hPb₁⟩ := isPullbackObject_comp_loopObject
    (hL := hX.connectivityAmbient.hasZeroTruncationLimits) G ho
  have hSqObj := hSqPb.isPullbackObject (isSquareWithSides_square sq)
  obtain ⟨t10⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hSq10_fin).isTerminal_homotopyCategory
  obtain ⟨t01⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hSq01_fin).isTerminal_homotopyCategory
  have hIsoFin {x y : ((ihom (nerve 𝒞)).obj (pointedObjects X : SSet.{u + 1})) _⦋0⦌}
      (hx : IsFinal _ x) (hy : IsFinal _ y) (f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
      IsIso f := by
    obtain ⟨tx⟩ := ((SimplicialMap.isHFinal_iff_isFinal x).2 hx).isTerminal_homotopyCategory
    obtain ⟨ty⟩ := ((SimplicialMap.isHFinal_iff_isFinal y).2 hy).isTerminal_homotopyCategory
    rw [ty.hom_ext f (tx.uniqueUpToIso ty).hom]; infer_instance
  have : IsIso (t10.from (HomotopyCategory.mk o)) := hIsoFin ho.2 hSq10_fin (t10.from _)
  have : IsIso (t01.from (HomotopyCategory.mk o)) := hIsoFin ho.2 hSq01_fin (t01.from _)
  have hPb₂' := ((hSqObj.isIso_comp (t10.from (HomotopyCategory.mk o))).symm.isIso_comp
    (t01.from (HomotopyCategory.mk o))).symm
  rw [hSq00] at hPb₂'
  obtain ⟨hInit⟩ := ((SimplicialMap.isHInitial_iff_isInitial o).2 ho.1).isInitial_homotopyCategory
  have hPb₂ : IsPullbackObject φ₁ ψ₁ (functionSpaceVertexEquiv (nerve 𝒞) _ ΩG) := by
    have key : ∀ {z₁ z₂ : ((ihom (nerve 𝒞)).obj (pointedObjects X : SSet.{u + 1})) _⦋0⦌}
        (hz : z₁ = z₂)
        {f₁ g₁ : HomotopyCategory.mk o ⟶ HomotopyCategory.mk z₁}
        {f₂ g₂ : HomotopyCategory.mk o ⟶ HomotopyCategory.mk z₂}
        {p : ((ihom (nerve 𝒞)).obj (pointedObjects X : SSet.{u + 1})) _⦋0⦌},
        IsPullbackObject f₁ g₁ p → IsPullbackObject f₂ g₂ p := by
      rintro _ _ rfl f₁ g₁ f₂ g₂ p hp
      rw [hInit.hom_ext f₂ f₁, hInit.hom_ext g₂ g₁]
      exact hp
    exact key hSq11 hPb₂'
  exact (areHomotopic_iff_nonempty_iso _ _).2 (hPb₂.nonempty_iso hPb₁)

end GlobalLoopComparison

end Sec4DPart2B


section Sec4DPart2C

open HigherToposTheory.CohomologyProductFunctoriality
open HigherToposTheory.HomotopyCategorySheaves
open SSet.HomotopyCategory (homMk)

variable {C : Type u} [SmallCategory C]

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory


private theorem isIso_presheafPiZeroMap_of_weq {F G : Cᵒᵖ ⥤ SSet.{u}} (φ : F ⟶ G)
    (hφ : diagramWeakEquivalences Cᵒᵖ SSet.{u} φ) :
    IsIso (presheafPiZeroMap φ) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro c
  have hweq : simplicialGeometricWeakEquivalences (φ.app c) :=
    (weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff _).1 hφ c)
  have hIso : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map (φ.app c)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hweq
  exact (isIso_iff_bijective _).2
    (bijective_mapπ₀_of_localized_isIso LeanFormalizations.Quasicategories.toKanHomotopyCategory
      (φ.app c) hIso)

/-! ### Large-Category Homotopy-Category Functor (`𝒜 : Type (u + 1)`, `Category.{u} 𝒜`) -/

set_option backward.isDefEq.respectTransparency false

private def nerveEdgeLarge {𝒜 : Type (u + 1)} [Category.{u} 𝒜] {a b : 𝒜} (f : a ⟶ b) :
    (nerve 𝒜).Edge (ComposableArrows.mk₀ a) (ComposableArrows.mk₀ b) :=
  Edge.mk (ComposableArrows.mk₁ f) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)

private def toNerveHomotopyCategoryLarge (𝒜 : Type (u + 1)) [Category.{u} 𝒜] :
    𝒜 ⥤ (nerve 𝒜).HomotopyCategory where
  obj a := HomotopyCategory.mk (ComposableArrows.mk₀ a)
  map f := HomotopyCategory.homMk (nerveEdgeLarge f)
  map_id a :=
    (congrArg HomotopyCategory.homMk (Edge.ext (e := nerveEdgeLarge (𝟙 a))
      (e' := Edge.id (X := nerve 𝒜) (ComposableArrows.mk₀ a)) (nerve.σ₀_mk₀_eq a).symm)).trans
      (HomotopyCategory.homMk_id (X := nerve 𝒜) (ComposableArrows.mk₀ a))
  map_comp {a b c} f g := by
    have hcomp : Edge.CompStruct (nerveEdgeLarge f) (nerveEdgeLarge g)
        (nerveEdgeLarge (f ≫ g)) :=
      Edge.CompStruct.mk (ComposableArrows.mk₂ f g)
        (nerve.δ₂_mk₂_eq f g) (nerve.δ₀_mk₂_eq f g) (nerve.δ₁_mk₂_eq f g)
    exact (HomotopyCategory.homMk_comp_homMk hcomp).symm

private def homotopyCategoryFunctorLarge {𝒜 : Type (u + 1)} [Category.{u} 𝒜]
    {C : SSet.{u + 1}} [C.Quasicategory] (f : nerve 𝒜 ⟶ C) :
    𝒜 ⥤ C.HomotopyCategory :=
  toNerveHomotopyCategoryLarge 𝒜 ⋙ mapHomotopyCategory f

private theorem nonempty_homotopyCategoryFunctorLarge_iso {𝒜 : Type (u + 1)} [Category.{u} 𝒜]
    {C : SSet.{u + 1}} [C.Quasicategory] {f g : nerve 𝒜 ⟶ C} (h : AreHomotopic f g) :
    Nonempty (homotopyCategoryFunctorLarge f ≅ homotopyCategoryFunctorLarge g) :=
  let ⟨e⟩ := h.nonempty_mapHomotopyCategory_iso
  ⟨Functor.isoWhiskerLeft (toNerveHomotopyCategoryLarge 𝒜) e⟩

private def homotopyCategoryFunctorLargeNerveMapIso {𝒜 ℬ : Type (u + 1)}
    [Category.{u} 𝒜] [Category.{u} ℬ] {C : SSet.{u + 1}} [C.Quasicategory]
    (F : 𝒜 ⥤ ℬ) (g : nerve ℬ ⟶ C) :
    homotopyCategoryFunctorLarge (nerveMap F ≫ g) ≅ F ⋙ homotopyCategoryFunctorLarge g := by
  have hobj (a : 𝒜) :
      (homotopyCategoryFunctorLarge (nerveMap F ≫ g)).obj a =
        (F ⋙ homotopyCategoryFunctorLarge g).obj a := by
    dsimp only [homotopyCategoryFunctorLarge, toNerveHomotopyCategoryLarge, Functor.comp_obj]
    exact congrArg (fun v ↦ HomotopyCategory.mk (g.app (op ⦋0⦌) v)) (ComposableArrows.ext₀ rfl)
  refine NatIso.ofComponents (fun a ↦ eqToIso (hobj a)) (fun {a b} h ↦ ?_)
  dsimp only [homotopyCategoryFunctorLarge, toNerveHomotopyCategoryLarge, Functor.comp_map]
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
  have hEdge : ((nerveEdgeLarge h).map (nerveMap F ≫ g)).edge =
      ((nerveEdgeLarge (F.map h)).map g).edge := by
    change g.app (op ⦋1⦌) ((nerveMap F).app (op ⦋1⦌) (ComposableArrows.mk₁ h)) =
      g.app (op ⦋1⦌) (ComposableArrows.mk₁ (F.map h))
    congr 1
    exact ComposableArrows.ext₁ rfl rfl (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
  have hsrc : (nerveMap F ≫ g).app (op ⦋0⦌) (ComposableArrows.mk₀ a) =
      g.app (op ⦋0⦌) (ComposableArrows.mk₀ (F.obj a)) :=
    congrArg (g.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have htgt : (nerveMap F ≫ g).app (op ⦋0⦌) (ComposableArrows.mk₀ b) =
      g.app (op ⦋0⦌) (ComposableArrows.mk₀ (F.obj b)) :=
    congrArg (g.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hAux : ∀ {x₁ x₂ y₁ y₂ : C _⦋0⦌} (e₁ : C.Edge x₁ y₁) (e₂ : C.Edge x₂ y₂)
      (hx : x₁ = x₂) (hy : y₁ = y₂), e₁.edge = e₂.edge →
      HomotopyCategory.homMk e₁ ≫ eqToHom (congrArg HomotopyCategory.mk hy) =
        eqToHom (congrArg HomotopyCategory.mk hx) ≫ HomotopyCategory.homMk e₂ := by
    intro x₁ x₂ y₁ y₂ e₁ e₂ hx hy he
    subst hx; subst hy
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    exact congrArg HomotopyCategory.homMk (Edge.ext he)
  exact hAux _ _ hsrc htgt hEdge


private def pointedPiZeroFunctor (J : GrothendieckTopology C)
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) :
    PointedSheafPresheaf J I hIcof hIw ⥤ (Cᵒᵖ ⥤ Type u) where
  obj X := presheafPiZero X.F
  map f := presheafPiZeroMap f.hom
  map_id X := by ext c x; exact mapπ₀_id_apply x
  map_comp f g := by ext c x; exact mapπ₀_comp_apply (f.hom.app c) (g.hom.app c) x

/-! ### Verified Bridge Inputs (from Sections 3, 4C, 4D Part 1, 4D Part 2A, 4D Part 2B) -/

private structure EMBridge (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) where
  toPointed :
    nerve (PointedSheafPresheaf J I hIcof hIw) ⟶ (pointedObjects (siteSheafTopos J) : SSet.{u + 1})
  strictLoop :
    PointedSheafPresheaf J I hIcof hIw ⥤ PointedSheafPresheaf J I hIcof hIw
  hLoopHomotopic :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    AreHomotopic (nerveMap strictLoop ≫ toPointed)
      (toPointed ≫ loopObject (siteSheafTopos J)
        (isInfinityTopos_siteSheafTopos J).connectivityAmbient.hasZeroTruncationLimits)
  hTargetVertex :
    ∀ X : PointedSheafPresheaf J I hIcof hIw,
      (pointedObjectsTarget (siteSheafTopos J)).app (op ⦋0⦌)
        (toPointed.app (op ⦋0⦌) (ComposableArrows.mk₀ X)) =
      ⟨(injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
        (strictBifibrantVertex I X.F X.hF), X.hSh⟩
  hDiscToPresheaf :
    (discSiteSheafToposEquiv J).functor ⋙ sheafToPresheaf J (Type u) ≅
      mapHomotopyCategory (internalInclusion C (ordinaryTopologyOnHomotopy C J)) ⋙ presheafπ₀ C
  hTargetPiZeroIso :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    homotopyCategoryFunctorLarge (toPointed ≫ pointedObjectsTarget (siteSheafTopos J)) ⋙
        mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι ⋙ presheafπ₀ C ≅
      pointedPiZeroFunctor J I hIcof hIw
  truncatedResolutionChainMap :
    ∀ {A B : Sheaf J AddCommGrpCat.{u}} {RA : InjectiveResolution A} {RB : InjectiveResolution B}
      (_φ : RA.cocomplex ⟶ RB.cocomplex) (n : ℕ),
      truncatedResolutionChain RA n ⟶ truncatedResolutionChain RB n
  truncatedResolutionChainMap_zero :
    ∀ {A B : Sheaf J AddCommGrpCat.{u}} {RA : InjectiveResolution A} {RB : InjectiveResolution B}
      (φ : RA.cocomplex ⟶ RB.cocomplex),
      (truncatedResolutionChainMap φ 0).f 0 = HomologicalComplex.cyclesMap φ 0
  w_path :
    ∀ {A : Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A) (n : ℕ)
      (X : PointedSheafPresheaf J I hIcof hIw)
      (j : doldKanResolutionPresheaf J R (n + 1) ⟶ X.F),
      doldKanPresheafZeroMap _ ≫ j = X.z →
      (doldKanResolutionPresheaf J R n ⟶ (strictLoop.obj X).F)
  w_path_zero :
    ∀ {A : Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A) (n : ℕ)
      (X : PointedSheafPresheaf J I hIcof hIw)
      (j : doldKanResolutionPresheaf J R (n + 1) ⟶ X.F)
      (hz : doldKanPresheafZeroMap _ ≫ j = X.z),
      doldKanPresheafZeroMap _ ≫ w_path R n X j hz = (strictLoop.obj X).z
  w_path_naturality :
    ∀ {A B : Sheaf J AddCommGrpCat.{u}} (RA : InjectiveResolution A) (RB : InjectiveResolution B)
      (φ : RA.cocomplex ⟶ RB.cocomplex) (n : ℕ)
      (XA XB : PointedSheafPresheaf J I hIcof hIw)
      (jA : doldKanResolutionPresheaf J RA (n + 1) ⟶ XA.F)
      (jB : doldKanResolutionPresheaf J RB (n + 1) ⟶ XB.F)
      (hzA : doldKanPresheafZeroMap _ ≫ jA = XA.z)
      (hzB : doldKanPresheafZeroMap _ ≫ jB = XB.z)
      (Fφ : XA ⟶ XB),
      jA ≫ Fφ.hom =
        doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
          (truncatedResolutionChainMap φ (n + 1))) ≫ jB →
      w_path RA n XA jA hzA ≫ (strictLoop.map Fφ).hom =
        doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
          (truncatedResolutionChainMap φ n)) ≫ w_path RB n XB jB hzB
  w_path_weq :
    ∀ {A : Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A) (n : ℕ)
      (X : PointedSheafPresheaf J I hIcof hIw)
      (j : doldKanResolutionPresheaf J R (n + 1) ⟶ X.F)
      (hz : doldKanPresheafZeroMap _ ≫ j = X.z),
      diagramWeakEquivalences Cᵒᵖ SSet.{u} j →
      diagramWeakEquivalences Cᵒᵖ SSet.{u} (w_path R n X j hz)
  doldKanMemSh :
    ∀ {A : Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A) (n : ℕ)
      {Ff : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
      (j : doldKanResolutionPresheaf J R n ⟶ Ff),
      diagramWeakEquivalences Cᵒᵖ SSet.{u} j →
      (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
        (strictBifibrantVertex I Ff hFf) ∈ (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌)
  doldKanEM :
    ∀ {A : Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A) (n : ℕ)
      (X : PointedSheafPresheaf J I hIcof hIw)
      (j : doldKanResolutionPresheaf J R n ⟶ X.F),
      doldKanPresheafZeroMap _ ≫ j = X.z →
      diagramWeakEquivalences Cᵒᵖ SSet.{u} j →
      IsEilenbergMacLaneObject n (toPointed.app (op ⦋0⦌) (ComposableArrows.mk₀ X)).val

/-! ### Step 1: Iterated Strict Loop & Global Naturality on `PointedEMPresheaf n` -/

section IteratedLoopAndEM

private def iteratedStrictLoop (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMBridge J I hIcof hIw) (n : ℕ) :
    PointedSheafPresheaf J I hIcof hIw ⥤ PointedSheafPresheaf J I hIcof hIw :=
  Nat.rec (motive := fun _ ↦ PointedSheafPresheaf J I hIcof hIw ⥤ PointedSheafPresheaf J I hIcof hIw)
    (𝟭 (PointedSheafPresheaf J I hIcof hIw)) (fun _ F ↦ B.strictLoop ⋙ F) n

private theorem areHomotopic_iteratedStrictLoop
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMBridge J I hIcof hIw) (n : ℕ) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    AreHomotopic
      (nerveMap (iteratedStrictLoop J I hIcof hIw B n) ≫ B.toPointed)
      (B.toPointed ≫ iteratedLoopObject (siteSheafTopos J)
        (isInfinityTopos_siteSheafTopos J).connectivityAmbient.hasZeroTruncationLimits n) := by
  let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  induction n with
  | zero =>
    rw [iteratedLoopObject_zero, Category.comp_id]
    have hid : nerveMap (iteratedStrictLoop J I hIcof hIw B 0) = 𝟙 _ := by
      apply SSet.hom_ext; intro n; ext x; rfl
    rw [hid, Category.id_comp]
    exact AreHomotopic.refl _
  | succ n ih =>
    rw [iteratedLoopObject_succ]
    have hcomp : nerveMap (iteratedStrictLoop J I hIcof hIw B (n + 1)) =
        nerveMap B.strictLoop ≫ nerveMap (iteratedStrictLoop J I hIcof hIw B n) := by
      apply SSet.hom_ext; intro m; ext x; rfl
    rw [hcomp, Category.assoc]
    have h1 := ih.comp_left (nerveMap B.strictLoop)
    have h2 := B.hLoopHomotopic.comp_right
      (iteratedLoopObject (siteSheafTopos J)
        (isInfinityTopos_siteSheafTopos J).connectivityAmbient.hasZeroTruncationLimits n)
    rw [Category.assoc] at h2
    exact h1.trans (by simpa only [Category.assoc] using h2)

/-- Full subcategory of `PointedSheafPresheaf` consisting of degree-`n` Eilenberg–MacLane
objects. -/
private structure PointedEMPresheaf
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMBridge J I hIcof hIw) (n : ℕ) where
  toPointed : PointedSheafPresheaf J I hIcof hIw
  hEM : IsEilenbergMacLaneObject n
    (B.toPointed.app (op ⦋0⦌) (ComposableArrows.mk₀ toPointed)).val

private instance
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{u}]
    {I : ModelCategory (Cᵒᵖ ⥤ SSet.{u})}
    {hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u}}
    {hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}}
    {B : EMBridge J I hIcof hIw} {n : ℕ} :
    Category.{u} (PointedEMPresheaf J I hIcof hIw B n) where
  Hom X Y := X.toPointed ⟶ Y.toPointed
  id X := 𝟙 X.toPointed
  comp f g := f ≫ g

private def emPresheafForget
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMBridge J I hIcof hIw) (n : ℕ) :
    PointedEMPresheaf J I hIcof hIw B n ⥤ PointedSheafPresheaf J I hIcof hIw where
  obj X := X.toPointed
  map f := f

private def pointedEMPresheafToEM
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMBridge J I hIcof hIw) (n : ℕ) :
    nerve (PointedEMPresheaf J I hIcof hIw B n) ⟶
      (eilenbergMacLaneObjects (siteSheafTopos J) n : SSet.{u + 1}) :=
  Subcomplex.lift
    (nerveMap (emPresheafForget J I hIcof hIw B n) ≫ B.toPointed ≫
      (pointedObjects (siteSheafTopos J)).ι)
    (by
      have := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
      rw [HigherToposTheory.PointedGroupEMDefinition.eilenbergMacLaneObjects_eq_fullSubcategory]
      refine range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_
      have hx : x = ComposableArrows.mk₀ (x.obj 0) := ComposableArrows.ext₀ rfl
      rw [hx]
      exact (x.obj 0).hEM)

private theorem pointedEMPresheafToEM_le
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMBridge J I hIcof hIw) (n : ℕ) :
    pointedEMPresheafToEM J I hIcof hIw B n ≫
        Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects n) =
      nerveMap (emPresheafForget J I hIcof hIw B n) ≫ B.toPointed := by
  apply (cancel_mono (pointedObjects (siteSheafTopos J)).ι).1
  rw [Category.assoc, Subcomplex.homOfLE_ι, pointedEMPresheafToEM, Subcomplex.lift_ι,
    Category.assoc]

/-- **Global natural loop-to-`π₀` identification on `PointedEMPresheaf n`:**
For EVERY `n : ℕ`, the functor `PointedEMPresheaf n ⥤ (Cᵒᵖ ⥤ Type u)` sending `X` to the
underlying discrete presheaf of `Ω^n_X(X)` is naturally isomorphic to `X ↦ π₀(Ω_strict^n(X).F)`. -/
private def emLoopToPresheafPiZeroNatIso
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMBridge J I hIcof hIw) (n : ℕ) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    homotopyCategoryFunctorLarge
        (pointedEMPresheafToEM J I hIcof hIw B n ≫
          eilenbergMacLaneLoopDiscrete (isInfinityTopos_siteSheafTopos J).connectivityAmbient n) ⋙
        (discSiteSheafToposEquiv J).functor ⋙ sheafToPresheaf J (Type u) ≅
      emPresheafForget J I hIcof hIw B n ⋙ iteratedStrictLoop J I hIcof hIw B n ⋙
        pointedPiZeroFunctor J I hIcof hIw := by
  let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  let hC := (isInfinityTopos_siteSheafTopos J).connectivityAmbient
  have hSimp :
      AreHomotopic
        (pointedEMPresheafToEM J I hIcof hIw B n ≫
          eilenbergMacLaneLoopDiscrete hC n ≫ (truncatedObjects 0 (siteSheafTopos J)).ι)
        (nerveMap (emPresheafForget J I hIcof hIw B n ⋙
            iteratedStrictLoop J I hIcof hIw B n) ≫
          B.toPointed ≫ pointedObjectsTarget (siteSheafTopos J)) := by
    have hcomp : nerveMap (emPresheafForget J I hIcof hIw B n ⋙
        iteratedStrictLoop J I hIcof hIw B n) =
        nerveMap (emPresheafForget J I hIcof hIw B n) ≫
          nerveMap (iteratedStrictLoop J I hIcof hIw B n) := by
      apply SSet.hom_ext; intro m; ext x; rfl
    rw [eilenbergMacLaneLoopDiscrete_ι hC n, ← Category.assoc,
      pointedEMPresheafToEM_le J I hIcof hIw B n, hcomp]
    have h1 := ((areHomotopic_iteratedStrictLoop J I hIcof hIw B n).symm.comp_left
      (nerveMap (emPresheafForget J I hIcof hIw B n))).comp_right
      (pointedObjectsTarget (siteSheafTopos J))
    simpa only [Category.assoc] using h1
  have hHo : Nonempty
      (homotopyCategoryFunctorLarge
          (pointedEMPresheafToEM J I hIcof hIw B n ≫
            eilenbergMacLaneLoopDiscrete hC n ≫ (truncatedObjects 0 (siteSheafTopos J)).ι) ≅
        homotopyCategoryFunctorLarge
          (nerveMap (emPresheafForget J I hIcof hIw B n ⋙
              iteratedStrictLoop J I hIcof hIw B n) ≫
            B.toPointed ≫ pointedObjectsTarget (siteSheafTopos J))) :=
    nonempty_homotopyCategoryFunctorLarge_iso hSimp
  let eHo := Classical.choice hHo
  have hMapComp :
      homotopyCategoryFunctorLarge
          (pointedEMPresheafToEM J I hIcof hIw B n ≫
            eilenbergMacLaneLoopDiscrete hC n ≫ (truncatedObjects 0 (siteSheafTopos J)).ι) ⋙
        mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι =
      homotopyCategoryFunctorLarge
          (pointedEMPresheafToEM J I hIcof hIw B n ≫
            eilenbergMacLaneLoopDiscrete hC n) ⋙
        mapHomotopyCategory (internalInclusion C (ordinaryTopologyOnHomotopy C J)) := by
    have h1 : mapHomotopyCategory
        (pointedEMPresheafToEM J I hIcof hIw B n ≫
          eilenbergMacLaneLoopDiscrete hC n ≫ (truncatedObjects 0 (siteSheafTopos J)).ι) ⋙
        mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι =
      mapHomotopyCategory
        (pointedEMPresheafToEM J I hIcof hIw B n ≫ eilenbergMacLaneLoopDiscrete hC n) ⋙
        mapHomotopyCategory (internalInclusion C (ordinaryTopologyOnHomotopy C J)) := by
      have hc1 := congrArg Cat.Hom.toFunctor
        (hoFunctor.map_comp
          (pointedEMPresheafToEM J I hIcof hIw B n ≫
            eilenbergMacLaneLoopDiscrete hC n ≫ (truncatedObjects 0 (siteSheafTopos J)).ι)
          (sheavesOnSite (nerveTopology J)).ι)
      have hc2 := congrArg Cat.Hom.toFunctor
        (hoFunctor.map_comp
          (pointedEMPresheafToEM J I hIcof hIw B n ≫ eilenbergMacLaneLoopDiscrete hC n)
          (internalInclusion C (ordinaryTopologyOnHomotopy C J)))
      exact hc1.symm.trans (by
        have hEq : (pointedEMPresheafToEM J I hIcof hIw B n ≫
              eilenbergMacLaneLoopDiscrete hC n ≫ (truncatedObjects 0 (siteSheafTopos J)).ι) ≫
              (sheavesOnSite (nerveTopology J)).ι =
            (pointedEMPresheafToEM J I hIcof hIw B n ≫ eilenbergMacLaneLoopDiscrete hC n) ≫
              internalInclusion C (ordinaryTopologyOnHomotopy C J) := by
          simp only [Category.assoc]; rfl
        rw [hEq]; exact hc2)
    simpa only [homotopyCategoryFunctorLarge, Functor.assoc] using
      congrArg (toNerveHomotopyCategoryLarge _ ⋙ ·) h1
  calc
    homotopyCategoryFunctorLarge
        (pointedEMPresheafToEM J I hIcof hIw B n ≫ eilenbergMacLaneLoopDiscrete hC n) ⋙
        (discSiteSheafToposEquiv J).functor ⋙ sheafToPresheaf J (Type u)
      ≅ homotopyCategoryFunctorLarge
          (pointedEMPresheafToEM J I hIcof hIw B n ≫ eilenbergMacLaneLoopDiscrete hC n) ⋙
          mapHomotopyCategory (internalInclusion C (ordinaryTopologyOnHomotopy C J)) ⋙
          presheafπ₀ C :=
        Functor.isoWhiskerLeft _ B.hDiscToPresheaf
    _ ≅ homotopyCategoryFunctorLarge
          (pointedEMPresheafToEM J I hIcof hIw B n ≫
            eilenbergMacLaneLoopDiscrete hC n ≫ (truncatedObjects 0 (siteSheafTopos J)).ι) ⋙
          mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι ⋙ presheafπ₀ C :=
        eqToIso (by simpa only [Functor.assoc] using congrArg (· ⋙ presheafπ₀ C) hMapComp.symm)
    _ ≅ homotopyCategoryFunctorLarge
          (nerveMap (emPresheafForget J I hIcof hIw B n ⋙
              iteratedStrictLoop J I hIcof hIw B n) ≫
            B.toPointed ≫ pointedObjectsTarget (siteSheafTopos J)) ⋙
          mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι ⋙ presheafπ₀ C :=
        Functor.isoWhiskerRight eHo _
    _ ≅ (emPresheafForget J I hIcof hIw B n ⋙ iteratedStrictLoop J I hIcof hIw B n) ⋙
          homotopyCategoryFunctorLarge (B.toPointed ≫ pointedObjectsTarget (siteSheafTopos J)) ⋙
          mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι ⋙ presheafπ₀ C :=
        Functor.isoWhiskerRight
          (homotopyCategoryFunctorLargeNerveMapIso
            (emPresheafForget J I hIcof hIw B n ⋙ iteratedStrictLoop J I hIcof hIw B n) _) _ ≪≫
        Functor.associator _ _ _
    _ ≅ emPresheafForget J I hIcof hIw B n ⋙ iteratedStrictLoop J I hIcof hIw B n ⋙
          pointedPiZeroFunctor J I hIcof hIw :=
        Functor.isoWhiskerLeft _ B.hTargetPiZeroIso ≪≫ Functor.associator _ _ _

/-! ### Step 2: `w_iter` (Strict Iterated Loop Comparison from `D_0(R)` to `Ω_strict^n(X_n)`) -/

private def w_iter
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMBridge J I hIcof hIw) (n : ℕ)
    {A : Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A)
    (X : PointedSheafPresheaf J I hIcof hIw)
    (j : doldKanResolutionPresheaf J R n ⟶ X.F)
    (hz : doldKanPresheafZeroMap _ ≫ j = X.z) :
    doldKanResolutionPresheaf J R 0 ⟶ ((iteratedStrictLoop J I hIcof hIw B n).obj X).F := by
  induction n generalizing X with
  | zero => exact j
  | succ n ih =>
    exact ih (B.strictLoop.obj X) (B.w_path R n X j hz) (B.w_path_zero R n X j hz)

private theorem w_iter_zero
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMBridge J I hIcof hIw) (n : ℕ)
    {A : Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A)
    (X : PointedSheafPresheaf J I hIcof hIw)
    (j : doldKanResolutionPresheaf J R n ⟶ X.F)
    (hz : doldKanPresheafZeroMap _ ≫ j = X.z) :
    doldKanPresheafZeroMap _ ≫ w_iter J I hIcof hIw B n R X j hz =
      ((iteratedStrictLoop J I hIcof hIw B n).obj X).z := by
  induction n generalizing X with
  | zero => exact hz
  | succ n ih =>
    exact ih (B.strictLoop.obj X) (B.w_path R n X j hz) (B.w_path_zero R n X j hz)

private theorem w_iter_naturality
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMBridge J I hIcof hIw) (n : ℕ) {A B_sh : Sheaf J AddCommGrpCat.{u}}
    (RA : InjectiveResolution A) (RB : InjectiveResolution B_sh)
    (φ : RA.cocomplex ⟶ RB.cocomplex)
    (XA XB : PointedSheafPresheaf J I hIcof hIw)
    (jA : doldKanResolutionPresheaf J RA n ⟶ XA.F)
    (jB : doldKanResolutionPresheaf J RB n ⟶ XB.F)
    (hzA : doldKanPresheafZeroMap _ ≫ jA = XA.z)
    (hzB : doldKanPresheafZeroMap _ ≫ jB = XB.z)
    (Fφ : XA ⟶ XB)
    (hSq : jA ≫ Fφ.hom =
      doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
        (B.truncatedResolutionChainMap φ n)) ≫ jB) :
    w_iter J I hIcof hIw B n RA XA jA hzA ≫
        ((iteratedStrictLoop J I hIcof hIw B n).map Fφ).hom =
      doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
        (B.truncatedResolutionChainMap φ 0)) ≫ w_iter J I hIcof hIw B n RB XB jB hzB := by
  induction n generalizing XA XB with
  | zero => exact hSq
  | succ n ih =>
    exact ih (B.strictLoop.obj XA) (B.strictLoop.obj XB)
      (B.w_path RA n XA jA hzA) (B.w_path RB n XB jB hzB)
      (B.w_path_zero RA n XA jA hzA) (B.w_path_zero RB n XB jB hzB)
      (B.strictLoop.map Fφ)
      (B.w_path_naturality RA RB φ n XA XB jA jB hzA hzB Fφ hSq)

private theorem diagramWeakEquivalences_w_iter
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMBridge J I hIcof hIw) (n : ℕ) {A : Sheaf J AddCommGrpCat.{u}}
    (R : InjectiveResolution A) (X : PointedSheafPresheaf J I hIcof hIw)
    (j : doldKanResolutionPresheaf J R n ⟶ X.F)
    (hz : doldKanPresheafZeroMap _ ≫ j = X.z)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j) :
    diagramWeakEquivalences Cᵒᵖ SSet.{u} (w_iter J I hIcof hIw B n R X j hz) := by
  induction n generalizing X with
  | zero => exact hj
  | succ n ih =>
    exact ih (B.strictLoop.obj X)
      (B.w_path R n X j hz) (B.w_path_zero R n X j hz)
      (B.w_path_weq R n X j hz hj)

/-! ### Step 3: `presheafPiZero (D_0(R)) ≅ A.obj ⋙ forget AddCommGrpCat` (Strictly Natural!) -/

variable (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]

/-- For any chain complex `K` in an abelian category with `IsZero (K.X 1)`, the two face maps
`δ₀, δ₁` out of `(Γ.obj K) _⦋1⦌` coincide. -/
private theorem doldKan_δ0_eq_δ1_of_isZero_one {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]
    (K : ChainComplex 𝒜 ℕ) (h1 : IsZero (K.X 1)) :
    (Abelian.DoldKan.Γ.obj K).δ (0 : Fin 2) =
      (Abelian.DoldKan.Γ.obj K).δ (1 : Fin 2) := by
  let S := AlgebraicTopology.DoldKan.Γ₀.splitting K
  refine (S.isColimit (op ⦋1⦌)).hom_ext fun ⟨A⟩ ↦ ?_
  have hlen : A.1.unop.len ≤ 1 := SimplexCategory.len_le_of_epi A.e
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hlen with h0 | h1'
  · have hA : A.1 = op ⦋0⦌ := by
      rcases A with ⟨⟨⟨k⟩⟩, _⟩
      change k = 0 at h0
      subst h0; rfl
    have he0 : 𝟙 ⦋0⦌ ≫ eqToHom (congrArg Opposite.unop hA).symm =
        (SimplexCategory.δ (0 : Fin 2)).op.unop ≫ A.e := by
      rw [Category.id_comp]
      apply SimplexCategory.Hom.ext; ext i
      have hi : (A.e.toOrderHom ((SimplexCategory.δ (0 : Fin 2)).toOrderHom i)).val ≤ 0 := by
        have := (A.e.toOrderHom ((SimplexCategory.δ (0 : Fin 2)).toOrderHom i)).isLt; omega
      have hj : ((eqToHom (congrArg Opposite.unop hA).symm : ⦋0⦌ ⟶ A.1.unop).toOrderHom i).val ≤ 0 := by
        have := ((eqToHom (congrArg Opposite.unop hA).symm : ⦋0⦌ ⟶ A.1.unop).toOrderHom i).isLt; omega
      omega
    have he1 : 𝟙 ⦋0⦌ ≫ eqToHom (congrArg Opposite.unop hA).symm =
        (SimplexCategory.δ (1 : Fin 2)).op.unop ≫ A.e := by
      rw [Category.id_comp]
      apply SimplexCategory.Hom.ext; ext i
      have hi : (A.e.toOrderHom ((SimplexCategory.δ (1 : Fin 2)).toOrderHom i)).val ≤ 0 := by
        have := (A.e.toOrderHom ((SimplexCategory.δ (1 : Fin 2)).toOrderHom i)).isLt; omega
      have hj : ((eqToHom (congrArg Opposite.unop hA).symm : ⦋0⦌ ⟶ A.1.unop).toOrderHom i).val ≤ 0 := by
        have := ((eqToHom (congrArg Opposite.unop hA).symm : ⦋0⦌ ⟶ A.1.unop).toOrderHom i).isLt; omega
      omega
    change (S.cofan (op ⦋1⦌)).inj A ≫ (AlgebraicTopology.DoldKan.Γ₀.obj K).map (SimplexCategory.δ (0 : Fin 2)).op =
      (S.cofan (op ⦋1⦌)).inj A ≫ (AlgebraicTopology.DoldKan.Γ₀.obj K).map (SimplexCategory.δ (1 : Fin 2)).op
    rw [AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand K A (SimplexCategory.δ (0 : Fin 2)).op he0,
      AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand K A (SimplexCategory.δ (1 : Fin 2)).op he1]
  · have hZ : IsZero (S.N A.1.unop.len) := by
      change IsZero (K.X A.1.unop.len)
      rw [h1']; exact h1
    exact hZ.eq_of_src _ _

/-- Canonical isomorphism `A ≅ R.cocomplex.cycles 0` for an injective resolution `R` of `A`. -/
private def injectiveResolutionCyclesZeroIso {A : Sheaf J AddCommGrpCat.{u}}
    (R : InjectiveResolution A) :
    A ≅ R.cocomplex.cycles 0 :=
  IsLimit.conePointUniqueUpToIso R.isLimitKernelFork (R.cocomplex.cyclesIsKernel 0 1 (by simp))

private theorem injectiveResolutionCyclesZeroIso_hom_iCycles {A : Sheaf J AddCommGrpCat.{u}}
    (R : InjectiveResolution A) :
    (injectiveResolutionCyclesZeroIso J R).hom ≫ R.cocomplex.iCycles 0 = R.ι.f 0 :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

private theorem injectiveResolutionCyclesZeroIso_naturality
    {A B_sh : Sheaf J AddCommGrpCat.{u}} (f : A ⟶ B_sh)
    (RA : InjectiveResolution A) (RB : InjectiveResolution B_sh)
    (φ : RA.cocomplex ⟶ RB.cocomplex) (hcomm : RA.ι.f 0 ≫ φ.f 0 = f ≫ RB.ι.f 0) :
    (injectiveResolutionCyclesZeroIso J RA).hom ≫ HomologicalComplex.cyclesMap φ 0 =
      f ≫ (injectiveResolutionCyclesZeroIso J RB).hom := by
  rw [← cancel_mono (RB.cocomplex.iCycles 0), Category.assoc, Category.assoc,
    HomologicalComplex.cyclesMap_i, ← Category.assoc,
    injectiveResolutionCyclesZeroIso_hom_iCycles,
    injectiveResolutionCyclesZeroIso_hom_iCycles]
  exact hcomm

/-- Canonical isomorphism `((Abelian.DoldKan.Γ.obj K).obj (op ⦋0⦌)) ≅ K.X 0` for any chain
complex `K` in an abelian category. -/
private def doldKanObjZeroIso {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]
    (K : ChainComplex 𝒜 ℕ) :
    (Abelian.DoldKan.Γ.obj K).obj (op ⦋0⦌) ≅ K.X 0 := by
  let S := AlgebraicTopology.DoldKan.Γ₀.splitting K
  have hUniq (A : SimplicialObject.Splitting.IndexSet (op ⦋0⦌)) :
      A = SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌) := by
    rcases A with ⟨⟨⟨k⟩⟩, e, he⟩
    have hlen : k = 0 := Nat.eq_zero_of_le_zero (SimplexCategory.len_le_of_epi e)
    subst hlen
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (by
      apply SimplexCategory.Hom.ext; ext i
      exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))))
  let c : Cofan (SimplicialObject.Splitting.summand S.N (op ⦋0⦌)) :=
    Cofan.mk (K.X 0) fun A ↦ eqToHom (by rw [hUniq A]; rfl)
  let e : (S.cofan (op ⦋0⦌)).pt ≅ K.X 0 :=
    { hom := (S.isColimit (op ⦋0⦌)).desc c
      inv := (S.cofan (op ⦋0⦌)).inj (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌))
      hom_inv_id := by
        refine (S.isColimit (op ⦋0⦌)).hom_ext fun ⟨A⟩ ↦ ?_
        have hA := hUniq A
        subst hA
        have hfac : (S.cofan (op ⦋0⦌)).ι.app ⟨SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)⟩ ≫
            (S.isColimit (op ⦋0⦌)).desc c =
            c.ι.app ⟨SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)⟩ :=
          (S.isColimit (op ⦋0⦌)).fac c ⟨SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)⟩
        rw [Category.comp_id, ← Category.assoc, hfac]
        change eqToHom rfl ≫ _ = _
        rw [eqToHom_refl, Category.id_comp]
        rfl
      inv_hom_id :=
        ((S.isColimit (op ⦋0⦌)).fac c ⟨SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)⟩).trans
          (eqToHom_refl (K.X 0) rfl) }
  exact e

/-- **Strictly natural `π₀` identification for `D_0(R)`:**
`A.obj ⋙ forget AddCommGrpCat ≅ presheafPiZero (doldKanResolutionPresheaf J R 0)`,
natural in `(f : A ⟶ B, φ : RA ⟶ RB)` and preserving `0` and `+`. -/
private def doldKanResolutionZeroPiZeroIso {A : Sheaf J AddCommGrpCat.{u}}
    (R : InjectiveResolution A) :
    A.obj ⋙ forget AddCommGrpCat.{u} ≅ presheafPiZero (doldKanResolutionPresheaf J R 0) := by
  let K := ((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
    (truncatedResolutionChain R 0)
  have hX0 : A.obj ≅ K.X 0 :=
    (sheafToPresheaf J AddCommGrpCat.{u}).mapIso (injectiveResolutionCyclesZeroIso J R)
  have hG0 : A.obj ≅ (Abelian.DoldKan.Γ.obj K).obj (op ⦋0⦌) :=
    hX0 ≪≫ (doldKanObjZeroIso K).symm
  have hZ : IsZero (K.X 1) := by
    change IsZero ((0 : Sheaf J AddCommGrpCat.{u}).obj)
    exact (sheafToPresheaf J AddCommGrpCat.{u}).map_isZero (isZero_zero _)
  have hδK := doldKan_δ0_eq_δ1_of_isZero_one K hZ
  have hδ (c : Cᵒᵖ) :
      ((doldKanResolutionPresheaf J R 0).obj c).δ (0 : Fin 2) =
      ((doldKanResolutionPresheaf J R 0).obj c).δ (1 : Fin 2) := by
    ext s
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hδK c) s
  refine NatIso.ofComponents (fun c ↦ Equiv.toIso
    { toFun := fun a ↦ π₀.mk (X := (doldKanResolutionPresheaf J R 0).obj c) ((hG0.hom.app c) a)
      invFun := π₀.lift (X := (doldKanResolutionPresheaf J R 0).obj c)
        (fun v ↦ (hG0.inv.app c) v) (fun v₁ v₂ e ↦ by
          have hEq := ConcreteCategory.congr_hom (hδ c) e.edge
          rw [e.src_eq, e.tgt_eq] at hEq
          exact congrArg (hG0.inv.app c) hEq.symm)
      left_inv := fun a ↦ by
        change (hG0.inv.app c) ((hG0.hom.app c) a) = a
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hG0.hom_inv_id c) a
      right_inv := fun z ↦ by
        obtain ⟨v, rfl⟩ := π₀.mk_surjective z
        change π₀.mk (X := (doldKanResolutionPresheaf J R 0).obj c)
            ((hG0.hom.app c) ((hG0.inv.app c) v)) = π₀.mk v
        congr 1
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hG0.inv_hom_id c) v })
    (fun {c₁ c₂} g ↦ by
      ext a
      change π₀.mk (X := (doldKanResolutionPresheaf J R 0).obj c₂)
          ((hG0.hom.app c₂) (A.obj.map g a)) =
        π₀.mk (X := (doldKanResolutionPresheaf J R 0).obj c₂)
          (((Abelian.DoldKan.Γ.obj K).obj (op ⦋0⦌)).map g ((hG0.hom.app c₁) a))
      congr 1
      exact ConcreteCategory.congr_hom (hG0.hom.naturality g) a)

/-- `doldKanResolutionZeroPiZeroIso` sends `0 ∈ A(c)` to the basepoint component
`π₀.mk (doldKanPresheafZeroMap _)` of `D_0(R)`. -/
private theorem doldKanResolutionZeroPiZeroIso_zero {A : Sheaf J AddCommGrpCat.{u}}
    (R : InjectiveResolution A) (c : Cᵒᵖ) :
    (doldKanResolutionZeroPiZeroIso J R).hom.app c (0 : A.obj.obj c) =
      π₀.mk (X := (doldKanResolutionPresheaf J R 0).obj c)
        (((doldKanPresheafZeroMap _).app c).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  let K := ((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
    (truncatedResolutionChain R 0)
  let hG0 : A.obj ≅ (Abelian.DoldKan.Γ.obj K).obj (op ⦋0⦌) :=
    (sheafToPresheaf J AddCommGrpCat.{u}).mapIso (injectiveResolutionCyclesZeroIso J R) ≪≫
      (doldKanObjZeroIso K).symm
  have h1 : (hG0.hom.app c) (0 : A.obj.obj c) = 0 := map_zero (hG0.hom.app c).hom
  have h2 : (((doldKanPresheafZeroMap K).app c).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :
      ((Abelian.DoldKan.Γ.obj K).obj (op ⦋0⦌)).obj c) =
      (0 : ((Abelian.DoldKan.Γ.obj K).obj (op ⦋0⦌)).obj c) := by
    change ((Abelian.DoldKan.Γ.obj K).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app c
      (0 : ((Abelian.DoldKan.Γ.obj K).obj (op ⦋0⦌)).obj c) = 0
    exact map_zero _
  exact congrArg (π₀.mk (X := (doldKanResolutionPresheaf J R 0).obj c)) (h1.trans h2.symm)

/-- Naturality of `doldKanObjZeroIso` in chain maps `ψ : K ⟶ L`. -/
private theorem doldKanObjZeroIso_inv_naturality {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]
    {K L : ChainComplex 𝒜 ℕ} (ψ : K ⟶ L) :
    ψ.f 0 ≫ (doldKanObjZeroIso L).inv =
      (doldKanObjZeroIso K).inv ≫ (Abelian.DoldKan.Γ.map ψ).app (op ⦋0⦌) := by
  symm
  exact (AlgebraicTopology.DoldKan.Γ₀.splitting K).ι_desc (op ⦋0⦌) _
    (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌))

/-- Naturality of `doldKanResolutionZeroPiZeroIso` in any resolution lift
`(f : A ⟶ B, φ : RA.cocomplex ⟶ RB.cocomplex)` with `RA.ι.f 0 ≫ φ.f 0 = f ≫ RB.ι.f 0`. -/
private theorem doldKanResolutionZeroPiZeroIso_naturality
    {I : ModelCategory (Cᵒᵖ ⥤ SSet.{u})}
    {hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u}}
    {hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}}
    (B : EMBridge J I hIcof hIw)
    {A B_sh : Sheaf J AddCommGrpCat.{u}} (f : A ⟶ B_sh)
    (RA : InjectiveResolution A) (RB : InjectiveResolution B_sh)
    (φ : RA.cocomplex ⟶ RB.cocomplex) (hcomm : RA.ι.f 0 ≫ φ.f 0 = f ≫ RB.ι.f 0) :
    ((Functor.whiskeringRight Cᵒᵖ AddCommGrpCat.{u} (Type u)).obj (forget AddCommGrpCat.{u})).map
        ((sheafToPresheaf J AddCommGrpCat.{u}).map f) ≫
        (doldKanResolutionZeroPiZeroIso J RB).hom =
      (doldKanResolutionZeroPiZeroIso J RA).hom ≫
        presheafPiZeroMap (doldKanPresheafMap
          (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
            (B.truncatedResolutionChainMap φ 0))) := by
  let KA := ((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
    (truncatedResolutionChain RA 0)
  let KB := ((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
    (truncatedResolutionChain RB 0)
  let ψ : KA ⟶ KB := ((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
    (B.truncatedResolutionChainMap φ 0)
  have h0 : (sheafToPresheaf J AddCommGrpCat.{u}).map f ≫
      ((sheafToPresheaf J AddCommGrpCat.{u}).map (injectiveResolutionCyclesZeroIso J RB).hom ≫
        (doldKanObjZeroIso KB).inv) =
      ((sheafToPresheaf J AddCommGrpCat.{u}).map (injectiveResolutionCyclesZeroIso J RA).hom ≫
        (doldKanObjZeroIso KA).inv) ≫ (Abelian.DoldKan.Γ.map ψ).app (op ⦋0⦌) := by
    rw [← Category.assoc, ← Functor.map_comp,
      ← injectiveResolutionCyclesZeroIso_naturality J f RA RB φ hcomm,
      Functor.map_comp, Category.assoc]
    have hψ0 : ψ.f 0 = (sheafToPresheaf J AddCommGrpCat.{u}).map (HomologicalComplex.cyclesMap φ 0) :=
      congrArg (sheafToPresheaf J AddCommGrpCat.{u}).map (B.truncatedResolutionChainMap_zero φ)
    rw [← hψ0, doldKanObjZeroIso_inv_naturality ψ, Category.assoc]
  ext c a
  change π₀.mk (X := (doldKanResolutionPresheaf J RB 0).obj c)
      ((((sheafToPresheaf J AddCommGrpCat.{u}).map (injectiveResolutionCyclesZeroIso J RB).hom ≫
        (doldKanObjZeroIso KB).inv).app c) (f.hom.app c a)) =
    mapπ₀ ((doldKanPresheafMap ψ).app c)
      (π₀.mk (X := (doldKanResolutionPresheaf J RA 0).obj c)
        ((((sheafToPresheaf J AddCommGrpCat.{u}).map (injectiveResolutionCyclesZeroIso J RA).hom ≫
          (doldKanObjZeroIso KA).inv).app c) a))
  rw [mapπ₀_mk]
  congr 1
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h0 c) a

end IteratedLoopAndEM

end Sec4DPart2C


section Sec4DPart2D

open HigherToposTheory.CohomologyProductFunctoriality
open HigherToposTheory.HomotopyCategorySheaves
open SSet.HomotopyCategory (homMk)
open MonObj

variable {C : Type u} [SmallCategory C]

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory


/-- Quasi-inverse to `toNerveHomotopyCategory 𝒜`, so `(toNerveHomotopyCategory 𝒜).asEquivalence`
has `.functor = toNerveHomotopyCategory 𝒜` definitionally. -/
private abbrev fromNerve (𝒜 : Type (u + 1)) [SmallCategory 𝒜] :
    (nerve 𝒜).HomotopyCategory ⥤ 𝒜 :=
  letI := isEquivalence_toNerveHomotopyCategory 𝒜
  (toNerveHomotopyCategory 𝒜).inv

/-- Naturality of `fromNerve` along any functor `U : 𝒜 ⥤ ℬ`. -/
private def fromNerveNaturalityIso {𝒜 ℬ : Type (u + 1)} [SmallCategory 𝒜] [SmallCategory ℬ]
    (U : 𝒜 ⥤ ℬ) :
    fromNerve 𝒜 ⋙ U ≅ mapHomotopyCategory (nerveMap U) ⋙ fromNerve ℬ := by
  letI := isEquivalence_toNerveHomotopyCategory 𝒜
  letI := isEquivalence_toNerveHomotopyCategory ℬ
  let eA := (toNerveHomotopyCategory 𝒜).asEquivalence
  let eB := (toNerveHomotopyCategory ℬ).asEquivalence
  have h1 : toNerveHomotopyCategory 𝒜 ⋙ mapHomotopyCategory (nerveMap U) ≅
      U ⋙ toNerveHomotopyCategory ℬ := by
    have hId : mapHomotopyCategory (𝟙 (nerve ℬ)) = 𝟭 (nerve ℬ).HomotopyCategory :=
      congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)
    calc
      toNerveHomotopyCategory 𝒜 ⋙ mapHomotopyCategory (nerveMap U)
        = homotopyCategoryFunctor (nerveMap U ≫ 𝟙 (nerve ℬ)) := by rw [Category.comp_id]; rfl
      _ ≅ U ⋙ homotopyCategoryFunctor (𝟙 (nerve ℬ)) :=
          homotopyCategoryFunctorNerveMapIso U (𝟙 (nerve ℬ))
      _ = U ⋙ toNerveHomotopyCategory ℬ := by
          rw [homotopyCategoryFunctor, hId]; rfl
  calc
    eA.inverse ⋙ U
      ≅ eA.inverse ⋙ U ⋙ eB.functor ⋙ eB.inverse :=
        Functor.isoWhiskerLeft eA.inverse (Functor.isoWhiskerLeft U eB.unitIso)
    _ ≅ eA.inverse ⋙ (eA.functor ⋙ mapHomotopyCategory (nerveMap U)) ⋙ eB.inverse :=
        Functor.isoWhiskerLeft eA.inverse (Functor.isoWhiskerRight h1.symm eB.inverse)
    _ ≅ (eA.inverse ⋙ eA.functor) ⋙ mapHomotopyCategory (nerveMap U) ⋙ eB.inverse :=
        Iso.refl _
    _ ≅ 𝟭 _ ⋙ mapHomotopyCategory (nerveMap U) ⋙ eB.inverse :=
        Functor.isoWhiskerRight eA.counitIso _
    _ ≅ mapHomotopyCategory (nerveMap U) ⋙ eB.inverse := Iso.refl _

/-- For any quasicategory `T : SSet.{u + 1}`, `mapHomotopyCategory (nerveAdjunction.unit.app T)`
composed with `fromNerve T.HomotopyCategory` is naturally isomorphic to `𝟭 T.HomotopyCategory`. -/
private def mapHoUnitCompFromNerveIso (T : SSet.{u + 1}) [T.Quasicategory] :
    mapHomotopyCategory (nerveAdjunction.unit.app T) ⋙ fromNerve T.HomotopyCategory ≅
      𝟭 T.HomotopyCategory := by
  letI := isEquivalence_toNerveHomotopyCategory T.HomotopyCategory
  let eT := (toNerveHomotopyCategory T.HomotopyCategory).asEquivalence
  have hUnitObj (v : T _⦋0⦌) :
      (nerveAdjunction.unit.app T).app (op ⦋0⦌) v =
        ComposableArrows.mk₀ (HomotopyCategory.mk v) :=
    ComposableArrows.ext₀ (nerveAdjunction_unit_vertex (C := T) v)
  have hSub (a b : (Δ[1] : SSet.{u + 1}).HomotopyCategory) : Subsingleton (a ⟶ b) := by
    refine ⟨fun f g ↦ ?_⟩
    obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
    obtain ⟨e', rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
    congr 1; apply Edge.ext
    refine SSet.stdSimplex.ext _ _ fun j ↦ ?_
    match j with
    | 0 => exact congrArg (fun v : (Δ[1] : SSet.{u + 1}) _⦋0⦌ ↦ v 0) (e.src_eq.trans e'.src_eq.symm)
    | 1 => exact congrArg (fun v : (Δ[1] : SSet.{u + 1}) _⦋0⦌ ↦ v 0) (e.tgt_eq.trans e'.tgt_eq.symm)
  have hUnit : mapHomotopyCategory (nerveAdjunction.unit.app T) ≅
      toNerveHomotopyCategory T.HomotopyCategory := by
    have hobj (x : T.HomotopyCategory) :
        (mapHomotopyCategory (nerveAdjunction.unit.app T)).obj x =
          (toNerveHomotopyCategory T.HomotopyCategory).obj x := by
      obtain ⟨v, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
      change HomotopyCategory.mk ((nerveAdjunction.unit.app T).app (op ⦋0⦌) v) =
        HomotopyCategory.mk (ComposableArrows.mk₀ (HomotopyCategory.mk v))
      exact congrArg HomotopyCategory.mk (hUnitObj v)
    refine NatIso.ofComponents (fun x ↦ eqToIso (hobj x)) (fun {x y} f ↦ ?_)
    obtain ⟨vx, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    obtain ⟨vy, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    have : ((𝟭 SSet.{u + 1}).obj T).Quasicategory := ‹T.Quasicategory›
    obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
      (X := T) f
    change (mapHomotopyCategory (nerveAdjunction.unit.app T)).map (homMk e) ≫ eqToHom (hobj _) =
      eqToHom (hobj _) ≫ homMk (CohomologyProductFunctoriality.nerveEdge (homMk e))
    rw [mapHomotopyCategory_map_homMk]
    have hEdge : (e.map (nerveAdjunction.unit.app T)).edge =
        (CohomologyProductFunctoriality.nerveEdge (homMk e)).edge := by
      change (nerveAdjunction.unit.app T).app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ (homMk e)
      have hnat := ConcreteCategory.congr_hom
        (NatTrans.congr_app (nerveAdjunction.unit.naturality (SSet.yonedaEquiv.symm e.edge))
          (op ⦋1⦌)) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))
      change (nerveAdjunction.unit.app T).app (op ⦋1⦌)
          ((SSet.yonedaEquiv.symm e.edge).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))) =
        (nerveMap (mapHomotopyCategory (SSet.yonedaEquiv.symm e.edge))).app (op ⦋1⦌)
          ((nerveAdjunction.unit.app (Δ[1] : SSet.{u + 1})).app (op ⦋1⦌)
            (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))) at hnat
      rw [SSet.yonedaEquiv_symm_app_id] at hnat
      have hObj' (S : SSet.{u + 1}) {d : ℕ} (s : S _⦋d⦌) (i : Fin (d + 1)) :
          ((nerveAdjunction.unit.app S).app (op ⦋d⦌) s).obj i =
            HomotopyCategory.mk (S.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op s) := by
        have h := congrArg nerveEquiv
          ((nerveAdjunction.unit.app S).naturality_apply (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op s)
        exact h.symm.trans (nerveAdjunction_unit_vertex _)
      have hΔ : (nerveAdjunction.unit.app (Δ[1] : SSet.{u + 1})).app (op ⦋1⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) =
          ComposableArrows.mk₁ (homMk (Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))))) := by
        have := hSub
        refine ComposableArrows.ext₁ ?_ ?_ (Subsingleton.elim _ _)
        · exact (hObj' (Δ[1]) _ 0).trans (by rw [← SimplexCategory.δ_one_eq_const]; rfl)
        · exact (hObj' (Δ[1]) _ 1).trans (by rw [← SimplexCategory.δ_zero_eq_const]; rfl)
      rw [hΔ] at hnat
      refine hnat.trans ?_
      refine ComposableArrows.ext₁ ?_ ?_ ?_
      · exact congrArg HomotopyCategory.mk e.src_eq
      · exact congrArg HomotopyCategory.mk e.tgt_eq
      · change (mapHomotopyCategory (SSet.yonedaEquiv.symm e.edge)).map
            (homMk (Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))))) =
          eqToHom (congrArg HomotopyCategory.mk e.src_eq) ≫ homMk e ≫
            eqToHom (congrArg HomotopyCategory.mk e.tgt_eq).symm
        rw [mapHomotopyCategory_map_homMk]
        have hAux : ∀ {x₁ x₂ y₁ y₂ : T _⦋0⦌} (e₁ : T.Edge x₁ y₁) (e₂ : T.Edge x₂ y₂)
            (hx : x₁ = x₂) (hy : y₁ = y₂), e₁.edge = e₂.edge →
            homMk e₁ = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e₂ ≫
              eqToHom (congrArg HomotopyCategory.mk hy).symm := by
          intro x₁ x₂ y₁ y₂ e₁ e₂ hx hy he
          subst hx; subst hy
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          exact congrArg homMk (Edge.ext he)
        exact hAux _ e e.src_eq e.tgt_eq (SSet.yonedaEquiv_symm_app_id e.edge)
    have hAux : ∀ {x₁ x₂ y₁ y₂ : (nerve T.HomotopyCategory) _⦋0⦌}
        (e₁ : (nerve T.HomotopyCategory).Edge x₁ y₁) (e₂ : (nerve T.HomotopyCategory).Edge x₂ y₂)
        (hx : x₁ = x₂) (hy : y₁ = y₂), e₁.edge = e₂.edge →
        homMk e₁ ≫ eqToHom (congrArg HomotopyCategory.mk hy) =
          eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e₂ := by
      intro x₁ x₂ y₁ y₂ e₁ e₂ hx hy he
      subst hx; subst hy
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact congrArg homMk (Edge.ext he)
    exact hAux _ _ (hUnitObj vx) (hUnitObj vy) hEdge
  exact Functor.isoWhiskerRight hUnit eT.inverse ≪≫ eT.unitIso.symm

/-- Given `𝒜 : Type (u + 1)` small, `ℬ : Type (u + 1)` with `Category.{u} ℬ`, a quasicategory
`E : SSet.{u + 1}`, `f : nerve ℬ ⟶ E`, `π : E ⟶ nerve 𝒜`, and `K : nerve 𝒜 ⟶ E` with
`AreHomotopic (π ≫ K) (𝟙 E)`, the composite
`homotopyCategoryFunctorLarge (f ≫ π) ⋙ fromNerve 𝒜 ⋙ homotopyCategoryFunctor K`
is naturally isomorphic to `homotopyCategoryFunctorLarge f`. -/
private def fromNerveCompInverseIso {𝒜 ℬ : Type (u + 1)} [SmallCategory 𝒜] [Category.{u} ℬ]
    {E : SSet.{u + 1}} [E.Quasicategory]
    (f : nerve ℬ ⟶ E) (π : E ⟶ nerve 𝒜) (K : nerve 𝒜 ⟶ E)
    (hπK : AreHomotopic (π ≫ K) (𝟙 E)) :
    homotopyCategoryFunctorLarge (f ≫ π) ⋙
        fromNerve 𝒜 ⋙ homotopyCategoryFunctor K ≅
      homotopyCategoryFunctorLarge f := by
  letI := isEquivalence_toNerveHomotopyCategory 𝒜
  let eA := (toNerveHomotopyCategory 𝒜).asEquivalence
  have h1 : homotopyCategoryFunctorLarge (f ≫ π) ⋙ eA.inverse ⋙ homotopyCategoryFunctor K ≅
      homotopyCategoryFunctorLarge ((f ≫ π) ≫ K) := by
    have hComp : mapHomotopyCategory ((f ≫ π) ≫ K) =
        mapHomotopyCategory (f ≫ π) ⋙ mapHomotopyCategory K :=
      congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
    calc
      homotopyCategoryFunctorLarge (f ≫ π) ⋙ eA.inverse ⋙ homotopyCategoryFunctor K
        = toNerveHomotopyCategoryLarge ℬ ⋙ mapHomotopyCategory (f ≫ π) ⋙
            (eA.inverse ⋙ eA.functor) ⋙ mapHomotopyCategory K := rfl
      _ ≅ toNerveHomotopyCategoryLarge ℬ ⋙ mapHomotopyCategory (f ≫ π) ⋙
            𝟭 _ ⋙ mapHomotopyCategory K :=
          Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
            (Functor.isoWhiskerRight eA.counitIso _))
      _ = homotopyCategoryFunctorLarge ((f ≫ π) ≫ K) := by
          rw [homotopyCategoryFunctorLarge, hComp]; rfl
  have h2 : AreHomotopic ((f ≫ π) ≫ K) f := by
    rw [Category.assoc]
    simpa only [Category.comp_id] using hπK.comp_left f
  exact h1 ≪≫ Classical.choice (nonempty_homotopyCategoryFunctorLarge_iso h2)


private structure EMStep4Bridge (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) where
  commGrpEquiv :
    CommGrp (discreteObjectsCategory (siteSheafTopos J)) ≌ Sheaf J AddCommGrpCat.{u}
  commGrpForgetIso :
    CommGrp.forget (discreteObjectsCategory (siteSheafTopos J)) ⋙
        (discSiteSheafToposEquiv J).functor ⋙ sheafToPresheaf J (Type u) ≅
      commGrpEquiv.functor ⋙ sheafToPresheaf J AddCommGrpCat.{u} ⋙
        (Functor.whiskeringRight Cᵒᵖ AddCommGrpCat.{u} (Type u)).obj (forget AddCommGrpCat.{u})
  commGrpForgetZero :
    ∀ (A : CommGrp (discreteObjectsCategory (siteSheafTopos J))) (c : Cᵒᵖ)
      (t : ((discSiteSheafToposEquiv J).functor.obj (𝟙_ (discreteObjectsCategory (siteSheafTopos J)))).obj.obj c),
      (commGrpForgetIso.hom.app A).app c
        (((discSiteSheafToposEquiv J).functor.map η[A.X]).hom.app c t) =
      (0 : (commGrpEquiv.functor.obj A).obj.obj c)
  toPointed :
    nerve (PointedSheafPresheaf J I hIcof hIw) ⟶ (pointedObjects (siteSheafTopos J) : SSet.{u + 1})
  hTargetVertex :
    ∀ X : PointedSheafPresheaf J I hIcof hIw,
      (pointedObjectsTarget (siteSheafTopos J)).app (op ⦋0⦌)
        (toPointed.app (op ⦋0⦌) (ComposableArrows.mk₀ X)) =
      ⟨(injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
        (strictBifibrantVertex I X.F X.hF), X.hSh⟩
  iteratedStrictLoop :
    ℕ → PointedSheafPresheaf J I hIcof hIw ⥤ PointedSheafPresheaf J I hIcof hIw
  PointedEMPresheaf : ℕ → Type (u + 1)
  instCatEM : ∀ n, Category.{u} (PointedEMPresheaf n)
  emPresheafForget : ∀ n, @Functor (PointedEMPresheaf n) (instCatEM n)
    (PointedSheafPresheaf J I hIcof hIw) inferInstance
  mkEM : ∀ {n : ℕ} (X : PointedSheafPresheaf J I hIcof hIw),
    IsEilenbergMacLaneObject n (toPointed.app (op ⦋0⦌) (ComposableArrows.mk₀ X)).val →
    PointedEMPresheaf n
  emPresheafForget_mkEM : ∀ {n : ℕ} (X : PointedSheafPresheaf J I hIcof hIw)
    (h : IsEilenbergMacLaneObject n (toPointed.app (op ⦋0⦌) (ComposableArrows.mk₀ X)).val),
    (emPresheafForget n).obj (mkEM X h) = X
  emHomMk : ∀ {n : ℕ} {X Y : PointedEMPresheaf n},
    ((emPresheafForget n).obj X ⟶ (emPresheafForget n).obj Y) →
    @Quiver.Hom (PointedEMPresheaf n) (instCatEM n).toQuiver X Y
  emPresheafForget_map_emHomMk : ∀ {n : ℕ} {X Y : PointedEMPresheaf n}
    (f : (emPresheafForget n).obj X ⟶ (emPresheafForget n).obj Y),
    (emPresheafForget n).map (emHomMk f) = f
  pointedEMPresheafToEM : ∀ n,
    @nerve (PointedEMPresheaf n) (instCatEM n) ⟶
      (eilenbergMacLaneObjects (siteSheafTopos J) n : SSet.{u + 1})
  pointedEMPresheafToEM_obj : ∀ {n : ℕ} (X : PointedEMPresheaf n),
    ((pointedEMPresheafToEM n).app (op ⦋0⦌) (@ComposableArrows.mk₀ (PointedEMPresheaf n) (instCatEM n) X)).val =
      (toPointed.app (op ⦋0⦌) (ComposableArrows.mk₀ ((emPresheafForget n).obj X))).val
  emLoopToPresheafPiZeroNatIso : ∀ n,
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    letI := instCatEM n
    homotopyCategoryFunctorLarge
        (pointedEMPresheafToEM n ≫
          eilenbergMacLaneLoopDiscrete (isInfinityTopos_siteSheafTopos J).connectivityAmbient n) ⋙
        (discSiteSheafToposEquiv J).functor ⋙ sheafToPresheaf J (Type u) ≅
      emPresheafForget n ⋙ iteratedStrictLoop n ⋙ pointedPiZeroFunctor J I hIcof hIw
  truncatedResolutionChainMap :
    ∀ {A B : Sheaf J AddCommGrpCat.{u}} {RA : InjectiveResolution A} {RB : InjectiveResolution B}
      (_φ : RA.cocomplex ⟶ RB.cocomplex) (n : ℕ),
      truncatedResolutionChain RA n ⟶ truncatedResolutionChain RB n
  w_iter :
    ∀ (n : ℕ) {A : Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A)
      (X : PointedSheafPresheaf J I hIcof hIw)
      (j : doldKanResolutionPresheaf J R n ⟶ X.F),
      doldKanPresheafZeroMap _ ≫ j = X.z →
      (doldKanResolutionPresheaf J R 0 ⟶ ((iteratedStrictLoop n).obj X).F)
  w_iter_naturality :
    ∀ (n : ℕ) {A B_sh : Sheaf J AddCommGrpCat.{u}}
      (RA : InjectiveResolution A) (RB : InjectiveResolution B_sh)
      (φ : RA.cocomplex ⟶ RB.cocomplex)
      (XA XB : PointedSheafPresheaf J I hIcof hIw)
      (jA : doldKanResolutionPresheaf J RA n ⟶ XA.F)
      (jB : doldKanResolutionPresheaf J RB n ⟶ XB.F)
      (hzA : doldKanPresheafZeroMap _ ≫ jA = XA.z)
      (hzB : doldKanPresheafZeroMap _ ≫ jB = XB.z)
      (Fφ : XA ⟶ XB),
      jA ≫ Fφ.hom =
        doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
          (truncatedResolutionChainMap φ n)) ≫ jB →
      w_iter n RA XA jA hzA ≫ ((iteratedStrictLoop n).map Fφ).hom =
        doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
          (truncatedResolutionChainMap φ 0)) ≫ w_iter n RB XB jB hzB
  diagramWeakEquivalences_w_iter :
    ∀ (n : ℕ) {A : Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A)
      (X : PointedSheafPresheaf J I hIcof hIw)
      (j : doldKanResolutionPresheaf J R n ⟶ X.F)
      (hz : doldKanPresheafZeroMap _ ≫ j = X.z),
      diagramWeakEquivalences Cᵒᵖ SSet.{u} j →
      diagramWeakEquivalences Cᵒᵖ SSet.{u} (w_iter n R X j hz)
  doldKanResolutionZeroPiZeroIso :
    ∀ {A : Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A),
      A.obj ⋙ forget AddCommGrpCat.{u} ≅ presheafPiZero (doldKanResolutionPresheaf J R 0)
  doldKanResolutionZeroPiZeroIso_zero :
    ∀ {A : Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A) (c : Cᵒᵖ),
      (doldKanResolutionZeroPiZeroIso R).hom.app c (0 : A.obj.obj c) =
        π₀.mk (X := (doldKanResolutionPresheaf J R 0).obj c)
          (((doldKanPresheafZeroMap _).app c).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  doldKanResolutionZeroPiZeroIso_naturality :
    ∀ {A B_sh : Sheaf J AddCommGrpCat.{u}} (f : A ⟶ B_sh)
      (RA : InjectiveResolution A) (RB : InjectiveResolution B_sh)
      (φ : RA.cocomplex ⟶ RB.cocomplex),
      RA.ι.f 0 ≫ φ.f 0 = f ≫ RB.ι.f 0 →
      ((Functor.whiskeringRight Cᵒᵖ AddCommGrpCat.{u} (Type u)).obj (forget AddCommGrpCat.{u})).map
          ((sheafToPresheaf J AddCommGrpCat.{u}).map f) ≫
          (doldKanResolutionZeroPiZeroIso RB).hom =
        (doldKanResolutionZeroPiZeroIso RA).hom ≫
          presheafPiZeroMap (doldKanPresheafMap
            (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
              (truncatedResolutionChainMap φ 0)))
  termPointed : PointedSheafPresheaf J I hIcof hIw
  termPointed_F : termPointed.F = terminalSimplicialPresheaf C
  termPointed_EM0 :
    IsEilenbergMacLaneObject 0 (toPointed.app (op ⦋0⦌) (ComposableArrows.mk₀ termPointed)).val
  doldKanMemSh :
    ∀ {A : Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A) (n : ℕ)
      {Ff : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
      (j : doldKanResolutionPresheaf J R n ⟶ Ff),
      diagramWeakEquivalences Cᵒᵖ SSet.{u} j →
      (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
        (strictBifibrantVertex I Ff hFf) ∈ (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌)
  doldKanEM :
    ∀ {A : Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A) (n : ℕ)
      (X : PointedSheafPresheaf J I hIcof hIw)
      (j : doldKanResolutionPresheaf J R n ⟶ X.F),
      doldKanPresheafZeroMap _ ≫ j = X.z →
      diagramWeakEquivalences Cᵒᵖ SSet.{u} j →
      IsEilenbergMacLaneObject n (toPointed.app (op ⦋0⦌) (ComposableArrows.mk₀ X)).val
  iteratedStrictLoop_zero : iteratedStrictLoop 0 = 𝟭 _
  w_iter_zero_deg :
    ∀ {A : Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A)
      (X : PointedSheafPresheaf J I hIcof hIw)
      (j : doldKanResolutionPresheaf J R 0 ⟶ X.F)
      (hz : doldKanPresheafZeroMap _ ≫ j = X.z),
      w_iter 0 R X j hz =
        j ≫ eqToHom (congrArg (fun F : PointedSheafPresheaf J I hIcof hIw ⥤ _ ↦ (F.obj X).F)
          iteratedStrictLoop_zero.symm)

private local instance {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    {I : ModelCategory (Cᵒᵖ ⥤ SSet.{u})}
    {hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u}}
    {hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}}
    {B : EMStep4Bridge J I hIcof hIw} {n : ℕ} :
    Category.{u} (B.PointedEMPresheaf n) := B.instCatEM n

/-! ### Step 4: Functorial `EM_n` Loop Extractors & Underlying `Disc(X)` Isomorphism -/

section Steps4To6

variable {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{u}]
  {I : ModelCategory (Cᵒᵖ ⥤ SSet.{u})}
  {hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u}}
  {hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}}

/-- Generic helper: if `π : EM_n(X) ⟶ nerve 𝒜`, `U : 𝒜 ⥤ Disc(X)`, and
`AreHomotopic (π ≫ nerveMap U) (eilenbergMacLaneLoopDiscrete hC n ≫ unit)`, then
`homotopyCategoryFunctorLarge (f ≫ π) ⋙ fromNerve 𝒜 ⋙ U` is naturally isomorphic to
`homotopyCategoryFunctorLarge (f ≫ eilenbergMacLaneLoopDiscrete hC n)`. -/
private def emForgetCompIso {𝒜 ℬ : Type (u + 1)} [SmallCategory 𝒜] [Category.{u} ℬ]
    (n : ℕ) (f : nerve ℬ ⟶ (eilenbergMacLaneObjects (siteSheafTopos J) n : SSet.{u + 1}))
    (π : (eilenbergMacLaneObjects (siteSheafTopos J) n : SSet.{u + 1}) ⟶ nerve 𝒜)
    (U : 𝒜 ⥤ discreteObjectsCategory (siteSheafTopos J))
    (hU : letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
      AreHomotopic (π ≫ nerveMap U)
        (eilenbergMacLaneLoopDiscrete (isInfinityTopos_siteSheafTopos J).connectivityAmbient n ≫
          truncatedObjectsZeroToNerve (siteSheafTopos J))) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    homotopyCategoryFunctorLarge (f ≫ π) ⋙ fromNerve 𝒜 ⋙ U ≅
      homotopyCategoryFunctorLarge
        (f ≫ eilenbergMacLaneLoopDiscrete (isInfinityTopos_siteSheafTopos J).connectivityAmbient n) := by
  let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  let : (truncatedObjects 0 (siteSheafTopos J) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : ((hoFunctor ⋙ nerveFunctor).obj (truncatedObjects 0 (siteSheafTopos J) : SSet.{u + 1})).Quasicategory :=
    (inferInstance : (nerve (discreteObjectsCategory (siteSheafTopos J))).Quasicategory)
  let hC := (isInfinityTopos_siteSheafTopos J).connectivityAmbient
  have h1 : mapHomotopyCategory (f ≫ π) ⋙ mapHomotopyCategory (nerveMap U) =
      mapHomotopyCategory ((f ≫ π) ≫ nerveMap U) :=
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm
  have h2 : AreHomotopic ((f ≫ π) ≫ nerveMap U)
      ((f ≫ eilenbergMacLaneLoopDiscrete hC n) ≫
        truncatedObjectsZeroToNerve (siteSheafTopos J)) := by
    simpa only [Category.assoc] using hU.comp_left f
  have h3 : mapHomotopyCategory ((f ≫ eilenbergMacLaneLoopDiscrete hC n) ≫
      truncatedObjectsZeroToNerve (siteSheafTopos J)) =
      mapHomotopyCategory (f ≫ eilenbergMacLaneLoopDiscrete hC n) ⋙
        mapHomotopyCategory (truncatedObjectsZeroToNerve (siteSheafTopos J)) :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  let eHo := Classical.choice (nonempty_homotopyCategoryFunctorLarge_iso h2)
  calc
    homotopyCategoryFunctorLarge (f ≫ π) ⋙ fromNerve 𝒜 ⋙ U
      ≅ homotopyCategoryFunctorLarge (f ≫ π) ⋙
          mapHomotopyCategory (nerveMap U) ⋙
          fromNerve (discreteObjectsCategory (siteSheafTopos J)) :=
        Functor.isoWhiskerLeft _ (fromNerveNaturalityIso U)
    _ = homotopyCategoryFunctorLarge ((f ≫ π) ≫ nerveMap U) ⋙
          fromNerve (discreteObjectsCategory (siteSheafTopos J)) := by
        dsimp only [homotopyCategoryFunctorLarge]
        rw [← h1]; rfl
    _ ≅ homotopyCategoryFunctorLarge
          ((f ≫ eilenbergMacLaneLoopDiscrete hC n) ≫
            truncatedObjectsZeroToNerve (siteSheafTopos J)) ⋙
          fromNerve (discreteObjectsCategory (siteSheafTopos J)) :=
        Functor.isoWhiskerRight eHo _
    _ = homotopyCategoryFunctorLarge (f ≫ eilenbergMacLaneLoopDiscrete hC n) ⋙
          mapHomotopyCategory (truncatedObjectsZeroToNerve (siteSheafTopos J)) ⋙
          fromNerve (discreteObjectsCategory (siteSheafTopos J)) := by
        dsimp only [homotopyCategoryFunctorLarge]
        rw [h3]; rfl
    _ ≅ homotopyCategoryFunctorLarge (f ≫ eilenbergMacLaneLoopDiscrete hC n) ⋙ 𝟭 _ :=
        Functor.isoWhiskerLeft _ (mapHoUnitCompFromNerveIso (truncatedObjects 0 (siteSheafTopos J)))
    _ = homotopyCategoryFunctorLarge (f ≫ eilenbergMacLaneLoopDiscrete hC n) := rfl

/-- Degree `0` extractor `PointedEMPresheaf 0 ⥤ PointedObjectCategory (Disc X)`. -/
private def emPresheafToPointed
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (B : EMStep4Bridge J I hIcof hIw) :
    letI := B.instCatEM 0
    B.PointedEMPresheaf 0 ⥤ PointedObjectCategory (discreteObjectsCategory (siteSheafTopos J)) :=
  letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  letI := B.instCatEM 0
  homotopyCategoryFunctorLarge
      (B.pointedEMPresheafToEM 0 ≫
        eilenbergMacLaneZeroToNerve (isInfinityTopos_siteSheafTopos J).connectivityAmbient) ⋙
    fromNerve (PointedObjectCategory (discreteObjectsCategory (siteSheafTopos J)))

/-- Degree `1` extractor `PointedEMPresheaf 1 ⥤ Grp (Disc X)`. -/
private def emPresheafToGrp
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (B : EMStep4Bridge J I hIcof hIw) :
    letI := B.instCatEM 1
    B.PointedEMPresheaf 1 ⥤ Grp (discreteObjectsCategory (siteSheafTopos J)) :=
  letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  letI := B.instCatEM 1
  homotopyCategoryFunctorLarge
      (B.pointedEMPresheafToEM 1 ≫
        eilenbergMacLaneOneToGrp (isInfinityTopos_siteSheafTopos J).connectivityAmbient) ⋙
    fromNerve (Grp (discreteObjectsCategory (siteSheafTopos J)))

/-- Degrees `m + 2` extractor `PointedEMPresheaf (m + 2) ⥤ CommGrp (Disc X)`. -/
private def emPresheafToCommGrp
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (B : EMStep4Bridge J I hIcof hIw) (m : ℕ) :
    letI := B.instCatEM (m + 2)
    B.PointedEMPresheaf (m + 2) ⥤ CommGrp (discreteObjectsCategory (siteSheafTopos J)) :=
  letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  letI := B.instCatEM (m + 2)
  homotopyCategoryFunctorLarge
      (B.pointedEMPresheafToEM (m + 2) ≫
        eilenbergMacLaneToCommGrp (isInfinityTopos_siteSheafTopos J).connectivityAmbient
          (SiteSheafUniversalProperty.giraud (isInfinityTopos_siteSheafTopos J)).2.2.2 m) ⋙
    fromNerve (CommGrp (discreteObjectsCategory (siteSheafTopos J)))

private def emPresheafToPointedForgetIso
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (B : EMStep4Bridge J I hIcof hIw) :
    letI := B.instCatEM 0
    emPresheafToPointed B ⋙ PointedObjectCategory.forget _ ⋙
        (discSiteSheafToposEquiv J).functor ⋙ sheafToPresheaf J (Type u) ≅
      B.emPresheafForget 0 ⋙ B.iteratedStrictLoop 0 ⋙ pointedPiZeroFunctor J I hIcof hIw := by
  let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  letI := B.instCatEM 0
  let hC := (isInfinityTopos_siteSheafTopos J).connectivityAmbient
  have hU : AreHomotopic
      (eilenbergMacLaneZeroToNerve hC ≫
        nerveMap (PointedObjectCategory.forget (discreteObjectsCategory (siteSheafTopos J))))
      (eilenbergMacLaneLoopDiscrete hC 0 ≫ truncatedObjectsZeroToNerve (siteSheafTopos J)) := by
    have hcomp0 := eilenbergMacLaneLoopDiscrete_comp hC 0
    have hu0 : eilenbergMacLaneLoopUnderlying hC 0 = eilenbergMacLaneZeroUnderlying hC :=
      Category.id_comp _
    rw [(eilenbergMacLaneZeroToNerve_forget hC).trans (hu0.symm.trans hcomp0.symm)]
    exact AreHomotopic.refl _
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (emForgetCompIso 0 (B.pointedEMPresheafToEM 0) (eilenbergMacLaneZeroToNerve hC)
        (PointedObjectCategory.forget _) hU) _ ≪≫
    B.emLoopToPresheafPiZeroNatIso 0

private def emPresheafToGrpForgetIso
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (B : EMStep4Bridge J I hIcof hIw) :
    letI := B.instCatEM 1
    emPresheafToGrp B ⋙ Grp.forget _ ⋙
        (discSiteSheafToposEquiv J).functor ⋙ sheafToPresheaf J (Type u) ≅
      B.emPresheafForget 1 ⋙ B.iteratedStrictLoop 1 ⋙ pointedPiZeroFunctor J I hIcof hIw := by
  let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  letI := B.instCatEM 1
  let hC := (isInfinityTopos_siteSheafTopos J).connectivityAmbient
  have hU : AreHomotopic
      (eilenbergMacLaneOneToGrp hC ≫
        nerveMap (Grp.forget (discreteObjectsCategory (siteSheafTopos J))))
      (eilenbergMacLaneLoopDiscrete hC 1 ≫ truncatedObjectsZeroToNerve (siteSheafTopos J)) := by
    rw [eilenbergMacLaneLoopDiscrete_comp hC 1]
    exact areHomotopic_eilenbergMacLaneOneToGrp_forget hC
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (emForgetCompIso 1 (B.pointedEMPresheafToEM 1) (eilenbergMacLaneOneToGrp hC)
        (Grp.forget _) hU) _ ≪≫
    B.emLoopToPresheafPiZeroNatIso 1

private def emPresheafToCommGrpForgetIso
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (B : EMStep4Bridge J I hIcof hIw) (m : ℕ) :
    letI := B.instCatEM (m + 2)
    emPresheafToCommGrp B m ⋙ CommGrp.forget _ ⋙
        (discSiteSheafToposEquiv J).functor ⋙ sheafToPresheaf J (Type u) ≅
      B.emPresheafForget (m + 2) ⋙ B.iteratedStrictLoop (m + 2) ⋙
        pointedPiZeroFunctor J I hIcof hIw := by
  let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  letI := B.instCatEM (m + 2)
  let hC := (isInfinityTopos_siteSheafTopos J).connectivityAmbient
  have hU : AreHomotopic
      (eilenbergMacLaneToCommGrp hC
        (SiteSheafUniversalProperty.giraud (isInfinityTopos_siteSheafTopos J)).2.2.2 m ≫
        nerveMap (CommGrp.forget (discreteObjectsCategory (siteSheafTopos J))))
      (eilenbergMacLaneLoopDiscrete hC (m + 2) ≫ truncatedObjectsZeroToNerve (siteSheafTopos J)) := by
    rw [eilenbergMacLaneLoopDiscrete_comp hC (m + 2)]
    have hEq : nerveMap (CommGrp.forget (discreteObjectsCategory (siteSheafTopos J))) =
        nerveMap (CommGrp.forget₂Grp (discreteObjectsCategory (siteSheafTopos J))) ≫
          nerveGrpForget (discreteObjectsCategory (siteSheafTopos J)) := by
      apply SSet.hom_ext; intro k; ext x; rfl
    rw [hEq]
    exact areHomotopic_eilenbergMacLaneToCommGrp_forget hC
      (SiteSheafUniversalProperty.giraud (isInfinityTopos_siteSheafTopos J)).2.2.2 m
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (emForgetCompIso (m + 2) (B.pointedEMPresheafToEM (m + 2))
        (eilenbergMacLaneToCommGrp hC
          (SiteSheafUniversalProperty.giraud (isInfinityTopos_siteSheafTopos J)).2.2.2 m)
        (CommGrp.forget _) hU) _ ≪≫
    B.emLoopToPresheafPiZeroNatIso (m + 2)

/-- Full faithfulness of `Disc(Shv(N(C))) ⥤ (Cᵒᵖ ⥤ Type u)`. -/
private def discToPresheafFullyFaithful :
    ((discSiteSheafToposEquiv J).functor ⋙ sheafToPresheaf J (Type u)).FullyFaithful :=
  (discSiteSheafToposEquiv J).fullyFaithfulFunctor.comp (fullyFaithfulSheafToPresheaf J (Type u))

/-- Generic underlying `Disc(X)` isomorphism from `U.obj (G.obj X)` to `A_disc.X`, given any
extractor `G` with `G ⋙ U ⋙ discToPresheaf ≅ forget ⋙ Ω_strict^n ⋙ π₀`. -/
private def doldKanUnderlyingDiscIso
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (B : EMStep4Bridge J I hIcof hIw) (n : ℕ)
    {𝒜 : Type (u + 1)} [Category.{u + 1} 𝒜]
    (G : letI := B.instCatEM n; B.PointedEMPresheaf n ⥤ 𝒜)
    (U : 𝒜 ⥤ discreteObjectsCategory (siteSheafTopos J))
    (eF : letI := B.instCatEM n
      G ⋙ U ⋙ (discSiteSheafToposEquiv J).functor ⋙ sheafToPresheaf J (Type u) ≅
        B.emPresheafForget n ⋙ B.iteratedStrictLoop n ⋙ pointedPiZeroFunctor J I hIcof hIw)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J)))
    (R : InjectiveResolution (B.commGrpEquiv.functor.obj A_disc))
    (X : B.PointedEMPresheaf n)
    (j : doldKanResolutionPresheaf J R n ⟶ ((B.emPresheafForget n).obj X).F)
    (hz : doldKanPresheafZeroMap _ ≫ j = ((B.emPresheafForget n).obj X).z)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j) :
    U.obj (G.obj X) ≅ A_disc.X := by
  letI := B.instCatEM n
  haveI : IsIso (presheafPiZeroMap (B.w_iter n R ((B.emPresheafForget n).obj X) j hz)) :=
    isIso_presheafPiZeroMap_of_weq _ (B.diagramWeakEquivalences_w_iter n R _ j hz hj)
  exact (discToPresheafFullyFaithful (J := J)).preimageIso
    (eF.app X ≪≫
      (asIso (presheafPiZeroMap (B.w_iter n R ((B.emPresheafForget n).obj X) j hz))).symm ≪≫
      (B.doldKanResolutionZeroPiZeroIso R).symm ≪≫
      (B.commGrpForgetIso.app A_disc).symm)

private theorem doldKanUnderlyingDiscIso_naturality
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (B : EMStep4Bridge J I hIcof hIw) (n : ℕ)
    {𝒜 : Type (u + 1)} [Category.{u + 1} 𝒜]
    (G : letI := B.instCatEM n; B.PointedEMPresheaf n ⥤ 𝒜)
    (U : 𝒜 ⥤ discreteObjectsCategory (siteSheafTopos J))
    (eF : letI := B.instCatEM n
      G ⋙ U ⋙ (discSiteSheafToposEquiv J).functor ⋙ sheafToPresheaf J (Type u) ≅
        B.emPresheafForget n ⋙ B.iteratedStrictLoop n ⋙ pointedPiZeroFunctor J I hIcof hIw)
    {A_disc B_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))}
    (f : A_disc ⟶ B_disc)
    (RA : InjectiveResolution (B.commGrpEquiv.functor.obj A_disc))
    (RB : InjectiveResolution (B.commGrpEquiv.functor.obj B_disc))
    (φ : RA.cocomplex ⟶ RB.cocomplex)
    (hcomm : RA.ι.f 0 ≫ φ.f 0 = B.commGrpEquiv.functor.map f ≫ RB.ι.f 0)
    (XA XB : B.PointedEMPresheaf n)
    (jA : doldKanResolutionPresheaf J RA n ⟶ ((B.emPresheafForget n).obj XA).F)
    (jB : doldKanResolutionPresheaf J RB n ⟶ ((B.emPresheafForget n).obj XB).F)
    (hzA : doldKanPresheafZeroMap _ ≫ jA = ((B.emPresheafForget n).obj XA).z)
    (hzB : doldKanPresheafZeroMap _ ≫ jB = ((B.emPresheafForget n).obj XB).z)
    (hjA : diagramWeakEquivalences Cᵒᵖ SSet.{u} jA)
    (hjB : diagramWeakEquivalences Cᵒᵖ SSet.{u} jB)
    (Fφ : letI := B.instCatEM n; XA ⟶ XB)
    (hSq : jA ≫ ((B.emPresheafForget n).map Fφ).hom =
      doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
        (B.truncatedResolutionChainMap φ n)) ≫ jB) :
    U.map (G.map Fφ) ≫ (doldKanUnderlyingDiscIso B n G U eF B_disc RB XB jB hzB hjB).hom =
      (doldKanUnderlyingDiscIso B n G U eF A_disc RA XA jA hzA hjA).hom ≫ f.hom.hom.hom := by
  let := B.instCatEM n
  have : IsIso (presheafPiZeroMap (B.w_iter n RA _ jA hzA)) :=
    isIso_presheafPiZeroMap_of_weq _ (B.diagramWeakEquivalences_w_iter n RA _ jA hzA hjA)
  have : IsIso (presheafPiZeroMap (B.w_iter n RB _ jB hzB)) :=
    isIso_presheafPiZeroMap_of_weq _ (B.diagramWeakEquivalences_w_iter n RB _ jB hzB hjB)
  apply (discToPresheafFullyFaithful (J := J)).map_injective
  simp only [Functor.map_comp, doldKanUnderlyingDiscIso, Functor.FullyFaithful.preimageIso,
    Functor.FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have h1 : ((discSiteSheafToposEquiv J).functor ⋙ sheafToPresheaf J (Type u)).map
      (U.map (G.map Fφ)) ≫ eF.hom.app XB =
      eF.hom.app XA ≫ presheafPiZeroMap (((B.iteratedStrictLoop n).map
        ((B.emPresheafForget n).map Fφ)).hom) :=
    eF.hom.naturality Fφ
  have h2 : presheafPiZeroMap (((B.iteratedStrictLoop n).map ((B.emPresheafForget n).map Fφ)).hom) ≫
      (asIso (presheafPiZeroMap (B.w_iter n RB _ jB hzB))).inv =
      (asIso (presheafPiZeroMap (B.w_iter n RA _ jA hzA))).inv ≫
        presheafPiZeroMap (doldKanPresheafMap
          (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
            (B.truncatedResolutionChainMap φ 0))) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    have hw := B.w_iter_naturality n RA RB φ _ _ jA jB hzA hzB ((B.emPresheafForget n).map Fφ) hSq
    ext c x
    change mapπ₀ (((B.iteratedStrictLoop n).map ((B.emPresheafForget n).map Fφ)).hom.app c)
        (mapπ₀ ((B.w_iter n RA _ jA hzA).app c) x) =
      mapπ₀ ((B.w_iter n RB _ jB hzB).app c)
        (mapπ₀ ((doldKanPresheafMap _).app c) x)
    rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply]
    exact congrArg (fun k ↦ mapπ₀ k x) (NatTrans.congr_app hw c)
  have h3 : presheafPiZeroMap (doldKanPresheafMap
        (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
          (B.truncatedResolutionChainMap φ 0))) ≫
      (B.doldKanResolutionZeroPiZeroIso RB).inv =
      (B.doldKanResolutionZeroPiZeroIso RA).inv ≫
        ((Functor.whiskeringRight Cᵒᵖ AddCommGrpCat.{u} (Type u)).obj (forget AddCommGrpCat.{u})).map
          ((sheafToPresheaf J AddCommGrpCat.{u}).map (B.commGrpEquiv.functor.map f)) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (B.doldKanResolutionZeroPiZeroIso_naturality (B.commGrpEquiv.functor.map f) RA RB φ hcomm).symm
  have h4 : ((Functor.whiskeringRight Cᵒᵖ AddCommGrpCat.{u} (Type u)).obj (forget AddCommGrpCat.{u})).map
        ((sheafToPresheaf J AddCommGrpCat.{u}).map (B.commGrpEquiv.functor.map f)) ≫
      (B.commGrpForgetIso.app B_disc).inv =
      (B.commGrpForgetIso.app A_disc).inv ≫
        ((discSiteSheafToposEquiv J).functor ⋙ sheafToPresheaf J (Type u)).map f.hom.hom.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (B.commGrpForgetIso.hom.naturality f).symm
  change ((discSiteSheafToposEquiv J).functor ⋙ sheafToPresheaf J (Type u)).map (U.map (G.map Fφ)) ≫
      eF.hom.app XB ≫ (asIso (presheafPiZeroMap (B.w_iter n RB _ jB hzB))).inv ≫
      (B.doldKanResolutionZeroPiZeroIso RB).inv ≫ (B.commGrpForgetIso.app B_disc).inv = _
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (presheafPiZeroMap _), h2,
    Category.assoc, ← Category.assoc (presheafPiZeroMap _), h3,
    Category.assoc, h4]
  rfl

/-! ### Step 5A: Degree `0` (`emPresheafToPointed.obj X ≅ commGrpToPointed.obj A_disc`) -/

private theorem arrow_inv_comm {𝒟 : Type*} [Category* 𝒟] {X Y : Arrow 𝒟}
    (eL : X.left ≅ Y.left) (eR : X.right ≅ Y.right) (h : X.hom ≫ eR.hom = eL.hom ≫ Y.hom) :
    eL.inv ≫ X.hom = Y.hom ≫ eR.inv := by
  rw [← cancel_mono eR.hom, Category.assoc, Category.assoc, eR.inv_hom_id, Category.comp_id, h,
    ← Category.assoc, eL.inv_hom_id, Category.id_comp]

private theorem doldKanZeroPointedIso_hw0
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (B : EMStep4Bridge J I hIcof hIw)
    (X : B.PointedEMPresheaf 0)
    (K₀ : Cᵒᵖ ⥤ SSet.{u}) (z₀ : terminalSimplicialPresheaf C ⟶ K₀)
    (j : K₀ ⟶ ((B.emPresheafForget 0).obj X).F)
    (hz : z₀ ≫ j = ((B.emPresheafForget 0).obj X).z)
    (wMap : K₀ ⟶ ((B.iteratedStrictLoop 0).obj ((B.emPresheafForget 0).obj X)).F)
    (hwEq : wMap = j ≫ eqToHom (congrArg (fun F : PointedSheafPresheaf J I hIcof hIw ⥤ _ ↦
      (F.obj ((B.emPresheafForget 0).obj X)).F) B.iteratedStrictLoop_zero.symm))
    (zRaw : B.termPointed ⟶ (B.emPresheafForget 0).obj X)
    (hzRaw : zRaw.hom = eqToHom B.termPointed_F ≫ ((B.emPresheafForget 0).obj X).z)
    (zEM : letI := B.instCatEM 0; B.mkEM B.termPointed B.termPointed_EM0 ⟶ X)
    (hzEM : (B.emPresheafForget 0).map zEM = eqToHom (B.emPresheafForget_mkEM _ _) ≫ zRaw)
    (c : Cᵒᵖ)
    (w0 : π₀ (((B.iteratedStrictLoop 0).obj ((B.emPresheafForget 0).obj
      (B.mkEM B.termPointed B.termPointed_EM0))).F.obj c)) :
    mapπ₀ (((B.iteratedStrictLoop 0).map ((B.emPresheafForget 0).map zEM)).hom.app c) w0 =
      mapπ₀ (wMap.app c) (π₀.mk ((z₀.app c).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
  obtain ⟨v, hv⟩ := π₀.mk_surjective w0
  rw [← hv, mapπ₀_mk, mapπ₀_mk]
  congr 1
  rw [hwEq]
  have hEqZ : ∀ (g : (B.emPresheafForget 0).obj (B.mkEM B.termPointed B.termPointed_EM0) ⟶
      (B.emPresheafForget 0).obj X),
      g = eqToHom (B.emPresheafForget_mkEM _ _) ≫ zRaw →
      ((((B.iteratedStrictLoop 0).map g).hom.app c).app (op ⦋0⦌) v) =
        (((j ≫ eqToHom (congrArg (fun F : PointedSheafPresheaf J I hIcof hIw ⥤ _ ↦
          (F.obj ((B.emPresheafForget 0).obj X)).F) B.iteratedStrictLoop_zero.symm)).app c).app (op ⦋0⦌)
          ((z₀.app c).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
    intro g hg
    subst hg
    have hStep (F₀ : PointedSheafPresheaf J I hIcof hIw ⥤ PointedSheafPresheaf J I hIcof hIw)
        (hF₀ : F₀ = 𝟭 _)
        (v' : ((F₀.obj ((B.emPresheafForget 0).obj (B.mkEM B.termPointed B.termPointed_EM0))).F.obj c) _⦋0⦌) :
        (((F₀.map (eqToHom (B.emPresheafForget_mkEM _ _) ≫ zRaw)).hom.app c).app (op ⦋0⦌) v') =
          (((j ≫ eqToHom (congrArg (fun F : PointedSheafPresheaf J I hIcof hIw ⥤ _ ↦
            (F.obj ((B.emPresheafForget 0).obj X)).F) hF₀.symm)).app c).app (op ⦋0⦌)
            ((z₀.app c).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
      subst hF₀
      simp only [Functor.id_map, eqToHom_refl, Category.comp_id]
      have hT (Y : PointedSheafPresheaf J I hIcof hIw) (hY : Y = B.termPointed)
          (v'' : (Y.F.obj c) _⦋0⦌) :
          (((eqToHom hY ≫ zRaw).hom.app c).app (op ⦋0⦌) v'') =
            ((((B.emPresheafForget 0).obj X).z.app c).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0)) := by
        subst hY
        simp only [eqToHom_refl, Category.id_comp, hzRaw]
        have hv'' : ((eqToHom B.termPointed_F).app c).app (op ⦋0⦌) v'' =
            stdSimplex.obj₀Equiv.symm 0 :=
          stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
        change (((B.emPresheafForget 0).obj X).z.app c).app (op ⦋0⦌)
            (((eqToHom B.termPointed_F).app c).app (op ⦋0⦌) v'') = _
        rw [hv'']
      exact (hT _ (B.emPresheafForget_mkEM _ _) v').trans
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (NatTrans.congr_app hz c) (op ⦋0⦌))
          (stdSimplex.obj₀Equiv.symm 0)).symm
    exact hStep (B.iteratedStrictLoop 0) B.iteratedStrictLoop_zero v
  exact hEqZ _ hzEM

private theorem doldKanZeroPointedIso_base_core
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (B : EMStep4Bridge J I hIcof hIw)
    (F_pt : letI := B.instCatEM 0
      B.PointedEMPresheaf 0 ⥤ PointedObjectCategory (discreteObjectsCategory (siteSheafTopos J)))
    (D_to_P : discreteObjectsCategory (siteSheafTopos J) ⥤ Cᵒᵖ ⥤ Type u)
    (hFF : D_to_P.FullyFaithful)
    (eF_pt : letI := B.instCatEM 0
      F_pt ⋙ PointedObjectCategory.forget _ ⋙ D_to_P ≅
        B.emPresheafForget 0 ⋙ B.iteratedStrictLoop 0 ⋙ pointedPiZeroFunctor J I hIcof hIw)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J)))
    (eComm : D_to_P.obj A_disc.X ≅ (B.commGrpEquiv.functor.obj A_disc).obj ⋙ forget AddCommGrpCat.{u})
    (hZero : ∀ (c : Cᵒᵖ) (x : (D_to_P.obj (𝟙_ (discreteObjectsCategory (siteSheafTopos J)))).obj c),
      (eComm.hom.app c) ((D_to_P.map η[A_disc.X]).app c x) =
        (0 : (B.commGrpEquiv.functor.obj A_disc).obj.obj c))
    (X : B.PointedEMPresheaf 0)
    (K₀ : Cᵒᵖ ⥤ SSet.{u}) (z₀ : terminalSimplicialPresheaf C ⟶ K₀)
    (e₀ : (B.commGrpEquiv.functor.obj A_disc).obj ⋙ forget AddCommGrpCat.{u} ≅ presheafPiZero K₀)
    (he₀ : ∀ c, e₀.hom.app c (0 : (B.commGrpEquiv.functor.obj A_disc).obj.obj c) =
      π₀.mk ((z₀.app c).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (j : K₀ ⟶ ((B.emPresheafForget 0).obj X).F)
    (hz : z₀ ≫ j = ((B.emPresheafForget 0).obj X).z)
    (w₀ : K₀ ⟶ ((B.iteratedStrictLoop 0).obj ((B.emPresheafForget 0).obj X)).F)
    (hw₀ : w₀ = j ≫ eqToHom (congrArg (fun F : PointedSheafPresheaf J I hIcof hIw ⥤ _ ↦
      (F.obj ((B.emPresheafForget 0).obj X)).F) B.iteratedStrictLoop_zero.symm))
    [IsIso (presheafPiZeroMap w₀)]
    (e_under : (F_pt.obj X).obj.right ≅ A_disc.X)
    (hMapE : D_to_P.map e_under.hom =
      eF_pt.hom.app X ≫ (asIso (presheafPiZeroMap w₀)).inv ≫ e₀.inv ≫ eComm.inv) :
    let P_X := F_pt.obj X
    let P_A := commGrpToPointed.obj A_disc
    let eL : P_X.obj.left ≅ P_A.obj.left :=
      (Classical.choice P_X.property).uniqueUpToIso isTerminalTensorUnit
    P_X.obj.hom ≫ e_under.hom = eL.hom ≫ P_A.obj.hom := by
  let := B.instCatEM 0
  let P_X := F_pt.obj X
  let P_A := commGrpToPointed.obj A_disc
  let hTermX : IsTerminal P_X.obj.left := Classical.choice P_X.property
  let hTermA : IsTerminal P_A.obj.left := isTerminalTensorUnit
  let eL : P_X.obj.left ≅ P_A.obj.left := hTermX.uniqueUpToIso hTermA
  let T_EM : B.PointedEMPresheaf 0 := B.mkEM B.termPointed B.termPointed_EM0
  let zRaw : B.termPointed ⟶ (B.emPresheafForget 0).obj X :=
    ⟨eqToHom B.termPointed_F ≫ ((B.emPresheafForget 0).obj X).z, by
      ext c n t
      have ht : ((B.termPointed.z ≫ eqToHom B.termPointed_F).app c).app n t = t := by
        have : (B.termPointed.z ≫ eqToHom B.termPointed_F).app c = 𝟙 _ := by
          apply SSet.hom_ext; intro m; ext x
          exact stdSimplex.objEquiv.injective (by
            apply SimplexCategory.Hom.ext; ext i
            exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))
        exact ConcreteCategory.congr_hom (NatTrans.congr_app this n) t
      change (((B.emPresheafForget 0).obj X).z.app c).app n
        (((B.termPointed.z ≫ eqToHom B.termPointed_F).app c).app n t) =
        (((B.emPresheafForget 0).obj X).z.app c).app n t
      rw [ht]⟩
  let zEM : T_EM ⟶ X := B.emHomMk (eqToHom (B.emPresheafForget_mkEM _ _) ≫ zRaw)
  have hMapZ := (F_pt.map zEM).hom.w
  let P_T := F_pt.obj T_EM
  let hTermT : IsTerminal P_T.obj.left := Classical.choice P_T.property
  have hZeq : P_X.obj.hom =
      (hTermX.uniqueUpToIso hTermT).hom ≫ P_T.obj.hom ≫ (F_pt.map zEM).hom.right := by
    have hLeft : (hTermX.uniqueUpToIso hTermT).hom ≫ (F_pt.map zEM).hom.left =
        𝟙 P_X.obj.left := hTermX.hom_ext _ _
    rw [← hMapZ, ← Category.assoc, hLeft, Category.id_comp]
  apply hFF.map_injective
  ext c t
  have hRhs : (D_to_P.map (eL.hom ≫ P_A.obj.hom)).app c t =
      eComm.inv.app c (0 : (B.commGrpEquiv.functor.obj A_disc).obj.obj c) := by
    have h0 := hZero c ((D_to_P.map eL.hom).app c t)
    have hInv := ConcreteCategory.congr_hom (NatTrans.congr_app eComm.hom_inv_id c)
      ((D_to_P.map η[A_disc.X]).app c ((D_to_P.map eL.hom).app c t))
    simp only [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply] at hInv
    rw [h0] at hInv
    rw [Functor.map_comp]
    exact hInv.symm
  have hLhs : (D_to_P.map (P_X.obj.hom ≫ e_under.hom)).app c t =
      eComm.inv.app c (0 : (B.commGrpEquiv.functor.obj A_disc).obj.obj c) := by
    rw [hZeq, Category.assoc, Category.assoc]
    let u := (D_to_P.map ((hTermX.uniqueUpToIso hTermT).hom ≫ P_T.obj.hom)).app c t
    have hStep1 : (eF_pt.hom.app X).app c ((D_to_P.map (F_pt.map zEM).hom.right).app c u) =
        mapπ₀ (((B.iteratedStrictLoop 0).map ((B.emPresheafForget 0).map zEM)).hom.app c)
          ((eF_pt.hom.app T_EM).app c u) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (eF_pt.hom.naturality zEM) c) u
    have hw0 : mapπ₀ (((B.iteratedStrictLoop 0).map ((B.emPresheafForget 0).map zEM)).hom.app c)
          ((eF_pt.hom.app T_EM).app c u) =
        mapπ₀ (w₀.app c) (e₀.hom.app c (0 : (B.commGrpEquiv.functor.obj A_disc).obj.obj c)) := by
      rw [he₀ c]
      exact doldKanZeroPointedIso_hw0 B X K₀ z₀ j hz w₀ hw₀
        zRaw rfl zEM (B.emPresheafForget_map_emHomMk _) c _
    rw [← Category.assoc ((hTermX.uniqueUpToIso hTermT).hom),
      Functor.map_comp _ ((hTermX.uniqueUpToIso hTermT).hom ≫ P_T.obj.hom),
      Functor.map_comp _ (F_pt.map zEM).hom.right, hMapE]
    simp only [NatTrans.comp_app, types_comp_apply]
    refine (congrArg (fun x ↦ (eComm.inv.app c) ((e₀.inv.app c)
        (((asIso (presheafPiZeroMap w₀)).inv.app c) x)))
      (hStep1.trans hw0)).trans ?_
    have hInv1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (asIso (presheafPiZeroMap w₀)).hom_inv_id c)
      (e₀.hom.app c (0 : (B.commGrpEquiv.functor.obj A_disc).obj.obj c))
    simp only [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply] at hInv1
    change (asIso (presheafPiZeroMap w₀)).inv.app c (mapπ₀ (w₀.app c) _) = _ at hInv1
    rw [hInv1]
    have hInv2 := ConcreteCategory.congr_hom (NatTrans.congr_app e₀.hom_inv_id c)
      (0 : (B.commGrpEquiv.functor.obj A_disc).obj.obj c)
    simp only [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply] at hInv2
    rw [hInv2]
  exact hLhs.trans hRhs.symm

private theorem doldKanZeroPointedIso_base
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (B : EMStep4Bridge J I hIcof hIw)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J)))
    (R : InjectiveResolution (B.commGrpEquiv.functor.obj A_disc))
    (X : B.PointedEMPresheaf 0)
    (j : doldKanResolutionPresheaf J R 0 ⟶ ((B.emPresheafForget 0).obj X).F)
    (hz : doldKanPresheafZeroMap _ ≫ j = ((B.emPresheafForget 0).obj X).z)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j) :
    let P_X := (emPresheafToPointed B).obj X
    let P_A := commGrpToPointed.obj A_disc
    let e_under : P_X.obj.right ≅ A_disc.X :=
      doldKanUnderlyingDiscIso B 0 (emPresheafToPointed B) (PointedObjectCategory.forget _)
        (emPresheafToPointedForgetIso B) A_disc R X j hz hj
    let eL : P_X.obj.left ≅ P_A.obj.left :=
      (Classical.choice P_X.property).uniqueUpToIso isTerminalTensorUnit
    P_X.obj.hom ≫ e_under.hom = eL.hom ≫ P_A.obj.hom := by
  have : IsIso (presheafPiZeroMap (B.w_iter 0 R ((B.emPresheafForget 0).obj X) j hz)) :=
    isIso_presheafPiZeroMap_of_weq _ (B.diagramWeakEquivalences_w_iter 0 R _ j hz hj)
  refine doldKanZeroPointedIso_base_core B
    (emPresheafToPointed B)
    ((discSiteSheafToposEquiv J).functor ⋙ sheafToPresheaf J (Type u))
    (discToPresheafFullyFaithful (J := J))
    (emPresheafToPointedForgetIso B)
    A_disc (B.commGrpForgetIso.app A_disc) (B.commGrpForgetZero A_disc) X
    (doldKanResolutionPresheaf J R 0) (doldKanPresheafZeroMap _)
    (B.doldKanResolutionZeroPiZeroIso R) (B.doldKanResolutionZeroPiZeroIso_zero R)
    j hz (B.w_iter 0 R ((B.emPresheafForget 0).obj X) j hz)
    (B.w_iter_zero_deg R ((B.emPresheafForget 0).obj X) j hz)
    (doldKanUnderlyingDiscIso B 0 (emPresheafToPointed B) (PointedObjectCategory.forget _)
      (emPresheafToPointedForgetIso B) A_disc R X j hz hj) ?_
  dsimp only [doldKanUnderlyingDiscIso, Functor.FullyFaithful.preimageIso]
  rw [Functor.FullyFaithful.map_preimage]
  simp only [Iso.trans_hom, Iso.symm_hom]
  rfl

private def doldKanZeroPointedIso
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (B : EMStep4Bridge J I hIcof hIw)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J)))
    (R : InjectiveResolution (B.commGrpEquiv.functor.obj A_disc))
    (X : B.PointedEMPresheaf 0)
    (j : doldKanResolutionPresheaf J R 0 ⟶ ((B.emPresheafForget 0).obj X).F)
    (hz : doldKanPresheafZeroMap _ ≫ j = ((B.emPresheafForget 0).obj X).z)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j) :
    (emPresheafToPointed B).obj X ≅ commGrpToPointed.obj A_disc :=
  let P_X := (emPresheafToPointed B).obj X
  let P_A := commGrpToPointed.obj A_disc
  let e_under : P_X.obj.right ≅ P_A.obj.right :=
    doldKanUnderlyingDiscIso B 0 (emPresheafToPointed B) (PointedObjectCategory.forget _)
      (emPresheafToPointedForgetIso B) A_disc R X j hz hj
  let eL : P_X.obj.left ≅ P_A.obj.left :=
    (Classical.choice P_X.property).uniqueUpToIso isTerminalTensorUnit
  let hBase : P_X.obj.hom ≫ e_under.hom = eL.hom ≫ P_A.obj.hom :=
    doldKanZeroPointedIso_base B A_disc R X j hz hj
  { hom := ObjectProperty.homMk (Arrow.homMk eL.hom e_under.hom hBase.symm)
    inv := ObjectProperty.homMk (Arrow.homMk eL.inv e_under.inv (arrow_inv_comm eL e_under hBase))
    hom_inv_id := by
      apply ObjectProperty.hom_ext; apply Arrow.hom_ext
      · exact eL.hom_inv_id
      · exact e_under.hom_inv_id
    inv_hom_id := by
      apply ObjectProperty.hom_ext; apply Arrow.hom_ext
      · exact eL.inv_hom_id
      · exact e_under.inv_hom_id }

/-! ### Step 5B: Degrees `1` & `m + 2` via `InjectiveResolution.of (A ⊞ A)` + Eckmann–Hilton -/

/-- Bundled data for an `I`-fibrant replacement of `D_n(R₂)` with strict lifts of `p₁, p₂, μ`. -/
private structure AdditionLiftData
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (B : EMStep4Bridge J I hIcof hIw) (n : ℕ)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J)))
    (R : InjectiveResolution (B.commGrpEquiv.functor.obj A_disc))
    (X : B.PointedEMPresheaf n)
    (j : doldKanResolutionPresheaf J R n ⟶ ((B.emPresheafForget n).obj X).F) where
  R₂ : InjectiveResolution (B.commGrpEquiv.functor.obj (A_disc ⊗ A_disc))
  X₂ : B.PointedEMPresheaf n
  j₂ : doldKanResolutionPresheaf J R₂ n ⟶ ((B.emPresheafForget n).obj X₂).F
  hz₂ : doldKanPresheafZeroMap _ ≫ j₂ = ((B.emPresheafForget n).obj X₂).z
  hj₂ : diagramWeakEquivalences Cᵒᵖ SSet.{u} j₂
  φ₁ : R₂.cocomplex ⟶ R.cocomplex
  φ₂ : R₂.cocomplex ⟶ R.cocomplex
  φμ : R₂.cocomplex ⟶ R.cocomplex
  p₁ : letI := B.instCatEM n; X₂ ⟶ X
  p₂ : letI := B.instCatEM n; X₂ ⟶ X
  μX : letI := B.instCatEM n; X₂ ⟶ X
  hφ₁ : R₂.ι.f 0 ≫ φ₁.f 0 = B.commGrpEquiv.functor.map (fst A_disc A_disc) ≫ R.ι.f 0
  hφ₂ : R₂.ι.f 0 ≫ φ₂.f 0 = B.commGrpEquiv.functor.map (snd A_disc A_disc) ≫ R.ι.f 0
  hφμ : R₂.ι.f 0 ≫ φμ.f 0 = B.commGrpEquiv.functor.map (InducedCategory.homMk
    (InducedCategory.homMk (Mon.Hom.mk μ[A_disc.X]))) ≫ R.ι.f 0
  hp₁ : letI := B.instCatEM n
    j₂ ≫ ((B.emPresheafForget n).map p₁).hom =
      doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
        (B.truncatedResolutionChainMap φ₁ n)) ≫ j
  hp₂ : letI := B.instCatEM n
    j₂ ≫ ((B.emPresheafForget n).map p₂).hom =
      doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
        (B.truncatedResolutionChainMap φ₂ n)) ≫ j
  hμX : letI := B.instCatEM n
    j₂ ≫ ((B.emPresheafForget n).map μX).hom =
      doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
        (B.truncatedResolutionChainMap φμ n)) ≫ j

/-- Auxiliary `I`-fibrant replacement of `D_n(R₂)` for `R₂ : InjectiveResolution (A ⊞ A)`, with
strict lifts of `p₁`, `p₂`, `μ` into `X`. -/
private theorem exists_additionLift
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (B : EMStep4Bridge J I hIcof hIw) (n : ℕ)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J)))
    (R : InjectiveResolution (B.commGrpEquiv.functor.obj A_disc))
    (X : B.PointedEMPresheaf n)
    (j : doldKanResolutionPresheaf J R n ⟶ ((B.emPresheafForget n).obj X).F)
    (hz : doldKanPresheafZeroMap _ ≫ j = ((B.emPresheafForget n).obj X).z) :
    Nonempty (AdditionLiftData B n A_disc R X j) := by
  let := B.instCatEM n
  let := I
  let R₂ : InjectiveResolution (B.commGrpEquiv.functor.obj (A_disc ⊗ A_disc)) :=
    InjectiveResolution.of _
  -- Factor `D_n(R₂) ⟶ 1` as an `I`-trivial cofibration followed by an `I`-fibration:
  let d := @MorphismProperty.factorizationData (Cᵒᵖ ⥤ SSet.{u}) _
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations (Cᵒᵖ ⥤ SSet.{u})) _ _ _
    (terminal.from (doldKanResolutionPresheaf J R₂ n))
  let j₂ : doldKanResolutionPresheaf J R₂ n ⟶ d.Z := d.i
  have hj₂_triv : trivialCofibrations (Cᵒᵖ ⥤ SSet.{u}) j₂ := d.hi
  have hj₂_weq : diagramWeakEquivalences Cᵒᵖ SSet.{u} j₂ := by
    rw [← hIw]; exact hj₂_triv.2
  have hZ_cof : IsCofibrant d.Z := by
    rw [isCofibrant_iff, cofibration_iff, hIcof, injectiveCofibrations_iff]
    intro c
    exact (cofibration_iff _).2 (by
      change (MorphismProperty.monomorphisms SSet.{u}) ((initial.to d.Z).app c)
      rw [MorphismProperty.monomorphisms.iff]
      have : Mono (initial.to (d.Z.obj c)) := inferInstance
      let eInit : (⊥_ (Cᵒᵖ ⥤ SSet.{u})).obj c ≅ ⊥_ SSet.{u} :=
        Limits.PreservesInitial.iso ((CategoryTheory.evaluation Cᵒᵖ SSet.{u}).obj c)
      have hEq : (initial.to d.Z).app c = eInit.hom ≫ initial.to (d.Z.obj c) :=
        (Limits.initialIsInitial.ofIso eInit.symm).hom_ext _ _
      rw [hEq]
      infer_instance)
  have hZ_fib : IsFibrant d.Z := by
    rw [isFibrant_iff, fibration_iff]
    have hp : d.p = terminal.from d.Z := terminal.hom_ext _ _
    rw [← hp]
    exact d.hp
  have hZ_bif : BifibrantFor I d.Z := ⟨hZ_cof, hZ_fib⟩
  let X₂Pt : PointedSheafPresheaf J I hIcof hIw :=
    ⟨d.Z, hZ_bif, doldKanPresheafZeroMap _ ≫ j₂, B.doldKanMemSh R₂ n hZ_bif j₂ hj₂_weq⟩
  let X₂ : B.PointedEMPresheaf n := B.mkEM X₂Pt (B.doldKanEM R₂ n X₂Pt j₂ rfl hj₂_weq)
  let eX₂ : (B.emPresheafForget n).obj X₂ = X₂Pt := B.emPresheafForget_mkEM _ _
  -- Helper to lift any cochain map `φ : R₂.cocomplex ⟶ R.cocomplex` along `j₂`:
  have liftMap (φ : R₂.cocomplex ⟶ R.cocomplex) :
      ∃ g : X₂ ⟶ X,
        (j₂ ≫ eqToHom (congrArg PointedSheafPresheaf.F eX₂.symm)) ≫
          ((B.emPresheafForget n).map g).hom =
        doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
          (B.truncatedResolutionChainMap φ n)) ≫ j := by
    let ψ := doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
      (B.truncatedResolutionChainMap φ n))
    have hFibX : Fibration (terminal.from ((B.emPresheafForget n).obj X).F) :=
      (isFibrant_iff _).1 ((B.emPresheafForget n).obj X).hF.2
    have hTriv : Cofibration j₂ ∧ WeakEquivalence j₂ :=
      ⟨(cofibration_iff _).2 hj₂_triv.1, (weakEquivalence_iff _).2 hj₂_triv.2⟩
    have := hTriv.1; have := hTriv.2; have := hFibX
    have hSq : CommSq (ψ ≫ j) j₂ (terminal.from _) (terminal.from _) :=
      ⟨terminal.hom_ext _ _⟩
    let gRaw : d.Z ⟶ ((B.emPresheafForget n).obj X).F := hSq.lift
    have hgRaw : j₂ ≫ gRaw = ψ ≫ j := hSq.fac_left
    have hZero : doldKanPresheafZeroMap _ ≫ ψ = doldKanPresheafZeroMap _ := by
      apply NatTrans.ext; funext c; apply SSet.hom_ext; intro m; ext _
      let K₁ : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ :=
        ((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
          (truncatedResolutionChain R₂ n)
      let K₂ : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ :=
        ((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
          (truncatedResolutionChain R n)
      let fm : (Abelian.DoldKan.Γ.obj K₁).obj m ⟶ (Abelian.DoldKan.Γ.obj K₂).obj m :=
        (Abelian.DoldKan.Γ.map (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
          (B.truncatedResolutionChainMap φ n))).app m
      let c₁ : (Abelian.DoldKan.Γ.obj K₁).obj (op ⦋0⦌) ⟶ (Abelian.DoldKan.Γ.obj K₁).obj m :=
        (Abelian.DoldKan.Γ.obj K₁).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
      let c₂ : (Abelian.DoldKan.Γ.obj K₂).obj (op ⦋0⦌) ⟶ (Abelian.DoldKan.Γ.obj K₂).obj m :=
        (Abelian.DoldKan.Γ.obj K₂).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
      change (fm.app c) ((c₁.app c) 0) = (c₂.app c) 0
      rw [map_zero, map_zero, map_zero]
    have hComm : X₂Pt.z ≫ gRaw = ((B.emPresheafForget n).obj X).z := by
      change (doldKanPresheafZeroMap _ ≫ j₂) ≫ gRaw = _
      rw [Category.assoc, hgRaw, ← Category.assoc, hZero, hz]
    let gPt : (B.emPresheafForget n).obj X₂ ⟶ (B.emPresheafForget n).obj X :=
      eqToHom eX₂ ≫ ⟨gRaw, hComm⟩
    refine ⟨B.emHomMk gPt, ?_⟩
    rw [B.emPresheafForget_map_emHomMk]
    have hEqAux : ∀ (Y : PointedSheafPresheaf J I hIcof hIw) (hY : Y = X₂Pt),
        (j₂ ≫ eqToHom (congrArg PointedSheafPresheaf.F hY.symm)) ≫
          ((eqToHom hY ≫ (⟨gRaw, hComm⟩ : X₂Pt ⟶ (B.emPresheafForget n).obj X))).hom =
        j₂ ≫ gRaw := by
      intro Y hY; subst hY; simp
    exact (hEqAux _ eX₂).trans hgRaw
  let φ₁ : R₂.cocomplex ⟶ R.cocomplex :=
    InjectiveResolution.desc (B.commGrpEquiv.functor.map (fst A_disc A_disc)) R R₂
  let φ₂ : R₂.cocomplex ⟶ R.cocomplex :=
    InjectiveResolution.desc (B.commGrpEquiv.functor.map (snd A_disc A_disc)) R R₂
  let mulHom : A_disc ⊗ A_disc ⟶ A_disc :=
    InducedCategory.homMk (InducedCategory.homMk (Mon.Hom.mk μ[A_disc.X]))
  let φμ : R₂.cocomplex ⟶ R.cocomplex :=
    InjectiveResolution.desc (B.commGrpEquiv.functor.map mulHom) R R₂
  obtain ⟨p₁, hp₁⟩ := liftMap φ₁
  obtain ⟨p₂, hp₂⟩ := liftMap φ₂
  obtain ⟨μX, hμX⟩ := liftMap φμ
  let j₂' : doldKanResolutionPresheaf J R₂ n ⟶ ((B.emPresheafForget n).obj X₂).F :=
    j₂ ≫ eqToHom (congrArg PointedSheafPresheaf.F eX₂.symm)
  have hz₂' : doldKanPresheafZeroMap _ ≫ j₂' = ((B.emPresheafForget n).obj X₂).z := by
    have hAux : ∀ (Y : PointedSheafPresheaf J I hIcof hIw) (hY : Y = X₂Pt),
        doldKanPresheafZeroMap _ ≫ (j₂ ≫ eqToHom (congrArg PointedSheafPresheaf.F hY.symm)) =
          Y.z := by
      intro Y hY; subst hY; simp [X₂Pt]
    exact hAux _ eX₂
  have hj₂' : diagramWeakEquivalences Cᵒᵖ SSet.{u} j₂' := by
    have hAux : ∀ (Y : PointedSheafPresheaf J I hIcof hIw) (hY : Y = X₂Pt),
        diagramWeakEquivalences Cᵒᵖ SSet.{u}
          (j₂ ≫ eqToHom (congrArg PointedSheafPresheaf.F hY.symm)) := by
      intro Y hY; subst hY; simpa using hj₂_weq
    exact hAux _ eX₂
  exact ⟨⟨R₂, X₂, j₂', hz₂', hj₂', φ₁, φ₂, φμ, p₁, p₂, μX,
    InjectiveResolution.desc_commutes_zero _ R R₂,
    InjectiveResolution.desc_commutes_zero _ R R₂,
    InjectiveResolution.desc_commutes_zero _ R R₂,
    hp₁, hp₂, hμX⟩⟩

/-- **Degree `1` group-object identification via Eckmann–Hilton:**
`(emPresheafToGrp B).obj X ≅ (CommGrp.forget₂Grp _).obj A_disc`. -/
private def doldKanOneGrpIso
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (B : EMStep4Bridge J I hIcof hIw)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J)))
    (R : InjectiveResolution (B.commGrpEquiv.functor.obj A_disc))
    (X : B.PointedEMPresheaf 1)
    (j : doldKanResolutionPresheaf J R 1 ⟶ ((B.emPresheafForget 1).obj X).F)
    (hz : doldKanPresheafZeroMap _ ≫ j = ((B.emPresheafForget 1).obj X).z)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j) :
    (emPresheafToGrp B).obj X ≅ (CommGrp.forget₂Grp _).obj A_disc := by
  letI := B.instCatEM 1
  let G := emPresheafToGrp B
  let eX : (G.obj X).X ≅ A_disc.X :=
    doldKanUnderlyingDiscIso B 1 G (Grp.forget _) (emPresheafToGrpForgetIso B) A_disc R X j hz hj
  let L := Classical.choice (exists_additionLift B 1 A_disc R X j hz)
  let eX₂ : (G.obj L.X₂).X ≅ A_disc.X ⊗ A_disc.X :=
    doldKanUnderlyingDiscIso B 1 G (Grp.forget _) (emPresheafToGrpForgetIso B)
      (A_disc ⊗ A_disc) L.R₂ L.X₂ L.j₂ L.hz₂ L.hj₂
  let φ : G.obj L.X₂ ⟶ G.obj X ⊗ G.obj X := CartesianMonoidalCategory.lift (G.map L.p₁) (G.map L.p₂)
  have hφ_under : φ.hom.hom = eX₂.hom ≫ (eX.inv ⊗ₘ eX.inv) := by
    apply CartesianMonoidalCategory.hom_ext
    · have h1 := doldKanUnderlyingDiscIso_naturality B 1 G (Grp.forget _) (emPresheafToGrpForgetIso B)
        (fst A_disc A_disc) L.R₂ R L.φ₁ L.hφ₁ L.X₂ X L.j₂ j L.hz₂ hz L.hj₂ hj L.p₁ L.hp₁
      change (G.map L.p₁).hom.hom ≫ eX.hom = eX₂.hom ≫ fst A_disc.X A_disc.X at h1
      have hLift : φ.hom.hom ≫ fst (G.obj X).X (G.obj X).X = (G.map L.p₁).hom.hom :=
        congrArg (fun f : G.obj L.X₂ ⟶ G.obj X ↦ f.hom.hom) (lift_fst (G.map L.p₁) (G.map L.p₂))
      rw [hLift, Category.assoc, tensorHom_fst, ← Category.assoc, ← h1, Category.assoc,
        eX.hom_inv_id, Category.comp_id]
    · have h2 := doldKanUnderlyingDiscIso_naturality B 1 G (Grp.forget _) (emPresheafToGrpForgetIso B)
        (snd A_disc A_disc) L.R₂ R L.φ₂ L.hφ₂ L.X₂ X L.j₂ j L.hz₂ hz L.hj₂ hj L.p₂ L.hp₂
      change (G.map L.p₂).hom.hom ≫ eX.hom = eX₂.hom ≫ snd A_disc.X A_disc.X at h2
      have hLift : φ.hom.hom ≫ snd (G.obj X).X (G.obj X).X = (G.map L.p₂).hom.hom :=
        congrArg (fun f : G.obj L.X₂ ⟶ G.obj X ↦ f.hom.hom) (lift_snd (G.map L.p₁) (G.map L.p₂))
      rw [hLift, Category.assoc, tensorHom_snd, ← Category.assoc, ← h2, Category.assoc,
        eX.hom_inv_id, Category.comp_id]
  haveI : IsIso φ.hom.hom := by
    have hIso1 : IsIso (eX₂.hom ≫ (eX.inv ⊗ₘ eX.inv)) := inferInstance
    rwa [← hφ_under] at hIso1
  let eφ : G.obj L.X₂ ≅ G.obj X ⊗ G.obj X :=
    Grp.mkIso (asIso φ.hom.hom)
      (by exact IsMonHom.one_hom φ.hom.hom)
      (by exact IsMonHom.mul_hom φ.hom.hom)
  let m : G.obj X ⊗ G.obj X ⟶ G.obj X := eφ.inv ≫ G.map L.μX
  have hm : m.hom.hom = (eX.hom ⊗ₘ eX.hom) ≫ μ[A_disc.X] ≫ eX.inv := by
    have hμ := doldKanUnderlyingDiscIso_naturality B 1 G (Grp.forget _) (emPresheafToGrpForgetIso B)
      (InducedCategory.homMk (InducedCategory.homMk (Mon.Hom.mk μ[A_disc.X])))
      L.R₂ R L.φμ L.hφμ L.X₂ X L.j₂ j L.hz₂ hz L.hj₂ hj L.μX L.hμX
    change (G.map L.μX).hom.hom ≫ eX.hom = eX₂.hom ≫ μ[A_disc.X] at hμ
    have hInv : eφ.inv.hom.hom = (eX.hom ⊗ₘ eX.hom) ≫ eX₂.inv := by
      apply (cancel_epi φ.hom.hom).1
      have h1 : φ.hom.hom ≫ eφ.inv.hom.hom = 𝟙 _ := by
        have hEq : eφ.hom.hom.hom = φ.hom.hom := asIso_hom φ.hom.hom
        rw [← hEq]
        exact congrArg (fun f : G.obj L.X₂ ⟶ G.obj L.X₂ ↦ f.hom.hom) eφ.hom_inv_id
      rw [h1, hφ_under, Category.assoc, ← Category.assoc (eX.inv ⊗ₘ eX.inv),
        tensorHom_comp_tensorHom, eX.inv_hom_id, id_tensorHom_id, Category.id_comp, eX₂.hom_inv_id]
    change eφ.inv.hom.hom ≫ (G.map L.μX).hom.hom = _
    rw [hInv, ← cancel_mono eX.hom, Category.assoc, Category.assoc, hμ,
      eX₂.inv_hom_id_assoc, Category.assoc, Category.assoc, eX.inv_hom_id, Category.comp_id]
  exact eckmannHilton_grp_iso eX m hm

/-- **Degrees `m + 2` commutative-group-object identification via Eckmann–Hilton:**
`(emPresheafToCommGrp B m).obj X ≅ A_disc`. -/
private def doldKanCommGrpIso
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (B : EMStep4Bridge J I hIcof hIw) (m : ℕ)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J)))
    (R : InjectiveResolution (B.commGrpEquiv.functor.obj A_disc))
    (X : B.PointedEMPresheaf (m + 2))
    (j : doldKanResolutionPresheaf J R (m + 2) ⟶ ((B.emPresheafForget (m + 2)).obj X).F)
    (hz : doldKanPresheafZeroMap _ ≫ j = ((B.emPresheafForget (m + 2)).obj X).z)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j) :
    (emPresheafToCommGrp B m).obj X ≅ A_disc := by
  letI := B.instCatEM (m + 2)
  let G := emPresheafToCommGrp B m
  let eX : (G.obj X).X ≅ A_disc.X :=
    doldKanUnderlyingDiscIso B (m + 2) G (CommGrp.forget _) (emPresheafToCommGrpForgetIso B m)
      A_disc R X j hz hj
  let L := Classical.choice (exists_additionLift B (m + 2) A_disc R X j hz)
  let eX₂ : (G.obj L.X₂).X ≅ A_disc.X ⊗ A_disc.X :=
    doldKanUnderlyingDiscIso B (m + 2) G (CommGrp.forget _) (emPresheafToCommGrpForgetIso B m)
      (A_disc ⊗ A_disc) L.R₂ L.X₂ L.j₂ L.hz₂ L.hj₂
  let φ : G.obj L.X₂ ⟶ G.obj X ⊗ G.obj X := CartesianMonoidalCategory.lift (G.map L.p₁) (G.map L.p₂)
  have hφ_under : φ.hom.hom.hom = eX₂.hom ≫ (eX.inv ⊗ₘ eX.inv) := by
    apply CartesianMonoidalCategory.hom_ext
    · have h1 := doldKanUnderlyingDiscIso_naturality B (m + 2) G (CommGrp.forget _)
        (emPresheafToCommGrpForgetIso B m)
        (fst A_disc A_disc) L.R₂ R L.φ₁ L.hφ₁ L.X₂ X L.j₂ j L.hz₂ hz L.hj₂ hj L.p₁ L.hp₁
      change (G.map L.p₁).hom.hom.hom ≫ eX.hom = eX₂.hom ≫ fst A_disc.X A_disc.X at h1
      have hLift : φ.hom.hom.hom ≫ fst (G.obj X).X (G.obj X).X = (G.map L.p₁).hom.hom.hom :=
        congrArg (fun f : G.obj L.X₂ ⟶ G.obj X ↦ f.hom.hom.hom) (lift_fst (G.map L.p₁) (G.map L.p₂))
      rw [hLift, Category.assoc, tensorHom_fst, ← Category.assoc, ← h1, Category.assoc,
        eX.hom_inv_id, Category.comp_id]
    · have h2 := doldKanUnderlyingDiscIso_naturality B (m + 2) G (CommGrp.forget _)
        (emPresheafToCommGrpForgetIso B m)
        (snd A_disc A_disc) L.R₂ R L.φ₂ L.hφ₂ L.X₂ X L.j₂ j L.hz₂ hz L.hj₂ hj L.p₂ L.hp₂
      change (G.map L.p₂).hom.hom.hom ≫ eX.hom = eX₂.hom ≫ snd A_disc.X A_disc.X at h2
      have hLift : φ.hom.hom.hom ≫ snd (G.obj X).X (G.obj X).X = (G.map L.p₂).hom.hom.hom :=
        congrArg (fun f : G.obj L.X₂ ⟶ G.obj X ↦ f.hom.hom.hom) (lift_snd (G.map L.p₁) (G.map L.p₂))
      rw [hLift, Category.assoc, tensorHom_snd, ← Category.assoc, ← h2, Category.assoc,
        eX.hom_inv_id, Category.comp_id]
  haveI : IsIso φ.hom.hom.hom := by
    have hIso1 : IsIso (eX₂.hom ≫ (eX.inv ⊗ₘ eX.inv)) := inferInstance
    rwa [← hφ_under] at hIso1
  let eφ : G.obj L.X₂ ≅ G.obj X ⊗ G.obj X :=
    CommGrp.mkIso (asIso φ.hom.hom.hom)
      (by exact IsMonHom.one_hom φ.hom.hom.hom)
      (by exact IsMonHom.mul_hom φ.hom.hom.hom)
  let mulG : G.obj X ⊗ G.obj X ⟶ G.obj X := eφ.inv ≫ G.map L.μX
  have hm : mulG.hom.hom.hom = (eX.hom ⊗ₘ eX.hom) ≫ μ[A_disc.X] ≫ eX.inv := by
    have hμ := doldKanUnderlyingDiscIso_naturality B (m + 2) G (CommGrp.forget _)
      (emPresheafToCommGrpForgetIso B m)
      (InducedCategory.homMk (InducedCategory.homMk (Mon.Hom.mk μ[A_disc.X])))
      L.R₂ R L.φμ L.hφμ L.X₂ X L.j₂ j L.hz₂ hz L.hj₂ hj L.μX L.hμX
    change (G.map L.μX).hom.hom.hom ≫ eX.hom = eX₂.hom ≫ μ[A_disc.X] at hμ
    have hInv : eφ.inv.hom.hom.hom = (eX.hom ⊗ₘ eX.hom) ≫ eX₂.inv := by
      apply (cancel_epi φ.hom.hom.hom).1
      have h1 : φ.hom.hom.hom ≫ eφ.inv.hom.hom.hom = 𝟙 _ := by
        have hEq : eφ.hom.hom.hom.hom = φ.hom.hom.hom := asIso_hom φ.hom.hom.hom
        rw [← hEq]
        exact congrArg (fun f : G.obj L.X₂ ⟶ G.obj L.X₂ ↦ f.hom.hom.hom) eφ.hom_inv_id
      rw [h1, hφ_under, Category.assoc, ← Category.assoc (eX.inv ⊗ₘ eX.inv),
        tensorHom_comp_tensorHom, eX.inv_hom_id, id_tensorHom_id, Category.id_comp, eX₂.hom_inv_id]
    change eφ.inv.hom.hom.hom ≫ (G.map L.μX).hom.hom.hom = _
    rw [hInv, ← cancel_mono eX.hom, Category.assoc, Category.assoc, hμ,
      eX₂.inv_hom_id_assoc, Category.assoc, Category.assoc, eX.inv_hom_id, Category.comp_id]
  exact eckmannHilton_commGrp_iso eX mulG hm

/-! ### Step 6: Unified All-Degrees `F_n ≅ K(A, n)` in `h(EM_n(X))` and `hX` (Natural in `A`!) -/

/-- **HTT Remark 7.2.2.17 (2) — Unified all-degrees Eilenberg–MacLane identification:**
For EVERY `n : ℕ`, any `A_disc : CommGrp (Disc (Shv(N(C))))`, any injective resolution `R` of
`A`, and any `I`-fibrant replacement `j : D_n(R) ⟶ X.F`, `X` is canonically isomorphic to
`abelianEMObject hX n A_disc` in `h(EM_n(Shv(N(C))))`. -/
private def doldKanResolutionEMObjectIso
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (B : EMStep4Bridge J I hIcof hIw) (n : ℕ)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J)))
    (R : InjectiveResolution (B.commGrpEquiv.functor.obj A_disc))
    (X : B.PointedEMPresheaf n)
    (j : doldKanResolutionPresheaf J R n ⟶ ((B.emPresheafForget n).obj X).F)
    (hz : doldKanPresheafZeroMap _ ≫ j = ((B.emPresheafForget n).obj X).z)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    letI : (eilenbergMacLaneObjects (siteSheafTopos J) n : SSet.{u + 1}).Quasicategory :=
      quasicategory_eilenbergMacLaneObjects _ n
    letI := B.instCatEM n
    (homotopyCategoryFunctorLarge (B.pointedEMPresheafToEM n)).obj X ≅
      HomotopyCategory.mk (abelianEMObject (isInfinityTopos_siteSheafTopos J) n A_disc) := by
  let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  let : (eilenbergMacLaneObjects (siteSheafTopos J) n : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects _ n
  let := B.instCatEM n
  let hX := isInfinityTopos_siteSheafTopos J
  match n with
  | 0 =>
    let eBack := fromNerveCompInverseIso (B.pointedEMPresheafToEM 0)
      (eilenbergMacLaneZeroToNerve hX.connectivityAmbient)
      (eilenbergMacLaneZeroInverse hX)
      (areHomotopic_comp_eilenbergMacLaneZeroInverse hX)
    let e0 := doldKanZeroPointedIso B A_disc R X j hz hj
    let eTarget : (homotopyCategoryFunctor (eilenbergMacLaneZeroInverse hX)).obj
        (commGrpToPointed.obj A_disc) ≅
        HomotopyCategory.mk (abelianEMObject hX 0 A_disc) :=
      ((homotopyCategoryFunctorNerveMapIso commGrpToPointed
        (eilenbergMacLaneZeroInverse hX)).app A_disc).symm
    exact (eBack.app X).symm ≪≫
      (homotopyCategoryFunctor (eilenbergMacLaneZeroInverse hX)).mapIso e0 ≪≫ eTarget
  | 1 =>
    let eBack := fromNerveCompInverseIso (B.pointedEMPresheafToEM 1)
      (eilenbergMacLaneOneToGrp hX.connectivityAmbient)
      (eilenbergMacLaneOneInverse hX)
      (areHomotopic_comp_eilenbergMacLaneOneInverse hX)
    let e1 := doldKanOneGrpIso B A_disc R X j hz hj
    let eTarget : (homotopyCategoryFunctor (eilenbergMacLaneOneInverse hX)).obj
        ((CommGrp.forget₂Grp (discreteObjectsCategory (siteSheafTopos J))).obj A_disc) ≅
        HomotopyCategory.mk (abelianEMObject hX 1 A_disc) :=
      ((homotopyCategoryFunctorNerveMapIso
        (CommGrp.forget₂Grp (discreteObjectsCategory (siteSheafTopos J)))
        (eilenbergMacLaneOneInverse hX)).app A_disc).symm
    exact (eBack.app X).symm ≪≫
      (homotopyCategoryFunctor (eilenbergMacLaneOneInverse hX)).mapIso e1 ≪≫ eTarget
  | m + 2 =>
    let eBack := fromNerveCompInverseIso (B.pointedEMPresheafToEM (m + 2))
      (eilenbergMacLaneToCommGrp hX.connectivityAmbient
        (SiteSheafUniversalProperty.giraud hX).2.2.2 m)
      (eilenbergMacLaneCommGrpInverse hX m)
      (areHomotopic_comp_eilenbergMacLaneCommGrpInverse hX m)
    let em := doldKanCommGrpIso B m A_disc R X j hz hj
    exact (eBack.app X).symm ≪≫
      (homotopyCategoryFunctor (eilenbergMacLaneCommGrpInverse hX m)).mapIso em

/-- Naturality of `doldKanResolutionEMObjectIso` in any `(f, φ, Fφ)` for ALL `n : ℕ`. -/
private theorem doldKanResolutionEMObjectIso_naturality
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (B : EMStep4Bridge J I hIcof hIw) (n : ℕ)
    {A_disc B_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))}
    (f : A_disc ⟶ B_disc)
    (RA : InjectiveResolution (B.commGrpEquiv.functor.obj A_disc))
    (RB : InjectiveResolution (B.commGrpEquiv.functor.obj B_disc))
    (φ : RA.cocomplex ⟶ RB.cocomplex)
    (hcomm : RA.ι.f 0 ≫ φ.f 0 = B.commGrpEquiv.functor.map f ≫ RB.ι.f 0)
    (XA XB : B.PointedEMPresheaf n)
    (jA : doldKanResolutionPresheaf J RA n ⟶ ((B.emPresheafForget n).obj XA).F)
    (jB : doldKanResolutionPresheaf J RB n ⟶ ((B.emPresheafForget n).obj XB).F)
    (hzA : doldKanPresheafZeroMap _ ≫ jA = ((B.emPresheafForget n).obj XA).z)
    (hzB : doldKanPresheafZeroMap _ ≫ jB = ((B.emPresheafForget n).obj XB).z)
    (hjA : diagramWeakEquivalences Cᵒᵖ SSet.{u} jA)
    (hjB : diagramWeakEquivalences Cᵒᵖ SSet.{u} jB)
    (Fφ : letI := B.instCatEM n; XA ⟶ XB)
    (hSq : jA ≫ ((B.emPresheafForget n).map Fφ).hom =
      doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
        (B.truncatedResolutionChainMap φ n)) ≫ jB) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    letI : (eilenbergMacLaneObjects (siteSheafTopos J) n : SSet.{u + 1}).Quasicategory :=
      quasicategory_eilenbergMacLaneObjects _ n
    letI := B.instCatEM n
    (homotopyCategoryFunctorLarge (B.pointedEMPresheafToEM n)).map Fφ ≫
        (doldKanResolutionEMObjectIso B n B_disc RB XB jB hzB hjB).hom =
      (doldKanResolutionEMObjectIso B n A_disc RA XA jA hzA hjA).hom ≫
        (homotopyCategoryFunctor (abelianClassifyingMap (isInfinityTopos_siteSheafTopos J) n)).map f := by
  let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  let : (eilenbergMacLaneObjects (siteSheafTopos J) n : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects _ n
  let := B.instCatEM n
  let hX := isInfinityTopos_siteSheafTopos J
  match n with
  | 0 =>
    let eBack := fromNerveCompInverseIso (B.pointedEMPresheafToEM 0)
      (eilenbergMacLaneZeroToNerve hX.connectivityAmbient)
      (eilenbergMacLaneZeroInverse hX)
      (areHomotopic_comp_eilenbergMacLaneZeroInverse hX)
    have hNat0 : (emPresheafToPointed B).map Fφ ≫
        (doldKanZeroPointedIso B B_disc RB XB jB hzB hjB).hom =
        (doldKanZeroPointedIso B A_disc RA XA jA hzA hjA).hom ≫ commGrpToPointed.map f := by
      apply ObjectProperty.hom_ext; apply Arrow.hom_ext
      · exact isTerminalTensorUnit.hom_ext _ _
      · exact doldKanUnderlyingDiscIso_naturality B 0 (emPresheafToPointed B)
          (PointedObjectCategory.forget _) (emPresheafToPointedForgetIso B)
          f RA RB φ hcomm XA XB jA jB hzA hzB hjA hjB Fφ hSq
    have hNatK := congrArg (homotopyCategoryFunctor (eilenbergMacLaneZeroInverse hX)).map hNat0
    simp only [Functor.map_comp] at hNatK
    have hNerve := (homotopyCategoryFunctorNerveMapIso commGrpToPointed
      (eilenbergMacLaneZeroInverse hX)).inv.naturality f
    dsimp only [doldKanResolutionEMObjectIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    have hEBack : (homotopyCategoryFunctorLarge (B.pointedEMPresheafToEM 0)).map Fφ ≫
        (eBack.app XB).inv =
        (eBack.app XA).inv ≫ (homotopyCategoryFunctor (eilenbergMacLaneZeroInverse hX)).map
          ((emPresheafToPointed B).map Fφ) := eBack.inv.naturality Fφ
    rw [← Category.assoc, hEBack, Category.assoc]
    have hMid : (homotopyCategoryFunctor (eilenbergMacLaneZeroInverse hX)).map
          ((emPresheafToPointed B).map Fφ) ≫
        (homotopyCategoryFunctor (eilenbergMacLaneZeroInverse hX)).map
          (doldKanZeroPointedIso B B_disc RB XB jB hzB hjB).hom ≫
        ((homotopyCategoryFunctorNerveMapIso commGrpToPointed
          (eilenbergMacLaneZeroInverse hX)).app B_disc).inv =
      (homotopyCategoryFunctor (eilenbergMacLaneZeroInverse hX)).map
          (doldKanZeroPointedIso B A_disc RA XA jA hzA hjA).hom ≫
        ((homotopyCategoryFunctorNerveMapIso commGrpToPointed
          (eilenbergMacLaneZeroInverse hX)).app A_disc).inv ≫
        (homotopyCategoryFunctor (abelianClassifyingMap hX 0)).map f := by
      rw [← Category.assoc, hNatK, Category.assoc]
      exact congrArg (_ ≫ ·) hNerve
    rw [Category.assoc, Category.assoc]
    exact congrArg ((eBack.app XA).inv ≫ ·) hMid
  | 1 =>
    let eBack := fromNerveCompInverseIso (B.pointedEMPresheafToEM 1)
      (eilenbergMacLaneOneToGrp hX.connectivityAmbient)
      (eilenbergMacLaneOneInverse hX)
      (areHomotopic_comp_eilenbergMacLaneOneInverse hX)
    have hNat1 : (emPresheafToGrp B).map Fφ ≫
        (doldKanOneGrpIso B B_disc RB XB jB hzB hjB).hom =
        (doldKanOneGrpIso B A_disc RA XA jA hzA hjA).hom ≫
          (CommGrp.forget₂Grp (discreteObjectsCategory (siteSheafTopos J))).map f := by
      apply Grp.hom_ext
      exact doldKanUnderlyingDiscIso_naturality B 1 (emPresheafToGrp B)
        (Grp.forget _) (emPresheafToGrpForgetIso B)
        f RA RB φ hcomm XA XB jA jB hzA hzB hjA hjB Fφ hSq
    have hNatK := congrArg (homotopyCategoryFunctor (eilenbergMacLaneOneInverse hX)).map hNat1
    simp only [Functor.map_comp] at hNatK
    have hNerve := (homotopyCategoryFunctorNerveMapIso
      (CommGrp.forget₂Grp (discreteObjectsCategory (siteSheafTopos J)))
      (eilenbergMacLaneOneInverse hX)).inv.naturality f
    dsimp only [doldKanResolutionEMObjectIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    have hEBack : (homotopyCategoryFunctorLarge (B.pointedEMPresheafToEM 1)).map Fφ ≫
        (eBack.app XB).inv =
        (eBack.app XA).inv ≫ (homotopyCategoryFunctor (eilenbergMacLaneOneInverse hX)).map
          ((emPresheafToGrp B).map Fφ) := eBack.inv.naturality Fφ
    rw [← Category.assoc, hEBack, Category.assoc]
    have hMid : (homotopyCategoryFunctor (eilenbergMacLaneOneInverse hX)).map
          ((emPresheafToGrp B).map Fφ) ≫
        (homotopyCategoryFunctor (eilenbergMacLaneOneInverse hX)).map
          (doldKanOneGrpIso B B_disc RB XB jB hzB hjB).hom ≫
        ((homotopyCategoryFunctorNerveMapIso
          (CommGrp.forget₂Grp (discreteObjectsCategory (siteSheafTopos J)))
          (eilenbergMacLaneOneInverse hX)).app B_disc).inv =
      (homotopyCategoryFunctor (eilenbergMacLaneOneInverse hX)).map
          (doldKanOneGrpIso B A_disc RA XA jA hzA hjA).hom ≫
        ((homotopyCategoryFunctorNerveMapIso
          (CommGrp.forget₂Grp (discreteObjectsCategory (siteSheafTopos J)))
          (eilenbergMacLaneOneInverse hX)).app A_disc).inv ≫
        (homotopyCategoryFunctor (abelianClassifyingMap hX 1)).map f := by
      rw [← Category.assoc, hNatK, Category.assoc]
      exact congrArg (_ ≫ ·) hNerve
    rw [Category.assoc, Category.assoc]
    exact congrArg ((eBack.app XA).inv ≫ ·) hMid
  | m + 2 =>
    let eBack := fromNerveCompInverseIso (B.pointedEMPresheafToEM (m + 2))
      (eilenbergMacLaneToCommGrp hX.connectivityAmbient
        (SiteSheafUniversalProperty.giraud hX).2.2.2 m)
      (eilenbergMacLaneCommGrpInverse hX m)
      (areHomotopic_comp_eilenbergMacLaneCommGrpInverse hX m)
    have hNatm : (emPresheafToCommGrp B m).map Fφ ≫
        (doldKanCommGrpIso B m B_disc RB XB jB hzB hjB).hom =
        (doldKanCommGrpIso B m A_disc RA XA jA hzA hjA).hom ≫ f := by
      apply CommGrp.hom_ext
      exact doldKanUnderlyingDiscIso_naturality B (m + 2) (emPresheafToCommGrp B m)
        (CommGrp.forget _) (emPresheafToCommGrpForgetIso B m)
        f RA RB φ hcomm XA XB jA jB hzA hzB hjA hjB Fφ hSq
    have hNatK := congrArg (homotopyCategoryFunctor (eilenbergMacLaneCommGrpInverse hX m)).map hNatm
    simp only [Functor.map_comp] at hNatK
    dsimp only [doldKanResolutionEMObjectIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    have hEBack : (homotopyCategoryFunctorLarge (B.pointedEMPresheafToEM (m + 2))).map Fφ ≫
        (eBack.app XB).inv =
        (eBack.app XA).inv ≫ (homotopyCategoryFunctor (eilenbergMacLaneCommGrpInverse hX m)).map
          ((emPresheafToCommGrp B m).map Fφ) := eBack.inv.naturality Fφ
    rw [← Category.assoc, hEBack, Category.assoc, Category.assoc]
    change (eBack.app XA).inv ≫
        ((homotopyCategoryFunctor (eilenbergMacLaneCommGrpInverse hX m)).map
            ((emPresheafToCommGrp B m).map Fφ) ≫
          (homotopyCategoryFunctor (eilenbergMacLaneCommGrpInverse hX m)).map
            (doldKanCommGrpIso B m B_disc RB XB jB hzB hjB).hom) =
      (eBack.app XA).inv ≫
        ((homotopyCategoryFunctor (eilenbergMacLaneCommGrpInverse hX m)).map
            (doldKanCommGrpIso B m A_disc RA XA jA hzA hjA).hom ≫
          (homotopyCategoryFunctor (eilenbergMacLaneCommGrpInverse hX m)).map f)
    exact congrArg ((eBack.app XA).inv ≫ ·) hNatK

end Steps4To6

end Sec4DPart2D


section Sec5Core

open HigherToposTheory.CohomologyProductFunctoriality
open HigherToposTheory.HomotopyCategorySheaves
open SSet.HomotopyCategory (homMk)
open MonObj

variable {C : Type u} [SmallCategory C]

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

private theorem doldKanObjZeroIso_hom_naturality {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]
    {K L : ChainComplex 𝒜 ℕ} (ψ : K ⟶ L) :
    (Abelian.DoldKan.Γ.map ψ).app (op ⦋0⦌) ≫ (doldKanObjZeroIso L).hom =
      (doldKanObjZeroIso K).hom ≫ ψ.f 0 := by
  rw [← cancel_epi (doldKanObjZeroIso K).inv, ← Category.assoc,
    ← doldKanObjZeroIso_inv_naturality ψ, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Explicit, strictly natural bijection `π₀ (doldKanSSet K) ≃ K.homology 0` for any
`K : ChainComplex AddCommGrpCat.{u} ℕ`. -/
private def doldKanPiZeroEquivHomologyZeroNatural (K : ChainComplex AddCommGrpCat.{u} ℕ) :
    SSet.π₀ (doldKanSSet K) ≃ K.homology 0 := by
  haveI : IsIso (K.iCycles 0) := inferInstance
  let S := AlgebraicTopology.DoldKan.Γ₀.splitting K
  let q : (Abelian.DoldKan.Γ.obj K) _⦋0⦌ ⟶ K.homology 0 :=
    (doldKanObjZeroIso K).hom ≫ inv (K.iCycles 0) ≫ K.homologyπ 0
  have hq_edge : (Abelian.DoldKan.Γ.obj K).δ (0 : Fin 2) ≫ q =
      (Abelian.DoldKan.Γ.obj K).δ (1 : Fin 2) ≫ q := by
    refine (S.isColimit (op ⦋1⦌)).hom_ext fun ⟨A⟩ ↦ ?_
    have hlen : A.1.unop.len ≤ 1 := SimplexCategory.len_le_of_epi A.e
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hlen with h0 | h1
    · have hA : A.1 = op ⦋0⦌ := by
        rcases A with ⟨⟨⟨k⟩⟩, _⟩; change k = 0 at h0; subst h0; rfl
      have he0 : 𝟙 ⦋0⦌ ≫ eqToHom (congrArg Opposite.unop hA).symm =
          (SimplexCategory.δ (0 : Fin 2)).op.unop ≫ A.e := by
        rw [Category.id_comp]; apply SimplexCategory.Hom.ext; ext i
        have hi := (A.e.toOrderHom ((SimplexCategory.δ (0 : Fin 2)).toOrderHom i)).isLt
        have hj := ((eqToHom (congrArg Opposite.unop hA).symm : ⦋0⦌ ⟶ A.1.unop).toOrderHom i).isLt
        omega
      have he1 : 𝟙 ⦋0⦌ ≫ eqToHom (congrArg Opposite.unop hA).symm =
          (SimplexCategory.δ (1 : Fin 2)).op.unop ≫ A.e := by
        rw [Category.id_comp]; apply SimplexCategory.Hom.ext; ext i
        have hi := (A.e.toOrderHom ((SimplexCategory.δ (1 : Fin 2)).toOrderHom i)).isLt
        have hj := ((eqToHom (congrArg Opposite.unop hA).symm : ⦋0⦌ ⟶ A.1.unop).toOrderHom i).isLt
        omega
      change ((S.cofan (op ⦋1⦌)).inj A ≫
          (AlgebraicTopology.DoldKan.Γ₀.obj K).map (SimplexCategory.δ (0 : Fin 2)).op) ≫ q =
        ((S.cofan (op ⦋1⦌)).inj A ≫
          (AlgebraicTopology.DoldKan.Γ₀.obj K).map (SimplexCategory.δ (1 : Fin 2)).op) ≫ q
      rw [AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand K A (SimplexCategory.δ (0 : Fin 2)).op he0,
        AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand K A (SimplexCategory.δ (1 : Fin 2)).op he1]
    · have hA : A = SimplicialObject.Splitting.IndexSet.id (op ⦋1⦌) := by
        rcases A with ⟨⟨⟨k⟩⟩, e, he⟩
        change k = 1 at h1; subst h1
        have he' : e = 𝟙 ⦋1⦌ := SimplexCategory.eq_id_of_epi e
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext he'))
      subst hA
      have he0 : 𝟙 ⦋0⦌ ≫ SimplexCategory.δ (0 : Fin 2) =
          (SimplexCategory.δ (0 : Fin 2)).op.unop ≫ (SimplicialObject.Splitting.IndexSet.id (op ⦋1⦌)).e := by
        change 𝟙 ⦋0⦌ ≫ SimplexCategory.δ (0 : Fin 2) = SimplexCategory.δ (0 : Fin 2) ≫ 𝟙 ⦋1⦌
        rw [Category.id_comp, Category.comp_id]
      have he1 : 𝟙 ⦋0⦌ ≫ SimplexCategory.δ (1 : Fin 2) =
          (SimplexCategory.δ (1 : Fin 2)).op.unop ≫ (SimplicialObject.Splitting.IndexSet.id (op ⦋1⦌)).e := by
        change 𝟙 ⦋0⦌ ≫ SimplexCategory.δ (1 : Fin 2) = SimplexCategory.δ (1 : Fin 2) ≫ 𝟙 ⦋1⦌
        rw [Category.id_comp, Category.comp_id]
      change ((S.cofan (op ⦋1⦌)).inj _ ≫
          (AlgebraicTopology.DoldKan.Γ₀.obj K).map (SimplexCategory.δ (0 : Fin 2)).op) ≫ q =
        ((S.cofan (op ⦋1⦌)).inj _ ≫
          (AlgebraicTopology.DoldKan.Γ₀.obj K).map (SimplexCategory.δ (1 : Fin 2)).op) ≫ q
      rw [AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand K _ (SimplexCategory.δ (0 : Fin 2)).op he0,
        AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand K _ (SimplexCategory.δ (1 : Fin 2)).op he1,
        AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono_δ₀,
        AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono_eq_zero K (SimplexCategory.δ (1 : Fin 2))
          (by intro h; have := congrArg SimplexCategory.len h; simp at this)
          (by intro h; exact absurd h.2 (by decide)),
        zero_comp, zero_comp]
      change K.d 1 0 ≫ ((doldKanObjZeroIso K).inv ≫ (doldKanObjZeroIso K).hom) ≫
        inv (K.iCycles 0) ≫ K.homologyπ 0 = 0
      rw [Iso.inv_hom_id, Category.id_comp]
      have hToCyc : K.d 1 0 ≫ inv (K.iCycles 0) = K.toCycles 1 0 := by
        rw [IsIso.comp_inv_eq, HomologicalComplex.toCycles_i]
      rw [← Category.assoc, hToCyc, HomologicalComplex.toCycles_comp_homologyπ]
  let toF : SSet.π₀ (doldKanSSet K) → K.homology 0 :=
    π₀.lift (fun v ↦ q v) (fun v₁ v₂ e ↦ by
      have h := ConcreteCategory.congr_hom hq_edge e.edge
      have htgt : ((Abelian.DoldKan.Γ.obj K).δ (0 : Fin 2)) e.edge = v₂ := e.tgt_eq
      have hsrc : ((Abelian.DoldKan.Γ.obj K).δ (1 : Fin 2)) e.edge = v₁ := e.src_eq
      change q (((Abelian.DoldKan.Γ.obj K).δ (0 : Fin 2)) e.edge) =
        q (((Abelian.DoldKan.Γ.obj K).δ (1 : Fin 2)) e.edge) at h
      rw [htgt, hsrc] at h
      exact h.symm)
  -- `toF` is surjective since `K.homologyπ 0` is epi in `AddCommGrpCat`:
  have hSurj : Function.Surjective toF := by
    intro y
    have hEpi : Epi (q : (Abelian.DoldKan.Γ.obj K) _⦋0⦌ ⟶ K.homology 0) := by
      dsimp only [q]; infer_instance
    obtain ⟨v, hv⟩ := (AddCommGrpCat.epi_iff_surjective q).1 hEpi y
    exact ⟨π₀.mk v, hv⟩
  -- `toF` is injective because if `q v₁ = q v₂`, then `v₂ - v₁ = (doldKanObjZeroIso K).inv (K.d 1 0 w)`,
  -- giving an explicit 1-simplex connecting `v₁` to `v₂`:
  have hInj : Function.Injective toF := by
    intro a b hab
    obtain ⟨v₁, rfl⟩ := π₀.mk_surjective a
    obtain ⟨v₂, rfl⟩ := π₀.mk_surjective b
    have hDiff : q (v₂ - v₁) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hab.symm
    let z : K.cycles 0 := (inv (K.iCycles 0)) ((doldKanObjZeroIso K).hom (v₂ - v₁))
    have hz : K.homologyπ 0 z = 0 := hDiff
    have hKer : ∃ w : K.X 1, K.toCycles 1 0 w = z := by
      let f := K.toCycles 1 0
      let eCok : K.homology 0 ≅ cokernel f :=
        IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel 1 0 (by simp))
          (colimit.isColimit (parallelPair f 0))
      have hπ : K.homologyπ 0 ≫ eCok.hom = cokernel.π f :=
        IsColimit.comp_coconePointUniqueUpToIso_hom
          (K.homologyIsCokernel 1 0 (by simp))
          (colimit.isColimit (parallelPair f 0)) WalkingParallelPair.one
      have hCokZ : cokernel.π f z = 0 := by
        rw [← hπ]; change eCok.hom (K.homologyπ 0 z) = 0; rw [hz, map_zero]
      have hMem : z ∈ LinearMap.range f.hom.toIntLinearMap := by
        have hRange : (AddCommGrpCat.cokernelIsoQuotient f).hom (cokernel.π f z) = 0 := by
          rw [hCokZ, map_zero]
        have hQuot : QuotientAddGroup.mk (s := f.hom.range) z = 0 := by
          simpa [AddCommGrpCat.cokernelIsoQuotient] using hRange
        exact (QuotientAddGroup.eq_zero_iff z).1 hQuot
      exact hMem
    obtain ⟨w, hw⟩ := hKer
    have hdw : K.d 1 0 w = (doldKanObjZeroIso K).hom (v₂ - v₁) := by
      have h1 := congrArg (K.iCycles 0) hw
      change (K.toCycles 1 0 ≫ K.iCycles 0) w = (inv (K.iCycles 0) ≫ K.iCycles 0) _ at h1
      rw [HomologicalComplex.toCycles_i, IsIso.inv_hom_id] at h1
      exact h1
    -- Construct 1-simplex `s = σ₀(v₁) + inj_id(w)` with `δ₁ s = v₁` and `δ₀ s = v₂`:
    let s1 : (Abelian.DoldKan.Γ.obj K) _⦋1⦌ := (Abelian.DoldKan.Γ.obj K).σ (0 : Fin 1) v₁
    let s2 : (Abelian.DoldKan.Γ.obj K) _⦋1⦌ :=
      (S.cofan (op ⦋1⦌)).inj (SimplicialObject.Splitting.IndexSet.id (op ⦋1⦌)) w
    let s : (Abelian.DoldKan.Γ.obj K) _⦋1⦌ := s1 + s2
    have hδ1 : (Abelian.DoldKan.Γ.obj K).δ (1 : Fin 2) s = v₁ := by
      dsimp only [s]
      rw [map_add]
      have h1 : (Abelian.DoldKan.Γ.obj K).δ (1 : Fin 2) ((Abelian.DoldKan.Γ.obj K).σ (0 : Fin 1) v₁) = v₁ :=
        ConcreteCategory.congr_hom ((Abelian.DoldKan.Γ.obj K).δ_comp_σ_succ (i := 0)) v₁
      have he1 : 𝟙 ⦋0⦌ ≫ SimplexCategory.δ (1 : Fin 2) =
          (SimplexCategory.δ (1 : Fin 2)).op.unop ≫ (SimplicialObject.Splitting.IndexSet.id (op ⦋1⦌)).e := by
        change 𝟙 ⦋0⦌ ≫ SimplexCategory.δ (1 : Fin 2) = SimplexCategory.δ (1 : Fin 2) ≫ 𝟙 ⦋1⦌
        rw [Category.id_comp, Category.comp_id]
      have h2 : (Abelian.DoldKan.Γ.obj K).δ (1 : Fin 2) s2 = 0 := by
        change ((S.cofan (op ⦋1⦌)).inj (SimplicialObject.Splitting.IndexSet.id (op ⦋1⦌)) ≫
          (AlgebraicTopology.DoldKan.Γ₀.obj K).map (SimplexCategory.δ (1 : Fin 2)).op) w = 0
        rw [AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand K _ (SimplexCategory.δ (1 : Fin 2)).op he1,
          AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono_eq_zero K (SimplexCategory.δ (1 : Fin 2))
            (by intro h; have := congrArg SimplexCategory.len h; simp at this)
            (by intro h; exact absurd h.2 (by decide)),
          zero_comp]
        rfl
      rw [h1, h2, add_zero]
    have hδ0 : (Abelian.DoldKan.Γ.obj K).δ (0 : Fin 2) s = v₂ := by
      dsimp only [s]
      rw [map_add]
      have h1 : (Abelian.DoldKan.Γ.obj K).δ (0 : Fin 2) ((Abelian.DoldKan.Γ.obj K).σ (0 : Fin 1) v₁) = v₁ :=
        ConcreteCategory.congr_hom ((Abelian.DoldKan.Γ.obj K).δ_comp_σ_self (i := 0)) v₁
      have he0 : 𝟙 ⦋0⦌ ≫ SimplexCategory.δ (0 : Fin 2) =
          (SimplexCategory.δ (0 : Fin 2)).op.unop ≫ (SimplicialObject.Splitting.IndexSet.id (op ⦋1⦌)).e := by
        change 𝟙 ⦋0⦌ ≫ SimplexCategory.δ (0 : Fin 2) = SimplexCategory.δ (0 : Fin 2) ≫ 𝟙 ⦋1⦌
        rw [Category.id_comp, Category.comp_id]
      have h2 : (Abelian.DoldKan.Γ.obj K).δ (0 : Fin 2) s2 = v₂ - v₁ := by
        change ((S.cofan (op ⦋1⦌)).inj (SimplicialObject.Splitting.IndexSet.id (op ⦋1⦌)) ≫
          (AlgebraicTopology.DoldKan.Γ₀.obj K).map (SimplexCategory.δ (0 : Fin 2)).op) w = v₂ - v₁
        rw [AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand K _ (SimplexCategory.δ (0 : Fin 2)).op he0,
          AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono_δ₀]
        change (doldKanObjZeroIso K).inv (K.d 1 0 w) = v₂ - v₁
        rw [hdw]
        exact ConcreteCategory.congr_hom (doldKanObjZeroIso K).hom_inv_id (v₂ - v₁)
      rw [h1, h2, add_sub_cancel]
    exact π₀.sound (Edge.mk (X := doldKanSSet K) s hδ1 hδ0)
  exact Equiv.ofBijective toF ⟨hInj, hSurj⟩

private theorem doldKanPiZeroEquivHomologyZeroNatural_naturality
    {K L : ChainComplex AddCommGrpCat.{u} ℕ} (ψ : K ⟶ L) (x : SSet.π₀ (doldKanSSet K)) :
    doldKanPiZeroEquivHomologyZeroNatural L (mapπ₀ (doldKanSSetMap ψ) x) =
      (HomologicalComplex.homologyMap ψ 0) (doldKanPiZeroEquivHomologyZeroNatural K x) := by
  obtain ⟨v, rfl⟩ := π₀.mk_surjective x
  rw [mapπ₀_mk]
  have : IsIso (K.iCycles 0) := inferInstance
  have : IsIso (L.iCycles 0) := inferInstance
  have hComm : (Abelian.DoldKan.Γ.map ψ).app (op ⦋0⦌) ≫
      (doldKanObjZeroIso L).hom ≫ inv (L.iCycles 0) ≫ L.homologyπ 0 =
      ((doldKanObjZeroIso K).hom ≫ inv (K.iCycles 0) ≫ K.homologyπ 0) ≫
        HomologicalComplex.homologyMap ψ 0 := by
    rw [← Category.assoc, doldKanObjZeroIso_hom_naturality ψ, Category.assoc, Category.assoc]
    congr 1
    have hCyc : ψ.f 0 ≫ inv (L.iCycles 0) = inv (K.iCycles 0) ≫ HomologicalComplex.cyclesMap ψ 0 := by
      rw [IsIso.comp_inv_eq, Category.assoc, HomologicalComplex.cyclesMap_i, IsIso.inv_hom_id_assoc]
    rw [← Category.assoc (ψ.f 0), hCyc, Category.assoc, ← HomologicalComplex.homologyπ_naturality,
      Category.assoc]
  exact ConcreteCategory.congr_hom hComm v

/-! ### Part 2: Natural `H_0(Γ₁(D_n(R))) ≅ H^n(Γ₁(R))` for ALL `n : ℕ` -/

private theorem preservesFiniteLimits_arbitrarySiteGlobalSections (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u}] :
    PreservesFiniteLimits (arbitrarySiteGlobalSectionsFunctor J) := by
  have : (Sheaf.Γ J AddCommGrpCat.{u}).IsRightAdjoint :=
    (constantSheafΓAdj J AddCommGrpCat.{u}).isRightAdjoint
  have : PreservesFiniteLimits (Sheaf.Γ J AddCommGrpCat.{u}) := inferInstance
  exact preservesFiniteLimits_of_natIso (arbitrarySiteGlobalSectionsIsoSheafGamma J).symm

/-- For ANY `n : ℕ` and any injective resolution `R : InjectiveResolution A`,
`H_0(Γ₁(truncatedResolutionChain R n)) ≅ H^n(Γ₁(R.cocomplex))`, naturally in cochain maps `φ`. -/
private def truncatedResolutionHomologyZeroIso (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u}] {A : Sheaf J AddCommGrpCat.{u}}
    (R : InjectiveResolution A) (n : ℕ) :
    letI := arbitrarySiteGlobalSectionsFunctor_additive J
    (((arbitrarySiteGlobalSectionsFunctor J).mapHomologicalComplex _).obj
      (truncatedResolutionChain R n)).homology 0 ≅
      (((arbitrarySiteGlobalSectionsFunctor J).mapHomologicalComplex _).obj
        R.cocomplex).homology n := by
  letI := arbitrarySiteGlobalSectionsFunctor_additive J
  haveI : PreservesFiniteLimits (arbitrarySiteGlobalSectionsFunctor J) :=
    preservesFiniteLimits_arbitrarySiteGlobalSections J
  let Γ₁ := arbitrarySiteGlobalSectionsFunctor J
  match n with
  | 0 =>
    let KD := (Γ₁.mapHomologicalComplex (ComplexShape.down ℕ)).obj (truncatedResolutionChain R 0)
    let KR := (Γ₁.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
    have hLimCyc : IsLimit (KernelFork.ofι (Γ₁.map (R.cocomplex.iCycles 0)) (by
        change Γ₁.map (R.cocomplex.iCycles 0) ≫ Γ₁.map (R.cocomplex.d 0 1) = 0
        rw [← Γ₁.map_comp, HomologicalComplex.iCycles_d, Γ₁.map_zero])) :=
      (Limits.isLimitMapConeForkEquiv Γ₁ _).1
        (isLimitOfPreserves Γ₁ (R.cocomplex.cyclesIsKernel 0 1 (by simp)))
    let eCyc : Γ₁.obj (R.cocomplex.cycles 0) ≅ KR.cycles 0 :=
      IsLimit.conePointUniqueUpToIso hLimCyc (KR.cyclesIsKernel 0 1 (by simp))
    haveI : IsIso (KD.iCycles 0) := inferInstance
    let eX0 : KD.X 0 ≅ KR.cycles 0 := eCyc
    have hZ_KD : IsZero (KD.X 1) := by
      change IsZero (Γ₁.obj ((truncatedResolutionChain R 0).X 1))
      exact Γ₁.map_isZero (isZero_zero (Sheaf J AddCommGrpCat.{u}))
    let eKD : KD.cycles 0 ≅ KD.homology 0 :=
      IsColimit.coconePointUniqueUpToIso (CokernelCofork.IsColimit.ofId _ (hZ_KD.eq_of_src _ _))
        (KD.homologyIsCokernel 1 0 (by simp))
    haveI : IsIso (KR.homologyπ 0) := inferInstance
    exact eKD.symm ≪≫ asIso (KD.iCycles 0) ≪≫ eX0 ≪≫ asIso (KR.homologyπ 0)
  | k + 1 =>
    let KD := (Γ₁.mapHomologicalComplex (ComplexShape.down ℕ)).obj (truncatedResolutionChain R (k + 1))
    let KR := (Γ₁.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
    have hLimCyc : IsLimit (KernelFork.ofι (Γ₁.map (R.cocomplex.iCycles (k + 1))) (by
        change Γ₁.map (R.cocomplex.iCycles (k + 1)) ≫ Γ₁.map (R.cocomplex.d (k + 1) (k + 2)) = 0
        rw [← Γ₁.map_comp, HomologicalComplex.iCycles_d, Γ₁.map_zero])) :=
      (Limits.isLimitMapConeForkEquiv Γ₁ _).1
        (isLimitOfPreserves Γ₁ (R.cocomplex.cyclesIsKernel (k + 1) (k + 2) (by simp)))
    let eCyc : Γ₁.obj (R.cocomplex.cycles (k + 1)) ≅ KR.cycles (k + 1) :=
      IsLimit.conePointUniqueUpToIso hLimCyc (KR.cyclesIsKernel (k + 1) (k + 2) (by simp))
    have heCyc_i : eCyc.hom ≫ KR.iCycles (k + 1) = Γ₁.map (R.cocomplex.iCycles (k + 1)) :=
      IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
    haveI : IsIso (KD.iCycles 0) := inferInstance
    let eX0 : KD.X 0 ≅ KR.cycles (k + 1) := eCyc
    have hX1 : truncatedResolutionObj R (k + 1) 1 = R.cocomplex.X k := by
      simp [truncatedResolutionObj]
    let eX1 : KD.X 1 ≅ KR.X k := eqToIso (congrArg Γ₁.obj hX1)
    have hSq : eX1.hom ≫ KR.toCycles k (k + 1) = KD.toCycles 1 0 ≫ (asIso (KD.iCycles 0)).hom ≫ eX0.hom := by
      rw [← cancel_mono (KR.iCycles (k + 1)), Category.assoc, HomologicalComplex.toCycles_i,
        Category.assoc, Category.assoc]
      dsimp only [eX0, eX1]
      rw [heCyc_i]
      have hKD_i : KD.toCycles 1 0 ≫ (asIso (KD.iCycles 0)).hom = KD.d 1 0 :=
        HomologicalComplex.toCycles_i KD 1 0
      rw [← Category.assoc (KD.toCycles 1 0), hKD_i]
      change eqToHom (congrArg Γ₁.obj hX1) ≫ Γ₁.map (R.cocomplex.d k (k + 1)) =
        Γ₁.map ((truncatedResolutionChain R (k + 1)).d 1 0) ≫ Γ₁.map (R.cocomplex.iCycles (k + 1))
      rw [← eqToHom_map, ← Γ₁.map_comp, ← Γ₁.map_comp]
      congr 1
      have hD10 : (truncatedResolutionChain R (k + 1)).d 1 0 ≫ R.cocomplex.iCycles (k + 1) =
          eqToHom hX1 ≫ R.cocomplex.d k (k + 1) := by
        rw [truncatedResolutionChain_d R (k + 1) 0]
        change truncatedResolutionD R (k + 1) 0 ≫ R.cocomplex.iCycles (k + 1) =
          eqToHom hX1 ≫ R.cocomplex.d k (k + 1)
        dsimp only [truncatedResolutionD]
        have h1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        simp only [h1, ↓reduceDIte, Category.assoc]
        exact congrArg (eqToHom hX1 ≫ ·) (HomologicalComplex.toCycles_i R.cocomplex k (k + 1))
      exact hD10.symm
    let cKD := KD.homologyIsCokernel 1 0 (by simp)
    let cKR := KR.homologyIsCokernel k (k + 1) (by simp)
    let cf1 := CokernelCofork.ofπ ((asIso (KD.iCycles 0)).hom ≫ eX0.hom ≫ KR.homologyπ (k + 1)) (by
      rw [← reassoc_of% hSq, HomologicalComplex.toCycles_comp_homologyπ, comp_zero])
    let cf2 := CokernelCofork.ofπ (eX0.inv ≫ (asIso (KD.iCycles 0)).inv ≫ KD.homologyπ 0) (by
      rw [← cancel_epi eX1.hom, comp_zero, ← Category.assoc, hSq, Category.assoc, Category.assoc,
        ← Category.assoc eX0.hom, Iso.hom_inv_id, Category.id_comp,
        ← Category.assoc (asIso (KD.iCycles 0)).hom, Iso.hom_inv_id, Category.id_comp,
        HomologicalComplex.toCycles_comp_homologyπ])
    exact
      { hom := cKD.desc cf1
        inv := cKR.desc cf2
        hom_inv_id := by
          refine Cofork.IsColimit.hom_ext cKD ?_
          change KD.homologyπ 0 ≫ cKD.desc cf1 ≫ cKR.desc cf2 = KD.homologyπ 0 ≫ 𝟙 _
          rw [Category.comp_id, ← Category.assoc]
          have h1 : KD.homologyπ 0 ≫ cKD.desc cf1 =
              (asIso (KD.iCycles 0)).hom ≫ eX0.hom ≫ KR.homologyπ (k + 1) :=
            cKD.fac cf1 WalkingParallelPair.one
          have h2 : KR.homologyπ (k + 1) ≫ cKR.desc cf2 =
              eX0.inv ≫ (asIso (KD.iCycles 0)).inv ≫ KD.homologyπ 0 :=
            cKR.fac cf2 WalkingParallelPair.one
          rw [h1, Category.assoc, Category.assoc, h2, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
        inv_hom_id := by
          refine Cofork.IsColimit.hom_ext cKR ?_
          change KR.homologyπ (k + 1) ≫ cKR.desc cf2 ≫ cKD.desc cf1 = KR.homologyπ (k + 1) ≫ 𝟙 _
          rw [Category.comp_id, ← Category.assoc]
          have h1 : KR.homologyπ (k + 1) ≫ cKR.desc cf2 =
              eX0.inv ≫ (asIso (KD.iCycles 0)).inv ≫ KD.homologyπ 0 :=
            cKR.fac cf2 WalkingParallelPair.one
          have h2 : KD.homologyπ 0 ≫ cKD.desc cf1 =
              (asIso (KD.iCycles 0)).hom ≫ eX0.hom ≫ KR.homologyπ (k + 1) :=
            cKD.fac cf1 WalkingParallelPair.one
          rw [h1, Category.assoc, Category.assoc, h2, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] }


private theorem truncatedResolutionHomologyZeroIso_naturality (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u}] {A B : Sheaf J AddCommGrpCat.{u}}
    (RA : InjectiveResolution A) (RB : InjectiveResolution B)
    (φ : RA.cocomplex ⟶ RB.cocomplex) (n : ℕ) :
    letI := arbitrarySiteGlobalSectionsFunctor_additive J
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.down ℕ) 0).map
        (((arbitrarySiteGlobalSectionsFunctor J).mapHomologicalComplex _).map
          (truncatedResolutionChainMap φ n)) ≫
      (truncatedResolutionHomologyZeroIso J RB n).hom =
    (truncatedResolutionHomologyZeroIso J RA n).hom ≫
      (HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) n).map
        (((arbitrarySiteGlobalSectionsFunctor J).mapHomologicalComplex _).map φ) := by
  let := arbitrarySiteGlobalSectionsFunctor_additive J
  have : PreservesFiniteLimits (arbitrarySiteGlobalSectionsFunctor J) :=
    preservesFiniteLimits_arbitrarySiteGlobalSections J
  let Γ₁ := arbitrarySiteGlobalSectionsFunctor J
  let KD_A := (Γ₁.mapHomologicalComplex (ComplexShape.down ℕ)).obj (truncatedResolutionChain RA n)
  let KD_B := (Γ₁.mapHomologicalComplex (ComplexShape.down ℕ)).obj (truncatedResolutionChain RB n)
  let KR_A := (Γ₁.mapHomologicalComplex (ComplexShape.up ℕ)).obj RA.cocomplex
  let KR_B := (Γ₁.mapHomologicalComplex (ComplexShape.up ℕ)).obj RB.cocomplex
  let ψD : KD_A ⟶ KD_B := (Γ₁.mapHomologicalComplex _).map (truncatedResolutionChainMap φ n)
  let ψR : KR_A ⟶ KR_B := (Γ₁.mapHomologicalComplex _).map φ
  -- Shared naturality of `eCyc : Γ₁(cycles n) ≅ KR.cycles n`:
  have hLimA : IsLimit (KernelFork.ofι (Γ₁.map (RA.cocomplex.iCycles n)) (by
      change Γ₁.map (RA.cocomplex.iCycles n) ≫ Γ₁.map (RA.cocomplex.d n (n + 1)) = 0
      rw [← Γ₁.map_comp, HomologicalComplex.iCycles_d, Γ₁.map_zero])) :=
    (Limits.isLimitMapConeForkEquiv Γ₁ _).1
      (isLimitOfPreserves Γ₁ (RA.cocomplex.cyclesIsKernel n (n + 1) (by simp)))
  have hLimB : IsLimit (KernelFork.ofι (Γ₁.map (RB.cocomplex.iCycles n)) (by
      change Γ₁.map (RB.cocomplex.iCycles n) ≫ Γ₁.map (RB.cocomplex.d n (n + 1)) = 0
      rw [← Γ₁.map_comp, HomologicalComplex.iCycles_d, Γ₁.map_zero])) :=
    (Limits.isLimitMapConeForkEquiv Γ₁ _).1
      (isLimitOfPreserves Γ₁ (RB.cocomplex.cyclesIsKernel n (n + 1) (by simp)))
  let eCycA : Γ₁.obj (RA.cocomplex.cycles n) ≅ KR_A.cycles n :=
    IsLimit.conePointUniqueUpToIso hLimA (KR_A.cyclesIsKernel n (n + 1) (by simp))
  let eCycB : Γ₁.obj (RB.cocomplex.cycles n) ≅ KR_B.cycles n :=
    IsLimit.conePointUniqueUpToIso hLimB (KR_B.cyclesIsKernel n (n + 1) (by simp))
  have hCycNat : Γ₁.map (HomologicalComplex.cyclesMap φ n) ≫ eCycB.hom =
      eCycA.hom ≫ HomologicalComplex.cyclesMap ψR n := by
    rw [← cancel_mono (KR_B.iCycles n), Category.assoc, Category.assoc]
    have hA : eCycA.hom ≫ KR_A.iCycles n = Γ₁.map (RA.cocomplex.iCycles n) :=
      IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
    have hB : eCycB.hom ≫ KR_B.iCycles n = Γ₁.map (RB.cocomplex.iCycles n) :=
      IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
    rw [hB, HomologicalComplex.cyclesMap_i, ← Category.assoc, hA]
    change Γ₁.map (HomologicalComplex.cyclesMap φ n) ≫ Γ₁.map (RB.cocomplex.iCycles n) =
      Γ₁.map (RA.cocomplex.iCycles n) ≫ Γ₁.map (φ.f n)
    rw [← Γ₁.map_comp, ← Γ₁.map_comp, HomologicalComplex.cyclesMap_i]
  -- Cancel the epimorphism `KD_A.homologyπ 0`:
  have : Epi (KD_A.homologyπ 0) := inferInstance
  rw [← cancel_epi (KD_A.homologyπ 0), ← Category.assoc, ← Category.assoc]
  have hHomD : KD_A.homologyπ 0 ≫
      (HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.down ℕ) 0).map ψD =
      HomologicalComplex.cyclesMap ψD 0 ≫ KD_B.homologyπ 0 :=
    HomologicalComplex.homologyπ_naturality ψD 0
  have hHomR : KR_A.homologyπ n ≫
      (HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) n).map ψR =
      HomologicalComplex.cyclesMap ψR n ≫ KR_B.homologyπ n :=
    HomologicalComplex.homologyπ_naturality ψR n
  have hCycD : HomologicalComplex.cyclesMap ψD 0 ≫ KD_B.iCycles 0 =
      KD_A.iCycles 0 ≫ Γ₁.map (HomologicalComplex.cyclesMap φ n) := by
    simp [ψD, truncatedResolutionChainMap]
  cases n with
  | zero =>
    have hZ_A : IsZero (KD_A.X 1) := Γ₁.map_isZero (isZero_zero (Sheaf J AddCommGrpCat.{u}))
    have hZ_B : IsZero (KD_B.X 1) := Γ₁.map_isZero (isZero_zero (Sheaf J AddCommGrpCat.{u}))
    have hFacA : KD_A.homologyπ 0 ≫ (truncatedResolutionHomologyZeroIso J RA 0).hom =
        KD_A.iCycles 0 ≫ eCycA.hom ≫ KR_A.homologyπ 0 := by
      dsimp only [truncatedResolutionHomologyZeroIso, Iso.trans_hom, Iso.symm_hom]
      have h1 : KD_A.homologyπ 0 ≫
          (IsColimit.coconePointUniqueUpToIso (CokernelCofork.IsColimit.ofId _ (hZ_A.eq_of_src _ _))
            (KD_A.homologyIsCokernel 1 0 (by simp))).inv = 𝟙 (KD_A.cycles 0) :=
        IsColimit.comp_coconePointUniqueUpToIso_inv
          (CokernelCofork.IsColimit.ofId _ (hZ_A.eq_of_src _ _))
          (KD_A.homologyIsCokernel 1 0 (by simp)) WalkingParallelPair.one
      rw [← Category.assoc, ← Category.assoc, h1, Category.id_comp]
      rfl
    have hFacB : KD_B.homologyπ 0 ≫ (truncatedResolutionHomologyZeroIso J RB 0).hom =
        KD_B.iCycles 0 ≫ eCycB.hom ≫ KR_B.homologyπ 0 := by
      dsimp only [truncatedResolutionHomologyZeroIso, Iso.trans_hom, Iso.symm_hom]
      have h1 : KD_B.homologyπ 0 ≫
          (IsColimit.coconePointUniqueUpToIso (CokernelCofork.IsColimit.ofId _ (hZ_B.eq_of_src _ _))
            (KD_B.homologyIsCokernel 1 0 (by simp))).inv = 𝟙 (KD_B.cycles 0) :=
        IsColimit.comp_coconePointUniqueUpToIso_inv
          (CokernelCofork.IsColimit.ofId _ (hZ_B.eq_of_src _ _))
          (KD_B.homologyIsCokernel 1 0 (by simp)) WalkingParallelPair.one
      rw [← Category.assoc, ← Category.assoc, h1, Category.id_comp]
      rfl
    rw [hHomD, Category.assoc, hFacB, hFacA, Category.assoc, Category.assoc, hHomR,
      ← Category.assoc (HomologicalComplex.cyclesMap ψD 0), hCycD, Category.assoc,
      ← Category.assoc (Γ₁.map _), hCycNat, Category.assoc]
  | succ k =>
    have hFacA : KD_A.homologyπ 0 ≫ (truncatedResolutionHomologyZeroIso J RA (k + 1)).hom =
        KD_A.iCycles 0 ≫ eCycA.hom ≫ KR_A.homologyπ (k + 1) :=
      (KD_A.homologyIsCokernel 1 0 (by simp)).fac _ WalkingParallelPair.one
    have hFacB : KD_B.homologyπ 0 ≫ (truncatedResolutionHomologyZeroIso J RB (k + 1)).hom =
        KD_B.iCycles 0 ≫ eCycB.hom ≫ KR_B.homologyπ (k + 1) :=
      (KD_B.homologyIsCokernel 1 0 (by simp)).fac _ WalkingParallelPair.one
    rw [hHomD, Category.assoc, hFacB, hFacA, Category.assoc, Category.assoc, hHomR,
      ← Category.assoc (HomologicalComplex.cyclesMap ψD 0), hCycD, Category.assoc,
      ← Category.assoc (Γ₁.map _), hCycNat, Category.assoc]

/-- Purely algebraic upgrade: if a `Type (u + 1)`-valued functor `F` preserving finite products
(specifically `abelianCohomologySetFunctor hX t n`) is naturally isomorphic to `H ⋙ forget CommGrpCat`
for a `CommGrpCat.{u + 1}`-valued functor `H`, then `abelianCohomologyCommGrpFunctor hX t n ≅ H`. -/
private def commGrpFunctorIsoOfUnderlyingSetIso
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (t : X _⦋0⦌) (n : ℕ)
    (H : CommGrp (discreteObjectsCategory X) ⥤ CommGrpCat.{u + 1})
    (e : letI := hX.connectivityAmbient.quasicategory
      abelianCohomologySetFunctor hX t n ≅ H ⋙ forget CommGrpCat.{u + 1}) :
    abelianCohomologyCommGrpFunctor hX t n ≅ H := by
  let := hX.connectivityAmbient.quasicategory
  have : PreservesFiniteProducts (abelianCohomologySetFunctor hX t n) :=
    preservesFiniteProducts_abelianCohomologySetFunctor hX t n
  let F := abelianCohomologySetFunctor hX t n
  let G := H ⋙ forget CommGrpCat.{u + 1}
  have : PreservesFiniteProducts G :=
    ⟨fun _ ↦ Limits.preservesLimitsOfShape_of_natIso e⟩
  letI : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
  letI : G.Monoidal := Functor.Monoidal.ofChosenFiniteProducts G
  -- Step 1: `e.hom` intertwines the chosen-finite-product lax monoidal maps `μ F` and `μ G`.
  have hμ (A : CommGrp (discreteObjectsCategory X))
      (x y : abelianCohomologySet hX t n A) :
      e.hom.app (A ⊗ A) (Functor.LaxMonoidal.μ F A A (x, y)) =
        Functor.LaxMonoidal.μ G A A (e.hom.app A x, e.hom.app A y) := by
    let : PreservesLimit (pair A A) G := inferInstance
    let c : BinaryFan (G.obj A) (G.obj A) := BinaryFan.mk (G.map (fst A A)) (G.map (snd A A))
    have hc : IsLimit c :=
      (Limits.isLimitMapConeBinaryFanEquiv G (fst A A) (snd A A)).1
        (isLimitOfPreserves G (tensorProductIsBinaryProduct A A))
    have hEqFun :
        (TypeCat.ofHom (fun _ : PUnit.{u + 2} ↦
          e.hom.app (A ⊗ A) (Functor.LaxMonoidal.μ F A A (x, y))) :
            PUnit.{u + 2} ⟶ G.obj (A ⊗ A)) =
        (TypeCat.ofHom (fun _ : PUnit.{u + 2} ↦
          Functor.LaxMonoidal.μ G A A (e.hom.app A x, e.hom.app A y)) :
            PUnit.{u + 2} ⟶ G.obj (A ⊗ A)) := by
      refine BinaryFan.IsLimit.hom_ext hc ?_ ?_
      · ext _
        change G.map (fst A A) (e.hom.app (A ⊗ A) (Functor.LaxMonoidal.μ F A A (x, y))) =
          G.map (fst A A) (Functor.LaxMonoidal.μ G A A (e.hom.app A x, e.hom.app A y))
        have hnat := ConcreteCategory.congr_hom (e.hom.naturality (fst A A))
          (Functor.LaxMonoidal.μ F A A (x, y))
        dsimp only [types_comp_apply] at hnat
        rw [← hnat]
        have hF : F.map (fst A A) (Functor.LaxMonoidal.μ F A A (x, y)) = x :=
          congrArg (fun u : F.obj A ⊗ F.obj A ⟶ F.obj A ↦ u (x, y))
            (Functor.Monoidal.μ_fst F A A)
        have hG : G.map (fst A A) (Functor.LaxMonoidal.μ G A A (e.hom.app A x, e.hom.app A y)) =
            e.hom.app A x :=
          congrArg (fun u : G.obj A ⊗ G.obj A ⟶ G.obj A ↦ u (e.hom.app A x, e.hom.app A y))
            (Functor.Monoidal.μ_fst G A A)
        rw [hF, hG]
      · ext _
        change G.map (snd A A) (e.hom.app (A ⊗ A) (Functor.LaxMonoidal.μ F A A (x, y))) =
          G.map (snd A A) (Functor.LaxMonoidal.μ G A A (e.hom.app A x, e.hom.app A y))
        have hnat := ConcreteCategory.congr_hom (e.hom.naturality (snd A A))
          (Functor.LaxMonoidal.μ F A A (x, y))
        dsimp only [types_comp_apply] at hnat
        rw [← hnat]
        have hF : F.map (snd A A) (Functor.LaxMonoidal.μ F A A (x, y)) = y :=
          congrArg (fun u : F.obj A ⊗ F.obj A ⟶ F.obj A ↦ u (x, y))
            (Functor.Monoidal.μ_snd F A A)
        have hG : G.map (snd A A) (Functor.LaxMonoidal.μ G A A (e.hom.app A x, e.hom.app A y)) =
            e.hom.app A y :=
          congrArg (fun u : G.obj A ⊗ G.obj A ⟶ G.obj A ↦ u (e.hom.app A x, e.hom.app A y))
            (Functor.Monoidal.μ_snd G A A)
        rw [hF, hG]
    exact ConcreteCategory.congr_hom hEqFun PUnit.unit
  -- Step 2: For any `A`, `G.map μ[A] (μ G A A (a, b)) = a * b` in the `CommGroup` `H.obj A`!
  have hGmul (A : CommGrp (discreteObjectsCategory X)) (a b : H.obj A) :
      G.map (@MonObj.mul _ _ _ A (commGrpGrpObj A).toMonObj)
        (Functor.LaxMonoidal.μ G A A (a, b)) = a * b := by
    let : PreservesLimit (pair A A) G := inferInstance
    let c : BinaryFan (G.obj A) (G.obj A) := BinaryFan.mk (G.map (fst A A)) (G.map (snd A A))
    have hc : IsLimit c :=
      (Limits.isLimitMapConeBinaryFanEquiv G (fst A A) (snd A A)).1
        (isLimitOfPreserves G (tensorProductIsBinaryProduct A A))
    -- Zero morphism `zA : A ⟶ A` factoring through `𝟙_ (CommGrp (Disc X))`:
    let tA : A ⟶ 𝟙_ (CommGrp (discreteObjectsCategory X)) := toUnit A
    let uA : 𝟙_ (CommGrp (discreteObjectsCategory X)) ⟶ A :=
      @MonObj.one _ _ _ A (commGrpGrpObj A).toMonObj
    let zA : A ⟶ A := tA ≫ uA
    have hSub1 : Subsingleton (H.obj (𝟙_ (CommGrp (discreteObjectsCategory X)))) := by
      let : PreservesLimit (Functor.empty.{0} _) G := inferInstance
      have hTerm : IsTerminal (G.obj (𝟙_ (CommGrp (discreteObjectsCategory X)))) :=
        IsTerminal.isTerminalObj G _ isTerminalTensorUnit
      refine ⟨fun p q ↦ ?_⟩
      have hEq : (TypeCat.ofHom (fun _ : PUnit.{u + 2} ↦ p) :
          PUnit.{u + 2} ⟶ G.obj (𝟙_ (CommGrp (discreteObjectsCategory X)))) =
          (TypeCat.ofHom (fun _ : PUnit.{u + 2} ↦ q)) := hTerm.hom_ext _ _
      exact ConcreteCategory.congr_hom hEq PUnit.unit
    have hHz (v : H.obj A) : H.map zA v = 1 := by
      dsimp only [zA]
      rw [H.map_comp]
      change H.map uA (H.map tA v) = 1
      rw [hSub1.elim (H.map tA v) 1, map_one]
    let inl : A ⟶ A ⊗ A := CartesianMonoidalCategory.lift (𝟙 A) zA
    let inr : A ⟶ A ⊗ A := CartesianMonoidalCategory.lift zA (𝟙 A)
    let mulA : A ⊗ A ⟶ A := @MonObj.mul _ _ _ A (commGrpGrpObj A).toMonObj
    have hinl_mul : inl ≫ mulA = 𝟙 A := by
      apply CommGrp.hom_ext
      change CartesianMonoidalCategory.lift (𝟙 A.X) (toUnit A.X ≫ η[A.X]) ≫ μ[A.X] = 𝟙 A.X
      have hLift : CartesianMonoidalCategory.lift (𝟙 A.X) (toUnit A.X ≫ η[A.X]) =
          (ρ_ A.X).inv ≫ (A.X ◁ η[A.X]) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp
      rw [hLift, Category.assoc, MonObj.mul_one, Iso.inv_hom_id]
    have hinr_mul : inr ≫ mulA = 𝟙 A := by
      apply CommGrp.hom_ext
      change CartesianMonoidalCategory.lift (toUnit A.X ≫ η[A.X]) (𝟙 A.X) ≫ μ[A.X] = 𝟙 A.X
      have hLift : CartesianMonoidalCategory.lift (toUnit A.X ≫ η[A.X]) (𝟙 A.X) =
          (λ_ A.X).inv ≫ (η[A.X] ▷ A.X) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp
      rw [hLift, Category.assoc, MonObj.one_mul, Iso.inv_hom_id]
    -- Show `Functor.LaxMonoidal.μ G A A (a, b) = H.map inl a * H.map inr b` via `BinaryFan.IsLimit`:
    have hPair : Functor.LaxMonoidal.μ G A A (a, b) = H.map inl a * H.map inr b := by
      have hEqFun :
          (TypeCat.ofHom (fun _ : PUnit.{u + 2} ↦ Functor.LaxMonoidal.μ G A A (a, b)) :
              PUnit.{u + 2} ⟶ G.obj (A ⊗ A)) =
          (TypeCat.ofHom (fun _ : PUnit.{u + 2} ↦ H.map inl a * H.map inr b) :
              PUnit.{u + 2} ⟶ G.obj (A ⊗ A)) := by
        refine BinaryFan.IsLimit.hom_ext hc ?_ ?_
        · ext _
          change G.map (fst A A) (Functor.LaxMonoidal.μ G A A (a, b)) =
            H.map (fst A A) (H.map inl a * H.map inr b)
          have hL : G.map (fst A A) (Functor.LaxMonoidal.μ G A A (a, b)) = a :=
            congrArg (fun u : G.obj A ⊗ G.obj A ⟶ G.obj A ↦ u (a, b))
              (Functor.Monoidal.μ_fst G A A)
          rw [hL, map_mul]
          have h1 : H.map (fst A A) (H.map inl a) = a := by
            change (H.map inl ≫ H.map (fst A A)) a = a
            rw [← H.map_comp, lift_fst, H.map_id]; rfl
          have h2 : H.map (fst A A) (H.map inr b) = 1 := by
            change (H.map inr ≫ H.map (fst A A)) b = 1
            rw [← H.map_comp, lift_fst]; exact hHz b
          rw [h1, h2, _root_.mul_one]
        · ext _
          change G.map (snd A A) (Functor.LaxMonoidal.μ G A A (a, b)) =
            H.map (snd A A) (H.map inl a * H.map inr b)
          have hL : G.map (snd A A) (Functor.LaxMonoidal.μ G A A (a, b)) = b :=
            congrArg (fun u : G.obj A ⊗ G.obj A ⟶ G.obj A ↦ u (a, b))
              (Functor.Monoidal.μ_snd G A A)
          rw [hL, map_mul]
          have h1 : H.map (snd A A) (H.map inl a) = 1 := by
            change (H.map inl ≫ H.map (snd A A)) a = 1
            rw [← H.map_comp, lift_snd]; exact hHz a
          have h2 : H.map (snd A A) (H.map inr b) = b := by
            change (H.map inr ≫ H.map (snd A A)) b = b
            rw [← H.map_comp, lift_snd, H.map_id]; rfl
          rw [h1, h2, _root_.one_mul]
      exact ConcreteCategory.congr_hom hEqFun PUnit.unit
    change H.map mulA (Functor.LaxMonoidal.μ G A A (a, b)) = a * b
    rw [hPair, map_mul]
    have h1 : H.map mulA (H.map inl a) = a := by
      change (H.map inl ≫ H.map mulA) a = a
      rw [← H.map_comp, hinl_mul, H.map_id]; rfl
    have h2 : H.map mulA (H.map inr b) = b := by
      change (H.map inr ≫ H.map mulA) b = b
      rw [← H.map_comp, hinr_mul, H.map_id]; rfl
    rw [h1, h2]
  -- Step 3: Assemble the natural `CommGrpCat` isomorphism!
  have hmul (A : CommGrp (discreteObjectsCategory X)) (x y : abelianCohomologySet hX t n A) :
      letI : CommGroup (abelianCohomologySet hX t n A) := abelianCohomologyCommGroup hX t n A
      e.hom.app A (x * y) = e.hom.app A x * e.hom.app A y := by
    change e.hom.app A (F.map (@MonObj.mul _ _ _ A (commGrpGrpObj A).toMonObj)
        (Functor.LaxMonoidal.μ F A A (x, y))) =
      e.hom.app A x * e.hom.app A y
    have hnat := ConcreteCategory.congr_hom
      (e.hom.naturality (@MonObj.mul _ _ _ A (commGrpGrpObj A).toMonObj))
      (Functor.LaxMonoidal.μ F A A (x, y))
    dsimp only [types_comp_apply] at hnat
    rw [hnat, hμ, hGmul]
  refine NatIso.ofComponents (fun A ↦ ?_) (fun {A B} f ↦ ?_)
  · letI := abelianCohomologyCommGroup hX t n A
    let φ : abelianCohomologySet hX t n A ≃* H.obj A :=
      { toFun := e.hom.app A
        invFun := e.inv.app A
        left_inv := fun x ↦ congrFun (congrArg (fun τ ↦ τ.app A) e.hom_inv_id) x
        right_inv := fun y ↦ congrFun (congrArg (fun τ ↦ τ.app A) e.inv_hom_id) y
        map_mul' := hmul A }
    exact
      { hom := CommGrpCat.ofHom φ.toMonoidHom
        inv := CommGrpCat.ofHom φ.symm.toMonoidHom
        hom_inv_id := by ext x; exact φ.symm_apply_apply x
        inv_hom_id := by ext y; exact φ.apply_symm_apply y }
  · ext x
    exact ConcreteCategory.congr_hom (e.hom.naturality f) x

-- Fresh check Parts 1-3.

end Sec5Core


section Sec5GlueScope

open HigherToposTheory.CohomologyProductFunctoriality
open HigherToposTheory.HomotopyCategorySheaves
open SSet.HomotopyCategory (homMk)
open MonObj

/-! ### Section 4E: Instantiation of the Global Loop and Eilenberg–MacLane Bridges -/

section BridgeInstantiations

variable {C : Type u} [SmallCategory C]

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

/-- `siteSheafEdge` has the same underlying 1-simplex in `presheaves (nerve C)` as `θ(strictBifibrantEdge)`. -/
private theorem siteSheafEdge_ι (J : GrothendieckTopology C)
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {F G : Cᵒᵖ ⥤ SSet.{u}} (hF : BifibrantFor I F) (hG : BifibrantFor I G)
    (hF_sh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I F hF) ∈
      (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌))
    (hG_sh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I G hG) ∈
      (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌))
    (f : F ⟶ G) :
    ((siteSheafEdge J I hIcof hIw hF hG hF_sh hG_sh f).map (sheavesOnSite (nerveTopology J)).ι).edge =
      ((strictBifibrantEdge I hF hG f).map (injectivePresheafComparison C I hIcof hIw)).edge :=
  rfl

/-- Naturality of `simplicialPresheafMappingSpaceConstantDoldKanIso` in the chain complex `K`. -/
private theorem simplicialPresheafMappingSpaceConstantDoldKanIso_naturality_right
    (P : Cᵒᵖ ⥤ Type u)
    {K L : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ} (φ : K ⟶ L) :
    letI := discretePresheafSectionsFunctor_additive P
    eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) (doldKanPresheafMap φ) ≫
        (simplicialPresheafMappingSpaceConstantDoldKanIso P L).hom =
      (simplicialPresheafMappingSpaceConstantDoldKanIso P K).hom ≫
        doldKanSSetMap (((discretePresheafSectionsFunctor P).mapHomologicalComplex _).map φ) := by
  let := discretePresheafSectionsFunctor_additive P
  apply SSet.hom_ext; intro Δ; apply ConcreteCategory.hom_ext; intro β
  have hNat := additiveFunctorMapDoldKanΓIso_naturality (discretePresheafSectionsFunctor P) φ Δ
  exact ConcreteCategory.congr_hom hNat
    { app := fun c x ↦ (β.app c).app Δ (x, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 Δ.unop))
      naturality := fun {c d} f x ↦
        (ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality f) Δ)
          ((x, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 Δ.unop)) :
            P.obj c × (SSet.stdSimplex.obj Δ.unop).obj Δ)).symm }

/-- Canonical isomorphism `terminalSimplicialPresheaf C ≅ constantSimplicialPresheaf (terminalPresheaf C)`. -/
private def terminalSimplicialPresheafIsoConstant (C : Type u) [SmallCategory C] :
    terminalSimplicialPresheaf C ≅ constantSimplicialPresheaf (terminalPresheaf C) :=
  NatIso.ofComponents
    (fun _ ↦ NatIso.ofComponents
      (fun n ↦ Equiv.toIso
        { toFun := fun _ ↦ PUnit.unit
          invFun := fun _ ↦ stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0)
          left_inv := fun x ↦ stdSimplex.objEquiv.injective (by
            apply SimplexCategory.Hom.ext; ext i
            exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))
          right_inv := fun _ ↦ rfl })
      (fun _ ↦ by ext _; rfl))
    (fun _ ↦ by apply SSet.hom_ext; intro n; ext _; rfl)

/-- `strictPathMap` preserves identities. -/
private theorem strictPathMap_id (F : Cᵒᵖ ⥤ SSet.{u}) (z : terminalSimplicialPresheaf C ⟶ F) :
    strictPathMap (𝟙 F) (Category.comp_id z) = 𝟙 (strictPathSpace F z) := by
  apply pullback.hom_ext
  · dsimp only [strictPathMap]
    rw [pullback.lift_fst, Category.id_comp]
    have hId : Functor.whiskerRight (𝟙 F) (MonoidalClosed.internalHom.obj (op (Δ[1] : SSet.{u}))) =
        𝟙 _ := by
      apply NatTrans.ext; funext c
      exact (MonoidalClosed.internalHom.obj (op (Δ[1] : SSet.{u}))).map_id (F.obj c)
    rw [hId, Category.comp_id]
  · dsimp only [strictPathMap]
    rw [pullback.lift_snd, Category.id_comp]

/-- `strictPathMap` preserves compositions. -/
private theorem strictPathMap_comp {F G H : Cᵒᵖ ⥤ SSet.{u}}
    {zF : terminalSimplicialPresheaf C ⟶ F} {zG : terminalSimplicialPresheaf C ⟶ G}
    {zH : terminalSimplicialPresheaf C ⟶ H}
    (f : F ⟶ G) (hf : zF ≫ f = zG) (g : G ⟶ H) (hg : zG ≫ g = zH) :
    strictPathMap (f ≫ g) (by rw [← Category.assoc, hf, hg]) =
      strictPathMap f hf ≫ strictPathMap g hg := by
  apply pullback.hom_ext
  · dsimp only [strictPathMap]
    rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
      Functor.whiskerRight_comp, Category.assoc]
  · dsimp only [strictPathMap]
    rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]

/-- `doldKanResolutionLoopMap` preserves the canonical zero basepoint. -/
private theorem doldKanResolutionLoopMap_zero (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u}]
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A) (n : ℕ) :
    doldKanPresheafZeroMap _ ≫ doldKanResolutionLoopMap J R n =
      strictLoopBasepoint (doldKanResolutionPresheaf J R (n + 1)) (doldKanPresheafZeroMap _) := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · dsimp only [doldKanResolutionLoopMap, strictLoopBasepoint, strictPathConst]
      simp only [Category.assoc, pullback.lift_fst]
      apply NatTrans.ext; funext c
      have hCurry : ∀ {α β : (Δ[0] : SSet.{u}) ⟶
          (ihom (Δ[1] : SSet.{u})).obj ((doldKanResolutionPresheaf J R (n + 1)).obj c)},
          MonoidalClosed.uncurry α = MonoidalClosed.uncurry β → α = β := by
        intro α β h
        rw [← MonoidalClosed.curry_uncurry α, h, MonoidalClosed.curry_uncurry]
      apply hCurry
      change MonoidalClosed.uncurry
          ((doldKanPresheafZeroMap _).app c ≫
            doldKanLoopInclAt (truncatedResolutionLoopShift J R n) c ≫
              decalageToIhom ((doldKanResolutionPresheaf J R (n + 1)).obj c)
                (0 : (((Abelian.DoldKan.Γ.obj (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
                  (truncatedResolutionChain R (n + 1)))).obj (op ⦋0⦌)).obj c : Type u))) =
        MonoidalClosed.uncurry
          ((doldKanPresheafZeroMap _).app c ≫
            constPathMapSSet ((doldKanResolutionPresheaf J R (n + 1)).obj c))
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_natural_left]
      dsimp only [decalageToIhom, constPathMapSSet]
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      apply SSet.hom_ext; intro m; rcases m with ⟨⟨k⟩⟩; ext ⟨t, u⟩
      let L := ((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
        (truncatedResolutionChain R (n + 1))
      let K := ((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
        (truncatedResolutionChain R n)
      let S := truncatedResolutionLoopShift J R n
      have h0K : (((Abelian.DoldKan.Γ.obj K).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op).app c) 0 = 0 :=
        map_zero _
      have h0L : (((Abelian.DoldKan.Γ.obj L).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op).app c) 0 = 0 :=
        map_zero _
      have hShift0 : ((doldKanLoopShiftComp S k).app c) 0 = 0 := map_zero _
      have hAlpha0 : (((Abelian.DoldKan.Γ.obj L).map (decalageAlpha t).op).app c) 0 = 0 := map_zero _
      change (((Abelian.DoldKan.Γ.obj L).map (decalageAlpha t).op).app c)
          (((doldKanLoopShiftComp S k).app c)
            ((((Abelian.DoldKan.Γ.obj K).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op).app c) 0)) =
        (((Abelian.DoldKan.Γ.obj L).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op).app c) 0
      rw [h0K, hShift0, hAlpha0, h0L]
    · exact (isTerminal_terminalSimplicialPresheaf (C := C)).hom_ext _ _
  · exact (isTerminal_terminalSimplicialPresheaf (C := C)).hom_ext _ _

/-- `w_path` preserves the canonical zero basepoint. -/
private theorem w_path_zero (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} (R : InjectiveResolution A) (n : ℕ)
    {Ff : Cᵒᵖ ⥤ SSet.{u}} (j : doldKanResolutionPresheaf J R (n + 1) ⟶ Ff) :
    doldKanPresheafZeroMap _ ≫ w_path J R n j =
      strictLoopBasepoint Ff (doldKanPresheafZeroMap _ ≫ j) := by
  dsimp only [w_path]
  rw [← Category.assoc, doldKanResolutionLoopMap_zero, strictLoopBasepoint_comp_strictLoopMap]

/-- Functor `SquarePoset.{u} ⥤ Fin2Cat.{u} × Fin2Cat.{u}` identifying the two pullback-square
indexing shapes. -/
private def squarePosetToFin2Prod : SquarePoset.{u} ⥤ Fin2Cat.{u} × Fin2Cat.{u} where
  obj x := (Fin2Cat.ofFin x.down.1, Fin2Cat.ofFin x.down.2)
  map {x y} f :=
    (ULift.up ⟨(Fin2Cat.le_iff_toFin _ _).2 (by
        rw [Fin2Cat.toFin_ofFin, Fin2Cat.toFin_ofFin]
        exact (ULift.up_le.{u, 0}.1 (leOfHom f)).1)⟩,
     ULift.up ⟨(Fin2Cat.le_iff_toFin _ _).2 (by
        rw [Fin2Cat.toFin_ofFin, Fin2Cat.toFin_ofFin]
        exact (ULift.up_le.{u, 0}.1 (leOfHom f)).2)⟩)

/-- Simplicial map `UL(nerve SquarePoset.{u}) ⟶ nerve (Fin2Cat.{u} × Fin2Cat.{u})`. -/
private def uliftNerveSquareToFin2Prod :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve SquarePoset.{u}) ⟶
      nerve (Fin2Cat.{u} × Fin2Cat.{u}) where
  app n := TypeCat.ofHom fun x ↦ x.down ⋙ squarePosetToFin2Prod
  naturality _ _ _ := by ext _; rfl

/-- Comparison of the `Fin2Cat × Fin2Cat` nerve pullback square with `strictBifibrantSquareDiagram`. -/
private theorem strictBifibrantSquareFin2_eq
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    {P A B S : Cᵒᵖ ⥤ SSet.{u}}
    (hP : BifibrantFor I P) (hA : BifibrantFor I A) (hB : BifibrantFor I B) (hS : BifibrantFor I S)
    {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S} (hw : fst ≫ f = snd ≫ g) :
    (deltaOneIsoNerveFin2Cat.hom ⊗ₘ deltaOneIsoNerveFin2Cat.hom) ≫
        (nerveProdIso Fin2Cat.{u} Fin2Cat.{u}).inv ≫
        strictBifibrantNerveLarge I (squareFunctorLarge hw)
          (squareFunctorLarge_bifibrant I hP hA hB hS hw) =
      squareIsoNerve.hom ≫ squareNerveLift ≫
        strictBifibrantNerve I (strictBifibrantSquareDiagram hw)
          (strictBifibrantSquareDiagram_bifibrant I hP hA hB hS hw) := by
  have hFun : squarePosetToFin2Prod ⋙ squareFunctorLarge hw = strictBifibrantSquareDiagram hw := by
    refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun {x y} h ↦ ?_)
    · rcases x with ⟨⟨i, j⟩⟩
      fin_cases i <;> fin_cases j <;> rfl
    · rcases x with ⟨⟨i₁, j₁⟩⟩; rcases y with ⟨⟨i₂, j₂⟩⟩
      have h1 : i₁ ≤ i₂ := (ULift.up_le.{u, 0}.1 (leOfHom h)).1
      have h2 : j₁ ≤ j₂ := (ULift.up_le.{u, 0}.1 (leOfHom h)).2
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
        first | (exfalso; exact absurd h1 (by decide))
              | (exfalso; exact absurd h2 (by decide))
              | (simp only [Functor.comp_map, squarePosetToFin2Prod, Fin2Cat.ofFin,
                  squareFunctorLarge, strictBifibrantSquareDiagram, squarePosetDiagram,
                  eqToHom_refl, Category.id_comp, Category.comp_id];
                 rfl)
  have hNerve :
      (deltaOneIsoNerveFin2Cat.hom ⊗ₘ deltaOneIsoNerveFin2Cat.hom) ≫
        (nerveProdIso Fin2Cat.{u} Fin2Cat.{u}).inv =
      squareIsoNerve.hom ≫ squareNerveLift ≫ uliftNerveSquareToFin2Prod := by
    apply SSet.hom_ext; intro n; ext ⟨a, b⟩
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    ext <;> rfl
  rw [← Category.assoc, hNerve, Category.assoc, Category.assoc]
  congr 1; congr 1
  have hCmp : ∀ {D₁ D₂ : SquarePoset.{u} ⥤ Cᵒᵖ ⥤ SSet.{u}}
      (h₁ : ∀ x, BifibrantFor I (D₁.obj x)) (h₂ : ∀ x, BifibrantFor I (D₂.obj x)),
      D₁ = D₂ → strictBifibrantNerve I D₁ h₁ = strictBifibrantNerve I D₂ h₂ := by
    rintro D₁ _ h₁ h₂ rfl; rfl
  have hLarge : uliftNerveSquareToFin2Prod ≫
      strictBifibrantNerveLarge I (squareFunctorLarge hw)
        (squareFunctorLarge_bifibrant I hP hA hB hS hw) =
      strictBifibrantNerve I (squarePosetToFin2Prod ⋙ squareFunctorLarge hw)
        (fun x ↦ squareFunctorLarge_bifibrant I hP hA hB hS hw (squarePosetToFin2Prod.obj x)) := by
    apply SSet.hom_ext; intro n; ext x
    rfl
  exact hLarge.trans (hCmp _ _ hFun)

/-- Concrete instantiation of `StrictLoopData` from Sections 4B and 4D Part 1. -/
private def mkStrictLoopData (J : GrothendieckTopology C)
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) :
    StrictLoopData J I hIcof hIw where
  hTermBif := bifibrantFor_terminalSimplicialPresheaf I hIcof
  hTermSh := mem_sheavesOnSite_terminalSimplicialPresheaf J I hIcof hIw
  hTermFin := isFinal_siteTerminalVertex J I hIcof hIw
  pathSpace := strictPathSpace
  loopSpace := strictLoopSpace
  pathEval0 := strictPathEval0
  pathToTerm := strictPathToTerminal
  pathConst := strictPathConst
  loopFst F z := pullback.fst (strictPathEval0 F z) z
  loopSnd F z := pullback.snd (strictPathEval0 F z) z
  loopBase := strictLoopBasepoint
  pathMap f hf := strictPathMap f hf
  loopMap f hf := strictLoopMap f hf
  pathMap_id := strictPathMap_id
  pathMap_comp := strictPathMap_comp
  loopMap_id := strictLoopMap_id
  loopMap_comp := strictLoopMap_comp
  pathConst_eval0 := strictPathConst_eval0
  pathConst_toTerm := strictPathConst_toTerminal
  loopBase_fst F z := pullback.lift_fst _ _ _
  loopBase_snd F z := pullback.lift_snd _ _ _
  loopSq_comm F z := pullback.condition
  pathMap_eval0 := strictPathMap_eval0
  pathMap_const := strictPathConst_comp_strictPathMap
  loopMap_fst _ _ := pullback.lift_fst _ _ _
  loopMap_snd _ _ := pullback.lift_snd _ _ _
  loopMap_base := strictLoopBasepoint_comp_strictLoopMap
  hPathBif hF z := bifibrantFor_strictPathSpace I hIcof hIw hF z
  hLoopBif hF z := bifibrantFor_strictLoopSpace I hIcof hIw hF z
  hPathToTermWeq hF z := diagramWeakEquivalences_strictPathToTerminal I hIcof hIw hF z
  hLoopPullback _ z := (IsPullback.of_hasPullback (strictPathEval0 _ z) z).flip
  hPathEval0Fib hF z := fibration_strictPathEval0 I hIcof hIw hF z
  hStrictPullbackSquare {P A B S} hP hA hB hS {fst snd f g} hpb hg := by
    have hEq := congrArg (· ≫ injectivePresheafComparison C I hIcof hIw)
      (strictBifibrantSquareFin2_eq I hP hA hB hS hpb.w)
    have hPb := isPullbackSquare_strictBifibrantSquareP I hIcof hIw hP hA hB hS hpb hg
    have hSq : horn22LeftConeIsoSquare.inv ≫ liftedSquareConeChart ≫
        strictBifibrantNerve I (strictBifibrantSquareDiagram hpb.w)
          (strictBifibrantSquareDiagram_bifibrant I hP hA hB hS hpb.w) ≫
        injectivePresheafComparison C I hIcof hIw =
        squareIsoNerve.hom ≫ squareNerveLift ≫
        strictBifibrantNerve I (strictBifibrantSquareDiagram hpb.w)
          (strictBifibrantSquareDiagram_bifibrant I hP hA hB hS hpb.w) ≫
        injectivePresheafComparison C I hIcof hIw := by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ strictBifibrantNerve I _ _ ≫ injectivePresheafComparison C I hIcof hIw)
          squareChart_eq).trans (Category.assoc _ _ _))
    rw [hSq] at hPb
    simpa only [Category.assoc] using hEq.symm ▸ hPb
  hMemShOfWeq hF hG f hf hF_sh := by
    have hIso := isIso_strictBifibrantEdge_of_weakEquivalence I hIcof hIw hF hG f hf
    rw [← siteSheaves_eq_sheavesOnSite (nerveTopology J), mem_fullSubcategory_obj_zero] at hF_sh ⊢
    change IsSiteSheaf (nerveTopology J) _ at hF_sh ⊢
    rw [isSiteSheaf_iff_isLocal_coveringSubobjectMaps] at hF_sh ⊢
    exact HypercompletePresentation.isLocal_of_iso (asIso (homMk ((strictBifibrantEdge I hF hG f).map
      (injectivePresheafComparison C I hIcof hIw)))) hF_sh
  hFinalOfWeq hF hG f hf hF_sh hG_sh hFin := by
    let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    have hIso := isIso_strictBifibrantEdge_of_weakEquivalence I hIcof hIw hF hG f hf
    let eSh := siteSheafEdge J I hIcof hIw hF hG hF_sh hG_sh f
    have hEq : (mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι).map (homMk eSh) =
        homMk ((strictBifibrantEdge I hF hG f).map (injectivePresheafComparison C I hIcof hIw)) := by
      rw [mapHomotopyCategory_map_homMk]
      exact congrArg homMk (Edge.ext (siteSheafEdge_ι J I hIcof hIw hF hG hF_sh hG_sh f))
    obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (C := presheaves (nerve C))
      (fun x ↦ IsSiteSheaf (nerveTopology J) (HomotopyCategory.objEquiv x))).ordinary
    have : IsIso ((mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι).map (homMk eSh)) := by
      rw [hEq]; exact hIso
    have : IsIso (homMk eSh) := by
      have hSite := siteSheaves_eq_sheavesOnSite (nerveTopology J)
      let : (mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι).ReflectsIsomorphisms := by
        rw [← hSite]
        exact ff.reflectsIsomorphisms
      exact isIso_of_reflects_iso (homMk eSh) (mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι)
    exact isFinal_of_nonempty_iso hFin ⟨asIso (homMk eSh)⟩

/-- Target evaluation of `pointedSheafPresheafToPointed` composed with `(sheavesOnSite _).ι`
recovers the strict bifibrant nerve of `X ↦ X.F` composed with `θ`. -/
private theorem pointedSheafPresheafToPointed_target_ι
    (J : GrothendieckTopology C) (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (SL : StrictLoopData J I hIcof hIw) :
    pointedSheafPresheafToPointed J I hIcof hIw SL ≫ pointedObjectsTarget (siteSheafTopos J) ≫
        (sheavesOnSite (nerveTopology J)).ι =
      strictBifibrantNerveLarge I
        ({ obj := fun X : PointedSheafPresheaf J I hIcof hIw ↦ X.F
           map := fun {X Y} (f : X ⟶ Y) ↦ f.hom }) (fun X ↦ X.hF) ≫
        injectivePresheafComparison C I hIcof hIw := by
  dsimp only [pointedSheafPresheafToPointed, pointedObjectsTarget]
  rw [← Category.assoc, ← Category.assoc, Subcomplex.lift_ι]
  change (MonoidalClosed.curry _ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) _) ≫ _ = _
  rw [comp_evalAtVertex, MonoidalClosed.uncurry_curry, Category.assoc]
  dsimp only [liftToSiteSheafTopos]
  rw [Subcomplex.lift_ι]
  let incl : PointedSheafPresheaf J I hIcof hIw ⥤
      Fin2Cat.{u} × PointedSheafPresheaf J I hIcof hIw :=
    { obj := fun X ↦ (Fin2Cat.one, X)
      map := fun f ↦ (𝟙 Fin2Cat.one, f) }
  have hLeft : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
      (𝟙 (nerve (PointedSheafPresheaf J I hIcof hIw))) ≫
      (deltaOneIsoNerveFin2Cat.hom ▷ _) ≫
      (nerveProdIso Fin2Cat.{u} (PointedSheafPresheaf J I hIcof hIw)).inv = nerveMap incl := by
    apply SSet.hom_ext; intro n; ext x
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) rfl)
    ext
    · rfl
    · rfl
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
    Category.assoc (lift _ _), hLeft, strictBifibrantNerveLarge_restrict]
  rfl

/-- Vertex formula for target evaluation of `pointedSheafPresheafToPointed`. -/
private theorem pointedSheafPresheafToPointed_target_vertex
    (J : GrothendieckTopology C) (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (SL : StrictLoopData J I hIcof hIw) (X : PointedSheafPresheaf J I hIcof hIw) :
    (pointedObjectsTarget (siteSheafTopos J)).app (op ⦋0⦌)
      ((pointedSheafPresheafToPointed J I hIcof hIw SL).app (op ⦋0⦌) (ComposableArrows.mk₀ X)) =
    ⟨(injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
      (strictBifibrantVertex I X.F X.hF), X.hSh⟩ := by
  apply Subtype.ext
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (pointedSheafPresheafToPointed_target_ι J I hIcof hIw SL) (op ⦋0⦌))
    (ComposableArrows.mk₀ X)
  exact h.trans (congrArg ((injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌))
    (strictBifibrantNerveLarge_vertex I _ _ X))

/-- 1-simplex formula for `strictBifibrantNerveLarge`: sending `nerveEdgeLarge f` through
`strictBifibrantNerveLarge I D hD` yields the underlying 1-simplex of `strictBifibrantEdge`. -/
private theorem strictBifibrantNerveLarge_edge (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    {A : Type (u + 1)} [Category.{u} A]
    (D : A ⥤ Cᵒᵖ ⥤ SSet.{u}) (hD : ∀ a, BifibrantFor I (D.obj a))
    {a b : A} (f : a ⟶ b) :
    (strictBifibrantNerveLarge I D hD).app (op ⦋1⦌) (nerveEdgeLarge f).edge =
      (strictBifibrantEdge I (hD a) (hD b) (D.map f)).edge := by
  change (ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} (BifibrantSubcategory I))).app (op ⦋1⦌)
      ((nerveMap (strictBifibrantFunctorLarge I D hD)).app (op ⦋1⦌) (nerveEdgeLarge f).edge) =
    (ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} (BifibrantSubcategory I))).app (op ⦋1⦌)
      ((uliftFin2NerveLift ≫ strictBifibrantOrdinaryNerve I (arrPresheafFunctor (D.map f))
        (arrPresheafFunctor_bifibrant I (hD a) (hD b) (D.map f))).app (op ⦋1⦌)
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))))
  congr 1
  refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
  · fin_cases i <;> rfl
  · change i < 1 at hi
    obtain rfl : i = 0 := by omega
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

set_option maxHeartbeats 1600000 in
/-- Vertex formula identifying `(pointedSheafPresheafToPointed SL)(X)` with `arrowVertexOfEdge`
of `siteSheafEdge X.z`. -/
private theorem pointedSheafPresheafToPointed_vertex_eq
    (J : GrothendieckTopology C) (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (SL : StrictLoopData J I hIcof hIw) (X : PointedSheafPresheaf J I hIcof hIw) :
    ((pointedSheafPresheafToPointed J I hIcof hIw SL).app (op ⦋0⦌) (ComposableArrows.mk₀ X)).val =
      arrowVertexOfEdge (siteSheafEdge J I hIcof hIw SL.hTermBif X.hF SL.hTermSh X.hSh X.z) := by
  rw [LeanFormalizations.Quasicategories.arrowVertexOfEdge_eq]
  apply (SSet.unitHomEquiv _).symm.injective
  rw [Equiv.symm_apply_apply]
  have hUncurry : ∀ {α β : (𝟙_ SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj (siteSheafTopos J)},
      MonoidalClosed.uncurry α = MonoidalClosed.uncurry β → α = β := by
    intro α β h
    rw [← MonoidalClosed.curry_uncurry α, h, MonoidalClosed.curry_uncurry]
  apply hUncurry
  have hLhsEq : (SSet.unitHomEquiv _).symm
      (((pointedSheafPresheafToPointed J I hIcof hIw SL).app (op ⦋0⦌) (ComposableArrows.mk₀ X)).val) =
      (SSet.unitHomEquiv _).symm (ComposableArrows.mk₀ X) ≫
        pointedSheafPresheafToPointed J I hIcof hIw SL ≫ (pointedObjects (siteSheafTopos J)).ι := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hLhsEq]
  dsimp only [pointedSheafPresheafToPointed]
  rw [Subcomplex.lift_ι, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.curry', MonoidalClosed.uncurry_curry]
  have hMono : Function.Injective (fun f : (Δ[1] : SSet.{u + 1}) ⊗ 𝟙_ SSet.{u + 1} ⟶ siteSheafTopos J ↦
      f ≫ (sheavesOnSite (nerveTopology J)).ι) := fun f g h ↦ by
    apply SSet.hom_ext; intro n; ext p
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) p
  apply hMono
  dsimp only
  rw [Category.assoc, liftToSiteSheafTopos, Subcomplex.lift_ι]
  let constX : Fin2Cat.{u} ⥤ Fin2Cat.{u} × PointedSheafPresheaf J I hIcof hIw :=
    { obj := fun i ↦ (i, X)
      map := fun h ↦ (h, 𝟙 X) }
  have hLeft : (Δ[1] ◁ (SSet.unitHomEquiv _).symm (ComposableArrows.mk₀ X)) ≫
      (deltaOneIsoNerveFin2Cat.hom ▷ _) ≫
      (nerveProdIso Fin2Cat.{u} (PointedSheafPresheaf J I hIcof hIw)).inv =
      (ρ_ (Δ[1] : SSet.{u + 1})).hom ≫ deltaOneIsoNerveFin2Cat.hom ≫ nerveMap constX := by
    apply SSet.hom_ext; intro n; ext ⟨σ, u⟩
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) rfl)
    ext
    · rfl
    · rfl
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
    Category.assoc ((Δ[1] : SSet.{u + 1}) ◁ _), hLeft,
    Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc (nerveMap constX), strictBifibrantNerveLarge_restrict]
  rw [Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  let D_X := constX ⋙ pointedSheafPresheafArrowFunctor J I hIcof hIw
  have hD_X : ∀ i, BifibrantFor I (D_X.obj i) :=
    fun i ↦ pointedSheafPresheafArrowFunctor_bifibrant J I hIcof hIw SL (constX.obj i)
  change (injectivePresheafComparison C I hIcof hIw).app (op ⦋1⦌)
      ((strictBifibrantNerveLarge I D_X hD_X).app (op ⦋1⦌) (SSet.yonedaEquiv deltaOneIsoNerveFin2Cat.hom)) =
    (injectivePresheafComparison C I hIcof hIw).app (op ⦋1⦌)
      (strictBifibrantEdge I SL.hTermBif X.hF X.z).edge
  congr 1
  have hFin2 : SSet.yonedaEquiv deltaOneIsoNerveFin2Cat.hom =
      (nerveEdgeLarge (ULift.up ⟨trivial⟩ : Fin2Cat.zero ⟶ Fin2Cat.one)).edge := by
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl
  rw [hFin2]
  exact strictBifibrantNerveLarge_edge I D_X hD_X (ULift.up ⟨trivial⟩ : Fin2Cat.zero ⟶ Fin2Cat.one)

/-- Helper `hTargetPiZeroIso` for `mkEMBridge`. -/
private def mkTargetPiZeroIso (J : GrothendieckTopology C)
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (SL : StrictLoopData J I hIcof hIw) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    homotopyCategoryFunctorLarge (pointedSheafPresheafToPointed J I hIcof hIw SL ≫
        pointedObjectsTarget (siteSheafTopos J)) ⋙
        mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι ⋙ presheafπ₀ C ≅
      pointedPiZeroFunctor J I hIcof hIw := by
  let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  let θ := injectivePresheafComparison C I hIcof hIw
  have hComp := pointedSheafPresheafToPointed_target_ι J I hIcof hIw SL
  refine NatIso.ofComponents (fun X ↦ ?_) (fun {X Y} (f : X ⟶ Y) ↦ ?_)
  · have hObj : (sheavesOnSite (nerveTopology J)).ι.app (op ⦋0⦌)
        ((pointedObjectsTarget (siteSheafTopos J)).app (op ⦋0⦌)
          ((pointedSheafPresheafToPointed J I hIcof hIw SL).app (op ⦋0⦌) (ComposableArrows.mk₀ X))) =
        θ.app (op ⦋0⦌) (strictBifibrantVertex I X.F X.hF) := by
      rw [pointedSheafPresheafToPointed_target_vertex J I hIcof hIw SL X]; rfl
    exact (presheafπ₀ C).mapIso (eqToIso (congrArg HomotopyCategory.mk hObj)) ≪≫
      presheafπ₀ThetaIso I hIcof hIw X.F X.hF
  · have hObjX : (sheavesOnSite (nerveTopology J)).ι.app (op ⦋0⦌)
        ((pointedObjectsTarget (siteSheafTopos J)).app (op ⦋0⦌)
          ((pointedSheafPresheafToPointed J I hIcof hIw SL).app (op ⦋0⦌) (ComposableArrows.mk₀ X))) =
        θ.app (op ⦋0⦌) (strictBifibrantVertex I X.F X.hF) := by
      rw [pointedSheafPresheafToPointed_target_vertex J I hIcof hIw SL X]; rfl
    have hObjY : (sheavesOnSite (nerveTopology J)).ι.app (op ⦋0⦌)
        ((pointedObjectsTarget (siteSheafTopos J)).app (op ⦋0⦌)
          ((pointedSheafPresheafToPointed J I hIcof hIw SL).app (op ⦋0⦌) (ComposableArrows.mk₀ Y))) =
        θ.app (op ⦋0⦌) (strictBifibrantVertex I Y.F Y.hF) := by
      rw [pointedSheafPresheafToPointed_target_vertex J I hIcof hIw SL Y]; rfl
    have hMap : (mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι).map
        ((homotopyCategoryFunctorLarge
          (pointedSheafPresheafToPointed J I hIcof hIw SL ≫ pointedObjectsTarget (siteSheafTopos J))).map f) =
        eqToHom (congrArg HomotopyCategory.mk hObjX) ≫
          homMk ((strictBifibrantEdge I X.hF Y.hF f.hom).map θ) ≫
          eqToHom (congrArg HomotopyCategory.mk hObjY).symm := by
      dsimp only [homotopyCategoryFunctorLarge, toNerveHomotopyCategoryLarge, Functor.comp_map]
      rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
      have hEdge : (((nerveEdgeLarge f).map (pointedSheafPresheafToPointed J I hIcof hIw SL ≫
          pointedObjectsTarget (siteSheafTopos J))).map (sheavesOnSite (nerveTopology J)).ι).edge =
          ((strictBifibrantEdge I X.hF Y.hF f.hom).map θ).edge := by
        change ((pointedSheafPresheafToPointed J I hIcof hIw SL ≫ pointedObjectsTarget (siteSheafTopos J) ≫
            (sheavesOnSite (nerveTopology J)).ι).app (op ⦋1⦌)) (nerveEdgeLarge f).edge = _
        rw [hComp]
        exact congrArg (θ.app (op ⦋1⦌))
          (strictBifibrantNerveLarge_edge I
            ({ obj := fun Z : PointedSheafPresheaf J I hIcof hIw ↦ Z.F
               map := fun {Z W} (g : Z ⟶ W) ↦ g.hom }) (fun Z ↦ Z.hF) f)
      exact homMk_eq_of_edge_eq_eqToHom hEdge
        (congrArg HomotopyCategory.mk hObjX) (congrArg HomotopyCategory.mk hObjY)
    dsimp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, eqToIso]
    have hMapComp : ∀ {a b c : (presheaves (nerve C)).HomotopyCategory} (u : a ⟶ b) (v : b ⟶ c),
        (presheafπ₀ C).map (u ≫ v) = (presheafπ₀ C).map u ≫ (presheafπ₀ C).map v :=
      fun u v ↦ (presheafπ₀ C).map_comp u v
    have hMapId : ∀ {a : (presheaves (nerve C)).HomotopyCategory},
        (presheafπ₀ C).map (𝟙 a) = 𝟙 ((presheafπ₀ C).obj a) :=
      fun {a} ↦ (presheafπ₀ C).map_id a
    rw [hMap, hMapComp, hMapComp, Category.assoc, Category.assoc,
      ← Category.assoc ((presheafπ₀ C).map (eqToHom (congrArg HomotopyCategory.mk hObjY).symm)),
      ← hMapComp, eqToHom_trans, eqToHom_refl, hMapId, Category.id_comp,
      presheafπ₀ThetaIso_naturality I hIcof hIw X.hF Y.hF f.hom, Category.assoc]
    rfl

/-- Concrete instantiation of `EMBridge` from Sections 4D Part 1, 2A, and 2B.
Written as a pure structure literal so `.truncatedResolutionChainMap` reduces definitionally. -/
private def mkEMBridge (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) :
    EMBridge J I hIcof hIw where
  toPointed := pointedSheafPresheafToPointed J I hIcof hIw (mkStrictLoopData J I hIcof hIw)
  strictLoop := strictLoopPresheafFunctor J I hIcof hIw (mkStrictLoopData J I hIcof hIw)
  hLoopHomotopic := areHomotopic_strictLoopPresheafFunctor J I hIcof hIw (mkStrictLoopData J I hIcof hIw)
  hTargetVertex := fun X ↦
    pointedSheafPresheafToPointed_target_vertex J I hIcof hIw (mkStrictLoopData J I hIcof hIw) X
  hDiscToPresheaf := discSiteSheafToposFunctorToPresheafIso J
  hTargetPiZeroIso := mkTargetPiZeroIso J I hIcof hIw (mkStrictLoopData J I hIcof hIw)
  truncatedResolutionChainMap := fun φ n ↦ truncatedResolutionChainMap φ n
  truncatedResolutionChainMap_zero := fun _ ↦ rfl
  w_path := fun {_} R n X j hz ↦
    w_path J R n j ≫ eqToHom (by
      change strictLoopSpace X.F (doldKanPresheafZeroMap _ ≫ j) = strictLoopSpace X.F X.z
      rw [hz])
  w_path_zero := fun {_} R n X j hz ↦ by
    have h1 := w_path_zero J R n j
    have h2 : ∀ (z' : terminalSimplicialPresheaf C ⟶ X.F) (h : doldKanPresheafZeroMap _ ≫ j = z'),
        doldKanPresheafZeroMap _ ≫ (w_path J R n j ≫ eqToHom (by rw [h])) =
          strictLoopBasepoint X.F z' := by
      rintro _ rfl
      simpa using h1
    exact h2 X.z hz
  w_path_naturality := fun {_ _} RA RB φ n XA XB jA jB hzA hzB Fφ hSq ↦ by
    have hNat := w_path_naturality J RA RB φ n jA jB Fφ.hom hSq
    have hAux : ∀ (zA : terminalSimplicialPresheaf C ⟶ XA.F)
        (hA : doldKanPresheafZeroMap _ ≫ jA = zA)
        (zB : terminalSimplicialPresheaf C ⟶ XB.F)
        (hB : doldKanPresheafZeroMap _ ≫ jB = zB)
        (hcomm : zA ≫ Fφ.hom = zB),
        (w_path J RA n jA ≫ eqToHom (by rw [hA])) ≫ strictLoopMap Fφ.hom hcomm =
          doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
            (truncatedResolutionChainMap φ n)) ≫
          (w_path J RB n jB ≫ eqToHom (by rw [hB])) := by
      rintro _ rfl _ rfl hcomm
      simpa only [eqToHom_refl, Category.comp_id] using hNat
    exact hAux XA.z hzA XB.z hzB Fφ.comm
  w_path_weq := fun {_} R n X j hz hj ↦ by
    have hWeq := diagramWeakEquivalences_w_path J I hIcof hIw R n X.hF j hj
      (fun c ↦ kanComplex_doldKanPresheaf_obj _ c)
    have hAux : ∀ (z' : terminalSimplicialPresheaf C ⟶ X.F)
        (h : doldKanPresheafZeroMap _ ≫ j = z'),
        diagramWeakEquivalences Cᵒᵖ SSet.{u} (w_path J R n j ≫ eqToHom (by rw [h])) := by
      rintro _ rfl; simpa using hWeq
    exact hAux X.z hz
  doldKanMemSh := fun {_} R n {_} hFf j hj ↦
    mem_siteSheafTopos_doldKanResolution_fibrantReplacement J I hIcof hIw R n hFf j hj
  doldKanEM := fun {_} R n X j hz hj ↦ by
    rw [pointedSheafPresheafToPointed_vertex_eq J I hIcof hIw (mkStrictLoopData J I hIcof hIw) X]
    have hAux : ∀ (z' : terminalSimplicialPresheaf C ⟶ X.F)
        (h : doldKanPresheafZeroMap _ ≫ j = z'),
        IsEilenbergMacLaneObject n (arrowVertexOfEdge
          (siteSheafEdge J I hIcof hIw (mkStrictLoopData J I hIcof hIw).hTermBif X.hF
            (mkStrictLoopData J I hIcof hIw).hTermSh X.hSh z')) := by
      rintro _ rfl
      exact isEilenbergMacLaneObject_doldKanResolution_fibrantReplacement J I hIcof hIw R n
        X.hF j hj
    exact hAux X.z hz

/-- Helper `commGrpForgetIso` for `mkEMStep4Bridge`. -/
private def mkCommGrpForgetIso (J : GrothendieckTopology C)
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))] :
    CommGrp.forget (discreteObjectsCategory (siteSheafTopos J)) ⋙
        (discSiteSheafToposEquiv J).functor ⋙ sheafToPresheaf J (Type u) ≅
      (commGrpDiscSiteEquivSheafAddCommGrp J).functor ⋙ sheafToPresheaf J AddCommGrpCat.{u} ⋙
        (Functor.whiskeringRight Cᵒᵖ AddCommGrpCat.{u} (Type u)).obj (forget AddCommGrpCat.{u}) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext c x; rfl)

/-- Helper `commGrpForgetZero` for `mkEMStep4Bridge`. -/
private theorem mkCommGrpForgetZero (J : GrothendieckTopology C)
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (A : CommGrp (discreteObjectsCategory (siteSheafTopos J))) (c : Cᵒᵖ)
    (t : ((discSiteSheafToposEquiv J).functor.obj
      (𝟙_ (discreteObjectsCategory (siteSheafTopos J)))).obj.obj c) :
    ((mkCommGrpForgetIso J).hom.app A).app c
      (((discSiteSheafToposEquiv J).functor.map η[A.X]).hom.app c t) =
    (0 : ((commGrpDiscSiteEquivSheafAddCommGrp J).functor.obj A).obj.obj c) := by
  let : CartesianMonoidalCategory (CategoryTheory.Sheaf J (Type u)) :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      ⟨_, terminalIsTerminal⟩ (fun X Y ↦ ⟨_, prodIsProd X Y⟩)
  let : BraidedCategory (CategoryTheory.Sheaf J (Type u)) :=
    BraidedCategory.ofCartesianMonoidalCategory
  let e := discSiteSheafToposEquiv J
  have : PreservesFiniteProducts e.functor := ⟨fun _ ↦ inferInstance⟩
  let : e.functor.Monoidal := Functor.Monoidal.ofChosenFiniteProducts e.functor
  let : e.functor.Braided := Functor.Braided.ofChosenFiniteProducts e.functor
  have hTerm : IsTerminal (e.functor.obj (𝟙_ (discreteObjectsCategory (siteSheafTopos J)))) :=
    IsTerminal.isTerminalObj e.functor _ isTerminalTensorUnit
  have hSub : Subsingleton ((e.functor.obj (𝟙_ (discreteObjectsCategory (siteSheafTopos J)))).obj.obj c) := by
    have : PreservesFiniteProducts (sheafEvalFunctor J c.unop) :=
      preservesFiniteProducts_sheafEvalFunctor J c.unop
    have hT := IsTerminal.isTerminalObj (sheafEvalFunctor J c.unop) _ hTerm
    refine ⟨fun x y ↦ ?_⟩
    have hEq : (TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ x) : PUnit.{u + 1} ⟶ _) =
        TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ y) := hT.hom_ext _ _
    exact ConcreteCategory.congr_hom hEq PUnit.unit
  rcases c with ⟨c⟩
  have : PreservesFiniteProducts (sheafEvalFunctor J c) :=
    preservesFiniteProducts_sheafEvalFunctor J c
  let : (sheafEvalFunctor J c).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts (sheafEvalFunctor J c)
  let u₀ : (𝟙_ (CategoryTheory.Sheaf J (Type u))).obj.obj (op c) :=
    (Functor.LaxMonoidal.ε (sheafEvalFunctor J c)) PUnit.unit
  have hZeroEq : (0 : ((commGrpDiscSiteEquivSheafAddCommGrp J).functor.obj A).obj.obj (op c)) =
      (e.functor.map η[A.X]).hom.app (op c) ((Functor.LaxMonoidal.ε e.functor).hom.app (op c) u₀) := by
    exact commGrpSheafAddCommGroup_zero J (e.functor.mapCommGrp.obj A) c
  change (e.functor.map η[A.X]).hom.app (op c) t = _
  rw [hZeroEq, hSub.elim t ((Functor.LaxMonoidal.ε e.functor).hom.app (op c) u₀)]

/-- Concrete instantiation of `EMStep4Bridge` from Sections 1, 3, 4C, and 4D Part 2C.
Written as a pure structure literal so `.commGrpEquiv` reduces definitionally to
`commGrpDiscSiteEquivSheafAddCommGrp J`. -/
private def mkEMStep4Bridge (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) :
    EMStep4Bridge J I hIcof hIw where
  commGrpEquiv := commGrpDiscSiteEquivSheafAddCommGrp J
  commGrpForgetIso := mkCommGrpForgetIso J
  commGrpForgetZero := mkCommGrpForgetZero J
  toPointed := (mkEMBridge J I hIcof hIw).toPointed
  hTargetVertex := (mkEMBridge J I hIcof hIw).hTargetVertex
  iteratedStrictLoop := iteratedStrictLoop J I hIcof hIw (mkEMBridge J I hIcof hIw)
  PointedEMPresheaf := PointedEMPresheaf J I hIcof hIw (mkEMBridge J I hIcof hIw)
  instCatEM := fun _ ↦ inferInstance
  emPresheafForget := fun n ↦ emPresheafForget J I hIcof hIw (mkEMBridge J I hIcof hIw) n
  mkEM := fun X h ↦ ⟨X, h⟩
  emPresheafForget_mkEM := fun _ _ ↦ rfl
  emHomMk := fun f ↦ f
  emPresheafForget_map_emHomMk := fun _ ↦ rfl
  pointedEMPresheafToEM := fun n ↦ pointedEMPresheafToEM J I hIcof hIw (mkEMBridge J I hIcof hIw) n
  pointedEMPresheafToEM_obj := fun _ ↦ rfl
  emLoopToPresheafPiZeroNatIso := fun n ↦
    emLoopToPresheafPiZeroNatIso J I hIcof hIw (mkEMBridge J I hIcof hIw) n
  truncatedResolutionChainMap := fun φ n ↦ truncatedResolutionChainMap φ n
  w_iter := fun n {_} R X j hz ↦ w_iter J I hIcof hIw (mkEMBridge J I hIcof hIw) n R X j hz
  w_iter_naturality := fun n {_ _} RA RB φ XA XB jA jB hzA hzB Fφ hSq ↦
    w_iter_naturality J I hIcof hIw (mkEMBridge J I hIcof hIw) n RA RB φ XA XB jA jB hzA hzB Fφ hSq
  diagramWeakEquivalences_w_iter := fun n {_} R X j hz hj ↦
    diagramWeakEquivalences_w_iter J I hIcof hIw (mkEMBridge J I hIcof hIw) n R X j hz hj
  doldKanResolutionZeroPiZeroIso := fun {_} R ↦ doldKanResolutionZeroPiZeroIso J R
  doldKanResolutionZeroPiZeroIso_zero := fun {_} R c ↦ doldKanResolutionZeroPiZeroIso_zero J R c
  doldKanResolutionZeroPiZeroIso_naturality := fun {_ _} f RA RB φ hcomm ↦
    doldKanResolutionZeroPiZeroIso_naturality J (mkEMBridge J I hIcof hIw) f RA RB φ hcomm
  termPointed := ⟨terminalSimplicialPresheaf C, (mkStrictLoopData J I hIcof hIw).hTermBif, 𝟙 _,
    (mkStrictLoopData J I hIcof hIw).hTermSh⟩
  termPointed_F := rfl
  termPointed_EM0 := by
    let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    let SL := mkStrictLoopData J I hIcof hIw
    let termPt : PointedSheafPresheaf J I hIcof hIw :=
      ⟨terminalSimplicialPresheaf C, SL.hTermBif, 𝟙 _, SL.hTermSh⟩
    change IsEilenbergMacLaneObject 0
      ((pointedSheafPresheafToPointed J I hIcof hIw SL).app (op ⦋0⦌) (ComposableArrows.mk₀ termPt)).val
    rw [pointedSheafPresheafToPointed_vertex_eq J I hIcof hIw SL termPt]
    refine (isEilenbergMacLaneObject_arrowVertexOfEdge_iff _).2 ⟨SL.hTermFin, ?_, ?_⟩
    · exact isTruncatedObject_of_isFinal 0 SL.hTermFin
    · exact isNConnectiveObject_of_isFinal SL.hTermFin 0
  doldKanMemSh := fun {_} R n {_} hFf j hj ↦
    mem_siteSheafTopos_doldKanResolution_fibrantReplacement J I hIcof hIw R n hFf j hj
  doldKanEM := fun {_} R n X j hz hj ↦
    (mkEMBridge J I hIcof hIw).doldKanEM R n X j hz hj
  iteratedStrictLoop_zero := rfl
  w_iter_zero_deg := fun {_} R X j hz ↦ rfl

/-- **HTT Remark 7.2.2.17, Clause (2) (target-object identification `θ(F_n^f) ≅ K(A, n)` in `h(Shv(N(C)))`):**
For every `n : ℕ`, every `A_disc : CommGrp (Disc (Shv(N(C))))`, every injective resolution `R` of
`A`, and every `I`-bifibrant replacement `j : doldKanResolutionPresheaf J R n ⟶ Ff`, the sheaf
`θ(Ff)` is canonically isomorphic to `abelianEMTarget (isInfinityTopos_siteSheafTopos J) n A_disc`
in `(siteSheafTopos J).HomotopyCategory`. -/
def doldKanResolutionTargetIso (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (n : ℕ) (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J)))
    (R : InjectiveResolution ((commGrpDiscSiteEquivSheafAddCommGrp J).functor.obj A_disc))
    {Ff : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
    (j : doldKanResolutionPresheaf J R n ⟶ Ff)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    HomotopyCategory.mk
      (⟨(injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I Ff hFf),
        mem_siteSheafTopos_doldKanResolution_fibrantReplacement J I hIcof hIw R n hFf j hj⟩ :
          (siteSheafTopos J) _⦋0⦌) ≅
      HomotopyCategory.mk (abelianEMTarget (isInfinityTopos_siteSheafTopos J) n A_disc) := by
  let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  let B := mkEMStep4Bridge J I hIcof hIw
  let XPt : PointedSheafPresheaf J I hIcof hIw :=
    ⟨Ff, hFf, doldKanPresheafZeroMap _ ≫ j,
      mem_siteSheafTopos_doldKanResolution_fibrantReplacement J I hIcof hIw R n hFf j hj⟩
  let X : B.PointedEMPresheaf n := B.mkEM XPt (B.doldKanEM R n XPt j rfl hj)
  let eEM := doldKanResolutionEMObjectIso B n A_disc R X j rfl hj
  let eT := (mapHomotopyCategory (eilenbergMacLaneObjectsTarget (siteSheafTopos J) n)).mapIso eEM
  refine eqToIso (congrArg HomotopyCategory.mk (B.hTargetVertex XPt).symm) ≪≫ eT

/-- Target object in `(siteSheafTopos J).HomotopyCategory` of a `PointedSheafPresheaf`. -/
private abbrev pointedSheafTargetObj
    (J : GrothendieckTopology C) (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (Z : PointedSheafPresheaf J I hIcof hIw) :
    (siteSheafTopos J).HomotopyCategory :=
  HomotopyCategory.mk
    (⟨(injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I Z.F Z.hF),
      Z.hSh⟩ : (siteSheafTopos J) _⦋0⦌)

/-- Opaque vertex target formula for an abstract `EMStep4Bridge`. -/
private theorem bridge_target_obj
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw)
    (hCompEM : ∀ m, letI := B.instCatEM m
      B.pointedEMPresheafToEM m ≫ eilenbergMacLaneObjectsTarget (siteSheafTopos J) m =
        nerveMap (B.emPresheafForget m) ≫ B.toPointed ≫ pointedObjectsTarget (siteSheafTopos J))
    (n : ℕ) (X : B.PointedEMPresheaf n) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    letI := B.instCatEM n
    (mapHomotopyCategory (eilenbergMacLaneObjectsTarget (siteSheafTopos J) n)).obj
      ((homotopyCategoryFunctorLarge (B.pointedEMPresheafToEM n)).obj X) =
    pointedSheafTargetObj J I hIcof hIw ((B.emPresheafForget n).obj X) := by
  let := B.instCatEM n
  have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app (hCompEM n) (op ⦋0⦌)) (ComposableArrows.mk₀ X)
  have h1 : (nerveMap (B.emPresheafForget n)).app (op ⦋0⦌) (ComposableArrows.mk₀ X) =
      ComposableArrows.mk₀ ((B.emPresheafForget n).obj X) := ComposableArrows.ext₀ rfl
  exact congrArg HomotopyCategory.mk
    (h0.trans ((congrArg (fun v ↦ (pointedObjectsTarget (siteSheafTopos J)).app (op ⦋0⦌)
      (B.toPointed.app (op ⦋0⦌) v)) h1).trans (B.hTargetVertex ((B.emPresheafForget n).obj X))))

/-- `mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι` is full (as a `Prop`, avoiding
data-level `Eq.rec` transport across `siteSheaves_eq_sheavesOnSite`). -/
private theorem full_mapHomotopyCategory_siteSheaves_ι (J : GrothendieckTopology C) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    (mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι).Full := by
  let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  rw [← siteSheaves_eq_sheavesOnSite (nerveTopology J)]
  exact (isFullyFaithful_fullSubcategory_ι _).ordinary.some.full

/-- `mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι` is faithful (as a `Prop`). -/
private theorem faithful_mapHomotopyCategory_siteSheaves_ι (J : GrothendieckTopology C) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    (mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι).Faithful := by
  let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  rw [← siteSheaves_eq_sheavesOnSite (nerveTopology J)]
  exact (isFullyFaithful_fullSubcategory_ι _).ordinary.some.faithful

/-- Opaque morphism target formula for an abstract `EMStep4Bridge` (no `mkEMStep4Bridge` unfolding). -/
private theorem bridge_target_map
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw)
    (hCompEM : ∀ m, letI := B.instCatEM m
      B.pointedEMPresheafToEM m ≫ eilenbergMacLaneObjectsTarget (siteSheafTopos J) m =
        nerveMap (B.emPresheafForget m) ≫ B.toPointed ≫ pointedObjectsTarget (siteSheafTopos J))
    (hTgt : B.toPointed ≫ pointedObjectsTarget (siteSheafTopos J) ≫
        (sheavesOnSite (nerveTopology J)).ι =
      strictBifibrantNerveLarge I
        ({ obj := fun X : PointedSheafPresheaf J I hIcof hIw ↦ X.F
           map := fun {X Y} (f : X ⟶ Y) ↦ f.hom }) (fun X ↦ X.hF) ≫
        injectivePresheafComparison C I hIcof hIw)
    (n : ℕ) (X Y : B.PointedEMPresheaf n)
    (Fφ : letI := B.instCatEM n; X ⟶ Y) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    letI := B.instCatEM n
    (mapHomotopyCategory (eilenbergMacLaneObjectsTarget (siteSheafTopos J) n)).map
        ((homotopyCategoryFunctorLarge (B.pointedEMPresheafToEM n)).map Fφ) =
      eqToHom (bridge_target_obj J I hIcof hIw B hCompEM n X) ≫
        homMk (siteSheafEdge J I hIcof hIw
          ((B.emPresheafForget n).obj X).hF ((B.emPresheafForget n).obj Y).hF
          ((B.emPresheafForget n).obj X).hSh ((B.emPresheafForget n).obj Y).hSh
          ((B.emPresheafForget n).map Fφ).hom) ≫
        eqToHom (bridge_target_obj J I hIcof hIw B hCompEM n Y).symm := by
  let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  let θ := injectivePresheafComparison C I hIcof hIw
  let := B.instCatEM n
  have := faithful_mapHomotopyCategory_siteSheaves_ι J
  apply (mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι).map_injective
  simp only [Functor.map_comp]
  dsimp only [homotopyCategoryFunctorLarge, toNerveHomotopyCategoryLarge, Functor.comp_map]
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
  have hEdge : ((((nerveEdgeLarge Fφ).map (B.pointedEMPresheafToEM n)).map
      (eilenbergMacLaneObjectsTarget (siteSheafTopos J) n)).map
      (sheavesOnSite (nerveTopology J)).ι).edge =
      ((siteSheafEdge J I hIcof hIw
        ((B.emPresheafForget n).obj X).hF ((B.emPresheafForget n).obj Y).hF
        ((B.emPresheafForget n).obj X).hSh ((B.emPresheafForget n).obj Y).hSh
        ((B.emPresheafForget n).map Fφ).hom).map
        (sheavesOnSite (nerveTopology J)).ι).edge := by
    rw [siteSheafEdge_ι]
    change ((B.pointedEMPresheafToEM n ≫ eilenbergMacLaneObjectsTarget (siteSheafTopos J) n ≫
        (sheavesOnSite (nerveTopology J)).ι).app (op ⦋1⦌)) (nerveEdgeLarge Fφ).edge = _
    rw [← Category.assoc, hCompEM n, Category.assoc, Category.assoc]
    change ((B.toPointed ≫ pointedObjectsTarget (siteSheafTopos J) ≫
        (sheavesOnSite (nerveTopology J)).ι).app (op ⦋1⦌))
      ((nerveMap (B.emPresheafForget n)).app (op ⦋1⦌) (nerveEdgeLarge Fφ).edge) = _
    rw [hTgt]
    have hNerveEdge : (nerveMap (B.emPresheafForget n)).app (op ⦋1⦌) (nerveEdgeLarge Fφ).edge =
        (nerveEdgeLarge ((B.emPresheafForget n).map Fφ)).edge := by
      refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
      · fin_cases i <;> rfl
      · change i < 1 at hi
        obtain rfl : i = 0 := by omega
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
    rw [hNerveEdge]
    exact congrArg (θ.app (op ⦋1⦌))
      (strictBifibrantNerveLarge_edge I
        ({ obj := fun Z : PointedSheafPresheaf J I hIcof hIw ↦ Z.F
           map := fun {Z W} (g : Z ⟶ W) ↦ g.hom }) (fun Z ↦ Z.hF)
        ((B.emPresheafForget n).map Fφ))
  have hEq1 := homMk_eq_of_edge_eq_eqToHom hEdge
    (congrArg (mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι).obj
      (bridge_target_obj J I hIcof hIw B hCompEM n X))
    (congrArg (mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι).obj
      (bridge_target_obj J I hIcof hIw B hCompEM n Y))
  rw [hEq1, mapHomotopyCategory_map_homMk, eqToHom_map, eqToHom_map]

/-- Conjugation of `homMk (siteSheafEdge ...)` along equalities of `PointedSheafPresheaf` objects. -/
private theorem homMk_siteSheafEdge_of_eq
    (J : GrothendieckTopology C) (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {X₁ Y₁ X₂ Y₂ : PointedSheafPresheaf J I hIcof hIw}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (hf : f₁ = eqToHom hX ≫ f₂ ≫ eqToHom hY.symm) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    homMk (siteSheafEdge J I hIcof hIw X₁.hF Y₁.hF X₁.hSh Y₁.hSh f₁.hom) =
      eqToHom (congrArg (pointedSheafTargetObj J I hIcof hIw) hX) ≫
      homMk (siteSheafEdge J I hIcof hIw X₂.hF Y₂.hF X₂.hSh Y₂.hSh f₂.hom) ≫
      eqToHom (congrArg (pointedSheafTargetObj J I hIcof hIw) hY).symm := by
  subst hX hY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf ⊢
  rw [hf]

/-- Naturality of `nerveHomotopyCategoryToComponents` under postcomposition by `strictBifibrantEdge`. -/
private theorem nerveHomotopyCategoryToComponents_comp_strictBifibrantEdge
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {E F G : Cᵒᵖ ⥤ SSet.{u}} (hE : BifibrantFor I E) (hF : BifibrantFor I F) (hG : BifibrantFor I G)
    (φ : F ⟶ G)
    (u : letI : (bifibrantNerve I).Quasicategory := bifibrantNerve_quasicategory C I hIcof hIw
      HomotopyCategory.mk (strictBifibrantVertex I E hE) ⟶
        HomotopyCategory.mk (strictBifibrantVertex I F hF)) :
    letI : (bifibrantNerve I).Quasicategory := bifibrantNerve_quasicategory C I hIcof hIw
    (nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u} (BifibrantSubcategory I))).map
        (u ≫ homMk (strictBifibrantEdge I hF hG φ)) =
      mapπ₀ (eHomWhiskerLeft SSet.{u} E φ)
        ((nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u} (BifibrantSubcategory I))).map u) := by
  let : (bifibrantNerve I).Quasicategory := bifibrantNerve_quasicategory C I hIcof hIw
  rw [Functor.map_comp]
  let xF : ForgetEnrichment SSet.{u} (BifibrantSubcategory I) :=
    ForgetEnrichment.of SSet.{u} ⟨F, hF⟩
  let xG : ForgetEnrichment SSet.{u} (BifibrantSubcategory I) :=
    ForgetEnrichment.of SSet.{u} ⟨G, hG⟩
  let φBif : xF ⟶ xG := ForgetEnrichment.homOf SSet.{u} ((eHomEquiv SSet.{u}) φ)
  have hEdgeEq : strictBifibrantEdge I hF hG φ = simplicialNerveEdge φBif := by
    apply Edge.ext
    change (ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} (BifibrantSubcategory I))).app (op ⦋1⦌)
        ((uliftFin2NerveLift ≫ strictBifibrantOrdinaryNerve I (arrPresheafFunctor φ)
          (arrPresheafFunctor_bifibrant I hF hG φ)).app (op ⦋1⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))) =
      (ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} (BifibrantSubcategory I))).app (op ⦋1⦌)
        (ComposableArrows.mk₁ φBif)
    congr 1
    refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
    · fin_cases i <;> rfl
    · change i < 1 at hi
      obtain rfl : i = 0 := by omega
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
  rw [hEdgeEq, nerveHomotopyCategoryToComponents_map_edge φBif]
  obtain ⟨v, hv⟩ := π₀.mk_surjective
    ((nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u} (BifibrantSubcategory I))).map u)
  rw [← hv, mapπ₀_mk]
  change LeanFormalizations.Quasicategories.SimplicialComponents.homMk v ≫
      LeanFormalizations.Quasicategories.SimplicialComponents.homMk
        ((eHomEquiv SSet.{u} φBif).app (op ⦋0⦌) PUnit.unit) =
    LeanFormalizations.Quasicategories.SimplicialComponents.homMk
      ((eHomWhiskerLeft SSet.{u} E φ).app (op ⦋0⦌) v)
  rw [LeanFormalizations.Quasicategories.SimplicialComponents.homMk_comp]
  rfl

end BridgeInstantiations

/-! ### Section 5: Capstone Comparison Theorem (HTT Remark 7.2.2.17) -/

section CapstoneComparison

variable {C : Type u} [SmallCategory C]

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

private theorem bijective_mapπ₀_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    Function.Bijective (mapπ₀ f) := by
  refine ⟨fun a b hab ↦ ?_, fun y ↦ ⟨mapπ₀ (inv f) y, ?_⟩⟩
  · have ha := (mapπ₀_comp_apply f (inv f) a).symm.trans (by rw [IsIso.hom_inv_id, mapπ₀_id_apply])
    have hb := (mapπ₀_comp_apply f (inv f) b).symm.trans (by rw [IsIso.hom_inv_id, mapπ₀_id_apply])
    rw [← ha, hab, hb]
  · rw [← mapπ₀_comp_apply, IsIso.inv_hom_id, mapπ₀_id_apply]

private def siteCohomCompComplex (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (K : ChainComplex (Sheaf J AddCommGrpCat.{u}) ℕ) :
    letI := arbitrarySiteGlobalSectionsFunctor_additive J
    letI := discretePresheafSectionsFunctor_additive (terminalPresheaf C)
    ((discretePresheafSectionsFunctor (terminalPresheaf C)).mapHomologicalComplex _).obj
        (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj K) ≅
      ((arbitrarySiteGlobalSectionsFunctor J).mapHomologicalComplex _).obj K :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (fun _ _ _ ↦ by simp; rfl)

private def siteCohomRes
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))) :
    InjectiveResolution (B.commGrpEquiv.functor.obj A_disc) :=
  InjectiveResolution.of _

private def siteCohomFac
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw) (n : ℕ)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))) :=
  letI := I
  @MorphismProperty.factorizationData (Cᵒᵖ ⥤ SSet.{u}) _
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations (Cᵒᵖ ⥤ SSet.{u})) _ _ _
    (terminal.from (doldKanResolutionPresheaf J (siteCohomRes J I hIcof hIw B A_disc) n))

private theorem siteCohomFac_bifibrant
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw) (n : ℕ)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))) :
    BifibrantFor I (siteCohomFac J I hIcof hIw B n A_disc).Z := by
  let := I
  refine ⟨isCofibrant_injective I hIcof _, ?_⟩
  rw [isFibrant_iff, fibration_iff]
  have hp : (siteCohomFac J I hIcof hIw B n A_disc).p = terminal.from _ := terminal.hom_ext _ _
  rw [← hp]
  exact (siteCohomFac J I hIcof hIw B n A_disc).hp

private theorem siteCohomFac_weq
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw) (n : ℕ)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))) :
    diagramWeakEquivalences Cᵒᵖ SSet.{u} (siteCohomFac J I hIcof hIw B n A_disc).i := by
  let := I
  rw [← hIw]; exact (siteCohomFac J I hIcof hIw B n A_disc).hi.2

private theorem siteCohomFac_mem_sh
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw) (n : ℕ)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))) :
    (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
        (strictBifibrantVertex I (siteCohomFac J I hIcof hIw B n A_disc).Z
          (siteCohomFac_bifibrant J I hIcof hIw B n A_disc)) ∈
      (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌) :=
  mem_siteSheafTopos_doldKanResolution_fibrantReplacement J I hIcof hIw
    (siteCohomRes J I hIcof hIw B A_disc) n
    (siteCohomFac_bifibrant J I hIcof hIw B n A_disc)
    (siteCohomFac J I hIcof hIw B n A_disc).i
    (siteCohomFac_weq J I hIcof hIw B n A_disc)

private abbrev siteCohomXPt
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw) (n : ℕ)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))) :
    PointedSheafPresheaf J I hIcof hIw :=
  ⟨(siteCohomFac J I hIcof hIw B n A_disc).Z,
    siteCohomFac_bifibrant J I hIcof hIw B n A_disc,
    doldKanPresheafZeroMap _ ≫ (siteCohomFac J I hIcof hIw B n A_disc).i,
    siteCohomFac_mem_sh J I hIcof hIw B n A_disc⟩

private def siteCohomXOf
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw) (n : ℕ)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))) :
    B.PointedEMPresheaf n :=
  B.mkEM (siteCohomXPt J I hIcof hIw B n A_disc)
    (B.doldKanEM (siteCohomRes J I hIcof hIw B A_disc) n (siteCohomXPt J I hIcof hIw B n A_disc)
      (siteCohomFac J I hIcof hIw B n A_disc).i rfl (siteCohomFac_weq J I hIcof hIw B n A_disc))

private theorem siteCohomEqPt
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw) (n : ℕ)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))) :
    letI := B.instCatEM n
    (B.emPresheafForget n).obj (siteCohomXOf J I hIcof hIw B n A_disc) =
      siteCohomXPt J I hIcof hIw B n A_disc :=
  B.emPresheafForget_mkEM _ _

private def siteCohomJOf
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw) (n : ℕ)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))) :
    letI := B.instCatEM n
    doldKanResolutionPresheaf J (siteCohomRes J I hIcof hIw B A_disc) n ⟶
      ((B.emPresheafForget n).obj (siteCohomXOf J I hIcof hIw B n A_disc)).F :=
  letI := B.instCatEM n
  (siteCohomFac J I hIcof hIw B n A_disc).i ≫
    eqToHom (congrArg PointedSheafPresheaf.F (siteCohomEqPt J I hIcof hIw B n A_disc)).symm

private theorem siteCohomHzOf
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw) (n : ℕ)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))) :
    letI := B.instCatEM n
    doldKanPresheafZeroMap _ ≫ siteCohomJOf J I hIcof hIw B n A_disc =
      ((B.emPresheafForget n).obj (siteCohomXOf J I hIcof hIw B n A_disc)).z := by
  let := B.instCatEM n
  have haux : ∀ {P Q : PointedSheafPresheaf J I hIcof hIw} (hPQ : P = Q)
      (k : doldKanResolutionPresheaf J (siteCohomRes J I hIcof hIw B A_disc) n ⟶ Q.F),
      doldKanPresheafZeroMap _ ≫ k = Q.z →
      doldKanPresheafZeroMap _ ≫ k ≫ eqToHom (congrArg PointedSheafPresheaf.F hPQ).symm = P.z := by
    rintro P _ rfl k hk
    simp only [eqToHom_refl, Category.comp_id]
    exact hk
  exact haux (siteCohomEqPt J I hIcof hIw B n A_disc)
    (siteCohomFac J I hIcof hIw B n A_disc).i rfl

private theorem siteCohomWeqOf'
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw) (n : ℕ)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))) :
    diagramWeakEquivalences Cᵒᵖ SSet.{u} (siteCohomJOf J I hIcof hIw B n A_disc) := by
  let := I
  let := B.instCatEM n
  dsimp only [siteCohomJOf]
  rw [← hIw]
  exact MorphismProperty.comp_mem _ _ _ (by rw [hIw]; exact siteCohomFac_weq J I hIcof hIw B n A_disc)
    (MorphismProperty.of_isIso _ _)

private theorem siteCohomTgtObj
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw)
    (hCompEM : ∀ m, letI := B.instCatEM m
      B.pointedEMPresheafToEM m ≫ eilenbergMacLaneObjectsTarget (siteSheafTopos J) m =
        nerveMap (B.emPresheafForget m) ≫ B.toPointed ≫ pointedObjectsTarget (siteSheafTopos J))
    (n : ℕ) (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    letI := B.instCatEM n
    (mapHomotopyCategory (eilenbergMacLaneObjectsTarget (siteSheafTopos J) n)).obj
      ((homotopyCategoryFunctorLarge (B.pointedEMPresheafToEM n)).obj
        (siteCohomXOf J I hIcof hIw B n A_disc)) =
    pointedSheafTargetObj J I hIcof hIw (siteCohomXPt J I hIcof hIw B n A_disc) :=
  (bridge_target_obj J I hIcof hIw B hCompEM n (siteCohomXOf J I hIcof hIw B n A_disc)).trans
    (congrArg (pointedSheafTargetObj J I hIcof hIw)
      (siteCohomEqPt J I hIcof hIw B n A_disc))

private def siteCohomTgtIso
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw)
    (hCompEM : ∀ m, letI := B.instCatEM m
      B.pointedEMPresheafToEM m ≫ eilenbergMacLaneObjectsTarget (siteSheafTopos J) m =
        nerveMap (B.emPresheafForget m) ≫ B.toPointed ≫ pointedObjectsTarget (siteSheafTopos J))
    (n : ℕ) (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    pointedSheafTargetObj J I hIcof hIw (siteCohomXPt J I hIcof hIw B n A_disc) ≅
      HomotopyCategory.mk (abelianEMTarget (isInfinityTopos_siteSheafTopos J) n A_disc) :=
  letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  letI := B.instCatEM n
  eqToIso (siteCohomTgtObj J I hIcof hIw B hCompEM n A_disc).symm ≪≫
    (mapHomotopyCategory (eilenbergMacLaneObjectsTarget (siteSheafTopos J) n)).mapIso
      (doldKanResolutionEMObjectIso B n A_disc (siteCohomRes J I hIcof hIw B A_disc)
        (siteCohomXOf J I hIcof hIw B n A_disc)
        (siteCohomJOf J I hIcof hIw B n A_disc)
        (siteCohomHzOf J I hIcof hIw B n A_disc)
        (siteCohomWeqOf' J I hIcof hIw B n A_disc))

private theorem siteCohomPi0Bij
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw) (n : ℕ)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))) :
    Function.Bijective (mapπ₀ (eHomWhiskerLeft SSet.{u}
      (constantSimplicialPresheaf (terminalPresheaf C))
      (siteCohomFac J I hIcof hIw B n A_disc).i)) := by
  have hMapWeq : simplicialGeometricWeakEquivalences
      (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf (terminalPresheaf C))
        (siteCohomFac J I hIcof hIw B n A_disc).i) :=
    weakEquivalence_mappingPrecomp_doldKanResolution_fibrantReplacement J I hIcof hIw
      (siteCohomRes J I hIcof hIw B A_disc) n
      (siteCohomFac_bifibrant J I hIcof hIw B n A_disc)
      (siteCohomFac J I hIcof hIw B n A_disc).i
      (siteCohomFac_weq J I hIcof hIw B n A_disc) (terminalPresheaf C)
  have hIso : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf (terminalPresheaf C))
        (siteCohomFac J I hIcof hIw B n A_disc).i)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hMapWeq
  exact bijective_mapπ₀_of_localized_isIso LeanFormalizations.Quasicategories.toKanHomotopyCategory _ hIso

private theorem isIso_eHomWhiskerRight_terminalIso
    {Z : Cᵒᵖ ⥤ SSet.{u}} :
    IsIso (eHomWhiskerRight SSet.{u} (terminalSimplicialPresheafIsoConstant C).inv Z) := by
  let eTerm := terminalSimplicialPresheafIsoConstant C
  refine ⟨eHomWhiskerRight SSet.{u} eTerm.hom Z, ?_, ?_⟩
  · apply SSet.hom_ext; intro m; ext α; apply NatTrans.ext; funext c; apply SSet.hom_ext; intro k; ext p
    exact congrArg (fun q ↦ ((α.app c).app k) (q, p.2))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app eTerm.hom_inv_id c) k) p.1)
  · apply SSet.hom_ext; intro m; ext α; apply NatTrans.ext; funext c; apply SSet.hom_ext; intro k; ext p
    rfl

private theorem eqToHom_conj_trans {𝒞 : Type*} [Category 𝒞]
    {x₁ x₂ x₃ y₁ y₂ y₃ : 𝒞} (h1 : x₁ = x₂) (h2 : x₂ = x₃)
    (m : x₃ ⟶ y₃) (h3 : y₁ = y₂) (h4 : y₂ = y₃) :
    eqToHom h1 ≫ (eqToHom h2 ≫ m ≫ eqToHom h4.symm) ≫ eqToHom h3.symm =
      eqToHom (h1.trans h2) ≫ m ≫ eqToHom (h3.trans h4).symm := by
  subst h1 h2 h3 h4
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private def siteCohomFFSh (J : GrothendieckTopology C) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    (mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι).FullyFaithful :=
  letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  letI := full_mapHomotopyCategory_siteSheaves_ι J
  letI := faithful_mapHomotopyCategory_siteSheaves_ι J
  Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι)

private def siteCohomFFθ (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) :
    letI : (bifibrantNerve I).Quasicategory := bifibrantNerve_quasicategory C I hIcof hIw
    (mapHomotopyCategory (injectivePresheafComparison C I hIcof hIw)).FullyFaithful :=
  letI : (bifibrantNerve I).Quasicategory := bifibrantNerve_quasicategory C I hIcof hIw
  letI := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    (injectivePresheafComparison C I hIcof hIw)
    (injectivePresheafComparison_categoricalEquivalence C I hIcof hIw)).isEquivalence_mapHomotopyCategory
  Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory (injectivePresheafComparison C I hIcof hIw))

private def siteCohomFFC (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) :
    letI : (bifibrantNerve I).Quasicategory := bifibrantNerve_quasicategory C I hIcof hIw
    (nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u} (BifibrantSubcategory I))).FullyFaithful :=
  letI : (bifibrantNerve I).Quasicategory := bifibrantNerve_quasicategory C I hIcof hIw
  Functor.FullyFaithful.ofFullyFaithful
    (nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u} (BifibrantSubcategory I)))

private def siteCohomToposToPi0
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw)
    (hCompEM : ∀ m, letI := B.instCatEM m
      B.pointedEMPresheafToEM m ≫ eilenbergMacLaneObjectsTarget (siteSheafTopos J) m =
        nerveMap (B.emPresheafForget m) ≫ B.toPointed ≫ pointedObjectsTarget (siteSheafTopos J))
    (n : ℕ) (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    (HomotopyCategory.mk (siteTerminalVertex J I hIcof hIw) ⟶
      HomotopyCategory.mk (abelianEMTarget (isInfinityTopos_siteSheafTopos J) n A_disc)) ≃
      π₀ (simplicialPresheafMappingSpace (terminalSimplicialPresheaf C)
        (siteCohomFac J I hIcof hIw B n A_disc).Z) :=
  letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  letI : (bifibrantNerve I).Quasicategory := bifibrantNerve_quasicategory C I hIcof hIw
  ((siteCohomTgtIso J I hIcof hIw B hCompEM n A_disc).symm.homToEquiv)
    |>.trans ((siteCohomFFSh J).homEquiv
      (X := HomotopyCategory.mk (siteTerminalVertex J I hIcof hIw))
      (Y := pointedSheafTargetObj J I hIcof hIw (siteCohomXPt J I hIcof hIw B n A_disc)))
    |>.trans ((siteCohomFFθ I hIcof hIw).homEquiv
      (X := HomotopyCategory.mk (strictBifibrantVertex I (terminalSimplicialPresheaf C)
        (bifibrantFor_terminalSimplicialPresheaf I hIcof)))
      (Y := HomotopyCategory.mk (strictBifibrantVertex I (siteCohomFac J I hIcof hIw B n A_disc).Z
        (siteCohomFac_bifibrant J I hIcof hIw B n A_disc)))).symm
    |>.trans ((siteCohomFFC I hIcof hIw).homEquiv
      (X := HomotopyCategory.mk (strictBifibrantVertex I (terminalSimplicialPresheaf C)
        (bifibrantFor_terminalSimplicialPresheaf I hIcof)))
      (Y := HomotopyCategory.mk (strictBifibrantVertex I (siteCohomFac J I hIcof hIw B n A_disc).Z
        (siteCohomFac_bifibrant J I hIcof hIw B n A_disc))))

private def siteCohomPi0ToH
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw) (n : ℕ)
    (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))) :
    π₀ (simplicialPresheafMappingSpace (terminalSimplicialPresheaf C)
        (siteCohomFac J I hIcof hIw B n A_disc).Z) ≃
      Sheaf.H (B.commGrpEquiv.functor.obj A_disc) n :=
  letI := arbitrarySiteGlobalSectionsFunctor_additive J
  letI := discretePresheafSectionsFunctor_additive (terminalPresheaf C)
  letI := isIso_eHomWhiskerRight_terminalIso (Z := (siteCohomFac J I hIcof hIw B n A_disc).Z)
  (Equiv.ofBijective
      (mapπ₀ (eHomWhiskerRight SSet.{u} (terminalSimplicialPresheafIsoConstant C).inv
        (siteCohomFac J I hIcof hIw B n A_disc).Z))
      (bijective_mapπ₀_of_isIso _))
    |>.trans (Equiv.ofBijective _ (siteCohomPi0Bij J I hIcof hIw B n A_disc)).symm
    |>.trans (Equiv.ofBijective (mapπ₀ (simplicialPresheafMappingSpaceConstantDoldKanIso (terminalPresheaf C)
      (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
        (truncatedResolutionChain (siteCohomRes J I hIcof hIw B A_disc) n))).hom)
      (bijective_mapπ₀_of_isIso _))
    |>.trans (doldKanPiZeroEquivHomologyZeroNatural _)
    |>.trans ((forget AddCommGrpCat.{u}).mapIso
      (HomologicalComplex.homologyMapIso
        (siteCohomCompComplex J (truncatedResolutionChain (siteCohomRes J I hIcof hIw B A_disc) n)) 0)).toEquiv
    |>.trans ((forget AddCommGrpCat.{u}).mapIso
      (truncatedResolutionHomologyZeroIso J (siteCohomRes J I hIcof hIw B A_disc) n)).toEquiv
    |>.trans ((forget AddCommGrpCat.{u}).mapIso
      ((siteCohomRes J I hIcof hIw B A_disc).isoRightDerivedObj
        (arbitrarySiteGlobalSectionsFunctor J) n).symm).toEquiv
    |>.trans ((forget AddCommGrpCat.{u}).mapIso
      ((sheafCohomologyIsoRightDerived_arbitrarySite J n).app
        (B.commGrpEquiv.functor.obj A_disc)).symm).toEquiv

private def siteCohomEquiv
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw)
    (hCompEM : ∀ m, letI := B.instCatEM m
      B.pointedEMPresheafToEM m ≫ eilenbergMacLaneObjectsTarget (siteSheafTopos J) m =
        nerveMap (B.emPresheafForget m) ≫ B.toPointed ≫ pointedObjectsTarget (siteSheafTopos J))
    (n : ℕ) (A_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    (HomotopyCategory.mk (siteTerminalVertex J I hIcof hIw) ⟶
      HomotopyCategory.mk (abelianEMTarget (isInfinityTopos_siteSheafTopos J) n A_disc)) ≃
      ULift.{u + 1} (Multiplicative (Sheaf.H (B.commGrpEquiv.functor.obj A_disc) n)) :=
  letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  (siteCohomToposToPi0 J I hIcof hIw B hCompEM n A_disc)
    |>.trans (siteCohomPi0ToH J I hIcof hIw B n A_disc)
    |>.trans (Multiplicative.ofAdd.trans Equiv.ulift.symm)

private theorem siteCohomNatTgt
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw)
    (hCompEM : ∀ m, letI := B.instCatEM m
      B.pointedEMPresheafToEM m ≫ eilenbergMacLaneObjectsTarget (siteSheafTopos J) m =
        nerveMap (B.emPresheafForget m) ≫ B.toPointed ≫ pointedObjectsTarget (siteSheafTopos J))
    (hTgt : B.toPointed ≫ pointedObjectsTarget (siteSheafTopos J) ≫
        (sheavesOnSite (nerveTopology J)).ι =
      strictBifibrantNerveLarge I
        ({ obj := fun X : PointedSheafPresheaf J I hIcof hIw ↦ X.F
           map := fun {X Y} (f : X ⟶ Y) ↦ f.hom }) (fun X ↦ X.hF) ≫
        injectivePresheafComparison C I hIcof hIw)
    (hTruncMap : ∀ {A B_sh : Sheaf J AddCommGrpCat.{u}}
      {RA : InjectiveResolution A} {RB : InjectiveResolution B_sh}
      (φ : RA.cocomplex ⟶ RB.cocomplex) (m : ℕ),
      B.truncatedResolutionChainMap φ m = truncatedResolutionChainMap φ m)
    (n : ℕ) {A_disc B_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))}
    (f : A_disc ⟶ B_disc)
    (φ : (siteCohomRes J I hIcof hIw B A_disc).cocomplex ⟶
      (siteCohomRes J I hIcof hIw B B_disc).cocomplex)
    (hcomm : (siteCohomRes J I hIcof hIw B A_disc).ι.f 0 ≫ φ.f 0 =
      B.commGrpEquiv.functor.map f ≫ (siteCohomRes J I hIcof hIw B B_disc).ι.f 0)
    (gRaw : (siteCohomFac J I hIcof hIw B n A_disc).Z ⟶
      (siteCohomFac J I hIcof hIw B n B_disc).Z)
    (hgRaw : (siteCohomFac J I hIcof hIw B n A_disc).i ≫ gRaw =
      doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
        (truncatedResolutionChainMap φ n)) ≫ (siteCohomFac J I hIcof hIw B n B_disc).i) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    homMk (siteSheafEdge J I hIcof hIw
        (siteCohomXPt J I hIcof hIw B n A_disc).hF
        (siteCohomXPt J I hIcof hIw B n B_disc).hF
        (siteCohomXPt J I hIcof hIw B n A_disc).hSh
        (siteCohomXPt J I hIcof hIw B n B_disc).hSh gRaw) ≫
      (siteCohomTgtIso J I hIcof hIw B hCompEM n B_disc).hom =
    (siteCohomTgtIso J I hIcof hIw B hCompEM n A_disc).hom ≫
      (abelianEMTargetFunctor (isInfinityTopos_siteSheafTopos J) n).map f := by
  let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  let hX := isInfinityTopos_siteSheafTopos J
  let := B.instCatEM n
  let resOf := siteCohomRes J I hIcof hIw B
  let facOf := siteCohomFac J I hIcof hIw B n
  let XPtOf := siteCohomXPt J I hIcof hIw B n
  let XOf := siteCohomXOf J I hIcof hIw B n
  have hEqPt := siteCohomEqPt J I hIcof hIw B n
  let jOf := siteCohomJOf J I hIcof hIw B n
  have hzOf := siteCohomHzOf J I hIcof hIw B n
  have hWeqOf' := siteCohomWeqOf' J I hIcof hIw B n
  have hTgtObj := siteCohomTgtObj J I hIcof hIw B hCompEM n
  let ψ := doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
    (truncatedResolutionChainMap φ n))
  have hZero : doldKanPresheafZeroMap _ ≫ ψ = doldKanPresheafZeroMap _ := by
    apply NatTrans.ext; funext c; apply SSet.hom_ext; intro m; ext _
    let K₁ : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ :=
      ((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
        (truncatedResolutionChain (resOf A_disc) n)
    let K₂ : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ :=
      ((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
        (truncatedResolutionChain (resOf B_disc) n)
    let fm : (Abelian.DoldKan.Γ.obj K₁).obj m ⟶ (Abelian.DoldKan.Γ.obj K₂).obj m :=
      (Abelian.DoldKan.Γ.map (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
        (truncatedResolutionChainMap φ n))).app m
    let c₁ : (Abelian.DoldKan.Γ.obj K₁).obj (op ⦋0⦌) ⟶ (Abelian.DoldKan.Γ.obj K₁).obj m :=
      (Abelian.DoldKan.Γ.obj K₁).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
    let c₂ : (Abelian.DoldKan.Γ.obj K₂).obj (op ⦋0⦌) ⟶ (Abelian.DoldKan.Γ.obj K₂).obj m :=
      (Abelian.DoldKan.Γ.obj K₂).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
    change (fm.app c) ((c₁.app c) 0) = (c₂.app c) 0
    rw [map_zero, map_zero, map_zero]
  let fPt : XPtOf A_disc ⟶ XPtOf B_disc :=
    ⟨gRaw, by
      change (doldKanPresheafZeroMap _ ≫ (facOf A_disc).i) ≫ gRaw =
        doldKanPresheafZeroMap _ ≫ (facOf B_disc).i
      rw [Category.assoc, hgRaw, ← Category.assoc, hZero]⟩
  let Fφ : XOf A_disc ⟶ XOf B_disc :=
    B.emHomMk (eqToHom (hEqPt A_disc) ≫ fPt ≫ eqToHom (hEqPt B_disc).symm)
  have hgRaw' : jOf A_disc ≫ ((B.emPresheafForget n).map Fφ).hom =
      doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
        (B.truncatedResolutionChainMap φ n)) ≫ jOf B_disc := by
    rw [hTruncMap φ n]
    have hMapF : (B.emPresheafForget n).map Fφ =
        eqToHom (hEqPt A_disc) ≫ fPt ≫ eqToHom (hEqPt B_disc).symm :=
      B.emPresheafForget_map_emHomMk _
    rw [hMapF]
    have haux : ∀ {P₁ Q₁ P₂ Q₂ : PointedSheafPresheaf J I hIcof hIw}
        (h1 : P₁ = Q₁) (h2 : P₂ = Q₂) (m : Q₁ ⟶ Q₂)
        (k₁ : doldKanResolutionPresheaf J (resOf A_disc) n ⟶ Q₁.F)
        (k₂ : doldKanResolutionPresheaf J (resOf B_disc) n ⟶ Q₂.F),
        k₁ ≫ m.hom = ψ ≫ k₂ →
        (k₁ ≫ eqToHom (congrArg PointedSheafPresheaf.F h1).symm) ≫
          (eqToHom h1 ≫ m ≫ eqToHom h2.symm).hom =
        ψ ≫ k₂ ≫ eqToHom (congrArg PointedSheafPresheaf.F h2).symm := by
      rintro P₁ _ P₂ _ rfl rfl m k₁ k₂ h
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact h
    dsimp only [jOf, siteCohomJOf]
    exact haux (hEqPt A_disc) (hEqPt B_disc) fPt (facOf A_disc).i (facOf B_disc).i hgRaw
  have hEM := doldKanResolutionEMObjectIso_naturality B n f (resOf A_disc) (resOf B_disc)
    φ hcomm (XOf A_disc) (XOf B_disc) (jOf A_disc) (jOf B_disc) (hzOf A_disc) (hzOf B_disc)
    (hWeqOf' A_disc) (hWeqOf' B_disc) Fφ hgRaw'
  have hT := congrArg (mapHomotopyCategory (eilenbergMacLaneObjectsTarget (siteSheafTopos J) n)).map hEM
  simp only [Functor.map_comp] at hT
  have hLeft :
      (mapHomotopyCategory (eilenbergMacLaneObjectsTarget (siteSheafTopos J) n)).map
          ((homotopyCategoryFunctorLarge (B.pointedEMPresheafToEM n)).map Fφ) =
        eqToHom (hTgtObj A_disc) ≫
          homMk (siteSheafEdge J I hIcof hIw (XPtOf A_disc).hF (XPtOf B_disc).hF
            (XPtOf A_disc).hSh (XPtOf B_disc).hSh fPt.hom) ≫
          eqToHom (hTgtObj B_disc).symm := by
    rw [bridge_target_map J I hIcof hIw B hCompEM hTgt n (XOf A_disc) (XOf B_disc) Fφ]
    rw [homMk_siteSheafEdge_of_eq J I hIcof hIw (hEqPt A_disc) (hEqPt B_disc)
      ((B.emPresheafForget n).map Fφ) fPt (B.emPresheafForget_map_emHomMk _)]
    exact eqToHom_conj_trans
      (bridge_target_obj J I hIcof hIw B hCompEM n (XOf A_disc))
      (congrArg (pointedSheafTargetObj J I hIcof hIw) (hEqPt A_disc))
      (homMk (siteSheafEdge J I hIcof hIw (XPtOf A_disc).hF (XPtOf B_disc).hF
        (XPtOf A_disc).hSh (XPtOf B_disc).hSh fPt.hom))
      (bridge_target_obj J I hIcof hIw B hCompEM n (XOf B_disc))
      (congrArg (pointedSheafTargetObj J I hIcof hIw) (hEqPt B_disc))
  have h1 : homMk (siteSheafEdge J I hIcof hIw (XPtOf A_disc).hF (XPtOf B_disc).hF
        (XPtOf A_disc).hSh (XPtOf B_disc).hSh gRaw) ≫
      eqToHom (hTgtObj B_disc).symm =
      eqToHom (hTgtObj A_disc).symm ≫
        (mapHomotopyCategory (eilenbergMacLaneObjectsTarget (siteSheafTopos J) n)).map
          ((homotopyCategoryFunctorLarge (B.pointedEMPresheafToEM n)).map Fφ) := by
    rw [hLeft, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hMapComp :
      (mapHomotopyCategory (eilenbergMacLaneObjectsTarget (siteSheafTopos J) n)).map
        ((homotopyCategoryFunctor (abelianClassifyingMap hX n)).map f) =
      (abelianEMTargetFunctor hX n).map f := by
    have hF : mapHomotopyCategory (abelianClassifyingMap hX n ≫
          eilenbergMacLaneObjectsTarget (siteSheafTopos J) n) =
        mapHomotopyCategory (abelianClassifyingMap hX n) ⋙
          mapHomotopyCategory (eilenbergMacLaneObjectsTarget (siteSheafTopos J) n) :=
      congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)
    have h := Functor.congr_hom hF
      ((CohomologyProductFunctoriality.toNerveHomotopyCategory _).map f)
    simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id] at h
    exact h.symm
  dsimp only [siteCohomTgtIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso]
  rw [← Category.assoc, h1, Category.assoc, hT, ← Category.assoc, hMapComp]

private theorem siteCohomToposToPi0_naturality
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw)
    (hCompEM : ∀ m, letI := B.instCatEM m
      B.pointedEMPresheafToEM m ≫ eilenbergMacLaneObjectsTarget (siteSheafTopos J) m =
        nerveMap (B.emPresheafForget m) ≫ B.toPointed ≫ pointedObjectsTarget (siteSheafTopos J))
    (hTgt : B.toPointed ≫ pointedObjectsTarget (siteSheafTopos J) ≫
        (sheavesOnSite (nerveTopology J)).ι =
      strictBifibrantNerveLarge I
        ({ obj := fun X : PointedSheafPresheaf J I hIcof hIw ↦ X.F
           map := fun {X Y} (f : X ⟶ Y) ↦ f.hom }) (fun X ↦ X.hF) ≫
        injectivePresheafComparison C I hIcof hIw)
    (hTruncMap : ∀ {A B_sh : Sheaf J AddCommGrpCat.{u}}
      {RA : InjectiveResolution A} {RB : InjectiveResolution B_sh}
      (φ : RA.cocomplex ⟶ RB.cocomplex) (m : ℕ),
      B.truncatedResolutionChainMap φ m = truncatedResolutionChainMap φ m)
    (n : ℕ) {A_disc B_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))}
    (f : A_disc ⟶ B_disc)
    (φ : (siteCohomRes J I hIcof hIw B A_disc).cocomplex ⟶
      (siteCohomRes J I hIcof hIw B B_disc).cocomplex)
    (hcomm : (siteCohomRes J I hIcof hIw B A_disc).ι.f 0 ≫ φ.f 0 =
      B.commGrpEquiv.functor.map f ≫ (siteCohomRes J I hIcof hIw B B_disc).ι.f 0)
    (gRaw : (siteCohomFac J I hIcof hIw B n A_disc).Z ⟶
      (siteCohomFac J I hIcof hIw B n B_disc).Z)
    (hgRaw : (siteCohomFac J I hIcof hIw B n A_disc).i ≫ gRaw =
      doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
        (truncatedResolutionChainMap φ n)) ≫ (siteCohomFac J I hIcof hIw B n B_disc).i)
    (α : letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
      HomotopyCategory.mk (siteTerminalVertex J I hIcof hIw) ⟶
        HomotopyCategory.mk (abelianEMTarget (isInfinityTopos_siteSheafTopos J) n A_disc)) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    siteCohomToposToPi0 J I hIcof hIw B hCompEM n B_disc
        (α ≫ (abelianEMTargetFunctor (isInfinityTopos_siteSheafTopos J) n).map f) =
      mapπ₀ (eHomWhiskerLeft SSet.{u} (terminalSimplicialPresheaf C) gRaw)
        (siteCohomToposToPi0 J I hIcof hIw B hCompEM n A_disc α) := by
  let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  let hX := isInfinityTopos_siteSheafTopos J
  let : (bifibrantNerve I).Quasicategory := bifibrantNerve_quasicategory C I hIcof hIw
  let t₀ := siteTerminalVertex J I hIcof hIw
  let θ := injectivePresheafComparison C I hIcof hIw
  let hTermBif := bifibrantFor_terminalSimplicialPresheaf I hIcof
  let ffSh := siteCohomFFSh J
  let ffθ := siteCohomFFθ I hIcof hIw
  let ffC := siteCohomFFC I hIcof hIw
  let facOf := siteCohomFac J I hIcof hIw B n
  let XPtOf := siteCohomXPt J I hIcof hIw B n
  let eTgtOf := siteCohomTgtIso J I hIcof hIw B hCompEM n
  let eSh := siteSheafEdge J I hIcof hIw (XPtOf A_disc).hF (XPtOf B_disc).hF
    (XPtOf A_disc).hSh (XPtOf B_disc).hSh gRaw
  let eBif := strictBifibrantEdge I (XPtOf A_disc).hF (XPtOf B_disc).hF gRaw
  have hNatTgt := siteCohomNatTgt J I hIcof hIw B hCompEM hTgt hTruncMap n f φ hcomm gRaw hgRaw
  have hS1 : (α ≫ (abelianEMTargetFunctor hX n).map f) ≫ (eTgtOf B_disc).inv =
      (α ≫ (eTgtOf A_disc).inv) ≫ homMk eSh := by
    rw [← cancel_mono (eTgtOf B_disc).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, hNatTgt, ← Category.assoc, Category.assoc α, Iso.inv_hom_id, Category.comp_id]
  let uA : HomotopyCategory.mk (strictBifibrantVertex I (terminalSimplicialPresheaf C) hTermBif) ⟶
      HomotopyCategory.mk (strictBifibrantVertex I (facOf A_disc).Z (XPtOf A_disc).hF) :=
    (ffθ.homEquiv (X := HomotopyCategory.mk (strictBifibrantVertex I (terminalSimplicialPresheaf C) hTermBif))
        (Y := HomotopyCategory.mk (strictBifibrantVertex I (facOf A_disc).Z (XPtOf A_disc).hF))).symm
      (ffSh.homEquiv (X := HomotopyCategory.mk t₀)
        (Y := pointedSheafTargetObj J I hIcof hIw (XPtOf A_disc))
        (α ≫ (eTgtOf A_disc).inv))
  let uB : HomotopyCategory.mk (strictBifibrantVertex I (terminalSimplicialPresheaf C) hTermBif) ⟶
      HomotopyCategory.mk (strictBifibrantVertex I (facOf B_disc).Z (XPtOf B_disc).hF) :=
    (ffθ.homEquiv (X := HomotopyCategory.mk (strictBifibrantVertex I (terminalSimplicialPresheaf C) hTermBif))
        (Y := HomotopyCategory.mk (strictBifibrantVertex I (facOf B_disc).Z (XPtOf B_disc).hF))).symm
      (ffSh.homEquiv (X := HomotopyCategory.mk t₀)
        (Y := pointedSheafTargetObj J I hIcof hIw (XPtOf B_disc))
        ((α ≫ (eTgtOf A_disc).inv) ≫ homMk eSh))
  have hMapSh : (mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι).map (homMk eSh) =
      (mapHomotopyCategory θ).map (homMk eBif) := by
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
    exact congrArg homMk (Edge.ext (siteSheafEdge_ι J I hIcof hIw (XPtOf A_disc).hF (XPtOf B_disc).hF
      (XPtOf A_disc).hSh (XPtOf B_disc).hSh gRaw))
  have hPre : uB = uA ≫ homMk eBif := by
    apply ffθ.map_injective
    change ffθ.homEquiv uB = (mapHomotopyCategory θ).map (uA ≫ homMk eBif)
    rw [Functor.map_comp, Equiv.apply_symm_apply]
    change (mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι).map
        ((α ≫ (eTgtOf A_disc).inv) ≫ homMk eSh) =
      ffθ.homEquiv uA ≫ (mapHomotopyCategory θ).map (homMk eBif)
    rw [Equiv.apply_symm_apply, Functor.map_comp, hMapSh]
    rfl
  change ffC.homEquiv
      ((ffθ.homEquiv (X := HomotopyCategory.mk (strictBifibrantVertex I (terminalSimplicialPresheaf C) hTermBif))
          (Y := HomotopyCategory.mk (strictBifibrantVertex I (facOf B_disc).Z (XPtOf B_disc).hF))).symm
        (ffSh.homEquiv (X := HomotopyCategory.mk t₀)
          (Y := pointedSheafTargetObj J I hIcof hIw (XPtOf B_disc))
          ((α ≫ (abelianEMTargetFunctor hX n).map f) ≫ (eTgtOf B_disc).inv))) =
    mapπ₀ (eHomWhiskerLeft SSet.{u} (terminalSimplicialPresheaf C) gRaw) (ffC.homEquiv uA)
  rw [hS1]
  change (nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u} (BifibrantSubcategory I))).map uB =
    mapπ₀ (eHomWhiskerLeft SSet.{u} (terminalSimplicialPresheaf C) gRaw)
      ((nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u} (BifibrantSubcategory I))).map uA)
  rw [hPre]
  exact nerveHomotopyCategoryToComponents_comp_strictBifibrantEdge I hIcof hIw
    hTermBif (XPtOf A_disc).hF (XPtOf B_disc).hF gRaw uA

private theorem siteCohomPi0ToH_naturality
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw) (n : ℕ)
    {A_disc B_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))}
    (f : A_disc ⟶ B_disc)
    (φ : (siteCohomRes J I hIcof hIw B A_disc).cocomplex ⟶
      (siteCohomRes J I hIcof hIw B B_disc).cocomplex)
    (hcomm : (siteCohomRes J I hIcof hIw B A_disc).ι.f 0 ≫ φ.f 0 =
      B.commGrpEquiv.functor.map f ≫ (siteCohomRes J I hIcof hIw B B_disc).ι.f 0)
    (gRaw : (siteCohomFac J I hIcof hIw B n A_disc).Z ⟶
      (siteCohomFac J I hIcof hIw B n B_disc).Z)
    (hgRaw : (siteCohomFac J I hIcof hIw B n A_disc).i ≫ gRaw =
      doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
        (truncatedResolutionChainMap φ n)) ≫ (siteCohomFac J I hIcof hIw B n B_disc).i)
    (x : π₀ (simplicialPresheafMappingSpace (terminalSimplicialPresheaf C)
      (siteCohomFac J I hIcof hIw B n A_disc).Z)) :
    siteCohomPi0ToH J I hIcof hIw B n B_disc
        (mapπ₀ (eHomWhiskerLeft SSet.{u} (terminalSimplicialPresheaf C) gRaw) x) =
      ((Sheaf.functorH J n).map (B.commGrpEquiv.functor.map f))
        (siteCohomPi0ToH J I hIcof hIw B n A_disc x) := by
  let Γ₁ := arbitrarySiteGlobalSectionsFunctor J
  let := arbitrarySiteGlobalSectionsFunctor_additive J
  let := discretePresheafSectionsFunctor_additive (terminalPresheaf C)
  let eTerm := terminalSimplicialPresheafIsoConstant C
  let resOf := siteCohomRes J I hIcof hIw B
  let facOf := siteCohomFac J I hIcof hIw B n
  have hPi0Bij := siteCohomPi0Bij J I hIcof hIw B n
  let eCompComplex := siteCohomCompComplex J
  let ψ := doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
    (truncatedResolutionChainMap φ n))
  have hS3 : ∀ x' : π₀ (simplicialPresheafMappingSpace (terminalSimplicialPresheaf C) (facOf A_disc).Z),
      mapπ₀ (eHomWhiskerRight SSet.{u} eTerm.inv (facOf B_disc).Z)
        (mapπ₀ (eHomWhiskerLeft SSet.{u} (terminalSimplicialPresheaf C) gRaw) x') =
      mapπ₀ (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf (terminalPresheaf C)) gRaw)
        (mapπ₀ (eHomWhiskerRight SSet.{u} eTerm.inv (facOf A_disc).Z) x') := by
    intro x'
    rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply]
    have hW : eHomWhiskerLeft SSet.{u} (terminalSimplicialPresheaf C) gRaw ≫
        eHomWhiskerRight SSet.{u} eTerm.inv (facOf B_disc).Z =
      eHomWhiskerRight SSet.{u} eTerm.inv (facOf A_disc).Z ≫
        eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf (terminalPresheaf C)) gRaw := by
      apply SSet.hom_ext; intro m; ext β; apply NatTrans.ext; funext c; apply SSet.hom_ext; intro k; ext p
      rfl
    rw [hW]
  have hS4 : ∀ y : π₀ (simplicialPresheafMappingSpace (constantSimplicialPresheaf (terminalPresheaf C)) (facOf A_disc).Z),
      (Equiv.ofBijective _ (hPi0Bij B_disc)).symm
        (mapπ₀ (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf (terminalPresheaf C)) gRaw) y) =
      mapπ₀ (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf (terminalPresheaf C)) ψ)
        ((Equiv.ofBijective _ (hPi0Bij A_disc)).symm y) := by
    intro y
    apply (Equiv.ofBijective _ (hPi0Bij B_disc)).injective
    rw [Equiv.apply_symm_apply]
    change mapπ₀ (eHomWhiskerLeft SSet.{u} _ gRaw) y =
      mapπ₀ (eHomWhiskerLeft SSet.{u} _ (facOf B_disc).i)
        (mapπ₀ (eHomWhiskerLeft SSet.{u} _ ψ) ((Equiv.ofBijective _ (hPi0Bij A_disc)).symm y))
    rw [← mapπ₀_comp_apply]
    have hComm : eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf (terminalPresheaf C)) ψ ≫
        eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf (terminalPresheaf C)) (facOf B_disc).i =
        eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf (terminalPresheaf C)) (facOf A_disc).i ≫
        eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf (terminalPresheaf C)) gRaw := by
      apply SSet.hom_ext; intro m; ext β; apply NatTrans.ext; funext c; apply SSet.hom_ext; intro k; ext p
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hgRaw.symm c) k) _
    rw [hComm, mapπ₀_comp_apply]
    exact congrArg (mapπ₀ _) ((Equiv.ofBijective _ (hPi0Bij A_disc)).apply_symm_apply y).symm
  have hS5 : ∀ z,
      mapπ₀ (simplicialPresheafMappingSpaceConstantDoldKanIso (terminalPresheaf C) _).hom
        (mapπ₀ (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf (terminalPresheaf C)) ψ) z) =
      mapπ₀ (doldKanSSetMap (((discretePresheafSectionsFunctor (terminalPresheaf C)).mapHomologicalComplex _).map
          (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
            (truncatedResolutionChainMap φ n))))
        (mapπ₀ (simplicialPresheafMappingSpaceConstantDoldKanIso (terminalPresheaf C) _).hom z) := by
    intro z
    rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply]
    exact congrArg (fun k ↦ mapπ₀ k z)
      (simplicialPresheafMappingSpaceConstantDoldKanIso_naturality_right (terminalPresheaf C)
        (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
          (truncatedResolutionChainMap φ n)))
  have hS6 := fun w ↦ doldKanPiZeroEquivHomologyZeroNatural_naturality
    (((discretePresheafSectionsFunctor (terminalPresheaf C)).mapHomologicalComplex _).map
      (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
        (truncatedResolutionChainMap φ n))) w
  have hS6b : ∀ u,
      (HomologicalComplex.homologyMapIso (eCompComplex (truncatedResolutionChain (resOf B_disc) n)) 0).hom
        (HomologicalComplex.homologyMap
          (((discretePresheafSectionsFunctor (terminalPresheaf C)).mapHomologicalComplex _).map
            (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
              (truncatedResolutionChainMap φ n))) 0 u) =
      HomologicalComplex.homologyMap ((Γ₁.mapHomologicalComplex _).map
          (truncatedResolutionChainMap φ n)) 0
        ((HomologicalComplex.homologyMapIso (eCompComplex (truncatedResolutionChain (resOf A_disc) n)) 0).hom u) := by
    intro u
    have hNatC : ((discretePresheafSectionsFunctor (terminalPresheaf C)).mapHomologicalComplex _).map
          (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
            (truncatedResolutionChainMap φ n)) ≫
        (eCompComplex (truncatedResolutionChain (resOf B_disc) n)).hom =
      (eCompComplex (truncatedResolutionChain (resOf A_disc) n)).hom ≫
        (Γ₁.mapHomologicalComplex _).map (truncatedResolutionChainMap φ n) := by
      ext k; simp [eCompComplex]; rfl
    have h := congrArg (fun m ↦ HomologicalComplex.homologyMap m 0) hNatC
    simp only [HomologicalComplex.homologyMap_comp] at h
    exact ConcreteCategory.congr_hom h u
  have hS7 := fun v ↦ ConcreteCategory.congr_hom
    (truncatedResolutionHomologyZeroIso_naturality J (resOf A_disc) (resOf B_disc) φ n) v
  have hS8 := fun u ↦ ConcreteCategory.congr_hom
    (InjectiveResolution.isoRightDerivedObj_inv_naturality
      (B.commGrpEquiv.functor.map f) (resOf A_disc) (resOf B_disc)
      φ hcomm Γ₁ n) u
  have hS9 := fun s ↦ ConcreteCategory.congr_hom
    ((sheafCohomologyIsoRightDerived_arbitrarySite J n).inv.naturality
      (B.commGrpEquiv.functor.map f)) s
  change ((sheafCohomologyIsoRightDerived_arbitrarySite J n).inv.app _)
    (((resOf B_disc).isoRightDerivedObj Γ₁ n).inv
      ((truncatedResolutionHomologyZeroIso J (resOf B_disc) n).hom
        ((HomologicalComplex.homologyMapIso (eCompComplex (truncatedResolutionChain (resOf B_disc) n)) 0).hom
          (doldKanPiZeroEquivHomologyZeroNatural _
            (mapπ₀ (simplicialPresheafMappingSpaceConstantDoldKanIso (terminalPresheaf C) _).hom
              ((Equiv.ofBijective _ (hPi0Bij B_disc)).symm
                (mapπ₀ (eHomWhiskerRight SSet.{u} eTerm.inv (facOf B_disc).Z)
                  (mapπ₀ (eHomWhiskerLeft SSet.{u} (terminalSimplicialPresheaf C) gRaw) x)))))))) =
    ((Sheaf.functorH J n).map (B.commGrpEquiv.functor.map f))
      (((sheafCohomologyIsoRightDerived_arbitrarySite J n).inv.app _)
        (((resOf A_disc).isoRightDerivedObj Γ₁ n).inv
          ((truncatedResolutionHomologyZeroIso J (resOf A_disc) n).hom
            ((HomologicalComplex.homologyMapIso (eCompComplex (truncatedResolutionChain (resOf A_disc) n)) 0).hom
              (doldKanPiZeroEquivHomologyZeroNatural _
                (mapπ₀ (simplicialPresheafMappingSpaceConstantDoldKanIso (terminalPresheaf C) _).hom
                  ((Equiv.ofBijective _ (hPi0Bij A_disc)).symm
                    (mapπ₀ (eHomWhiskerRight SSet.{u} eTerm.inv (facOf A_disc).Z) x))))))))
  rw [hS3, hS4, hS5, hS6, hS6b]
  exact (congrArg (((sheafCohomologyIsoRightDerived_arbitrarySite J n).inv.app _) ∘
      ((resOf B_disc).isoRightDerivedObj Γ₁ n).inv) (hS7 _)).trans
    ((congrArg ((sheafCohomologyIsoRightDerived_arbitrarySite J n).inv.app _) (hS8 _).symm).trans
      (hS9 _))

private theorem siteCohomEquiv_naturality
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw)
    (hCompEM : ∀ m, letI := B.instCatEM m
      B.pointedEMPresheafToEM m ≫ eilenbergMacLaneObjectsTarget (siteSheafTopos J) m =
        nerveMap (B.emPresheafForget m) ≫ B.toPointed ≫ pointedObjectsTarget (siteSheafTopos J))
    (hTgt : B.toPointed ≫ pointedObjectsTarget (siteSheafTopos J) ≫
        (sheavesOnSite (nerveTopology J)).ι =
      strictBifibrantNerveLarge I
        ({ obj := fun X : PointedSheafPresheaf J I hIcof hIw ↦ X.F
           map := fun {X Y} (f : X ⟶ Y) ↦ f.hom }) (fun X ↦ X.hF) ≫
        injectivePresheafComparison C I hIcof hIw)
    (hTruncMap : ∀ {A B_sh : Sheaf J AddCommGrpCat.{u}}
      {RA : InjectiveResolution A} {RB : InjectiveResolution B_sh}
      (φ : RA.cocomplex ⟶ RB.cocomplex) (m : ℕ),
      B.truncatedResolutionChainMap φ m = truncatedResolutionChainMap φ m)
    (n : ℕ) {A_disc B_disc : CommGrp (discreteObjectsCategory (siteSheafTopos J))}
    (f : A_disc ⟶ B_disc) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    (abelianEMTargetFunctor (isInfinityTopos_siteSheafTopos J) n ⋙
      coyoneda.obj (op (HomotopyCategory.mk (siteTerminalVertex J I hIcof hIw)))).map f ≫
      (Equiv.toIso (siteCohomEquiv J I hIcof hIw B hCompEM n B_disc)).hom =
      (Equiv.toIso (siteCohomEquiv J I hIcof hIw B hCompEM n A_disc)).hom ≫
        (B.commGrpEquiv.functor ⋙ Sheaf.functorH J n ⋙
          AddCommGrpCat.toCommGrp ⋙ CommGrpCat.uliftFunctor.{u + 1, u} ⋙
          forget CommGrpCat.{u + 1}).map f := by
  let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  let resOf := siteCohomRes J I hIcof hIw B
  let facOf := siteCohomFac J I hIcof hIw B n
  have hBifOf := siteCohomFac_bifibrant J I hIcof hIw B n
  let φ : (resOf A_disc).cocomplex ⟶ (resOf B_disc).cocomplex :=
    InjectiveResolution.desc (B.commGrpEquiv.functor.map f)
      (resOf B_disc) (resOf A_disc)
  have hcomm : (resOf A_disc).ι.f 0 ≫ φ.f 0 =
      B.commGrpEquiv.functor.map f ≫ (resOf B_disc).ι.f 0 :=
    InjectiveResolution.desc_commutes_zero _ (resOf B_disc) (resOf A_disc)
  let ψ := doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
    (truncatedResolutionChainMap φ n))
  let gRaw : (facOf A_disc).Z ⟶ (facOf B_disc).Z := by
    let := I
    have hFibB : Fibration (terminal.from (facOf B_disc).Z) := (isFibrant_iff _).1 (hBifOf B_disc).2
    have hTrivA : Cofibration (facOf A_disc).i ∧ WeakEquivalence (facOf A_disc).i :=
      ⟨(cofibration_iff _).2 (facOf A_disc).hi.1, (weakEquivalence_iff _).2 (facOf A_disc).hi.2⟩
    have := hTrivA.1; have := hTrivA.2; have := hFibB
    have hSq : CommSq (ψ ≫ (facOf B_disc).i) (facOf A_disc).i (terminal.from _) (terminal.from _) :=
      ⟨terminal.hom_ext _ _⟩
    exact hSq.lift
  have hgRaw : (facOf A_disc).i ≫ gRaw = ψ ≫ (facOf B_disc).i := by
    let := I
    have hFibB : Fibration (terminal.from (facOf B_disc).Z) := (isFibrant_iff _).1 (hBifOf B_disc).2
    have hTrivA : Cofibration (facOf A_disc).i ∧ WeakEquivalence (facOf A_disc).i :=
      ⟨(cofibration_iff _).2 (facOf A_disc).hi.1, (weakEquivalence_iff _).2 (facOf A_disc).hi.2⟩
    have := hTrivA.1; have := hTrivA.2; have := hFibB
    exact CommSq.fac_left _
  ext α
  change siteCohomPi0ToH J I hIcof hIw B n B_disc
      (siteCohomToposToPi0 J I hIcof hIw B hCompEM n B_disc
        (α ≫ (abelianEMTargetFunctor (isInfinityTopos_siteSheafTopos J) n).map f)) =
    ((Sheaf.functorH J n).map (B.commGrpEquiv.functor.map f))
      (siteCohomPi0ToH J I hIcof hIw B n A_disc
        (siteCohomToposToPi0 J I hIcof hIw B hCompEM n A_disc α))
  rw [siteCohomToposToPi0_naturality J I hIcof hIw B hCompEM hTgt hTruncMap n f φ hcomm gRaw hgRaw α,
    siteCohomPi0ToH_naturality J I hIcof hIw B n f φ hcomm gRaw hgRaw]

/-- Core underlying-set natural cohomology comparison parameterized over an abstract `EMStep4Bridge`
as a pure term (no `by` block or `abstractNestedProofs`). -/
private def siteSheafToposCohomologySetIsoClassical_of_bridge
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (B : EMStep4Bridge J I hIcof hIw)
    (hCompEM : ∀ m, letI := B.instCatEM m
      B.pointedEMPresheafToEM m ≫ eilenbergMacLaneObjectsTarget (siteSheafTopos J) m =
        nerveMap (B.emPresheafForget m) ≫ B.toPointed ≫ pointedObjectsTarget (siteSheafTopos J))
    (hTgt : B.toPointed ≫ pointedObjectsTarget (siteSheafTopos J) ≫
        (sheavesOnSite (nerveTopology J)).ι =
      strictBifibrantNerveLarge I
        ({ obj := fun X : PointedSheafPresheaf J I hIcof hIw ↦ X.F
           map := fun {X Y} (f : X ⟶ Y) ↦ f.hom }) (fun X ↦ X.hF) ≫
        injectivePresheafComparison C I hIcof hIw)
    (hTruncMap : ∀ {A B_sh : Sheaf J AddCommGrpCat.{u}}
      {RA : InjectiveResolution A} {RB : InjectiveResolution B_sh}
      (φ : RA.cocomplex ⟶ RB.cocomplex) (m : ℕ),
      B.truncatedResolutionChainMap φ m = truncatedResolutionChainMap φ m)
    {t : (siteSheafTopos J) _⦋0⦌} (ht : IsFinal (siteSheafTopos J) t) (n : ℕ) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    abelianCohomologySetFunctor (isInfinityTopos_siteSheafTopos J) t n ≅
      B.commGrpEquiv.functor ⋙
        Sheaf.functorH J n ⋙
        AddCommGrpCat.toCommGrp ⋙
        CommGrpCat.uliftFunctor.{u + 1, u} ⋙
        forget CommGrpCat.{u + 1} :=
  letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  abelianCohomologySetFunctorChangeFinalIso (isInfinityTopos_siteSheafTopos J) ht
      (isFinal_siteTerminalVertex J I hIcof hIw) n ≪≫
    piZeroMappingFunctorIso (siteTerminalVertex J I hIcof hIw)
      (abelianEMTarget (isInfinityTopos_siteSheafTopos J) n)
      (abelianEMTargetFunctor (isInfinityTopos_siteSheafTopos J) n) (fun _ ↦ rfl) ≪≫
    NatIso.ofComponents
      (fun A_disc ↦ Equiv.toIso (siteCohomEquiv J I hIcof hIw B hCompEM n A_disc))
      (fun f ↦ siteCohomEquiv_naturality J I hIcof hIw B hCompEM hTgt hTruncMap n f)

/-- **HTT Remark 7.2.2.17 — Underlying-set natural cohomology comparison (all sites, all degrees):**
For any small site `(C, J)` (`[HasSheafify J AddCommGrpCat.{u}]`), any final object `t` of
`siteSheafTopos J = Shv(N(C))`, and any `n : ℕ`, the ∞-topos cohomology set functor
`H^n(Shv(N(C)); -)` is naturally isomorphic to the `ULift` of classical sheaf cohomology
`Sheaf.functorH J n`. -/
def siteSheafToposCohomologySetIsoClassical
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    {t : (siteSheafTopos J) _⦋0⦌} (ht : IsFinal (siteSheafTopos J) t) (n : ℕ) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    abelianCohomologySetFunctor (isInfinityTopos_siteSheafTopos J) t n ≅
      (commGrpDiscSiteEquivSheafAddCommGrp J).functor ⋙
        Sheaf.functorH J n ⋙
        AddCommGrpCat.toCommGrp ⋙
        CommGrpCat.uliftFunctor.{u + 1, u} ⋙
        forget CommGrpCat.{u + 1} :=
  let hMod := exists_injectivePresheafModel C
  siteSheafToposCohomologySetIsoClassical_of_bridge J
    hMod.choose hMod.choose_spec.1 hMod.choose_spec.2
    (mkEMStep4Bridge J hMod.choose hMod.choose_spec.1 hMod.choose_spec.2)
    (fun _ ↦ rfl)
    (pointedSheafPresheafToPointed_target_ι J hMod.choose hMod.choose_spec.1 hMod.choose_spec.2
      (mkStrictLoopData J hMod.choose hMod.choose_spec.1 hMod.choose_spec.2))
    (fun _ _ ↦ rfl)
    ht n

/-- **HTT Remark 7.2.2.17 — Main Capstone Theorem (Natural `CommGrpCat` isomorphism):**
For every small site `(C, J)` with `[HasSheafify J AddCommGrpCat.{u}]`, every Cartesian monoidal /
braided structure on `Disc(Shv(N(C)))`, every final object `t` of `Shv(N(C))`, and every `n : ℕ`,
the ∞-topos abelian cohomology functor `H^n(Shv(N(C)); -)` is naturally isomorphic as a
`CommGrpCat.{u + 1}`-valued functor to classical sheaf cohomology `Sheaf.functorH J n` (under the
equivalence `commGrpDiscSiteEquivSheafAddCommGrp J` and `AddCommGrpCat.toCommGrp ⋙ uliftFunctor`). -/
def siteSheafToposCohomologyIsoClassical
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    {t : (siteSheafTopos J) _⦋0⦌} (ht : IsFinal (siteSheafTopos J) t) (n : ℕ) :
    abelianCohomologyCommGrpFunctor (isInfinityTopos_siteSheafTopos J) t n ≅
      (commGrpDiscSiteEquivSheafAddCommGrp J).functor ⋙
        Sheaf.functorH J n ⋙
        AddCommGrpCat.toCommGrp ⋙
        CommGrpCat.uliftFunctor.{u + 1, u} :=
  commGrpFunctorIsoOfUnderlyingSetIso (isInfinityTopos_siteSheafTopos J) t n
    ((commGrpDiscSiteEquivSheafAddCommGrp J).functor ⋙
      Sheaf.functorH J n ⋙
      AddCommGrpCat.toCommGrp ⋙
      CommGrpCat.uliftFunctor.{u + 1, u})
    (siteSheafToposCohomologySetIsoClassical J ht n)

private def commGrpIsoToMulEquiv {G H : CommGrpCat.{u + 1}} (e : G ≅ H) : G ≃* H where
  toFun := e.hom.hom
  invFun := e.inv.hom
  left_inv x := ConcreteCategory.congr_hom e.hom_inv_id x
  right_inv y := ConcreteCategory.congr_hom e.inv_hom_id y
  map_mul' := e.hom.hom.map_mul'

/-- Objectwise multiplicative group isomorphism `H^n(Shv(N(C)); A) ≃* ULift (Multiplicative (Sheaf.H A n))`. -/
def siteSheafToposCohomologyMulEquiv
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    {t : (siteSheafTopos J) _⦋0⦌} (ht : IsFinal (siteSheafTopos J) t) (n : ℕ)
    (A : CommGrp (discreteObjectsCategory (siteSheafTopos J))) :
    letI := abelianCohomologyCommGroup (isInfinityTopos_siteSheafTopos J) t n A
    abelianCohomologySet (isInfinityTopos_siteSheafTopos J) t n A ≃*
      ULift.{u + 1} (Multiplicative
        (Sheaf.H ((commGrpDiscSiteEquivSheafAddCommGrp J).functor.obj A) n)) :=
  letI := abelianCohomologyCommGroup (isInfinityTopos_siteSheafTopos J) t n A
  commGrpIsoToMulEquiv ((siteSheafToposCohomologyIsoClassical J ht n).app A)

/-- Objectwise bijection `H^n(Shv(N(C)); A) ≃ ULift (Sheaf.H A n)`. -/
def siteSheafToposCohomologyEquiv
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    {t : (siteSheafTopos J) _⦋0⦌} (ht : IsFinal (siteSheafTopos J) t) (n : ℕ)
    (A : CommGrp (discreteObjectsCategory (siteSheafTopos J))) :
    abelianCohomologySet (isInfinityTopos_siteSheafTopos J) t n A ≃
      ULift.{u + 1} (Sheaf.H ((commGrpDiscSiteEquivSheafAddCommGrp J).functor.obj A) n) :=
  letI := abelianCohomologyCommGroup (isInfinityTopos_siteSheafTopos J) t n A
  (siteSheafToposCohomologyMulEquiv J ht n A).toEquiv.trans
    (Equiv.ulift.trans (Multiplicative.toAdd.trans Equiv.ulift.symm))

/-- **HTT Remark 7.2.2.17, Clause (3) (explicit truncated-resolution cokernel formula):**
For any small site `(C, J)` (no terminal object needed), any `A : CommGrp (Disc (Shv(N(C))))`,
any `n : ℕ`, and any truncated injective resolution `R : TruncatedInjectiveResolution A n`,
`H^{n+1}(Shv(N(C)); A) ≃ ULift (cokernel (Γ_1(I^n ⟶ J')))`. -/
def siteSheafToposCohomologyCokernelEquiv
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    {t : (siteSheafTopos J) _⦋0⦌} (ht : IsFinal (siteSheafTopos J) t)
    (A : CommGrp (discreteObjectsCategory (siteSheafTopos J))) {n : ℕ}
    (R : TruncatedInjectiveResolution ((commGrpDiscSiteEquivSheafAddCommGrp J).functor.obj A) n) :
    abelianCohomologySet (isInfinityTopos_siteSheafTopos J) t (n + 1) A ≃
      ULift.{u + 1} (Limits.cokernel ((arbitrarySiteGlobalSectionsFunctor J).map R.lastMap) : AddCommGrpCat.{u}) :=
  (siteSheafToposCohomologyEquiv J ht (n + 1) A).trans
    (Equiv.ulift.trans
      ((Iso.toEquiv ((forget AddCommGrpCat.{u}).mapIso
        (sheafCohomologyIsoCokernel_arbitrarySite J R))).trans Equiv.ulift.symm))

/-- Canonical Cartesian monoidal structure on `Disc(Shv(N(C)))` induced by finite products. -/
@[instance_reducible]
def siteSheafToposDiscreteCartesianMonoidal (J : GrothendieckTopology C) :
    CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J)) := by
  have : HasFiniteProducts (discreteObjectsCategory (siteSheafTopos J)) :=
    HigherToposTheory.CohomologyProductFunctoriality.hasFiniteProducts_discreteObjectsCategory
      (isInfinityTopos_siteSheafTopos J)
  exact CartesianMonoidalCategory.ofHasFiniteProducts

/-- Canonical braided monoidal structure on `Disc(Shv(N(C)))` induced by
`siteSheafToposDiscreteCartesianMonoidal J`. -/
@[instance_reducible]
def siteSheafToposDiscreteBraided (J : GrothendieckTopology C) :
    letI := siteSheafToposDiscreteCartesianMonoidal J
    BraidedCategory (discreteObjectsCategory (siteSheafTopos J)) :=
  letI := siteSheafToposDiscreteCartesianMonoidal J
  BraidedCategory.ofCartesianMonoidalCategory

/-- **Zero-parameter canonical-product corollary of HTT Remark 7.2.2.17:**
Using the canonical chosen-finite-product Cartesian monoidal structure
`siteSheafToposDiscreteCartesianMonoidal J` on `Disc(Shv(N(C)))`, `H^n(Shv(N(C)); -)` agrees
naturally with classical sheaf cohomology for every small site `(C, J)` and every final object `t`. -/
def siteSheafToposCohomologyIsoClassical_canonical
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    {t : (siteSheafTopos J) _⦋0⦌} (ht : IsFinal (siteSheafTopos J) t) (n : ℕ) :
    letI := siteSheafToposDiscreteCartesianMonoidal J
    letI := siteSheafToposDiscreteBraided J
    abelianCohomologyCommGrpFunctor (isInfinityTopos_siteSheafTopos J) t n ≅
      (commGrpDiscSiteEquivSheafAddCommGrp J).functor ⋙
        Sheaf.functorH J n ⋙
        AddCommGrpCat.toCommGrp ⋙
        CommGrpCat.uliftFunctor.{u + 1, u} := by
  letI := siteSheafToposDiscreteCartesianMonoidal J
  letI := siteSheafToposDiscreteBraided J
  exact siteSheafToposCohomologyIsoClassical J ht n

/-- **Cohomological dimension comparison (HTT Remark 7.2.2.17 + Definition 7.2.2.18):**
`Shv(N(C))` has abelian cohomological dimension `≤ n` if and only if classical sheaf cohomology
`Sheaf.H A k` vanishes (`Subsingleton`) for all `k > n` and all `A : Sheaf J AddCommGrpCat.{u}`. -/
theorem hasAbelianCohomologicalDimensionLE_siteSheafTopos_iff
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    {t : (siteSheafTopos J) _⦋0⦌} (ht : IsFinal (siteSheafTopos J) t) (n : WithBot ℕ) :
    HasAbelianCohomologicalDimensionLE (siteSheafTopos J) (isInfinityTopos_siteSheafTopos J) t n ↔
      ∀ (k : ℕ), n < (k : WithBot ℕ) →
        ∀ (A : CategoryTheory.Sheaf J AddCommGrpCat.{u}), Subsingleton (Sheaf.H A k) := by
  constructor
  · intro h k hk A
    let e := commGrpDiscSiteEquivSheafAddCommGrp J
    let A_disc := e.inverse.obj A
    have hSub : Subsingleton (abelianCohomologySet (isInfinityTopos_siteSheafTopos J) t k A_disc) :=
      h k hk A_disc
    have hSubU : Subsingleton (ULift.{u + 1} (Sheaf.H (e.functor.obj A_disc) k)) :=
      (siteSheafToposCohomologyEquiv J ht k A_disc).subsingleton_congr.1 hSub
    have hSubF : Subsingleton (Sheaf.H (e.functor.obj A_disc) k) :=
      Equiv.ulift.subsingleton_congr.1 hSubU
    exact (Iso.toEquiv ((forget AddCommGrpCat.{u}).mapIso
      ((Sheaf.functorH J k).mapIso (e.counitIso.app A)))).subsingleton_congr.1 hSubF
  · intro h k hk A_disc
    have hSub : Subsingleton (Sheaf.H ((commGrpDiscSiteEquivSheafAddCommGrp J).functor.obj A_disc) k) :=
      h k hk _
    exact (siteSheafToposCohomologyEquiv J ht k A_disc).subsingleton_congr.2
      (Equiv.ulift.subsingleton_congr.2 hSub)

end CapstoneComparison

end Sec5GlueScope

end

end HigherToposTheory.ToposClassicalCohomologyComparison

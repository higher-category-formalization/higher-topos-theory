module

public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.PrintedPresheafDensity
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.CoherentProperGlobalSections
public import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
public import HigherToposTheory.Chapter7.FilteredDiagonalBaseChangeComplete
public import HigherToposTheory.Chapter7.InfinityToposPoints
public import HigherToposTheory.Chapter7.LeftAdjointableReflections
public import HigherToposTheory.Chapter7.LeftAdjointableSquares
public import HigherToposTheory.Chapter7.ProperFilteredColimits
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms
public import HigherToposTheory.Chapter7.SheafToposProducts

import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter5.ColimitDiagramRestriction
import HigherToposTheory.Chapter5.ColimitDiagramTrivialFibration
import HigherToposTheory.Chapter5.ExponentialAdjunctions
import HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter5.PresheafUniversalProperty
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter5.SmallLeftKanAdjoint
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.FiniteLimitCompletion
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.LeftExactPresheafExtensions
import HigherToposTheory.Chapter6.PresheafConnectivity
import HigherToposTheory.Chapter6.ToposCotensorExistence
import HigherToposTheory.Chapter7.CoefficientSheafIntersection
import HigherToposTheory.Chapter7.EnoughPointsSheaves
import HigherToposTheory.Chapter7.SmallProObjects
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter5.PrintedPresheafDensity
import all HigherToposTheory.Chapter6.LeftExactPresheafExtensions
import all HigherToposTheory.Chapter7.CoherentProperGlobalSections
import all HigherToposTheory.Chapter7.LeftAdjointableReflections
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Deducing Global-Sections Base Change and Properness from Filtered-Colimit Preservation (HTT Remark 7.3.4.13, Second Sentence)

Partial formalization of the second sentence of
[HTT Remark 7.3.4.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=795)
(Lurie, *Higher Topos Theory*, April 9, 2017 IAS edition, printed pp. 776–777, PDF p. 795):

> Using the characterization of properness in terms of filtered colimits described in Remark
> 7.3.1.5, one can formally deduce Corollary 7.3.4.11 from Corollary 7.3.4.12.

Here **Corollary 7.3.4.12** asserts that for a compact Hausdorff space `X`, global sections
`Γ : Shv(X) ⟶ 𝒮` preserves small filtered colimits (`IsSmallKappaContinuous`), while
**Corollary 7.3.4.11** asserts that `Γ : Shv(X) ⟶ 𝒮` is a proper geometric morphism of ∞-topoi
(`IsProperGeometricMorphism`).

This module works **completely independently of `K`-sheaves** (it does not directly import
`Chapter7/CompactGlobalSections`, `Chapter7/CompactGlobalSectionsMate`,
`Chapter7/CompactHausdorffProperGlobalSections`, `Chapter7/KSheaf*`,
`Chapter7/SheafKSheafEquivalence`, or `Chapter7/ProperDirectImage`, and uses no `K`-sheaf
equivalence or Corollary `7.3.4.11` / `7.3.4.12` theorems in any proof term), and establishes:

1. **Pure categorical mate algebra (Section 1)**:
   - `isIso_pushPullTransform_app_right_of_fullyFaithful`: for a square with fully faithful
     horizontal right adjoints `q, q'`, the Beck–Chevalley mate evaluated on the image of `q'` is
     automatically an isomorphism.
   - `isLeftAdjointable_of_paste_vertical_fullyFaithful`: fully-faithful right-factor cancellation
     for vertical pasting of left-adjointable squares.
   - `isLeftAdjointable_of_jointlyConservative_left`: detection of left adjointability along a
     jointly conservative family of left adjoints.
   - `isLeftAdjointable_conj_horizontal`: invariance of left adjointability under conjugation of
     the horizontal functors by natural isomorphisms.
2. **Sheaf-preserving left adjoints, diagonal squares, and filtered-density factorization
   (Section 2)**:
   - `isLeftAdjointableSquare_sheafGlobalSections_of_leftAdjoint_preservesSheaves`: for ANY
     adjunction `f ⊣ g` whose left adjoint `f` preserves sheaves on `X`, the global-sections
     square for `g` is unconditionally left adjointable (`pushPullTransform` collapses to the left
     triangle identity via `AdjunctionUnitTransformation.postcompose_component`).
   - `isLeftAdjointableSquare_sheafGlobalSections_diagonal_of_preservesColimits`: for any small
     space `X` and `u`-small `K`, if `Γ : Shv(X) ⟶ 𝒮` preserves `K`-indexed colimits then the
     global-sections square for `diagonalFunctor K spaces.{u}` is left adjointable (via
     `FilteredDiagonalBaseChange.isLeftAdjointableSquare_leftSquare_iff_preservesColimitsOfShape`
     and `CoefficientSheafIntersection.sheafCurryingIso`).
   - `exists_filteredDensityFactorization_point`: for any small quasicategory `C` admitting finite
     limits and any point `p : InfinityToposPoint (printedPresheaves C)`, `p.pushforward` is
     homotopic to `diagonalFunctor K spaces.{u} ≫ R` for a `u`-small filtered `K` and a right
     adjoint `R` whose left adjoint `E : printedPresheaves C ⟶ Fun(K, 𝒮)` preserves all small
     limits (and hence all sheaves on every space `X`).
3. **Unconditional point and enough-points global-sections base change from Corollary 7.3.4.12
   (Section 3 — no `K`-sheaves)**:
   Assuming ONLY that `X` is a small topological space whose `Γ : Shv(X) ⟶ 𝒮` preserves small
   filtered colimits (`IsSmallKappaContinuous (sheafGlobalSections X spaces.{u}) Cardinal.aleph0`):
   - `isLeftAdjointableSquare_sheafGlobalSections_point_printedPresheaves_of_filteredColimits`:
     left adjointability of the global-sections square for every point of `printedPresheaves C`
     (`C` small with finite limits).
   - `isLeftAdjointableSquare_sheafGlobalSections_point_of_filteredColimits`: left adjointability
     of the global-sections square for **every point `y : 𝒮 ⟶ 𝒴` of every ∞-topos `𝒴`** (via
     Giraud finite-limit presentation `𝒴 ↪ P(C)` and fully-faithful right-factor cancellation).
   - `hasEnoughPoints_printedPresheaves`: every presheaf ∞-topos `printedPresheaves C` has enough
     points (`HasEnoughPoints`).
   - `isLeftAdjointableSquare_sheafGlobalSections_of_hasEnoughPoints_of_filteredColimits`:
     left adjointability of the global-sections square for **every geometric morphism
     `f : 𝒴'' ⟶ 𝒴'` whose domain `𝒴''` has enough points**.
   - `isLeftAdjointableSquare_sheafGlobalSections_from_presheaves_of_filteredColimits`:
     unconditional specialization to **every geometric morphism `f : printedPresheaves E ⟶ 𝒴'`**.
   - `isLeftAdjointableSquare_sheafGlobalSections_from_hypercompleteSpace_of_filteredColimits`:
     unconditional specialization to **every geometric morphism `f : Shv(Y) ⟶ 𝒴'`** from a
     hypercomplete sheaf ∞-topos `Shv(Y)`.
4. **Formal deduction of Corollary 7.3.4.11 from Corollary 7.3.4.12 via the terminal-base
   Remark 7.3.1.5 converse (Section 4)**:
   - `TerminalBaseProperConverse`: the terminal-base (`ℬ = 𝒮`) specialization of the converse of
     HTT Remark 7.3.1.5 (Martini–Wolf, *Proper morphisms of ∞-topoi*, arXiv:2311.08051v3,
     Theorem A / Theorem 3.1.8).
   - `isKappaContinuousOfSize_sheafGlobalSections_iff_isSmallKappaContinuous`: equivalence between
     `IsKappaContinuousOfSize` and `IsSmallKappaContinuous` for `sheafGlobalSectionsGeometricMorphism`.
   - `isSmallKappaContinuous_sheafGlobalSections_of_isProperGeometricMorphism`: unconditional
     forward direction (Corollary 7.3.4.11 ⟹ Corollary 7.3.4.12 via Remark 7.3.1.5).
   - `isProperGeometricMorphism_sheafGlobalSections_of_terminalConverse`,
     `isProperGeometricMorphism_of_sheavesOfSpace_to_spaces_of_terminalConverse`, and
     `isProperGeometricMorphism_iff_isSmallKappaContinuous_sheafGlobalSections_of_terminalConverse`:
     formal deduction of HTT Corollary 7.3.4.11 from Corollary 7.3.4.12 under
     `TerminalBaseProperConverse`.
5. **Sharp negative controls (Section 5)**:
   - `not_isProperGeometricMorphism_sheafGlobalSections_of_not_isSmallKappaContinuous`: proves the
     implication that for any small space `X`, failure of `Γ : Shv(X) ⟶ 𝒮` to preserve small
     filtered colimits refutes properness of `Γ : Shv(X) ⟶ 𝒮` (on discrete `ℕ`, noncompactness
     is proved in `Examples/CompactSectionsToProperPushforward.lean`, while failure of
     filtered-colimit preservation is discharged separately by the compactness-necessity theorem
     in `#2659`).
   - `sierpinskiOpenInclusion_preservesFilteredColimits_not_isProper`: unconditionally packages
     the Sierpiński open-inclusion counterexample
     (`FilteredDiagonalBaseChangeComplete.sierpinskiOpenInclusion`) showing that over a
     non-terminal base `𝒴`, ordinary filtered-colimit preservation does NOT imply properness
     (confirming why Remark 7.3.1.5 requires filtered `𝒴`-stacks over arbitrary bases while
     Remark 7.3.4.13 applies over `𝒮`).

## Scope Note

Together with `Chapter7/GeometricCompactGlobalSections` (Hub `#5353` / PR `#2659`, which proves
the first sentence of Remark 7.3.4.13 geometrically without `K`-sheaves), this module establishes
unconditional global-sections base change from Corollary 7.3.4.12 for every point of every
∞-topos and for every geometric morphism `f : 𝒴'' ⟶ 𝒴'` whose **domain** `𝒴''` has enough
points (`HasEnoughPoints 𝒴''` in
`isLeftAdjointableSquare_sheafGlobalSections_of_hasEnoughPoints_of_filteredColimits`). By contrast,
the explicit hypothesis `TerminalBaseProperConverse` ranges over **all** geometric morphisms
`p : 𝒳 ⟶ 𝒮` into spaces (Martini–Wolf, arXiv:2311.08051v3, Theorem A / Proposition 3.3.1,
tracked under HTT Remark 7.3.1.5 / Hub `#3903`), and the pointwise and enough-points-domain
results proved in this module do **not** establish `TerminalBaseProperConverse`. Row `7.3.4.13`
in `docs/ledger.csv` therefore remains `deferred` (scope decision: only the alternative deduction
of 7.3.4.11 from 7.3.4.12 via the deferred converse of Remark 7.3.1.5 is deferred; see
`docs/scope-decisions.csv`, Hub `#5290`).

## Attribution

- Mathematical identification of Martini–Wolf, *Proper morphisms of ∞-topoi*
  ([arXiv:2311.08051v3](https://arxiv.org/pdf/2311.08051v3), Theorem A / Theorem 3.1.8) over the
  terminal base `ℬ = 𝒮` as the exact converse input for HTT Remark 7.3.4.13, together with the
  Sierpiński open-inclusion contrast separating terminal-base ordinary filtered-colimit
  preservation from arbitrary-base properness: `@Yonoha` (Keima Akasaka),
  [Hub #3903 comment 8028920734](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3903#issuecomment-8028920734).
- Overall problem decomposition for HTT Remark 7.3.4.13: `@Yonoha`,
  [Hub #4073](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4073).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  SSet TopologicalSpace
open HigherToposTheory.CoefficientSheafIntersection
open HigherToposTheory.FilteredDiagonalBaseChange
open HigherToposTheory.FilteredDiagonalBaseChangeComplete
open HigherToposTheory.ProperFilteredColimits
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SheafToposProducts
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.CompactSectionsToProperPushforward

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Pure Categorical Mate Algebra -/

section MateAlgebra

variable {C' D' E' C D E : Type*}
  [Category* C'] [Category* D'] [Category* E']
  [Category* C] [Category* D] [Category* E]

/-- For a commuting square `η : q' ⋙ p ≅ p' ⋙ q` of categories whose horizontal right adjoints
`q` and `q'` are fully faithful (equivalently, have invertible counits `adj.counit` and
`adj'.counit`), the Beck–Chevalley mate `pushPullTransform adj adj' η.hom` evaluated on any object
`q'.obj x` in the essential image of `q'` is automatically an isomorphism. -/
theorem isIso_pushPullTransform_app_right_of_fullyFaithful
    {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D} {q : C ⥤ D}
    {qL : D ⥤ C} {q'L : D' ⥤ C'} (adj : qL ⊣ q) (adj' : q'L ⊣ q')
    [IsIso adj.counit] [IsIso adj'.counit]
    (η : q' ⋙ p ≅ p' ⋙ q) (x : C') :
    IsIso ((pushPullTransform adj adj' η.hom).app (q'.obj x)) := by
  have hTri : adj'.unit.app (q'.obj x) ≫ q'.map (adj'.counit.app x) = 𝟙 (q'.obj x) :=
    adj'.right_triangle_components x
  have hUnitIso : IsIso (adj'.unit.app (q'.obj x)) := by
    have : IsIso (adj'.counit.app x) := inferInstance
    have : IsIso (q'.map (adj'.counit.app x)) := inferInstance
    have hCompIso : IsIso (adj'.unit.app (q'.obj x) ≫ q'.map (adj'.counit.app x)) := by
      rw [hTri]
      exact IsIso.id _
    exact IsIso.of_isIso_comp_right (adj'.unit.app (q'.obj x)) (q'.map (adj'.counit.app x))
  rw [pushPullTransform_app]
  have : IsIso (adj'.unit.app (q'.obj x)) := hUnitIso
  have : IsIso (p.map (adj'.unit.app (q'.obj x))) := inferInstance
  have : IsIso (qL.map (p.map (adj'.unit.app (q'.obj x)))) := inferInstance
  have : IsIso (η.hom.app (q'L.obj (q'.obj x))) := inferInstance
  have : IsIso (qL.map (η.hom.app (q'L.obj (q'.obj x)))) := inferInstance
  have : IsIso (adj.counit.app (p'.obj (q'L.obj (q'.obj x)))) := inferInstance
  infer_instance

/-- Explicit vertical pasting formula for `pushPullTransform` along two composable squares
`η₁ : q'₁ ⋙ p ≅ p' ⋙ q₁` and `η₂ : q'₂ ⋙ r ≅ p ⋙ q₂`. -/
private theorem pushPullTransform_paste_vertical
    {p' : C' ⥤ C} {p : D' ⥤ D} {r : E' ⥤ E}
    {q'₁ : C' ⥤ D'} {q'₂ : D' ⥤ E'} {q₁ : C ⥤ D} {q₂ : D ⥤ E}
    {q₁L : D ⥤ C} {q'₁L : D' ⥤ C'} {q₂L : E ⥤ D} {q'₂L : E' ⥤ D'}
    (adj₁ : q₁L ⊣ q₁) (adj'₁ : q'₁L ⊣ q'₁) (adj₂ : q₂L ⊣ q₂) (adj'₂ : q'₂L ⊣ q'₂)
    (η₁ : q'₁ ⋙ p ≅ p' ⋙ q₁) (η₂ : q'₂ ⋙ r ≅ p ⋙ q₂) :
    pushPullTransform (adj₂.comp adj₁) (adj'₂.comp adj'₁)
      (Functor.associator q'₁ q'₂ r ≪≫
        Functor.isoWhiskerLeft q'₁ η₂ ≪≫
        (Functor.associator q'₁ p q₂).symm ≪≫
        Functor.isoWhiskerRight η₁ q₂ ≪≫
        Functor.associator p' q₁ q₂).hom =
      (Functor.associator r q₂L q₁L).inv ≫
        Functor.whiskerRight (pushPullTransform adj₂ adj'₂ η₂.hom) q₁L ≫
        (Functor.associator q'₂L p q₁L).hom ≫
        Functor.whiskerLeft q'₂L (pushPullTransform adj₁ adj'₁ η₁.hom) ≫
        (Functor.associator q'₂L q'₁L p').inv := by
  ext X
  apply ((adj₂.comp adj₁).homEquiv (r.obj X) (p'.obj (q'₁L.obj (q'₂L.obj X)))).injective
  rw [show (adj₂.comp adj₁).homEquiv (r.obj X) (p'.obj (q'₁L.obj (q'₂L.obj X)))
        ((pushPullTransform (adj₂.comp adj₁) (adj'₂.comp adj'₁)
          (Functor.associator q'₁ q'₂ r ≪≫
            Functor.isoWhiskerLeft q'₁ η₂ ≪≫
            (Functor.associator q'₁ p q₂).symm ≪≫
            Functor.isoWhiskerRight η₁ q₂ ≪≫
            Functor.associator p' q₁ q₂).hom).app X) =
      r.map ((adj'₂.comp adj'₁).unit.app X) ≫
        (Functor.associator q'₁ q'₂ r ≪≫
          Functor.isoWhiskerLeft q'₁ η₂ ≪≫
          (Functor.associator q'₁ p q₂).symm ≪≫
          Functor.isoWhiskerRight η₁ q₂ ≪≫
          Functor.associator p' q₁ q₂).hom.app ((q'₂L ⋙ q'₁L).obj X) from
    adj_homEquiv_pushPullTransform (adj₂.comp adj₁) (adj'₂.comp adj'₁) _ X]
  simp only [NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.comp_id,
    Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Adjunction.comp_homEquiv]
  change _ = adj₂.homEquiv (r.obj X) (q₁.obj (p'.obj (q'₁L.obj (q'₂L.obj X))))
    (adj₁.homEquiv (q₂L.obj (r.obj X)) (p'.obj (q'₁L.obj (q'₂L.obj X)))
      (q₁L.map ((pushPullTransform adj₂ adj'₂ η₂.hom).app X) ≫
        (pushPullTransform adj₁ adj'₁ η₁.hom).app (q'₂L.obj X)))
  rw [Adjunction.homEquiv_naturality_left]
  change _ = (adj₂.homEquiv (r.obj X) (q₁.obj (p'.obj (q'₁L.obj (q'₂L.obj X))))
    ((pushPullTransform adj₂ adj'₂ η₂.hom).app X ≫
      adj₁.homEquiv (p.obj (q'₂L.obj X)) (p'.obj (q'₁L.obj (q'₂L.obj X)))
        ((pushPullTransform adj₁ adj'₁ η₁.hom).app (q'₂L.obj X))))
  rw [adj_homEquiv_pushPullTransform, Adjunction.homEquiv_naturality_right]
  change _ = (adj₂.homEquiv (r.obj X) (p.obj (q'₂L.obj X))
      ((pushPullTransform adj₂ adj'₂ η₂.hom).app X)) ≫
    q₂.map (p.map (adj'₁.unit.app (q'₂L.obj X)) ≫ η₁.hom.app (q'₁L.obj (q'₂L.obj X)))
  rw [adj_homEquiv_pushPullTransform, q₂.map_comp, Category.assoc]
  have hnat := η₂.hom.naturality (adj'₁.unit.app (q'₂L.obj X))
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hnat
  rw [← Category.assoc (η₂.hom.app _), ← hnat, Category.assoc]
  simp [Adjunction.comp_unit]

/-- **Fully-faithful right-factor cancellation for left-adjointable squares.**
Given two composable squares `η₁ : q'₁ ⋙ p ≅ p' ⋙ q₁` and `η₂ : q'₂ ⋙ r ≅ p ⋙ q₂` where
`q₁, q'₁, q₂, q'₂` admit left adjoints and `q₂, q'₂` are fully faithful (invertible counits),
if the pasted composite square `q'₁ ⋙ q'₂` over `q₁ ⋙ q₂` is left adjointable, then `η₁` is
left adjointable. -/
theorem isLeftAdjointable_of_paste_vertical_fullyFaithful
    {p' : C' ⥤ C} {p : D' ⥤ D} {r : E' ⥤ E}
    {q'₁ : C' ⥤ D'} {q'₂ : D' ⥤ E'} {q₁ : C ⥤ D} {q₂ : D ⥤ E}
    {q₁L : D ⥤ C} {q'₁L : D' ⥤ C'} {q₂L : E ⥤ D} {q'₂L : E' ⥤ D'}
    (adj₁ : q₁L ⊣ q₁) (adj'₁ : q'₁L ⊣ q'₁) (adj₂ : q₂L ⊣ q₂) (adj'₂ : q'₂L ⊣ q'₂)
    [IsIso adj₂.counit] [IsIso adj'₂.counit]
    (η₁ : q'₁ ⋙ p ≅ p' ⋙ q₁) (η₂ : q'₂ ⋙ r ≅ p ⋙ q₂)
    (hPaste : IsLeftAdjointable
      (Functor.associator q'₁ q'₂ r ≪≫
        Functor.isoWhiskerLeft q'₁ η₂ ≪≫
        (Functor.associator q'₁ p q₂).symm ≪≫
        Functor.isoWhiskerRight η₁ q₂ ≪≫
        Functor.associator p' q₁ q₂)) :
    IsLeftAdjointable η₁ := by
  have hPasteIso : IsIso (pushPullTransform (adj₂.comp adj₁) (adj'₂.comp adj'₁)
      (Functor.associator q'₁ q'₂ r ≪≫
        Functor.isoWhiskerLeft q'₁ η₂ ≪≫
        (Functor.associator q'₁ p q₂).symm ≪≫
        Functor.isoWhiskerRight η₁ q₂ ≪≫
        Functor.associator p' q₁ q₂).hom) :=
    (isLeftAdjointable_iff_isIso_pushPullTransform (adj₂.comp adj₁) (adj'₂.comp adj'₁) _).1 hPaste
  rw [pushPullTransform_paste_vertical adj₁ adj'₁ adj₂ adj'₂ η₁ η₂] at hPasteIso
  rw [isLeftAdjointable_iff_isIso_pushPullTransform adj₁ adj'₁]
  have : ∀ X : D', IsIso ((pushPullTransform adj₁ adj'₁ η₁.hom).app X) := fun X ↦ by
    have hApp : IsIso ((q₁L.map ((pushPullTransform adj₂ adj'₂ η₂.hom).app (q'₂.obj X))) ≫
        ((pushPullTransform adj₁ adj'₁ η₁.hom).app (q'₂L.obj (q'₂.obj X)))) := by
      have h := @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ hPasteIso (q'₂.obj X)
      simpa only [NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
        Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.comp_id] using h
    have : IsIso ((pushPullTransform adj₂ adj'₂ η₂.hom).app (q'₂.obj X)) :=
      isIso_pushPullTransform_app_right_of_fullyFaithful adj₂ adj'₂ η₂ X
    have : IsIso (q₁L.map ((pushPullTransform adj₂ adj'₂ η₂.hom).app (q'₂.obj X))) := inferInstance
    have hMid : IsIso ((pushPullTransform adj₁ adj'₁ η₁.hom).app (q'₂L.obj (q'₂.obj X))) :=
      IsIso.of_isIso_comp_left
        (q₁L.map ((pushPullTransform adj₂ adj'₂ η₂.hom).app (q'₂.obj X)))
        ((pushPullTransform adj₁ adj'₁ η₁.hom).app (q'₂L.obj (q'₂.obj X)))
    have hNat := (pushPullTransform adj₁ adj'₁ η₁.hom).naturality (adj'₂.counit.app X)
    dsimp only [Functor.comp_obj, Functor.comp_map] at hNat
    have : IsIso (adj'₂.counit.app X) := inferInstance
    have : IsIso (q₁L.map (p.map (adj'₂.counit.app X))) := inferInstance
    have : IsIso (p'.map (q'₁L.map (adj'₂.counit.app X))) := inferInstance
    have : IsIso (q₁L.map (p.map (adj'₂.counit.app X)) ≫
        (pushPullTransform adj₁ adj'₁ η₁.hom).app X) := hNat.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_left (q₁L.map (p.map (adj'₂.counit.app X)))
      ((pushPullTransform adj₁ adj'₁ η₁.hom).app X)
  exact NatIso.isIso_of_isIso_app _

/-- **Jointly-conservative left-factor detection for left-adjointable squares.**
Given a square `η₂ : q'₂ ⋙ r ≅ p ⋙ q₂` whose horizontal functors admit left adjoints
`adj₂ : q₂L ⊣ q₂` and `adj'₂ : q'₂L ⊣ q'₂`, suppose a family of composable squares
`η₁ i : q'₁ i ⋙ p ≅ p' i ⋙ q₁ i` has left adjoints `adj₁ i : q₁L i ⊣ q₁ i` and
`adj'₁ i : q'₁L i ⊣ q'₁ i` such that `{q₁L i}` is jointly conservative on `D` and both `η₁ i` and
the vertical composite of `η₁ i` with `η₂` are left adjointable for every `i`. Then `η₂` is left
adjointable. -/
theorem isLeftAdjointable_of_jointlyConservative_left
    {ι : Type*} {C'i Ci : ι → Type*}
    [∀ i, Category* (C'i i)] [∀ i, Category* (Ci i)]
    {p : D' ⥤ D} {r : E' ⥤ E} {q'₂ : D' ⥤ E'} {q₂ : D ⥤ E}
    {q₂L : E ⥤ D} {q'₂L : E' ⥤ D'} (adj₂ : q₂L ⊣ q₂) (adj'₂ : q'₂L ⊣ q'₂)
    (η₂ : q'₂ ⋙ r ≅ p ⋙ q₂)
    {p' : ∀ i, C'i i ⥤ Ci i} {q'₁ : ∀ i, C'i i ⥤ D'} {q₁ : ∀ i, Ci i ⥤ D}
    {q₁L : ∀ i, D ⥤ Ci i} {q'₁L : ∀ i, D' ⥤ C'i i}
    (adj₁ : ∀ i, q₁L i ⊣ q₁ i) (adj'₁ : ∀ i, q'₁L i ⊣ q'₁ i)
    (hCons : ∀ ⦃x y : D⦄ (f : x ⟶ y), (∀ i, IsIso ((q₁L i).map f)) → IsIso f)
    (η₁ : ∀ i, q'₁ i ⋙ p ≅ p' i ⋙ q₁ i)
    (h₁ : ∀ i, IsLeftAdjointable (η₁ i))
    (hPaste : ∀ i, IsLeftAdjointable
      (Functor.associator (q'₁ i) q'₂ r ≪≫
        Functor.isoWhiskerLeft (q'₁ i) η₂ ≪≫
        (Functor.associator (q'₁ i) p q₂).symm ≪≫
        Functor.isoWhiskerRight (η₁ i) q₂ ≪≫
        Functor.associator (p' i) (q₁ i) q₂)) :
    IsLeftAdjointable η₂ := by
  rw [isLeftAdjointable_iff_isIso_pushPullTransform adj₂ adj'₂]
  have : ∀ X : E', IsIso ((pushPullTransform adj₂ adj'₂ η₂.hom).app X) := fun X ↦
    hCons _ fun i ↦ by
      have hPasteIso : IsIso (pushPullTransform ((adj₂).comp (adj₁ i)) ((adj'₂).comp (adj'₁ i))
          (Functor.associator (q'₁ i) q'₂ r ≪≫
            Functor.isoWhiskerLeft (q'₁ i) η₂ ≪≫
            (Functor.associator (q'₁ i) p q₂).symm ≪≫
            Functor.isoWhiskerRight (η₁ i) q₂ ≪≫
            Functor.associator (p' i) (q₁ i) q₂).hom) :=
        (isLeftAdjointable_iff_isIso_pushPullTransform _ _ _).1 (hPaste i)
      rw [pushPullTransform_paste_vertical (adj₁ i) (adj'₁ i) adj₂ adj'₂ (η₁ i) η₂] at hPasteIso
      have hApp : IsIso ((q₁L i).map ((pushPullTransform adj₂ adj'₂ η₂.hom).app X) ≫
          ((pushPullTransform (adj₁ i) (adj'₁ i) (η₁ i).hom).app (q'₂L.obj X))) := by
        have h := @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ hPasteIso X
        simpa only [NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
          Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.comp_id] using h
      have : IsIso (pushPullTransform (adj₁ i) (adj'₁ i) (η₁ i).hom) :=
        (isLeftAdjointable_iff_isIso_pushPullTransform (adj₁ i) (adj'₁ i) (η₁ i)).1 (h₁ i)
      have : IsIso ((pushPullTransform (adj₁ i) (adj'₁ i) (η₁ i).hom).app (q'₂L.obj X)) :=
        inferInstance
      exact IsIso.of_isIso_comp_right
        ((q₁L i).map ((pushPullTransform adj₂ adj'₂ η₂.hom).app X))
        ((pushPullTransform (adj₁ i) (adj'₁ i) (η₁ i).hom).app (q'₂L.obj X))
  exact NatIso.isIso_of_isIso_app _

/-- Left adjointability is invariant under conjugating the horizontal right adjoints `q` and `q'`
by natural isomorphisms `α : q ≅ q₂` and `β : q' ≅ q'₂`. -/
theorem isLeftAdjointable_conj_horizontal
    {p' : C' ⥤ C} {p : D' ⥤ D} {q q₂ : C ⥤ D} {q' q'₂ : C' ⥤ D'}
    (η : q'₂ ⋙ p ≅ p' ⋙ q₂) (α : q ≅ q₂) (β : q' ≅ q'₂)
    (h : IsLeftAdjointable η) :
    IsLeftAdjointable
      (Functor.isoWhiskerRight β p ≪≫ η ≪≫ Functor.isoWhiskerLeft p' α.symm) := by
  obtain ⟨qL, q'L, adj, adj', hIso⟩ := h
  let adj₁ : qL ⊣ q := adj.ofNatIsoRight α.symm
  let adj'₁ : q'L ⊣ q' := adj'.ofNatIsoRight β.symm
  rw [isLeftAdjointable_iff_isIso_pushPullTransform adj₁ adj'₁]
  have hEq : pushPullTransform adj₁ adj'₁
      (Functor.isoWhiskerRight β p ≪≫ η ≪≫ Functor.isoWhiskerLeft p' α.symm).hom =
      pushPullTransform adj adj' η.hom := by
    ext X
    simp only [pushPullTransform_app, Iso.trans_hom, NatTrans.comp_app,
      Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, adj₁, adj'₁, Adjunction.ofNatIsoRight_unit,
      Adjunction.ofNatIsoRight_counit, Iso.symm_hom, Iso.symm_inv, Functor.map_comp,
      Category.assoc]
    have hβ : β.inv.app (q'L.obj X) ≫ β.hom.app (q'L.obj X) = 𝟙 _ := by
      rw [← NatTrans.comp_app, β.inv_hom_id]; rfl
    have hα : α.inv.app (p'.obj (q'L.obj X)) ≫ α.hom.app (p'.obj (q'L.obj X)) = 𝟙 _ := by
      rw [← NatTrans.comp_app, α.inv_hom_id]; rfl
    congr 1
    rw [← qL.map_comp_assoc, ← p.map_comp, hβ]
    dsimp only [Functor.comp_obj]
    rw [p.map_id, qL.map_id, Category.id_comp]
    congr 1
    rw [← qL.map_comp_assoc, hα, qL.map_id, Category.id_comp]
  rw [hEq]
  exact hIso

/-- Two edges in a quasicategory with the same source and underlying 1-simplex yield morphisms
in `HomotopyCategory` differing only by `eqToHom` on the target. -/
private theorem homMk_eq_of_edge_eq {C : SSet.{v}} [C.Quasicategory]
    {x y₁ y₂ : C _⦋0⦌} (a : Edge x y₁) (b : Edge x y₂) (h : a.edge = b.edge)
    (hp : HomotopyCategory.mk y₂ = HomotopyCategory.mk y₁) :
    homMk a = homMk b ≫ eqToHom hp := by
  obtain ⟨ea, hsa, hta⟩ := a
  obtain ⟨eb, hsb, htb⟩ := b
  subst h
  obtain rfl : y₂ = y₁ := htb.symm.trans hta
  simp only [eqToHom_refl, Category.comp_id]
  rfl

/-- Two edges in a quasicategory with the same underlying 1-simplex yield morphisms in
`HomotopyCategory` intertwined by `eqToHom` on source and target. -/
private theorem homMk_eq_of_edge_eq_both {C : SSet.{v}} [C.Quasicategory]
    {x₁ x₂ y₁ y₂ : C _⦋0⦌} (a : Edge x₁ y₁) (b : Edge x₂ y₂) (h : a.edge = b.edge)
    (hx : HomotopyCategory.mk x₁ = HomotopyCategory.mk x₂)
    (hy : HomotopyCategory.mk y₁ = HomotopyCategory.mk y₂) :
    homMk a ≫ eqToHom hy = eqToHom hx ≫ homMk b := by
  obtain ⟨ea, hsa, hta⟩ := a
  obtain ⟨eb, hsb, htb⟩ := b
  subst h
  obtain rfl : x₁ = x₂ := hsa.symm.trans hsb
  obtain rfl : y₁ = y₂ := hta.symm.trans htb
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

/-- Evaluating `mapHomotopyCategory F` on a `homMk e` morphism is `homMk (e.map F)`. -/
private theorem mapHomotopyCategory_map_homMk {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    (F : A ⟶ B) {x y : A _⦋0⦌} (e : Edge x y) :
    (mapHomotopyCategory F).map (homMk e) = homMk (e.map F) :=
  rfl

/-- Abstract evaluation of `strictSquareIso` on `HomotopyCategory.mk w`, avoiding `whnf` on
concrete simplicial sets. -/
private theorem strictSquareIso_hom_app_mk
    {A B C D : SSet.{v}} {p' : A ⟶ C} {p : B ⟶ D} {q' : A ⟶ B} {q : C ⟶ D}
    (h : q' ≫ p = p' ≫ q) (w : A _⦋0⦌) :
    (strictSquareIso h).hom.app (HomotopyCategory.mk w) =
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) w)) := by
  simp only [strictSquareIso, eqToIso.hom, eqToHom_app]

/-- Abstract transfer of `IsLeftAdjointableSquare (strictSquareIso _)` along equalities of the
horizontal maps, proved once by `subst` so downstream callers never trigger `whnf` on concrete
sheaf topoi. -/
private theorem isLeftAdjointableSquare_strictSquareIso_of_eq
    {A B C D : SSet.{v}} {p' : A ⟶ C} {p : B ⟶ D} {q'₁ q'₂ : A ⟶ B} {q₁ q₂ : C ⟶ D}
    (h₁ : q'₁ ≫ p = p' ≫ q₁) (h₂ : q'₂ ≫ p = p' ≫ q₂)
    (hq' : q'₁ = q'₂) (hq : q₁ = q₂)
    (hAdj : IsLeftAdjointableSquare (strictSquareIso h₂)) :
    IsLeftAdjointableSquare (strictSquareIso h₁) := by
  subst hq' hq
  exact hAdj

/-- Abstract identification of the pasted composite of two `strictSquareIso` squares with a single
conjugated `strictSquareIso` square, proved once over abstract simplicial sets. -/
private theorem isLeftAdjointable_paste_strictSquareIso_of_comp
    {A B C A' B' C' : SSet.{v}}
    {p' : A ⟶ A'} {p : B ⟶ B'} {r : C ⟶ C'}
    {q'₁ : A ⟶ B} {q'₂ : B ⟶ C} {q'₁₂ : A ⟶ C}
    {q₁ : A' ⟶ B'} {q₂ : B' ⟶ C'} {q₁₂ : A' ⟶ C'}
    (h₁ : q'₁ ≫ p = p' ≫ q₁) (h₂ : q'₂ ≫ r = p ≫ q₂) (h₁₂ : q'₁₂ ≫ r = p' ≫ q₁₂)
    (hq' : q'₁ ≫ q'₂ = q'₁₂) (hq : q₁ ≫ q₂ = q₁₂)
    (hAdj₁₂ : IsLeftAdjointableSquare (strictSquareIso h₁₂)) :
    IsLeftAdjointable
      (Functor.associator (mapHomotopyCategory q'₁) (mapHomotopyCategory q'₂) (mapHomotopyCategory r) ≪≫
        Functor.isoWhiskerLeft (mapHomotopyCategory q'₁) (strictSquareIso h₂) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (strictSquareIso h₁) (mapHomotopyCategory q₂) ≪≫
        Functor.associator _ _ _) := by
  subst hq' hq
  have hcomp {X Y Z : SSet.{v}} (a : X ⟶ Y) (b : Y ⟶ Z) :
      mapHomotopyCategory (a ≫ b) = mapHomotopyCategory a ⋙ mapHomotopyCategory b :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp a b)
  have hIsoEq :
      (Functor.associator (mapHomotopyCategory q'₁) (mapHomotopyCategory q'₂) (mapHomotopyCategory r) ≪≫
        Functor.isoWhiskerLeft (mapHomotopyCategory q'₁) (strictSquareIso h₂) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (strictSquareIso h₁) (mapHomotopyCategory q₂) ≪≫
        Functor.associator _ _ _) =
      Functor.isoWhiskerRight (eqToIso (hcomp q'₁ q'₂)).symm _ ≪≫
        strictSquareIso h₁₂ ≪≫
        Functor.isoWhiskerLeft _ (eqToIso (hcomp q₁ q₂)) := by
    ext x
    simp only [strictSquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Category.id_comp, Category.comp_id, eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_map,
      eqToHom_trans]
  rw [hIsoEq]
  exact isLeftAdjointable_conj_horizontal (strictSquareIso h₁₂)
    (eqToIso (hcomp q₁ q₂)).symm (eqToIso (hcomp q'₁ q'₂)).symm hAdj₁₂

/-- Left adjointability of `strictSquareIso` for a strictly commuting square is preserved by
vertical pasting of strictly commuting squares of simplicial sets. -/
private theorem isLeftAdjointableSquare_strictSquareIso_paste_vertical
    {C' D' E' C D E : SSet.{v}}
    {p' : C' ⟶ C} {p : D' ⟶ D} {r : E' ⟶ E}
    {q'₁ : C' ⟶ D'} {q'₂ : D' ⟶ E'} {q₁ : C ⟶ D} {q₂ : D ⟶ E}
    (h₁ : q'₁ ≫ p = p' ≫ q₁) (h₂ : q'₂ ≫ r = p ≫ q₂)
    (hAdj₁ : IsLeftAdjointableSquare (strictSquareIso h₁))
    (hAdj₂ : IsLeftAdjointableSquare (strictSquareIso h₂)) :
    IsLeftAdjointableSquare (strictSquareIso (show (q'₁ ≫ q'₂) ≫ r = p' ≫ (q₁ ≫ q₂) by
      rw [Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc])) := by
  have hcomp {A B Z : SSet.{v}} (f : A ⟶ B) (g : B ⟶ Z) :
      mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)
  have hP := isLeftAdjointable_paste_vertical (strictSquareIso h₁) (strictSquareIso h₂) hAdj₁ hAdj₂
  have hIsoEq : strictSquareIso (show (q'₁ ≫ q'₂) ≫ r = p' ≫ (q₁ ≫ q₂) by
        rw [Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc]) =
      Functor.isoWhiskerRight (eqToIso (hcomp q'₁ q'₂)) (mapHomotopyCategory r) ≪≫
        (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (mapHomotopyCategory q'₁) (strictSquareIso h₂) ≪≫
          (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (strictSquareIso h₁) (mapHomotopyCategory q₂) ≪≫
          Functor.associator _ _ _) ≪≫
        Functor.isoWhiskerLeft (mapHomotopyCategory p') (eqToIso (hcomp q₁ q₂)).symm := by
    ext x
    simp only [strictSquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Category.id_comp, Category.comp_id, eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_map,
      eqToHom_trans]
  rw [IsLeftAdjointableSquare, hIsoEq]
  exact isLeftAdjointable_conj_horizontal _ (eqToIso (hcomp q₁ q₂)) (eqToIso (hcomp q'₁ q'₂)) hP

end MateAlgebra

/-! ### Section 2: Presheaf-Level Global-Sections Base Change and Filtered-Density Factorization -/

section PresheafBaseChange

/-- Restrict an adjunction `adj : L ⊣ R` between `C` and `D` along two fully faithful functors
`iC : C₀ ⥤ C` and `iD : D₀ ⥤ D` when `L` and `R` restrict strictly to `L₀ : C₀ ⥤ D₀` and
`R₀ : D₀ ⥤ C₀`, preserving the unit on objects. -/
private def restrictOrdinaryAdjunction
    {C₀ D₀ C D : Type*} [Category* C₀] [Category* D₀] [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {iC : C₀ ⥤ C} {iD : D₀ ⥤ D} (ffC : iC.FullyFaithful) (ffD : iD.FullyFaithful)
    {L₀ : C₀ ⥤ D₀} {R₀ : D₀ ⥤ C₀}
    (hL : iC ⋙ L = L₀ ⋙ iD) (hR : iD ⋙ R = R₀ ⋙ iC) :
    { adj₀ : L₀ ⊣ R₀ // ∀ x : C₀,
      iC.map (adj₀.unit.app x) =
        adj.unit.app (iC.obj x) ≫
          eqToHom (congrArg (fun F : C₀ ⥤ C ↦ F.obj x)
            (show (iC ⋙ L) ⋙ R = (L₀ ⋙ R₀) ⋙ iC by
              rw [hL, Functor.assoc, hR, ← Functor.assoc])) } := by
  let hLobj (x : C₀) : L.obj (iC.obj x) = iD.obj (L₀.obj x) :=
    congrArg (fun F : C₀ ⥤ D ↦ F.obj x) hL
  let hRobj (y : D₀) : R.obj (iD.obj y) = iC.obj (R₀.obj y) :=
    congrArg (fun F : D₀ ⥤ C ↦ F.obj y) hR
  let eL (x : C₀) : L.obj (iC.obj x) ≅ iD.obj (L₀.obj x) := eqToIso (hLobj x)
  let eR (y : D₀) : R.obj (iD.obj y) ≅ iC.obj (R₀.obj y) := eqToIso (hRobj y)
  let homEq (x : C₀) (y : D₀) : (L₀.obj x ⟶ y) ≃ (x ⟶ R₀.obj y) :=
    (ffD.homEquiv (X := L₀.obj x) (Y := y)).trans
      (((Iso.homCongr (eL x).symm (Iso.refl _)).trans
        (adj.homEquiv (iC.obj x) (iD.obj y))).trans
          ((Iso.homCongr (Iso.refl _) (eR y)).trans
            (ffC.homEquiv (X := x) (Y := R₀.obj y)).symm))
  have hNatL : ∀ {x' x : C₀} {y : D₀} (f : x' ⟶ x) (g : L₀.obj x ⟶ y),
      homEq x' y (L₀.map f ≫ g) = f ≫ homEq x y g := by
    intro x' x y f g
    apply ffC.map_injective
    simp only [homEq, Equiv.trans_apply, Functor.map_comp,
      Functor.FullyFaithful.homEquiv_apply, Functor.FullyFaithful.homEquiv_symm_apply,
      Functor.FullyFaithful.map_preimage, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
      Iso.refl_inv, Category.comp_id, Category.id_comp]
    have hLnat : L.map (iC.map f) ≫ (eL x).hom = (eL x').hom ≫ iD.map (L₀.map f) := by
      have := NatTrans.naturality (eqToHom hL) f
      simpa [eL, hLobj] using this
    rw [← Category.assoc ((eL x').hom), ← hLnat, Category.assoc, Adjunction.homEquiv_naturality_left,
      Category.assoc]
  have hNatR : ∀ {x : C₀} {y y' : D₀} (g : L₀.obj x ⟶ y) (k : y ⟶ y'),
      homEq x y' (g ≫ k) = homEq x y g ≫ R₀.map k := by
    intro x y y' g k
    apply ffC.map_injective
    simp only [homEq, Equiv.trans_apply, Functor.map_comp,
      Functor.FullyFaithful.homEquiv_apply, Functor.FullyFaithful.homEquiv_symm_apply,
      Functor.FullyFaithful.map_preimage, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
      Iso.refl_inv, Category.comp_id, Category.id_comp]
    have hRnat : R.map (iD.map k) ≫ (eR y').hom = (eR y).hom ≫ iC.map (R₀.map k) := by
      have := NatTrans.naturality (eqToHom hR) k
      simpa [eR, hRobj] using this
    rw [← Category.assoc ((eL x).hom), Adjunction.homEquiv_naturality_right, Category.assoc, hRnat,
      ← Category.assoc]
  let adj₀ : L₀ ⊣ R₀ := Adjunction.mkOfHomEquiv
    { homEquiv := homEq
      homEquiv_naturality_left_symm := fun {x' x y} f g ↦ by
        apply (homEq x' y).injective
        rw [Equiv.apply_symm_apply, hNatL, Equiv.apply_symm_apply]
      homEquiv_naturality_right := fun {x y y'} g k ↦ hNatR g k }
  refine ⟨adj₀, fun x ↦ ?_⟩
  change iC.map (homEq x (L₀.obj x) (𝟙 (L₀.obj x))) = _
  simp only [homEq, Equiv.trans_apply,
    Functor.FullyFaithful.homEquiv_apply, Functor.FullyFaithful.homEquiv_symm_apply,
    Functor.FullyFaithful.map_preimage, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
    Iso.refl_inv, Category.comp_id, Category.id_comp, Adjunction.homEquiv_unit]
  have hEq : R.map (eL x).hom ≫ (eR (L₀.obj x)).hom =
      eqToHom (congrArg (fun F : C₀ ⥤ C ↦ F.obj x)
        (show (iC ⋙ L) ⋙ R = (L₀ ⋙ R₀) ⋙ iC by
          rw [hL, Functor.assoc, hR, ← Functor.assoc])) := by
    simp only [eL, eR, eqToIso.hom, eqToHom_map, eqToHom_trans]
  rw [iD.map_id, Category.comp_id, Category.assoc, hEq]

/-- **Sheaf-preserving left adjoints yield unconditionally left-adjointable global-sections squares.**
Let `X` be any topological space and `adj : IsQuasicategoryLeftAdjoint f g` an adjunction between
quasicategories `C` and `D` whose left adjoint `f` preserves sheaves on `X`. Then the strictly
commuting global-sections square
```
  Shv(X; D) --sheavesPostcompose X adj--> Shv(X; C)
      |Γ                                     |Γ
      D     -------------g-------------->    C
```
is unconditionally left adjointable (`pushPullTransform` collapses to the left triangle identity
of `f ⊣ g` via `AdjunctionUnitTransformation.postcompose_component`). -/
theorem isLeftAdjointableSquare_sheafGlobalSections_of_leftAdjoint_preservesSheaves
    (X : Type u) [TopologicalSpace X] {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (adj : IsQuasicategoryLeftAdjoint f g)
    (hf : ∀ F : nerve (Opens X)ᵒᵖ ⟶ C, IsSheaf F → IsSheaf (F ≫ f)) :
    IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections (X := X) adj)) := by
  let U := nerve (Opens X)ᵒᵖ
  let : ((ihom U).obj C).Quasicategory := functorSimplicialSet_quasicategory U C
  let : ((ihom U).obj D).Quasicategory := functorSimplicialSet_quasicategory U D
  let : (sheavesOfSpace X C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (sheavesOfSpace X D : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let fShv : (sheavesOfSpace X C : SSet.{u}) ⟶ (sheavesOfSpace X D : SSet.{u}) :=
    fullSubcategoryPostcompose f fun F hF ↦ by
      change IsSheaf ((functionSpaceVertexEquiv _ D).symm (functionSpaceVertexEquiv _ D (F ≫ f)))
      rw [Equiv.symm_apply_apply]
      exact hf F ((mem_sheavesOfSpace_vertex F).1 ((mem_fullSubcategory_obj_zero _ _).2 hF))
  have hfShv_ι : fShv ≫ (sheavesOfSpace X D).ι = (sheavesOfSpace X C).ι ≫ (ihom U).map f :=
    fullSubcategoryPostcompose_ι _ _
  have hgShv_ι : sheavesPostcompose X adj ≫ (sheavesOfSpace X C).ι =
      (sheavesOfSpace X D).ι ≫ (ihom U).map g := by
    unfold sheavesPostcompose
    exact fullSubcategoryPostcompose_ι _ _
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 adj
  obtain ⟨adj₀, hadj₀⟩ := hη.hasPointwiseCounit.exists_adjunction
  obtain ⟨adjU, hadjU⟩ := η.exists_adjunction_postcompose hη U
  obtain ⟨ffC⟩ := (isFullyFaithful_fullSubcategory_ι (C := (ihom U).obj C) _).ordinary
  obtain ⟨ffD⟩ := (isFullyFaithful_fullSubcategory_ι (C := (ihom U).obj D) _).ordinary
  have hcomp {A B Z : SSet.{u}} (a : A ⟶ B) (b : B ⟶ Z) :
      mapHomotopyCategory a ⋙ mapHomotopyCategory b = mapHomotopyCategory (a ≫ b) :=
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp a b)).symm
  have hL : mapHomotopyCategory (sheavesOfSpace X C).ι ⋙ mapHomotopyCategory ((ihom U).map f) =
      mapHomotopyCategory fShv ⋙ mapHomotopyCategory (sheavesOfSpace X D).ι := by
    rw [hcomp, hcomp, hfShv_ι]
  have hR : mapHomotopyCategory (sheavesOfSpace X D).ι ⋙ mapHomotopyCategory ((ihom U).map g) =
      mapHomotopyCategory (sheavesPostcompose X adj) ⋙ mapHomotopyCategory (sheavesOfSpace X C).ι := by
    rw [hcomp, hcomp, hgShv_ι]
  obtain ⟨adjShv, hadjShv⟩ := restrictOrdinaryAdjunction adjU ffC ffD hL hR
  rw [IsLeftAdjointableSquare, isLeftAdjointable_iff_isIso_pushPullTransform adj₀ adjShv]
  have : ∀ x : (sheavesOfSpace X C : SSet.{u}).HomotopyCategory,
      IsIso ((pushPullTransform adj₀ adjShv
        (strictSquareIso (sheavesPostcompose_globalSections (X := X) adj)).hom).app x) := by
    intro x
    induction x using HomotopyCategory.rec with
    | mk w =>
      let ΓC := sheafGlobalSections X C
      let ΓD := sheafGlobalSections X D
      let evC := evalAtVertex (posetOpVertex (⊤ : Opens X)) C
      let evD := evalAtVertex (posetOpVertex (⊤ : Opens X)) D
      have hsq : fShv ≫ ΓD = ΓC ≫ f := by
        change fShv ≫ (sheavesOfSpace X D).ι ≫ evD = ((sheavesOfSpace X C).ι ≫ evC) ≫ f
        rw [← Category.assoc, hfShv_ι, Category.assoc, Category.assoc, ihom_map_comp_evalAtVertex]
      have hObj : ΓD.app (op ⦋0⦌) (fShv.app (op ⦋0⦌) w) = f.app (op ⦋0⦌) (ΓC.app (op ⦋0⦌) w) :=
        ConcreteCategory.congr_hom (congr_app hsq (op ⦋0⦌)) w
      have hUnitEv : (mapHomotopyCategory ΓC).map (adjShv.unit.app (HomotopyCategory.mk w)) =
          adj₀.unit.app (HomotopyCategory.mk (ΓC.app (op ⦋0⦌) w)) ≫
            eqToHom (by
              change HomotopyCategory.mk (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) (ΓC.app (op ⦋0⦌) w))) =
                HomotopyCategory.mk (ΓC.app (op ⦋0⦌)
                  ((sheavesPostcompose X adj).app (op ⦋0⦌) (fShv.app (op ⦋0⦌) w)))
              have h1 : ΓC.app (op ⦋0⦌) ((sheavesPostcompose X adj).app (op ⦋0⦌) (fShv.app (op ⦋0⦌) w)) =
                  g.app (op ⦋0⦌) (ΓD.app (op ⦋0⦌) (fShv.app (op ⦋0⦌) w)) :=
                ConcreteCategory.congr_hom
                  (congr_app (sheavesPostcompose_globalSections (X := X) adj) (op ⦋0⦌)) _
              rw [h1, hObj]) := by
        have hmap : (mapHomotopyCategory ΓC).map (adjShv.unit.app (HomotopyCategory.mk w)) =
            (mapHomotopyCategory evC).map
              ((mapHomotopyCategory (sheavesOfSpace X C).ι).map
                (adjShv.unit.app (HomotopyCategory.mk w))) := by
          obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
            (adjShv.unit.app (HomotopyCategory.mk w))
          rw [← he]
          rfl
        rw [hmap, hadjShv, Functor.map_comp]
        change (mapHomotopyCategory evC).map
            (adjU.unit.app (HomotopyCategory.mk ((sheavesOfSpace X C).ι.app (op ⦋0⦌) w))) ≫
            (mapHomotopyCategory evC).map (eqToHom _) = _
        rw [hadjU, hadj₀]
        have hedge : (((η.postcompose U).component ((sheavesOfSpace X C).ι.app (op ⦋0⦌) w)).map evC).edge =
            (η.component (ΓC.app (op ⦋0⦌) w)).edge :=
          η.postcompose_component ((sheavesOfSpace X C).ι.app (op ⦋0⦌) w) (posetOpVertex ⊤)
        have hhom := homMk_eq_of_edge_eq
          (((η.postcompose U).component ((sheavesOfSpace X C).ι.app (op ⦋0⦌) w)).map evC)
          (η.component (ΓC.app (op ⦋0⦌) w)) hedge
          (congrArg HomotopyCategory.mk ((η.component (ΓC.app (op ⦋0⦌) w)).tgt_eq.symm.trans
            ((congrArg (C.δ 0) hedge).symm.trans
              (((η.postcompose U).component ((sheavesOfSpace X C).ι.app (op ⦋0⦌) w)).map evC).tgt_eq)))
        rw [mapHomotopyCategory_map_homMk, hhom, Category.assoc, eqToHom_map, eqToHom_trans]
      have hMateEq :
          (pushPullTransform adj₀ adjShv
            (strictSquareIso (sheavesPostcompose_globalSections (X := X) adj)).hom).app
            (HomotopyCategory.mk w) =
          eqToHom (congrArg HomotopyCategory.mk hObj.symm) := by
        rw [pushPullTransform_app]
        have hSqApp := strictSquareIso_hom_app_mk (sheavesPostcompose_globalSections (X := X) adj)
          (fShv.app (op ⦋0⦌) w)
        change (mapHomotopyCategory f).map ((mapHomotopyCategory ΓC).map
              (adjShv.unit.app (HomotopyCategory.mk w))) ≫
            (mapHomotopyCategory f).map
              ((strictSquareIso (sheavesPostcompose_globalSections (X := X) adj)).hom.app
                (HomotopyCategory.mk (fShv.app (op ⦋0⦌) w))) ≫
            adj₀.counit.app (HomotopyCategory.mk (ΓD.app (op ⦋0⦌) (fShv.app (op ⦋0⦌) w))) = _
        rw [hSqApp, hUnitEv, Functor.map_comp, Category.assoc, eqToHom_map, eqToHom_trans_assoc]
        have hNat' : eqToHom (congrArg (mapHomotopyCategory g ⋙ mapHomotopyCategory f).obj
              (congrArg HomotopyCategory.mk hObj.symm)) ≫
            adj₀.counit.app (HomotopyCategory.mk (ΓD.app (op ⦋0⦌) (fShv.app (op ⦋0⦌) w))) =
            adj₀.counit.app (HomotopyCategory.mk (f.app (op ⦋0⦌) (ΓC.app (op ⦋0⦌) w))) ≫
            eqToHom (congrArg HomotopyCategory.mk hObj.symm) := by
          have := adj₀.counit.naturality (eqToHom (congrArg HomotopyCategory.mk hObj.symm))
          simpa only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map,
            eqToHom_map] using this
        have hTri := adj₀.left_triangle_components (HomotopyCategory.mk (ΓC.app (op ⦋0⦌) w))
        calc (mapHomotopyCategory f).map (adj₀.unit.app (HomotopyCategory.mk (ΓC.app (op ⦋0⦌) w))) ≫
              eqToHom _ ≫ adj₀.counit.app (HomotopyCategory.mk (ΓD.app (op ⦋0⦌) (fShv.app (op ⦋0⦌) w)))
            = (mapHomotopyCategory f).map (adj₀.unit.app (HomotopyCategory.mk (ΓC.app (op ⦋0⦌) w))) ≫
              adj₀.counit.app (HomotopyCategory.mk (f.app (op ⦋0⦌) (ΓC.app (op ⦋0⦌) w))) ≫
              eqToHom (congrArg HomotopyCategory.mk hObj.symm) := by
                rw [hNat']
          _ = 𝟙 _ ≫ eqToHom (congrArg HomotopyCategory.mk hObj.symm) := by
                rw [← Category.assoc]
                exact congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk hObj.symm)) hTri
          _ = eqToHom (congrArg HomotopyCategory.mk hObj.symm) := Category.id_comp _
      rw [hMateEq]
      infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- **Diagonal global-sections square from `K`-colimit preservation.** Let `X` be a small
topological space, `K` a `u`-small simplicial set, and `adj : colim_K ⊣ diagonalFunctor K 𝒮`.
If `Γ : Shv(X) ⟶ 𝒮` preserves `K`-indexed colimits, then the global-sections square for
`diagonalFunctor K spaces.{u}` is left adjointable. -/
theorem isLeftAdjointableSquare_sheafGlobalSections_diagonal_of_preservesColimits
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
    {colimK : (ihom K).obj spaces.{u} ⟶ spaces.{u}}
    (adj : IsQuasicategoryLeftAdjoint colimK (diagonalFunctor K spaces.{u}))
    (hPres : PreservesColimitsOfShape K (sheafGlobalSections X spaces.{u})) :
    IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections (X := X) adj)) := by
  have hSmall : ∀ (V : Opens X) (S : Set (Opens X)), IsCoveringSieve V S →
      FunctorToTypes.Small.{u} (nerve (posetSubBelow (· ∈ S) V)ᵒᵖ) :=
    fun V S _ ↦ small_nerve_posetSubBelow_of_small V S
  let cur : (sheavesOfSpace X ((ihom K).obj spaces.{u}) : SSet.{u + 1}) ≅
      (ihom K).obj (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
    sheafCurryingIso X K spaces.{u} (admitsCoveringSieveLimits_spaces hSmall)
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory K spaces.{u}
  have hShvTopos := isInfinityTopos_sheavesOfSpace X
  have hLeftAdj : IsLeftAdjointableSquare
      (leftSquareIso K (sheafGlobalSections X spaces.{u})) :=
    (isLeftAdjointableSquare_leftSquare_iff_preservesColimitsOfShape
      (fun d ↦ hShvTopos.admitsSmallColimits d)
      (fun d ↦ exists_colimitDiagram_spaces d)
      (sheafGlobalSections X spaces.{u})).2 hPres
  have hDiag : sheavesPostcompose X adj ≫ cur.hom =
      diagonalFunctor K (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) := by
    have hMono : Mono ((ihom K).map (sheavesOfSpace X spaces.{u}).ι) := inferInstance
    apply (cancel_mono ((ihom K).map (sheavesOfSpace X spaces.{u}).ι)).1
    rw [Category.assoc, sheafCurryingIso_hom_comp_ihom_map_ι, sheavesPostcompose,
      fullSubcategoryPostcompose_ι_assoc]
    have hSwap : (ihom (nerve (Opens X)ᵒᵖ)).map (diagonalFunctor K spaces.{u}) ≫
        (functorSwapIso (nerve (Opens X)ᵒᵖ) K spaces.{u}).hom =
        diagonalFunctor K ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}) := by
      let U := nerve (Opens X)ᵒᵖ
      let E := (ihom U).obj spaces.{u}
      apply uncurry_injective
      apply uncurry_injective
      dsimp only [functorSwapIso]
      rw [uncurry_uncurry_comp_functorSwapHom]
      rw [show (ihom U).map (diagonalFunctor K spaces.{u}) =
        𝟙 E ≫ (ihom U).map (diagonalFunctor K spaces.{u}) from (Category.id_comp _).symm]
      rw [uncurry_natural_right, uncurry_natural_left, diagonalFunctor, uncurry_curry,
        diagonalFunctor, uncurry_curry]
      rw [show snd K E = snd K E ≫ 𝟙 E from (Category.comp_id _).symm, uncurry_natural_left]
      have h1 : (K ◁ uncurry (𝟙 E)) ≫ snd K spaces.{u} = snd K (U ⊗ E) ≫ uncurry (𝟙 E) := by
        simp [whiskerLeft_snd]
      have h2 : swapTensor U K E ≫ snd K (U ⊗ E) = U ◁ snd K E := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [swapTensor]
      rw [h1, ← Category.assoc, h2]
    rw [hSwap, diagonalFunctor_naturality]
  have hΓCur : cur.hom ≫ (ihom K).map (sheafGlobalSections X spaces.{u}) =
      sheafGlobalSections X ((ihom K).obj spaces.{u}) :=
    sheafCurryingIso_hom_ihom_map_sheafEvaluation X K spaces.{u}
      (admitsCoveringSieveLimits_spaces hSmall) (⊤ : Opens X)
  have hcomp {A B Z : SSet.{u + 1}} (a : A ⟶ B) (b : B ⟶ Z) :
      mapHomotopyCategory (a ≫ b) = mapHomotopyCategory a ⋙ mapHomotopyCategory b :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp a b)
  let eCur : (sheavesOfSpace X ((ihom K).obj spaces.{u}) : SSet.{u + 1}).HomotopyCategory ≌
      ((ihom K).obj (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).HomotopyCategory :=
    { functor := mapHomotopyCategory cur.hom
      inverse := mapHomotopyCategory cur.inv
      unitIso := eqToIso (by
        rw [← hcomp, cur.hom_inv_id]
        exact (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)).symm)
      counitIso := eqToIso (by
        rw [← hcomp, cur.inv_hom_id]
        exact congrArg Cat.Hom.toFunctor (hoFunctor.map_id _))
      functor_unitIso_comp := fun x ↦ by
        simp only [eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans, eqToHom_refl] }
  have hEquivSq : IsLeftAdjointableSquare
      (strictSquareIso (show cur.inv ≫ sheafGlobalSections X ((ihom K).obj spaces.{u}) =
        (ihom K).map (sheafGlobalSections X spaces.{u}) ≫ 𝟙 ((ihom K).obj spaces.{u}) by
          rw [Category.comp_id, ← hΓCur, Iso.inv_hom_id_assoc])) := by
    have : (mapHomotopyCategory cur.inv).IsEquivalence := eCur.symm.isEquivalence_functor
    have : (mapHomotopyCategory (𝟙 ((ihom K).obj spaces.{u}))).IsEquivalence := by
      have hid : mapHomotopyCategory (𝟙 ((ihom K).obj spaces.{u})) = 𝟭 _ :=
        congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)
      rw [hid]
      infer_instance
    exact isLeftAdjointable_of_isEquivalence _
  have hSq1 : diagonalFunctor K (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ≫
      (ihom K).map (sheafGlobalSections X spaces.{u}) =
      sheafGlobalSections X spaces.{u} ≫ diagonalFunctor K spaces.{u} :=
    diagonalFunctor_naturality K (sheafGlobalSections X spaces.{u})
  have hSq2 : cur.inv ≫ sheafGlobalSections X ((ihom K).obj spaces.{u}) =
      (ihom K).map (sheafGlobalSections X spaces.{u}) ≫ 𝟙 ((ihom K).obj spaces.{u}) := by
    rw [Category.comp_id, ← hΓCur, Iso.inv_hom_id_assoc]
  have hPaste := isLeftAdjointableSquare_strictSquareIso_paste_vertical hSq1 hSq2
    (by
      have hEq : strictSquareIso hSq1 = leftSquareIso K (sheafGlobalSections X spaces.{u}) := rfl
      rwa [hEq])
    hEquivSq
  have hEqTop : sheavesPostcompose X adj =
      diagonalFunctor K (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ≫ cur.inv := by
    rw [← hDiag, Category.assoc, cur.hom_inv_id, Category.comp_id]
  have hEqBot : diagonalFunctor K spaces.{u} =
      diagonalFunctor K spaces.{u} ≫ 𝟙 ((ihom K).obj spaces.{u}) := (Category.comp_id _).symm
  exact isLeftAdjointableSquare_strictSquareIso_of_eq _ _ hEqTop hEqBot hPaste

/-- Every `u`-small quasicategory `K` gives an ∞-topos `(ihom K).obj spaces.{u}` (hence locally
small). -/
private theorem isLocallySmallQuasicategory_functorSpaces (K : SSet.{u + 1})
    [FunctorToTypes.Small.{u} K] [K.Quasicategory] :
    IsLocallySmallQuasicategory.{u, u + 1} ((ihom K).obj spaces.{u}) := by
  have : FunctorToTypes.Small.{u} K.op := fun d ↦
    small_of_injective (SSet.opObjEquiv (X := K) (n := d)).injective
  let K₀ : SSet.{u} := FunctorToTypes.shrink.{u, u + 1} K.op
  let e1 : (SSet.uliftFunctor.{u + 1, u}).obj K₀ ≅ K.op := IndAmbient.shrinkLiftIso.{u, u + 1} K.op
  have : K.op.Quasicategory := quasicategory_op
  have : ((SSet.uliftFunctor.{u + 1, u}).obj K₀).Quasicategory := by
    let : InnerFibration e1.hom := (isCartesianFibration_of_isIso e1.hom).innerFibration
    exact SSet.quasicategory_of_innerFibration e1.hom
  have : K₀.Quasicategory := (quasicategory_ulift_iff K₀).1 inferInstance
  let e2 : (SSet.uliftFunctor.{u + 1, u}).obj K₀.op ≅ K :=
    (SSet.opFunctor.mapIso e1) ≪≫ (SSet.opFunctorCompOpFunctorIso.app K)
  let eFun : presheaves K₀ ≅ (ihom K).obj spaces.{u} :=
    { hom := (pre e2.inv).app spaces.{u}
      inv := (pre e2.hom).app spaces.{u}
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, e2.hom_inv_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, e2.inv_hom_id, pre_id]; rfl }
  let : ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory K spaces.{u}
  have hTop : IsInfinityTopos.{u, u + 1} ((ihom K).obj spaces.{u}) :=
    isInfinityTopos_of_iso_presheaves eFun
  exact InfinityToposIsSemitopos.isLocallySmallQuasicategory_of_isInfinityTopos.{u, u + 1} hTop

/-- The `functorSwapIso` transpose `B ⟶ Fun(A, Z)` of a map `Q : A ⟶ Fun(B, Z)`. -/
private def functorSwapMap {A B Z : SSet.{v}} (Q : A ⟶ (ihom B).obj Z) : B ⟶ (ihom A).obj Z :=
  (functionSpaceVertexEquiv B ((ihom A).obj Z)).symm
    ((functorSwapIso A B Z).hom.app (op ⦋0⦌) (functionSpaceVertexEquiv A ((ihom B).obj Z) Q))

/-- Evaluating the `functorSwapIso` transpose `functorSwapMap Q : B ⟶ Fun(A, Z)` at
a vertex `a : A _⦋0⦌` yields the `a`-slice of `Q`. -/
private theorem functorSwap_eval_right {A B Z : SSet.{v}} (Q : A ⟶ (ihom B).obj Z) (a : A _⦋0⦌) :
    functorSwapMap Q ≫ evalAtVertex a Z =
      (functionSpaceVertexEquiv B Z).symm (Q.app (op ⦋0⦌) a) := by
  dsimp only [functorSwapMap]
  apply (functionSpaceVertexEquiv B Z).injective
  rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
  have hEv := functorSwapIso_hom_evalAtVertex B A Z a
  have hComp : (functorSwapIso A B Z).hom ≫ (ihom B).map (evalAtVertex a Z) =
      evalAtVertex a ((ihom B).obj Z) := by
    rw [← hEv, ← Category.assoc]
    change (functorSwapHom A B Z ≫ functorSwapHom B A Z) ≫ _ = _
    rw [functorSwapHom_comp_functorSwapHom, Category.id_comp]
  have hApp := ConcreteCategory.congr_hom (congr_app hComp (op ⦋0⦌))
    (functionSpaceVertexEquiv A ((ihom B).obj Z) Q)
  change ((functorSwapIso A B Z).hom ≫ (ihom B).map (evalAtVertex a Z)).app (op ⦋0⦌) _ = _
  rw [hApp]
  exact evalAtVertex_app_functionSpaceVertexEquiv Q a

/-- Evaluating the `functorSwapIso` transpose `functorSwapMap Q : B ⟶ Fun(A, Z)` at
a vertex `b : B _⦋0⦌` yields `Q ≫ evalAtVertex b Z`. -/
private theorem functorSwap_eval_left {A B Z : SSet.{v}} (Q : A ⟶ (ihom B).obj Z) (b : B _⦋0⦌) :
    (functionSpaceVertexEquiv A Z).symm ((functorSwapMap Q).app (op ⦋0⦌) b) =
      Q ≫ evalAtVertex b Z := by
  dsimp only [functorSwapMap]
  apply (functionSpaceVertexEquiv A Z).injective
  rw [Equiv.apply_symm_apply, ← evalAtVertex_app_functionSpaceVertexEquiv _ b,
    Equiv.apply_symm_apply]
  have hEv := functorSwapIso_hom_evalAtVertex A B Z b
  have hApp := ConcreteCategory.congr_hom (congr_app hEv (op ⦋0⦌))
    (functionSpaceVertexEquiv A ((ihom B).obj Z) Q)
  change ((functorSwapIso A B Z).hom ≫ evalAtVertex b ((ihom A).obj Z)).app (op ⦋0⦌) _ = _
  rw [hApp, functionSpaceVertexEquiv_post]

/-- Auxiliary filtered colimit cone presentation of `p.inverseImage` as a `u`-small filtered
colimit of representable evaluation functors `evalAtVertex v spaces.{u}`. -/
private theorem exists_filteredDensityCone_point
    {C : SSet.{u}} [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    (p : InfinityToposPoint (printedPresheaves C)) :
    ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K) (_ : K.Quasicategory),
      IsFiltered K ∧
      ∃ Q : simplicialRightCone K ⟶ (ihom (printedPresheaves C)).obj spaces.{u},
        IsColimitDiagram Q ∧
        AreHomotopic ((functionSpaceVertexEquiv _ _).symm (colimitConeApex Q)) p.inverseImage ∧
        ∀ k : K _⦋0⦌, ∃ v : ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌,
          AreHomotopic (evalAtVertex v spaces.{u})
            ((functionSpaceVertexEquiv _ _).symm
              ((simplicialRightConeDiagram.app K ≫ Q).app (op ⦋0⦌) k)) := by
  have : C.op.Quasicategory := quasicategory_op
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves C.op).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hpLex : IsLeftExact (printedYonedaEmbedding C ≫ p.inverseImage) := by
    have : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
      (quasicategory_ulift_iff C).2 inferInstance
    have : ((SSet.uliftFunctor.{u + 1, u}).obj C).op.Quasicategory := quasicategory_op
    have hY := isLeftExact_printedYonedaEmbedding hC
    exact IsKappaLeftExact.comp hY p.leftExact
  let Xp := presheafOpOfFunctor (printedYonedaEmbedding C ≫ p.inverseImage)
  let K := printedYonedaDensityIndex C.op Xp
  have hKSmall : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall C.op Xp
  have hKf : IsKappaFiltered K Cardinal.aleph0.{u} :=
    (isKappaFiltered_printedYonedaDensityIndex_iff_indKanExtension Xp).2
      ((isIndObject_op_iff_isLeftExact hC _).2 hpLex)
  have hKQC : K.Quasicategory := hKf.1
  have hKFilt : IsFiltered K := by
    have h := isKappaFiltered_lift_iff.{u + 1, u, u + 1} K Cardinal.aleph0.{u}
    rw [Cardinal.lift_aleph0] at h
    exact h.2 hKf
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse _).1
    (categoricalEquivalences_restrictionToPresheavesOp C)
  have hs : categoricalEquivalences s :=
    (categoricalEquivalences_iff_exists_inverse _).2 ⟨_, h₂, h₁⟩
  have hsρ (F : (printedPresheaves C.op) _⦋0⦌) : Nonempty (HomotopyCategory.mk
      ((restrictionToPresheavesOp C).app (op ⦋0⦌) (s.app (op ⦋0⦌) F)) ≅ HomotopyCategory.mk F) :=
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂).nonempty_iso_app F
  let r : simplicialRightCone K ⟶ (cocontinuousFunctors C : SSet.{u + 1}) :=
    printedYonedaDensityCone C.op Xp ≫ s
  have hr : IsColimitDiagram r := (isColimitDiagram_comp_iff_of_categoricalEquivalences hs _).2
    (isColimitDiagram_printedYonedaDensityCone C.op Xp)
  let Q : simplicialRightCone K ⟶ (ihom (printedPresheaves C)).obj spaces.{u} :=
    r ≫ (cocontinuousFunctors C).ι
  have hQ : IsColimitDiagram Q :=
    IsStableUnderSmallColimits.preservesSmallColimits_ι
      (isStableUnderSmallColimits_cocontinuousProperty C)
      (fun q ↦ exists_colimitDiagram_functorSpaces q) r hr
  have hpPres : PresheafAmbient.PreservesSmallColimits.{u} p.inverseImage :=
    fun q hq ↦ p.adjunction.isColimitDiagram_comp q hq
  have hapex : AreHomotopic ((functionSpaceVertexEquiv _ _).symm (colimitConeApex Q))
      p.inverseImage := by
    have h := areHomotopic_of_iso_restriction (s.app (op ⦋0⦌) Xp) hpPres (hsρ Xp)
    have hX : colimitConeApex Q =
        (cocontinuousFunctors C).ι.app (op ⦋0⦌) (s.app (op ⦋0⦌) Xp) := by
      have hc := printedYonedaDensityCone_apex C.op Xp
      change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫
        (printedYonedaDensityCone C.op Xp ≫ s) ≫ (cocontinuousFunctors C).ι) = _
      rw [Category.assoc, reassoc_of% hc, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
    rwa [hX]
  have hbase (k : K _⦋0⦌) : ∃ v : ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌,
      AreHomotopic (evalAtVertex v spaces.{u})
        ((functionSpaceVertexEquiv _ _).symm
          ((simplicialRightConeDiagram.app K ≫ Q).app (op ⦋0⦌) k)) := by
    let x : C _⦋0⦌ := opObjEquiv (printedYonedaDensityVertex k)
    let F := (simplicialRightConeDiagram.app K ≫ printedYonedaDensityCone C.op Xp).app (op ⦋0⦌) k
    have hF : F = presheafOpOfFunctor (printedCovariantYonedaRestriction x) := by
      rw [presheafOpOfFunctor_printedCovariantYonedaRestriction, Equiv.symm_apply_apply]
      exact densityCone_vertex C.op Xp k
    have hev : PresheafAmbient.PreservesSmallColimits.{u}
        (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}) := fun _ hq ↦
      (isColimitDiagram_functorSpaces_iff _).1 hq _
    refine ⟨printedYonedaEvaluationVertex x,
      (areHomotopic_of_iso_restriction (s.app (op ⦋0⦌) F) hev ?_).symm⟩
    obtain ⟨e⟩ := hsρ F
    obtain ⟨e'⟩ := nonempty_iso_presheafOpOfFunctor
      (areHomotopic_printedYonedaEmbedding_evalAtVertex x)
    exact ⟨e ≪≫ eqToIso (congrArg HomotopyCategory.mk hF) ≪≫ e'.symm⟩
  exact ⟨K, hKSmall, hKQC, hKFilt, Q, hQ, hapex, hbase⟩

/-- Two maps into a quasicategory that become equal after postcomposing with a categorical
equivalence are homotopic. -/
private theorem areHomotopic_of_comp_categoricalEquivalence
    {A B C : SSet.{v}} [B.Quasicategory] [C.Quasicategory]
    {f₁ f₂ : A ⟶ B} {p : B ⟶ C} (hp : SSet.categoricalEquivalences p) (h : f₁ ≫ p = f₂ ≫ p) :
    AreHomotopic f₁ f₂ := by
  obtain ⟨g, hg1, _⟩ := (SSet.categoricalEquivalences_iff_exists_inverse _).1 hp
  have hId : AreHomotopic (p ≫ g) (𝟙 B) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg1
  have h1 : AreHomotopic f₁ (f₁ ≫ p ≫ g) := by
    simpa only [Category.comp_id] using (hId.comp_left f₁).symm
  have h2 : AreHomotopic f₂ (f₂ ≫ p ≫ g) := by
    simpa only [Category.comp_id] using (hId.comp_left f₂).symm
  rw [← Category.assoc, h, Category.assoc] at h1
  exact h1.trans h2.symm

/-- Transposing a colimit cone `Q : K^▷ ⟶ Fun(A, 𝒮)` yields a functor `E : A ⟶ Fun(K, 𝒮)`
whose evaluations at vertices of `K` are the base slices of `Q`, together with a colimit left
adjoint `colimK ⊣ diagonalFunctor K 𝒮` such that `E ≫ colimK` is homotopic to the apex of `Q`. -/
private theorem exists_colimitFactorization_of_swap
    {A K : SSet.{u + 1}} [A.Quasicategory] [FunctorToTypes.Small.{u} K] [K.Quasicategory]
    (Q : simplicialRightCone K ⟶ (ihom A).obj spaces.{u}) (hQ : IsColimitDiagram Q) :
    ∃ (E : A ⟶ (ihom K).obj spaces.{u}) (colimK : (ihom K).obj spaces.{u} ⟶ spaces.{u}),
      (∀ k : K _⦋0⦌, E ≫ evalAtVertex k spaces.{u} =
        (functionSpaceVertexEquiv A spaces.{u}).symm
          ((simplicialRightConeDiagram.app K ≫ Q).app (op ⦋0⦌) k)) ∧
      IsQuasicategoryLeftAdjoint colimK (diagonalFunctor K spaces.{u}) ∧
      AreHomotopic (E ≫ colimK)
        ((functionSpaceVertexEquiv A spaces.{u}).symm (colimitConeApex Q)) := by
  let Qsw : A ⟶ (ihom (simplicialRightCone K)).obj spaces.{u} := functorSwapMap Q
  let E : A ⟶ (ihom K).obj spaces.{u} :=
    Qsw ≫ (pre (simplicialRightConeDiagram.app K)).app spaces.{u}
  have hE_eval (k : K _⦋0⦌) :
      E ≫ evalAtVertex k spaces.{u} =
        (functionSpaceVertexEquiv A spaces.{u}).symm
          ((simplicialRightConeDiagram.app K ≫ Q).app (op ⦋0⦌) k) := by
    dsimp only [E, Qsw]
    rw [Category.assoc, evalAtVertex_pre]
    exact functorSwap_eval_right Q ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k)
  let : ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory K spaces.{u}
  let : (functorSimplicialSet K spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory K spaces.{u}
  let : (functorSimplicialSet (simplicialJoin K (Δ[0] : SSet.{u + 1})) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ spaces.{u}
  have hTriv : trivialKanFibrations (colimitDiagramRestriction K spaces.{u}) :=
    trivialKanFibrations_colimitDiagramRestriction (fun d ↦ exists_colimitDiagram_spaces d)
  obtain ⟨sCol, hsCol⟩ := exists_colimitDiagramSection_of_trivialKanFibrations hTriv
  let colimK : (ihom K).obj spaces.{u} ⟶ spaces.{u} := colimitFunctorFromSection sCol
  have hColimAdj : IsQuasicategoryLeftAdjoint colimK (diagonalFunctor K spaces.{u}) :=
    colimitFunctorFromSection_isQuasicategoryLeftAdjoint K
      (fun {J} _ d ↦ exists_colimitDiagram_spaces d) sCol hsCol
  have hQsw_colim : Subcomplex.range Qsw ≤ colimitDiagrams K spaces.{u} := by
    apply range_le_fullSubcategory_of_vertices
    intro F
    change IsColimitDiagram
      (functorSimplicialSetVertexEquiv (simplicialRightCone K) spaces.{u} (Qsw.app (op ⦋0⦌) F))
    have hEq : functorSimplicialSetVertexEquiv (simplicialRightCone K) spaces.{u}
        (Qsw.app (op ⦋0⦌) F) = Q ≫ evalAtVertex F spaces.{u} := by
      rw [← functorSwap_eval_left Q F]
      apply (functionSpaceVertexEquiv (simplicialRightCone K) spaces.{u}).injective
      rw [Equiv.apply_symm_apply, ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        Equiv.symm_apply_apply]
    rw [hEq]
    exact (isColimitDiagram_functorSpaces_iff Q).1 hQ F
  let Qlift : A ⟶ (colimitDiagrams K spaces.{u} : SSet.{u + 1}) :=
    Subcomplex.lift Qsw hQsw_colim
  let : (colimitDiagrams K spaces.{u} : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hCat : SSet.categoricalEquivalences (colimitDiagramRestriction K spaces.{u}) := by
    have hTriv' := hTriv
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv'
    exact SSet.categoricalEquivalence_of_rlp_monomorphisms hTriv'
  have hLiftHom : AreHomotopic (E ≫ sCol) Qlift :=
    areHomotopic_of_comp_categoricalEquivalence hCat (by
      rw [Category.assoc, hsCol]
      dsimp only [colimitDiagramRestriction, E, Qlift, functorSimplicialSet]
      rw [Category.comp_id, Subcomplex.lift_ι_assoc]
      rfl)
  let apexK : (simplicialRightCone K) _⦋0⦌ := SSet.yonedaEquiv (simplicialRightConePoint.app K)
  have hQlift_apex : Qlift ≫ colimitDiagramApex K spaces.{u} =
      (functionSpaceVertexEquiv A spaces.{u}).symm (colimitConeApex Q) := by
    have hApexEq : colimitDiagramApex K spaces.{u} =
        (colimitDiagrams K spaces.{u}).ι ≫ evalAtVertex apexK spaces.{u} := by
      rw [colimitDiagramApex, evalAtVertex, colimitDiagramApexInclusion]
      congr 1
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [lift_fst]
        have hC : SSet.const apexK =
            stdSimplex.isTerminalObj₀.from ((ihom (simplicialRightCone K)).obj spaces.{u}) ≫
              SSet.yonedaEquiv.symm apexK := rfl
        rw [hC]
        dsimp only [apexK]
        rw [Equiv.symm_apply_apply]
        rfl
      · dsimp only [simplicialRightCone, functorSimplicialSet]
        exact (lift_snd _ _).symm
    rw [hApexEq, Subcomplex.lift_ι_assoc]
    have hApex : Q.app (op ⦋0⦌) apexK = colimitConeApex Q := by
      change Q.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialRightConePoint.app K)) =
        SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ Q)
      rw [SSet.yonedaEquiv_comp]
    rw [← hApex]
    exact functorSwap_eval_right Q apexK
  have hEColim : AreHomotopic (E ≫ colimK)
      ((functionSpaceVertexEquiv A spaces.{u}).symm (colimitConeApex Q)) := by
    have h1 : AreHomotopic (E ≫ colimK) (Qlift ≫ colimitDiagramApex K spaces.{u}) := by
      have h := hLiftHom.comp_right (colimitDiagramApex K spaces.{u})
      simpa only [colimK, colimitFunctorFromSection, Category.assoc] using h
    rwa [hQlift_apex] at h1
  exact ⟨E, colimK, hE_eval, hColimAdj, hEColim⟩

/-- **Filtered-density factorization of any point of `printedPresheaves C`.**
Let `C` be a small quasicategory admitting finite limits (`AdmitsFiniteColimits C.op`) and
`p : InfinityToposPoint (printedPresheaves C)` a point of `P(C)`. Then there exist a `u`-small
filtered quasicategory `K`, a functor `E : printedPresheaves C ⟶ (ihom K).obj spaces.{u}` whose
evaluations at every vertex `k : K _⦋0⦌` are homotopic to representable evaluations
`evalAtVertex v spaces.{u}` (so `E` preserves all small limits and in particular all sheaves on
every topological space `X`), a colimit left adjoint `colimK ⊣ diagonalFunctor K 𝒮`, and a right
adjoint `E ⊣ R` such that `p.pushforward` is homotopic to `diagonalFunctor K 𝒮 ≫ R`. -/
theorem exists_filteredDensityFactorization_point
    {C : SSet.{u}} [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    (p : InfinityToposPoint (printedPresheaves C)) :
    ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K) (_ : K.Quasicategory),
      IsFiltered K ∧
      ∃ (E : printedPresheaves C ⟶ (ihom K).obj spaces.{u})
        (colimK : (ihom K).obj spaces.{u} ⟶ spaces.{u})
        (R : (ihom K).obj spaces.{u} ⟶ printedPresheaves C),
        (∀ k : K _⦋0⦌, ∃ v : ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌,
          AreHomotopic (E ≫ evalAtVertex k spaces.{u}) (evalAtVertex v spaces.{u})) ∧
        IsQuasicategoryLeftAdjoint colimK (diagonalFunctor K spaces.{u}) ∧
        IsQuasicategoryLeftAdjoint E R ∧
        AreHomotopic p.pushforward (diagonalFunctor K spaces.{u} ≫ R) := by
  obtain ⟨K, hKSmall, hKQC, hKFilt, Q, hQ, hapex, hbase⟩ :=
    exists_filteredDensityCone_point hC p
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory K spaces.{u}
  obtain ⟨E, colimK, hE_eval, hColimAdj, hEColimApex⟩ :=
    exists_colimitFactorization_of_swap Q hQ
  have hE_pt (k : K _⦋0⦌) : ∃ v : ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌,
      AreHomotopic (E ≫ evalAtVertex k spaces.{u}) (evalAtVertex v spaces.{u}) := by
    obtain ⟨v, hv⟩ := hbase k
    exact ⟨v, hE_eval k ▸ hv.symm⟩
  have hEPres : PresheafUniversalProperty.PreservesSmallColimits E := by
    intro J hJ c hc
    refine (isColimitDiagram_functorSpaces_iff (c ≫ E)).2 fun k ↦ ?_
    obtain ⟨v, hv⟩ := hE_pt k
    rw [Category.assoc]
    exact (isColimitDiagram_iff_of_areHomotopic (hv.comp_left c)).2
      ((isColimitDiagram_functorSpaces_iff c).1 hc v)
  have hLoc := isLocallySmallQuasicategory_functorSpaces K
  let j' := locallySmallYonedaEmbedding ((ihom K).obj spaces.{u}) hLoc
  have hj' := isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding
    ((ihom K).obj spaces.{u}) hLoc
  let R := j' ≫ (pre (opFunctor.map (printedYonedaEmbedding C ≫ E))).app spaces.{u}
  have hRAdj : IsQuasicategoryLeftAdjoint E R :=
    isQuasicategoryLeftAdjoint_presheafColimitFunctor E hEPres j' hj'
  have hEColim : AreHomotopic (E ≫ colimK) p.inverseImage := hEColimApex.trans hapex
  have hTAdj : IsQuasicategoryLeftAdjoint (E ≫ colimK) (diagonalFunctor K spaces.{u} ≫ R) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hRAdj hColimAdj
  have hPushHom : AreHomotopic p.pushforward (diagonalFunctor K spaces.{u} ≫ R) :=
    p.adjunction.areHomotopic_rightAdjoint (hTAdj.of_areHomotopic_left hEColim)
  exact ⟨K, hKSmall, hKQC, hKFilt, E, colimK, R, hE_pt, hColimAdj, hRAdj, hPushHom⟩

end PresheafBaseChange

/-! ### Section 3: Unconditional Point and Enough-Points Global-Sections Base Change from Corollary 7.3.4.12 -/

section PointAndEnoughPointsBaseChange

/-- Explicit cylinder map for postcomposing a simplicial homotopy `β : SSet.Homotopy g₁ g₂` onto
the functor simplicial set `Fun(U, -)`. -/
private def postcomposeCylinder (U : SSet.{v}) {C D : SSet.{v}} {g₁ g₂ : D ⟶ C}
    (β : SSet.Homotopy g₁ g₂) : (ihom U).obj D ⊗ Δ[1] ⟶ (ihom U).obj C :=
  curry (lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ (ihom.ev U).app D) (snd _ _ ≫ snd _ _) ≫ β.h)

private theorem ι₀_comp_whiskerRight {A B : SSet.{v}} (f : A ⟶ B) :
    SSet.ι₀ ≫ (f ▷ Δ[1]) = f ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]

private theorem ι₁_comp_whiskerRight {A B : SSet.{v}} (f : A ⟶ B) :
    SSet.ι₁ ≫ (f ▷ Δ[1]) = f ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]

private theorem postcomposeCylinder_ι₀ (U : SSet.{v}) {C D : SSet.{v}} {g₁ g₂ : D ⟶ C}
    (β : SSet.Homotopy g₁ g₂) :
    SSet.ι₀ ≫ postcomposeCylinder U β = (ihom U).map g₁ := by
  apply uncurry_injective
  rw [postcomposeCylinder, uncurry_natural_left, uncurry_curry, ← Category.assoc]
  have h1 : (U ◁ SSet.ι₀) ≫ lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ (ihom.ev U).app D)
      (snd _ _ ≫ snd _ _) = (ihom.ev U).app D ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [comp_lift, lift_fst, Category.assoc, ← Category.assoc]
      have h2 : (U ◁ SSet.ι₀) ≫ lift (fst U _) (snd U _ ≫ fst _ _) = 𝟙 (U ⊗ (ihom U).obj D) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
      rw [h2, Category.id_comp]
      simp [SSet.ι₀]
    · simp [SSet.ι₀, SSet.comp_const]
  rw [h1, Category.assoc, β.h₀, ← uncurry_id_eq_ev, ← uncurry_natural_right, Category.id_comp]

private theorem postcomposeCylinder_ι₁ (U : SSet.{v}) {C D : SSet.{v}} {g₁ g₂ : D ⟶ C}
    (β : SSet.Homotopy g₁ g₂) :
    SSet.ι₁ ≫ postcomposeCylinder U β = (ihom U).map g₂ := by
  apply uncurry_injective
  rw [postcomposeCylinder, uncurry_natural_left, uncurry_curry, ← Category.assoc]
  have h1 : (U ◁ SSet.ι₁) ≫ lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ (ihom.ev U).app D)
      (snd _ _ ≫ snd _ _) = (ihom.ev U).app D ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [comp_lift, lift_fst, Category.assoc, ← Category.assoc]
      have h2 : (U ◁ SSet.ι₁) ≫ lift (fst U _) (snd U _ ≫ fst _ _) = 𝟙 (U ⊗ (ihom U).obj D) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
      rw [h2, Category.id_comp]
      simp [SSet.ι₁]
    · simp [SSet.ι₁, SSet.comp_const]
  rw [h1, Category.assoc, β.h₁, ← uncurry_id_eq_ev, ← uncurry_natural_right, Category.id_comp]

private theorem postcomposeCylinder_comp_evalAtVertex
    (U : SSet.{v}) {C D : SSet.{v}} {g₁ g₂ : D ⟶ C} (β : SSet.Homotopy g₁ g₂) (u₀ : U _⦋0⦌) :
    postcomposeCylinder U β ≫ evalAtVertex u₀ C = evalAtVertex u₀ D ▷ Δ[1] ≫ β.h := by
  rw [postcomposeCylinder, comp_evalAtVertex, uncurry_curry, ← Category.assoc]
  congr 1

/-- A cylinder `H : A ⊗ Δ[1] ⟶ B` whose two ends factor through `fullSubcategory B P` has its
entire range contained in `fullSubcategory B P` (since every vertex of `A ⊗ Δ[1]` lies on one of
the two ends). -/
private theorem range_le_fullSubcategory_of_cylinder
    {A B : SSet.{v}} {P : ObjectProperty B.HomotopyCategory}
    (H : A ⊗ Δ[1] ⟶ B) {f₀ f₁ : A ⟶ (fullSubcategory B P : SSet.{v})}
    (h₀ : SSet.ι₀ ≫ H = f₀ ≫ (fullSubcategory B P).ι)
    (h₁ : SSet.ι₁ ≫ H = f₁ ≫ (fullSubcategory B P).ι) :
    Subcomplex.range H ≤ fullSubcategory B P := by
  apply range_le_fullSubcategory_of_vertices
  rintro ⟨w, t⟩
  have ht : t = stdSimplex.obj₀Equiv.symm 0 ∨ t = stdSimplex.obj₀Equiv.symm 1 := by
    obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr hi.symm
  rcases ht with rfl | rfl
  · have hι : SSet.ι₀.app (op ⦋0⦌) w = ((w, stdSimplex.obj₀Equiv.symm 0) : (A ⊗ Δ[1]) _⦋0⦌) :=
      Prod.ext rfl (by
        change (SSet.const (X := A) (stdSimplex.obj₀Equiv.symm 0)).app (op ⦋0⦌) w = _
        have hId : (unop (op ⦋0⦌)).const ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
        simp [SSet.const_app, hId])
    have hApp := ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌)) w
    change H.app (op ⦋0⦌) (SSet.ι₀.app (op ⦋0⦌) w) = (f₀.app (op ⦋0⦌) w).val at hApp
    rw [hι] at hApp
    rw [← mem_fullSubcategory_obj_zero P, hApp]
    exact (f₀.app (op ⦋0⦌) w).property
  · have hι : SSet.ι₁.app (op ⦋0⦌) w = ((w, stdSimplex.obj₀Equiv.symm 1) : (A ⊗ Δ[1]) _⦋0⦌) :=
      Prod.ext rfl (by
        change (SSet.const (X := A) (stdSimplex.obj₀Equiv.symm 1)).app (op ⦋0⦌) w = _
        have hId : (unop (op ⦋0⦌)).const ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
        simp [SSet.const_app, hId])
    have hApp := ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) w
    change H.app (op ⦋0⦌) (SSet.ι₁.app (op ⦋0⦌) w) = (f₁.app (op ⦋0⦌) w).val at hApp
    rw [hι] at hApp
    rw [← mem_fullSubcategory_obj_zero P, hApp]
    exact (f₁.app (op ⦋0⦌) w).property

/-- A homotopy `H : SSet.Homotopy g₁ g₂` between two right adjoints `g₁, g₂ : D ⟶ C` induces a
compatible pair of natural isomorphisms on `h(g₁) ≅ h(g₂)` and
`h(sheavesPostcompose X adj₁) ≅ h(sheavesPostcompose X adj₂)` making the global-sections squares
conjugate. Hence left adjointability of `sheavesPostcompose_globalSections` is invariant under
homotopy of the right adjoint `g`. -/
private theorem isLeftAdjointableSquare_sheafGlobalSections_of_areHomotopic
    (X : Type u) [TopologicalSpace X] {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f₁ f₂ : C ⟶ D} {g₁ g₂ : D ⟶ C}
    (adj₁ : IsQuasicategoryLeftAdjoint f₁ g₁) (adj₂ : IsQuasicategoryLeftAdjoint f₂ g₂)
    (hHom : AreHomotopic g₁ g₂)
    (hAdj₂ : IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections (X := X) adj₂))) :
    IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections (X := X) adj₁)) := by
  let U := nerve (Opens X)ᵒᵖ
  let : ((ihom U).obj C).Quasicategory := functorSimplicialSet_quasicategory U C
  let : ((ihom U).obj D).Quasicategory := functorSimplicialSet_quasicategory U D
  let : (sheavesOfSpace X C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (sheavesOfSpace X D : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨β, hβ⟩ := hHom.exists_homotopy
  -- Lift `postcomposeCylinder U β` to a homotopy between `sheavesPostcompose X adj₁`
  -- and `sheavesPostcompose X adj₂` on `sheavesOfSpace X`.
  let Hcyl : (sheavesOfSpace X D : SSet.{u}) ⊗ Δ[1] ⟶ (ihom U).obj C :=
    (sheavesOfSpace X D).ι ▷ Δ[1] ≫ postcomposeCylinder U β
  have hHcyl₀ : SSet.ι₀ ≫ Hcyl = sheavesPostcompose X adj₁ ≫ (sheavesOfSpace X C).ι := by
    dsimp only [Hcyl]
    rw [← Category.assoc, ι₀_comp_whiskerRight, Category.assoc, postcomposeCylinder_ι₀,
      sheavesPostcompose, fullSubcategoryPostcompose_ι]
  have hHcyl₁ : SSet.ι₁ ≫ Hcyl = sheavesPostcompose X adj₂ ≫ (sheavesOfSpace X C).ι := by
    dsimp only [Hcyl]
    rw [← Category.assoc, ι₁_comp_whiskerRight, Category.assoc, postcomposeCylinder_ι₁,
      sheavesPostcompose, fullSubcategoryPostcompose_ι]
  let HshvCyl : (sheavesOfSpace X D : SSet.{u}) ⊗ Δ[1] ⟶ (sheavesOfSpace X C : SSet.{u}) :=
    Subcomplex.lift Hcyl (range_le_fullSubcategory_of_cylinder Hcyl hHcyl₀ hHcyl₁)
  have hHshv₀ : SSet.ι₀ ≫ HshvCyl = sheavesPostcompose X adj₁ := by
    apply (cancel_mono (sheavesOfSpace X C).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, hHcyl₀]
  have hHshv₁ : SSet.ι₁ ≫ HshvCyl = sheavesPostcompose X adj₂ := by
    apply (cancel_mono (sheavesOfSpace X C).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, hHcyl₁]
  let βShv : SSet.Homotopy (sheavesPostcompose X adj₁) (sheavesPostcompose X adj₂) :=
    { h := HshvCyl
      h₀ := hHshv₀
      h₁ := hHshv₁
      rel := by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        rintro ⟨x, _⟩
        exact x.property.elim }
  have hβShv_iso : ∀ w : (sheavesOfSpace X D : SSet.{u}) _⦋0⦌,
      IsIso (homMk (Edge.ofSimplicialObjectHomotopy βShv.toSimplicialObjectHomotopy w)) := by
    intro w
    obtain ⟨ffC⟩ := (isFullyFaithful_fullSubcategory_ι (C := (ihom U).obj C) _).ordinary
    have : (mapHomotopyCategory (sheavesOfSpace X C).ι).ReflectsIsomorphisms :=
      ffC.reflectsIsomorphisms
    have : IsIso ((mapHomotopyCategory (sheavesOfSpace X C).ι).map
        (homMk (Edge.ofSimplicialObjectHomotopy βShv.toSimplicialObjectHomotopy w))) := by
      refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff _).2 fun u₀ ↦ ?_
      have he : (((Edge.ofSimplicialObjectHomotopy βShv.toSimplicialObjectHomotopy w).map
          (sheavesOfSpace X C).ι).map (evalAtVertex u₀ C)).edge =
          (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy
            ((evalAtVertex u₀ D).app (op ⦋0⦌) ((sheavesOfSpace X D).ι.app (op ⦋0⦌) w))).edge := by
        have h1 : HshvCyl ≫ (sheavesOfSpace X C).ι ≫ evalAtVertex u₀ C =
            ((sheavesOfSpace X D).ι ≫ evalAtVertex u₀ D) ▷ Δ[1] ≫ β.h := by
          rw [Subcomplex.lift_ι_assoc]
          dsimp only [Hcyl]
          rw [Category.assoc, postcomposeCylinder_comp_evalAtVertex U β u₀,
            ← Category.assoc, ← comp_whiskerRight]
        apply SSet.yonedaEquiv.symm.injective
        simp only [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, simplicialHomotopy_component_yoneda]
        change ((lift (SSet.const w) (𝟙 Δ[1]) ≫ HshvCyl) ≫ (sheavesOfSpace X C).ι) ≫
          evalAtVertex u₀ C = _
        rw [Category.assoc, Category.assoc, h1, ← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
      have hIso0 := hβ ((evalAtVertex u₀ D).app (op ⦋0⦌) ((sheavesOfSpace X D).ι.app (op ⦋0⦌) w))
      rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
      exact isIso_homMk_of_edge_eq _ _ he.symm hIso0
    exact isIso_of_reflects_iso _ (mapHomotopyCategory (sheavesOfSpace X C).ι)
  have : IsIso (homotopyNatTransOfHomotopy β) := by
    have : ∀ x : D.HomotopyCategory, IsIso ((homotopyNatTransOfHomotopy β).app x) := by
      intro x
      induction x using HomotopyCategory.rec with
      | mk x => rw [homotopyNatTransOfHomotopy_app]; exact hβ x
    exact NatIso.isIso_of_isIso_app _
  have : IsIso (homotopyNatTransOfHomotopy βShv) := by
    have : ∀ x : (sheavesOfSpace X D : SSet.{u}).HomotopyCategory,
        IsIso ((homotopyNatTransOfHomotopy βShv).app x) := by
      intro x
      induction x using HomotopyCategory.rec with
      | mk x => rw [homotopyNatTransOfHomotopy_app]; exact hβShv_iso x
    exact NatIso.isIso_of_isIso_app _
  let α : mapHomotopyCategory g₁ ≅ mapHomotopyCategory g₂ :=
    asIso (homotopyNatTransOfHomotopy β)
  let γ : mapHomotopyCategory (sheavesPostcompose X adj₁) ≅
      mapHomotopyCategory (sheavesPostcompose X adj₂) :=
    asIso (homotopyNatTransOfHomotopy βShv)
  -- Verify `strictSquareIso adj₁ = isoWhiskerRight γ ΓC ≪≫ strictSquareIso adj₂ ≪≫ isoWhiskerLeft ΓD α.symm`!
  have hSqCompat : strictSquareIso (sheavesPostcompose_globalSections (X := X) adj₁) =
      Functor.isoWhiskerRight γ (mapHomotopyCategory (sheafGlobalSections X C)) ≪≫
        strictSquareIso (sheavesPostcompose_globalSections (X := X) adj₂) ≪≫
        Functor.isoWhiskerLeft (mapHomotopyCategory (sheafGlobalSections X D)) α.symm := by
    ext x
    induction x using HomotopyCategory.rec with
    | mk w =>
      have hCylTop : HshvCyl ≫ sheafGlobalSections X C =
          sheafGlobalSections X D ▷ Δ[1] ≫ β.h := by
        rw [sheafGlobalSections, sheafEvaluation, Subcomplex.lift_ι_assoc]
        dsimp only [Hcyl]
        rw [Category.assoc,
          postcomposeCylinder_comp_evalAtVertex U β (posetOpVertex (⊤ : Opens X)),
          ← Category.assoc, ← comp_whiskerRight]
        rfl
      have hEdgeTop : ((Edge.ofSimplicialObjectHomotopy βShv.toSimplicialObjectHomotopy w).map
          (sheafGlobalSections X C)).edge =
          (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy
            ((sheafGlobalSections X D).app (op ⦋0⦌) w)).edge := by
        apply SSet.yonedaEquiv.symm.injective
        simp only [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, simplicialHomotopy_component_yoneda]
        change (lift (SSet.const w) (𝟙 Δ[1]) ≫ HshvCyl) ≫ sheafGlobalSections X C = _
        rw [Category.assoc, hCylTop, ← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
      have hAppEq : (mapHomotopyCategory (sheafGlobalSections X C)).map (γ.hom.app (HomotopyCategory.mk w)) ≫
          (strictSquareIso (sheavesPostcompose_globalSections (X := X) adj₂)).hom.app
            (HomotopyCategory.mk w) =
          (strictSquareIso (sheavesPostcompose_globalSections (X := X) adj₁)).hom.app
            (HomotopyCategory.mk w) ≫
          α.hom.app ((mapHomotopyCategory (sheafGlobalSections X D)).obj (HomotopyCategory.mk w)) := by
        rw [strictSquareIso_hom_app_mk, strictSquareIso_hom_app_mk]
        dsimp only [α, γ, asIso_hom]
        rw [homotopyNatTransOfHomotopy_app]
        change (mapHomotopyCategory (sheafGlobalSections X C)).map
            (homMk (Edge.ofSimplicialObjectHomotopy βShv.toSimplicialObjectHomotopy w)) ≫
            eqToHom _ =
            eqToHom _ ≫ (homotopyNatTransOfHomotopy β).app
              (HomotopyCategory.mk ((sheafGlobalSections X D).app (op ⦋0⦌) w))
        rw [homotopyNatTransOfHomotopy_app, mapHomotopyCategory_map_homMk]
        exact homMk_eq_of_edge_eq_both _ _ hEdgeTop _ _
      simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
        Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Iso.symm_hom]
      rw [← Category.assoc, hAppEq, Category.assoc]
      have hInv : α.hom.app ((mapHomotopyCategory (sheafGlobalSections X D)).obj (HomotopyCategory.mk w)) ≫
          α.inv.app ((mapHomotopyCategory (sheafGlobalSections X D)).obj (HomotopyCategory.mk w)) = 𝟙 _ := by
        rw [← NatTrans.comp_app, α.hom_inv_id]; rfl
      rw [hInv]
      exact (Category.comp_id _).symm
  rw [IsLeftAdjointableSquare, hSqCompat]
  exact isLeftAdjointable_conj_horizontal _ α γ hAdj₂

/-- **Unconditional point base change on `printedPresheaves C` from Corollary 7.3.4.12 (no `K`-sheaves).**
Let `X` be any small topological space whose global sections functor `Γ : Shv(X) ⟶ 𝒮` preserves
small filtered colimits (`IsSmallKappaContinuous`), let `C` be a small quasicategory admitting
finite limits, and let `p : InfinityToposPoint (printedPresheaves C)` be any point of `P(C)`.
Then the global-sections base-change square for `p` is unconditionally left adjointable. -/
theorem isLeftAdjointableSquare_sheafGlobalSections_point_printedPresheaves_of_filteredColimits
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    (hΓ : IsSmallKappaContinuous.{u + 1, u, u} (sheafGlobalSections X spaces.{u}) Cardinal.aleph0)
    {C : SSet.{u}} [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    (p : InfinityToposPoint (printedPresheaves C)) :
    IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections (X := X) p.adjunction)) := by
  obtain ⟨K, hKSmall, hKQC, hKFilt, E, colimK, R, hE_pt, hColimAdj, hRAdj, hPushHom⟩ :=
    exists_filteredDensityFactorization_point hC p
  let : ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory K spaces.{u}
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  -- Step 1: `E` preserves sheaves on `X` because `E ≫ evalAtVertex k ≃ evalAtVertex v`.
  have hESheaf : ∀ F : nerve (Opens X)ᵒᵖ ⟶ printedPresheaves C, IsSheaf F → IsSheaf (F ≫ E) := by
    intro F hF V S hS
    let hSmall : FunctorToTypes.Small.{u} (nerve (posetSubBelow (· ∈ S) V)ᵒᵖ) :=
      small_nerve_posetSubBelow_of_small V S
    refine (@presheaves.isLimitDiagram_functorSpaces_iff _ _ hSmall _).2 fun k ↦ ?_
    obtain ⟨v, hv⟩ := hE_pt k
    have h1 := (@presheaves.isLimitDiagram_functorSpaces_iff _ _ hSmall _).1 (hF V S hS) v
    have h2 : AreHomotopic ((posetCone (· ∈ S) V ≫ F) ≫ (E ≫ evalAtVertex k spaces.{u}))
        ((posetCone (· ∈ S) V ≫ F) ≫ evalAtVertex v spaces.{u}) :=
      hv.comp_left (posetCone (· ∈ S) V ≫ F)
    simpa only [Category.assoc] using (isLimitDiagram_iff_of_areHomotopic h2).2 h1
  have hAdjR : IsLeftAdjointableSquare
      (strictSquareIso (sheavesPostcompose_globalSections (X := X) hRAdj)) :=
    isLeftAdjointableSquare_sheafGlobalSections_of_leftAdjoint_preservesSheaves X hRAdj hESheaf
  -- Step 2: `diagonalFunctor K spaces.{u}` is left adjointable since `K` is `u`-small and filtered.
  have hKFilt' : IsKappaFiltered K Cardinal.aleph0.{u} := by
    have h := isKappaFiltered_lift_iff.{u + 1, u, u + 1} K Cardinal.aleph0.{u}
    rw [Cardinal.lift_aleph0] at h
    exact h.1 hKFilt
  have hPresK : PreservesColimitsOfShape K (sheafGlobalSections X spaces.{u}) :=
    fun c hc ↦ hΓ.preserves_colimit hKFilt' c hc
  have hAdjδ : IsLeftAdjointableSquare
      (strictSquareIso (sheavesPostcompose_globalSections (X := X) hColimAdj)) :=
    isLeftAdjointableSquare_sheafGlobalSections_diagonal_of_preservesColimits X K hColimAdj hPresK
  -- Step 3: Paste `diagonalFunctor K` and `R` vertically, then transfer along `p.pushforward ≃ δ ≫ R`.
  have hCompAdj : IsQuasicategoryLeftAdjoint (E ≫ colimK) (diagonalFunctor K spaces.{u} ≫ R) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hRAdj hColimAdj
  have hPostComp : sheavesPostcompose X hColimAdj ≫ sheavesPostcompose X hRAdj =
      sheavesPostcompose X hCompAdj := by
    apply (cancel_mono (sheavesOfSpace X (printedPresheaves C)).ι).1
    simp only [Category.assoc, sheavesPostcompose, fullSubcategoryPostcompose_ι,
      fullSubcategoryPostcompose_ι_assoc, Functor.map_comp]
  have hAdjPaste : IsLeftAdjointableSquare
      (strictSquareIso (sheavesPostcompose_globalSections (X := X) hCompAdj)) := by
    have hP := isLeftAdjointableSquare_strictSquareIso_paste_vertical
      (sheavesPostcompose_globalSections (X := X) hColimAdj)
      (sheavesPostcompose_globalSections (X := X) hRAdj) hAdjδ hAdjR
    exact isLeftAdjointableSquare_strictSquareIso_of_eq _ _ hPostComp.symm rfl hP
  exact isLeftAdjointableSquare_sheafGlobalSections_of_areHomotopic X p.adjunction hCompAdj
    hPushHom hAdjPaste

/-- Postcomposition on `sheavesOfSpace X` by a geometric morphism `f` admits a left adjoint. -/
private theorem exists_sheavesPostcompose_leftAdjoint
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒴₁ 𝒴₂ : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} 𝒴₁ 𝒴₂) :
    ∃ (L' : (sheavesOfSpace X 𝒴₂ : SSet.{u + 1}) ⟶ (sheavesOfSpace X 𝒴₁ : SSet.{u + 1})),
      IsQuasicategoryLeftAdjoint L' (sheavesPostcompose X f.adjunction) := by
  let : 𝒴₁.Quasicategory := f.sourceTopos.quasicategory
  let : 𝒴₂.Quasicategory := f.targetTopos.quasicategory
  obtain ⟨L', hAdj, -⟩ := isGeometricPushforward_sheavesPostcomp X f.sourceTopos f.targetTopos
    ⟨f.inverseImage, f.adjunction, f.leftExact⟩
  have hEq : sheavesPostcomp X f.pushforward ⟨f.inverseImage, f.adjunction⟩ =
      sheavesPostcompose X f.adjunction := by
    apply (cancel_mono (sheavesOfSpace X 𝒴₂).ι).1
    unfold sheavesPostcomp sheavesPostcompose
    rw [Subcomplex.lift_ι, fullSubcategoryPostcompose_ι]
  exact ⟨L', hEq ▸ hAdj⟩

/-- **Unconditional point base change on EVERY ∞-topos `𝒴` from Corollary 7.3.4.12 (no `K`-sheaves).**
Let `X` be any small topological space whose global sections `Γ : Shv(X) ⟶ 𝒮` preserve small
filtered colimits (`IsSmallKappaContinuous`), let `𝒴` be ANY ∞-topos, and let
`y : InfinityToposPoint 𝒴` be ANY point of `𝒴`. Then the global-sections base-change square
```
  Shv(X) --sheavesPostcompose X y.adjunction--> Shv(X; 𝒴)
    |Γ                                             |Γ
    𝒮    ------------y.pushforward------------>    𝒴
```
is unconditionally left adjointable (proved via Giraud finite-limit presentation `𝒴 ↪ P(C)` and
fully-faithful right-factor cancellation). -/
theorem isLeftAdjointableSquare_sheafGlobalSections_point_of_filteredColimits
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    (hΓ : IsSmallKappaContinuous.{u + 1, u, u} (sheafGlobalSections X spaces.{u}) Cardinal.aleph0)
    {𝒴 : SSet.{u + 1}} (y : InfinityToposPoint 𝒴) :
    IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections (X := X) y.adjunction)) := by
  let : 𝒴.Quasicategory := y.targetTopos.quasicategory
  obtain ⟨C, hCQC, hC, L, R, hLR, hRff, hLlex, -⟩ :=
    ToposCotensorExistence.exists_finiteLimitPresheafLocalization_of_isInfinityTopos.{u, u + 1}
      y.targetTopos
  let eP : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.toIso) (fun _ ↦ rfl)
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let L' : printedPresheaves C ⟶ 𝒴 := eP.inv ≫ L
  let R' : 𝒴 ⟶ printedPresheaves C := R ≫ eP.hom
  have hLR' : IsQuasicategoryLeftAdjoint L' R' :=
    hLR.of_endpointIso eP.symm (Iso.refl _) (by simp [L']) (by simp [R'])
  have hR'ff : SimplicialMap.IsFullyFaithful R' :=
    AccessibleLocalization.isFullyFaithful_comp hRff
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso eP.hom)).1
  have hL'lex : IsLeftExact L' :=
    IsKappaLeftExact.comp
      (isLeftExact_of_isCategoricalEquivalence (SimplicialMap.IsCategoricalEquivalence.of_isIso eP.inv))
      hLlex
  have hPCtop : IsInfinityTopos.{u, u + 1} (printedPresheaves C) :=
    isInfinityTopos_of_iso_presheaves (Iso.refl _)
  let j : GeometricMorphism.{u, u + 1} 𝒴 (printedPresheaves C) :=
    ⟨y.targetTopos, hPCtop, R', L', hLR', hL'lex⟩
  let yj : InfinityToposPoint (printedPresheaves C) := y.comp j
  have hPasteAdj : IsLeftAdjointableSquare
      (strictSquareIso (sheavesPostcompose_globalSections (X := X) yj.adjunction)) :=
    isLeftAdjointableSquare_sheafGlobalSections_point_printedPresheaves_of_filteredColimits X hΓ hC yj
  -- Obtain ordinary adjunctions for `y`, `j`, and their sheaf postcompositions.
  obtain ⟨adj_y⟩ := y.adjunction.nonempty_adjunction
  obtain ⟨adj_j⟩ := j.adjunction.nonempty_adjunction
  obtain ⟨Ly', hyShv_adj⟩ := exists_sheavesPostcompose_leftAdjoint X y
  obtain ⟨Lj', hjShv_adj⟩ := exists_sheavesPostcompose_leftAdjoint X j
  obtain ⟨adj_y'⟩ := hyShv_adj.nonempty_adjunction
  obtain ⟨adj_j'⟩ := hjShv_adj.nonempty_adjunction
  -- Check that `adj_j` and `adj_j'` have invertible counits (because `j.pushforward` and
  -- `sheavesPostcompose X j.adjunction` are fully faithful!).
  have hR'counit : IsIso adj_j.counit := by
    have hRL : AreHomotopic (j.pushforward ≫ j.inverseImage) (𝟙 𝒴) :=
      j.adjunction.areHomotopic_counit hR'ff
    obtain ⟨e⟩ := hRL.nonempty_mapHomotopyCategory_iso
    have hcomp : mapHomotopyCategory j.pushforward ⋙ mapHomotopyCategory j.inverseImage =
        mapHomotopyCategory (j.pushforward ≫ j.inverseImage) :=
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm
    have hid : mapHomotopyCategory (𝟙 𝒴) = 𝟭 _ :=
      congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)
    let ffj := adj_j.fullyFaithfulROfCompIsoId (eqToIso hcomp ≪≫ e ≪≫ eqToIso hid)
    have := ffj.full
    have := ffj.faithful
    infer_instance
  have hR'shv_ff : SimplicialMap.IsFullyFaithful (sheavesPostcompose X j.adjunction) := by
    have hι : sheavesPostcompose X j.adjunction ≫ (sheavesOfSpace X (printedPresheaves C)).ι =
        (sheavesOfSpace X 𝒴).ι ≫ (ihom (nerve (Opens X)ᵒᵖ)).map j.pushforward := by
      unfold sheavesPostcompose; exact fullSubcategoryPostcompose_ι _ _
    have h1 := AccessibleLocalization.isFullyFaithful_comp
      (isFullyFaithful_fullSubcategory_ι (C := (ihom (nerve (Opens X)ᵒᵖ)).obj 𝒴) (sheafObjects X 𝒴))
      (isFullyFaithful_ihom_map hR'ff)
    rw [← hι] at h1
    exact AccessibleLocalization.isFullyFaithful_of_comp_right (isFullyFaithful_fullSubcategory_ι _) h1
  have hR'shv_counit : IsIso adj_j'.counit := by
    have hRL : AreHomotopic (sheavesPostcompose X j.adjunction ≫ Lj')
        (𝟙 (sheavesOfSpace X 𝒴 : SSet.{u + 1})) :=
      hjShv_adj.areHomotopic_counit hR'shv_ff
    obtain ⟨e⟩ := hRL.nonempty_mapHomotopyCategory_iso
    have hcomp : mapHomotopyCategory (sheavesPostcompose X j.adjunction) ⋙
        mapHomotopyCategory Lj' =
        mapHomotopyCategory (sheavesPostcompose X j.adjunction ≫ Lj') :=
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm
    have hid : mapHomotopyCategory (𝟙 (sheavesOfSpace X 𝒴 : SSet.{u + 1})) = 𝟭 _ :=
      congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)
    let ffj' := adj_j'.fullyFaithfulROfCompIsoId (eqToIso hcomp ≪≫ e ≪≫ eqToIso hid)
    have := ffj'.full
    have := ffj'.faithful
    infer_instance
  -- Match the pasted square of `y` and `j` with `yj` and apply fully-faithful cancellation!
  have hPostComp : sheavesPostcompose X y.adjunction ≫ sheavesPostcompose X j.adjunction =
      sheavesPostcompose X yj.adjunction := by
    apply (cancel_mono (sheavesOfSpace X (printedPresheaves C)).ι).1
    simp only [Category.assoc, sheavesPostcompose, fullSubcategoryPostcompose_ι,
      fullSubcategoryPostcompose_ι_assoc]
    rfl
  have hPasted := isLeftAdjointable_paste_strictSquareIso_of_comp
    (sheavesPostcompose_globalSections (X := X) y.adjunction)
    (sheavesPostcompose_globalSections (X := X) j.adjunction)
    (sheavesPostcompose_globalSections (X := X) yj.adjunction)
    hPostComp rfl hPasteAdj
  exact isLeftAdjointable_of_paste_vertical_fullyFaithful adj_y adj_y' adj_j adj_j'
    (strictSquareIso (sheavesPostcompose_globalSections (X := X) y.adjunction))
    (strictSquareIso (sheavesPostcompose_globalSections (X := X) j.adjunction)) hPasted

/-- **Every presheaf ∞-topos `printedPresheaves C` has enough points.**
Evaluation at every vertex `v` of `(ulift C.op)` is the inverse image of an `InfinityToposPoint`
(via right Kan extension along `SSet.const v : Δ[0] ⟶ ulift C.op`), and evaluation detects
equivalences in functor spaces (`PointwiseIsomorphisms.isIso_homMk_iff`). -/
theorem hasEnoughPoints_printedPresheaves (C : SSet.{u}) [C.Quasicategory] :
    HasEnoughPoints (printedPresheaves C) := by
  let A := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  have : FunctorToTypes.Small.{u} A := fun d ↦ small_of_injective Equiv.ulift.injective
  have : FunctorToTypes.Small.{u} (Δ[0] : SSet.{u + 1}) := fun d ↦
    small_of_injective (f := fun _ : (Δ[0] : SSet.{u + 1}).obj d ↦ (PUnit.unit : PUnit.{u + 1})) (by
      intro x y _
      have he := stdSimplex.isTerminalObj₀.hom_ext
        (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y)
      simpa using congrArg SSet.yonedaEquiv he)
  have small_op : ∀ (S : SSet.{u + 1}) [FunctorToTypes.Small.{u} S],
      FunctorToTypes.Small.{u} S.op := fun S hS d ↦ by
    let : Small.{u} (S.obj d) := hS d
    exact small_of_injective (SSet.opObjEquiv (X := S) (n := d)).injective
  have hColimOp : ∀ {J : SSet.{u + 1}} [FunctorToTypes.Small.{u} J] (b : J ⟶ spaces.{u}.op),
      ∃ q : simplicialRightCone J ⟶ spaces.{u}.op,
        simplicialRightConeDiagram.app J ≫ q = b ∧ IsColimitDiagram q := by
    intro J hJ b
    let : FunctorToTypes.Small.{u} J.op := small_op J
    let b' : J.op ⟶ spaces.{u} := opFunctor.map b ≫ (opFunctorCompOpFunctorIso.app spaces.{u}).hom
    obtain ⟨q, hq, _, hlim⟩ := exists_limitDiagram_spaces b'
    let : spaces.{u}.op.Quasicategory := quasicategory_op
    let e : J.op.op ≅ J := opFunctorCompOpFunctorIso.app J
    let q' : simplicialRightCone J ⟶ spaces.{u}.op :=
      simplicialRightConeFunctor.map e.inv ≫ oppositeLimitConeDiagram q
    refine ⟨q', ?_, ?_⟩
    · dsimp only [q']
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality,
        Category.assoc, oppositeLimitConeDiagram, simplicialLeftConeOpIso_inv_diagram_assoc,
        ← Functor.map_comp, hq, Functor.map_comp, ← Category.assoc]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    · exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) _).1
        ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hlim)
  have hPCtop : IsInfinityTopos.{u, u + 1} (printedPresheaves C) :=
    isInfinityTopos_of_iso_presheaves (Iso.refl _)
  intro x y f hf
  refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff f).2 fun v ↦ ?_
  -- Build the evaluation point `ev_v : printedPresheaves C ⟶ spaces.{u}` as an `InfinityToposPoint`.
  let δv : (Δ[0] : SSet.{u + 1}) ⟶ A := SSet.const v
  let : FunctorToTypes.Small.{u} (Δ[0] : SSet.{u + 1}).op := small_op _
  let : FunctorToTypes.Small.{u} A.op := small_op A
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  obtain ⟨L, hL, -⟩ := SmallLeftKanAdjoint.exists_pointwiseLeftKanExtension_leftAdjoint.{u + 1, u}
    (opFunctor.map δv) @hColimOp
  let e0 := functionSpaceOpIso (Δ[0] : SSet.{u + 1}) spaces.{u}
  let eA := functionSpaceOpIso A spaces.{u}
  let ff : opFunctor.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  let R₀ : (ihom (Δ[0] : SSet.{u + 1})).obj spaces.{u} ⟶ printedPresheaves C :=
    ff.preimage (e0.hom ≫ L ≫ eA.inv)
  have hR₀ : opFunctor.map R₀ ≫ eA.hom = e0.hom ≫ L := by
    rw [ff.map_preimage, Category.assoc, Category.assoc, eA.inv_hom_id, Category.comp_id]
  let : ((ihom (Δ[0] : SSet.{u + 1})).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (Δ[0] : SSet.{u + 1})).obj spaces.{u}).op.Quasicategory := quasicategory_op
  let : (printedPresheaves C).op.Quasicategory := quasicategory_op
  have hAdj₀ : IsQuasicategoryLeftAdjoint ((pre δv).app spaces.{u}) R₀ :=
    isQuasicategoryLeftAdjoint_of_op (hL.of_endpointIso e0 eA hR₀.symm
      (functionSpaceOpIso_pre δv).symm)
  let ePt := pointFunctorIso spaces.{u}
  let R : spaces.{u} ⟶ printedPresheaves C := ePt.inv ≫ R₀
  have hEvEq : (pre δv).app spaces.{u} ≫ ePt.hom = evalAtVertex v spaces.{u} := by
    change (pre (SSet.const v)).app spaces.{u} ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) spaces.{u} = _
    rw [evalAtVertex_pre]
    simp [SSet.const_app]
  have hAdj : IsQuasicategoryLeftAdjoint (evalAtVertex v spaces.{u}) R := by
    rw [← hEvEq]
    exact hAdj₀.of_endpointIso (Iso.refl _) ePt.symm (by simp) (by simp [R])
  have hLex : IsLeftExact (evalAtVertex v spaces.{u}) :=
    (isLeftExact_iff_preservesFiniteLimitDiagrams
      (admitsFiniteColimits_op_functorSpaces A) _).2 fun _ _ q hq ↦
        (FunctorFilteredColimits.isFiniteLimitDiagram_functor_iff
          admitsFiniteColimits_op_spaces q).1 hq v
  let pt : InfinityToposPoint (printedPresheaves C) :=
    ⟨isInfinityTopos_spaces.{u}, hPCtop, R, evalAtVertex v spaces.{u}, hAdj, hLex⟩
  exact hf pt

/-- **Unconditional enough-points global-sections base change from Corollary 7.3.4.12 (no `K`-sheaves).**
Let `X` be any small topological space whose global sections `Γ : Shv(X) ⟶ 𝒮` preserve small
filtered colimits (`IsSmallKappaContinuous`). Then for EVERY geometric morphism
`f : GeometricMorphism.{u, u + 1} 𝒴'' 𝒴'` whose domain `𝒴''` has enough points
(`HasEnoughPoints 𝒴''`), the global-sections base-change square
```
  Shv(X; 𝒴'') --sheavesPostcompose X f.adjunction--> Shv(X; 𝒴')
      |Γ                                                 |Γ
      𝒴''     -----------f.pushforward-------------->    𝒴'
```
is unconditionally left adjointable. -/
theorem isLeftAdjointableSquare_sheafGlobalSections_of_hasEnoughPoints_of_filteredColimits
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    (hΓ : IsSmallKappaContinuous.{u + 1, u, u} (sheafGlobalSections X spaces.{u}) Cardinal.aleph0)
    {𝒴'' 𝒴' : SSet.{u + 1}} (hPts : HasEnoughPoints 𝒴'')
    (f : GeometricMorphism.{u, u + 1} 𝒴'' 𝒴') :
    IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections (X := X) f.adjunction)) := by
  let : 𝒴''.Quasicategory := f.sourceTopos.quasicategory
  let : 𝒴'.Quasicategory := f.targetTopos.quasicategory
  obtain ⟨adj_f⟩ := f.adjunction.nonempty_adjunction
  obtain ⟨Lf', hfShv_adj⟩ := exists_sheavesPostcompose_leftAdjoint X f
  obtain ⟨adj_f'⟩ := hfShv_adj.nonempty_adjunction
  have hcomp {A B Z : SSet.{u + 1}} (a : A ⟶ B) (b : B ⟶ Z) :
      mapHomotopyCategory (a ≫ b) = mapHomotopyCategory a ⋙ mapHomotopyCategory b :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp a b)
  let adj₁ : ∀ y : InfinityToposPoint 𝒴'',
      mapHomotopyCategory y.inverseImage ⊣ mapHomotopyCategory y.pushforward :=
    fun y ↦ y.adjunction.nonempty_adjunction.some
  let adj'₁ : ∀ y : InfinityToposPoint 𝒴'',
      mapHomotopyCategory (exists_sheavesPostcompose_leftAdjoint X y).choose ⊣
      mapHomotopyCategory (sheavesPostcompose X y.adjunction) :=
    fun y ↦ (exists_sheavesPostcompose_leftAdjoint X y).choose_spec.nonempty_adjunction.some
  have hCons : ∀ ⦃x z : 𝒴''.HomotopyCategory⦄ (g : x ⟶ z),
      (∀ y : InfinityToposPoint 𝒴'', IsIso ((mapHomotopyCategory y.inverseImage).map g)) →
      IsIso g := by
    intro x z g hg
    induction x using HomotopyCategory.rec with
    | mk x₀ =>
      induction z using HomotopyCategory.rec with
      | mk z₀ =>
        obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
        rw [← he]
        exact hPts e fun y ↦ by simpa [← he] using hg y
  refine isLeftAdjointable_of_jointlyConservative_left adj_f adj_f'
    (strictSquareIso (sheavesPostcompose_globalSections (X := X) f.adjunction))
    adj₁ adj'₁ hCons
    (fun y ↦ strictSquareIso (sheavesPostcompose_globalSections (X := X) y.adjunction))
    (fun y ↦ isLeftAdjointableSquare_sheafGlobalSections_point_of_filteredColimits X hΓ y)
    (fun y ↦ ?_)
  let yf : InfinityToposPoint 𝒴' := y.comp f
  have hAdj_yf := isLeftAdjointableSquare_sheafGlobalSections_point_of_filteredColimits X hΓ yf
  have hPostComp : sheavesPostcompose X y.adjunction ≫ sheavesPostcompose X f.adjunction =
      sheavesPostcompose X yf.adjunction := by
    apply (cancel_mono (sheavesOfSpace X 𝒴').ι).1
    simp only [Category.assoc, sheavesPostcompose, fullSubcategoryPostcompose_ι,
      fullSubcategoryPostcompose_ι_assoc]
    rfl
  exact isLeftAdjointable_paste_strictSquareIso_of_comp
    (sheavesPostcompose_globalSections (X := X) y.adjunction)
    (sheavesPostcompose_globalSections (X := X) f.adjunction)
    (sheavesPostcompose_globalSections (X := X) yf.adjunction)
    hPostComp rfl hAdj_yf

/-- **Unconditional presheaf-domain global-sections base change from Corollary 7.3.4.12.**
For ANY small space `X` whose `Γ : Shv(X) ⟶ 𝒮` preserves small filtered colimits, ANY small
quasicategory `E`, ANY ∞-topos `𝒴'`, and ANY geometric morphism
`f : GeometricMorphism.{u, u + 1} (printedPresheaves E) 𝒴'`, the global-sections base-change square
for `f` is unconditionally left adjointable (without `K`-sheaves). -/
theorem isLeftAdjointableSquare_sheafGlobalSections_from_presheaves_of_filteredColimits
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    (hΓ : IsSmallKappaContinuous.{u + 1, u, u} (sheafGlobalSections X spaces.{u}) Cardinal.aleph0)
    {E : SSet.{u}} [E.Quasicategory] {𝒴' : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} (printedPresheaves E) 𝒴') :
    IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections (X := X) f.adjunction)) :=
  isLeftAdjointableSquare_sheafGlobalSections_of_hasEnoughPoints_of_filteredColimits X hΓ
    (hasEnoughPoints_printedPresheaves E) f

/-- **Unconditional hypercomplete-space-domain global-sections base change from Corollary 7.3.4.12.**
For ANY small space `X` whose `Γ : Shv(X) ⟶ 𝒮` preserves small filtered colimits, ANY small
topological space `Y` whose sheaf ∞-topos `Shv(Y)` is hypercomplete (e.g., locally of finite
homotopy dimension by HTT Corollary 7.2.1.17), ANY ∞-topos `𝒴'`, and ANY geometric morphism
`f : GeometricMorphism.{u, u + 1} (sheavesOfSpace Y spaces.{u}) 𝒴'`, the global-sections
base-change square for `f` is unconditionally left adjointable (without `K`-sheaves). -/
theorem isLeftAdjointableSquare_sheafGlobalSections_from_hypercompleteSpace_of_filteredColimits
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    (hΓ : IsSmallKappaContinuous.{u + 1, u, u} (sheafGlobalSections X spaces.{u}) Cardinal.aleph0)
    (Y : Type (u + 1)) [TopologicalSpace Y] [Small.{u} Y]
    (hHyp : hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) = ⊤)
    {𝒴' : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) 𝒴') :
    IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections (X := X) f.adjunction)) :=
  isLeftAdjointableSquare_sheafGlobalSections_of_hasEnoughPoints_of_filteredColimits X hΓ
    (hasEnoughPoints_sheavesOfSpace_iff.2 hHyp) f

end PointAndEnoughPointsBaseChange

/-! ### Section 4: Formal Deduction of Corollary 7.3.4.11 from Corollary 7.3.4.12 via Remark 7.3.1.5 -/

section TerminalBaseConverse

/-- **Terminal-base specialization of the converse of HTT Remark 7.3.1.5 (Martini–Wolf,
arXiv:2311.08051v3, Theorem A / Theorem 3.1.8 over `ℬ = 𝒮`).**
Over the terminal ∞-topos `𝒮 = spaces.{u}`, a geometric morphism `p : 𝒳 ⟶ 𝒮` is proper
(`IsProperGeometricMorphism p`) whenever its pushforward `p.pushforward` preserves `u`-small
filtered colimits (`IsKappaContinuousOfSize p.pushforward Cardinal.aleph0.{u}`).

As noted by `@Yonoha` in Hub `#3903#issuecomment-8028920734`, this terminal-base specialization
avoids internal filtered `ℬ`-stacks and is the exact input needed to formally deduce HTT Corollary
7.3.4.11 from HTT Corollary 7.3.4.12 in the second sentence of HTT Remark 7.3.4.13. Over
non-terminal bases `ℬ`, the analogous ordinary statement fails unconditionally (see
`sierpinskiOpenInclusion_preservesFilteredColimits_not_isProper`). -/
@[expose] def TerminalBaseProperConverse : Prop :=
  ∀ {𝒳 : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} 𝒳 spaces.{u}),
    IsKappaContinuousOfSize p.pushforward Cardinal.aleph0.{u} →
    IsProperGeometricMorphism p

/-- Equivalence between `IsKappaContinuousOfSize` (the continuity predicate of HTT Remark 7.3.1.5)
and `IsSmallKappaContinuous` (the continuity predicate of HTT Corollary 7.3.4.12) for the global
sections geometric morphism `Γ : Shv(X) ⟶ 𝒮`. -/
theorem isKappaContinuousOfSize_sheafGlobalSections_iff_isSmallKappaContinuous
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    IsKappaContinuousOfSize
        (sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u}).pushforward
        Cardinal.aleph0.{u} ↔
      IsSmallKappaContinuous.{u + 1, u, u} (sheafGlobalSections X spaces.{u}) Cardinal.aleph0 := by
  have hShvTop := isInfinityTopos_sheavesOfSpace X
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory := hShvTop.quasicategory
  constructor
  · intro h
    refine ⟨⟨inferInstance, Cardinal.isRegular_aleph0, fun {K} _ hK d ↦ hShvTop.admitsSmallColimits d⟩,
      spaces.quasicategory, fun {K} _ hK c hc ↦ h.preserves_colimit hK c hc⟩
  · intro h
    refine ⟨inferInstance, spaces.quasicategory, Cardinal.isRegular_aleph0,
      fun {K} _ _ d ↦ hShvTop.admitsSmallColimits d, fun {K} _ hK c hc ↦ h.preserves_colimit hK c hc⟩

/-- **Unconditional forward direction (HTT Corollary 7.3.4.11 ⟹ Corollary 7.3.4.12 via Remark
7.3.1.5, without `K`-sheaves).** For any small topological space `X`, if
`Γ : Shv(X) ⟶ 𝒮` is proper, then `Γ` preserves small filtered colimits. -/
theorem isSmallKappaContinuous_sheafGlobalSections_of_isProperGeometricMorphism
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    (hProp : IsProperGeometricMorphism
      (sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u})) :
    IsSmallKappaContinuous.{u + 1, u, u} (sheafGlobalSections X spaces.{u}) Cardinal.aleph0 :=
  (isKappaContinuousOfSize_sheafGlobalSections_iff_isSmallKappaContinuous X).1
    (isKappaContinuousOfSize_of_isProperGeometricMorphism _ hProp)

/-- **HTT Remark 7.3.4.13 (partial — second sentence: Corollary 7.3.4.12 ⟹ Corollary 7.3.4.11 via
Remark 7.3.1.5).** Assuming `TerminalBaseProperConverse.{u}` (the terminal-base specialization of
Remark 7.3.1.5 / Martini–Wolf Theorem A), for ANY small topological space `X` whose global sections
functor `Γ : Shv(X) ⟶ 𝒮` preserves small filtered colimits (Corollary 7.3.4.12), the global
sections geometric morphism `Γ : Shv(X) ⟶ 𝒮` is proper (Corollary 7.3.4.11). -/
theorem isProperGeometricMorphism_sheafGlobalSections_of_terminalConverse
    (hConv : TerminalBaseProperConverse.{u})
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    (hΓ : IsSmallKappaContinuous.{u + 1, u, u} (sheafGlobalSections X spaces.{u}) Cardinal.aleph0) :
    IsProperGeometricMorphism
      (sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u}) :=
  hConv (sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u})
    ((isKappaContinuousOfSize_sheafGlobalSections_iff_isSmallKappaContinuous X).2 hΓ)

/-- **HTT Remark 7.3.4.13 (partial — second sentence, arbitrary geometric morphism `Shv(X) ⟶ 𝒮`).**
Under `TerminalBaseProperConverse.{u}`, if `Γ : Shv(X) ⟶ 𝒮` preserves small filtered colimits then
every geometric morphism `p : Shv(X) ⟶ 𝒮` (unique up to homotopy by HTT Proposition 6.3.4.1) is
proper. -/
theorem isProperGeometricMorphism_of_sheavesOfSpace_to_spaces_of_terminalConverse
    (hConv : TerminalBaseProperConverse.{u})
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    (hΓ : IsSmallKappaContinuous.{u + 1, u, u} (sheafGlobalSections X spaces.{u}) Cardinal.aleph0)
    (p : GeometricMorphism.{u, u + 1} (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) spaces.{u}) :
    IsProperGeometricMorphism p :=
  (isProperGeometricMorphism_iff_of_areHomotopic
    (areHomotopic_pushforward_to_spaces
      (sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u}) p)).1
    (isProperGeometricMorphism_sheafGlobalSections_of_terminalConverse hConv X hΓ)

/-- **HTT Remark 7.3.4.13 (partial — second sentence biconditional).** Under
`TerminalBaseProperConverse.{u}`, for every small topological space `X`, properness of
`Γ : Shv(X) ⟶ 𝒮` is equivalent to preservation of small filtered colimits by `Γ`. -/
theorem isProperGeometricMorphism_iff_isSmallKappaContinuous_sheafGlobalSections_of_terminalConverse
    (hConv : TerminalBaseProperConverse.{u})
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    IsProperGeometricMorphism
        (sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u}) ↔
      IsSmallKappaContinuous.{u + 1, u, u} (sheafGlobalSections X spaces.{u}) Cardinal.aleph0 :=
  ⟨isSmallKappaContinuous_sheafGlobalSections_of_isProperGeometricMorphism X,
    isProperGeometricMorphism_sheafGlobalSections_of_terminalConverse hConv X⟩

end TerminalBaseConverse

/-! ### Section 5: Sharp Negative Controls (Non-Compact Spaces and Non-Terminal Bases) -/

section NegativeControls

/-- **Unconditional non-compact obstruction.** If a small topological space `X` fails to have
filtered-colimit-preserving global sections (for instance, discrete `ℕ`), then
`Γ : Shv(X) ⟶ 𝒮` is unconditionally NOT a proper geometric morphism (by forward HTT Remark
7.3.1.5). -/
theorem not_isProperGeometricMorphism_sheafGlobalSections_of_not_isSmallKappaContinuous
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    (hNotΓ : ¬ IsSmallKappaContinuous.{u + 1, u, u} (sheafGlobalSections X spaces.{u}) Cardinal.aleph0) :
    ¬ IsProperGeometricMorphism
      (sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u}) :=
  fun hProp ↦ hNotΓ (isSmallKappaContinuous_sheafGlobalSections_of_isProperGeometricMorphism X hProp)

/-- **Unconditional non-terminal-base contrast (HTT Remark 7.3.1.5 / Hub `#3903#issuecomment-8028920734`).**
The Sierpiński open inclusion `sierpinskiOpenInclusion : Shv({1}) ⟶ Shv(Sierpiński)` preserves all
small filtered colimits (`IsKappaContinuousOfSize`), yet is NOT a proper geometric morphism. This
shows unconditionally that `TerminalBaseProperConverse` cannot be generalized to arbitrary
non-terminal target ∞-topoi `ℬ` using ordinary filtered colimits (confirming why HTT Remark
7.3.1.5 requires filtered `ℬ`-stacks over general bases `ℬ`). -/
theorem sierpinskiOpenInclusion_preservesFilteredColimits_not_isProper :
    IsKappaContinuousOfSize (sierpinskiOpenInclusion.{u}).pushforward Cardinal.aleph0.{u} ∧
      ¬ IsProperGeometricMorphism (sierpinskiOpenInclusion.{u}) :=
  ⟨isKappaContinuousOfSize_sierpinskiOpenInclusion.{u},
    not_isProperGeometricMorphism_sierpinskiOpenInclusion.{u}⟩

end NegativeControls

end

end HigherToposTheory.CompactSectionsToProperPushforward

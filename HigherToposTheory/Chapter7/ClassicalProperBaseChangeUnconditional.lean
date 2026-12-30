module

public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter5.IndObjects
public import HigherToposTheory.Chapter5.KappaClosed
public import HigherToposTheory.Chapter6.SheafUniversalProperty
public import HigherToposTheory.Chapter7.ClassicalProperBaseChangeBridge
public import HigherToposTheory.Chapter7.CoefficientSheafIntersection
public import HigherToposTheory.Chapter7.CoherentProperGlobalSections
public import HigherToposTheory.Chapter7.ProperBaseChangeGeneral

import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter5.CompactlyGeneratedLocalization
import HigherToposTheory.Chapter5.IdempotentCompletionKappaColimits
import HigherToposTheory.Chapter5.IndObjectCharacterizations
import HigherToposTheory.Chapter5.LeftExactLimits
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter7.AdjunctionFullSubcategories
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import all HigherToposTheory.Chapter7.LeftAdjointableReflections
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# Unconditional Arbitrary-Base Classical Proper Base Change and Compact-Coefficient Extension (HTT Remark 7.3.1.19)

This module advances the formalization of
[HTT Remark 7.3.1.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=774)
(Lurie, *Higher Topos Theory*, April 9, 2017 IAS edition, printed pp. 756–757, PDF pp. 774–775)
in two directions newly unblocked by unconditional nonabelian proper base change
(`HigherToposTheory.Chapter7.ProperBaseChangeGeneral`, HTT Corollary 7.3.1.18):

1. **Unconditional arbitrary-base classical proper base change (Section 1)**:
   Discharges the conditional `hAdj` premise of `ClassicalProperBaseChangeBridge`
   (`topological_truncatedObjects_baseChange`, `topological_eilenbergMacLane_baseChange`,
   `topological_cohomology_baseChange_equiv`, and `homotopySheaf_inverseImage_baseChange`) for
   **arbitrary** continuous base maps `q : C(Y', Y)` (requiring only `T35Space X` — in particular
   any locally compact Hausdorff `X` — and `IsProperMap p` / `IsUniversallyClosed p`, with no
   closed-embedding assumption on `q`), in both `u`-small `Type (u + 1)` and `Type u`
   `uliftContinuousMap` / `TopCat.IsPullback` / `PullbackSpace` forms.
2. **Compact-coefficient `Shv(-; C)` proper base change (Sections 2–5)**:
   Formalizes the compactly generated coefficient extension of HTT Remark 7.3.1.19:
   - **Left-exact currying isomorphism** (`sheafLeftExactCurryingIso`): for quasicategories `D, E`
     admitting finite limits and a space `T` over which `E` admits covering-sieve limits,
     `functorSwapIso` restricts to a canonical simplicial isomorphism
     `Shv(T; Fun^lex(D, E)) ≅ Fun^lex(D, Shv(T; E))` identifying `sheafDirectImage p` strictly with
     postcomposition by `sheafDirectImage p E` (`sheafDirectImage_sheafLeftExactCurryingIso`).
   - **Pointwise left adjointability on `Fun^lex(D, -)`**
     (`evalAtVertex_pushPullTransform_leftExactPostcompose`,
     `isLeftAdjointableSquare_leftExactPostcompose`): given a left-adjointable square of left-exact
     functors whose horizontal right adjoints admit left-exact left adjoints, the pointwise
     adjunctions restrict to `Fun^lex(D, -)` (`isQuasicategoryLeftAdjoint_leftExactPostcompose`),
     the Beck–Chevalley exchange mate evaluates at each vertex `d : D _⦋0⦌` to the base
     Beck–Chevalley mate, and left adjointability is therefore detected objectwise on `D`.
   - **Equivalence invariance and compactly generated presentation**
     (`isLeftAdjointableSquare_sheafDirectImage_of_categoricalEquivalence`,
     `indObjects_aleph0_eq_leftExactFunctors`,
     `exists_leftExactFunctors_equivalence_of_isCompactlyGenerated`): using HTT Corollary 5.3.5.4
     (`isIndObject_iff_preservesKappaSmallLimits`) and `IdempotentCompletionKappaColimits`, every
     compactly generated `∞`-category `C : SSet.{u + 1}` (`IsCompactlyGeneratedQuasicategory C`)
     is categorically equivalent to `Fun^lex(U₀(Aᵒᵖ), spaces.{u})` for a small finitely cocomplete
     quasicategory `A : SSet.{u}`.
   - **Unconditional proper base change for `Shv(-; C)`**
     (`isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_t35Space_small`,
     `isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_isPullback`,
     `isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_isUniversallyClosed`,
     `isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_pullbackSpace`,
     `compactlyGenerated_fullSubcategory_baseChange_of_t35Space_small`): for every compactly generated `∞`-category
     `C` and every pullback square of spaces with `T35Space X` (or locally compact Hausdorff `X`),
     `IsProperMap p`, and arbitrary continuous `q : Y' → Y`, the direct-image square on `Shv(-; C)`
     is unconditionally left adjointable, and left adjointability descends to any preserved family
     of full subcategories of `hShv(-; C)`.

## Attribution & Mathematical References

The compact-coefficient `Shv(-; C)` architecture in Sections 2–5 (currying
`Shv(T; Fun^lex(Aᵒᵖ, S)) ≅ Fun^lex(Aᵒᵖ, Shv(T; S))`, identifying `f_*` and `f^*` as restricted
postcomposition functors on `Fun^lex(Aᵒᵖ, -)`, proving that the Beck–Chevalley mate evaluates
pointwise at each `a : A` to the spaces-valued mate, and applying Corollary 7.3.1.18 via the
presentation `C ≃ Fun^lex(Aᵒᵖ, S)` for compactly generated `C`) follows the design contributed by
**Yonoha** in
[Hub #3917 comment 8019760171](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3917#issuecomment-8019760171).
Mathematical reference cited there: P. J. Haine, *Nonabelian basechange* (May 2025),
[Obs. 2.10, Prop. 3.1 / Cor. 3.2, and Ex. 3.18](https://peterjhaine.github.io/files/basechange.pdf#page=14).

## Comparison with the Printed Statement

Printed HTT Remark 7.3.1.19 also sketches equipping the category `A` of unbounded chain complexes
of abelian groups with a combinatorial model structure whose weak equivalences are
quasi-isomorphisms, forming `C = N(A°)`, and embedding the bounded-below derived category
`D^+(Z)` as a full subcategory of `hShv(Z; C)`. Because the combinatorial model category `A` of
unbounded chain complexes of abelian groups and the full embedding `D^+(Z) ⊆ hShv(Z; C)` are not
yet mounted on `main`, row `7.3.1.19` in `docs/ledger.csv` remains `planned` with an explicit note
recording both the newly discharged unconditional arbitrary-base / compact-coefficient results and
those remaining chain-complex / `D^+(Z)` components.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
  TopologicalSpace Topology
open HigherToposTheory.ClassicalProperBaseChangeBridge
open HigherToposTheory.CoefficientSheafIntersection
open HigherToposTheory.PresheafAmbient (leftExactFunctors mem_leftExactFunctors_iff)
open HigherToposTheory.ProperBaseChangeGeneral
open HigherToposTheory.TopologicalProperMaps
open LeanFormalizations.Quasicategories (IsFinal arrowVertexOfEdge
  exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.ClassicalProperBaseChangeUnconditional

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Unconditional Arbitrary-Base Classical Proper Base Change -/

section ArbitraryBaseSpaces

section SmallForms

variable {X' X Y' Y : Type (u + 1)}
  [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
  [Small.{u} X'] [Small.{u} X] [Small.{u} Y'] [Small.{u} Y]
  [T35Space X]

/-- **Unconditional arbitrary-base truncated-sheaf proper base change (`u`-small `T35Space` form).**
Discharges `ClassicalProperBaseChangeBridge.topological_truncatedObjects_baseChange` unconditionally
for any proper map `p : C(X, Y)` out of a Tychonoff space `X` (in particular any locally compact
Hausdorff space) and any continuous base map `q : C(Y', Y)`. -/
theorem unconditional_truncatedObjects_baseChange_small
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hComm : ∀ x', p (q' x') = q (p' x'))
    (hEmb : Topology.IsEmbedding (fun x' : X' ↦ (q' x', p' x')))
    (hSurj : ∀ (x : X) (y' : Y'), p x = q y' → ∃ x' : X', q' x' = x ∧ p' x' = y')
    (k : ℤ) :
    let PX' := truncatedObjectProperty k (sheavesOfSpace X' spaces.{u} : SSet.{u + 1})
    let PX := truncatedObjectProperty k (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
    let PY' := truncatedObjectProperty k (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1})
    let PY := truncatedObjectProperty k (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})
    let η := strictSquareIso (sheafDirectImage_square spaces.{u} hComm)
    IsLeftAdjointable
      (NatIso.ofComponents
        (fun x : PX'.FullSubcategory ↦ ObjectProperty.isoMk PY (η.app x.obj))
        (fun f ↦ by
          ext
          exact η.hom.naturality f.hom) :
        PX.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage q' spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism q') k x.property) ⋙
          PY.lift (PX.ι ⋙ mapHomotopyCategory (sheafDirectImage p spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism p) k x.property) ≅
        PY'.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage p' spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism p') k x.property) ⋙
          PY.lift (PY'.ι ⋙ mapHomotopyCategory (sheafDirectImage q spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism q) k x.property)) :=
  topological_truncatedObjects_baseChange hComm
    (isLeftAdjointableSquare_sheafDirectImage_of_t35Space_small hp hComm hEmb hSurj) k

/-- **Unconditional arbitrary-base Eilenberg–MacLane proper base change (`u`-small `T35Space` form).**
Discharges `ClassicalProperBaseChangeBridge.topological_eilenbergMacLane_baseChange` unconditionally
for arbitrary continuous `q : C(Y', Y)`. -/
theorem unconditional_eilenbergMacLane_baseChange_small
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hComm : ∀ x', p (q' x') = q (p' x'))
    (hEmb : Topology.IsEmbedding (fun x' : X' ↦ (q' x', p' x')))
    (hSurj : ∀ (x : X) (y' : Y'), p x = q y' → ∃ x' : X', q' x' = x ∧ p' x' = y')
    (adjQ : mapHomotopyCategory (sheafPullback q) ⊣
      mapHomotopyCategory (sheafDirectImage q spaces.{u}))
    (adjQ' : mapHomotopyCategory (sheafPullback q') ⊣
      mapHomotopyCategory (sheafDirectImage q' spaces.{u}))
    {n : ℕ} {t K : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {e : Edge t K}
    (he : IsEilenbergMacLaneObject n (arrowVertexOfEdge e)) :
    let hAdj := isLeftAdjointableSquare_sheafDirectImage_of_t35Space_small hp hComm hEmb hSurj
    IsEilenbergMacLaneObject n (arrowVertexOfEdge (e.map (sheafPullback q'))) ∧
      IsTruncatedObject (n : ℤ)
        ((sheafPullback q).app (op ⦋0⦌) ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) K)) ∧
      IsTruncatedObject (n : ℤ)
        ((sheafDirectImage p' spaces.{u}).app (op ⦋0⦌) ((sheafPullback q').app (op ⦋0⦌) K)) ∧
      IsFinal (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1})
        ((sheafPullback q).app (op ⦋0⦌) ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) t)) ∧
      IsFinal (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1})
        ((sheafDirectImage p' spaces.{u}).app (op ⦋0⦌) ((sheafPullback q').app (op ⦋0⦌) t)) ∧
      homMk ((e.map (sheafDirectImage p spaces.{u})).map (sheafPullback q)) ≫
          (pushPullObjIso adjQ adjQ' hAdj K).hom =
        (pushPullObjIso adjQ adjQ' hAdj t).hom ≫
          homMk ((e.map (sheafPullback q')).map (sheafDirectImage p' spaces.{u})) :=
  topological_eilenbergMacLane_baseChange hComm
    (isLeftAdjointableSquare_sheafDirectImage_of_t35Space_small hp hComm hEmb hSurj)
    adjQ adjQ' he

/-- **Unconditional arbitrary-base sheaf-cohomology base-change bijection (`u`-small `T35Space` form).**
Discharges `ClassicalProperBaseChangeBridge.topological_cohomology_baseChange_equiv` unconditionally
for arbitrary continuous `q : C(Y', Y)`. -/
def unconditional_cohomology_baseChange_equiv_small
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hComm : ∀ x', p (q' x') = q (p' x'))
    (hEmb : Topology.IsEmbedding (fun x' : X' ↦ (q' x', p' x')))
    (hSurj : ∀ (x : X) (y' : Y'), p x = q y' → ∃ x' : X', q' x' = x ∧ p' x' = y')
    (adjQ : mapHomotopyCategory (sheafPullback q) ⊣
      mapHomotopyCategory (sheafDirectImage q spaces.{u}))
    (adjQ' : mapHomotopyCategory (sheafPullback q') ⊣
      mapHomotopyCategory (sheafDirectImage q' spaces.{u}))
    (adjP' : mapHomotopyCategory (sheafPullback p') ⊣
      mapHomotopyCategory (sheafDirectImage p' spaces.{u}))
    {tY' : (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htY' : IsFinal (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1}) tY')
    {tX' : (sheavesOfSpace X' spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htX' : IsFinal (sheavesOfSpace X' spaces.{u} : SSet.{u + 1}) tX')
    (K : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    (HomotopyCategory.mk tY' ⟶
        HomotopyCategory.mk
          ((sheafPullback q).app (op ⦋0⦌) ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) K))) ≃
      (HomotopyCategory.mk tX' ⟶
        HomotopyCategory.mk ((sheafPullback q').app (op ⦋0⦌) K)) :=
  topological_cohomology_baseChange_equiv hComm
    (isLeftAdjointableSquare_sheafDirectImage_of_t35Space_small hp hComm hEmb hSurj)
    adjQ adjQ' adjP' htY' htX' K

/-- **Unconditional arbitrary-base homotopy-sheaf compatibility (`u`-small `T35Space` form).** -/
theorem unconditional_homotopySheaf_inverseImage_baseChange_small
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hComm : ∀ x', p (q' x') = q (p' x'))
    (hEmb : Topology.IsEmbedding (fun x' : X' ↦ (q' x', p' x')))
    (hSurj : ∀ (x : X) (y' : Y'), p x = q y' → ∃ x' : X', q' x' = x ∧ p' x' = y')
    (adjQ : mapHomotopyCategory (sheafPullback q) ⊣
      mapHomotopyCategory (sheafDirectImage q spaces.{u}))
    (adjQ' : mapHomotopyCategory (sheafPullback q') ⊣
      mapHomotopyCategory (sheafDirectImage q' spaces.{u}))
    {t K : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (e : Edge t K) (m : ℕ)
    {k : (∂Δ[m + 1] : SSet.{u + 1}) _⦋0⦌}
    {s : (simplicialOvercategory
      (SSet.const ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) t) :
        (Δ[0] : SSet.{u + 1}) ⟶ (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}))) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) t))) s}
    (hb : IsRelativeSphereHomotopyGroup (e.map (sheafDirectImage p spaces.{u})) m k b) :
    let hAdj := isLeftAdjointableSquare_sheafDirectImage_of_t35Space_small hp hComm hEmb hSurj
    IsRelativeSphereHomotopyGroup
        ((e.map (sheafDirectImage p spaces.{u})).map (sheafPullback q)) m k
        ((b.map (pointSliceMap (sheafPullback q)
          ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) t))).ofEq
          (pointSliceMap_id (sheafPullback q)
            ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) t)) rfl) ∧
      homMk ((e.map (sheafDirectImage p spaces.{u})).map (sheafPullback q)) ≫
          (pushPullObjIso adjQ adjQ' hAdj K).hom =
        (pushPullObjIso adjQ adjQ' hAdj t).hom ≫
          homMk ((e.map (sheafPullback q')).map (sheafDirectImage p' spaces.{u})) :=
  homotopySheaf_inverseImage_baseChange (sheafGeometricMorphism p) (sheafGeometricMorphism q)
    (sheafGeometricMorphism p') (sheafGeometricMorphism q')
    (isLeftAdjointableSquare_sheafDirectImage_of_t35Space_small hp hComm hEmb hSurj)
    adjQ adjQ' e m hb

end SmallForms

section TypeUForms

variable {X' X Y' Y : Type u}
  [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
  [T2Space X] [LocallyCompactSpace X]

/-- **Unconditional arbitrary-base truncated-sheaf proper base change (`Type u`, `TopCat.IsPullback`).** -/
theorem unconditional_truncatedObjects_baseChange
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    (k : ℤ) :
    let pu := uliftContinuousMap.{u, u + 1} p
    let qu := uliftContinuousMap.{u, u + 1} q
    let p'u := uliftContinuousMap.{u, u + 1} p'
    let q'u := uliftContinuousMap.{u, u + 1} q'
    let hComm : ∀ w : ULift.{u + 1} X', pu (q'u w) = qu (p'u w) :=
      fun w ↦ congrArg ULift.up ((isPullback_topCat_data hPB).1 w.down)
    let PX' := truncatedObjectProperty k (sheavesOfSpace (ULift.{u + 1} X') spaces.{u} : SSet.{u + 1})
    let PX := truncatedObjectProperty k (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
    let PY' := truncatedObjectProperty k (sheavesOfSpace (ULift.{u + 1} Y') spaces.{u} : SSet.{u + 1})
    let PY := truncatedObjectProperty k (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1})
    let η := strictSquareIso (sheafDirectImage_square spaces.{u} hComm)
    IsLeftAdjointable
      (NatIso.ofComponents
        (fun x : PX'.FullSubcategory ↦ ObjectProperty.isoMk PY (η.app x.obj))
        (fun f ↦ by
          ext
          exact η.hom.naturality f.hom) :
        PX.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage q'u spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism q'u) k x.property) ⋙
          PY.lift (PX.ι ⋙ mapHomotopyCategory (sheafDirectImage pu spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism pu) k x.property) ≅
        PY'.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage p'u spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism p'u) k x.property) ⋙
          PY.lift (PY'.ι ⋙ mapHomotopyCategory (sheafDirectImage qu spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism qu) k x.property)) :=
  topological_truncatedObjects_baseChange
    (p := uliftContinuousMap.{u, u + 1} p) (q := uliftContinuousMap.{u, u + 1} q)
    (p' := uliftContinuousMap.{u, u + 1} p') (q' := uliftContinuousMap.{u, u + 1} q')
    (fun w ↦ congrArg ULift.up ((isPullback_topCat_data hPB).1 w.down))
    (isLeftAdjointableSquare_sheafDirectImage_of_isPullback hp hPB) k

/-- **Unconditional arbitrary-base Eilenberg–MacLane proper base change (`Type u`, `TopCat.IsPullback`).** -/
theorem unconditional_eilenbergMacLane_baseChange
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    (adjQ : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} q)) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} q) spaces.{u}))
    (adjQ' : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} q')) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} q') spaces.{u}))
    {n : ℕ}
    {t K : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {e : Edge t K} (he : IsEilenbergMacLaneObject n (arrowVertexOfEdge e)) :
    let pu := uliftContinuousMap.{u, u + 1} p
    let qu := uliftContinuousMap.{u, u + 1} q
    let p'u := uliftContinuousMap.{u, u + 1} p'
    let q'u := uliftContinuousMap.{u, u + 1} q'
    let hAdj := isLeftAdjointableSquare_sheafDirectImage_of_isPullback hp hPB
    IsEilenbergMacLaneObject n (arrowVertexOfEdge (e.map (sheafPullback q'u))) ∧
      IsTruncatedObject (n : ℤ)
        ((sheafPullback qu).app (op ⦋0⦌) ((sheafDirectImage pu spaces.{u}).app (op ⦋0⦌) K)) ∧
      IsTruncatedObject (n : ℤ)
        ((sheafDirectImage p'u spaces.{u}).app (op ⦋0⦌) ((sheafPullback q'u).app (op ⦋0⦌) K)) ∧
      IsFinal (sheavesOfSpace (ULift.{u + 1} Y') spaces.{u} : SSet.{u + 1})
        ((sheafPullback qu).app (op ⦋0⦌) ((sheafDirectImage pu spaces.{u}).app (op ⦋0⦌) t)) ∧
      IsFinal (sheavesOfSpace (ULift.{u + 1} Y') spaces.{u} : SSet.{u + 1})
        ((sheafDirectImage p'u spaces.{u}).app (op ⦋0⦌) ((sheafPullback q'u).app (op ⦋0⦌) t)) ∧
      homMk ((e.map (sheafDirectImage pu spaces.{u})).map (sheafPullback qu)) ≫
          (pushPullObjIso adjQ adjQ' hAdj K).hom =
        (pushPullObjIso adjQ adjQ' hAdj t).hom ≫
          homMk ((e.map (sheafPullback q'u)).map (sheafDirectImage p'u spaces.{u})) :=
  topological_eilenbergMacLane_baseChange
    (p := uliftContinuousMap.{u, u + 1} p) (q := uliftContinuousMap.{u, u + 1} q)
    (p' := uliftContinuousMap.{u, u + 1} p') (q' := uliftContinuousMap.{u, u + 1} q')
    (fun w ↦ congrArg ULift.up ((isPullback_topCat_data hPB).1 w.down))
    (isLeftAdjointableSquare_sheafDirectImage_of_isPullback hp hPB) adjQ adjQ' he

/-- **Unconditional arbitrary-base sheaf-cohomology base-change bijection (`Type u`, `TopCat.IsPullback`).** -/
def unconditional_cohomology_baseChange_equiv
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    (adjQ : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} q)) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} q) spaces.{u}))
    (adjQ' : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} q')) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} q') spaces.{u}))
    (adjP' : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} p')) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} p') spaces.{u}))
    {tY' : (sheavesOfSpace (ULift.{u + 1} Y') spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htY' : IsFinal (sheavesOfSpace (ULift.{u + 1} Y') spaces.{u} : SSet.{u + 1}) tY')
    {tX' : (sheavesOfSpace (ULift.{u + 1} X') spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htX' : IsFinal (sheavesOfSpace (ULift.{u + 1} X') spaces.{u} : SSet.{u + 1}) tX')
    (K : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    (HomotopyCategory.mk tY' ⟶
        HomotopyCategory.mk
          ((sheafPullback (uliftContinuousMap.{u, u + 1} q)).app (op ⦋0⦌)
            ((sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}).app (op ⦋0⦌) K))) ≃
      (HomotopyCategory.mk tX' ⟶
        HomotopyCategory.mk
          ((sheafPullback (uliftContinuousMap.{u, u + 1} q')).app (op ⦋0⦌) K)) :=
  topological_cohomology_baseChange_equiv
    (p := uliftContinuousMap.{u, u + 1} p) (q := uliftContinuousMap.{u, u + 1} q)
    (p' := uliftContinuousMap.{u, u + 1} p') (q' := uliftContinuousMap.{u, u + 1} q')
    (fun w ↦ congrArg ULift.up ((isPullback_topCat_data hPB).1 w.down))
    (isLeftAdjointableSquare_sheafDirectImage_of_isPullback hp hPB)
    adjQ adjQ' adjP' htY' htX' K

/-- **Unconditional arbitrary-base Eilenberg–MacLane proper base change on `PullbackSpace p q`.** -/
theorem unconditional_pullbackSpace_eilenbergMacLane_baseChange
    (p : C(X, Y)) (q : C(Y', Y)) (hp : IsProperMap p)
    (adjQ : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} q)) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} q) spaces.{u}))
    (adjQ' : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} (pullbackSnd p q))) ⊣
      mapHomotopyCategory
        (sheafDirectImage (uliftContinuousMap.{u, u + 1} (pullbackSnd p q)) spaces.{u}))
    {n : ℕ}
    {t K : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {e : Edge t K} (he : IsEilenbergMacLaneObject n (arrowVertexOfEdge e)) :
    let pu := uliftContinuousMap.{u, u + 1} p
    let qu := uliftContinuousMap.{u, u + 1} q
    let p'u := uliftContinuousMap.{u, u + 1} (pullbackFst p q)
    let q'u := uliftContinuousMap.{u, u + 1} (pullbackSnd p q)
    let hPB := (isPullback_pullbackSpace p q).flip
    let hAdj := isLeftAdjointableSquare_sheafDirectImage_of_isPullback hp hPB
    IsEilenbergMacLaneObject n (arrowVertexOfEdge (e.map (sheafPullback q'u))) ∧
      IsTruncatedObject (n : ℤ)
        ((sheafPullback qu).app (op ⦋0⦌) ((sheafDirectImage pu spaces.{u}).app (op ⦋0⦌) K)) ∧
      IsTruncatedObject (n : ℤ)
        ((sheafDirectImage p'u spaces.{u}).app (op ⦋0⦌) ((sheafPullback q'u).app (op ⦋0⦌) K)) ∧
      IsFinal (sheavesOfSpace (ULift.{u + 1} Y') spaces.{u} : SSet.{u + 1})
        ((sheafPullback qu).app (op ⦋0⦌) ((sheafDirectImage pu spaces.{u}).app (op ⦋0⦌) t)) ∧
      IsFinal (sheavesOfSpace (ULift.{u + 1} Y') spaces.{u} : SSet.{u + 1})
        ((sheafDirectImage p'u spaces.{u}).app (op ⦋0⦌) ((sheafPullback q'u).app (op ⦋0⦌) t)) ∧
      homMk ((e.map (sheafDirectImage pu spaces.{u})).map (sheafPullback qu)) ≫
          (pushPullObjIso adjQ adjQ' hAdj K).hom =
        (pushPullObjIso adjQ adjQ' hAdj t).hom ≫
          homMk ((e.map (sheafPullback q'u)).map (sheafDirectImage p'u spaces.{u})) :=
  unconditional_eilenbergMacLane_baseChange hp (isPullback_pullbackSpace p q).flip adjQ adjQ' he

/-- **Unconditional arbitrary-base sheaf-cohomology bijection on `PullbackSpace p q`.** -/
def unconditional_pullbackSpace_cohomology_baseChange_equiv
    (p : C(X, Y)) (q : C(Y', Y)) (hp : IsProperMap p)
    (adjQ : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} q)) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} q) spaces.{u}))
    (adjQ' : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} (pullbackSnd p q))) ⊣
      mapHomotopyCategory
        (sheafDirectImage (uliftContinuousMap.{u, u + 1} (pullbackSnd p q)) spaces.{u}))
    (adjP' : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} (pullbackFst p q))) ⊣
      mapHomotopyCategory
        (sheafDirectImage (uliftContinuousMap.{u, u + 1} (pullbackFst p q)) spaces.{u}))
    {tY' : (sheavesOfSpace (ULift.{u + 1} Y') spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htY' : IsFinal (sheavesOfSpace (ULift.{u + 1} Y') spaces.{u} : SSet.{u + 1}) tY')
    {tX' : (sheavesOfSpace (ULift.{u + 1} (PullbackSpace p q)) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htX' : IsFinal
      (sheavesOfSpace (ULift.{u + 1} (PullbackSpace p q)) spaces.{u} : SSet.{u + 1}) tX')
    (K : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    (HomotopyCategory.mk tY' ⟶
        HomotopyCategory.mk
          ((sheafPullback (uliftContinuousMap.{u, u + 1} q)).app (op ⦋0⦌)
            ((sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}).app (op ⦋0⦌) K))) ≃
      (HomotopyCategory.mk tX' ⟶
        HomotopyCategory.mk
          ((sheafPullback (uliftContinuousMap.{u, u + 1} (pullbackSnd p q))).app (op ⦋0⦌) K)) :=
  unconditional_cohomology_baseChange_equiv hp (isPullback_pullbackSpace p q).flip
    adjQ adjQ' adjP' htY' htX' K

end TypeUForms

end ArbitraryBaseSpaces

/-! ### Section 2: Left-Exact Currying `Shv(T; Fun^lex(D, E)) ≅ Fun^lex(D, Shv(T; E))` -/

section LeftExactCurrying

/-- `leftExactFunctors D E` is a quasicategory whenever `E` is a quasicategory. -/
instance instQuasicategory_leftExactFunctors (D E : SSet.{u}) [E.Quasicategory] :
    (leftExactFunctors D E : SSet.{u}).Quasicategory :=
  let : ((ihom D).obj E).Quasicategory := functorSimplicialSet_quasicategory D E
  fullSubcategory_quasicategory _

/-- A pointwise limit of left exact functors `D ⟶ E` is left exact (when `D` admits finite limits). -/
theorem isLeftExact_of_pointwise_limitDiagram {K D E : SSet.{u}}
    [D.Quasicategory] [E.Quasicategory] (hD : AdmitsFiniteColimits D.op)
    (q : simplicialLeftCone K ⟶ (ihom D).obj E)
    (hq : ∀ d : D _⦋0⦌, IsLimitDiagram (q ≫ evalAtVertex d E))
    (hlex : ∀ k : K _⦋0⦌, IsLeftExact ((functionSpaceVertexEquiv D E).symm
      ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    IsLeftExact ((functionSpaceVertexEquiv D E).symm
      (q.app (op ⦋0⦌) (simplicialLeftConeVertex K))) := by
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams hD _).2 fun L hL c hc ↦ ?_
  exact isLimitDiagram_comp_of_pointwise c q (fun x ↦ hq (c.app (op ⦋0⦌) x)) fun k ↦
    (isLeftExact_iff_preservesFiniteLimitDiagrams hD _).1 (hlex k) L c hc

/-- The inclusion `(leftExactFunctors D E).ι` preserves all limit cones whose pointwise diagrams in
`E` admit limits; in particular it preserves covering-sieve limits over any space `T` whenever `E`
admits covering-sieve limits over `T`. -/
theorem preservesCoveringSieveLimits_leftExactFunctors_ι (T : Type u) [TopologicalSpace T]
    {D E : SSet.{u}} [D.Quasicategory] [E.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) (hLim : AdmitsCoveringSieveLimits T E) :
    PreservesCoveringSieveLimits T (leftExactFunctors D E).ι := by
  intro F V S hS hCone
  let : ((ihom D).obj E).Quasicategory := functorSimplicialSet_quasicategory D E
  let K := nerve (posetSubBelow (· ∈ S) V)ᵒᵖ
  let p : K ⟶ (leftExactFunctors D E : SSet.{u}) :=
    simplicialLeftConeDiagram.app K ≫ (posetCone (· ∈ S) V ≫ F)
  obtain ⟨c, hc, hLimC, hVal⟩ := exists_pointwiseLimitDiagram (p ≫ (leftExactFunctors D E).ι)
    fun d ↦ hLim V S hS ((p ≫ (leftExactFunctors D E).ι) ≫ evalAtVertex d E)
  have hBase (k : K _⦋0⦌) : IsLeftExact ((functionSpaceVertexEquiv D E).symm
      ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) := by
    rw [hc]
    exact (mem_fullSubcategory_obj_zero _ _).1 (p.app (op ⦋0⦌) k).property
  have hRange : Subcomplex.range c ≤ leftExactFunctors D E := by
    apply simplicialJoin_range_le_fullSubcategory
    · apply range_le_fullSubcategory_of_vertices
      intro x
      obtain rfl : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      exact isLeftExact_of_pointwise_limitDiagram hD c hVal hBase
    · exact range_le_fullSubcategory_of_vertices _ _ hBase
  let c' : simplicialLeftCone K ⟶ (leftExactFunctors D E : SSet.{u}) := Subcomplex.lift c hRange
  have hc'Base : simplicialLeftConeDiagram.app K ≫ c' = p := by
    apply (cancel_mono (leftExactFunctors D E).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, hc]
  have hc'Lim : IsLimitDiagram c' :=
    isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _) c'
      (by
        change IsLimitDiagram (c' ≫ (leftExactFunctors D E).ι)
        rwa [Subcomplex.lift_ι])
  have hc'Img : IsLimitDiagram (c' ≫ (leftExactFunctors D E).ι) := by
    rwa [Subcomplex.lift_ι]
  exact isLimitDiagram_comp_of_base_eq (leftExactFunctors D E).ι hc'Base.symm hCone hc'Lim hc'Img

/-- Parameterwise sheaf criterion for `leftExactFunctors D E`-valued presheaves. -/
theorem isSheaf_leftExactFunctors_iff {T : Type u} [TopologicalSpace T]
    {D E : SSet.{u}} [D.Quasicategory] [E.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) (hLim : AdmitsCoveringSieveLimits T E)
    (F : nerve (Opens T)ᵒᵖ ⟶ (leftExactFunctors D E : SSet.{u})) :
    IsSheaf F ↔
      ∀ d : D _⦋0⦌, IsSheaf (F ≫ (leftExactFunctors D E).ι ≫ evalAtVertex d E) :=
  isSheaf_fullSubcategory_functor_iff _
    (preservesCoveringSieveLimits_leftExactFunctors_ι T hD hLim) hLim F

/-- Postcomposition on `leftExactFunctors D -` induced by a left exact functor `f : C₁ ⟶ C₂`. -/
def leftExactPostcompose (D : SSet.{u}) {C₁ C₂ : SSet.{u}} (f : C₁ ⟶ C₂) (hf : IsLeftExact f) :
    (leftExactFunctors D C₁ : SSet.{u}) ⟶ (leftExactFunctors D C₂ : SSet.{u}) :=
  fullSubcategoryPostcompose f fun F hF ↦ by
    change IsLeftExact ((functionSpaceVertexEquiv D C₂).symm (functionSpaceVertexEquiv D C₂ (F ≫ f)))
    rw [Equiv.symm_apply_apply]
    have hF' : IsLeftExact F := by
      have := (mem_leftExactFunctors_iff D C₁ F).1 ((mem_fullSubcategory_obj_zero _ _).2 hF)
      exact this
    exact IsKappaLeftExact.comp hF' hf

@[reassoc (attr := simp)]
theorem leftExactPostcompose_ι (D : SSet.{u}) {C₁ C₂ : SSet.{u}} (f : C₁ ⟶ C₂)
    (hf : IsLeftExact f) :
    leftExactPostcompose D f hf ≫ (leftExactFunctors D C₂).ι =
      (leftExactFunctors D C₁).ι ≫ (ihom D).map f :=
  fullSubcategoryPostcompose_ι f _

theorem leftExactPostcompose_comp (D : SSet.{u}) {C₁ C₂ C₃ : SSet.{u}}
    {f : C₁ ⟶ C₂} {g : C₂ ⟶ C₃} (hf : IsLeftExact f) (hg : IsLeftExact g) :
    leftExactPostcompose D f hf ≫ leftExactPostcompose D g hg =
      leftExactPostcompose D (f ≫ g) (IsKappaLeftExact.comp hf hg) := by
  apply (cancel_mono (leftExactFunctors D C₃).ι).1
  rw [Category.assoc, leftExactPostcompose_ι, leftExactPostcompose_ι_assoc,
    leftExactPostcompose_ι, Functor.map_comp]

/-- Every sheaf direct image `p_* : Shv(T₁; E) ⟶ Shv(T₂; E)` is left exact whenever `E` admits
finite limits (since finite limits of sheaves are computed on sections). -/
theorem isLeftExact_sheafDirectImage {T₁ T₂ : Type u} [TopologicalSpace T₁] [TopologicalSpace T₂]
    (p : C(T₁, T₂)) {E : SSet.{u}} [E.Quasicategory] (hE : AdmitsFiniteColimits E.op) :
    IsLeftExact (sheafDirectImage p E) := by
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_sheavesOfSpace T₁ hE) _).2 fun K _ q hq ↦ ?_
  refine (isLimitDiagram_sheavesOfSpace_iff_of_finite hE _).2 fun V ↦ ?_
  rw [Category.assoc, sheafDirectImage_sheafEvaluation]
  exact (isLimitDiagram_sheavesOfSpace_iff_of_finite hE q).1 hq (preimageOpens p V)

/-- Forward map `Shv(T; Fun^lex(D, E)) ⟶ Fun^lex(D, Shv(T; E))` of the left-exact currying
isomorphism. -/
def sheafLeftExactCurryHom (T : Type u) [TopologicalSpace T] (D E : SSet.{u})
    [D.Quasicategory] [E.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) (hE : AdmitsFiniteColimits E.op)
    (hLim : AdmitsCoveringSieveLimits T E) :
    (sheavesOfSpace T (leftExactFunctors D E : SSet.{u}) : SSet.{u}) ⟶
      (leftExactFunctors D (sheavesOfSpace T E : SSet.{u}) : SSet.{u}) :=
  let U := nerve (Opens T)ᵒᵖ
  let hPres := preservesCoveringSieveLimits_leftExactFunctors_ι T hD hLim
  let toShv : (sheavesOfSpace T (leftExactFunctors D E : SSet.{u}) : SSet.{u}) ⟶
      (sheavesOfSpace T ((ihom D).obj E) : SSet.{u}) :=
    fullSubcategoryPostcompose (leftExactFunctors D E).ι fun F hF ↦ by
      change IsSheaf ((functionSpaceVertexEquiv U ((ihom D).obj E)).symm
        (functionSpaceVertexEquiv U ((ihom D).obj E) (F ≫ (leftExactFunctors D E).ι)))
      rw [Equiv.symm_apply_apply]
      exact (isSheaf_fullSubcategory_ι_iff _ hPres F).1
        ((mem_sheavesOfSpace_vertex F).1 ((mem_fullSubcategory_obj_zero _ _).2 hF))
  Subcomplex.lift (toShv ≫ (sheafCurryingIso T D E hLim).hom) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    let y := (toShv ≫ (sheafCurryingIso T D E hLim).hom).app (op ⦋0⦌) x
    let G : D ⟶ (sheavesOfSpace T E : SSet.{u}) := (functionSpaceVertexEquiv D _).symm y
    have hy : y = functionSpaceVertexEquiv D _ G := (Equiv.apply_symm_apply _ y).symm
    change IsLeftExact G
    refine (isLeftExact_iff_preservesFiniteLimitDiagrams hD G).2 fun K _ c hc ↦ ?_
    refine (isLimitDiagram_sheavesOfSpace_iff_of_finite hE (c ≫ G)).2 fun V ↦ ?_
    have hComp : G ≫ sheafEvaluation E V =
        (functionSpaceVertexEquiv D E).symm
          (((sheafEvaluation (leftExactFunctors D E : SSet.{u}) V).app (op ⦋0⦌) x).val) := by
      apply (functionSpaceVertexEquiv D E).injective
      rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_post, ← hy]
      change ((toShv ≫ (sheafCurryingIso T D E hLim).hom) ≫
          (ihom D).map (sheafEvaluation E V)).app (op ⦋0⦌) x = _
      rw [Category.assoc, sheafCurryingIso_hom_ihom_map_sheafEvaluation]
      dsimp only [toShv, sheafEvaluation]
      rw [fullSubcategoryPostcompose_ι_assoc, ihom_map_comp_evalAtVertex]
      rfl
    have hLexV : IsLeftExact (G ≫ sheafEvaluation E V) := by
      rw [hComp]
      exact (mem_fullSubcategory_obj_zero _ _).1
        ((sheafEvaluation (leftExactFunctors D E : SSet.{u}) V).app (op ⦋0⦌) x).property
    rw [Category.assoc]
    exact (isLeftExact_iff_preservesFiniteLimitDiagrams hD _).1 hLexV K c hc)

@[reassoc (attr := simp)]
theorem sheafLeftExactCurryHom_ι (T : Type u) [TopologicalSpace T] (D E : SSet.{u})
    [D.Quasicategory] [E.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) (hE : AdmitsFiniteColimits E.op)
    (hLim : AdmitsCoveringSieveLimits T E) :
    sheafLeftExactCurryHom T D E hD hE hLim ≫
        (leftExactFunctors D (sheavesOfSpace T E : SSet.{u})).ι ≫
        (ihom D).map (sheavesOfSpace T E).ι =
      (sheavesOfSpace T (leftExactFunctors D E : SSet.{u})).ι ≫
        (ihom (nerve (Opens T)ᵒᵖ)).map (leftExactFunctors D E).ι ≫
        (functorSwapIso (nerve (Opens T)ᵒᵖ) D E).hom := by
  dsimp only [sheafLeftExactCurryHom]
  rw [Subcomplex.lift_ι_assoc, Category.assoc, sheafCurryingIso_hom_comp_ihom_map_ι,
    fullSubcategoryPostcompose_ι_assoc]

/-- Inverse map `Fun^lex(D, Shv(T; E)) ⟶ Shv(T; Fun^lex(D, E))` of the left-exact currying
isomorphism. -/
def sheafLeftExactUncurryHom (T : Type u) [TopologicalSpace T] (D E : SSet.{u})
    [D.Quasicategory] [E.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) (hE : AdmitsFiniteColimits E.op)
    (hLim : AdmitsCoveringSieveLimits T E) :
    (leftExactFunctors D (sheavesOfSpace T E : SSet.{u}) : SSet.{u}) ⟶
      (sheavesOfSpace T (leftExactFunctors D E : SSet.{u}) : SSet.{u}) :=
  let U := nerve (Opens T)ᵒᵖ
  let ASub := leftExactFunctors D (sheavesOfSpace T E : SSet.{u})
  let A : SSet.{u} := (ASub : SSet.{u})
  let m : A ⟶ (ihom U).obj ((ihom D).obj E) :=
    ASub.ι ≫ (ihom D).map (sheavesOfSpace T E).ι ≫ (functorSwapIso U D E).inv
  let mLift : A ⟶ (ihom U).obj (leftExactFunctors D E : SSet.{u}) :=
    curry (Subcomplex.lift (uncurry m) (by
      apply range_le_fullSubcategory_of_vertices
      intro p
      let u0 : U _⦋0⦌ := (CartesianMonoidalCategory.fst U A).app (op ⦋0⦌) p
      let a0 : A _⦋0⦌ := (CartesianMonoidalCategory.snd U A).app (op ⦋0⦌) p
      have hp : SSet.yonedaEquiv.symm p =
          SSet.yonedaEquiv.symm a0 ≫ CartesianMonoidalCategory.lift (SSet.const u0) (𝟙 A) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hVal : (uncurry m).app (op ⦋0⦌) p =
          (m ≫ evalAtVertex u0 ((ihom D).obj E)).app (op ⦋0⦌) a0 := by
        have hComp := congrArg SSet.yonedaEquiv
          (show SSet.yonedaEquiv.symm p ≫ uncurry m =
              SSet.yonedaEquiv.symm a0 ≫ (m ≫ evalAtVertex u0 ((ihom D).obj E)) by
            rw [hp, Category.assoc, ← comp_evalAtVertex])
        rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hComp
      rw [hVal]
      obtain ⟨V, hV⟩ := nerveVertex_surjective u0
      rw [← hV]
      have hmEval : m ≫ evalAtVertex (posetOpVertex V.unop) ((ihom D).obj E) =
          ASub.ι ≫ (ihom D).map (sheafEvaluation E V.unop) := by
        dsimp only [m, sheafEvaluation]
        rw [Category.assoc, Category.assoc, functorSwapIso_inv_evalAtVertex, ← Functor.map_comp]
      rw [show nerveVertex V = posetOpVertex V.unop from rfl, hmEval]
      let Ga : D ⟶ (sheavesOfSpace T E : SSet.{u}) := (functionSpaceVertexEquiv D _).symm a0.val
      have haVal : a0.val = functionSpaceVertexEquiv D _ Ga := (Equiv.apply_symm_apply _ a0.val).symm
      have hGa : IsLeftExact Ga := (mem_fullSubcategory_obj_zero _ _).1 a0.property
      have hApp : (ASub.ι ≫ (ihom D).map (sheafEvaluation E V.unop)).app (op ⦋0⦌) a0 =
          functionSpaceVertexEquiv D E (Ga ≫ sheafEvaluation E V.unop) := by
        change ((ihom D).map (sheafEvaluation E V.unop)).app (op ⦋0⦌) a0.val = _
        rw [haVal, SSet.functionSpaceVertexEquiv_post]
      rw [hApp]
      exact (mem_fullSubcategory_obj_zero _ _).1
        ((mem_leftExactFunctors_iff D E _).2
          (IsKappaLeftExact.comp hGa (isLeftExact_sheafEvaluation hE V.unop)))))
  have hmLift : mLift ≫ (ihom U).map (leftExactFunctors D E).ι = m := by
    apply uncurry_injective
    have hNat : uncurry (mLift ≫ (ihom U).map (leftExactFunctors D E).ι) =
        uncurry mLift ≫ (leftExactFunctors D E).ι := by
      rw [uncurry_natural_left]
      have hId : uncurry ((ihom U).map (leftExactFunctors D E).ι) =
          (ihom.ev U).app (leftExactFunctors D E : SSet.{u}) ≫ (leftExactFunctors D E).ι := by
        simpa only [Category.id_comp, uncurry_id_eq_ev] using
          uncurry_natural_right (𝟙 ((ihom U).obj (leftExactFunctors D E : SSet.{u})))
            (leftExactFunctors D E).ι
      rw [hId, ← Category.assoc, ← uncurry_eq]
    rw [hNat]
    dsimp only [mLift]
    rw [uncurry_curry, Subcomplex.lift_ι]
  Subcomplex.lift mLift (by
    apply range_le_fullSubcategory_of_vertices
    intro a0
    let F : U ⟶ (leftExactFunctors D E : SSet.{u}) :=
      (functionSpaceVertexEquiv U _).symm (mLift.app (op ⦋0⦌) a0)
    have hFVal : mLift.app (op ⦋0⦌) a0 = functionSpaceVertexEquiv U _ F :=
      (Equiv.apply_symm_apply _ _).symm
    change IsSheaf F
    refine (isSheaf_leftExactFunctors_iff hD hLim F).2 fun d ↦ ?_
    have hEval : functionSpaceVertexEquiv U E (F ≫ (leftExactFunctors D E).ι ≫ evalAtVertex d E) =
        ((evalAtVertex d (sheavesOfSpace T E : SSet.{u})).app (op ⦋0⦌) a0.val).val := by
      rw [← SSet.functionSpaceVertexEquiv_post, ← hFVal, Functor.map_comp]
      change ((mLift ≫ (ihom U).map (leftExactFunctors D E).ι) ≫
          (ihom U).map (evalAtVertex d E)).app (op ⦋0⦌) a0 = _
      rw [hmLift]
      dsimp only [m]
      rw [Category.assoc, Category.assoc, ← functorSwapIso_hom_evalAtVertex U D E d,
        Iso.inv_hom_id_assoc, ihom_map_comp_evalAtVertex]
      rfl
    exact (mem_sheavesOfSpace_vertex _).1
      (hEval.symm ▸ ((evalAtVertex d (sheavesOfSpace T E : SSet.{u})).app (op ⦋0⦌) a0.val).property))

@[reassoc (attr := simp)]
theorem sheafLeftExactUncurryHom_ι (T : Type u) [TopologicalSpace T] (D E : SSet.{u})
    [D.Quasicategory] [E.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) (hE : AdmitsFiniteColimits E.op)
    (hLim : AdmitsCoveringSieveLimits T E) :
    sheafLeftExactUncurryHom T D E hD hE hLim ≫
        (sheavesOfSpace T (leftExactFunctors D E : SSet.{u})).ι ≫
        (ihom (nerve (Opens T)ᵒᵖ)).map (leftExactFunctors D E).ι =
      (leftExactFunctors D (sheavesOfSpace T E : SSet.{u})).ι ≫
        (ihom D).map (sheavesOfSpace T E).ι ≫
        (functorSwapIso (nerve (Opens T)ᵒᵖ) D E).inv := by
  dsimp only [sheafLeftExactUncurryHom]
  rw [Subcomplex.lift_ι_assoc]
  apply uncurry_injective
  have hNat (f : (leftExactFunctors D (sheavesOfSpace T E : SSet.{u}) : SSet.{u}) ⟶
      (ihom (nerve (Opens T)ᵒᵖ)).obj (leftExactFunctors D E : SSet.{u})) :
      uncurry (f ≫ (ihom (nerve (Opens T)ᵒᵖ)).map (leftExactFunctors D E).ι) =
        uncurry f ≫ (leftExactFunctors D E).ι := by
    rw [uncurry_natural_left]
    have hId : uncurry ((ihom (nerve (Opens T)ᵒᵖ)).map (leftExactFunctors D E).ι) =
        (ihom.ev (nerve (Opens T)ᵒᵖ)).app (leftExactFunctors D E : SSet.{u}) ≫
          (leftExactFunctors D E).ι := by
      simpa only [Category.id_comp, uncurry_id_eq_ev] using
        uncurry_natural_right (𝟙 _) (leftExactFunctors D E).ι
    rw [hId, ← Category.assoc, ← uncurry_eq]
  rw [hNat, uncurry_curry, Subcomplex.lift_ι]

/-- **Left-exact currying isomorphism `Shv(T; Fun^lex(D, E)) ≅ Fun^lex(D, Shv(T; E))`.**
Follows `@Yonoha`'s compact-coefficient architecture on Hub `#3917`
(`#issuecomment-8019760171`). -/
def sheafLeftExactCurryingIso (T : Type u) [TopologicalSpace T] (D E : SSet.{u})
    [D.Quasicategory] [E.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) (hE : AdmitsFiniteColimits E.op)
    (hLim : AdmitsCoveringSieveLimits T E) :
    (sheavesOfSpace T (leftExactFunctors D E : SSet.{u}) : SSet.{u}) ≅
      (leftExactFunctors D (sheavesOfSpace T E : SSet.{u}) : SSet.{u}) where
  hom := sheafLeftExactCurryHom T D E hD hE hLim
  inv := sheafLeftExactUncurryHom T D E hD hE hLim
  hom_inv_id := by
    let : Mono ((sheavesOfSpace T (leftExactFunctors D E : SSet.{u})).ι ≫
        (ihom (nerve (Opens T)ᵒᵖ)).map (leftExactFunctors D E).ι) :=
      mono_sheavesOfSpace_ι_comp_ihom_map T (leftExactFunctors D E).ι
    apply (cancel_mono ((sheavesOfSpace T (leftExactFunctors D E : SSet.{u})).ι ≫
        (ihom (nerve (Opens T)ᵒᵖ)).map (leftExactFunctors D E).ι)).1
    rw [Category.assoc, sheafLeftExactUncurryHom_ι, sheafLeftExactCurryHom_ι_assoc,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    let : Mono ((ihom D).map (sheavesOfSpace T E).ι) := mono_ihom_map D (sheavesOfSpace T E).ι
    let : Mono ((leftExactFunctors D (sheavesOfSpace T E : SSet.{u})).ι ≫
        (ihom D).map (sheavesOfSpace T E).ι) := mono_comp _ _
    apply (cancel_mono ((leftExactFunctors D (sheavesOfSpace T E : SSet.{u})).ι ≫
        (ihom D).map (sheavesOfSpace T E).ι)).1
    rw [Category.assoc, sheafLeftExactCurryHom_ι, sheafLeftExactUncurryHom_ι_assoc,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- Naturality of `functorSwapIso` with respect to precomposition in the first variable. -/
private theorem pre_comp_functorSwapIso_hom {K₁ K₂ D E : SSet.{u}} (f : K₂ ⟶ K₁) :
    (pre f).app ((ihom D).obj E) ≫ (functorSwapIso K₂ D E).hom =
      (functorSwapIso K₁ D E).hom ≫ (ihom D).map ((pre f).app E) := by
  let Z := (ihom K₁).obj ((ihom D).obj E)
  have hSwapPre :
      (f ▷ (D ⊗ Z)) ≫ swapTensor K₁ D Z = swapTensor K₂ D Z ≫ (D ◁ (f ▷ Z)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [swapTensor]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [swapTensor]
  apply uncurry_injective
  apply uncurry_injective
  change uncurry (uncurry ((pre f).app ((ihom D).obj E) ≫ functorSwapHom K₂ D E)) =
    uncurry (uncurry (functorSwapHom K₁ D E ≫ (ihom D).map ((pre f).app E)))
  rw [uncurry_uncurry_comp_functorSwapHom]
  have hLHS : uncurry (uncurry ((pre f).app ((ihom D).obj E))) =
      (D ◁ (f ▷ Z)) ≫ uncurry (uncurry (𝟙 Z)) := by
    rw [uncurry_pre, uncurry_natural_left, ← uncurry_id_eq_ev]
  have hRHS1 : uncurry (functorSwapHom K₁ D E ≫ (ihom D).map ((pre f).app E)) =
      uncurry (functorSwapHom K₁ D E) ≫ (pre f).app E := by
    rw [uncurry_natural_left]
    have hId : uncurry ((ihom D).map ((pre f).app E)) =
        (ihom.ev D).app ((ihom K₁).obj E) ≫ (pre f).app E := by
      simpa only [Category.id_comp, uncurry_id_eq_ev] using
        uncurry_natural_right (𝟙 _) ((pre f).app E)
    rw [hId, ← Category.assoc, ← uncurry_eq]
  have hRHS2 : uncurry (uncurry (functorSwapHom K₁ D E) ≫ (pre f).app E) =
      (f ▷ (D ⊗ Z)) ≫ uncurry (uncurry (functorSwapHom K₁ D E)) := by
    rw [uncurry_natural_left, uncurry_pre, ← Category.assoc,
      MonoidalCategory.whisker_exchange, Category.assoc]
    congr 1
  rw [hLHS, hRHS1, hRHS2,
    show functorSwapHom K₁ D E = 𝟙 Z ≫ functorSwapHom K₁ D E from (Category.id_comp _).symm,
    uncurry_uncurry_comp_functorSwapHom, ← Category.assoc, ← Category.assoc (f ▷ (D ⊗ Z)),
    hSwapPre, Category.assoc]

/-- Under `sheafLeftExactCurryingIso`, `sheafDirectImage p (Fun^lex(D, E))` corresponds strictly to
postcomposition with `sheafDirectImage p E` on `Fun^lex(D, Shv(-; E))`. -/
@[reassoc]
theorem sheafDirectImage_sheafLeftExactCurryingIso {T₁ T₂ : Type u}
    [TopologicalSpace T₁] [TopologicalSpace T₂] (p : C(T₁, T₂)) (D E : SSet.{u})
    [D.Quasicategory] [E.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) (hE : AdmitsFiniteColimits E.op)
    (hLim₁ : AdmitsCoveringSieveLimits T₁ E) (hLim₂ : AdmitsCoveringSieveLimits T₂ E) :
    sheafDirectImage p (leftExactFunctors D E : SSet.{u}) ≫
        (sheafLeftExactCurryingIso T₂ D E hD hE hLim₂).hom =
      (sheafLeftExactCurryingIso T₁ D E hD hE hLim₁).hom ≫
        leftExactPostcompose D (sheafDirectImage p E) (isLeftExact_sheafDirectImage p hE) := by
  let : Mono ((ihom D).map (sheavesOfSpace T₂ E).ι) := mono_ihom_map D (sheavesOfSpace T₂ E).ι
  let : Mono ((leftExactFunctors D (sheavesOfSpace T₂ E : SSet.{u})).ι ≫
      (ihom D).map (sheavesOfSpace T₂ E).ι) := mono_comp _ _
  apply (cancel_mono ((leftExactFunctors D (sheavesOfSpace T₂ E : SSet.{u})).ι ≫
      (ihom D).map (sheavesOfSpace T₂ E).ι)).1
  calc (sheafDirectImage p (leftExactFunctors D E : SSet.{u}) ≫
          (sheafLeftExactCurryingIso T₂ D E hD hE hLim₂).hom) ≫
        (leftExactFunctors D (sheavesOfSpace T₂ E : SSet.{u})).ι ≫
        (ihom D).map (sheavesOfSpace T₂ E).ι
      = sheafDirectImage p (leftExactFunctors D E : SSet.{u}) ≫
          (sheavesOfSpace T₂ (leftExactFunctors D E : SSet.{u})).ι ≫
          (ihom (nerve (Opens T₂)ᵒᵖ)).map (leftExactFunctors D E).ι ≫
          (functorSwapIso (nerve (Opens T₂)ᵒᵖ) D E).hom := by
        rw [Category.assoc, sheafLeftExactCurryingIso, sheafLeftExactCurryHom_ι]
    _ = (sheavesOfSpace T₁ (leftExactFunctors D E : SSet.{u})).ι ≫
          (pre (nerveMap (preimageOpens p).monotone.functor.op)).app (leftExactFunctors D E : SSet.{u}) ≫
          (ihom (nerve (Opens T₂)ᵒᵖ)).map (leftExactFunctors D E).ι ≫
          (functorSwapIso (nerve (Opens T₂)ᵒᵖ) D E).hom := by
        rw [sheafDirectImage_ι_assoc]
    _ = (sheavesOfSpace T₁ (leftExactFunctors D E : SSet.{u})).ι ≫
          (ihom (nerve (Opens T₁)ᵒᵖ)).map (leftExactFunctors D E).ι ≫
          (pre (nerveMap (preimageOpens p).monotone.functor.op)).app ((ihom D).obj E) ≫
          (functorSwapIso (nerve (Opens T₂)ᵒᵖ) D E).hom := by
        rw [← (pre (nerveMap (preimageOpens p).monotone.functor.op)).naturality_assoc]
    _ = (sheavesOfSpace T₁ (leftExactFunctors D E : SSet.{u})).ι ≫
          (ihom (nerve (Opens T₁)ᵒᵖ)).map (leftExactFunctors D E).ι ≫
          (functorSwapIso (nerve (Opens T₁)ᵒᵖ) D E).hom ≫
          (ihom D).map ((pre (nerveMap (preimageOpens p).monotone.functor.op)).app E) := by
        rw [pre_comp_functorSwapIso_hom]
    _ = ((sheafLeftExactCurryingIso T₁ D E hD hE hLim₁).hom ≫
          (leftExactFunctors D (sheavesOfSpace T₁ E : SSet.{u})).ι ≫
          (ihom D).map (sheavesOfSpace T₁ E).ι) ≫
          (ihom D).map ((pre (nerveMap (preimageOpens p).monotone.functor.op)).app E) := by
        simp only [Category.assoc, sheafLeftExactCurryingIso, sheafLeftExactCurryHom_ι_assoc]
    _ = ((sheafLeftExactCurryingIso T₁ D E hD hE hLim₁).hom ≫
          leftExactPostcompose D (sheafDirectImage p E) (isLeftExact_sheafDirectImage p hE)) ≫
        (leftExactFunctors D (sheavesOfSpace T₂ E : SSet.{u})).ι ≫
        (ihom D).map (sheavesOfSpace T₂ E).ι := by
        simp only [Category.assoc, leftExactPostcompose_ι_assoc, ← Functor.map_comp,
          sheafDirectImage_ι]

end LeftExactCurrying

/-! ### Section 3: Pointwise Left Adjointability on `Fun^lex(D, -)` and Mate Evaluation -/

section PointwiseLeftExactMate

/-- If `f ⊣ g` is an adjunction of quasicategories whose left and right adjoints are both left
exact, then postcomposition induces a quasicategory adjunction on `leftExactFunctors D -`. -/
theorem isQuasicategoryLeftAdjoint_leftExactPostcompose (D : SSet.{u})
    {C₁ C₂ : SSet.{u}} [C₁.Quasicategory] [C₂.Quasicategory]
    {f : C₁ ⟶ C₂} {g : C₂ ⟶ C₁}
    (adj : IsQuasicategoryLeftAdjoint f g) (hf : IsLeftExact f) (hg : IsLeftExact g) :
    IsQuasicategoryLeftAdjoint (leftExactPostcompose D f hf) (leftExactPostcompose D g hg) := by
  let : ((ihom D).obj C₁).Quasicategory := functorSimplicialSet_quasicategory D C₁
  let : ((ihom D).obj C₂).Quasicategory := functorSimplicialSet_quasicategory D C₂
  exact (FilteredDiagonalBaseChange.isQuasicategoryLeftAdjoint_ihom_map adj D).fullSubcategories
    (leftExactPostcompose_ι D f hf) (leftExactPostcompose_ι D g hg)

/-- Helper: two edges with the same underlying 1-simplex and same source agree in `HomotopyCategory`
up to `eqToHom` on the target. -/
private theorem homMk_eq_homMk_comp_eqToHom {A : SSet.{u}} {x y y' : A _⦋0⦌} (e : Edge x y)
    (e' : Edge x y') (he : e.edge = e'.edge) :
    homMk e = homMk e' ≫
      eqToHom (congrArg HomotopyCategory.mk
        (e'.tgt_eq.symm.trans ((congrArg (A.δ 0) he).symm.trans e.tgt_eq))) := by
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg (A.δ 0) he).trans e'.tgt_eq)
  rw [eqToHom_refl, Category.comp_id, Edge.ext he]

/-- Helper: ordinary full faithfulness of `(leftExactFunctors D X).ι` on homotopy categories. -/
private def leftExactFullSubcategoryFF (D X : SSet.{u}) [X.Quasicategory] :
    (mapHomotopyCategory (leftExactFunctors D X).ι).FullyFaithful :=
  let : ((ihom D).obj X).Quasicategory := functorSimplicialSet_quasicategory D X
  (isFullyFaithful_fullSubcategory_ι (C := (ihom D).obj X)
    (fun x ↦ IsLeftExact ((functionSpaceVertexEquiv D X).symm (HomotopyCategory.objEquiv x)))).ordinary.some

/-- Helper: given `adj : mapHomotopyCategory f ⊣ mapHomotopyCategory g` and its induced pointwise
restricted adjunction `adjLex` on `leftExactFunctors D -`, evaluating the Beck–Chevalley mate of a
strictly commuting square on `leftExactFunctors D -` at any vertex `d : D _⦋0⦌` yields the base
Beck–Chevalley mate at `F(d)`. -/
theorem evalAtVertex_pushPullTransform_leftExactPostcompose
    (D : SSet.{u}) {A' A B' B : SSet.{u}}
    [A'.Quasicategory] [A.Quasicategory] [B'.Quasicategory] [B.Quasicategory]
    {p' : A' ⟶ B'} {q' : A' ⟶ A} {p : A ⟶ B} {q : B' ⟶ B}
    {qL : B ⟶ B'} {q'L : A ⟶ A'}
    (hp' : IsLeftExact p') (hq' : IsLeftExact q') (hp : IsLeftExact p) (hq : IsLeftExact q)
    (hqL : IsLeftExact qL) (hq'L : IsLeftExact q'L)
    (w : q' ≫ p = p' ≫ q)
    (adjQ : IsQuasicategoryLeftAdjoint qL q) (adjQ' : IsQuasicategoryLeftAdjoint q'L q') :
    let wLex : leftExactPostcompose D q' hq' ≫ leftExactPostcompose D p hp =
        leftExactPostcompose D p' hp' ≫ leftExactPostcompose D q hq := by
      rw [leftExactPostcompose_comp, leftExactPostcompose_comp]
      congr 1
    ∃ (aQ : mapHomotopyCategory qL ⊣ mapHomotopyCategory q)
      (aQ' : mapHomotopyCategory q'L ⊣ mapHomotopyCategory q')
      (aQLex : mapHomotopyCategory (leftExactPostcompose D qL hqL) ⊣
        mapHomotopyCategory (leftExactPostcompose D q hq))
      (aQ'Lex : mapHomotopyCategory (leftExactPostcompose D q'L hq'L) ⊣
        mapHomotopyCategory (leftExactPostcompose D q' hq')),
      ∀ (F : (leftExactFunctors D A : SSet.{u}) _⦋0⦌) (d : D _⦋0⦌),
        (mapHomotopyCategory ((leftExactFunctors D B').ι ≫ evalAtVertex d B')).map
            ((pushPullTransform aQLex aQ'Lex (strictSquareIso wLex).hom).app
              (HomotopyCategory.mk F)) =
          eqToHom (show
              (mapHomotopyCategory ((leftExactFunctors D B').ι ≫ evalAtVertex d B')).obj
                ((mapHomotopyCategory (leftExactPostcompose D qL hqL)).obj
                  ((mapHomotopyCategory (leftExactPostcompose D p hp)).obj (HomotopyCategory.mk F))) =
              (mapHomotopyCategory qL).obj ((mapHomotopyCategory p).obj
                (HomotopyCategory.mk ((evalAtVertex d A).app (op ⦋0⦌) F.val))) by
            simp only [mapHomotopyCategory_obj_mk]
            congr 1
            change ((leftExactPostcompose D qL hqL ≫ (leftExactFunctors D B').ι) ≫
                evalAtVertex d B').app (op ⦋0⦌) ((leftExactPostcompose D p hp).app (op ⦋0⦌) F) = _
            rw [leftExactPostcompose_ι, Category.assoc, ihom_map_comp_evalAtVertex]
            change qL.app (op ⦋0⦌)
              (((leftExactPostcompose D p hp ≫ (leftExactFunctors D B).ι) ≫
                evalAtVertex d B).app (op ⦋0⦌) F) = _
            rw [leftExactPostcompose_ι, Category.assoc, ihom_map_comp_evalAtVertex]
            rfl) ≫
          (pushPullTransform aQ aQ' (strictSquareIso w).hom).app
            (HomotopyCategory.mk ((evalAtVertex d A).app (op ⦋0⦌) F.val)) ≫
          eqToHom (show
              (mapHomotopyCategory p').obj ((mapHomotopyCategory q'L).obj
                (HomotopyCategory.mk ((evalAtVertex d A).app (op ⦋0⦌) F.val))) =
              (mapHomotopyCategory ((leftExactFunctors D B').ι ≫ evalAtVertex d B')).obj
                ((mapHomotopyCategory (leftExactPostcompose D p' hp')).obj
                  ((mapHomotopyCategory (leftExactPostcompose D q'L hq'L)).obj
                    (HomotopyCategory.mk F))) by
            simp only [mapHomotopyCategory_obj_mk]
            congr 1
            change p'.app (op ⦋0⦌) (q'L.app (op ⦋0⦌) ((evalAtVertex d A).app (op ⦋0⦌) F.val)) =
              ((leftExactPostcompose D p' hp' ≫ (leftExactFunctors D B').ι) ≫
                evalAtVertex d B').app (op ⦋0⦌)
                ((leftExactPostcompose D q'L hq'L).app (op ⦋0⦌) F)
            rw [leftExactPostcompose_ι, Category.assoc, ihom_map_comp_evalAtVertex]
            change _ = p'.app (op ⦋0⦌)
              (((leftExactPostcompose D q'L hq'L ≫ (leftExactFunctors D A').ι) ≫
                evalAtVertex d A').app (op ⦋0⦌) F)
            rw [leftExactPostcompose_ι, Category.assoc, ihom_map_comp_evalAtVertex]
            rfl) := by
  intro wLex
  let : ((ihom D).obj A').Quasicategory := functorSimplicialSet_quasicategory D A'
  let : ((ihom D).obj A).Quasicategory := functorSimplicialSet_quasicategory D A
  let : ((ihom D).obj B').Quasicategory := functorSimplicialSet_quasicategory D B'
  let : ((ihom D).obj B).Quasicategory := functorSimplicialSet_quasicategory D B
  let : (leftExactFunctors D A' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (leftExactFunctors D A : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (leftExactFunctors D B' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (leftExactFunctors D B : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨ηQ, hηQ⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation qL q).1 adjQ
  obtain ⟨ηQ', hηQ'⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation q'L q').1 adjQ'
  obtain ⟨aQ, haQ⟩ := hηQ.hasPointwiseCounit.exists_adjunction
  obtain ⟨aQ', haQ'⟩ := hηQ'.hasPointwiseCounit.exists_adjunction
  obtain ⟨aQD, haQD⟩ := ηQ.exists_adjunction_postcompose hηQ D
  obtain ⟨aQ'D, haQ'D⟩ := ηQ'.exists_adjunction_postcompose hηQ' D
  let hiA' := leftExactFullSubcategoryFF D A'
  let hiA := leftExactFullSubcategoryFF D A
  let hiB' := leftExactFullSubcategoryFF D B'
  let hiB := leftExactFullSubcategoryFF D B
  let mkComm {X Y : SSet.{u}} (f : X ⟶ Y) (hf : IsLeftExact f) :
      mapHomotopyCategory (leftExactFunctors D X).ι ⋙ mapHomotopyCategory ((ihom D).map f) ≅
        mapHomotopyCategory (leftExactPostcompose D f hf) ⋙
          mapHomotopyCategory (leftExactFunctors D Y).ι :=
    eqToIso (((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
      (congrArg mapHomotopyCategory (leftExactPostcompose_ι D f hf).symm)).trans
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)))
  let aQLex := aQD.restrictFullyFaithful hiB hiB' (mkComm qL hqL) (mkComm q hq)
  let aQ'Lex := aQ'D.restrictFullyFaithful hiA hiA' (mkComm q'L hq'L) (mkComm q' hq')
  refine ⟨aQ, aQ', aQLex, aQ'Lex, fun F d ↦ ?_⟩
  -- Compare via `aQ.homEquiv` (equivalently `pushPullTransform_app_eq_of_unit` on `aQ`)!
  -- Evaluating the mate at `d` sends `adj_homEquiv` to the base `adj_homEquiv`!
  let evB' := mapHomotopyCategory ((leftExactFunctors D B').ι ≫ evalAtVertex d B')
  let evB := mapHomotopyCategory ((leftExactFunctors D B).ι ≫ evalAtVertex d B)
  let evA' := mapHomotopyCategory ((leftExactFunctors D A').ι ≫ evalAtVertex d A')
  let evA := mapHomotopyCategory ((leftExactFunctors D A).ι ≫ evalAtVertex d A)
  -- Check the characterization on units:
  -- For any `X`, `aQLex.unit` and `aQ'Lex.unit` map under evaluation at `d` to `aQ.unit` and `aQ'.unit`!
  have hUnitMap : ∀ {C₁ C₂ : SSet.{u}} [C₁.Quasicategory] [C₂.Quasicategory]
      {f : C₁ ⟶ C₂} {g : C₂ ⟶ C₁} (hf : IsLeftExact f) (hg : IsLeftExact g)
      (η : AdjunctionUnitTransformation f g)
      (a : mapHomotopyCategory f ⊣ mapHomotopyCategory g)
      (ha : ∀ c, a.unit.app (HomotopyCategory.mk c) = homMk (η.component c))
      (aD : mapHomotopyCategory ((ihom D).map f) ⊣ mapHomotopyCategory ((ihom D).map g))
      (haD : ∀ w, aD.unit.app (HomotopyCategory.mk w) = homMk ((η.postcompose D).component w))
      (x : (leftExactFunctors D C₁ : SSet.{u}) _⦋0⦌),
      let hi₁ := leftExactFullSubcategoryFF D C₁
      let hi₂ := leftExactFullSubcategoryFF D C₂
      let aL := aD.restrictFullyFaithful hi₁ hi₂ (mkComm f hf) (mkComm g hg)
      (mapHomotopyCategory ((leftExactFunctors D C₁).ι ≫ evalAtVertex d C₁)).map
          (aL.unit.app (HomotopyCategory.mk x)) =
        a.unit.app (HomotopyCategory.mk ((evalAtVertex d C₁).app (op ⦋0⦌) x.val)) ≫
          eqToHom (by
            simp only [Functor.comp_obj, mapHomotopyCategory_obj_mk]
            congr 1
            change g.app (op ⦋0⦌) (f.app (op ⦋0⦌) ((evalAtVertex d C₁).app (op ⦋0⦌) x.val)) =
              ((leftExactPostcompose D g hg ≫ (leftExactFunctors D C₁).ι) ≫
                evalAtVertex d C₁).app (op ⦋0⦌) ((leftExactPostcompose D f hf).app (op ⦋0⦌) x)
            rw [leftExactPostcompose_ι, Category.assoc, ihom_map_comp_evalAtVertex]
            change _ = g.app (op ⦋0⦌)
              (((leftExactPostcompose D f hf ≫ (leftExactFunctors D C₂).ι) ≫
                evalAtVertex d C₂).app (op ⦋0⦌) x)
            rw [leftExactPostcompose_ι, Category.assoc, ihom_map_comp_evalAtVertex]
            rfl) := by
    intro C₁ C₂ _ _ f g hf hg η a ha aD haD x hi₁ hi₂ aL
    let : ((ihom D).obj C₁).Quasicategory := functorSimplicialSet_quasicategory D C₁
    let : ((ihom D).obj C₂).Quasicategory := functorSimplicialSet_quasicategory D C₂
    let : (leftExactFunctors D C₁ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    let : (leftExactFunctors D C₂ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    have hι := Adjunction.map_restrictFullyFaithful_unit_app aD hi₁ hi₂ (mkComm f hf) (mkComm g hg)
      (HomotopyCategory.mk x)
    simp only [mkComm, eqToIso.hom, eqToHom_app, eqToHom_map] at hι
    erw [haD x.val] at hι
    have hev := congrArg (mapHomotopyCategory (evalAtVertex d C₁)).map hι
    simp only [Functor.map_comp, eqToHom_map, eqToHom_trans] at hev
    have hFun : mapHomotopyCategory (leftExactFunctors D C₁).ι ⋙
          mapHomotopyCategory (evalAtVertex d C₁) =
        mapHomotopyCategory ((leftExactFunctors D C₁).ι ≫ evalAtVertex d C₁) :=
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm
    have hComp := Functor.congr_hom hFun (aL.unit.app (HomotopyCategory.mk x))
    dsimp only [Functor.comp_map] at hComp
    have hLHS : (mapHomotopyCategory ((leftExactFunctors D C₁).ι ≫ evalAtVertex d C₁)).map
          (aL.unit.app (HomotopyCategory.mk x)) =
        (mapHomotopyCategory (evalAtVertex d C₁)).map
          ((mapHomotopyCategory (leftExactFunctors D C₁).ι).map
            (aL.unit.app (HomotopyCategory.mk x))) := by
      simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using hComp.symm
    rw [hLHS, hev]
    change homMk (((η.postcompose D).component x.val).map (evalAtVertex d C₁)) ≫ eqToHom _ = _
    rw [homMk_eq_homMk_comp_eqToHom _ _ (η.postcompose_component x.val d), ha, Category.assoc,
      eqToHom_trans]
  -- Apply `aQ.homEquiv` characterization:
  -- Notice `mapHomotopyCategory (evalAtVertex d B)` carries the mate equation directly!
  have hUnitQ := hUnitMap hqL hq ηQ aQ haQ aQD haQD ((leftExactPostcompose D p hp).app (op ⦋0⦌) F)
  have hUnitQ' := hUnitMap hq'L hq' ηQ' aQ' haQ' aQ'D haQ'D F
  -- Define `k` to be the RHS composite without outer `eqToHom`s so we can use `pushPullTransform_app_eq_of_unit`!
  -- Actually even cleaner: apply `aQ.homEquiv.injective` directly to the desired equality!
  have hBaseEq :
      (mapHomotopyCategory (leftExactPostcompose D p hp)).map (aQ'Lex.unit.app (HomotopyCategory.mk F)) ≫
        (strictSquareIso wLex).hom.app
          ((mapHomotopyCategory (leftExactPostcompose D q'L hq'L)).obj (HomotopyCategory.mk F)) =
      aQLex.unit.app ((mapHomotopyCategory (leftExactPostcompose D p hp)).obj (HomotopyCategory.mk F)) ≫
        (mapHomotopyCategory (leftExactPostcompose D q hq)).map
          ((pushPullTransform aQLex aQ'Lex (strictSquareIso wLex).hom).app (HomotopyCategory.mk F)) := by
    simpa only [Adjunction.homEquiv_unit] using
      (adj_homEquiv_pushPullTransform aQLex aQ'Lex (strictSquareIso wLex).hom
        (HomotopyCategory.mk F)).symm
  -- Apply `evB.map` to `hBaseEq` and simplify using `hUnitQ`, `hUnitQ'`, and functoriality!
  have hEvEq := congrArg evB.map hBaseEq
  simp only [Functor.map_comp] at hEvEq
  have hInterP : mapHomotopyCategory (leftExactPostcompose D p hp) ⋙ evB =
      evA ⋙ mapHomotopyCategory p := by
    have h1 : leftExactPostcompose D p hp ≫ (leftExactFunctors D B).ι ≫ evalAtVertex d B =
        ((leftExactFunctors D A).ι ≫ evalAtVertex d A) ≫ p := by
      rw [leftExactPostcompose_ι_assoc, ihom_map_comp_evalAtVertex, Category.assoc]
    exact (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
      ((congrArg mapHomotopyCategory h1).trans (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)))
  have hInterQ : mapHomotopyCategory (leftExactPostcompose D q hq) ⋙ evB =
      evB' ⋙ mapHomotopyCategory q := by
    have h1 : leftExactPostcompose D q hq ≫ (leftExactFunctors D B).ι ≫ evalAtVertex d B =
        ((leftExactFunctors D B').ι ≫ evalAtVertex d B') ≫ q := by
      rw [leftExactPostcompose_ι_assoc, ihom_map_comp_evalAtVertex, Category.assoc]
    exact (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
      ((congrArg mapHomotopyCategory h1).trans (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)))
  have hObjSrc :
      evB'.obj ((mapHomotopyCategory (leftExactPostcompose D qL hqL)).obj
        ((mapHomotopyCategory (leftExactPostcompose D p hp)).obj (HomotopyCategory.mk F))) =
      (mapHomotopyCategory qL).obj ((mapHomotopyCategory p).obj
        (HomotopyCategory.mk ((evalAtVertex d A).app (op ⦋0⦌) F.val))) := by
    simp only [evB', mapHomotopyCategory_obj_mk]
    congr 1
    change ((leftExactPostcompose D qL hqL ≫ (leftExactFunctors D B').ι) ≫
        evalAtVertex d B').app (op ⦋0⦌) ((leftExactPostcompose D p hp).app (op ⦋0⦌) F) = _
    rw [leftExactPostcompose_ι, Category.assoc, ihom_map_comp_evalAtVertex]
    change qL.app (op ⦋0⦌) (((leftExactPostcompose D p hp ≫ (leftExactFunctors D B).ι) ≫
        evalAtVertex d B).app (op ⦋0⦌) F) = _
    rw [leftExactPostcompose_ι, Category.assoc, ihom_map_comp_evalAtVertex]
    rfl
  have hObjTgt :
      (mapHomotopyCategory p').obj ((mapHomotopyCategory q'L).obj
        (HomotopyCategory.mk ((evalAtVertex d A).app (op ⦋0⦌) F.val))) =
      evB'.obj ((mapHomotopyCategory (leftExactPostcompose D p' hp')).obj
        ((mapHomotopyCategory (leftExactPostcompose D q'L hq'L)).obj (HomotopyCategory.mk F))) := by
    simp only [evB', mapHomotopyCategory_obj_mk]
    congr 1
    change p'.app (op ⦋0⦌) (q'L.app (op ⦋0⦌) ((evalAtVertex d A).app (op ⦋0⦌) F.val)) =
      ((leftExactPostcompose D p' hp' ≫ (leftExactFunctors D B').ι) ≫
        evalAtVertex d B').app (op ⦋0⦌) ((leftExactPostcompose D q'L hq'L).app (op ⦋0⦌) F)
    rw [leftExactPostcompose_ι, Category.assoc, ihom_map_comp_evalAtVertex]
    change _ = p'.app (op ⦋0⦌)
      (((leftExactPostcompose D q'L hq'L ≫ (leftExactFunctors D A').ι) ≫
        evalAtVertex d A').app (op ⦋0⦌) F)
    rw [leftExactPostcompose_ι, Category.assoc, ihom_map_comp_evalAtVertex]
    rfl
  let k : (mapHomotopyCategory qL).obj ((mapHomotopyCategory p).obj
      (HomotopyCategory.mk ((evalAtVertex d A).app (op ⦋0⦌) F.val))) ⟶
      (mapHomotopyCategory p').obj ((mapHomotopyCategory q'L).obj
        (HomotopyCategory.mk ((evalAtVertex d A).app (op ⦋0⦌) F.val))) :=
    eqToHom hObjSrc.symm ≫
      evB'.map ((pushPullTransform aQLex aQ'Lex (strictSquareIso wLex).hom).app
        (HomotopyCategory.mk F)) ≫
      eqToHom hObjTgt.symm
  have hk : (pushPullTransform aQ aQ' (strictSquareIso w).hom).app
      (HomotopyCategory.mk ((evalAtVertex d A).app (op ⦋0⦌) F.val)) = k := by
    refine pushPullTransform_app_eq_of_unit aQ aQ' (strictSquareIso w).hom
      (HomotopyCategory.mk ((evalAtVertex d A).app (op ⦋0⦌) F.val)) k ?_
    have hPMap := Functor.congr_hom hInterP (aQ'Lex.unit.app (HomotopyCategory.mk F))
    have hQMap := Functor.congr_hom hInterQ
      ((pushPullTransform aQLex aQ'Lex (strictSquareIso wLex).hom).app (HomotopyCategory.mk F))
    have hP0 : (evalAtVertex d B).app (op ⦋0⦌)
          ((leftExactPostcompose D p hp).app (op ⦋0⦌) F).val =
        p.app (op ⦋0⦌) ((evalAtVertex d A).app (op ⦋0⦌) F.val) := by
      change ((leftExactPostcompose D p hp ≫ (leftExactFunctors D B).ι) ≫
          evalAtVertex d B).app (op ⦋0⦌) F = _
      rw [leftExactPostcompose_ι, Category.assoc, ihom_map_comp_evalAtVertex]
      rfl
    have hP0Obj : (mapHomotopyCategory p).obj
          (HomotopyCategory.mk ((evalAtVertex d A).app (op ⦋0⦌) F.val)) =
        HomotopyCategory.mk ((evalAtVertex d B).app (op ⦋0⦌)
          ((leftExactPostcompose D p hp).app (op ⦋0⦌) F).val) :=
      congrArg HomotopyCategory.mk hP0.symm
    have hMidObj :
        (mapHomotopyCategory p).obj ((mapHomotopyCategory q').obj ((mapHomotopyCategory q'L).obj
            (HomotopyCategory.mk ((evalAtVertex d A).app (op ⦋0⦌) F.val)))) =
        (mapHomotopyCategory q).obj ((mapHomotopyCategory p').obj ((mapHomotopyCategory q'L).obj
            (HomotopyCategory.mk ((evalAtVertex d A).app (op ⦋0⦌) F.val)))) :=
      congrArg (fun G : A'.HomotopyCategory ⥤ B.HomotopyCategory ↦
          G.obj ((mapHomotopyCategory q'L).obj
            (HomotopyCategory.mk ((evalAtVertex d A).app (op ⦋0⦌) F.val))))
        (((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp q' p)).symm.trans
          (congrArg mapHomotopyCategory w)).trans
          (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp p' q)))
    have hWApp : (strictSquareIso w).hom.app
          ((mapHomotopyCategory q'L).obj
            (HomotopyCategory.mk ((evalAtVertex d A).app (op ⦋0⦌) F.val))) =
        eqToHom hMidObj := by
      simp only [strictSquareIso, eqToIso.hom, eqToHom_app]
    dsimp only [Functor.comp_map, evA, evB, evB'] at hPMap hQMap hEvEq hUnitQ hUnitQ'
    have hQEq : (mapHomotopyCategory q).map k =
        eqToHom (congrArg (mapHomotopyCategory q).obj hObjSrc.symm) ≫
        (mapHomotopyCategory q).map
          ((mapHomotopyCategory ((leftExactFunctors D B').ι ≫ evalAtVertex d B')).map
            ((pushPullTransform aQLex aQ'Lex (strictSquareIso wLex).hom).app
              (HomotopyCategory.mk F))) ≫
        eqToHom (congrArg (mapHomotopyCategory q).obj hObjTgt.symm) := by
      dsimp only [k, evB']
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    rw [hQEq]
    have hEndObj :
        (mapHomotopyCategory ((leftExactFunctors D B).ι ≫ evalAtVertex d B)).obj
          ((mapHomotopyCategory (leftExactPostcompose D q hq)).obj
            ((mapHomotopyCategory (leftExactPostcompose D p' hp')).obj
              ((mapHomotopyCategory (leftExactPostcompose D q'L hq'L)).obj
                (HomotopyCategory.mk F)))) =
        (mapHomotopyCategory q).obj ((mapHomotopyCategory p').obj ((mapHomotopyCategory q'L).obj
          (HomotopyCategory.mk ((evalAtVertex d A).app (op ⦋0⦌) F.val)))) := by
      simp only [mapHomotopyCategory_obj_mk]
      congr 1
      change ((leftExactPostcompose D q hq ≫ (leftExactFunctors D B).ι) ≫
          evalAtVertex d B).app (op ⦋0⦌)
          ((leftExactPostcompose D p' hp').app (op ⦋0⦌)
            ((leftExactPostcompose D q'L hq'L).app (op ⦋0⦌) F)) = _
      rw [leftExactPostcompose_ι, Category.assoc, ihom_map_comp_evalAtVertex]
      change q.app (op ⦋0⦌) (((leftExactPostcompose D p' hp' ≫ (leftExactFunctors D B').ι) ≫
          evalAtVertex d B').app (op ⦋0⦌)
          ((leftExactPostcompose D q'L hq'L).app (op ⦋0⦌) F)) = _
      rw [leftExactPostcompose_ι, Category.assoc, ihom_map_comp_evalAtVertex]
      change q.app (op ⦋0⦌) (p'.app (op ⦋0⦌)
        (((leftExactPostcompose D q'L hq'L ≫ (leftExactFunctors D A').ι) ≫
          evalAtVertex d A').app (op ⦋0⦌) F)) = _
      rw [leftExactPostcompose_ι, Category.assoc, ihom_map_comp_evalAtVertex]
      rfl
    have hLHS_trans :
        (mapHomotopyCategory p).map (aQ'.unit.app
            (HomotopyCategory.mk ((evalAtVertex d A).app (op ⦋0⦌) F.val))) ≫
          eqToHom hMidObj =
        eqToHom hP0Obj ≫
          (mapHomotopyCategory ((leftExactFunctors D B).ι ≫ evalAtVertex d B)).map
            ((mapHomotopyCategory (leftExactPostcompose D p hp)).map
              (aQ'Lex.unit.app (HomotopyCategory.mk F)) ≫
            (strictSquareIso wLex).hom.app
              ((mapHomotopyCategory (leftExactPostcompose D q'L hq'L)).obj (HomotopyCategory.mk F))) ≫
          eqToHom hEndObj := by
      rw [Functor.map_comp, hPMap, hUnitQ', Functor.map_comp]
      simp only [strictSquareIso, eqToIso.hom, eqToHom_app, eqToHom_map, Category.assoc,
        eqToHom_trans]
      rw [← Category.assoc (eqToHom hP0Obj), eqToHom_trans, eqToHom_refl, Category.id_comp]
    rw [hWApp, hLHS_trans, Functor.map_comp, hEvEq, hQMap]
    erw [hUnitQ]
    simp only [Category.assoc, eqToHom_trans]
    have hUnitEq :
        eqToHom hP0Obj ≫
          aQ.unit.app (HomotopyCategory.mk ((evalAtVertex d B).app (op ⦋0⦌)
            ((leftExactPostcompose D p hp).app (op ⦋0⦌) F).val)) =
        aQ.unit.app ((mapHomotopyCategory p).obj
            (HomotopyCategory.mk ((evalAtVertex d A).app (op ⦋0⦌) F.val))) ≫
          eqToHom (congrArg (mapHomotopyCategory qL ⋙ mapHomotopyCategory q).obj hP0Obj) := by
      have hNat := aQ.unit.naturality (eqToHom hP0Obj)
      simpa only [Functor.id_map, eqToHom_map] using hNat
    rw [← Category.assoc, hUnitEq]
    simp only [Category.assoc, eqToHom_trans_assoc]
  rw [hk]
  dsimp only [k]
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- **Pointwise left adjointability on `Fun^lex(D, -)` (`@Yonoha`'s `#3917#issuecomment-8019760171`).**
Given a left-adjointable square of left exact functors between quasicategories whose horizontal
right adjoints admit left exact left adjoints, the induced postcomposition square on
`leftExactFunctors D -` is left adjointable. -/
theorem isLeftAdjointableSquare_leftExactPostcompose
    (D : SSet.{u}) {A' A B' B : SSet.{u}}
    [A'.Quasicategory] [A.Quasicategory] [B'.Quasicategory] [B.Quasicategory]
    {p' : A' ⟶ B'} {q' : A' ⟶ A} {p : A ⟶ B} {q : B' ⟶ B}
    {qL : B ⟶ B'} {q'L : A ⟶ A'}
    (hp' : IsLeftExact p') (hq' : IsLeftExact q') (hp : IsLeftExact p) (hq : IsLeftExact q)
    (hqL : IsLeftExact qL) (hq'L : IsLeftExact q'L)
    (w : q' ≫ p = p' ≫ q)
    (adjQ : IsQuasicategoryLeftAdjoint qL q) (adjQ' : IsQuasicategoryLeftAdjoint q'L q')
    (hAdj : IsLeftAdjointableSquare (strictSquareIso w)) :
    IsLeftAdjointableSquare (strictSquareIso
      (show leftExactPostcompose D q' hq' ≫ leftExactPostcompose D p hp =
          leftExactPostcompose D p' hp' ≫ leftExactPostcompose D q hq by
        rw [leftExactPostcompose_comp, leftExactPostcompose_comp]; congr 1)) := by
  let : ((ihom D).obj B').Quasicategory := functorSimplicialSet_quasicategory D B'
  let : (leftExactFunctors D B' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let wLex : leftExactPostcompose D q' hq' ≫ leftExactPostcompose D p hp =
      leftExactPostcompose D p' hp' ≫ leftExactPostcompose D q hq := by
    rw [leftExactPostcompose_comp, leftExactPostcompose_comp]; congr 1
  obtain ⟨aQ, aQ', aQLex, aQ'Lex, hEval⟩ :=
    evalAtVertex_pushPullTransform_leftExactPostcompose D hp' hq' hp hq hqL hq'L w adjQ adjQ'
  have hBaseIso : IsIso (pushPullTransform aQ aQ' (strictSquareIso w).hom) :=
    (isLeftAdjointable_iff_isIso_pushPullTransform aQ aQ' _).1 hAdj
  rw [IsLeftAdjointableSquare, isLeftAdjointable_iff_isIso_pushPullTransform aQLex aQ'Lex,
    NatTrans.isIso_iff_isIso_app]
  intro x
  induction x using HomotopyCategory.rec with
  | mk F =>
    have : (mapHomotopyCategory (leftExactFunctors D B').ι).ReflectsIsomorphisms :=
      (leftExactFullSubcategoryFF D B').reflectsIsomorphisms
    have : IsIso ((mapHomotopyCategory (leftExactFunctors D B').ι).map
        ((pushPullTransform aQLex aQ'Lex (strictSquareIso wLex).hom).app
          (HomotopyCategory.mk F))) := by
      refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff _).2 fun d ↦ ?_
      have hComp : (mapHomotopyCategory (evalAtVertex d B')).map
            ((mapHomotopyCategory (leftExactFunctors D B').ι).map
              ((pushPullTransform aQLex aQ'Lex (strictSquareIso wLex).hom).app
                (HomotopyCategory.mk F))) =
          eqToHom (by rfl) ≫
          (mapHomotopyCategory ((leftExactFunctors D B').ι ≫ evalAtVertex d B')).map
            ((pushPullTransform aQLex aQ'Lex (strictSquareIso wLex).hom).app
              (HomotopyCategory.mk F)) ≫
          eqToHom (by rfl) := by
        have hFun : mapHomotopyCategory (leftExactFunctors D B').ι ⋙
              mapHomotopyCategory (evalAtVertex d B') =
            mapHomotopyCategory ((leftExactFunctors D B').ι ≫ evalAtVertex d B') :=
          (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm
        rw [← Functor.comp_map, Functor.congr_hom hFun]
      change IsIso ((mapHomotopyCategory (evalAtVertex d B')).map
        ((mapHomotopyCategory (leftExactFunctors D B').ι).map
          ((pushPullTransform aQLex aQ'Lex (strictSquareIso wLex).hom).app
            (HomotopyCategory.mk F))))
      rw [hComp, hEval F d]
      infer_instance
    exact isIso_of_reflects_iso _ (mapHomotopyCategory (leftExactFunctors D B').ι)

end PointwiseLeftExactMate

/-! ### Section 4: Equivalence Invariance and Compactly Generated Presentation -/

section EquivalenceAndCompactGen

/-- Replacing the horizontal right adjoints `q, q'` of a left-adjointable square by naturally
isomorphic functors preserves left adjointability. -/
private theorem isLeftAdjointable_of_natIso_horizontal
    {C' D' C D : Type*} [Category* C'] [Category* D'] [Category* C] [Category* D]
    {p' : C' ⥤ C} {p : D' ⥤ D} {q₁' q₂' : C' ⥤ D'} {q₁ q₂ : C ⥤ D}
    (iq' : q₁' ≅ q₂') (iq : q₁ ≅ q₂)
    (η₁ : q₁' ⋙ p ≅ p' ⋙ q₁) (η₂ : q₂' ⋙ p ≅ p' ⋙ q₂)
    (hη : ∀ x : C',
      η₁.hom.app x ≫ (Functor.whiskerLeft p' iq.hom).app x =
        (Functor.whiskerRight iq'.hom p).app x ≫ η₂.hom.app x)
    (hAdj₁ : IsLeftAdjointable η₁) :
    IsLeftAdjointable η₂ := by
  obtain ⟨qL, q'L, adj, adj', hIso⟩ := hAdj₁
  let adj₂ : qL ⊣ q₂ := adj.ofNatIsoRight iq
  let adj'₂ : q'L ⊣ q₂' := adj'.ofNatIsoRight iq'
  rw [isLeftAdjointable_iff_isIso_pushPullTransform adj₂ adj'₂]
  have hMate : pushPullTransform adj₂ adj'₂ η₂.hom = pushPullTransform adj adj' η₁.hom := by
    ext X
    apply (adj₂.homEquiv (p.obj X) (p'.obj (q'L.obj X))).injective
    rw [adj_homEquiv_pushPullTransform]
    have h1 : adj₂.homEquiv (p.obj X) (p'.obj (q'L.obj X))
          ((pushPullTransform adj adj' η₁.hom).app X) =
        adj.homEquiv (p.obj X) (p'.obj (q'L.obj X))
          ((pushPullTransform adj adj' η₁.hom).app X) ≫ iq.hom.app (p'.obj (q'L.obj X)) := by
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
      dsimp only [adj₂, Adjunction.ofNatIsoRight]
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc]
      rw [← iq.hom.naturality]
    rw [h1, adj_homEquiv_pushPullTransform, Category.assoc]
    have h2 : adj'₂.unit.app X = adj'.unit.app X ≫ iq'.hom.app (q'L.obj X) := by
      simp [adj'₂, Adjunction.ofNatIsoRight]
    rw [h2, p.map_comp, Category.assoc]
    exact congrArg (p.map (adj'.unit.app X) ≫ ·) (hη (q'L.obj X)).symm
  rw [hMate]
  exact hIso

/-- Transport of a strictly commuting left-adjointable square of ordinary categories along a
commuting cube whose connecting functors are equivalences of categories. -/
private theorem isLeftAdjointable_of_cube_equivalences
    {C₁' D₁' C₁ D₁ C₂' D₂' C₂ D₂ : Type*}
    [Category* C₁'] [Category* D₁'] [Category* C₁] [Category* D₁]
    [Category* C₂'] [Category* D₂'] [Category* C₂] [Category* D₂]
    {p₁' : C₁' ⥤ C₁} {q₁' : C₁' ⥤ D₁'} {p₁ : D₁' ⥤ D₁} {q₁ : C₁ ⥤ D₁}
    {p₂' : C₂' ⥤ C₂} {q₂' : C₂' ⥤ D₂'} {p₂ : D₂' ⥤ D₂} {q₂ : C₂ ⥤ D₂}
    {eC' : C₁' ⥤ C₂'} {eD' : D₁' ⥤ D₂'} {eC : C₁ ⥤ C₂} {eD : D₁ ⥤ D₂}
    [eC'.IsEquivalence] [eD'.IsEquivalence] [eC.IsEquivalence] [eD.IsEquivalence]
    (η₁ : q₁' ⋙ p₁ ≅ p₁' ⋙ q₁) (η₂ : q₂' ⋙ p₂ ≅ p₂' ⋙ q₂)
    (αp' : p₁' ⋙ eC ≅ eC' ⋙ p₂') (αp : p₁ ⋙ eD ≅ eD' ⋙ p₂)
    (αq' : q₁' ⋙ eD' ≅ eC' ⋙ q₂') (αq : q₁ ⋙ eD ≅ eC ⋙ q₂)
    (hCube : ∀ x : C₁',
      (Functor.whiskerRight η₁.hom eD).app x ≫
          (Functor.whiskerLeft p₁' αq.hom).app x ≫
          (Functor.whiskerRight αp'.hom q₂).app x =
        (Functor.whiskerLeft q₁' αp.hom).app x ≫
          (Functor.whiskerRight αq'.hom p₂).app x ≫
          (Functor.whiskerLeft eC' η₂.hom).app x)
    (hAdj₁ : IsLeftAdjointable η₁) :
    IsLeftAdjointable η₂ := by
  let eqC' := eC'.asEquivalence
  let eqD' := eD'.asEquivalence
  let eqC := eC.asEquivalence
  let eqD := eD.asEquivalence
  -- Square 1 (top equivalence): `eqC'.inverse ⋙ p₁' ≅ p₂' ⋙ eqC.inverse`
  let ηTop : eqC'.inverse ⋙ p₁' ≅ p₂' ⋙ eqC.inverse :=
    (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft (eqC'.inverse ⋙ p₁') eqC.unitIso ≪≫
      (Functor.associator _ eqC.functor eqC.inverse).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.associator eqC'.inverse p₁' eqC.functor ≪≫
          Functor.isoWhiskerLeft eqC'.inverse αp' ≪≫
          (Functor.associator eqC'.inverse eqC'.functor p₂').symm ≪≫
          Functor.isoWhiskerRight eqC'.counitIso p₂' ≪≫
          Functor.leftUnitor p₂')
        eqC.inverse
  -- Square 3 (bottom equivalence): `eqD'.functor ⋙ p₂ ≅ p₁ ⋙ eqD.functor`
  let ηBot : eqD'.functor ⋙ p₂ ≅ p₁ ⋙ eqD.functor := αp.symm
  have hTop : IsLeftAdjointable ηTop := isLeftAdjointable_of_isEquivalence ηTop
  have hBot : IsLeftAdjointable ηBot := isLeftAdjointable_of_isEquivalence ηBot
  -- Paste `ηTop` with `η₁`, then with `ηBot`:
  have hTopMid := isLeftAdjointable_paste_vertical ηTop η₁ hTop hAdj₁
  have hAll := isLeftAdjointable_paste_vertical _ ηBot hTopMid hBot
  -- Identify `(eqC'.inverse ⋙ q₁') ⋙ eqD'.functor ≅ q₂'` and `(eqC.inverse ⋙ q₁) ⋙ eqD.functor ≅ q₂`:
  let iq' : (eqC'.inverse ⋙ q₁') ⋙ eqD'.functor ≅ q₂' :=
    Functor.associator eqC'.inverse q₁' eqD'.functor ≪≫
      Functor.isoWhiskerLeft eqC'.inverse αq' ≪≫
      (Functor.associator eqC'.inverse eqC'.functor q₂').symm ≪≫
      Functor.isoWhiskerRight eqC'.counitIso q₂' ≪≫
      Functor.leftUnitor q₂'
  let iq : (eqC.inverse ⋙ q₁) ⋙ eqD.functor ≅ q₂ :=
    Functor.associator eqC.inverse q₁ eqD.functor ≪≫
      Functor.isoWhiskerLeft eqC.inverse αq ≪≫
      (Functor.associator eqC.inverse eqC.functor q₂).symm ≪≫
      Functor.isoWhiskerRight eqC.counitIso q₂ ≪≫
      Functor.leftUnitor q₂
  refine isLeftAdjointable_of_natIso_horizontal iq' iq _ η₂ (fun x ↦ ?_) hAll
  have hc := hCube (eqC'.inverse.obj x)
  dsimp only [Functor.comp_obj, Functor.whiskerLeft_app, Functor.whiskerRight_app] at hc
  dsimp [ηTop, ηBot, iq', iq]
  simp only [Functor.map_comp, Category.id_comp, Category.comp_id, Category.assoc]
  erw [eqC.inverse.map_id, q₁.map_id, eqD.functor.map_id, p₂.map_id]
  repeat erw [Category.id_comp]
  have hαp : αp.inv.app (q₁'.obj (eqC'.inverse.obj x)) ≫
      eD.map (η₁.hom.app (eqC'.inverse.obj x)) ≫
      αq.hom.app (p₁'.obj (eqC'.inverse.obj x)) ≫
      q₂.map (αp'.hom.app (eqC'.inverse.obj x)) =
      p₂.map (αq'.hom.app (eqC'.inverse.obj x)) ≫
      η₂.hom.app (eC'.obj (eqC'.inverse.obj x)) := by
    exact ((αp.app (q₁'.obj (eqC'.inverse.obj x))).inv_comp_eq).2 hc
  have hNatEq := η₂.hom.naturality (eqC'.counitIso.hom.app x)
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hNatEq
  have hTriC (y : C₁) :
      eqC.functor.map (eqC.unitIso.hom.app y) ≫ eqC.counitIso.hom.app (eqC.functor.obj y) =
        𝟙 (eqC.functor.obj y) := eqC.functor_unitIso_comp y
  have hNatαq := αq.hom.naturality (eqC.unitIso.hom.app (p₁'.obj (eqC'.inverse.obj x)))
  have hNatαq2 := αq.hom.naturality (eqC.inverse.map (αp'.hom.app (eqC'.inverse.obj x)))
  have hNatαq3 := αq.hom.naturality (eqC.inverse.map (p₂'.map (eqC'.counitIso.hom.app x)))
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hNatαq hNatαq2 hNatαq3
  have hPush :
      eD.map (q₁.map (eqC.unitIso.hom.app (p₁'.obj (eqC'.inverse.obj x)))) ≫
        eD.map (q₁.map (eqC.inverse.map (αp'.hom.app (eqC'.inverse.obj x)))) ≫
        eD.map (q₁.map (eqC.inverse.map (p₂'.map (eqC'.counitIso.hom.app x)))) ≫
        αq.hom.app (eqC.inverse.obj (p₂'.obj x)) ≫
        q₂.map (eqC.counitIso.hom.app (p₂'.obj x)) =
      αq.hom.app (p₁'.obj (eqC'.inverse.obj x)) ≫
        q₂.map (αp'.hom.app (eqC'.inverse.obj x)) ≫
        q₂.map (p₂'.map (eqC'.counitIso.hom.app x)) := by
    rw [← Category.assoc (eD.map (q₁.map (eqC.inverse.map (p₂'.map (eqC'.counitIso.hom.app x))))),
      hNatαq3, Category.assoc,
      ← Category.assoc (eD.map (q₁.map (eqC.inverse.map (αp'.hom.app (eqC'.inverse.obj x)))))]
    erw [hNatαq2]
    rw [Category.assoc,
      ← Category.assoc (eD.map (q₁.map (eqC.unitIso.hom.app (p₁'.obj (eqC'.inverse.obj x)))))]
    erw [hNatαq]
    simp only [Category.assoc]
    congr 1
    rw [← q₂.map_comp, ← q₂.map_comp, ← q₂.map_comp, ← q₂.map_comp]
    congr 1
    have hNatC1 := eqC.counitIso.hom.naturality (p₂'.map (eqC'.counitIso.hom.app x))
    have hNatC2 := eqC.counitIso.hom.naturality (αp'.hom.app (eqC'.inverse.obj x))
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hNatC1 hNatC2
    calc eqC.functor.map (eqC.unitIso.hom.app (p₁'.obj (eqC'.inverse.obj x))) ≫
          eqC.functor.map (eqC.inverse.map (αp'.hom.app (eqC'.inverse.obj x))) ≫
          eqC.functor.map (eqC.inverse.map (p₂'.map (eqC'.counitIso.hom.app x))) ≫
          eqC.counitIso.hom.app (p₂'.obj x)
        = eqC.functor.map (eqC.unitIso.hom.app (p₁'.obj (eqC'.inverse.obj x))) ≫
          eqC.functor.map (eqC.inverse.map (αp'.hom.app (eqC'.inverse.obj x))) ≫
          eqC.counitIso.hom.app (p₂'.obj (eC'.obj (eqC'.inverse.obj x))) ≫
          p₂'.map (eqC'.counitIso.hom.app x) := by
          erw [hNatC1]
          rfl
      _ = eqC.functor.map (eqC.unitIso.hom.app (p₁'.obj (eqC'.inverse.obj x))) ≫
          eqC.counitIso.hom.app (eqC.functor.obj (p₁'.obj (eqC'.inverse.obj x))) ≫
          αp'.hom.app (eqC'.inverse.obj x) ≫
          p₂'.map (eqC'.counitIso.hom.app x) := by
          rw [← Category.assoc (eqC.functor.map (eqC.inverse.map (αp'.hom.app _))), hNatC2,
            Category.assoc]
          rfl
      _ = αp'.hom.app (eqC'.inverse.obj x) ≫ p₂'.map (eqC'.counitIso.hom.app x) := by
          rw [← Category.assoc, hTriC]
          exact Category.id_comp _
  change αp.inv.app (q₁'.obj (eqC'.inverse.obj x)) ≫
      eD.map (η₁.hom.app (eqC'.inverse.obj x)) ≫
      eD.map (q₁.map (eqC.unitIso.hom.app (p₁'.obj (eqC'.inverse.obj x)))) ≫
      eD.map (q₁.map (eqC.inverse.map (αp'.hom.app (eqC'.inverse.obj x)))) ≫
      eD.map (q₁.map (eqC.inverse.map (p₂'.map (eqC'.counitIso.hom.app x)))) ≫
      αq.hom.app (eqC.inverse.obj (p₂'.obj x)) ≫
      q₂.map (eqC.counitIso.hom.app (p₂'.obj x)) =
    p₂.map (αq'.hom.app (eqC'.inverse.obj x)) ≫
      p₂.map (q₂'.map (eqC'.counitIso.hom.app x)) ≫ η₂.hom.app x
  rw [hPush]
  calc αp.inv.app (q₁'.obj (eqC'.inverse.obj x)) ≫
        eD.map (η₁.hom.app (eqC'.inverse.obj x)) ≫
        αq.hom.app (p₁'.obj (eqC'.inverse.obj x)) ≫
        q₂.map (αp'.hom.app (eqC'.inverse.obj x)) ≫
        q₂.map (p₂'.map (eqC'.counitIso.hom.app x))
      = (αp.inv.app (q₁'.obj (eqC'.inverse.obj x)) ≫
          eD.map (η₁.hom.app (eqC'.inverse.obj x)) ≫
          αq.hom.app (p₁'.obj (eqC'.inverse.obj x)) ≫
          q₂.map (αp'.hom.app (eqC'.inverse.obj x))) ≫
        q₂.map (p₂'.map (eqC'.counitIso.hom.app x)) := by simp only [Category.assoc]
    _ = p₂.map (αq'.hom.app (eqC'.inverse.obj x)) ≫
        η₂.hom.app (eC'.obj (eqC'.inverse.obj x)) ≫
        q₂.map (p₂'.map (eqC'.counitIso.hom.app x)) := by rw [hαp, Category.assoc]
    _ = p₂.map (αq'.hom.app (eqC'.inverse.obj x)) ≫
        p₂.map (q₂'.map (eqC'.counitIso.hom.app x)) ≫ η₂.hom.app x := by erw [← hNatEq]

/-- Strictly commuting cube of quasicategories whose connecting edges are categorical equivalences
preserves `IsLeftAdjointableSquare`. -/
theorem isLeftAdjointableSquare_of_categoricalEquivalence_cube
    {A₁' A₁ B₁' B₁ A₂' A₂ B₂' B₂ : SSet.{u}}
    [A₁'.Quasicategory] [A₁.Quasicategory] [B₁'.Quasicategory] [B₁.Quasicategory]
    [A₂'.Quasicategory] [A₂.Quasicategory] [B₂'.Quasicategory] [B₂.Quasicategory]
    {p₁' : A₁' ⟶ B₁'} {q₁' : A₁' ⟶ A₁} {p₁ : A₁ ⟶ B₁} {q₁ : B₁' ⟶ B₁}
    {p₂' : A₂' ⟶ B₂'} {q₂' : A₂' ⟶ A₂} {p₂ : A₂ ⟶ B₂} {q₂ : B₂' ⟶ B₂}
    {eA' : A₁' ⟶ A₂'} {eA : A₁ ⟶ A₂} {eB' : B₁' ⟶ B₂'} {eB : B₁ ⟶ B₂}
    (heA' : categoricalEquivalences eA') (heA : categoricalEquivalences eA)
    (heB' : categoricalEquivalences eB') (heB : categoricalEquivalences eB)
    (w₁ : q₁' ≫ p₁ = p₁' ≫ q₁) (w₂ : q₂' ≫ p₂ = p₂' ≫ q₂)
    (hp' : p₁' ≫ eB' = eA' ≫ p₂') (hp : p₁ ≫ eB = eA ≫ p₂)
    (hq' : q₁' ≫ eA = eA' ≫ q₂') (hq : q₁ ≫ eB = eB' ≫ q₂)
    (hAdj₁ : IsLeftAdjointableSquare (strictSquareIso w₁)) :
    IsLeftAdjointableSquare (strictSquareIso w₂) := by
  have : (mapHomotopyCategory eA').IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences heA'
  have : (mapHomotopyCategory eA).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences heA
  have : (mapHomotopyCategory eB').IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences heB'
  have : (mapHomotopyCategory eB).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences heB
  refine isLeftAdjointable_of_cube_equivalences (strictSquareIso w₁) (strictSquareIso w₂)
    (strictSquareIso hp') (strictSquareIso hp) (strictSquareIso hq') (strictSquareIso hq)
    (fun x ↦ ?_) hAdj₁
  simp only [Functor.whiskerLeft_app, Functor.whiskerRight_app, strictSquareIso, eqToIso.hom,
    eqToHom_app, eqToHom_map, eqToHom_trans]

/-- Postcomposition with a categorical equivalence `e : C₁ ⟶ C₂` induces a categorical equivalence
`Shv(T; C₁) ⟶ Shv(T; C₂)` commuting strictly with `sheafDirectImage`. -/
def sheafPostcomposeOfEquiv (T : Type u) [TopologicalSpace T] {C₁ C₂ : SSet.{u}}
    [C₁.Quasicategory] [C₂.Quasicategory] (e : C₁ ⟶ C₂) (he : categoricalEquivalences e) :
    (sheavesOfSpace T C₁ : SSet.{u}) ⟶ (sheavesOfSpace T C₂ : SSet.{u}) :=
  fullSubcategoryPostcompose e fun F hF ↦ by
    change IsSheaf ((functionSpaceVertexEquiv _ C₂).symm (functionSpaceVertexEquiv _ C₂ (F ≫ e)))
    rw [Equiv.symm_apply_apply]
    intro V S hS
    rw [← Category.assoc]
    exact (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he) _).2
      (((mem_sheavesOfSpace_vertex F).1 ((mem_fullSubcategory_obj_zero _ _).2 hF)) V S hS)

theorem categoricalEquivalences_sheafPostcomposeOfEquiv (T : Type u) [TopologicalSpace T]
    {C₁ C₂ : SSet.{u}} [C₁.Quasicategory] [C₂.Quasicategory]
    (e : C₁ ⟶ C₂) (he : categoricalEquivalences e) :
    categoricalEquivalences (sheafPostcomposeOfEquiv T e he) := by
  let U := nerve (Opens T)ᵒᵖ
  let : ((ihom U).obj C₁).Quasicategory := functorSimplicialSet_quasicategory U C₁
  let : ((ihom U).obj C₂).Quasicategory := functorSimplicialSet_quasicategory U C₂
  let : (sheavesOfSpace T C₁ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (sheavesOfSpace T C₂ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hPost : categoricalEquivalences ((ihom U).map e) := he.ihom_map U
  have hPostCat := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hPost
  have hFF : SimplicialMap.IsFullyFaithful (sheafPostcomposeOfEquiv T e he) := by
    refine CompactlyGeneratedLocalization.isFullyFaithful_of_comp_right
      (g := (sheavesOfSpace T C₂).ι) (isFullyFaithful_fullSubcategory_ι _) ?_
    change SimplicialMap.IsFullyFaithful
      (fullSubcategoryPostcompose e _ ≫ (sheavesOfSpace T C₂).ι)
    rw [fullSubcategoryPostcompose_ι]
    exact CompactlyGeneratedLocalization.isFullyFaithful_comp (isFullyFaithful_fullSubcategory_ι _)
      ((SimplicialMap.isGeometricEquivalence_iff _).1 hPostCat).1
  have hEss : (mapHomotopyCategory (sheafPostcomposeOfEquiv T e he)).EssSurj := by
    refine ⟨fun y ↦ ?_⟩
    induction y using HomotopyCategory.rec with
    | mk y =>
      obtain ⟨x, ⟨iso⟩⟩ := ((SimplicialMap.isGeometricEquivalence_iff _).1 hPostCat).2.mem_essImage
        (HomotopyCategory.mk y.val)
      induction x using HomotopyCategory.rec with
      | mk x =>
        let Fx : U ⟶ C₁ := (functionSpaceVertexEquiv U C₁).symm x
        let Fy : U ⟶ C₂ := (functionSpaceVertexEquiv U C₂).symm y.val
        have hFy : IsSheaf Fy := (mem_sheavesOfSpace_vertex Fy).1
          ((Equiv.apply_symm_apply _ y.val).symm ▸ y.property)
        have hHom : AreHomotopic (Fx ≫ e) Fy := by
          rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
            functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
          refine ⟨?_⟩
          have h1 : functionSpaceVertexEquiv U C₂ (Fx ≫ e) = ((ihom U).map e).app (op ⦋0⦌) x := by
            rw [← SSet.functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
          have h2 : functionSpaceVertexEquiv U C₂ Fy = y.val := Equiv.apply_symm_apply _ _
          exact eqToIso (congrArg HomotopyCategory.mk h1) ≪≫ iso ≪≫
            eqToIso (congrArg HomotopyCategory.mk h2.symm)
        have hFxE : IsSheaf (Fx ≫ e) := fun V S hS ↦
          (isLimitDiagram_iff_of_areHomotopic (hHom.comp_left (posetCone (· ∈ S) V))).2 (hFy V S hS)
        have hFx : IsSheaf Fx := fun V S hS ↦
          (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
            (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he) _).1
            (by rw [Category.assoc]; exact hFxE V S hS)
        let xShv : (sheavesOfSpace T C₁ : SSet.{u}) _⦋0⦌ :=
          ⟨x, (Equiv.apply_symm_apply _ x) ▸ (mem_sheavesOfSpace_vertex Fx).2 hFx⟩
        have hFFι := (isFullyFaithful_fullSubcategory_ι (sheafObjects T C₂)).ordinary.some
        have hObjEq : (mapHomotopyCategory (sheavesOfSpace T C₂).ι).obj
              ((mapHomotopyCategory (sheafPostcomposeOfEquiv T e he)).obj
                (HomotopyCategory.mk xShv)) =
            (mapHomotopyCategory ((ihom U).map e)).obj (HomotopyCategory.mk x) := by
          simp only [mapHomotopyCategory_obj_mk]
          congr 1
          change (sheafPostcomposeOfEquiv T e he ≫ (sheavesOfSpace T C₂).ι).app (op ⦋0⦌) xShv = _
          rw [sheafPostcomposeOfEquiv, fullSubcategoryPostcompose_ι]
          rfl
        refine ⟨HomotopyCategory.mk xShv, ⟨hFFι.preimageIso (eqToIso hObjEq ≪≫ iso)⟩⟩
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    ((SimplicialMap.isGeometricEquivalence_iff _).2 ⟨hFF, hEss⟩)

theorem sheafDirectImage_sheafPostcomposeOfEquiv {T₁ T₂ : Type u}
    [TopologicalSpace T₁] [TopologicalSpace T₂] (p : C(T₁, T₂))
    {C₁ C₂ : SSet.{u}} [C₁.Quasicategory] [C₂.Quasicategory]
    (e : C₁ ⟶ C₂) (he : categoricalEquivalences e) :
    sheafDirectImage p C₁ ≫ sheafPostcomposeOfEquiv T₂ e he =
      sheafPostcomposeOfEquiv T₁ e he ≫ sheafDirectImage p C₂ := by
  apply (cancel_mono (sheavesOfSpace T₂ C₂).ι).1
  rw [Category.assoc, Category.assoc, sheafPostcomposeOfEquiv, fullSubcategoryPostcompose_ι,
    sheafDirectImage_ι_assoc, sheafDirectImage_ι, sheafPostcomposeOfEquiv,
    fullSubcategoryPostcompose_ι_assoc,
    (pre (nerveMap (preimageOpens p).monotone.functor.op)).naturality]

/-- Left adjointability of `Shv(-; C)` direct-image squares is invariant under categorical
equivalences of the coefficient quasicategory `C`. -/
theorem isLeftAdjointableSquare_sheafDirectImage_of_categoricalEquivalence
    {X' X Y' Y : Type u} [TopologicalSpace X'] [TopologicalSpace X]
    [TopologicalSpace Y'] [TopologicalSpace Y]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hComm : ∀ x', p (q' x') = q (p' x'))
    {C₁ C₂ : SSet.{u}} [C₁.Quasicategory] [C₂.Quasicategory]
    (e : C₁ ⟶ C₂) (he : categoricalEquivalences e)
    (hAdj₁ : IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square C₁ hComm))) :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square C₂ hComm)) := by
  let : (sheavesOfSpace X' C₁ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (sheavesOfSpace X C₁ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (sheavesOfSpace Y' C₁ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (sheavesOfSpace Y C₁ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (sheavesOfSpace X' C₂ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (sheavesOfSpace X C₂ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (sheavesOfSpace Y' C₂ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (sheavesOfSpace Y C₂ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  exact isLeftAdjointableSquare_of_categoricalEquivalence_cube
    (categoricalEquivalences_sheafPostcomposeOfEquiv X' e he)
    (categoricalEquivalences_sheafPostcomposeOfEquiv X e he)
    (categoricalEquivalences_sheafPostcomposeOfEquiv Y' e he)
    (categoricalEquivalences_sheafPostcomposeOfEquiv Y e he)
    (sheafDirectImage_square C₁ hComm) (sheafDirectImage_square C₂ hComm)
    (sheafDirectImage_sheafPostcomposeOfEquiv p' e he)
    (sheafDirectImage_sheafPostcomposeOfEquiv p e he)
    (sheafDirectImage_sheafPostcomposeOfEquiv q' e he)
    (sheafDirectImage_sheafPostcomposeOfEquiv q e he)
    hAdj₁

/-- Helper: `SSet.uliftFunctor` preserves `Quasicategory`. -/
private theorem quasicategory_ulift (X : SSet.{u}) [X.Quasicategory] :
    ((SSet.uliftFunctor.{u + 1, u}).obj X).Quasicategory :=
  (LeanFormalizations.Quasicategories.quasicategory_ulift_iff X).2 inferInstance

/-- Helper: `HasCardinalLT K.N Cardinal.aleph0.{u}` is equivalent to `K.Finite` for
`K : SSet.{u + 1}`. -/
private theorem hasCardinalLT_aleph0_iff_finite (K : SSet.{u + 1}) :
    HasCardinalLT K.N Cardinal.aleph0.{u} ↔ K.Finite := by
  rw [← LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K]
  change Cardinal.lift.{u, u + 1} (Cardinal.mk K.N) < Cardinal.lift.{u + 1, u} Cardinal.aleph0.{u} ↔
    Cardinal.lift.{u + 1, u + 1} (Cardinal.mk K.N) < Cardinal.lift.{u + 1, u + 1} Cardinal.aleph0.{u + 1}
  rw [Cardinal.lift_id'.{u, u + 1}, Cardinal.lift_id'.{u + 1, u + 1},
    Cardinal.lift_aleph0, Cardinal.lift_aleph0]

/-- Helper: if `A : SSet.{u}` is `ℵ₀`-closed (`IsKappaClosed A Cardinal.aleph0.{u}`), then
`U₀.obj A.op` admits finite limits (`AdmitsFiniteColimits (U₀.obj A.op).op`). -/
theorem admitsFiniteColimits_op_ulift_op_of_isKappaClosed_aleph0
    {A : SSet.{u}} (hA : IsKappaClosed A Cardinal.aleph0.{u}) :
    AdmitsFiniteColimits ((SSet.uliftFunctor.{u + 1, u}).obj A.op).op := by
  let U₀ := SSet.uliftFunctor.{u + 1, u}
  let : A.Quasicategory := hA.quasicategory
  let : (U₀.obj A).Quasicategory := quasicategory_ulift A
  let : A.op.Quasicategory := quasicategory_op
  let : (U₀.obj A.op).Quasicategory := quasicategory_ulift A.op
  let : ((U₀.obj A.op).op).Quasicategory := quasicategory_op
  let eBase : (U₀.obj A.op).op ≅ U₀.obj A := printedPresheafRightFibrationBaseIso A
  refine (admitsFiniteColimits_iff_exists_isInfinityColimit _).2 fun K hK p ↦ ?_
  have hKSmall : FunctorToTypes.Small.{u} K := fun ⟨n⟩ ↦ by
    have : Finite (K _⦋n.len⦌) := inferInstance
    exact small_of_injective (f := fun x ↦ (Finite.equivFin (K _⦋n.len⦌) x : ℕ))
      (fun _ _ h ↦ (Finite.equivFin _).injective (Fin.ext (Nat.cast_inj.1 h)))
  let K₀ : SSet.{u} := FunctorToTypes.shrink.{u} K
  let eK : U₀.obj K₀ ≅ K := simplicialShrinkLiftIso K
  have hK₀Fin : K₀.Finite := by
    have h1 : (U₀.obj K₀).Finite := SSet.finite_of_iso eK.symm
    exact (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K₀).1
      ((LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff.{u, u + 1} K₀
        Cardinal.aleph0.{u}).1
        ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff (U₀.obj K₀)).2 h1))
  have hK₀ : HasCardinalLT K₀.N Cardinal.aleph0.{u} :=
    (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K₀).2 hK₀Fin
  let qMap : U₀.obj K₀ ⟶ U₀.obj A := eK.hom ≫ p ≫ eBase.hom
  let p₀ : K₀ ⟶ A :=
    { app := fun n ↦ ↾fun x ↦ (qMap.app n (ULift.up.{u + 1, u} x)).down
      naturality := fun n m f ↦ by
        ext x
        have hnat := ConcreteCategory.congr_hom (qMap.naturality f) (ULift.up.{u + 1, u} x)
        exact congrArg ULift.down hnat }
  have hp₀ : U₀.map p₀ = eK.hom ≫ p ≫ eBase.hom := by
    ext n ⟨x⟩; rfl
  obtain ⟨c₀, hc₀Base, hc₀Col⟩ := hA.exists_colimitDiagram hK₀ p₀
  let c₀' : simplicialRightCone K₀ ⟶ A := c₀
  let cLift : simplicialRightCone (U₀.obj K₀) ⟶ U₀.obj A := IndAmbient.liftCone.{u, u + 1} c₀'
  have hcLiftCol : IsColimitDiagram cLift :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c₀').2 hc₀Col
  let c : simplicialRightCone K ⟶ (U₀.obj A.op).op :=
    simplicialRightConeFunctor.map eK.inv ≫ cLift ≫ eBase.inv
  have hcBase : simplicialRightConeDiagram.app K ≫ c = p := by
    dsimp only [c, cLift]
    rw [← Category.assoc, ← Category.assoc, ← simplicialRightConeDiagram.naturality eK.inv,
      Functor.id_map, Category.assoc, Category.assoc]
    have hdiag : simplicialRightConeDiagram.app (U₀.obj K₀) ≫ IndAmbient.liftCone.{u, u + 1} c₀' =
        U₀.map (simplicialRightConeDiagram.app K₀ ≫ c₀') :=
      IndAmbient.liftCone_diagram.{u, u + 1} c₀'
    rw [← Category.assoc (simplicialRightConeDiagram.app (U₀.obj K₀)), hdiag,
      show simplicialRightConeDiagram.app K₀ ≫ c₀' = p₀ from hc₀Base, hp₀,
      Category.assoc, Category.assoc, eBase.hom_inv_id, Category.comp_id,
      ← Category.assoc, eK.inv_hom_id]
    exact Category.id_comp p
  have hcCol : IsColimitDiagram c := by
    have h1 : IsColimitDiagram (simplicialRightConeFunctor.map eK.inv ≫ cLift) :=
      (isColimitDiagram_restrict_iff (isCofinal_of_isIso eK.inv) cLift).1 hcLiftCol
    dsimp only [c]
    rw [← Category.assoc]
    exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso eBase.inv) _).2 h1
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c, hcBase⟩, ?_⟩
  rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  exact hcCol

/-- **HTT Corollary 5.3.5.4 at `κ = ℵ₀`**: for any small finitely cocomplete quasicategory
`A : SSet.{u}` (`IsKappaClosed A Cardinal.aleph0.{u}`), the Ind-completion `indObjects A ℵ₀` is
literally equal as a subcomplex of `printedPresheaves A` to
`leftExactFunctors (U₀.obj A.op) spaces.{u}`. -/
theorem indObjects_aleph0_eq_leftExactFunctors {A : SSet.{u}}
    (hA : IsKappaClosed A Cardinal.aleph0.{u}) :
    indObjects A Cardinal.aleph0.{u} =
      leftExactFunctors ((SSet.uliftFunctor.{u + 1, u}).obj A.op) spaces.{u} := by
  let U₀ := SSet.uliftFunctor.{u + 1, u}
  let : A.Quasicategory := hA.quasicategory
  let : A.op.Quasicategory := quasicategory_op
  let : (U₀.obj A.op).Quasicategory := quasicategory_ulift A.op
  have hFin : AdmitsFiniteColimits (U₀.obj A.op).op :=
    admitsFiniteColimits_op_ulift_op_of_isKappaClosed_aleph0 hA
  have hPred : ∀ F : (printedPresheaves A) _⦋0⦌,
      IsIndObject A Cardinal.aleph0.{u} F ↔ IsLeftExact (printedPresheafMap A F) := by
    intro F
    rw [isIndObject_iff_preservesKappaSmallLimits hA F,
      isLeftExact_iff_preservesFiniteLimitDiagrams hFin]
    constructor
    · intro h K _ q hq
      exact h ((hasCardinalLT_aleph0_iff_finite K).2 inferInstance) hq
    · intro h K hK q hq
      let : K.Finite := (hasCardinalLT_aleph0_iff_finite K).1 hK
      exact h K q hq
  ext ⟨n⟩ σ
  exact forall_congr' fun v ↦ hPred _

/-- Every compactly generated `∞`-category `C : SSet.{u + 1}` (`IsCompactlyGeneratedQuasicategory C`)
is categorically equivalent to `leftExactFunctors (U₀.obj A.op) spaces.{u}` for a small finitely
cocomplete quasicategory `A : SSet.{u}`. -/
theorem exists_leftExactFunctors_equivalence_of_isCompactlyGenerated
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsCompactlyGeneratedQuasicategory.{u, u + 1} C) :
    ∃ (A : SSet.{u}) (_ : A.Quasicategory),
      IsKappaClosed A Cardinal.aleph0.{u} ∧
      AdmitsFiniteColimits ((SSet.uliftFunctor.{u + 1, u}).obj A.op).op ∧
      ∃ e : (leftExactFunctors ((SSet.uliftFunctor.{u + 1, u}).obj A.op) spaces.{u} :
          SSet.{u + 1}) ⟶ C,
        categoricalEquivalences e := by
  have hCG : CompactlyGeneratedLocalization.IsKappaCompactlyGenerated.{u} C Cardinal.aleph0.{u} :=
    (CompactlyGeneratedLocalization.isKappaCompactlyGenerated_iff_isKappaCompactlyGeneratedQuasicategory
      C Cardinal.isRegular_aleph0).2 hC
  obtain ⟨A, hA_qc, hA_cl, eInd, heInd⟩ :=
    (CompactlyGeneratedLocalization.isKappaCompactlyGenerated_iff_exists_isKappaClosed_indObjects
      Cardinal.isRegular_aleph0).1 hCG
  have hEq := indObjects_aleph0_eq_leftExactFunctors hA_cl
  let iso : (leftExactFunctors ((SSet.uliftFunctor.{u + 1, u}).obj A.op) spaces.{u} :
      SSet.{u + 1}) ≅ (indObjects A Cardinal.aleph0.{u} : SSet.{u + 1}) :=
    Subcomplex.eqToIso hEq.symm
  exact ⟨A, hA_qc, hA_cl, admitsFiniteColimits_op_ulift_op_of_isKappaClosed_aleph0 hA_cl,
    iso.hom ≫ eInd,
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso iso.hom) heInd⟩

end EquivalenceAndCompactGen

/-! ### Section 5: Unconditional Compact-Coefficient `Shv(-; C)` Proper Base Change -/

section CompactCoefficientBaseChange

/-- **General left-exact-functor coefficient extension of proper base change (`@Yonoha`'s
`#3917#issuecomment-8019760171`).**
For any `u`-small pullback square of spaces with `T35Space X`, proper `p : C(X, Y)`, and arbitrary
continuous `q : C(Y', Y)`, and any quasicategory `D : SSet.{u + 1}` admitting finite limits, the
direct-image square on `Shv(-; Fun^lex(D, spaces.{u}))` is unconditionally left adjointable. -/
theorem isLeftAdjointableSquare_sheafDirectImage_leftExactFunctors_spaces_of_t35Space_small
    {X' X Y' Y : Type (u + 1)}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [Small.{u} X'] [Small.{u} X] [Small.{u} Y'] [Small.{u} Y]
    [T35Space X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hComm : ∀ x', p (q' x') = q (p' x'))
    (hEmb : Topology.IsEmbedding (fun x' : X' ↦ (q' x', p' x')))
    (hSurj : ∀ (x : X) (y' : Y'), p x = q y' → ∃ x' : X', q' x' = x ∧ p' x' = y')
    (D : SSet.{u + 1}) [D.Quasicategory] (hD : AdmitsFiniteColimits D.op) :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (leftExactFunctors D spaces.{u} : SSet.{u + 1}) hComm)) := by
  let E := spaces.{u}
  have hE : AdmitsFiniteColimits E.op := admitsFiniteColimits_op_spaces
  have hLimX' : AdmitsCoveringSieveLimits X' E := admitsCoveringSieveLimits_spaces_of_small X'
  have hLimX : AdmitsCoveringSieveLimits X E := admitsCoveringSieveLimits_spaces_of_small X
  have hLimY' : AdmitsCoveringSieveLimits Y' E := admitsCoveringSieveLimits_spaces_of_small Y'
  have hLimY : AdmitsCoveringSieveLimits Y E := admitsCoveringSieveLimits_spaces_of_small Y
  let : (leftExactFunctors D E : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (sheavesOfSpace X' (leftExactFunctors D E : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (sheavesOfSpace X (leftExactFunctors D E : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (sheavesOfSpace Y' (leftExactFunctors D E : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (sheavesOfSpace Y (leftExactFunctors D E : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (sheavesOfSpace X' E : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (sheavesOfSpace X E : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (sheavesOfSpace Y' E : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (sheavesOfSpace Y E : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (leftExactFunctors D (sheavesOfSpace X' E : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (leftExactFunctors D (sheavesOfSpace X E : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (leftExactFunctors D (sheavesOfSpace Y' E : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (leftExactFunctors D (sheavesOfSpace Y E : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  -- Step 1: Unconditional HTT Corollary 7.3.1.18 for `spaces.{u}`.
  have hSpacesAdj : IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square E hComm)) :=
    isLeftAdjointableSquare_sheafDirectImage_of_t35Space_small hp hComm hEmb hSurj
  -- Step 2: Pointwise left adjointability on `leftExactFunctors D (Shv(-; spaces.{u}))`.
  have hLexAdj := isLeftAdjointableSquare_leftExactPostcompose D
    (isLeftExact_sheafDirectImage p' hE) (isLeftExact_sheafDirectImage q' hE)
    (isLeftExact_sheafDirectImage p hE) (isLeftExact_sheafDirectImage q hE)
    (sheafGeometricMorphism q).leftExact (sheafGeometricMorphism q').leftExact
    (sheafDirectImage_square E hComm)
    (sheafGeometricMorphism q).adjunction (sheafGeometricMorphism q').adjunction
    hSpacesAdj
  -- Step 3: Transport back along `sheafLeftExactCurryingIso.inv`!
  let eX' := sheafLeftExactCurryingIso X' D E hD hE hLimX'
  let eX := sheafLeftExactCurryingIso X D E hD hE hLimX
  let eY' := sheafLeftExactCurryingIso Y' D E hD hE hLimY'
  let eY := sheafLeftExactCurryingIso Y D E hD hE hLimY
  have hInvNat {T₁ T₂ : Type (u + 1)} [TopologicalSpace T₁] [TopologicalSpace T₂]
      (f : C(T₁, T₂)) (hL₁ : AdmitsCoveringSieveLimits T₁ E) (hL₂ : AdmitsCoveringSieveLimits T₂ E) :
      leftExactPostcompose D (sheafDirectImage f E) (isLeftExact_sheafDirectImage f hE) ≫
          (sheafLeftExactCurryingIso T₂ D E hD hE hL₂).inv =
        (sheafLeftExactCurryingIso T₁ D E hD hE hL₁).inv ≫
          sheafDirectImage f (leftExactFunctors D E : SSet.{u + 1}) := by
    rw [Iso.comp_inv_eq, Category.assoc,
      sheafDirectImage_sheafLeftExactCurryingIso f D E hD hE hL₁ hL₂,
      Iso.inv_hom_id_assoc]
  exact isLeftAdjointableSquare_of_categoricalEquivalence_cube
    (categoricalEquivalences.of_isIso eX'.inv) (categoricalEquivalences.of_isIso eX.inv)
    (categoricalEquivalences.of_isIso eY'.inv) (categoricalEquivalences.of_isIso eY.inv)
    _ (sheafDirectImage_square (leftExactFunctors D E : SSet.{u + 1}) hComm)
    (hInvNat p' hLimX' hLimY') (hInvNat p hLimX hLimY)
    (hInvNat q' hLimX' hLimX) (hInvNat q hLimY' hLimY)
    hLexAdj

/-- **HTT Remark 7.3.1.19 — Unconditional proper base change for `Shv(-; C)` with compactly
generated coefficients `C` (`u`-small `T35Space` form).**
For every compactly generated `∞`-category `C : SSet.{u + 1}` (`IsCompactlyGeneratedQuasicategory C`),
every `u`-small pullback square of spaces with `T35Space X`, proper `p : C(X, Y)`, and arbitrary
continuous `q : C(Y', Y)`, the direct-image square on `Shv(-; C)` is left adjointable. -/
theorem isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_t35Space_small
    {X' X Y' Y : Type (u + 1)}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [Small.{u} X'] [Small.{u} X] [Small.{u} Y'] [Small.{u} Y]
    [T35Space X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hComm : ∀ x', p (q' x') = q (p' x'))
    (hEmb : Topology.IsEmbedding (fun x' : X' ↦ (q' x', p' x')))
    (hSurj : ∀ (x : X) (y' : Y'), p x = q y' → ∃ x' : X', q' x' = x ∧ p' x' = y')
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsCompactlyGeneratedQuasicategory.{u, u + 1} C) :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square C hComm)) := by
  obtain ⟨A, hA_qc, _, hFinA, e, he⟩ := exists_leftExactFunctors_equivalence_of_isCompactlyGenerated hC
  let : A.op.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{u + 1, u}).obj A.op).Quasicategory := quasicategory_ulift A.op
  let : (leftExactFunctors ((SSet.uliftFunctor.{u + 1, u}).obj A.op) spaces.{u} :
      SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  exact isLeftAdjointableSquare_sheafDirectImage_of_categoricalEquivalence hComm e he
    (isLeftAdjointableSquare_sheafDirectImage_leftExactFunctors_spaces_of_t35Space_small
      hp hComm hEmb hSurj ((SSet.uliftFunctor.{u + 1, u}).obj A.op) hFinA)

/-- **HTT Remark 7.3.1.19 — Compactly generated `Shv(-; C)` proper base change (`u`-small `T35Space`,
`TopCat.IsPullback` form).** -/
theorem isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_isPullback_t35Space_small
    {X' X Y' Y : Type (u + 1)}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [Small.{u} X'] [Small.{u} X] [Small.{u} Y'] [Small.{u} Y]
    [T35Space X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsCompactlyGeneratedQuasicategory.{u, u + 1} C) :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square C
      (isPullback_topCat_data hPB).1)) :=
  let ⟨hComm, hEmb, hSurj⟩ := isPullback_topCat_data hPB
  isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_t35Space_small
    hp hComm hEmb hSurj hC

/-- **HTT Remark 7.3.1.19 — Compactly generated `Shv(-; C)` proper base change (`Type u`,
locally compact Hausdorff `X`, `TopCat.IsPullback` form).** -/
theorem isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_isPullback
    {X' X Y' Y : Type u}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsCompactlyGeneratedQuasicategory.{u, u + 1} C) :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{u, u + 1} p) (i := uliftContinuousMap.{u, u + 1} q)
      (p' := uliftContinuousMap.{u, u + 1} p') (i' := uliftContinuousMap.{u, u + 1} q')
      C fun w ↦ congrArg ULift.up ((isPullback_topCat_data hPB).1 w.down))) := by
  obtain ⟨hComm, hEmb, hSurj⟩ := isPullback_topCat_data hPB
  have : T35Space X := t35Space_of_locallyCompact_t2
  have : T35Space (ULift.{u + 1, u} X) := Homeomorph.ulift.isEmbedding.t35Space
  have hEmbLift : Topology.IsEmbedding
      (fun x' : ULift.{u + 1} X' ↦
        (uliftContinuousMap.{u, u + 1} q' x', uliftContinuousMap.{u, u + 1} p' x')) := by
    let eProd : ULift.{u + 1} X × ULift.{u + 1} Y' ≃ₜ X × Y' :=
      Homeomorph.prodCongr Homeomorph.ulift Homeomorph.ulift
    have hEq : (fun x' : ULift.{u + 1} X' ↦
        (uliftContinuousMap.{u, u + 1} q' x', uliftContinuousMap.{u, u + 1} p' x')) =
        eProd.symm ∘ (fun x' : X' ↦ (q' x', p' x')) ∘ Homeomorph.ulift := rfl
    rw [hEq]
    exact eProd.symm.isEmbedding.comp (hEmb.comp Homeomorph.ulift.isEmbedding)
  exact isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_t35Space_small
    (p := uliftContinuousMap.{u, u + 1} p) (q := uliftContinuousMap.{u, u + 1} q)
    (p' := uliftContinuousMap.{u, u + 1} p') (q' := uliftContinuousMap.{u, u + 1} q')
    (isProperMap_uliftContinuousMap hp)
    (fun w ↦ congrArg ULift.up (hComm w.down))
    hEmbLift
    (fun x y' hxy ↦
      (hSurj x.down y'.down (congrArg ULift.down hxy)).elim fun x' hx' ↦
        ⟨ULift.up x', congrArg ULift.up hx'.1, congrArg ULift.up hx'.2⟩)
    hC

/-- **HTT Remark 7.3.1.19 — Compactly generated `Shv(-; C)` proper base change (`Type u`,
`IsUniversallyClosed` form, HTT Definition 7.3.1.14).** -/
theorem isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_isUniversallyClosed
    {X' X Y' Y : Type u}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsUniversallyClosed (TopCat.ofHom p))
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsCompactlyGeneratedQuasicategory.{u, u + 1} C) :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{u, u + 1} p) (i := uliftContinuousMap.{u, u + 1} q)
      (p' := uliftContinuousMap.{u, u + 1} p') (i' := uliftContinuousMap.{u, u + 1} q')
      C fun w ↦ congrArg ULift.up ((isPullback_topCat_data hPB).1 w.down))) :=
  isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_isPullback
    ((isUniversallyClosed_iff_isProperMap (TopCat.ofHom p)).1 hp) hPB hC

/-- **HTT Remark 7.3.1.19 — Compactly generated `Shv(-; C)` proper base change on
`PullbackSpace p q`.** -/
theorem isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_pullbackSpace
    {X Y' Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X]
    (p : C(X, Y)) (q : C(Y', Y)) (hp : IsProperMap p)
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsCompactlyGeneratedQuasicategory.{u, u + 1} C) :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{u, u + 1} p) (i := uliftContinuousMap.{u, u + 1} q)
      (p' := uliftContinuousMap.{u, u + 1} (pullbackFst p q))
      (i' := uliftContinuousMap.{u, u + 1} (pullbackSnd p q))
      C fun w ↦ congrArg ULift.up (pullbackSpace_comm p q w.down))) :=
  isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_isPullback
    hp (isPullback_pullbackSpace p q).flip hC

/-- **Unconditional full-subcategory descent for compactly generated `Shv(-; C)` proper base
change.** Given any family of full subcategories of `hShv(-; C)` (such as `D^+(-)` once mounted for
`C = D(ℤ)`) preserved by the direct images and chosen homotopy-category inverse-image left adjoints,
the induced square on those full subcategories is unconditionally left adjointable for arbitrary
continuous base maps `q : C(Y', Y)`. -/
theorem compactlyGenerated_fullSubcategory_baseChange_of_t35Space_small
    {X' X Y' Y : Type (u + 1)}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [Small.{u} X'] [Small.{u} X] [Small.{u} Y'] [Small.{u} Y]
    [T35Space X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hComm : ∀ x', p (q' x') = q (p' x'))
    (hEmb : Topology.IsEmbedding (fun x' : X' ↦ (q' x', p' x')))
    (hSurj : ∀ (x : X) (y' : Y'), p x = q y' → ∃ x' : X', q' x' = x ∧ p' x' = y')
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsCompactlyGeneratedQuasicategory.{u, u + 1} C)
    {qL : (sheavesOfSpace Y C : SSet.{u + 1}).HomotopyCategory ⥤
      (sheavesOfSpace Y' C : SSet.{u + 1}).HomotopyCategory}
    {q'L : (sheavesOfSpace X C : SSet.{u + 1}).HomotopyCategory ⥤
      (sheavesOfSpace X' C : SSet.{u + 1}).HomotopyCategory}
    (adjQ : qL ⊣ mapHomotopyCategory (sheafDirectImage q C))
    (adjQ' : q'L ⊣ mapHomotopyCategory (sheafDirectImage q' C))
    (PX' : ObjectProperty (sheavesOfSpace X' C : SSet.{u + 1}).HomotopyCategory)
    (PX : ObjectProperty (sheavesOfSpace X C : SSet.{u + 1}).HomotopyCategory)
    (PY' : ObjectProperty (sheavesOfSpace Y' C : SSet.{u + 1}).HomotopyCategory)
    (PY : ObjectProperty (sheavesOfSpace Y C : SSet.{u + 1}).HomotopyCategory)
    (hp'P : ∀ x, PX' x → PY' ((mapHomotopyCategory (sheafDirectImage p' C)).obj x))
    (hq'P : ∀ x, PX' x → PX ((mapHomotopyCategory (sheafDirectImage q' C)).obj x))
    (hpP : ∀ x, PX x → PY ((mapHomotopyCategory (sheafDirectImage p C)).obj x))
    (hqP : ∀ x, PY' x → PY ((mapHomotopyCategory (sheafDirectImage q C)).obj x))
    (hqLP : ∀ x, PY x → PY' (qL.obj x))
    (hq'LP : ∀ x, PX x → PX' (q'L.obj x)) :
    let η := strictSquareIso (sheafDirectImage_square C hComm)
    IsLeftAdjointable
      (NatIso.ofComponents
        (fun x : PX'.FullSubcategory ↦ ObjectProperty.isoMk PY (η.app x.obj))
        (fun f ↦ by
          ext
          exact η.hom.naturality f.hom) :
        PX.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage q' C))
            (fun x ↦ hq'P x.obj x.property) ⋙
          PY.lift (PX.ι ⋙ mapHomotopyCategory (sheafDirectImage p C))
            (fun x ↦ hpP x.obj x.property) ≅
        PY'.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage p' C))
            (fun x ↦ hp'P x.obj x.property) ⋙
          PY.lift (PY'.ι ⋙ mapHomotopyCategory (sheafDirectImage q C))
            (fun x ↦ hqP x.obj x.property)) :=
  isLeftAdjointable_fullSubcategory adjQ adjQ' (strictSquareIso (sheafDirectImage_square C hComm))
    (isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_t35Space_small
      hp hComm hEmb hSurj hC)
    PX' PX PY' PY hp'P hq'P hpP hqP hqLP hq'LP

end CompactCoefficientBaseChange

end

end HigherToposTheory.ClassicalProperBaseChangeUnconditional

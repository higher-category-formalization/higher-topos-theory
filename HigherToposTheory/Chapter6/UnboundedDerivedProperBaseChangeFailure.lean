module

public import HigherToposTheory.Chapter7.NonHypercompleteCoherentSpace
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.EnoughInjectives
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.PUnit
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Topology.UnitInterval

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks

/-!
# Failure of proper base change in the unbounded derived category of abelian sheaves

This module formalizes core constructions and the failure of proper base change in Spaltenstein's
unbounded derived category of complexes of abelian sheaves, toward
[HTT Remark 6.5.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=700)
(April 9, 2017, PDF p. 700, printed pp. 682–683).

In Remark 6.5.4.3, Lurie observes that in Spaltenstein's unbounded derived category
`D(Shv_Ab(X))` (obtained by localizing `ℤ`-indexed cochain complexes of abelian sheaves at all
quasi-isomorphisms, analogously to passing from an `∞`-topos `𝒳` to its hypercompletion `𝒳^∧`),
basic functors extend to unbounded complexes, yet classical theorems do not all extend: in
particular, the proper base change theorem fails.

## Main constructions and results

1. **Exact derived pullback and K-injective derived pushforward**:
   - `pullbackStalkNatIso`: natural stalk isomorphism `(f^* F)_x ≅ F_{f(x)}` for sheaves of
     abelian groups along any continuous map `f : X ⟶ Y`.
   - `derivedPullback f`: exact derived pullback `f^* : D(Shv_Ab(Y)) ⥤ D(Shv_Ab(X))` induced by
     `TopCat.Sheaf.pullback AddCommGrpCat.{u} f`, with composition isomorphism
     `derivedPullbackCompIso`.
   - `isKInjective_of_rightAdjoint`, `isKInjective_pushforward`, `isKInjective_pi`: preservation
     of K-injectivity by right adjoints to exact functors, by sheaf pushforward `f_*`, and by
     arbitrary products of complexes.
   - `derivedHomEquiv_of_isKInjective`, `rightAdjointObjIsoOfIsKInjective`: for every
     K-injective complex `J` on `X`, `Q(f_* J)` unconditionally represents the pointwise derived
     pushforward `Rf_*(Q(J))` and agrees with `Rf.obj (Q.obj J)` for every global right adjoint
     `derivedPullback f ⊣ Rf`.
   - `derivedBaseChangeMate`: the canonical proper base change mate transformation
     `Rπ ⋙ ψ^* ⟶ ψ'^* ⋙ Rπ'` associated to any commutative square `ψ' ≫ π = π' ≫ ψ` and
     adjunctions `π^* ⊣ Rπ`, `π'^* ⊣ Rπ'`.

2. **Explicit unbounded K-injective counterexample on `S^ℕ × [0, 1] ⟶ [0, 1]`**:
   Let `S = ThreePointSpace` and `S^ℕ = ThreePointSpace.Sequences` be the compact coherent
   locally compact space of HTT Counterexample 6.5.4.5. On the Cartesian proper base change square
   `S^ℕ × {0} ↪ S^ℕ × [0, 1] ⟶ [0, 1] ↩ {0}` (`isPullback_square`, `isProperMap_projMap`,
   `isProperMap_fiberProj`, `isClosedEmbedding_zeroIncl`, `isClosedEmbedding_fiberIncl`), we
   construct finite bounded complexes `stageComplex m` of injective skyscraper sheaves on `S^m`
   supported in degrees `[0, m]`, push them forward to heights `1 / (m + 1)`, shift by `[m]`, and
   form their unbounded-below product `counterexampleComplex := ∏_m (e_m)_* K_m[m]`:
   - `instIsKInjective_counterexampleComplex` and `instInjective_counterexampleComplex_X`: every
     term is an injective abelian sheaf and the complex is K-injective.
   - `acyclic_pullback_fiberIncl_counterexampleComplex` and
     `isZero_derivedPullback_fiberIncl_counterexampleComplex`: pulling back along
     `ψ' : S^ℕ ↪ S^ℕ × [0, 1]` yields an acyclic complex (`IsZero` in `D(Shv_Ab(S^ℕ))`).
   - `not_exactAt_zero_stalk_pushforward_projMap_counterexampleComplex` and
     `not_isZero_derivedPullback_zeroIncl_pushforward_counterexampleComplex`: the stalk of
     `π_* counterexampleComplex` at `0 ∈ [0, 1]` has non-vanishing `H⁰`, so
     `ψ^* (Q(π_* counterexampleComplex))` is nonzero in `D(Shv_Ab(*))`.
   - `isEmpty_iso_derivedPullback_zeroIncl_pushforward_zero`: unconditionally (without assuming
     global existence of `Rπ_*`), the pointwise derived pushforward sides are not isomorphic.
   - `not_isIso_derivedBaseChangeMate_app_counterexampleComplex`,
     `not_isIso_derivedBaseChangeMate`, and `isEmpty_iso_derivedBaseChange_sides`: for every pair
     of global right adjoints `π^* ⊣ Rπ` and `π'^* ⊣ Rπ'`, the proper base change mate fails to
     be an isomorphism at `Q(counterexampleComplex)`.

3. **Positive bounded-below contrasts**:
   - Every individual stage `shiftedStageComplex m` is bounded below (`IsStrictlyGE (-m)`) and
     satisfies proper base change on the same square (`isIso_derivedBaseChangeMate_shiftedStage`),
     with both sides zero.
   - For every point `s : ThreePointSpace.Sequences` and injective abelian group `A`, the
     degree-`0` skyscraper complex `fiberSkyscraper s A` at `(s, 0)` is bounded below and
     K-injective, with both sides canonically isomorphic to `(DerivedCategory.singleFunctor _ 0).obj
     (_root_.skyscraperSheaf PUnit.unit A)` (`iso_derivedBaseChange_sides_fiberSkyscraper`), which
     is nonzero whenever `¬ IsZero A` (`not_isZero_single_pointSkyscraper`).

## Attribution

The abelian-sheaf stalk comparison route (`stalkComparison`, `stalkPushforward_natural`,
`isIso_stalkComparison`, `pullbackStalkNatIso`, and the counit stalk-triangle step in
`isIso_pullbackPushforward_counit_of_isInducing`) adapts the set-valued sheaf-pullback stalk
comparison pattern from `HigherToposTheory/Chapter7/SpectralQuotientSheafDescent.lean`
(itself adapted from [Yonoha's unit/counit draft on Hub #4079](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4079#issuecomment-8029503534),
§1–2) from `Type u` to `AddCommGrpCat.{u}`.

## Scope note

This module keeps `docs/ledger.csv` row `6.5.4.3` at `planned`:
- Spaltenstein's general K-injective resolution existence theorem (constructing global right
  adjoints `Rf_*` on all unbounded complexes of abelian sheaves) is not proved here; our failure
  theorems hold unconditionally at the K-injective pointwise derived pushforward and universally
  for every choice of global right adjoints `π^* ⊣ Rπ`, `π'^* ⊣ Rπ'`.
- Our explicit counterexample lives on the compact locally compact coherent space
  `ThreePointSpace.Sequences × [0, 1]` (non-Hausdorff) rather than on the compact Hausdorff
  Hilbert cube `Q × [0, 1]` mentioned parenthetically as an adaptation of Counterexample 6.5.4.2.
- The remark's closing reference to rectifying the failure via weaker descent conditions in [51]
  is an external forward reference outside HTT.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TopologicalSpace Topology TopCat
open scoped ZeroObject

universe u v w w₁ w₂

namespace HigherToposTheory
namespace UnboundedDerivedProperBaseChange

noncomputable section

/-! ### Section 1: Exact derived pullback, stalks, and K-injective derived pushforward -/

section PullbackAndKInjectives

private def shortComplexMapHomologicalIso {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [HasZeroMorphisms C₁] [HasZeroMorphisms C₂]
    (F : C₁ ⥤ C₂) [F.PreservesZeroMorphisms]
    (K : CochainComplex C₁ ℤ) (k : ℤ) :
    (((F.mapHomologicalComplex (.up ℤ)).obj K).sc k) ≅ (K.sc k).map F :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp)

/-- Canonical stalk comparison `F_{f x} ⟶ (f^* F)_x` induced by the unit of `f^* ⊣ f_*`. -/
@[expose] def stalkComparison {X Y : TopCat.{u}} (f : X ⟶ Y) (F : Y.Sheaf AddCommGrpCat.{u})
    (x : X) :
    F.presheaf.stalk (f x) ⟶ ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F).presheaf.stalk x :=
  (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
    ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app F).hom ≫
  ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F).presheaf.stalkPushforward AddCommGrpCat.{u} f x

set_option backward.isDefEq.respectTransparency false in
private theorem stalkPushforward_natural {X Y : TopCat.{u}} (f : X ⟶ Y)
    {P Q : X.Presheaf AddCommGrpCat.{u}} (α : P ⟶ Q) (x : X) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
      ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map α) ≫
      Q.stalkPushforward AddCommGrpCat.{u} f x =
    P.stalkPushforward AddCommGrpCat.{u} f x ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map α := by
  apply ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).obj P).stalk_hom_ext
  intro U hU
  erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc, TopCat.Presheaf.stalkPushforward_germ,
    TopCat.Presheaf.stalkPushforward_germ_assoc, TopCat.Presheaf.stalkFunctor_map_germ]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem isIso_stalkComparison {X Y : TopCat.{u}} (f : X ⟶ Y)
    (F : Y.Sheaf AddCommGrpCat.{u}) (x : X) :
    IsIso (stalkComparison f F x) := by
  let α := (TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} f).hom.app F
  let adjC := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (Opens.map f) AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  have hu := congrArg (fun b ↦ b.hom)
    (Adjunction.unit_leftAdjointUniq_hom_app
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f) adjC F)
  change ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app F).hom ≫
      (TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map α.hom =
    (adjC.unit.app F).hom at hu
  have hunitC : (adjC.unit.app F).hom =
      (TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app F.presheaf ≫
        (TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
            ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj F.presheaf)) := by
    have h := Adjunction.map_restrictFullyFaithful_unit_app
      (((Opens.map f).op.lanAdjunction AddCommGrpCat.{u}).comp
        (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
      (fullyFaithfulSheafToPresheaf _ _) (Functor.FullyFaithful.id _)
      (L := Functor.sheafPullbackConstruction.sheafPullback (Opens.map f) AddCommGrpCat.{u}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))
      (R := (Opens.map f).sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))
      (Iso.refl _) (Iso.refl _) F
    simp [Adjunction.comp_unit_app, sheafificationAdjunction_unit_app] at h
    exact h
  have hc : stalkComparison f F x ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map α.hom =
      (TopCat.Presheaf.stalkPullbackIso AddCommGrpCat.{u} f F.presheaf x).hom ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
            ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj F.presheaf)) := by
    unfold stalkComparison
    rw [Category.assoc, ← stalkPushforward_natural f α.hom x, ← Category.assoc,
      ← Functor.map_comp, hu, hunitC, Functor.map_comp, Category.assoc]
    erw [stalkPushforward_natural f]
    rfl
  have h1 : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj F.presheaf))) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} _
  have h2 : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map α.hom) := by
    change IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).map α))
    infer_instance
  have hcomp : IsIso (stalkComparison f F x ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map α.hom) := by
    rw [hc]; infer_instance
  exact IsIso.of_isIso_comp_right (stalkComparison f F x)
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map α.hom)

set_option backward.isDefEq.respectTransparency false in
/-- Natural stalk isomorphism `(f^* F)_x ≅ F_{f(x)}` for abelian sheaves along any continuous
map `f : X ⟶ Y`. -/
def pullbackStalkNatIso {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X) :
    TopCat.Sheaf.forget AddCommGrpCat.{u} Y ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x) ≅
    TopCat.Sheaf.pullback AddCommGrpCat.{u} f ⋙
      TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x :=
  NatIso.ofComponents
    (fun F ↦ @asIso _ _ _ _ _ (isIso_stalkComparison f F x))
    (fun {F G} α ↦ by
      change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map α.hom ≫
          stalkComparison f G x =
        stalkComparison f F x ≫
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
            ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).map α).hom
      unfold stalkComparison
      rw [Category.assoc, ← stalkPushforward_natural f, ← Category.assoc, ← Category.assoc,
        ← Functor.map_comp, ← Functor.map_comp]
      congr 2
      have hnat := congrArg (fun t ↦ t.hom)
        ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.naturality α)
      exact hnat)

instance instAdditive_sheafPushforward {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : TopCat.of X ⟶ TopCat.of Y) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).Additive where
  map_add {F G α β} := by
    ext U x
    rfl

instance instAdditive_sheafPullback {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : TopCat.of X ⟶ TopCat.of Y) :
    (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).Additive where
  map_add {F G α β} := by
    let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f
    apply (adj.homEquiv F ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj G)).injective
    have hnat (γ : F ⟶ G) :
        adj.homEquiv F ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj G)
          ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).map γ) =
        γ ≫ adj.unit.app G := by
      rw [Adjunction.homEquiv_unit]
      exact (adj.unit.naturality γ).symm
    rw [hnat (α + β), Adjunction.homEquiv_unit, Functor.map_add, Preadditive.comp_add,
      Preadditive.add_comp, ← Adjunction.homEquiv_unit, ← Adjunction.homEquiv_unit,
      hnat α, hnat β]

set_option backward.isDefEq.respectTransparency false in
instance instAdditive_sheafStalk {X : Type u} [TopologicalSpace X] (x : TopCat.of X) :
    (TopCat.Sheaf.forget AddCommGrpCat.{u} (TopCat.of X) ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).Additive where
  map_add {F G α β} := by
    apply F.presheaf.stalk_hom_ext
    intro U hx
    erw [Preadditive.comp_add, TopCat.Presheaf.stalkFunctor_map_germ,
      TopCat.Presheaf.stalkFunctor_map_germ, TopCat.Presheaf.stalkFunctor_map_germ,
      ← Preadditive.add_comp]
    rfl

instance instPreservesFiniteLimits_sheafStalk {X : Type u} [TopologicalSpace X] (x : TopCat.of X) :
    Limits.PreservesFiniteLimits
      (TopCat.Sheaf.forget AddCommGrpCat.{u} (TopCat.of X) ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) := by
  have h : Limits.PreservesFiniteLimits
      (TopCat.Sheaf.forget AddCommGrpCat.{u} (TopCat.of X) ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) ∧
      Limits.PreservesFiniteColimits
      (TopCat.Sheaf.forget AddCommGrpCat.{u} (TopCat.of X) ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) :=
    ((TopCat.Sheaf.forget AddCommGrpCat.{u} (TopCat.of X) ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).exact_tfae.out 2 4).mp
      fun S hS ↦ (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS x
  exact h.1

instance instPreservesFiniteColimits_sheafPullback
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : TopCat.of X ⟶ TopCat.of Y) :
    Limits.PreservesFiniteColimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) := by
  have h : Limits.PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) ∧
      Limits.PreservesFiniteColimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) :=
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).exact_tfae.out 2 4).mp fun S hS ↦ by
      rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
      intro x
      have h1 := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS (f x)
      exact ShortComplex.exact_of_iso (ShortComplex.mapNatIso S (pullbackStalkNatIso f x)) h1
  exact h.2

instance instPreservesFiniteLimits_sheafPullback
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : TopCat.of X ⟶ TopCat.of Y) :
    Limits.PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) := by
  have h : Limits.PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) ∧
      Limits.PreservesFiniteColimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) :=
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).exact_tfae.out 2 4).mp fun S hS ↦ by
      rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
      intro x
      have h1 := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS (f x)
      exact ShortComplex.exact_of_iso (ShortComplex.mapNatIso S (pullbackStalkNatIso f x)) h1
  exact h.1

set_option backward.isDefEq.respectTransparency false in
/-- Exactness of a pulled-back cochain complex of abelian sheaves is checked on stalks at the
image points `f x`. -/
theorem exactAt_pullback_iff {X Y : TopCat.{u}} (f : X ⟶ Y)
    (K : CochainComplex (Y.Sheaf AddCommGrpCat.{u}) ℤ) (k : ℤ) :
    (((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj K).ExactAt k ↔
      ∀ x : X,
        (((TopCat.Sheaf.forget AddCommGrpCat.{u} Y ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).mapHomologicalComplex
            (.up ℤ)).obj K).ExactAt k := by
  change ((((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).mapHomologicalComplex
    (.up ℤ)).obj K).sc k).Exact ↔ _
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  refine forall_congr' fun x ↦ ?_
  have h1 : ((((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).mapHomologicalComplex
      (.up ℤ)).obj K).sc k).map
      (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) ≅
    (K.sc k).map (TopCat.Sheaf.pullback AddCommGrpCat.{u} f ⋙
      TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by rfl)
      (by rfl)
  have h2 : (K.sc k).map (TopCat.Sheaf.forget AddCommGrpCat.{u} Y ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)) ≅
    (K.sc k).map (TopCat.Sheaf.pullback AddCommGrpCat.{u} f ⋙
      TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) :=
    ShortComplex.mapNatIso (K.sc k) (pullbackStalkNatIso f x)
  have h3 : ((((TopCat.Sheaf.forget AddCommGrpCat.{u} Y ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).mapHomologicalComplex
        (.up ℤ)).obj K).sc k) ≅
    (K.sc k).map (TopCat.Sheaf.forget AddCommGrpCat.{u} Y ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)) :=
    shortComplexMapHomologicalIso _ K k
  exact ⟨fun h ↦ ShortComplex.exact_of_iso (h1 ≪≫ h2.symm ≪≫ h3.symm) h,
    fun h ↦ ShortComplex.exact_of_iso (h3 ≪≫ h2 ≪≫ h1.symm) h⟩

/-- The exact derived pullback functor `f^* : D(Shv_Ab(Y)) ⥤ D(Shv_Ab(X))` in Spaltenstein's
unbounded derived category of abelian sheaves. -/
abbrev derivedPullback {X Y : TopCat.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{w₁} (Y.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (X.Sheaf AddCommGrpCat.{u})] :
    DerivedCategory (Y.Sheaf AddCommGrpCat.{u}) ⥤ DerivedCategory (X.Sheaf AddCommGrpCat.{u}) :=
  (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).mapDerivedCategory

/-- Composition isomorphism `(f ≫ g)^* ≅ g^* ⋙ f^*` on abelian sheaves. -/
def sheafPullbackCompIso {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    TopCat.Sheaf.pullback AddCommGrpCat.{u} (f ≫ g) ≅
      TopCat.Sheaf.pullback AddCommGrpCat.{u} g ⋙
        TopCat.Sheaf.pullback AddCommGrpCat.{u} f :=
  Adjunction.leftAdjointUniq
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (f ≫ g))
    ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f))

/-- Functoriality of `Functor.mapDerivedCategory` on natural isomorphisms of exact functors. -/
def mapDerivedCategoryNatIso {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Abelian C₁] [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    {F G : C₁ ⥤ C₂} [F.Additive] [G.Additive]
    [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G]
    (e : F ≅ G) : F.mapDerivedCategory ≅ G.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (.up ℤ))
    (F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (G.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    F.mapDerivedCategory G.mapDerivedCategory
    (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ)) DerivedCategory.Q)

/-- Composition isomorphism `derivedPullback (f ≫ g) ≅ derivedPullback g ⋙ derivedPullback f`
on unbounded derived categories. -/
def derivedPullbackCompIso {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [HasDerivedCategory.{w₁} (Z.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (Y.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w} (X.Sheaf AddCommGrpCat.{u})] :
    derivedPullback (f ≫ g) ≅ derivedPullback g ⋙ derivedPullback f :=
  mapDerivedCategoryNatIso (sheafPullbackCompIso f g) ≪≫
    (Functor.mapDerivedCategoryCompIso
      (TopCat.Sheaf.pullback AddCommGrpCat.{u} g)
      (TopCat.Sheaf.pullback AddCommGrpCat.{u} f)).symm

/-- Square isomorphism `π'^* ∘ ψ^* ≅ ψ'^* ∘ π^*` on derived categories for a commutative square
`ψ' ≫ π = π' ≫ ψ`. -/
def derivedPullbackSquareIso {X Y X' S' : TopCat.{u}}
    {ψ' : X' ⟶ X} {π' : X' ⟶ S'} {π : X ⟶ Y} {ψ : S' ⟶ Y}
    (hcomm : ψ' ≫ π = π' ≫ ψ)
    [HasDerivedCategory.{w₁} (Y.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (X.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w} (S'.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{v} (X'.Sheaf AddCommGrpCat.{u})] :
    derivedPullback ψ ⋙ derivedPullback π' ≅
      derivedPullback π ⋙ derivedPullback ψ' :=
  (derivedPullbackCompIso π' ψ).symm ≪≫
    mapDerivedCategoryNatIso
      (eqToIso (congrArg (TopCat.Sheaf.pullback AddCommGrpCat.{u}) hcomm.symm)) ≪≫
    derivedPullbackCompIso ψ' π

/-- The canonical proper base change mate transformation
`Rπ ⋙ ψ^* ⟶ ψ'^* ⋙ Rπ'` (i.e. `ψ^* Rπ_* ⟶ Rπ'_* ψ'^*`) for any commutative square
`ψ' ≫ π = π' ≫ ψ` and any adjunctions `π^* ⊣ Rπ`, `π'^* ⊣ Rπ'`. -/
def derivedBaseChangeMate {X Y X' S' : TopCat.{u}}
    {ψ' : X' ⟶ X} {π' : X' ⟶ S'} {π : X ⟶ Y} {ψ : S' ⟶ Y}
    (hcomm : ψ' ≫ π = π' ≫ ψ)
    [HasDerivedCategory.{w₁} (Y.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (X.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w} (S'.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{v} (X'.Sheaf AddCommGrpCat.{u})]
    {Rπ : DerivedCategory (X.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (Y.Sheaf AddCommGrpCat.{u})}
    {Rπ' : DerivedCategory (X'.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (S'.Sheaf AddCommGrpCat.{u})}
    (adjπ : derivedPullback π ⊣ Rπ)
    (adjπ' : derivedPullback π' ⊣ Rπ') :
    Rπ ⋙ derivedPullback ψ ⟶ derivedPullback ψ' ⋙ Rπ' :=
  (Functor.rightUnitor _).inv ≫
    Functor.whiskerLeft (Rπ ⋙ derivedPullback ψ) adjπ'.unit ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight
      ((Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft Rπ (derivedPullbackSquareIso hcomm).hom ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight adjπ.counit (derivedPullback ψ') ≫
        (Functor.leftUnitor _).hom) Rπ'

section GeneralAbelianKInjective

/-- A right adjoint to a monomorphism-preserving functor preserves injective objects. -/
theorem injective_of_rightAdjoint {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) [L.PreservesMonomorphisms] (J : D) [Injective J] :
    Injective (R.obj J) where
  factors {X Y} g f _ := by
    have : Mono (L.map f) := L.map_mono f
    refine ⟨adj.homEquiv Y J (Injective.factorThru ((adj.homEquiv X J).symm g) (L.map f)), ?_⟩
    rw [← Adjunction.homEquiv_naturality_left, Injective.comp_factorThru, Equiv.apply_symm_apply]

/-- Any right adjoint between preadditive categories with zero objects preserves `IsZero`. -/
theorem isZero_rightAdjoint_obj {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [HasZeroMorphisms C₁] [HasZeroObject C₁] [HasZeroMorphisms C₂] [HasZeroObject C₂]
    {L : C₁ ⥤ C₂} {R : C₂ ⥤ C₁} (adj : L ⊣ R) {Y : C₂} (hY : IsZero Y) :
    IsZero (R.obj Y) := by
  rw [IsZero.iff_id_eq_zero]
  apply (adj.homEquiv _ _).symm.injective
  exact hY.eq_of_tgt _ _

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- If `L ⊣ R` is an adjunction between abelian categories and `L` is exact, then `R` preserves
K-injective cochain complexes. -/
theorem isKInjective_of_rightAdjoint {L : C ⥤ D} {R : D ⥤ C}
    [L.Additive] [R.Additive]
    [Limits.PreservesFiniteLimits L] [Limits.PreservesFiniteColimits L]
    (adj : L ⊣ R) (J : CochainComplex D ℤ) [J.IsKInjective] :
    CochainComplex.IsKInjective
      (((R.mapHomologicalComplex (.up ℤ)).obj J) : CochainComplex C ℤ) where
  nonempty_homotopy_zero {K} f hK := by
    let g : (L.mapHomologicalComplex (.up ℤ)).obj K ⟶ J :=
      { f := fun n ↦ (adj.homEquiv (K.X n) (J.X n)).symm (f.f n)
        comm' := fun i j _ ↦ by
          apply (adj.homEquiv _ _).injective
          change (adj.homEquiv (K.X i) (J.X j))
              ((adj.homEquiv (K.X i) (J.X i)).symm (f.f i) ≫ J.d i j) =
            (adj.homEquiv (K.X i) (J.X j))
              (L.map (K.d i j) ≫ (adj.homEquiv (K.X j) (J.X j)).symm (f.f j))
          rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
            Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact f.comm i j }
    have hLK : ((L.mapHomologicalComplex (.up ℤ)).obj K).Acyclic := fun n ↦ by
      have hEx : (K.sc n).Exact := hK n
      exact ShortComplex.exact_of_iso (shortComplexMapHomologicalIso L K n).symm (hEx.map L)
    let h := CochainComplex.IsKInjective.homotopyZero g hLK
    refine ⟨{
      hom := fun i j ↦ adj.homEquiv (K.X i) (J.X j) (h.hom i j)
      zero := fun i j hij ↦ by
        rw [h.zero i j hij]
        simp [Adjunction.homEquiv_unit]
      comm := fun i ↦ by
        have hc := h.comm i
        rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)] at hc ⊢
        have hc' := congrArg (adj.homEquiv (K.X i) (J.X i)) hc
        dsimp [g] at hc' ⊢
        simp only [Equiv.apply_symm_apply, add_zero, Adjunction.homEquiv_unit] at hc' ⊢
        rw [hc']
        simp only [Functor.map_add, Preadditive.comp_add, Functor.map_comp, ← Category.assoc]
        congr 1
        erw [← adj.unit.naturality (K.d i (i + 1))]
        rfl }⟩

/-- Arbitrary products of K-injective cochain complexes are K-injective. -/
theorem isKInjective_pi {ι : Type*} (J : ι → CochainComplex C ℤ)
    [HasLimitsOfShape (Discrete ι) C] [∀ i, (J i).IsKInjective] :
    (∏ᶜ J).IsKInjective where
  nonempty_homotopy_zero {K} f hK := by
    let h' (i : ι) : Homotopy (f ≫ Pi.π J i) 0 :=
      CochainComplex.IsKInjective.homotopyZero (f ≫ Pi.π J i) hK
    have hLim (j : ℤ) : IsLimit ((HomologicalComplex.eval C (.up ℤ) j).mapCone
        (limit.cone (Discrete.functor J))) :=
      isLimitOfPreserves (HomologicalComplex.eval C (.up ℤ) j) (limit.isLimit (Discrete.functor J))
    let homFn (i j : ℤ) : K.X i ⟶ (∏ᶜ J).X j :=
      (hLim j).lift
        { pt := K.X i
          π := Discrete.natTrans fun ⟨idx⟩ ↦ (h' idx).hom i j }
    have hfac (i j : ℤ) (idx : ι) : homFn i j ≫ (Pi.π J idx).f j = (h' idx).hom i j :=
      (hLim j).fac { pt := K.X i, π := Discrete.natTrans fun ⟨t⟩ ↦ (h' t).hom i j } ⟨idx⟩
    refine ⟨{
      hom := homFn
      zero := fun i j hij ↦ (hLim j).hom_ext fun ⟨idx⟩ ↦ by
        change homFn i j ≫ (Pi.π J idx).f j = 0 ≫ (Pi.π J idx).f j
        rw [hfac, (h' idx).zero i j hij, zero_comp]
      comm := fun i ↦ (hLim i).hom_ext fun ⟨idx⟩ ↦ by
        have hc := (h' idx).comm i
        rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)] at hc ⊢
        change f.f i ≫ (Pi.π J idx).f i =
          (K.d i (i + 1) ≫ homFn (i + 1) i + homFn i (i - 1) ≫ (∏ᶜ J).d (i - 1) i + 0) ≫
            (Pi.π J idx).f i
        simp only [Preadditive.add_comp, Category.assoc, add_zero] at hc ⊢
        rw [hfac (i + 1) i idx, ← (Pi.π J idx).comm, ← Category.assoc, hfac i (i - 1) idx]
        simpa using hc }⟩

omit [Abelian C] in
/-- Arbitrary products of injective objects are injective. -/
theorem injective_pi {ι : Type*} (A : ι → C) [HasProduct A] [∀ i, Injective (A i)] :
    Injective (∏ᶜ A) where
  factors {X Y} g f _ := by
    choose l hl using fun i ↦ Injective.factors (g ≫ Pi.π A i) f
    exact ⟨Pi.lift l, Pi.hom_ext _ _ fun i ↦ by simp [hl i]⟩

/-- An acyclic cochain complex becomes zero in the derived category. -/
theorem isZero_Q_of_acyclic [HasDerivedCategory C] (K : CochainComplex C ℤ) (hK : K.Acyclic) :
    IsZero (DerivedCategory.Q.obj K) := by
  have hQ : QuasiIso (0 : (0 : CochainComplex C ℤ) ⟶ K) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have h1 : IsZero ((0 : CochainComplex C ℤ).homology n) :=
      ((HomologicalComplex.homologyFunctor C (.up ℤ) n).map_isZero (isZero_zero _))
    have h2 : IsZero (K.homology n) := (hK n).isZero_homology
    exact isIso_of_source_target_iso_zero _ h1.isoZero h2.isoZero
  have : IsIso (DerivedCategory.Q.map (0 : (0 : CochainComplex C ℤ) ⟶ K)) := inferInstance
  exact (DerivedCategory.Q.map_isZero (isZero_zero _)).of_iso
    (asIso (DerivedCategory.Q.map (0 : (0 : CochainComplex C ℤ) ⟶ K))).symm

/-- If `K` is not exact at degree `n`, then `DerivedCategory.Q.obj K` is not zero. -/
theorem not_isZero_Q_of_not_exactAt [HasDerivedCategory C] (K : CochainComplex C ℤ) (n : ℤ)
    (hK : ¬ K.ExactAt n) : ¬ IsZero (DerivedCategory.Q.obj K) := by
  intro hZ
  apply hK
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact ((DerivedCategory.homologyFunctor C n).map_isZero hZ).of_iso
    ((DerivedCategory.homologyFunctorFactors C n).app K).symm

end GeneralAbelianKInjective

/-- Sheaf pushforward preserves K-injective cochain complexes. -/
instance isKInjective_pushforward {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : TopCat.of X ⟶ TopCat.of Y)
    (J : CochainComplex ((TopCat.of X).Sheaf AddCommGrpCat.{u}) ℤ) [J.IsKInjective] :
    CochainComplex.IsKInjective
      ((((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj J) :
        CochainComplex ((TopCat.of Y).Sheaf AddCommGrpCat.{u}) ℤ) :=
  isKInjective_of_rightAdjoint
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f) J

/-- Skyscraper sheaves of injective abelian groups are injective sheaves. -/
instance injective_skyscraperSheaf {X : Type u} [TopologicalSpace X] (x : TopCat.of X)
    [∀ U : Opens (TopCat.of X), Decidable (x ∈ U)]
    (A : AddCommGrpCat.{u}) [Injective A] :
    Injective (_root_.skyscraperSheaf (X := TopCat.of X) x A) :=
  injective_of_rightAdjoint
    (_root_.stalkSkyscraperSheafAdjunction (C := AddCommGrpCat.{u}) (X := TopCat.of X) x) A

set_option backward.isDefEq.respectTransparency false in
/-- Clean homotopy-category adjunction equivalence for `f^* ⊣ f_*`. -/
private def homotopyHomEquiv {X Y : TopCat.{u}} (f : X ⟶ Y)
    (A : CochainComplex (Y.Sheaf AddCommGrpCat.{u}) ℤ)
    (J : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ) :
    ((HomotopyCategory.quotient _ _).obj
        (((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj A) ⟶
      (HomotopyCategory.quotient _ _).obj J) ≃
    ((HomotopyCategory.quotient _ _).obj A ⟶
      (HomotopyCategory.quotient _ _).obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj J)) :=
  let fL := TopCat.Sheaf.pullback AddCommGrpCat.{u} f
  let fR := TopCat.Sheaf.pushforward AddCommGrpCat.{u} f
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f
  let unitA : A ⟶ (fR.mapHomologicalComplex (.up ℤ)).obj ((fL.mapHomologicalComplex (.up ℤ)).obj A) :=
    { f := fun n ↦ adj.unit.app (A.X n)
      comm' := fun i j _ ↦ (adj.unit.naturality (A.d i j)).symm }
  let counitJ : (fL.mapHomologicalComplex (.up ℤ)).obj ((fR.mapHomologicalComplex (.up ℤ)).obj J) ⟶ J :=
    { f := fun n ↦ adj.counit.app (J.X n)
      comm' := fun i j _ ↦ (adj.counit.naturality (J.d i j)).symm }
  { toFun := fun g ↦
      (HomotopyCategory.quotient _ _).map unitA ≫
        (fR.mapHomotopyCategory (.up ℤ)).map g
    invFun := fun g ↦
      (fL.mapHomotopyCategory (.up ℤ)).map g ≫
        (HomotopyCategory.quotient _ _).map counitJ
    left_inv := fun g ↦ by
      obtain ⟨k, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
      have htri : (fL.mapHomologicalComplex (.up ℤ)).map unitA ≫
          (fL.mapHomologicalComplex (.up ℤ)).map ((fR.mapHomologicalComplex (.up ℤ)).map k) ≫
          counitJ = k := by
        apply HomologicalComplex.hom_ext
        intro n
        change fL.map (adj.unit.app (A.X n)) ≫ fL.map (fR.map (k.f n)) ≫ adj.counit.app (J.X n) =
          k.f n
        erw [adj.counit.naturality (k.f n), ← Category.assoc, adj.left_triangle_components (A.X n),
          Category.id_comp]
        rfl
      change (fL.mapHomotopyCategory (.up ℤ)).map
          ((HomotopyCategory.quotient _ _).map unitA ≫
            (fR.mapHomotopyCategory (.up ℤ)).map ((HomotopyCategory.quotient _ _).map k)) ≫
          (HomotopyCategory.quotient _ _).map counitJ =
        (HomotopyCategory.quotient _ _).map k
      erw [Functor.map_comp, Category.assoc]
      change (HomotopyCategory.quotient _ _).map ((fL.mapHomologicalComplex (.up ℤ)).map unitA) ≫
          (HomotopyCategory.quotient _ _).map
            ((fL.mapHomologicalComplex (.up ℤ)).map ((fR.mapHomologicalComplex (.up ℤ)).map k)) ≫
          (HomotopyCategory.quotient _ _).map counitJ =
        (HomotopyCategory.quotient _ _).map k
      rw [← Functor.map_comp, ← Functor.map_comp, htri]
    right_inv := fun g ↦ by
      obtain ⟨k, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
      have htri : unitA ≫
          (fR.mapHomologicalComplex (.up ℤ)).map ((fL.mapHomologicalComplex (.up ℤ)).map k) ≫
          (fR.mapHomologicalComplex (.up ℤ)).map counitJ = k := by
        apply HomologicalComplex.hom_ext
        intro n
        change adj.unit.app (A.X n) ≫ fR.map (fL.map (k.f n)) ≫ fR.map (adj.counit.app (J.X n)) =
          k.f n
        erw [← Category.assoc, ← adj.unit.naturality (k.f n), Category.assoc,
          adj.right_triangle_components (J.X n), Category.comp_id]
        rfl
      change (HomotopyCategory.quotient _ _).map unitA ≫
          (fR.mapHomotopyCategory (.up ℤ)).map
            ((fL.mapHomotopyCategory (.up ℤ)).map ((HomotopyCategory.quotient _ _).map k) ≫
              (HomotopyCategory.quotient _ _).map counitJ) =
        (HomotopyCategory.quotient _ _).map k
      erw [Functor.map_comp]
      change (HomotopyCategory.quotient _ _).map unitA ≫
          (HomotopyCategory.quotient _ _).map
            ((fR.mapHomologicalComplex (.up ℤ)).map ((fL.mapHomologicalComplex (.up ℤ)).map k)) ≫
          (HomotopyCategory.quotient _ _).map ((fR.mapHomologicalComplex (.up ℤ)).map counitJ) =
        (HomotopyCategory.quotient _ _).map k
      rw [← Functor.map_comp, ← Functor.map_comp, htri] }

/-- For a K-injective complex `J` on `X`, the derived pushforward `Q(f_* J)` unconditionally
represents `A ↦ Hom_{D(X)}(f^* A, Q(J))`. -/
def derivedHomEquiv_of_isKInjective {X Y : TopCat.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{w₁} (Y.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (X.Sheaf AddCommGrpCat.{u})]
    (A : CochainComplex (Y.Sheaf AddCommGrpCat.{u}) ℤ)
    (J : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ) [J.IsKInjective] :
    ((derivedPullback f).obj (DerivedCategory.Q.obj A) ⟶ DerivedCategory.Q.obj J) ≃
      (DerivedCategory.Q.obj A ⟶
        DerivedCategory.Q.obj
          (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj J)) :=
  let fL := TopCat.Sheaf.pullback AddCommGrpCat.{u} f
  let fR := TopCat.Sheaf.pushforward AddCommGrpCat.{u} f
  let e1 := Iso.homCongr
    ((fL.mapDerivedCategoryFactors.app A) ≪≫ (DerivedCategory.quotientCompQhIso _).symm.app _)
    ((DerivedCategory.quotientCompQhIso _).symm.app J)
  let e2 := Equiv.ofBijective _ (CochainComplex.IsKInjective.Qh_map_bijective _ J)
  let e3 := homotopyHomEquiv f A J
  let e4 := Equiv.ofBijective _ (CochainComplex.IsKInjective.Qh_map_bijective _
    (((fR.mapHomologicalComplex (.up ℤ)).obj J) : CochainComplex (Y.Sheaf AddCommGrpCat.{u}) ℤ))
  let e5 := Iso.homCongr
    ((DerivedCategory.quotientCompQhIso _).app A)
    ((DerivedCategory.quotientCompQhIso _).app _)
  e1.trans (e2.symm.trans (e3.trans (e4.trans e5)))

/-- For any global right adjoint `derivedPullback f ⊣ Rf` and any K-injective complex `J`,
`Rf(Q(J)) ≅ Q(f_* J)` canonically in `D(Shv_Ab(Y))`. -/
def rightAdjointObjIsoOfIsKInjective {X Y : TopCat.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{w₁} (Y.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (X.Sheaf AddCommGrpCat.{u})]
    {Rf : DerivedCategory (X.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (Y.Sheaf AddCommGrpCat.{u})}
    (adj : derivedPullback f ⊣ Rf)
    (J : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ) [J.IsKInjective] :
    Rf.obj (DerivedCategory.Q.obj J) ≅
      DerivedCategory.Q.obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj J) := by
  let fL := TopCat.Sheaf.pullback AddCommGrpCat.{u} f
  let fR := TopCat.Sheaf.pushforward AddCommGrpCat.{u} f
  let adjS := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f
  let counitMap : (fL.mapHomologicalComplex (.up ℤ)).obj
      ((fR.mapHomologicalComplex (.up ℤ)).obj J) ⟶ J :=
    { f := fun n ↦ adjS.counit.app (J.X n)
      comm' := fun i j _ ↦ (adjS.counit.naturality (J.d i j)).symm }
  let toR : DerivedCategory.Q.obj ((fR.mapHomologicalComplex (.up ℤ)).obj J) ⟶
      Rf.obj (DerivedCategory.Q.obj J) :=
    adj.homEquiv _ _ (fL.mapDerivedCategoryFactors.hom.app _ ≫ DerivedCategory.Q.map counitMap)
  have hYoneda : ∀ A : DerivedCategory (Y.Sheaf AddCommGrpCat.{u}),
      Function.Bijective (fun φ : A ⟶ DerivedCategory.Q.obj ((fR.mapHomologicalComplex (.up ℤ)).obj J) ↦
        φ ≫ toR) := by
    intro A
    let eA : DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage A) ≅ A :=
      DerivedCategory.Q.objObjPreimageIso A
    let B := DerivedCategory.Q.objPreimage A
    suffices hB : Function.Bijective (fun φ : DerivedCategory.Q.obj B ⟶
        DerivedCategory.Q.obj ((fR.mapHomologicalComplex (.up ℤ)).obj J) ↦ φ ≫ toR) by
      let pre : (A ⟶ DerivedCategory.Q.obj ((fR.mapHomologicalComplex (.up ℤ)).obj J)) ≃
          (DerivedCategory.Q.obj B ⟶
            DerivedCategory.Q.obj ((fR.mapHomologicalComplex (.up ℤ)).obj J)) :=
        Iso.homCongr eA.symm (Iso.refl _)
      let post : (DerivedCategory.Q.obj B ⟶ Rf.obj (DerivedCategory.Q.obj J)) ≃
          (A ⟶ Rf.obj (DerivedCategory.Q.obj J)) :=
        Iso.homCongr eA (Iso.refl _)
      have hcomp : (fun φ : A ⟶ DerivedCategory.Q.obj ((fR.mapHomologicalComplex (.up ℤ)).obj J) ↦
            φ ≫ toR) =
          post ∘ (fun φ : DerivedCategory.Q.obj B ⟶ _ ↦ φ ≫ toR) ∘ pre := by
        funext φ
        dsimp [pre, post]
        simp
      rw [hcomp]
      exact post.bijective.comp (hB.comp pre.bijective)
    let eEq := (derivedHomEquiv_of_isKInjective f B J).symm.trans (adj.homEquiv _ _)
    suffices hEq : (fun φ : DerivedCategory.Q.obj B ⟶
        DerivedCategory.Q.obj ((fR.mapHomologicalComplex (.up ℤ)).obj J) ↦ φ ≫ toR) = eEq by
      rw [hEq]
      exact eEq.bijective
    funext φ
    let eQhR := Equiv.ofBijective DerivedCategory.Qh.map
      (CochainComplex.IsKInjective.Qh_map_bijective
        ((HomotopyCategory.quotient _ _).obj B)
        (((fR.mapHomologicalComplex (.up ℤ)).obj J) :
          CochainComplex (Y.Sheaf AddCommGrpCat.{u}) ℤ))
    let φh : (HomotopyCategory.quotient _ _).obj B ⟶
        (HomotopyCategory.quotient _ _).obj ((fR.mapHomologicalComplex (.up ℤ)).obj J) :=
      eQhR.symm ((DerivedCategory.quotientCompQhIso _).hom.app B ≫ φ ≫
        (DerivedCategory.quotientCompQhIso _).inv.app _)
    obtain ⟨k, hk⟩ := (HomotopyCategory.quotient _ _).map_surjective φh
    have hφ : φ = DerivedCategory.Q.map k := by
      have h1 : DerivedCategory.Qh.map φh =
          (DerivedCategory.quotientCompQhIso _).hom.app B ≫ φ ≫
            (DerivedCategory.quotientCompQhIso _).inv.app _ :=
        eQhR.apply_symm_apply _
      rw [← hk] at h1
      calc φ = (DerivedCategory.quotientCompQhIso _).inv.app B ≫
            ((DerivedCategory.quotientCompQhIso _).hom.app B ≫ φ ≫
              (DerivedCategory.quotientCompQhIso _).inv.app _) ≫
            (DerivedCategory.quotientCompQhIso _).hom.app _ := by simp
        _ = (DerivedCategory.quotientCompQhIso _).inv.app B ≫
            DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map k) ≫
            (DerivedCategory.quotientCompQhIso _).hom.app _ := by rw [h1]
        _ = DerivedCategory.Q.map k := by
          rw [DerivedCategory.quotientCompQhIso_hom_naturality]
          simp
    subst hφ
    apply (adj.homEquiv _ _).symm.injective
    have hLHS : (adj.homEquiv (DerivedCategory.Q.obj B) (DerivedCategory.Q.obj J)).symm
        (DerivedCategory.Q.map k ≫ toR) =
        fL.mapDerivedCategoryFactors.hom.app B ≫
          DerivedCategory.Q.map ((fL.mapHomologicalComplex (.up ℤ)).map k ≫ counitMap) := by
      rw [Adjunction.homEquiv_symm_apply, Functor.map_comp, Category.assoc]
      have htr : (derivedPullback f).map toR ≫ adj.counit.app (DerivedCategory.Q.obj J) =
          fL.mapDerivedCategoryFactors.hom.app _ ≫ DerivedCategory.Q.map counitMap := by
        dsimp [toR]
        rw [← Adjunction.homEquiv_symm_apply, Equiv.symm_apply_apply]
      rw [htr, fL.mapDerivedCategoryFactors_hom_naturality_assoc, ← Functor.map_comp]
    rw [hLHS]
    have hRHS : (adj.homEquiv (DerivedCategory.Q.obj B) (DerivedCategory.Q.obj J)).symm
        (eEq (DerivedCategory.Q.map k)) =
        (derivedHomEquiv_of_isKInjective f B J).symm (DerivedCategory.Q.map k) :=
      Equiv.symm_apply_apply _ _
    rw [hRHS]
    have hmap : eQhR.symm ((DerivedCategory.quotientCompQhIso _).hom.app B ≫
          DerivedCategory.Q.map k ≫ (DerivedCategory.quotientCompQhIso _).inv.app _) =
        (HomotopyCategory.quotient _ _).map k := by
      apply eQhR.injective
      rw [eQhR.apply_symm_apply]
      change _ = DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map k)
      rw [DerivedCategory.quotientCompQhIso_inv_naturality]
      simp
    have hinv : (homotopyHomEquiv f B J).symm ((HomotopyCategory.quotient _ _).map k) =
        (HomotopyCategory.quotient _ _).map
          ((fL.mapHomologicalComplex (.up ℤ)).map k ≫ counitMap) := by
      change (fL.mapHomotopyCategory (.up ℤ)).map ((HomotopyCategory.quotient _ _).map k) ≫
          (HomotopyCategory.quotient _ _).map counitMap = _
      change (HomotopyCategory.quotient _ _).map ((fL.mapHomologicalComplex (.up ℤ)).map k) ≫
          (HomotopyCategory.quotient _ _).map counitMap = _
      rw [← Functor.map_comp]
    dsimp [derivedHomEquiv_of_isKInjective]
    change _ = (fL.mapDerivedCategoryFactors.hom.app B ≫
        (DerivedCategory.quotientCompQhIso _).inv.app _) ≫
      DerivedCategory.Qh.map ((homotopyHomEquiv f B J).symm
        (eQhR.symm ((DerivedCategory.quotientCompQhIso _).hom.app B ≫
          DerivedCategory.Q.map k ≫ (DerivedCategory.quotientCompQhIso _).inv.app _))) ≫
      (DerivedCategory.quotientCompQhIso _).hom.app J
    rw [hmap, hinv, DerivedCategory.quotientCompQhIso_hom_naturality]
    simp
  have hYIso : IsIso (yoneda.map toR) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro A
    rw [isIso_iff_bijective]
    exact hYoneda A.unop
  have hIso : IsIso toR := isIso_of_reflects_iso toR yoneda
  exact (asIso toR).symm

end PullbackAndKInjectives

/-! ### Section 2: Finite-stage K-injective cube complexes on `ThreePointSpace^m` -/

section StageComplexes

attribute [local instance] Classical.propDecidable

local instance instFintype_threePointSpace : Fintype ThreePointSpace.{u} :=
  Fintype.ofFinite ThreePointSpace.{u}

/-- A nonzero injective abelian group in `AddCommGrpCat.{u}`: the injective hull of `ULift ℤ`. -/
def baseInjGrp : AddCommGrpCat.{u} :=
  Injective.under (AddCommGrpCat.of (ULift.{u} ℤ))

instance instInjective_baseInjGrp : Injective baseInjGrp.{u} :=
  inferInstanceAs (Injective (Injective.under (AddCommGrpCat.of (ULift.{u} ℤ))))

/-- A distinguished nonzero element of `baseInjGrp`. -/
def baseNonzeroElem : baseInjGrp.{u} :=
  (Injective.ι (AddCommGrpCat.of (ULift.{u} ℤ))) (ULift.up 1)

theorem baseNonzeroElem_ne_zero : baseNonzeroElem.{u} ≠ 0 := by
  intro h
  have hinj : Function.Injective (Injective.ι (AddCommGrpCat.of (ULift.{u} ℤ))) :=
    (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  have h0 : (Injective.ι (AddCommGrpCat.of (ULift.{u} ℤ))) (0 : ULift.{u} ℤ) = 0 :=
    map_zero _
  have h1 : ULift.up (1 : ℤ) = (0 : ULift.{u} ℤ) := hinj (h.trans h0.symm)
  exact one_ne_zero (congrArg ULift.down h1)

theorem not_isZero_baseInjGrp : ¬ IsZero baseInjGrp.{u} := by
  intro hZ
  have h := hZ.eq_of_tgt (Injective.ι (AddCommGrpCat.of (ULift.{u} ℤ))) 0
  have h1 := ConcreteCategory.congr_hom h (ULift.up 1)
  change baseNonzeroElem.{u} = 0 at h1
  exact baseNonzeroElem_ne_zero h1

/-- The finite product `ThreePointSpace^m` as an object of `TopCat.{u}`. -/
abbrev FinSeqTop (m : ℕ) : TopCat.{u} :=
  TopCat.of (Fin m → ThreePointSpace.{u})

/-- The number of non-generic coordinates of `x : Fin m → ThreePointSpace`. -/
@[expose] def nonGenericCount {m : ℕ} (x : Fin m → ThreePointSpace.{u}) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ x i ≠ ThreePointSpace.generic).card

/-- Koszul sign `(-1)^#{j < i | x j ≠ generic}`. -/
@[expose] def koszulSign {m : ℕ} (x : Fin m → ThreePointSpace.{u}) (i : Fin m) : ℤ :=
  (-1) ^ (Finset.univ.filter fun j : Fin m ↦ j < i ∧ x j ≠ ThreePointSpace.generic).card

/-- Toggle coordinate `i` of `x : Fin m → ThreePointSpace` to `c`. -/
@[expose] def updateCoord {m : ℕ} (x : Fin m → ThreePointSpace.{u}) (i : Fin m)
    (c : ThreePointSpace.{u}) : Fin m → ThreePointSpace.{u} :=
  Function.update x i c

theorem updateCoord_generic_mem_of_isOpen {m : ℕ} {U : Set (Fin m → ThreePointSpace.{u})}
    (hU : IsOpen U) {x : Fin m → ThreePointSpace.{u}} (hx : x ∈ U) (i : Fin m) :
    updateCoord x i ThreePointSpace.generic ∈ U := by
  obtain ⟨I, w, hw, hsub⟩ := isOpen_pi_iff.mp hU x hx
  apply hsub
  intro j hj
  by_cases hji : j = i
  · subst hji
    simpa [updateCoord] using ThreePointSpace.generic_mem_of_isOpen (hw j hj).1 (hw j hj).2
  · simpa [updateCoord, hji] using (hw j hj).2

theorem nonGenericCount_updateCoord_generic {m : ℕ} (x : Fin m → ThreePointSpace.{u}) (i : Fin m)
    (hi : x i ≠ ThreePointSpace.generic) :
    nonGenericCount (updateCoord x i ThreePointSpace.generic) + 1 = nonGenericCount x := by
  unfold nonGenericCount
  have hEq : (Finset.univ.filter fun j : Fin m ↦
        updateCoord x i ThreePointSpace.generic j ≠ ThreePointSpace.generic) =
      (Finset.univ.filter fun j : Fin m ↦ x j ≠ ThreePointSpace.generic).erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hji : j = i
    · subst hji
      simp [updateCoord]
    · simp [updateCoord, hji]
  rw [hEq, Finset.card_erase_add_one]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩

theorem nonGenericCount_updateCoord_nonGeneric {m : ℕ} (x : Fin m → ThreePointSpace.{u})
    (i : Fin m) (hi : x i = ThreePointSpace.generic) {c : ThreePointSpace.{u}}
    (hc : c ≠ ThreePointSpace.generic) :
    nonGenericCount (updateCoord x i c) = nonGenericCount x + 1 := by
  have h1 := nonGenericCount_updateCoord_generic (updateCoord x i c) i (by simp [updateCoord, hc])
  have h2 : updateCoord (updateCoord x i c) i ThreePointSpace.generic = x := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [updateCoord, hi]
    · simp [updateCoord, hji]
  rw [h2] at h1
  exact h1.symm

theorem koszulSign_sq {m : ℕ} (x : Fin m → ThreePointSpace.{u}) (i : Fin m) :
    koszulSign x i * koszulSign x i = 1 := by
  unfold koszulSign
  rw [← mul_pow]
  norm_num

theorem koszulSign_updateCoord_self {m : ℕ} (x : Fin m → ThreePointSpace.{u}) (i : Fin m)
    (c : ThreePointSpace.{u}) :
    koszulSign (updateCoord x i c) i = koszulSign x i := by
  unfold koszulSign
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hlt, hne⟩
    refine ⟨hlt, ?_⟩
    simpa [updateCoord, ne_of_lt hlt] using hne
  · rintro ⟨hlt, hne⟩
    refine ⟨hlt, ?_⟩
    simpa [updateCoord, ne_of_lt hlt] using hne

theorem koszulSign_updateCoord_generic_of_lt {m : ℕ} (x : Fin m → ThreePointSpace.{u})
    {i j : Fin m} (hij : i < j) (hi : x i ≠ ThreePointSpace.generic) :
    koszulSign (updateCoord x i ThreePointSpace.generic) j = -koszulSign x j := by
  unfold koszulSign
  have hEq : (Finset.univ.filter fun r : Fin m ↦
        r < j ∧ updateCoord x i ThreePointSpace.generic r ≠ ThreePointSpace.generic) =
      (Finset.univ.filter fun r : Fin m ↦ r < j ∧ x r ≠ ThreePointSpace.generic).erase i := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hri : r = i
    · subst hri
      simp [updateCoord]
    · simp [updateCoord, hri]
  have hmem : i ∈ Finset.univ.filter (fun r : Fin m ↦ r < j ∧ x r ≠ ThreePointSpace.generic) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hi⟩
  have hcard := Finset.card_erase_add_one hmem
  rw [hEq, ← hcard, pow_succ]
  ring

theorem koszulSign_updateCoord_of_gt {m : ℕ} (x : Fin m → ThreePointSpace.{u})
    {i j : Fin m} (hji : j < i) (c : ThreePointSpace.{u}) :
    koszulSign (updateCoord x i c) j = koszulSign x j := by
  unfold koszulSign
  congr 2
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hlt, hne⟩
    have hri : r ≠ i := ne_of_lt (lt_trans hlt hji)
    exact ⟨hlt, by simpa [updateCoord, hri] using hne⟩
  · rintro ⟨hlt, hne⟩
    have hri : r ≠ i := ne_of_lt (lt_trans hlt hji)
    exact ⟨hlt, by simpa [updateCoord, hri] using hne⟩

theorem koszulSign_updateCoord_nonGeneric_of_lt {m : ℕ} (x : Fin m → ThreePointSpace.{u})
    {i j : Fin m} (hij : i < j) (hi : x i = ThreePointSpace.generic) {c : ThreePointSpace.{u}}
    (hc : c ≠ ThreePointSpace.generic) :
    koszulSign (updateCoord x i c) j = -koszulSign x j := by
  have h1 := koszulSign_updateCoord_generic_of_lt (updateCoord x i c) hij (by simp [updateCoord, hc])
  have h2 : updateCoord (updateCoord x i c) i ThreePointSpace.generic = x := by
    ext r
    by_cases hri : r = i
    · subst hri; simp [updateCoord, hi]
    · simp [updateCoord, hri]
  rw [h2] at h1
  linarith

/-- Index type of points of `ThreePointSpace^m` having exact degree `k : ℤ`. -/
abbrev StageVertex (m : ℕ) (k : ℤ) : Type u :=
  {x : Fin m → ThreePointSpace.{u} // (nonGenericCount x : ℤ) = k}

/-- Sections of the degree-`k` stage sheaf on `U : Opens (FinSeqTop m)`: functions on degree-`k`
points of `ThreePointSpace^m` vanishing outside `U`. -/
abbrev StageSection (m : ℕ) (k : ℤ) (U : Opens (FinSeqTop.{u} m)) : Type u :=
  {f : StageVertex.{u} m k → baseInjGrp.{u} // ∀ x : StageVertex.{u} m k, x.1 ∉ U → f x = 0}

namespace StageSection

instance instAddCommGroup (m : ℕ) (k : ℤ) (U : Opens (FinSeqTop.{u} m)) :
    AddCommGroup (StageSection.{u} m k U) :=
  AddSubgroup.toAddCommGroup
    { carrier := {f : StageVertex.{u} m k → baseInjGrp.{u} | ∀ x, x.1 ∉ U → f x = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hf hg x hx ↦ by simp [hf x hx, hg x hx]
      neg_mem' := fun hf x hx ↦ by simp [hf x hx] }

theorem ext {m : ℕ} {k : ℤ} {U : Opens (FinSeqTop.{u} m)} {f g : StageSection.{u} m k U}
    (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (funext h)

@[simp] theorem zero_apply {m : ℕ} {k : ℤ} {U : Opens (FinSeqTop.{u} m)}
    (x : StageVertex.{u} m k) : (0 : StageSection.{u} m k U).1 x = 0 := rfl

@[simp] theorem add_apply {m : ℕ} {k : ℤ} {U : Opens (FinSeqTop.{u} m)}
    (f g : StageSection.{u} m k U) (x : StageVertex.{u} m k) :
    (f + g).1 x = f.1 x + g.1 x := rfl

@[simp] theorem neg_apply {m : ℕ} {k : ℤ} {U : Opens (FinSeqTop.{u} m)}
    (f : StageSection.{u} m k U) (x : StageVertex.{u} m k) :
    (-f).1 x = -f.1 x := rfl

@[simp] theorem zsmul_apply {m : ℕ} {k : ℤ} {U : Opens (FinSeqTop.{u} m)}
    (c : ℤ) (f : StageSection.{u} m k U) (x : StageVertex.{u} m k) :
    (c • f).1 x = c • f.1 x := rfl

/-- Restriction of a `StageSection` to a smaller open subset. -/
@[expose] def restrict {m : ℕ} {k : ℤ} {U V : Opens (FinSeqTop.{u} m)} (_h : V ≤ U) :
    StageSection.{u} m k U →+ StageSection.{u} m k V where
  toFun f :=
    ⟨fun x ↦ if x.1 ∈ V then f.1 x else 0, fun x hx ↦ by simp [hx]⟩
  map_zero' := StageSection.ext fun x ↦ by simp
  map_add' f g := StageSection.ext fun x ↦ by by_cases hx : x.1 ∈ V <;> simp [hx]

@[simp] theorem restrict_apply {m : ℕ} {k : ℤ} {U V : Opens (FinSeqTop.{u} m)} (h : V ≤ U)
    (f : StageSection.{u} m k U) (x : StageVertex.{u} m k) :
    (restrict h f).1 x = if x.1 ∈ V then f.1 x else 0 := rfl

end StageSection

/-- The presheaf `stagePresheaf m k` on `FinSeqTop m`. -/
@[expose] def stagePresheaf (m : ℕ) (k : ℤ) :
    TopCat.Presheaf AddCommGrpCat.{u} (FinSeqTop.{u} m) where
  obj U := AddCommGrpCat.of (StageSection.{u} m k U.unop)
  map f := AddCommGrpCat.ofHom (StageSection.restrict (leOfHom f.unop))
  map_id U := by
    ext f x
    dsimp
    by_cases hx : x.1 ∈ U.unop
    · simp [hx]
    · simp [hx, f.2 x hx]
  map_comp {U V W} f g := by
    ext s x
    dsimp
    by_cases hx : x.1 ∈ W.unop
    · have hx' : x.1 ∈ V.unop := leOfHom g.unop hx
      simp [hx, hx']
    · simp [hx]

/-- The sheaf `stageSheaf m k` on `FinSeqTop m`. -/
@[expose] def stageSheaf (m : ℕ) (k : ℤ) : (FinSeqTop.{u} m).Sheaf AddCommGrpCat.{u} where
  obj := stagePresheaf m k
  property := by
    change (stagePresheaf.{u} m k).IsSheaf
    rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
    intro ι U sf hsf
    let gFun : StageVertex.{u} m k → baseInjGrp.{u} := fun x ↦
      if h : ∃ i : ι, x.1 ∈ U i then (sf h.choose).1 x else 0
    have hgMem : ∀ x : StageVertex.{u} m k, x.1 ∉ iSup U → gFun x = 0 := by
      intro x hx
      have hno : ¬ ∃ i : ι, x.1 ∈ U i := fun ⟨i, hi⟩ ↦ hx (Opens.mem_iSup.mpr ⟨i, hi⟩)
      simp [gFun, hno]
    let g : StageSection.{u} m k (iSup U) := ⟨gFun, hgMem⟩
    refine ⟨g, ?_, ?_⟩
    · intro i
      apply StageSection.ext
      intro x
      change (if x.1 ∈ U i then gFun x else 0) = (sf i).1 x
      by_cases hx : x.1 ∈ U i
      · have hex : ∃ j : ι, x.1 ∈ U j := ⟨i, hx⟩
        rw [ite_eq_left hx]
        dsimp [gFun]
        rw [dite_eq_left hex]
        have hcomp := congrArg (fun s : StageSection.{u} m k (U hex.choose ⊓ U i) ↦ s.1 x)
          (hsf hex.choose i)
        change (if x.1 ∈ U hex.choose ⊓ U i then (sf hex.choose).1 x else 0) =
          (if x.1 ∈ U hex.choose ⊓ U i then (sf i).1 x else 0) at hcomp
        have hmem : x.1 ∈ U hex.choose ⊓ U i := ⟨hex.choose_spec, hx⟩
        rwa [ite_eq_left hmem, ite_eq_left hmem] at hcomp
      · rw [ite_eq_right hx]
        exact ((sf i).2 x hx).symm
    · intro g' hg'
      apply StageSection.ext
      intro x
      by_cases hx : x.1 ∈ iSup U
      · obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
        have h1 := congrArg (fun s : StageSection.{u} m k (U i) ↦ s.1 x) (hg' i)
        change (if x.1 ∈ U i then g'.1 x else 0) = (sf i).1 x at h1
        rw [ite_eq_left hi] at h1
        have hex : ∃ j : ι, x.1 ∈ U j := ⟨i, hi⟩
        have h2 := congrArg (fun s : StageSection.{u} m k (U hex.choose ⊓ U i) ↦ s.1 x)
          (hsf hex.choose i)
        change (if x.1 ∈ U hex.choose ⊓ U i then (sf hex.choose).1 x else 0) =
          (if x.1 ∈ U hex.choose ⊓ U i then (sf i).1 x else 0) at h2
        have hmem : x.1 ∈ U hex.choose ⊓ U i := ⟨hex.choose_spec, hi⟩
        rw [ite_eq_left hmem, ite_eq_left hmem] at h2
        change g'.1 x = gFun x
        dsimp [gFun]
        rw [dite_eq_left hex]
        exact h1.trans h2.symm
      · exact (g'.2 x hx).trans (g.2 x hx).symm

private def skyscraperObjIsoOfMem {X : TopCat.{u}} (x : X) (A : AddCommGrpCat.{u})
    [∀ U : Opens X, Decidable (x ∈ U)] {U : (Opens X)ᵒᵖ} (hx : x ∈ U.unop) :
    (_root_.skyscraperSheaf (X := X) x A).obj.obj U ≅ A :=
  eqToIso (by change (if x ∈ U.unop then A else ⊤_ AddCommGrpCat.{u}) = A; exact ite_eq_left hx)

private theorem isZero_skyscraperObjOfNotMem {X : TopCat.{u}} (x : X) (A : AddCommGrpCat.{u})
    [∀ U : Opens X, Decidable (x ∈ U)] {U : (Opens X)ᵒᵖ} (hx : x ∉ U.unop) :
    IsZero ((_root_.skyscraperSheaf (X := X) x A).obj.obj U) := by
  have hEq : (_root_.skyscraperSheaf (X := X) x A).obj.obj U = ⊤_ AddCommGrpCat.{u} := by
    change (if x ∈ U.unop then A else ⊤_ AddCommGrpCat.{u}) = _; exact ite_eq_right hx
  exact (isZero_zero AddCommGrpCat.{u}).of_iso
    ((eqToIso hEq) ≪≫ terminalIsTerminal.uniqueUpToIso (isZero_zero _).isTerminal)

private theorem skyscraperObjMap_of_mem {X : TopCat.{u}} (x : X) (A : AddCommGrpCat.{u})
    [∀ U : Opens X, Decidable (x ∈ U)] {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (hxU : x ∈ U.unop) (hxV : x ∈ V.unop) :
    (_root_.skyscraperSheaf (X := X) x A).obj.map i =
      (skyscraperObjIsoOfMem (X := X) x A (U := U) hxU).hom ≫
        (skyscraperObjIsoOfMem (X := X) x A (U := V) hxV).inv := by
  change (if h : x ∈ V.unop then eqToHom _ else _) = _
  rw [dite_eq_left hxV]
  simp [skyscraperObjIsoOfMem]
  rfl

/-- Projection from `stageSheaf m k` to the skyscraper sheaf at `x`. -/
private def stageProjSkyscraper (m : ℕ) (k : ℤ) (x : StageVertex.{u} m k) :
    stageSheaf.{u} m k ⟶ _root_.skyscraperSheaf (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u} :=
  ⟨{ app := fun U ↦
      if hx : x.1 ∈ U.unop then
        AddCommGrpCat.ofHom
          { toFun := fun f ↦ f.1 x
            map_zero' := rfl
            map_add' := fun _ _ ↦ rfl } ≫
          (skyscraperObjIsoOfMem (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u} (U := U) hx).inv
      else 0
     naturality := fun U V i ↦ by
       by_cases hxV : x.1 ∈ V.unop
       · have hxU : x.1 ∈ U.unop := leOfHom i.unop hxV
         rw [dite_eq_left hxU, dite_eq_left hxV,
           skyscraperObjMap_of_mem (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u} i hxU hxV]
         ext f
         change (skyscraperObjIsoOfMem (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u} (U := V) hxV).inv
             ((StageSection.restrict (leOfHom i.unop) f).1 x) =
           ((skyscraperObjIsoOfMem (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u} (U := U) hxU).inv ≫
             (skyscraperObjIsoOfMem (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u} (U := U) hxU).hom ≫
             (skyscraperObjIsoOfMem (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u} (U := V) hxV).inv)
             (f.1 x)
         simp only [Iso.inv_hom_id_assoc]
         congr 1
         exact ite_eq_left hxV
       · rw [dite_eq_right hxV]
         exact (isZero_skyscraperObjOfNotMem (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u}
           (U := V) hxV).eq_of_tgt _ _ }⟩

/-- `stageSheaf m k` is isomorphic to the product of skyscraper sheaves over `StageVertex m k`. -/
def stageSheafIsoPiSkyscraper (m : ℕ) (k : ℤ) :
    stageSheaf.{u} m k ≅
      ∏ᶜ (fun x : StageVertex.{u} m k ↦
        _root_.skyscraperSheaf (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u}) := by
  let cone : Fan (fun x : StageVertex.{u} m k ↦
      _root_.skyscraperSheaf (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u}) :=
    Fan.mk (stageSheaf.{u} m k) (stageProjSkyscraper m k)
  have hLim : IsLimit cone :=
    Fan.IsLimit.mk cone
      (fun s ↦ ⟨{
        app := fun U ↦ AddCommGrpCat.ofHom
          { toFun := fun a ↦
              ⟨fun x ↦ if hx : x.1 ∈ U.unop then
                  (skyscraperObjIsoOfMem (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u} (U := U) hx).hom
                    (((s.π.app ⟨x⟩).hom.app U a :
                      (_root_.skyscraperSheaf (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u}).obj.obj U))
                else 0,
               fun x hx ↦ by simp [hx]⟩
            map_zero' := StageSection.ext fun x ↦ by
              by_cases hx : x.1 ∈ U.unop
              · simp [hx]
              · simp [hx]
            map_add' := fun a b ↦ StageSection.ext fun x ↦ by
              by_cases hx : x.1 ∈ U.unop
              · simp [hx]
              · simp [hx] }
        naturality := fun U V i ↦ by
          ext a
          apply StageSection.ext
          intro x
          change (if hx : x.1 ∈ V.unop then
              (skyscraperObjIsoOfMem (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u} (U := V) hx).hom
                (((s.π.app ⟨x⟩).hom.app V (s.pt.obj.map i a) :
                  (_root_.skyscraperSheaf (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u}).obj.obj V))
              else 0) =
            if x.1 ∈ V.unop then
              (if hx : x.1 ∈ U.unop then
                (skyscraperObjIsoOfMem (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u} (U := U) hx).hom
                  (((s.π.app ⟨x⟩).hom.app U a :
                    (_root_.skyscraperSheaf (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u}).obj.obj U))
                else 0) else 0
          by_cases hxV : x.1 ∈ V.unop
          · have hxU : x.1 ∈ U.unop := leOfHom i.unop hxV
            rw [dite_eq_left hxV, ite_eq_left hxV, dite_eq_left hxU]
            have hnat := ConcreteCategory.congr_hom ((s.π.app ⟨x⟩).hom.naturality i) a
            change ((s.π.app ⟨x⟩).hom.app V (s.pt.obj.map i a) :
                (_root_.skyscraperSheaf (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u}).obj.obj V) =
              (_root_.skyscraperSheaf (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u}).obj.map i
                (((s.π.app ⟨x⟩).hom.app U a :
                  (_root_.skyscraperSheaf (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u}).obj.obj U))
              at hnat
            rw [hnat, skyscraperObjMap_of_mem (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u} i hxU hxV]
            change ((skyscraperObjIsoOfMem (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u} (U := U) hxU).hom ≫
                (skyscraperObjIsoOfMem (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u} (U := V) hxV).inv ≫
                (skyscraperObjIsoOfMem (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u} (U := V) hxV).hom)
                (((s.π.app ⟨x⟩).hom.app U a :
                  (_root_.skyscraperSheaf (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u}).obj.obj U)) = _
            simp
          · rw [dite_eq_right hxV, ite_eq_right hxV] }⟩)
      (fun s x ↦ by
        ext U a
        dsimp [cone, stageProjSkyscraper]
        by_cases hx : x.1 ∈ U.unop
        · rw [dite_eq_left hx]
          change (skyscraperObjIsoOfMem (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u} (U := U) hx).inv
              (if hx' : x.1 ∈ U.unop then
                (skyscraperObjIsoOfMem (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u} (U := U) hx').hom
                  (((s.π.app ⟨x⟩).hom.app U a :
                    (_root_.skyscraperSheaf (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u}).obj.obj U))
                else 0) =
            ((s.π.app ⟨x⟩).hom.app U a :
              (_root_.skyscraperSheaf (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u}).obj.obj U)
          rw [dite_eq_left hx]
          exact ConcreteCategory.congr_hom
            (skyscraperObjIsoOfMem (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u} (U := U) hx).hom_inv_id _
        · exact ConcreteCategory.congr_hom
            ((isZero_skyscraperObjOfNotMem (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u}
              (U := U) hx).eq_of_tgt _ _) a)
      (fun s g hg ↦ by
        ext U a
        apply StageSection.ext
        intro x
        by_cases hx : x.1 ∈ U.unop
        · have hmx := congrArg (fun t ↦ t.hom.app U) (hg x)
          have h1 := ConcreteCategory.congr_hom hmx a
          change (stageProjSkyscraper m k x).hom.app U (g.hom.app U a) =
            ((s.π.app ⟨x⟩).hom.app U a :
              (_root_.skyscraperSheaf (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u}).obj.obj U) at h1
          dsimp [stageProjSkyscraper] at h1
          rw [dite_eq_left hx] at h1
          change (g.hom.app U a).1 x =
            if hx' : x.1 ∈ U.unop then
              (skyscraperObjIsoOfMem (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u} (U := U) hx').hom
                (((s.π.app ⟨x⟩).hom.app U a :
                  (_root_.skyscraperSheaf (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u}).obj.obj U))
              else 0
          rw [dite_eq_left hx, ← h1]
          exact (ConcreteCategory.congr_hom
            (skyscraperObjIsoOfMem (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u} (U := U) hx).inv_hom_id _).symm
        · change (g.hom.app U a).1 x =
            if hx' : x.1 ∈ U.unop then _ else 0
          rw [dite_eq_right hx]
          exact (g.hom.app U a).2 x hx)
  exact IsLimit.conePointUniqueUpToIso hLim (limit.isLimit _)

instance instInjective_stageSheaf (m : ℕ) (k : ℤ) : Injective (stageSheaf.{u} m k) := by
  have : Injective (∏ᶜ (fun x : StageVertex.{u} m k ↦
      _root_.skyscraperSheaf (X := FinSeqTop.{u} m) x.1 baseInjGrp.{u})) := injective_pi _
  exact Injective.of_iso (stageSheafIsoPiSkyscraper m k).symm this

/-- Differential `stageSheaf m k ⟶ stageSheaf m (k + 1)` on sections over `U`. -/
@[expose] def stageDiffHom (m : ℕ) (k : ℤ) (U : Opens (FinSeqTop.{u} m)) :
    StageSection.{u} m k U →+ StageSection.{u} m (k + 1) U where
  toFun f :=
    ⟨fun y ↦ if hy : y.1 ∈ U then
        ∑ i : Fin m, if hi : y.1 i ≠ ThreePointSpace.generic then
          koszulSign y.1 i •
            f.1 ⟨updateCoord y.1 i ThreePointSpace.generic, by
              have h := nonGenericCount_updateCoord_generic y.1 i hi
              omega⟩
        else 0
      else 0,
      fun y hy ↦ by simp [hy]⟩
  map_zero' := StageSection.ext fun y ↦ by simp
  map_add' f g := StageSection.ext fun y ↦ by
    by_cases hy : y.1 ∈ U
    · simp only [hy, ↓reduceDIte, StageSection.add_apply, ← Finset.sum_add_distrib]
      congr 1; ext i; split_ifs <;> simp [smul_add]
    · simp [hy]

/-- Sheaf morphism `stageDiff m k : stageSheaf m k ⟶ stageSheaf m (k + 1)`. -/
@[expose] def stageDiff (m : ℕ) (k : ℤ) : stageSheaf.{u} m k ⟶ stageSheaf.{u} m (k + 1) :=
  ⟨{ app := fun U ↦ AddCommGrpCat.ofHom (stageDiffHom m k U.unop)
     naturality := fun U V i ↦ by
       ext f
       apply StageSection.ext
       intro y
       change (stageDiffHom m k V.unop (StageSection.restrict (leOfHom i.unop) f)).1 y =
         (StageSection.restrict (leOfHom i.unop) (stageDiffHom m k U.unop f)).1 y
       dsimp [stageDiffHom]
       by_cases hyV : y.1 ∈ V.unop
       · have hyU : y.1 ∈ U.unop := leOfHom i.unop hyV
         simp only [hyV, hyU, ↓reduceIte]
         refine Finset.sum_congr rfl fun r _ ↦ ?_
         by_cases hr : y.1 r ≠ ThreePointSpace.generic
         · rw [dite_eq_left hr, dite_eq_left hr]
           have hupd : updateCoord y.1 r ThreePointSpace.generic ∈ V.unop :=
             updateCoord_generic_mem_of_isOpen V.unop.isOpen hyV r
           change koszulSign y.1 r •
               (if updateCoord y.1 r ThreePointSpace.generic ∈ V.unop then f.1 _ else 0) = _
           rw [ite_eq_left hupd]
         · rw [dite_eq_right hr, dite_eq_right hr]
       · simp [hyV] }⟩

theorem stageDiff_comp_stageDiff (m : ℕ) (k : ℤ) :
    stageDiff.{u} m k ≫ stageDiff.{u} m (k + 1) = 0 := by
  ext U f
  apply StageSection.ext
  intro z
  change (stageDiffHom m (k + 1) U.unop (stageDiffHom m k U.unop f)).1 z = 0
  dsimp [stageDiffHom]
  by_cases hz : z.1 ∈ U.unop
  · rw [ite_eq_left hz]
    have hsimp :
        (∑ i : Fin m,
          if hi : z.1 i ≠ ThreePointSpace.generic then
            koszulSign z.1 i •
              (if updateCoord z.1 i ThreePointSpace.generic ∈ U.unop then
                ∑ j : Fin m,
                  if hj : updateCoord z.1 i ThreePointSpace.generic j ≠ ThreePointSpace.generic then
                    koszulSign (updateCoord z.1 i ThreePointSpace.generic) j •
                      f.1 ⟨updateCoord (updateCoord z.1 i ThreePointSpace.generic) j
                          ThreePointSpace.generic, by
                        have h1 := nonGenericCount_updateCoord_generic z.1 i hi
                        have h2 := nonGenericCount_updateCoord_generic
                          (updateCoord z.1 i ThreePointSpace.generic) j hj
                        omega⟩
                  else 0
              else 0)
          else 0) =
        ∑ p : Fin m × Fin m,
          if hp : p.1 ≠ p.2 ∧ z.1 p.1 ≠ ThreePointSpace.generic ∧ z.1 p.2 ≠ ThreePointSpace.generic then
            (koszulSign z.1 p.1 * koszulSign (updateCoord z.1 p.1 ThreePointSpace.generic) p.2) •
              f.1 ⟨updateCoord (updateCoord z.1 p.1 ThreePointSpace.generic) p.2
                  ThreePointSpace.generic, by
                have h1 := nonGenericCount_updateCoord_generic z.1 p.1 hp.2.1
                have h2 := nonGenericCount_updateCoord_generic
                  (updateCoord z.1 p.1 ThreePointSpace.generic) p.2
                  (by simpa [updateCoord, hp.1.symm] using hp.2.2)
                omega⟩
          else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : z.1 i ≠ ThreePointSpace.generic
      · have hzu : updateCoord z.1 i ThreePointSpace.generic ∈ U.unop :=
          updateCoord_generic_mem_of_isOpen U.unop.isOpen hz i
        rw [dite_eq_left hi, ite_eq_left hzu, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i = j
        · subst hij; simp [updateCoord]
        · have hjiff : updateCoord z.1 i ThreePointSpace.generic j ≠ ThreePointSpace.generic ↔
              z.1 j ≠ ThreePointSpace.generic := by
            simp [updateCoord, Ne.symm hij]
          by_cases hj : z.1 j ≠ ThreePointSpace.generic
          · rw [dite_eq_left (hjiff.mpr hj), dite_eq_left ⟨hij, hi, hj⟩, mul_smul]
          · rw [dite_eq_right (mt hjiff.mp hj), dite_eq_right (fun h ↦ hj h.2.2), smul_zero]
      · rw [dite_eq_right hi]
        symm
        exact Finset.sum_eq_zero fun j _ ↦ dite_eq_right fun h ↦ hi h.2.1
    rw [hsimp]
    let term (p : Fin m × Fin m) : baseInjGrp.{u} :=
      if hp : p.1 ≠ p.2 ∧ z.1 p.1 ≠ ThreePointSpace.generic ∧ z.1 p.2 ≠ ThreePointSpace.generic then
        (koszulSign z.1 p.1 * koszulSign (updateCoord z.1 p.1 ThreePointSpace.generic) p.2) •
          f.1 ⟨updateCoord (updateCoord z.1 p.1 ThreePointSpace.generic) p.2
              ThreePointSpace.generic, by
            have h1 := nonGenericCount_updateCoord_generic z.1 p.1 hp.2.1
            have h2 := nonGenericCount_updateCoord_generic
              (updateCoord z.1 p.1 ThreePointSpace.generic) p.2
              (by simpa [updateCoord, hp.1.symm] using hp.2.2)
            omega⟩
      else 0
    change ∑ p : Fin m × Fin m, term p = 0
    have hpair : ∀ p : Fin m × Fin m, term p + term p.swap = 0 := by
      intro ⟨i, j⟩
      dsimp [term, Prod.swap]
      by_cases hp : i ≠ j ∧ z.1 i ≠ ThreePointSpace.generic ∧ z.1 j ≠ ThreePointSpace.generic
      · have hp' : j ≠ i ∧ z.1 j ≠ ThreePointSpace.generic ∧ z.1 i ≠ ThreePointSpace.generic :=
          ⟨hp.1.symm, hp.2.2, hp.2.1⟩
        rw [dite_eq_left hp, dite_eq_left hp']
        have hcomm : updateCoord (updateCoord z.1 i ThreePointSpace.generic) j
              ThreePointSpace.generic =
            updateCoord (updateCoord z.1 j ThreePointSpace.generic) i ThreePointSpace.generic := by
          unfold updateCoord
          exact Function.update_comm hp.1 ThreePointSpace.generic ThreePointSpace.generic z.1
        have hval (h1 h2) :
            f.1 ⟨updateCoord (updateCoord z.1 j ThreePointSpace.generic) i ThreePointSpace.generic, h1⟩ =
            f.1 ⟨updateCoord (updateCoord z.1 i ThreePointSpace.generic) j ThreePointSpace.generic, h2⟩ :=
          congrArg f.1 (Subtype.ext hcomm.symm)
        rw [hval _ (by
          have h1 := nonGenericCount_updateCoord_generic z.1 i hp.2.1
          have h2 := nonGenericCount_updateCoord_generic
            (updateCoord z.1 i ThreePointSpace.generic) j
            (by simpa [updateCoord, hp.1.symm] using hp.2.2)
          omega), ← add_smul]
        suffices hsign :
            koszulSign z.1 i * koszulSign (updateCoord z.1 i ThreePointSpace.generic) j +
            koszulSign z.1 j * koszulSign (updateCoord z.1 j ThreePointSpace.generic) i = 0 by
          rw [hsign, zero_smul]
        rcases lt_or_gt_of_ne hp.1 with hij | hji
        · rw [koszulSign_updateCoord_generic_of_lt z.1 hij hp.2.1,
            koszulSign_updateCoord_of_gt z.1 hij ThreePointSpace.generic]
          ring
        · rw [koszulSign_updateCoord_of_gt z.1 hji ThreePointSpace.generic,
            koszulSign_updateCoord_generic_of_lt z.1 hji hp.2.2]
          ring
      · have hp' : ¬ (j ≠ i ∧ z.1 j ≠ ThreePointSpace.generic ∧ z.1 i ≠ ThreePointSpace.generic) :=
          fun h ↦ hp ⟨h.1.symm, h.2.2, h.2.1⟩
        rw [dite_eq_right hp, dite_eq_right hp', add_zero]
    have hsplit : ∑ p : Fin m × Fin m, term p =
        (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2), term p) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.2 < p.1), term p) := by
      rw [← Finset.sum_union]
      · refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_).symm
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hp
        have heq : p.1 = p.2 := le_antisymm (not_lt.mp hp.2) (not_lt.mp hp.1)
        simp [term, heq]
      · rw [Finset.disjoint_filter]
        intro p _ h1 h2
        exact lt_asymm h1 h2
    rw [hsplit]
    have hbij :
        ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.2 < p.1), term p =
        ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2), term p.swap := by
      refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
      · intro p hp; simpa using hp
      · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
      · intro q hq; exact ⟨q.swap, by simpa using hq, Prod.swap_swap q⟩
      · intro p _; simp
    rw [hbij, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun p _ ↦ hpair p
  · exact ite_eq_right hz

/-- The finite bounded complex `stageComplex m` of injective skyscraper sheaves on
`ThreePointSpace^m`, supported in degrees `0, …, m`. -/
@[expose] def stageComplex (m : ℕ) :
    CochainComplex ((FinSeqTop.{u} m).Sheaf AddCommGrpCat.{u}) ℤ where
  X k := stageSheaf.{u} m k
  d i j := if h : i + 1 = j then stageDiff.{u} m i ≫ eqToHom (by rw [h]) else 0
  shape i j hij := by
    have hne : i + 1 ≠ j := hij
    simp [hne]
  d_comp_d' i j k hij hjk := by
    have hij' : i + 1 = j := hij
    have hjk' : j + 1 = k := hjk
    subst hij'; subst hjk'
    simp [stageDiff_comp_stageDiff]

/-- Evaluation of the differential of `stageComplex m` on sections over `W`. -/
private theorem stageComplex_d_apply (m : ℕ) {a b : ℤ} (hab : a + 1 = b)
    (W : Opens (FinSeqTop.{u} m)) (s : StageSection.{u} m a W) (y : StageVertex.{u} m b) :
    (((stageComplex.{u} m).d a b).1.app (op W) s).1 y =
      (stageDiffHom.{u} m a W s).1 ⟨y.1, hab ▸ y.2⟩ := by
  subst hab
  change ((((if h : a + 1 = a + 1 then stageDiff.{u} m a ≫ eqToHom (by rw [h]) else 0) :
      stageSheaf.{u} m a ⟶ stageSheaf.{u} m (a + 1)).1.app (op W)) s).1 y = _
  rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id]
  rfl

instance instIsStrictlyGE_stageComplex (m : ℕ) : (stageComplex.{u} m).IsStrictlyGE 0 where
  isZero i hi := by
    have hlt : i < 0 := by
      by_contra hge
      have h0 : 0 ≤ i := not_lt.mp hge
      exact hi i.toNat (by
        change 0 + (i.toNat : ℤ) = i
        omega)
    have hEmp : IsEmpty (StageVertex.{u} m i) := ⟨fun x ↦ by
      have hx : (nonGenericCount x.1 : ℤ) = i := x.2
      omega⟩
    rw [IsZero.iff_id_eq_zero]
    ext U s
    apply StageSection.ext
    intro x
    exact hEmp.elim x

instance instInjective_stageComplex_X (m : ℕ) (k : ℤ) : Injective ((stageComplex.{u} m).X k) :=
  instInjective_stageSheaf m k

instance instIsKInjective_stageComplex (m : ℕ) : (stageComplex.{u} m).IsKInjective :=
  CochainComplex.isKInjective_of_injective (stageComplex.{u} m) 0

/-- Swap `left` and `right` in `ThreePointSpace`, fixing `generic`. -/
private def flipClosed : ThreePointSpace.{u} → ThreePointSpace.{u}
  | .generic => .generic
  | .left => .right
  | .right => .left

/-- Alternating-sum augmentation `stageAug m : stageSheaf m m (⊤) →+ baseInjGrp` detecting the
non-vanishing top cohomology class of `stageComplex m` on `ThreePointSpace^m`. -/
@[expose] def stageAug (m : ℕ) : StageSection.{u} m m ⊤ →+ baseInjGrp.{u} where
  toFun f :=
    ∑ x : StageVertex.{u} m m,
      ((-1 : ℤ) ^ (Finset.univ.filter fun i : Fin m ↦ x.1 i = ThreePointSpace.right).card) • f.1 x
  map_zero' := by simp
  map_add' f g := by simp [smul_add, Finset.sum_add_distrib]

theorem stageAug_comp_stageDiff (m : ℕ) (f : StageSection.{u} m ((m : ℤ) - 1) ⊤) :
    stageAug.{u} m
      ⟨fun x ↦ (stageDiffHom.{u} m ((m : ℤ) - 1) ⊤ f).1 ⟨x.1, by omega⟩,
       fun _ h ↦ (h trivial).elim⟩ = 0 := by
  unfold stageAug
  dsimp [stageDiffHom]
  have hall_ne : ∀ (x : StageVertex.{u} m m) (i : Fin m), x.1 i ≠ ThreePointSpace.generic := by
    intro x i
    have hcard : (Finset.univ.filter fun j : Fin m ↦ x.1 j ≠ ThreePointSpace.generic).card =
        (Finset.univ : Finset (Fin m)).card := by
      have hx : (nonGenericCount x.1 : ℤ) = (m : ℤ) := x.2
      unfold nonGenericCount at hx
      simp [Int.ofNat.inj hx]
    have hEq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hcard.symm)
    have hmem : i ∈ Finset.univ.filter fun j : Fin m ↦ x.1 j ≠ ThreePointSpace.generic := by
      rw [hEq]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hmem).2
  let term (p : StageVertex.{u} m m × Fin m) : baseInjGrp.{u} :=
    (((-1 : ℤ) ^ (Finset.univ.filter fun j : Fin m ↦ p.1.1 j = ThreePointSpace.right).card) *
      koszulSign p.1.1 p.2) •
      f.1 ⟨updateCoord p.1.1 p.2 ThreePointSpace.generic, by
        have h := nonGenericCount_updateCoord_generic p.1.1 p.2 (hall_ne p.1 p.2)
        have hx : (nonGenericCount p.1.1 : ℤ) = (m : ℤ) := p.1.2
        omega⟩
  have hrew : (∑ x : StageVertex.{u} m m,
      ((-1 : ℤ) ^ (Finset.univ.filter fun i : Fin m ↦ x.1 i = ThreePointSpace.right).card) •
        if x.1 ∈ (⊤ : Opens (FinSeqTop.{u} m)) then
          ∑ i : Fin m, if hi : x.1 i ≠ ThreePointSpace.generic then
            koszulSign x.1 i •
              f.1 ⟨updateCoord x.1 i ThreePointSpace.generic, by
                have h := nonGenericCount_updateCoord_generic x.1 i hi
                have hx : (nonGenericCount x.1 : ℤ) = (m : ℤ) := x.2
                omega⟩
          else 0
        else 0) =
      ∑ p : StageVertex.{u} m m × Fin m, term p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Opens.mem_top, ↓reduceIte, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dite_eq_left (hall_ne x i)]
    simp only [term, mul_smul]
  rw [hrew]
  have hsplit : ∑ p : StageVertex.{u} m m × Fin m, term p =
      (∑ p ∈ Finset.univ.filter (fun p : StageVertex.{u} m m × Fin m ↦
          p.1.1 p.2 = ThreePointSpace.left), term p) +
      (∑ p ∈ Finset.univ.filter (fun p : StageVertex.{u} m m × Fin m ↦
          p.1.1 p.2 = ThreePointSpace.right), term p) := by
    rw [← Finset.sum_union]
    · congr 1
      ext p
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      cases hpi : p.1.1 p.2 with
      | generic => exact (hall_ne p.1 p.2 hpi).elim
      | left => exact Or.inl rfl
      | right => exact Or.inr rfl
    · rw [Finset.disjoint_filter]
      intro p _ h1 h2
      rw [h1] at h2; cases h2
  rw [hsplit]
  let flipV (p : StageVertex.{u} m m × Fin m) : StageVertex.{u} m m × Fin m :=
    (⟨updateCoord p.1.1 p.2 (flipClosed (p.1.1 p.2)), by
      have hEq : (Finset.univ.filter fun j : Fin m ↦
            updateCoord p.1.1 p.2 (flipClosed (p.1.1 p.2)) j ≠ ThreePointSpace.generic) =
          Finset.univ.filter fun j : Fin m ↦ p.1.1 j ≠ ThreePointSpace.generic := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hji : j = p.2
        · rw [hji]
          cases hpi : p.1.1 p.2 with
          | generic => exact (hall_ne p.1 p.2 hpi).elim
          | left => simp [updateCoord, flipClosed]
          | right => simp [updateCoord, flipClosed]
        · simp [updateCoord, hji]
      unfold nonGenericCount
      rw [hEq]
      exact p.1.2⟩, p.2)
  have hbij :
      ∑ p ∈ Finset.univ.filter (fun p : StageVertex.{u} m m × Fin m ↦
          p.1.1 p.2 = ThreePointSpace.right), term p =
      ∑ p ∈ Finset.univ.filter (fun p : StageVertex.{u} m m × Fin m ↦
          p.1.1 p.2 = ThreePointSpace.left), term (flipV p) := by
    refine (Finset.sum_bij (fun p _ ↦ flipV p) ?_ ?_ ?_ ?_).symm
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp [flipV, updateCoord, hp, flipClosed]
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h2 : p₁.2 = p₂.2 := by
        have := congrArg Prod.snd h
        simpa [flipV] using this
      have h1 : (flipV p₁).1.1 = (flipV p₂).1.1 := congrArg (fun q ↦ q.1.1) h
      refine Prod.ext (Subtype.ext (funext fun j ↦ ?_)) h2
      by_cases hji : j = p₁.2
      · subst hji; rw [hp₁, h2, hp₂]
      · have hj2 : j ≠ p₂.2 := by rwa [← h2]
        have := congrFun h1 j
        simpa [flipV, updateCoord, hji, hj2] using this
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨flipV q, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp [flipV, updateCoord, hq, flipClosed]
      · refine Prod.ext (Subtype.ext (funext fun j ↦ ?_)) rfl
        by_cases hji : j = q.2
        · subst hji; simp [flipV, updateCoord, hq, flipClosed]
        · simp [flipV, updateCoord, hji]
    · intro p _; rfl
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hupd : updateCoord (flipV p).1.1 p.2 ThreePointSpace.generic =
      updateCoord p.1.1 p.2 ThreePointSpace.generic := by
    ext j; by_cases hji : j = p.2 <;> simp [flipV, updateCoord, hji]
  have hval (h1 h2) : f.1 ⟨updateCoord (flipV p).1.1 p.2 ThreePointSpace.generic, h1⟩ =
      f.1 ⟨updateCoord p.1.1 p.2 ThreePointSpace.generic, h2⟩ :=
    congrArg f.1 (Subtype.ext hupd)
  have hkz : koszulSign (flipV p).1.1 p.2 = koszulSign p.1.1 p.2 :=
    koszulSign_updateCoord_self p.1.1 p.2 _
  have hR : (Finset.univ.filter fun j : Fin m ↦ (flipV p).1.1 j = ThreePointSpace.right) =
      insert p.2 (Finset.univ.filter fun j : Fin m ↦ p.1.1 j = ThreePointSpace.right) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hji : j = p.2
    · subst hji; simp [flipV, updateCoord, hp, flipClosed]
    · simp [flipV, updateCoord, hji]
  have hnotR : p.2 ∉ Finset.univ.filter fun j : Fin m ↦ p.1.1 j = ThreePointSpace.right := by
    simp [hp]
  have hcardR : (Finset.univ.filter fun j : Fin m ↦ (flipV p).1.1 j = ThreePointSpace.right).card =
      (Finset.univ.filter fun j : Fin m ↦ p.1.1 j = ThreePointSpace.right).card + 1 := by
    rw [hR, Finset.card_insert_of_notMem hnotR]
  dsimp [term]
  rw [hval _ (by
    have := nonGenericCount_updateCoord_generic p.1.1 p.2 (hall_ne p.1 p.2)
    have := p.1.2
    omega), hkz, hcardR, pow_succ, ← add_smul]
  have hzero :
      (-1 : ℤ) ^ (Finset.univ.filter fun j : Fin m ↦ p.1.1 j = ThreePointSpace.right).card *
          koszulSign p.1.1 p.2 +
        (-1 : ℤ) ^ (Finset.univ.filter fun j : Fin m ↦ p.1.1 j = ThreePointSpace.right).card * (-1) *
          koszulSign p.1.1 p.2 = 0 := by ring
  rw [hzero, zero_smul]

/-- Explicit degree-`m` cocycle supported at `(left, …, left)` with value `baseNonzeroElem`. -/
@[expose] def stageCocycle (m : ℕ) : StageSection.{u} m m ⊤ :=
  ⟨fun x ↦ if x.1 = fun _ ↦ ThreePointSpace.left then baseNonzeroElem.{u} else 0,
   fun _ h ↦ (h trivial).elim⟩

theorem stageAug_stageCocycle (m : ℕ) :
    stageAug.{u} m (stageCocycle.{u} m) = baseNonzeroElem.{u} := by
  unfold stageAug stageCocycle
  dsimp
  let x₀ : StageVertex.{u} m m :=
    ⟨fun _ ↦ ThreePointSpace.left, by
      unfold nonGenericCount
      simp⟩
  rw [Finset.sum_eq_single x₀]
  · simp [x₀]
  · intro x _ hne
    have h1 : x.1 ≠ fun _ ↦ ThreePointSpace.left := fun h ↦ hne (Subtype.ext h)
    simp [h1]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Contracting homotopy on `stageComplex m (W)` whenever `W` contains `x[i₀ ↦ c]` for every
`x ∈ W` with `x i₀ = generic`, and avoids the opposite closed point. -/
theorem stageSection_exact_of_toggled_coord (m : ℕ) (k : ℤ) (W : Opens (FinSeqTop.{u} m))
    (i₀ : Fin m) (c : ThreePointSpace.{u}) (hc : c ≠ ThreePointSpace.generic)
    (hclosed : ∀ x : Fin m → ThreePointSpace.{u}, x ∈ W → x i₀ = ThreePointSpace.generic →
      updateCoord x i₀ c ∈ W)
    (havoid : ∀ x : Fin m → ThreePointSpace.{u}, x ∈ W →
      x i₀ = ThreePointSpace.generic ∨ x i₀ = c)
    (g : StageSection.{u} m k W)
    (hg : stageDiffHom.{u} m k W g = 0) :
    ∃ b : StageSection.{u} m (k - 1) W,
      stageDiffHom.{u} m (k - 1) W b =
        ⟨fun x ↦ g.1 ⟨x.1, by omega⟩, fun x hx ↦ g.2 ⟨x.1, by omega⟩ hx⟩ := by
  let h : StageSection.{u} m (k - 1) W :=
    ⟨fun x ↦ if hxW : x.1 ∈ W then
        if hxi : x.1 i₀ = ThreePointSpace.generic then
          koszulSign x.1 i₀ • g.1 ⟨updateCoord x.1 i₀ c, by
            have := nonGenericCount_updateCoord_nonGeneric x.1 i₀ hxi hc
            omega⟩
        else 0
      else 0,
     fun x hx ↦ by simp [hx]⟩
  refine ⟨h, StageSection.ext fun y ↦ ?_⟩
  dsimp [stageDiffHom, h]
  by_cases hyW : y.1 ∈ W
  · rw [ite_eq_left hyW]
    rcases havoid y.1 hyW with hyG | hyC
    · have hupdW : updateCoord y.1 i₀ c ∈ W := hclosed y.1 hyW hyG
      have hyc_deg : (nonGenericCount (updateCoord y.1 i₀ c) : ℤ) = k + 1 := by
        have := nonGenericCount_updateCoord_nonGeneric y.1 i₀ hyG hc
        have hy_deg : (nonGenericCount y.1 : ℤ) = k - 1 + 1 := y.2
        omega
      have hg0 := congrArg (fun s : StageSection.{u} m (k + 1) W ↦
        s.1 ⟨updateCoord y.1 i₀ c, hyc_deg⟩) hg
      dsimp [stageDiffHom] at hg0
      rw [ite_eq_left hupdW] at hg0
      have hmul : koszulSign y.1 i₀ •
          (∑ i : Fin m, if hi : updateCoord y.1 i₀ c i ≠ ThreePointSpace.generic then
            koszulSign (updateCoord y.1 i₀ c) i •
              g.1 ⟨updateCoord (updateCoord y.1 i₀ c) i ThreePointSpace.generic, by
                have := nonGenericCount_updateCoord_generic (updateCoord y.1 i₀ c) i hi
                omega⟩
          else 0) = 0 := by
        rw [hg0, smul_zero]
      rw [Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hmul
      have hself : koszulSign y.1 i₀ •
          (if hi : updateCoord y.1 i₀ c i₀ ≠ ThreePointSpace.generic then
            koszulSign (updateCoord y.1 i₀ c) i₀ •
              g.1 ⟨updateCoord (updateCoord y.1 i₀ c) i₀ ThreePointSpace.generic, by
                have := nonGenericCount_updateCoord_generic (updateCoord y.1 i₀ c) i₀ hi
                omega⟩
          else 0) = g.1 ⟨y.1, by omega⟩ := by
        have hi : updateCoord y.1 i₀ c i₀ ≠ ThreePointSpace.generic := by simp [updateCoord, hc]
        rw [dite_eq_left hi, koszulSign_updateCoord_self, ← mul_smul, koszulSign_sq, one_smul]
        exact congrArg g.1 (Subtype.ext (funext fun r ↦ by
          by_cases hri : r = i₀ <;> simp [updateCoord, hri, hyG]))
      rw [hself] at hmul
      have hrest :
          (∑ i ∈ Finset.univ.erase i₀,
            koszulSign y.1 i₀ •
              (if hi : updateCoord y.1 i₀ c i ≠ ThreePointSpace.generic then
                koszulSign (updateCoord y.1 i₀ c) i •
                  g.1 ⟨updateCoord (updateCoord y.1 i₀ c) i ThreePointSpace.generic, by
                    have := nonGenericCount_updateCoord_generic (updateCoord y.1 i₀ c) i hi
                    omega⟩
              else 0)) =
          -(∑ i : Fin m,
            if hi : y.1 i ≠ ThreePointSpace.generic then
              koszulSign y.1 i •
                (if updateCoord y.1 i ThreePointSpace.generic ∈ W then
                  if hxi : updateCoord y.1 i ThreePointSpace.generic i₀ = ThreePointSpace.generic then
                    koszulSign (updateCoord y.1 i ThreePointSpace.generic) i₀ •
                      g.1 ⟨updateCoord (updateCoord y.1 i ThreePointSpace.generic) i₀ c, by
                        have h1 := nonGenericCount_updateCoord_generic y.1 i hi
                        have h2 := nonGenericCount_updateCoord_nonGeneric
                          (updateCoord y.1 i ThreePointSpace.generic) i₀ hxi hc
                        have hy_deg : (nonGenericCount y.1 : ℤ) = k - 1 + 1 := y.2
                        omega⟩
                  else 0
                else 0)
            else 0) := by
        have hLHS_erase :
            (∑ i : Fin m,
              if hi : y.1 i ≠ ThreePointSpace.generic then
                koszulSign y.1 i •
                  (if updateCoord y.1 i ThreePointSpace.generic ∈ W then
                    if hxi : updateCoord y.1 i ThreePointSpace.generic i₀ = ThreePointSpace.generic then
                      koszulSign (updateCoord y.1 i ThreePointSpace.generic) i₀ •
                        g.1 ⟨updateCoord (updateCoord y.1 i ThreePointSpace.generic) i₀ c, by
                          have h1 := nonGenericCount_updateCoord_generic y.1 i hi
                          have h2 := nonGenericCount_updateCoord_nonGeneric
                            (updateCoord y.1 i ThreePointSpace.generic) i₀ hxi hc
                          have hy_deg : (nonGenericCount y.1 : ℤ) = k - 1 + 1 := y.2
                          omega⟩
                    else 0
                  else 0)
              else 0) =
            ∑ i ∈ Finset.univ.erase i₀,
              if hi : y.1 i ≠ ThreePointSpace.generic then
                koszulSign y.1 i •
                  (if updateCoord y.1 i ThreePointSpace.generic ∈ W then
                    if hxi : updateCoord y.1 i ThreePointSpace.generic i₀ = ThreePointSpace.generic then
                      koszulSign (updateCoord y.1 i ThreePointSpace.generic) i₀ •
                        g.1 ⟨updateCoord (updateCoord y.1 i ThreePointSpace.generic) i₀ c, by
                          have h1 := nonGenericCount_updateCoord_generic y.1 i hi
                          have h2 := nonGenericCount_updateCoord_nonGeneric
                            (updateCoord y.1 i ThreePointSpace.generic) i₀ hxi hc
                          have hy_deg : (nonGenericCount y.1 : ℤ) = k - 1 + 1 := y.2
                          omega⟩
                    else 0
                  else 0)
              else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          simp [hyG]
        rw [hLHS_erase, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi_mem ↦ ?_
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi_mem
        have hupd_eq : updateCoord y.1 i₀ c i = y.1 i := by simp [updateCoord, hne]
        by_cases hyi : y.1 i ≠ ThreePointSpace.generic
        · have hyi' : updateCoord y.1 i₀ c i ≠ ThreePointSpace.generic := by rwa [hupd_eq]
          have hxW : updateCoord y.1 i ThreePointSpace.generic ∈ W :=
            updateCoord_generic_mem_of_isOpen W.isOpen hyW i
          have hxi : updateCoord y.1 i ThreePointSpace.generic i₀ = ThreePointSpace.generic := by
            simp [updateCoord, hne.symm, hyG]
          rw [dite_eq_left hyi', dite_eq_left hyi, ite_eq_left hxW, dite_eq_left hxi, ← mul_smul,
            ← mul_smul, ← neg_smul]
          have hcomm : updateCoord (updateCoord y.1 i₀ c) i ThreePointSpace.generic =
              updateCoord (updateCoord y.1 i ThreePointSpace.generic) i₀ c := by
            unfold updateCoord
            exact Function.update_comm hne.symm c ThreePointSpace.generic y.1
          have hval (h1 h2) : g.1 ⟨updateCoord (updateCoord y.1 i₀ c) i ThreePointSpace.generic, h1⟩ =
              g.1 ⟨updateCoord (updateCoord y.1 i ThreePointSpace.generic) i₀ c, h2⟩ :=
            congrArg g.1 (Subtype.ext hcomm)
          rw [hval _ (by
            have h1 := nonGenericCount_updateCoord_generic y.1 i hyi
            have h2 := nonGenericCount_updateCoord_nonGeneric
              (updateCoord y.1 i ThreePointSpace.generic) i₀ hxi hc
            have hy_deg : (nonGenericCount y.1 : ℤ) = k - 1 + 1 := y.2
            omega)]
          congr 1
          rcases lt_or_gt_of_ne hne with hilt | higt
          · rw [koszulSign_updateCoord_of_gt y.1 hilt c,
              koszulSign_updateCoord_generic_of_lt y.1 hilt hyi]
            ring
          · rw [koszulSign_updateCoord_nonGeneric_of_lt y.1 higt hyG hc,
              koszulSign_updateCoord_of_gt y.1 higt ThreePointSpace.generic]
            ring
        · have hyi' : ¬ updateCoord y.1 i₀ c i ≠ ThreePointSpace.generic := by rwa [hupd_eq]
          simp [hyi, hyi']
      rw [hrest] at hmul
      exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hmul)).symm
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hzero : ∑ i ∈ Finset.univ.erase i₀,
          (if hi : y.1 i ≠ ThreePointSpace.generic then
            koszulSign y.1 i •
              (if updateCoord y.1 i ThreePointSpace.generic ∈ W then
                if hxi : updateCoord y.1 i ThreePointSpace.generic i₀ = ThreePointSpace.generic then
                  koszulSign (updateCoord y.1 i ThreePointSpace.generic) i₀ •
                    g.1 ⟨updateCoord (updateCoord y.1 i ThreePointSpace.generic) i₀ c, by
                      have h1 := nonGenericCount_updateCoord_generic y.1 i hi
                      have h2 := nonGenericCount_updateCoord_nonGeneric
                        (updateCoord y.1 i ThreePointSpace.generic) i₀ hxi hc
                      have hy_deg : (nonGenericCount y.1 : ℤ) = k - 1 + 1 := y.2
                      omega⟩
                else 0
              else 0)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi_mem ↦ ?_
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi_mem
        have hxi : updateCoord y.1 i ThreePointSpace.generic i₀ ≠ ThreePointSpace.generic := by
          simp [updateCoord, hne.symm, hyC, hc]
        split_ifs <;> simp_all
      rw [hzero, add_zero]
      have hyi₀ : y.1 i₀ ≠ ThreePointSpace.generic := by simp [hyC, hc]
      have hxW : updateCoord y.1 i₀ ThreePointSpace.generic ∈ W :=
        updateCoord_generic_mem_of_isOpen W.isOpen hyW i₀
      have hxi : updateCoord y.1 i₀ ThreePointSpace.generic i₀ = ThreePointSpace.generic := by
        simp [updateCoord]
      rw [dite_eq_left hyi₀, ite_eq_left hxW, dite_eq_left hxi, koszulSign_updateCoord_self,
        ← mul_smul, koszulSign_sq, one_smul]
      exact congrArg g.1 (Subtype.ext (funext fun r ↦ by
        by_cases hri : r = i₀ <;> simp [updateCoord, hri, hyC]))
  · rw [ite_eq_right hyW, g.2 ⟨y.1, by omega⟩ hyW]

end StageComplexes

/-! ### Section 3: The proper base change square and unbounded counterexample -/

section CounterexampleSquare

attribute [local instance] Classical.propDecidable

/-- The compact coherent space `S^ℕ = ThreePointSpace.Sequences` in `TopCat.{u}`. -/
abbrev SeqSpace : TopCat.{u} :=
  TopCat.of ThreePointSpace.Sequences.{u}

/-- The lifted unit interval `[0, 1]` in `TopCat.{u}`. -/
abbrev IntervalSpace : TopCat.{u} :=
  TopCat.of (ULift.{u, 0} unitInterval)

/-- The product space `S^ℕ × [0, 1]` in `TopCat.{u}`. -/
abbrev TotalSpace : TopCat.{u} :=
  TopCat.of (ThreePointSpace.Sequences.{u} × ULift.{u, 0} unitInterval)

/-- The one-point space `*` in `TopCat.{u}`. -/
abbrev PointSpace : TopCat.{u} :=
  TopCat.of PUnit.{u + 1}

instance instCompactSpace_seqSpace : CompactSpace SeqSpace.{u} :=
  Pi.compactSpace

instance instLocallyCompactSpace_seqSpace : LocallyCompactSpace SeqSpace.{u} :=
  LocallyCompactSpace.of_hasBasis
    (fun _ ↦ (TopologicalSpace.IsTopologicalBasis.nhds_hasBasis
      (PrespectralSpace.isTopologicalBasis (X := ThreePointSpace.Sequences.{u}))))
    (fun _ _ h ↦ h.1.2)

instance instCompactSpace_intervalSpace : CompactSpace IntervalSpace.{u} :=
  Homeomorph.ulift.symm.compactSpace

instance instT2Space_intervalSpace : T2Space IntervalSpace.{u} :=
  Homeomorph.ulift.symm.t2Space

instance instLocallyCompactSpace_intervalSpace : LocallyCompactSpace IntervalSpace.{u} :=
  WeaklyLocallyCompactSpace.locallyCompactSpace

instance instCompactSpace_totalSpace : CompactSpace TotalSpace.{u} :=
  instCompactSpaceProd

instance instLocallyCompactSpace_totalSpace : LocallyCompactSpace TotalSpace.{u} :=
  Prod.locallyCompactSpace _ _

/-- Proper projection `π : S^ℕ × [0, 1] ⟶ [0, 1]`. -/
@[expose] def projMap : TotalSpace.{u} ⟶ IntervalSpace.{u} :=
  TopCat.ofHom ContinuousMap.snd

/-- Closed inclusion `ψ : * ↪ [0, 1]` of the point `0`. -/
@[expose] def zeroIncl : PointSpace.{u} ⟶ IntervalSpace.{u} :=
  TopCat.ofHom (ContinuousMap.const _ (ULift.up (0 : unitInterval)))

/-- Proper projection `π' : S^ℕ ⟶ *`. -/
@[expose] def fiberProj : SeqSpace.{u} ⟶ PointSpace.{u} :=
  TopCat.ofHom (ContinuousMap.const _ PUnit.unit)

/-- Closed inclusion `ψ' : S^ℕ ↪ S^ℕ × [0, 1]` of the fiber `S^ℕ × {0}`. -/
@[expose] def fiberIncl : SeqSpace.{u} ⟶ TotalSpace.{u} :=
  TopCat.ofHom ⟨fun s ↦ (s, ULift.up (0 : unitInterval)),
    continuous_id.prodMk continuous_const⟩

theorem square_comm : fiberIncl.{u} ≫ projMap.{u} = fiberProj.{u} ≫ zeroIncl.{u} := rfl

theorem isProperMap_projMap : IsProperMap (projMap.{u}) :=
  isProperMap_snd_of_compactSpace

theorem isProperMap_fiberProj : IsProperMap (fiberProj.{u}) :=
  isProperMap_const PUnit.unit

theorem isClosedEmbedding_zeroIncl : IsClosedEmbedding (zeroIncl.{u}) :=
  (zeroIncl.{u}.hom.continuous).isClosedEmbedding fun _ _ _ ↦ Subsingleton.elim _ _

theorem isClosedEmbedding_fiberIncl : IsClosedEmbedding (fiberIncl.{u}) := by
  refine ⟨⟨?_, fun _ _ h ↦ congrArg Prod.fst h⟩, ?_⟩
  · refine (isInducing_iff _).mpr ?_
    refine le_antisymm (continuous_iff_le_induced.mp fiberIncl.{u}.hom.continuous) ?_
    intro U hU
    refine ⟨U ×ˢ Set.univ, hU.prod isOpen_univ, ?_⟩
    ext s; simp [fiberIncl]
  · have hrange : Set.range (fiberIncl.{u} : SeqSpace.{u} → TotalSpace.{u}) =
        Prod.snd ⁻¹' {ULift.up (0 : unitInterval)} := by
      ext ⟨s, r⟩
      simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff, fiberIncl]
      exact ⟨fun ⟨t, ht⟩ ↦ (congrArg Prod.snd ht).symm, fun hr ↦ ⟨s, Prod.ext rfl hr.symm⟩⟩
    rw [hrange]
    exact isClosed_singleton.preimage continuous_snd

/-- The square `S^ℕ × {0} ↪ S^ℕ × [0, 1] ⟶ [0, 1] ↩ {0}` is Cartesian in `TopCat.{u}`. -/
theorem isPullback_square :
    IsPullback fiberIncl.{u} fiberProj.{u} projMap.{u} zeroIncl.{u} := by
  refine IsPullback.of_isLimit (f := projMap.{u}) (g := zeroIncl.{u})
    (c := PullbackCone.mk fiberIncl.{u} fiberProj.{u} square_comm) ?_
  refine PullbackCone.IsLimit.mk square_comm
    (fun s ↦ TopCat.ofHom ⟨fun z ↦ (s.fst z).1, continuous_fst.comp s.fst.hom.continuous⟩)
    (fun s ↦ TopCat.hom_ext (ContinuousMap.ext fun z ↦ by
      have h := congrArg (fun f : s.pt ⟶ IntervalSpace.{u} ↦ f z) s.condition
      exact Prod.ext rfl h.symm))
    (fun s ↦ TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl))
    (fun s m hm1 _ ↦ TopCat.hom_ext (ContinuousMap.ext fun z ↦ by
      have h := congrArg (fun f : s.pt ⟶ TotalSpace.{u} ↦ (f z).1) hm1
      simpa [fiberIncl] using h))

/-- Height `1 / (m + 1) ∈ [0, 1]`. -/
@[expose] def stageHeight (m : ℕ) : unitInterval :=
  ⟨1 / ((m : ℝ) + 1), by positivity, by
    rw [div_le_one (by positivity)]
    linarith⟩

/-- Continuous embedding `e_m : S^m ↪ S^ℕ × [0, 1]` at height `1 / (m + 1)`. -/
@[expose] def stageIncl (m : ℕ) : FinSeqTop.{u} m ⟶ TotalSpace.{u} :=
  TopCat.ofHom
    (ContinuousMap.mk
      (fun (x : Fin m → ThreePointSpace.{u}) ↦
        (fun i ↦ if h : i < m then x ⟨i, h⟩ else ThreePointSpace.left,
         ULift.up (stageHeight m)))
      ((continuous_pi fun i ↦ by
        by_cases h : i < m
        · simp only [h, ↓reduceDIte]
          exact continuous_apply (⟨i, h⟩ : Fin m)
        · simp only [h, ↓reduceDIte]
          exact continuous_const).prodMk continuous_const))

/-- The `m`-th shifted stage complex `(e_m)_* K_m[m]` on `S^ℕ × [0, 1]`. -/
@[expose] def shiftedStageComplex (m : ℕ) :
    CochainComplex (TotalSpace.{u}.Sheaf AddCommGrpCat.{u}) ℤ :=
  (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (stageIncl m)).mapHomologicalComplex
    (.up ℤ)).obj (stageComplex.{u} m))⟦(m : ℤ)⟧

private theorem shiftedStageComplex_d_apply (m : ℕ) {i j : ℤ} (hij : i + 1 = j)
    (U : Opens TotalSpace.{u})
    (s : StageSection.{u} m (i + (m : ℤ)) ((Opens.map (stageIncl m)).obj U))
    (y : StageVertex.{u} m (j + (m : ℤ))) :
    (((shiftedStageComplex.{u} m).d i j).1.app (op U) s).1 y =
      ((m : ℤ).negOnePow : ℤ) •
        (stageDiffHom.{u} m (i + (m : ℤ)) ((Opens.map (stageIncl m)).obj U) s).1
          ⟨y.1, by have := y.2; omega⟩ := by
  have hrel : (i + (m : ℤ)) + 1 = j + (m : ℤ) := by omega
  change ((m : ℤ).negOnePow : ℤ) •
    ((((stageComplex.{u} m).d (i + (m : ℤ)) (j + (m : ℤ))).1.app
      (op ((Opens.map (stageIncl m)).obj U))) s).1 y = _
  rw [stageComplex_d_apply m hrel]

instance instIsKInjective_shiftedStageComplex (m : ℕ) :
    (shiftedStageComplex.{u} m).IsKInjective := by
  dsimp only [shiftedStageComplex]
  infer_instance

instance instInjective_shiftedStageComplex_X (m : ℕ) (k : ℤ) :
    Injective ((shiftedStageComplex.{u} m).X k) :=
  injective_of_rightAdjoint
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (stageIncl m))
    ((stageComplex.{u} m).X (k + (m : ℤ)))

/-- The unbounded-below K-injective counterexample complex `∏_m (e_m)_* K_m[m]` on
`S^ℕ × [0, 1]`. -/
@[expose] def counterexampleComplex :
    CochainComplex (TotalSpace.{u}.Sheaf AddCommGrpCat.{u}) ℤ :=
  ∏ᶜ (fun m : ULift.{u} ℕ ↦ shiftedStageComplex.{u} m.down)

instance instIsKInjective_counterexampleComplex : counterexampleComplex.{u}.IsKInjective :=
  isKInjective_pi _

instance instInjective_counterexampleComplex_X (k : ℤ) :
    Injective (counterexampleComplex.{u}.X k) := by
  let D := Discrete.functor (fun m : ULift.{u} ℕ ↦ shiftedStageComplex.{u} m.down)
  have hLim : IsLimit ((HomologicalComplex.eval _ (.up ℤ) k).mapCone (limit.cone D)) :=
    isLimitOfPreserves (HomologicalComplex.eval _ (.up ℤ) k) (limit.isLimit D)
  let α : D ⋙ HomologicalComplex.eval _ (.up ℤ) k ≅
      Discrete.functor (fun m : ULift.{u} ℕ ↦ (shiftedStageComplex.{u} m.down).X k) :=
    Discrete.natIso fun _ ↦ Iso.refl _
  have hLim' : IsLimit ((Cone.postcompose α.hom).obj
      ((HomologicalComplex.eval _ (.up ℤ) k).mapCone (limit.cone D))) :=
    (IsLimit.postcomposeHomEquiv α _).symm hLim
  have e : counterexampleComplex.{u}.X k ≅
      ∏ᶜ (fun m : ULift.{u} ℕ ↦ (shiftedStageComplex.{u} m.down).X k) :=
    IsLimit.conePointUniqueUpToIso hLim' (limit.isLimit _)
  have : Injective (∏ᶜ (fun m : ULift.{u} ℕ ↦ (shiftedStageComplex.{u} m.down).X k)) :=
    injective_pi _
  exact Injective.of_iso e.symm this

private def counterexampleSectionCone (U : Opens TotalSpace.{u}) (k : ℤ) :
    Cone (Discrete.functor (fun m : ULift.{u} ℕ ↦
      AddCommGrpCat.of (StageSection.{u} m.down (k + (m.down : ℤ))
        ((Opens.map (stageIncl m.down)).obj U)))) where
  pt := (counterexampleComplex.{u}.X k).obj.obj (op U)
  π := Discrete.natTrans fun ⟨m⟩ ↦
    ((Pi.π (fun n : ULift.{u} ℕ ↦ shiftedStageComplex.{u} n.down) m).f k).1.app (op U)

private def counterexampleSectionIsLimit (U : Opens TotalSpace.{u}) (k : ℤ) :
    IsLimit (counterexampleSectionCone.{u} U k) := by
  let D := Discrete.functor (fun m : ULift.{u} ℕ ↦ shiftedStageComplex.{u} m.down)
  have : (TopCat.Sheaf.forget AddCommGrpCat.{u} TotalSpace.{u}).IsRightAdjoint :=
    (sheafificationAdjunction _ _).isRightAdjoint
  let hLim1 := isLimitOfPreserves (HomologicalComplex.eval _ (.up ℤ) k) (limit.isLimit D)
  let hLim2 := isLimitOfPreserves (TopCat.Sheaf.forget AddCommGrpCat.{u} TotalSpace.{u}) hLim1
  let hLim3 := isLimitOfPreserves ((CategoryTheory.evaluation _ _).obj (op U)) hLim2
  let α : ((D ⋙ HomologicalComplex.eval _ (.up ℤ) k) ⋙
        TopCat.Sheaf.forget AddCommGrpCat.{u} TotalSpace.{u}) ⋙
        (CategoryTheory.evaluation _ _).obj (op U) ≅
      Discrete.functor (fun m : ULift.{u} ℕ ↦
        AddCommGrpCat.of (StageSection.{u} m.down (k + (m.down : ℤ))
          ((Opens.map (stageIncl m.down)).obj U))) :=
    Discrete.natIso fun _ ↦ Iso.refl _
  let hLim4 := (IsLimit.postcomposeHomEquiv α _).symm hLim3
  refine IsLimit.ofIsoLimit hLim4 (Cone.ext (Iso.refl _) fun ⟨m⟩ ↦ ?_)
  simp [counterexampleSectionCone, α]
  rfl

/-- Coordinate isomorphism for sections of `counterexampleComplex` over an open `U`. -/
def counterexampleSectionIso (U : Opens TotalSpace.{u}) (k : ℤ) :
    (counterexampleComplex.{u}.X k).obj.obj (op U) ≅
      AddCommGrpCat.of (∀ m : ULift.{u} ℕ,
        StageSection.{u} m.down (k + (m.down : ℤ)) ((Opens.map (stageIncl m.down)).obj U)) :=
  IsLimit.conePointUniqueUpToIso (counterexampleSectionIsLimit U k)
    (AddCommGrpCat.HasLimit.productLimitCone (fun m : ULift.{u} ℕ ↦
      AddCommGrpCat.of (StageSection.{u} m.down (k + (m.down : ℤ))
        ((Opens.map (stageIncl m.down)).obj U)))).isLimit

theorem counterexampleSectionIso_hom_apply (U : Opens TotalSpace.{u}) (k : ℤ)
    (s : (counterexampleComplex.{u}.X k).obj.obj (op U)) (m : ULift.{u} ℕ) :
    (counterexampleSectionIso U k).hom s m =
      ((Pi.π (fun n : ULift.{u} ℕ ↦ shiftedStageComplex.{u} n.down) m).f k).1.app (op U) s := by
  let F : ULift.{u} ℕ → AddCommGrpCat.{u} := fun m ↦
    AddCommGrpCat.of (StageSection.{u} m.down (k + (m.down : ℤ))
      ((Opens.map (stageIncl m.down)).obj U))
  have hcomp := IsLimit.conePointUniqueUpToIso_hom_comp
    (counterexampleSectionIsLimit U k)
    (AddCommGrpCat.HasLimit.productLimitCone F).isLimit ⟨m⟩
  exact ConcreteCategory.congr_hom hcomp s

theorem counterexampleSectionIso_naturality_d (U : Opens TotalSpace.{u}) (k₁ k₂ : ℤ)
    (s : (counterexampleComplex.{u}.X k₁).obj.obj (op U)) (m : ULift.{u} ℕ) :
    (counterexampleSectionIso U k₂).hom
      ((counterexampleComplex.{u}.d k₁ k₂).1.app (op U) s) m =
      ((shiftedStageComplex.{u} m.down).d k₁ k₂).1.app (op U)
        ((counterexampleSectionIso U k₁).hom s m) := by
  rw [counterexampleSectionIso_hom_apply, counterexampleSectionIso_hom_apply]
  have hcomm := congrArg (fun t ↦ t.1.app (op U))
    ((Pi.π (fun n : ULift.{u} ℕ ↦ shiftedStageComplex.{u} n.down) m).comm k₁ k₂)
  exact ConcreteCategory.congr_hom hcomm.symm s

theorem counterexampleSectionIso_naturality_res {U V : Opens TotalSpace.{u}} (hVU : V ≤ U) (k : ℤ)
    (s : (counterexampleComplex.{u}.X k).obj.obj (op U)) (m : ULift.{u} ℕ) :
    (counterexampleSectionIso V k).hom
      ((counterexampleComplex.{u}.X k).obj.map (homOfLE hVU).op s) m =
      StageSection.restrict (show (Opens.map (stageIncl m.down)).obj V ≤
        (Opens.map (stageIncl m.down)).obj U from fun _ hx ↦ hVU hx)
        ((counterexampleSectionIso U k).hom s m) := by
  rw [counterexampleSectionIso_hom_apply, counterexampleSectionIso_hom_apply]
  have hnat := ((Pi.π (fun n : ULift.{u} ℕ ↦ shiftedStageComplex.{u} n.down) m).f k).1.naturality
    (homOfLE hVU).op
  exact ConcreteCategory.congr_hom hnat s

/-- Smallest open neighborhood of a point of `ThreePointSpace`. -/
@[expose] def minOpenNhd : ThreePointSpace.{u} → Set ThreePointSpace.{u}
  | .generic => {ThreePointSpace.generic}
  | .left => {ThreePointSpace.generic, ThreePointSpace.left}
  | .right => {ThreePointSpace.generic, ThreePointSpace.right}

theorem isOpen_minOpenNhd (t : ThreePointSpace.{u}) : IsOpen (minOpenNhd t) := by
  cases t with
  | generic =>
    have h : ({ThreePointSpace.generic.{u}} : Set ThreePointSpace.{u}) =
        {ThreePointSpace.generic, ThreePointSpace.left} ∩
          {ThreePointSpace.generic, ThreePointSpace.right} := by
      ext x; cases x <;> simp
    rw [minOpenNhd, h]
    exact ThreePointSpace.isOpen_generic_left.inter ThreePointSpace.isOpen_generic_right
  | left => exact ThreePointSpace.isOpen_generic_left
  | right => exact ThreePointSpace.isOpen_generic_right

theorem mem_minOpenNhd (t : ThreePointSpace.{u}) : t ∈ minOpenNhd t := by
  cases t <;> simp [minOpenNhd]

theorem minOpenNhd_subset {t : ThreePointSpace.{u}} {W : Set ThreePointSpace.{u}}
    (hW : IsOpen W) (ht : t ∈ W) : minOpenNhd t ⊆ W := by
  intro x hx
  have hg := ThreePointSpace.generic_mem_of_isOpen hW ht
  cases t with
  | generic => simpa [minOpenNhd] using hx ▸ ht
  | left => rcases hx with rfl | rfl <;> assumption
  | right => rcases hx with rfl | rfl <;> assumption

set_option backward.isDefEq.respectTransparency false in
/-- Helper: exactness of `counterexampleComplex` at the stalk `(s, 0)` in every degree `k`. -/
theorem exactAt_stalk_fiber_counterexampleComplex (s : ThreePointSpace.Sequences.{u}) (k : ℤ) :
    (((TopCat.Sheaf.forget AddCommGrpCat.{u} TotalSpace.{u} ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u}
        (s, ULift.up (0 : unitInterval))).mapHomologicalComplex
        (.up ℤ)).obj counterexampleComplex.{u}).ExactAt k := by
  rw [HomologicalComplex.exactAt_iff' _ (k - 1) k (k + 1) (by simp) (by simp)]
  rw [ShortComplex.ab_exact_iff]
  intro α hα
  let x₀ : TotalSpace.{u} := (s, ULift.up (0 : unitInterval))
  obtain ⟨U, hxU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq
    (counterexampleComplex.{u}.X k).presheaf α
  have hα' : ((counterexampleComplex.{u}.X (k + 1)).presheaf).germ U x₀ hxU
      ((counterexampleComplex.{u}.d k (k + 1)).1.app (op U) a) = 0 := by
    have hmap := TopCat.Presheaf.stalkFunctor_map_germ_apply U x₀ hxU
      (counterexampleComplex.{u}.d k (k + 1)).hom a
    exact hmap.symm.trans hα
  have hα'' : ((counterexampleComplex.{u}.X (k + 1)).presheaf).germ U x₀ hxU
      ((counterexampleComplex.{u}.d k (k + 1)).1.app (op U) a) =
      ((counterexampleComplex.{u}.X (k + 1)).presheaf).germ U x₀ hxU 0 := by
    simpa [map_zero] using hα'
  obtain ⟨U', hxU', iU', _, hda0⟩ := TopCat.Presheaf.germ_eq
    (counterexampleComplex.{u}.X (k + 1)).presheaf x₀ hxU hxU
    ((counterexampleComplex.{u}.d k (k + 1)).1.app (op U) a) 0 hα''
  have hU'U : U' ≤ U := leOfHom iU'
  obtain ⟨A, B, hAo, hBo, hxA, hxB, hAB⟩ :=
    isOpen_prod_iff.mp U'.isOpen s (ULift.up (0 : unitInterval)) hxU'
  obtain ⟨I, w, hw, hIw⟩ := isOpen_pi_iff.mp hAo s hxA
  have hB0 : (0 : unitInterval) ∈ (ULift.up ⁻¹' B : Set unitInterval) := hxB
  have hBo' : IsOpen (ULift.up ⁻¹' B : Set unitInterval) := hBo.preimage continuous_uliftUp
  obtain ⟨ε, hεpos, hεB⟩ := Metric.isOpen_iff.mp hBo' 0 hB0
  let M : ℕ := max (I.sup id + 1) (max 1 (1 - k).toNat)
  let δ : ℝ := min ε (1 / ((M : ℝ) + 1))
  have hδpos : 0 < δ := lt_min hεpos (by positivity)
  let Vset : Set TotalSpace.{u} :=
    {p | (∀ j : Fin M, p.1 j ∈ minOpenNhd (s j)) ∧ (p.2.down : ℝ) < δ}
  have hVopen : IsOpen Vset := by
    have h1 : IsOpen {t : ThreePointSpace.Sequences.{u} | ∀ j : Fin M, t j ∈ minOpenNhd (s j)} := by
      have heq : {t : ThreePointSpace.Sequences.{u} | ∀ j : Fin M, t j ∈ minOpenNhd (s j)} =
          ⋂ j : Fin M, (fun t : ThreePointSpace.Sequences.{u} ↦ t j) ⁻¹' minOpenNhd (s j) := by
        ext t; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun j ↦
        (isOpen_minOpenNhd (s j)).preimage (continuous_apply (j : ℕ))
    have h2 : IsOpen {r : ULift.{u, 0} unitInterval | (r.down : ℝ) < δ} :=
      isOpen_Iio.preimage (continuous_subtype_val.comp continuous_uliftDown)
    exact h1.prod h2
  let V : Opens TotalSpace.{u} := ⟨Vset, hVopen⟩
  have hxV : x₀ ∈ V := ⟨fun j ↦ mem_minOpenNhd (s j), by simpa [x₀] using hδpos⟩
  have hVU' : V ≤ U' := by
    intro ⟨t, r⟩ ⟨ht, hr⟩
    apply hAB
    refine ⟨hIw fun i hi ↦ ?_, ?_⟩
    · have him : i < M := by
        have h1 : i ≤ I.sup id := Finset.le_sup (f := id) hi
        omega
      exact minOpenNhd_subset (hw i hi).1 (hw i hi).2 (ht ⟨i, him⟩)
    · apply hεB
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hr0 : (0 : ℝ) ≤ (r.down : ℝ) := r.down.2.1
      have hrlt : (r.down : ℝ) < ε := lt_of_lt_of_le hr (min_le_left _ _)
      rw [show ((r.down : ℝ) - ((0 : unitInterval) : ℝ)) = (r.down : ℝ) by simp]
      rwa [abs_of_nonneg hr0]
  have hVU : V ≤ U := hVU'.trans hU'U
  let aV : (counterexampleComplex.{u}.X k).obj.obj (op V) :=
    (counterexampleComplex.{u}.X k).obj.map (homOfLE hVU).op a
  have hdaV : (counterexampleComplex.{u}.d k (k + 1)).1.app (op V) aV = 0 := by
    have hnat := (counterexampleComplex.{u}.d k (k + 1)).1.naturality (homOfLE hVU).op
    have h1 := ConcreteCategory.congr_hom hnat a
    simp only [ConcreteCategory.comp_apply] at h1
    dsimp [aV]
    rw [h1]
    have hcomp := ConcreteCategory.congr_hom
      ((counterexampleComplex.{u}.X (k + 1)).obj.map_comp iU'.op (homOfLE hVU').op)
      ((counterexampleComplex.{u}.d k (k + 1)).1.app (op U) a)
    simp only [ConcreteCategory.comp_apply] at hcomp
    have hsub : iU'.op ≫ (homOfLE hVU').op = (homOfLE hVU).op := Subsingleton.elim _ _
    rw [hsub] at hcomp
    rw [hcomp, hda0, map_zero, map_zero]
  have hsolve : ∀ m : ULift.{u} ℕ,
      ∃ b : StageSection.{u} m.down ((k - 1) + (m.down : ℤ))
          ((Opens.map (stageIncl m.down)).obj V),
        ((shiftedStageComplex.{u} m.down).d (k - 1) k).1.app (op V) b =
          (counterexampleSectionIso V k).hom aV m := by
    intro ⟨m⟩
    let W : Opens (FinSeqTop.{u} m) := (Opens.map (stageIncl m)).obj V
    have hdm : ((shiftedStageComplex.{u} m).d k (k + 1)).1.app (op V)
        ((counterexampleSectionIso V k).hom aV ⟨m⟩) = 0 := by
      rw [← counterexampleSectionIso_naturality_d V k (k + 1) aV ⟨m⟩, hdaV, map_zero]
      rfl
    by_cases hm : m ≤ M
    · have hWempty : ∀ x : Fin m → ThreePointSpace.{u}, x ∉ W := by
        intro x hx
        have hlt : (stageHeight m : ℝ) < δ := hx.2
        have hle : δ ≤ 1 / ((M : ℝ) + 1) := min_le_right _ _
        have hge : 1 / ((M : ℝ) + 1) ≤ (stageHeight m : ℝ) := by
          dsimp [stageHeight]
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
        linarith
      refine ⟨0, StageSection.ext fun x ↦ ?_⟩
      change (((shiftedStageComplex.{u} m).d (k - 1) k).1.app (op V)
          (0 : ((shiftedStageComplex.{u} m).X (k - 1)).obj.obj (op V))).1 x = _
      rw [map_zero]
      exact (((counterexampleSectionIso V k).hom aV ⟨m⟩).2 x (hWempty x.1)).symm
    · have hMlt : M < m := Nat.lt_of_not_le hm
      by_cases hallG : ∀ j : Fin M, s j = ThreePointSpace.generic
      · have hNo : ∀ x : StageVertex.{u} m (k + (m : ℤ)), x.1 ∉ W := by
          intro x hx
          have hsub : (Finset.univ.filter fun i : Fin m ↦ x.1 i ≠ ThreePointSpace.generic) ⊆
              Finset.univ.filter (fun i : Fin m ↦ M ≤ i.1) := by
            intro i hi
            rw [Finset.mem_filter] at hi ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            by_contra hlt
            have hlt' : i.1 < M := Nat.lt_of_not_le hlt
            have hmem := hx.1 ⟨i.1, hlt'⟩
            have hidx : (stageIncl m x.1).1 i.1 = x.1 i := by
              simp [stageIncl, i.2]
            rw [hidx, hallG ⟨i.1, hlt'⟩, minOpenNhd, Set.mem_singleton_iff] at hmem
            exact hi.2 hmem
          have hcard1 : nonGenericCount x.1 ≤
              (Finset.univ.filter (fun i : Fin m ↦ M ≤ i.1)).card :=
            Finset.card_le_card hsub
          have hcard2 : (Finset.univ.filter (fun i : Fin m ↦ M ≤ i.1)).card + M = m := by
            have hcompl : (Finset.univ.filter (fun i : Fin m ↦ i.1 < M)).card = M := by
              have hbij : Finset.univ.filter (fun i : Fin m ↦ i.1 < M) =
                  Finset.univ.image (fun j : Fin M ↦ (⟨j.1, lt_trans j.2 hMlt⟩ : Fin m)) := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                exact ⟨fun h ↦ ⟨⟨i.1, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
              rw [hbij, Finset.card_image_of_injective]
              · simp
              · intro j₁ j₂ h
                exact Fin.ext (show j₁.1 = j₂.1 from congrArg (fun t : Fin m ↦ t.1) h)
            have hunion : (Finset.univ.filter fun i : Fin m ↦ M ≤ i.1) ∪
                (Finset.univ.filter fun i : Fin m ↦ i.1 < M) = Finset.univ := by
              ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                iff_true]; omega
            have hdisj : Disjoint (Finset.univ.filter fun i : Fin m ↦ M ≤ i.1)
                (Finset.univ.filter fun i : Fin m ↦ i.1 < M) := by
              rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
            have hsum := Finset.card_union_of_disjoint hdisj
            rw [hunion, Finset.card_univ, Fintype.card_fin, hcompl] at hsum
            exact hsum.symm
          have hkM : (1 : ℤ) - k ≤ (M : ℤ) := by omega
          have hxeq : (nonGenericCount x.1 : ℤ) = k + (m : ℤ) := x.2
          omega
        refine ⟨0, StageSection.ext fun x ↦ ?_⟩
        change (((shiftedStageComplex.{u} m).d (k - 1) k).1.app (op V)
            (0 : ((shiftedStageComplex.{u} m).X (k - 1)).obj.obj (op V))).1 x = _
        rw [map_zero]
        exact (((counterexampleSectionIso V k).hom aV ⟨m⟩).2 x (hNo x)).symm
      · push Not at hallG
        obtain ⟨j₀, hj₀⟩ := hallG
        let i₀ : Fin m := ⟨j₀.1, lt_trans j₀.2 hMlt⟩
        have hclosed : ∀ x : Fin m → ThreePointSpace.{u}, x ∈ W →
            x i₀ = ThreePointSpace.generic → updateCoord x i₀ (s j₀) ∈ W := by
          intro x hx _
          refine ⟨fun j ↦ ?_, hx.2⟩
          by_cases hjj : j = j₀
          · subst hjj
            have : (stageIncl m (updateCoord x i₀ (s j))).1 j.1 = s j := by
              simp [stageIncl, i₀, updateCoord, lt_trans j.2 hMlt]
            rw [this]
            exact mem_minOpenNhd (s j)
          · have hneq : (⟨j.1, lt_trans j.2 hMlt⟩ : Fin m) ≠ i₀ := fun h ↦
              hjj (Fin.ext (show j.1 = j₀.1 from congrArg (fun t : Fin m ↦ t.1) h))
            have : (stageIncl m (updateCoord x i₀ (s j₀))).1 j.1 = (stageIncl m x).1 j.1 := by
              simp [stageIncl, i₀, updateCoord, lt_trans j.2 hMlt, hneq]
            rw [this]
            exact hx.1 j
        have havoid : ∀ x : Fin m → ThreePointSpace.{u}, x ∈ W →
            x i₀ = ThreePointSpace.generic ∨ x i₀ = s j₀ := by
          intro x hx
          have hmem := hx.1 j₀
          have : (stageIncl m x).1 j₀.1 = x i₀ := by
            simp [stageIncl, i₀, lt_trans j₀.2 hMlt]
          rw [this] at hmem
          cases hsj : s j₀ with
          | generic => exact (hj₀ hsj).elim
          | left => rw [hsj, minOpenNhd] at hmem; simpa using hmem
          | right => rw [hsj, minOpenNhd] at hmem; simpa using hmem
        have hsign_sq : ((m : ℤ).negOnePow : ℤ) * ((m : ℤ).negOnePow : ℤ) = 1 := by
          rcases Int.units_eq_one_or (m : ℤ).negOnePow with h | h <;> simp [h]
        have hdiff0 : stageDiffHom.{u} m (k + (m : ℤ)) W
            ((counterexampleSectionIso V k).hom aV ⟨m⟩) = 0 := by
          apply StageSection.ext
          intro y
          have hy' := congrArg (fun t : StageSection.{u} m ((k + 1) + (m : ℤ)) W ↦
            t.1 ⟨y.1, by have := y.2; omega⟩) hdm
          rw [shiftedStageComplex_d_apply m rfl V _ _] at hy'
          have hmul := congrArg (((m : ℤ).negOnePow : ℤ) • ·) hy'
          rw [smul_smul, hsign_sq, one_smul] at hmul
          simpa using hmul
        obtain ⟨b₀, hb₀⟩ := stageSection_exact_of_toggled_coord m (k + (m : ℤ)) W i₀ (s j₀) hj₀
          hclosed havoid ((counterexampleSectionIso V k).hom aV ⟨m⟩) hdiff0
        let b : StageSection.{u} m ((k - 1) + (m : ℤ)) W :=
          ((m : ℤ).negOnePow : ℤ) •
            ⟨fun x ↦ b₀.1 ⟨x.1, by have := x.2; omega⟩,
             fun x hx ↦ b₀.2 ⟨x.1, by have := x.2; omega⟩ hx⟩
        refine ⟨b, StageSection.ext fun y ↦ ?_⟩
        rw [shiftedStageComplex_d_apply m (by omega : (k - 1) + 1 = k) V b y]
        have hlin : (stageDiffHom.{u} m ((k - 1) + (m : ℤ)) W b).1
            ⟨y.1, by have := y.2; dsimp only at this ⊢; omega⟩ =
            ((m : ℤ).negOnePow : ℤ) •
              (stageDiffHom.{u} m ((k + (m : ℤ)) - 1) W b₀).1
                ⟨y.1, by have := y.2; dsimp only at this ⊢; omega⟩ := by
          dsimp [b]
          rw [map_zsmul]
          congr 1
        rw [hlin, smul_smul, hsign_sq, one_smul]
        exact congrArg (fun t : StageSection.{u} m _ W ↦
          t.1 ⟨y.1, by have := y.2; dsimp only at this ⊢; omega⟩) hb₀
  choose bFam hbFam using hsolve
  let bV : (counterexampleComplex.{u}.X (k - 1)).obj.obj (op V) :=
    (counterexampleSectionIso V (k - 1)).inv bFam
  refine ⟨((counterexampleComplex.{u}.X (k - 1)).presheaf).germ V x₀ hxV bV, ?_⟩
  have hdbV : (counterexampleComplex.{u}.d (k - 1) k).1.app (op V) bV = aV := by
    apply (AddCommGrpCat.mono_iff_injective (counterexampleSectionIso V k).hom).mp inferInstance
    funext m
    rw [counterexampleSectionIso_naturality_d V (k - 1) k bV m]
    have hinv : (counterexampleSectionIso V (k - 1)).hom bV m = bFam m :=
      congrFun (ConcreteCategory.congr_hom (counterexampleSectionIso V (k - 1)).inv_hom_id bFam) m
    rw [hinv]
    exact hbFam m
  have hg1 : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀).map
      (counterexampleComplex.{u}.d (k - 1) k).1)
      (((counterexampleComplex.{u}.X (k - 1)).presheaf).germ V x₀ hxV bV) =
      ((counterexampleComplex.{u}.X k).presheaf).germ V x₀ hxV aV := by
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, hdbV]
  have hg2 : ((counterexampleComplex.{u}.X k).presheaf).germ V x₀ hxV aV =
      ((counterexampleComplex.{u}.X k).presheaf).germ U x₀ hxU a :=
    TopCat.Presheaf.germ_res_apply _ (homOfLE hVU) x₀ hxV a
  exact hg1.trans hg2

/-- Pulling `counterexampleComplex` back to the fiber `S^ℕ × {0}` produces an acyclic complex. -/
theorem acyclic_pullback_fiberIncl_counterexampleComplex :
    (((TopCat.Sheaf.pullback AddCommGrpCat.{u} fiberIncl.{u}).mapHomologicalComplex
      (.up ℤ)).obj counterexampleComplex.{u}).Acyclic := by
  intro k
  rw [exactAt_pullback_iff]
  intro s
  exact exactAt_stalk_fiber_counterexampleComplex s k

/-- In Spaltenstein's unbounded derived category `D(Shv_Ab(S^ℕ))`, the fiber pullback
`ψ'^* (Q(counterexampleComplex))` is zero. -/
theorem isZero_derivedPullback_fiberIncl_counterexampleComplex
    [HasDerivedCategory.{w₁} (TotalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (SeqSpace.{u}.Sheaf AddCommGrpCat.{u})] :
    IsZero ((derivedPullback fiberIncl.{u}).obj
      (DerivedCategory.Q.obj counterexampleComplex.{u})) := by
  have hQ : IsZero (DerivedCategory.Q.obj
      (((TopCat.Sheaf.pullback AddCommGrpCat.{u} fiberIncl.{u}).mapHomologicalComplex
        (.up ℤ)).obj counterexampleComplex.{u})) :=
    isZero_Q_of_acyclic _ acyclic_pullback_fiberIncl_counterexampleComplex
  exact hQ.of_iso
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} fiberIncl.{u}).mapDerivedCategoryFactors.app
      counterexampleComplex.{u})

set_option backward.isDefEq.respectTransparency false in
/-- The stalk of `π_* counterexampleComplex` at `0 ∈ [0, 1]` is NOT exact at degree `0`. -/
theorem not_exactAt_zero_stalk_pushforward_projMap_counterexampleComplex :
    ¬ (((TopCat.Sheaf.forget AddCommGrpCat.{u} IntervalSpace.{u} ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u}
          (ULift.up (0 : unitInterval))).mapHomologicalComplex
          (.up ℤ)).obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} projMap.{u}).mapHomologicalComplex
          (.up ℤ)).obj counterexampleComplex.{u})).ExactAt 0 := by
  intro hEx
  rw [HomologicalComplex.exactAt_iff' _ (-1) 0 1 (by simp) (by simp), ShortComplex.ab_exact_iff] at hEx
  let J : CochainComplex (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u}) ℤ :=
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} projMap.{u}).mapHomologicalComplex
      (.up ℤ)).obj counterexampleComplex.{u}
  let z0 : (counterexampleComplex.{u}.X 0).obj.obj (op (⊤ : Opens TotalSpace.{u})) :=
    (counterexampleSectionIso ⊤ 0).inv fun m ↦
      ⟨fun x ↦ (stageCocycle.{u} m.down).1 ⟨x.1, by simpa using x.2⟩, fun _ h ↦ (h trivial).elim⟩
  have hd0 : (J.d 0 1).1.app (op ⊤) z0 = 0 := by
    apply (AddCommGrpCat.mono_iff_injective (counterexampleSectionIso ⊤ 1).hom).mp inferInstance
    funext ⟨m⟩
    change (counterexampleSectionIso ⊤ 1).hom
      ((counterexampleComplex.{u}.d 0 1).1.app (op ⊤) z0) ⟨m⟩ =
      (counterexampleSectionIso ⊤ 1).hom 0 ⟨m⟩
    rw [map_zero, counterexampleSectionIso_naturality_d ⊤ 0 1 z0 ⟨m⟩]
    apply StageSection.ext
    intro y
    have hgt : (nonGenericCount y.1 : ℕ) ≤ m :=
      (Finset.card_le_univ _).trans (by simp)
    have hy : (nonGenericCount y.1 : ℤ) = 1 + (m : ℤ) := y.2
    omega
  have h0top : ULift.up (0 : unitInterval) ∈ (⊤ : Opens IntervalSpace.{u}) := trivial
  let zGerm := (J.X 0).presheaf.germ ⊤ (ULift.up (0 : unitInterval)) h0top z0
  have hzd : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u}
      (ULift.up (0 : unitInterval))).map (J.d 0 1).hom) zGerm = 0 := by
    have hmap := TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ (ULift.up (0 : unitInterval)) h0top
      (J.d 0 1).hom z0
    exact hmap.trans (by rw [hd0, map_zero])
  obtain ⟨β, hβ⟩ := hEx zGerm hzd
  obtain ⟨W, h0W0, bW, rfl⟩ := TopCat.Presheaf.exists_germ_eq (J.X (-1)).presheaf β
  have hβ' : (J.X 0).presheaf.germ W (ULift.up (0 : unitInterval)) h0W0 ((J.d (-1) 0).1.app (op W) bW) =
      (J.X 0).presheaf.germ ⊤ (ULift.up (0 : unitInterval)) h0top z0 := by
    have hmap := TopCat.Presheaf.stalkFunctor_map_germ_apply W (ULift.up (0 : unitInterval)) h0W0
      (J.d (-1) 0).hom bW
    exact hmap.symm.trans hβ
  obtain ⟨W', h0W', iW'W, _, heq⟩ := TopCat.Presheaf.germ_eq (J.X 0).presheaf
    (ULift.up (0 : unitInterval)) h0W0 h0top ((J.d (-1) 0).1.app (op W) bW) z0 hβ'
  have hW'W : W' ≤ W := leOfHom iW'W
  have hW'o : IsOpen (ULift.up ⁻¹' (W' : Set IntervalSpace.{u})) :=
    W'.isOpen.preimage continuous_uliftUp
  obtain ⟨ε, hεpos, hε⟩ := Metric.isOpen_iff.mp hW'o 0 h0W'
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hεpos
  have hmMem : ULift.up (stageHeight m) ∈ W' := by
    apply hε
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hpos : (0 : ℝ) ≤ (stageHeight m : ℝ) := (stageHeight m).2.1
    rw [show ((stageHeight m : ℝ) - ((0 : unitInterval) : ℝ)) = (stageHeight m : ℝ) by simp,
      abs_of_nonneg hpos]
    exact hm
  let U' : Opens TotalSpace.{u} := (Opens.map projMap.{u}).obj W'
  let bU' : (counterexampleComplex.{u}.X (-1)).obj.obj (op U') :=
    (J.X (-1)).obj.map (homOfLE hW'W).op bW
  have hdbU' : (counterexampleComplex.{u}.d (-1) 0).1.app (op U') bU' =
      (counterexampleComplex.{u}.X 0).obj.map (homOfLE (le_top : U' ≤ ⊤)).op z0 := by
    have hnat := (J.d (-1) 0).1.naturality (homOfLE hW'W).op
    have h1 := ConcreteCategory.congr_hom hnat bW
    simp only [ConcreteCategory.comp_apply] at h1
    exact h1.trans heq
  have hpre : (Opens.map (stageIncl m)).obj U' = ⊤ := by
    ext x
    change ULift.up (stageHeight m) ∈ W' ↔ True
    exact iff_true_intro hmMem
  have hcoord := congrArg (fun t ↦ (counterexampleSectionIso U' 0).hom t ⟨m⟩) hdbU'
  rw [counterexampleSectionIso_naturality_d U' (-1) 0 bU' ⟨m⟩,
    counterexampleSectionIso_naturality_res (le_top : U' ≤ ⊤) 0 z0 ⟨m⟩] at hcoord
  have hz0m : (counterexampleSectionIso ⊤ 0).hom z0 ⟨m⟩ =
      ⟨fun x ↦ (stageCocycle.{u} m).1 ⟨x.1, by simpa using x.2⟩, fun _ h ↦ (h trivial).elim⟩ :=
    congrFun (ConcreteCategory.congr_hom (counterexampleSectionIso ⊤ 0).inv_hom_id _) ⟨m⟩
  rw [hz0m] at hcoord
  let bStage : StageSection.{u} m ((m : ℤ) - 1) ⊤ :=
    ⟨fun x ↦ ((counterexampleSectionIso U' (-1)).hom bU' ⟨m⟩).1
        ⟨x.1, by have := x.2; dsimp only at this ⊢; omega⟩,
     fun _ h ↦ (h trivial).elim⟩
  let dTop : StageSection.{u} m m ⊤ :=
    ⟨fun x ↦ (stageDiffHom.{u} m ((m : ℤ) - 1) ⊤ bStage).1 ⟨x.1, by have := x.2; omega⟩,
     fun _ h ↦ (h trivial).elim⟩
  have hEqTop : ((m : ℤ).negOnePow : ℤ) • dTop = stageCocycle.{u} m := by
    apply StageSection.ext
    intro x
    have hx := congrArg (fun s : StageSection.{u} m (0 + (m : ℤ)) _ ↦
      s.1 ⟨x.1, by simpa using x.2⟩) hcoord
    have hxW : x.1 ∈ (Opens.map (stageIncl m)).obj U' := by rw [hpre]; trivial
    simp only [StageSection.restrict_apply, hxW, ↓reduceIte] at hx
    have hsh : (((shiftedStageComplex.{u} m).d (-1) 0).1.app (op U')
        ((counterexampleSectionIso U' (-1)).hom bU' ⟨m⟩)).1 ⟨x.1, by simpa using x.2⟩ =
        ((m : ℤ).negOnePow : ℤ) • dTop.1 x := by
      rw [shiftedStageComplex_d_apply m (by omega : (-1 : ℤ) + 1 = 0) U' _ _]
      congr 1
      dsimp [dTop, bStage, stageDiffHom]
      rw [ite_eq_left hxW, ite_eq_left (show x.1 ∈ (⊤ : Opens (FinSeqTop.{u} m)) from trivial)]
    rw [← hx, hsh]
    rfl
  have hAug := congrArg (stageAug.{u} m) hEqTop
  rw [map_zsmul, stageAug_comp_stageDiff, smul_zero, stageAug_stageCocycle] at hAug
  exact baseNonzeroElem_ne_zero hAug.symm

/-- In Spaltenstein's unbounded derived category `D(Shv_Ab(*))`, the stalk pullback
`ψ^* (Q(π_* counterexampleComplex))` is NOT zero. -/
theorem not_isZero_derivedPullback_zeroIncl_pushforward_counterexampleComplex
    [HasDerivedCategory.{w₁} (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (PointSpace.{u}.Sheaf AddCommGrpCat.{u})] :
    ¬ IsZero ((derivedPullback zeroIncl.{u}).obj
      (DerivedCategory.Q.obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} projMap.{u}).mapHomologicalComplex
          (.up ℤ)).obj counterexampleComplex.{u}))) := by
  intro hZ
  have hZ' : IsZero (DerivedCategory.Q.obj
      (((TopCat.Sheaf.pullback AddCommGrpCat.{u} zeroIncl.{u}).mapHomologicalComplex
        (.up ℤ)).obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} projMap.{u}).mapHomologicalComplex
          (.up ℤ)).obj counterexampleComplex.{u}))) :=
    hZ.of_iso ((TopCat.Sheaf.pullback AddCommGrpCat.{u} zeroIncl.{u}).mapDerivedCategoryFactors.app _).symm
  have hEx : (((TopCat.Sheaf.pullback AddCommGrpCat.{u} zeroIncl.{u}).mapHomologicalComplex
      (.up ℤ)).obj
      (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} projMap.{u}).mapHomologicalComplex
        (.up ℤ)).obj counterexampleComplex.{u})).ExactAt 0 := by
    by_contra h
    exact not_isZero_Q_of_not_exactAt _ 0 h hZ'
  rw [exactAt_pullback_iff] at hEx
  exact not_exactAt_zero_stalk_pushforward_projMap_counterexampleComplex (hEx PUnit.unit)

/-- **Unconditional K-injective failure of proper base change**: without assuming global existence
of `Rπ_*`, the pointwise derived pushforward sides `ψ^* (Q(π_* I))` and `0` (the pointwise
derived pushforward of `ψ'^* I ≅ 0`) are not isomorphic in `D(Shv_Ab(*))`. -/
theorem isEmpty_iso_derivedPullback_zeroIncl_pushforward_zero
    [HasDerivedCategory.{w₁} (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (PointSpace.{u}.Sheaf AddCommGrpCat.{u})] :
    IsEmpty ((derivedPullback zeroIncl.{u}).obj
      (DerivedCategory.Q.obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} projMap.{u}).mapHomologicalComplex
          (.up ℤ)).obj counterexampleComplex.{u})) ≅ 0) :=
  ⟨fun e ↦ not_isZero_derivedPullback_zeroIncl_pushforward_counterexampleComplex
    ((isZero_zero _).of_iso e)⟩

/-- **Failure of proper base change in Spaltenstein's unbounded derived category (no isomorphism)**:
for every pair of global right adjoints `π^* ⊣ Rπ` and `π'^* ⊣ Rπ'`, the two sides
`ψ^* (Rπ_* Q(I))` and `Rπ'_* (ψ'^* Q(I))` are not isomorphic in `D(Shv_Ab(*))`. -/
theorem isEmpty_iso_derivedBaseChange_sides
    [HasDerivedCategory.{w₁} (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (TotalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w} (PointSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{v} (SeqSpace.{u}.Sheaf AddCommGrpCat.{u})]
    {Rπ : DerivedCategory (TotalSpace.{u}.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})}
    {Rπ' : DerivedCategory (SeqSpace.{u}.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (PointSpace.{u}.Sheaf AddCommGrpCat.{u})}
    (adjπ : derivedPullback projMap.{u} ⊣ Rπ)
    (adjπ' : derivedPullback fiberProj.{u} ⊣ Rπ') :
    IsEmpty ((derivedPullback zeroIncl.{u}).obj
        (Rπ.obj (DerivedCategory.Q.obj counterexampleComplex.{u})) ≅
      Rπ'.obj ((derivedPullback fiberIncl.{u}).obj
        (DerivedCategory.Q.obj counterexampleComplex.{u}))) := by
  refine ⟨fun e ↦ ?_⟩
  have hRHS : IsZero (Rπ'.obj ((derivedPullback fiberIncl.{u}).obj
      (DerivedCategory.Q.obj counterexampleComplex.{u}))) :=
    isZero_rightAdjoint_obj adjπ' isZero_derivedPullback_fiberIncl_counterexampleComplex
  have hLHS : IsZero ((derivedPullback zeroIncl.{u}).obj
      (Rπ.obj (DerivedCategory.Q.obj counterexampleComplex.{u}))) :=
    hRHS.of_iso e
  have hPush := (derivedPullback zeroIncl.{u}).mapIso
    (rightAdjointObjIsoOfIsKInjective projMap.{u} adjπ counterexampleComplex.{u})
  exact not_isZero_derivedPullback_zeroIncl_pushforward_counterexampleComplex (hLHS.of_iso hPush.symm)

/-- **Failure of proper base change mate at `Q(counterexampleComplex)`**: for every pair of global
right adjoints `π^* ⊣ Rπ` and `π'^* ⊣ Rπ'`, the canonical proper base change mate
`ψ^* Rπ_* ⟶ Rπ'_* ψ'^*` is not an isomorphism at `Q(counterexampleComplex)`. -/
theorem not_isIso_derivedBaseChangeMate_app_counterexampleComplex
    [HasDerivedCategory.{w₁} (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (TotalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w} (PointSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{v} (SeqSpace.{u}.Sheaf AddCommGrpCat.{u})]
    {Rπ : DerivedCategory (TotalSpace.{u}.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})}
    {Rπ' : DerivedCategory (SeqSpace.{u}.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (PointSpace.{u}.Sheaf AddCommGrpCat.{u})}
    (adjπ : derivedPullback projMap.{u} ⊣ Rπ)
    (adjπ' : derivedPullback fiberProj.{u} ⊣ Rπ') :
    ¬ IsIso ((derivedBaseChangeMate square_comm adjπ adjπ').app
      (DerivedCategory.Q.obj counterexampleComplex.{u})) :=
  fun h ↦ (isEmpty_iso_derivedBaseChange_sides adjπ adjπ').false (@asIso _ _ _ _ _ h)

/-- The proper base change mate transformation `Rπ ⋙ ψ^* ⟶ ψ'^* ⋙ Rπ'` is not an isomorphism. -/
theorem not_isIso_derivedBaseChangeMate
    [HasDerivedCategory.{w₁} (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (TotalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w} (PointSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{v} (SeqSpace.{u}.Sheaf AddCommGrpCat.{u})]
    {Rπ : DerivedCategory (TotalSpace.{u}.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})}
    {Rπ' : DerivedCategory (SeqSpace.{u}.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (PointSpace.{u}.Sheaf AddCommGrpCat.{u})}
    (adjπ : derivedPullback projMap.{u} ⊣ Rπ)
    (adjπ' : derivedPullback fiberProj.{u} ⊣ Rπ') :
    ¬ IsIso (derivedBaseChangeMate square_comm adjπ adjπ') :=
  fun _ ↦ not_isIso_derivedBaseChangeMate_app_counterexampleComplex adjπ adjπ' inferInstance

end CounterexampleSquare

/-! ### Section 4: Positive bounded-below contrasts on the same proper square -/

section BoundedBelowContrasts

attribute [local instance] Classical.propDecidable

/-- Each individual stage `shiftedStageComplex m` is bounded below (`IsStrictlyGE (-m)`). -/
instance instIsStrictlyGE_shiftedStageComplex (m : ℕ) :
    (shiftedStageComplex.{u} m).IsStrictlyGE (-(m : ℤ)) where
  isZero i hi := by
    have hlt : i + (m : ℤ) < 0 := by
      by_contra hge
      have h0 : 0 ≤ i + (m : ℤ) := not_lt.mp hge
      exact hi (i + (m : ℤ)).toNat (by
        change (-(m : ℤ)) + ((i + (m : ℤ)).toNat : ℤ) = i
        omega)
    exact (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (stageIncl m)).map_isZero
      ((stageComplex.{u} m).isZero_of_isStrictlyGE 0 (i + (m : ℤ)) hlt)

/-- On each individual bounded-below stage `shiftedStageComplex m`, the fiber pullback is zero. -/
theorem isZero_derivedPullback_fiberIncl_shiftedStage (m : ℕ)
    [HasDerivedCategory.{w₁} (TotalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (SeqSpace.{u}.Sheaf AddCommGrpCat.{u})] :
    IsZero ((derivedPullback fiberIncl.{u}).obj
      (DerivedCategory.Q.obj (shiftedStageComplex.{u} m))) := by
  have hAc : (((TopCat.Sheaf.pullback AddCommGrpCat.{u} fiberIncl.{u}).mapHomologicalComplex
      (.up ℤ)).obj (shiftedStageComplex.{u} m)).Acyclic := by
    intro k
    rw [exactAt_pullback_iff]
    intro s
    apply ShortComplex.exact_of_isZero_X₂
    let U : Opens TotalSpace.{u} :=
      ⟨{p | (p.2.down : ℝ) < (stageHeight m : ℝ)},
        isOpen_Iio.preimage ((continuous_subtype_val.comp continuous_uliftDown).comp continuous_snd)⟩
    have hxU : (s, ULift.up (0 : unitInterval)) ∈ U := by
      change (0 : ℝ) < 1 / ((m : ℝ) + 1)
      positivity
    change IsZero (((shiftedStageComplex.{u} m).X k).presheaf.stalk (fiberIncl.{u} s))
    rw [IsZero.iff_id_eq_zero]
    apply ((shiftedStageComplex.{u} m).X k).presheaf.stalk_hom_ext
    intro V hV
    rw [Category.comp_id, comp_zero]
    let W : Opens TotalSpace.{u} := V ⊓ U
    have hxW : fiberIncl.{u} s ∈ W := ⟨hV, hxU⟩
    have hWemp : ∀ x : Fin m → ThreePointSpace.{u}, x ∉ (Opens.map (stageIncl m)).obj W := by
      intro x hx
      exact lt_irrefl (stageHeight m : ℝ) hx.2
    have hres : ((shiftedStageComplex.{u} m).X k).presheaf.map
        (homOfLE (inf_le_left : W ≤ V)).op = 0 := by
      have hle : (Opens.map (stageIncl m)).obj W ≤ (Opens.map (stageIncl m)).obj V :=
        fun _ h ↦ h.1
      ext f
      apply StageSection.ext
      intro x
      exact (StageSection.restrict hle f).2 x (hWemp x.1)
    rw [← TopCat.Presheaf.germ_res _ (homOfLE (inf_le_left : W ≤ V)) (fiberIncl.{u} s) hxW]
    erw [hres, zero_comp]
  have hQ : IsZero (DerivedCategory.Q.obj
      (((TopCat.Sheaf.pullback AddCommGrpCat.{u} fiberIncl.{u}).mapHomologicalComplex
        (.up ℤ)).obj (shiftedStageComplex.{u} m))) :=
    isZero_Q_of_acyclic _ hAc
  exact hQ.of_iso
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} fiberIncl.{u}).mapDerivedCategoryFactors.app _)

/-- On each individual bounded-below stage `shiftedStageComplex m`, the stalk of `π_*` at `0` is
also zero. -/
theorem isZero_derivedPullback_zeroIncl_pushforward_shiftedStage (m : ℕ)
    [HasDerivedCategory.{w₁} (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (PointSpace.{u}.Sheaf AddCommGrpCat.{u})] :
    IsZero ((derivedPullback zeroIncl.{u}).obj
      (DerivedCategory.Q.obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} projMap.{u}).mapHomologicalComplex
          (.up ℤ)).obj (shiftedStageComplex.{u} m)))) := by
  have hAc : (((TopCat.Sheaf.pullback AddCommGrpCat.{u} zeroIncl.{u}).mapHomologicalComplex
      (.up ℤ)).obj
      (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} projMap.{u}).mapHomologicalComplex
        (.up ℤ)).obj (shiftedStageComplex.{u} m))).Acyclic := by
    intro k
    rw [exactAt_pullback_iff]
    intro x
    apply ShortComplex.exact_of_isZero_X₂
    let U : Opens IntervalSpace.{u} :=
      ⟨{r | (r.down : ℝ) < (stageHeight m : ℝ)},
        isOpen_Iio.preimage (continuous_subtype_val.comp continuous_uliftDown)⟩
    have h0U : ULift.up (0 : unitInterval) ∈ U := by
      change (0 : ℝ) < 1 / ((m : ℝ) + 1)
      positivity
    change IsZero (((((TopCat.Sheaf.pushforward AddCommGrpCat.{u} projMap.{u}).mapHomologicalComplex
      (.up ℤ)).obj (shiftedStageComplex.{u} m)).X k).presheaf.stalk (zeroIncl.{u} x))
    rw [IsZero.iff_id_eq_zero]
    apply (((((TopCat.Sheaf.pushforward AddCommGrpCat.{u} projMap.{u}).mapHomologicalComplex
      (.up ℤ)).obj (shiftedStageComplex.{u} m)).X k).presheaf).stalk_hom_ext
    intro V hV
    rw [Category.comp_id, comp_zero]
    let W : Opens IntervalSpace.{u} := V ⊓ U
    have h0W : zeroIncl.{u} x ∈ W := ⟨hV, h0U⟩
    have hWemp : ∀ y : Fin m → ThreePointSpace.{u},
        y ∉ (Opens.map (stageIncl m)).obj ((Opens.map projMap.{u}).obj W) := by
      intro y hy
      exact lt_irrefl (stageHeight m : ℝ) hy.2
    have hres : ((((TopCat.Sheaf.pushforward AddCommGrpCat.{u} projMap.{u}).mapHomologicalComplex
        (.up ℤ)).obj (shiftedStageComplex.{u} m)).X k).presheaf.map
          (homOfLE (inf_le_left : W ≤ V)).op = 0 := by
      have hle : (Opens.map (stageIncl m)).obj ((Opens.map projMap.{u}).obj W) ≤
          (Opens.map (stageIncl m)).obj ((Opens.map projMap.{u}).obj V) :=
        fun _ h ↦ h.1
      ext f
      apply StageSection.ext
      intro y
      exact (StageSection.restrict hle f).2 y (hWemp y.1)
    rw [← TopCat.Presheaf.germ_res _ (homOfLE (inf_le_left : W ≤ V)) (zeroIncl.{u} x) h0W]
    erw [hres, zero_comp]
  have hQ : IsZero (DerivedCategory.Q.obj
      (((TopCat.Sheaf.pullback AddCommGrpCat.{u} zeroIncl.{u}).mapHomologicalComplex
        (.up ℤ)).obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} projMap.{u}).mapHomologicalComplex
          (.up ℤ)).obj (shiftedStageComplex.{u} m)))) :=
    isZero_Q_of_acyclic _ hAc
  exact hQ.of_iso
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} zeroIncl.{u}).mapDerivedCategoryFactors.app _)

/-- **Positive bounded-below contrast (individual stages)**: for every `m : ℕ` and every pair of
global right adjoints `π^* ⊣ Rπ`, `π'^* ⊣ Rπ'`, the proper base change mate IS an isomorphism on
the bounded-below stage `shiftedStageComplex m`. -/
theorem isIso_derivedBaseChangeMate_shiftedStage (m : ℕ)
    [HasDerivedCategory.{w₁} (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (TotalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w} (PointSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{v} (SeqSpace.{u}.Sheaf AddCommGrpCat.{u})]
    {Rπ : DerivedCategory (TotalSpace.{u}.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})}
    {Rπ' : DerivedCategory (SeqSpace.{u}.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (PointSpace.{u}.Sheaf AddCommGrpCat.{u})}
    (adjπ : derivedPullback projMap.{u} ⊣ Rπ)
    (adjπ' : derivedPullback fiberProj.{u} ⊣ Rπ') :
    IsIso ((derivedBaseChangeMate square_comm adjπ adjπ').app
      (DerivedCategory.Q.obj (shiftedStageComplex.{u} m))) := by
  have hLHS : IsZero ((derivedPullback zeroIncl.{u}).obj
      (Rπ.obj (DerivedCategory.Q.obj (shiftedStageComplex.{u} m)))) :=
    (isZero_derivedPullback_zeroIncl_pushforward_shiftedStage m).of_iso
      ((derivedPullback zeroIncl.{u}).mapIso
        (rightAdjointObjIsoOfIsKInjective projMap.{u} adjπ (shiftedStageComplex.{u} m)))
  have hRHS : IsZero (Rπ'.obj ((derivedPullback fiberIncl.{u}).obj
      (DerivedCategory.Q.obj (shiftedStageComplex.{u} m)))) :=
    isZero_rightAdjoint_obj adjπ' (isZero_derivedPullback_fiberIncl_shiftedStage m)
  exact isIso_of_source_target_iso_zero _ hLHS.isoZero hRHS.isoZero

set_option backward.isDefEq.respectTransparency false in
/-- For any inducing map `f : X ⟶ Y` (in particular a closed embedding), the counit
`f^* (f_* F) ⟶ F` on abelian sheaves is an isomorphism. -/
theorem isIso_pullbackPushforward_counit_of_isInducing {X Y : TopCat.{u}} {f : X ⟶ Y}
    (hf : IsInducing f) (F : X.Sheaf AddCommGrpCat.{u}) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).counit.app F) := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso (adj.counit.app F)).mpr
  intro x
  have hcomp : stalkComparison f ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F) x ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (adj.counit.app F).hom =
      F.presheaf.stalkPushforward AddCommGrpCat.{u} f x := by
    unfold stalkComparison
    rw [Category.assoc]
    erw [← stalkPushforward_natural f (adj.counit.app F).hom x]
    rw [← Category.assoc, ← Functor.map_comp]
    have htri := congrArg (fun t ↦ t.hom) (adj.right_triangle_components F)
    change (adj.unit.app ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F)).hom ≫
        (TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map (adj.counit.app F).hom =
      𝟙 ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F).presheaf at htri
    rw [htri]
    erw [CategoryTheory.Functor.map_id]
    exact Category.id_comp _
  have : IsIso (F.presheaf.stalkPushforward AddCommGrpCat.{u} f x) :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat.{u} hf
      F.presheaf x
  have : IsIso (stalkComparison f ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F) x) :=
    isIso_stalkComparison f _ x
  have : IsIso (stalkComparison f ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F) x ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (adj.counit.app F).hom) := by
    rw [hcomp]; infer_instance
  exact IsIso.of_isIso_comp_left
    (stalkComparison f ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F) x)
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (adj.counit.app F).hom)

/-- Pushforward of a skyscraper sheaf along any continuous map `f : X ⟶ Y` is the skyscraper
sheaf at `f x`. -/
def pushforwardSkyscraperIso {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X) (A : AddCommGrpCat.{u}) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj (_root_.skyscraperSheaf (X := X) x A) ≅
      _root_.skyscraperSheaf (X := Y) (f x) A where
  hom := ⟨{
    app := fun U ↦
      if hx : f x ∈ U.unop then
        (skyscraperObjIsoOfMem (X := X) x A (U := op ((Opens.map f).obj U.unop)) hx).hom ≫
          (skyscraperObjIsoOfMem (X := Y) (f x) A (U := U) hx).inv
      else 0
    naturality := fun U V i ↦ by
      by_cases hxV : f x ∈ V.unop
      · have hxU : f x ∈ U.unop := leOfHom i.unop hxV
        rw [dite_eq_left hxU, dite_eq_left hxV]
        change (_root_.skyscraperSheaf (X := X) x A).obj.map ((Opens.map f).op.map i) ≫ _ = _
        rw [skyscraperObjMap_of_mem (X := X) x A ((Opens.map f).op.map i) hxU hxV,
          skyscraperObjMap_of_mem (X := Y) (f x) A i hxU hxV]
        simp
      · rw [dite_eq_right hxV]
        exact (isZero_skyscraperObjOfNotMem (X := Y) (f x) A (U := V) hxV).eq_of_tgt _ _ }⟩
  inv := ⟨{
    app := fun U ↦
      if hx : f x ∈ U.unop then
        (skyscraperObjIsoOfMem (X := Y) (f x) A (U := U) hx).hom ≫
          (skyscraperObjIsoOfMem (X := X) x A (U := op ((Opens.map f).obj U.unop)) hx).inv
      else 0
    naturality := fun U V i ↦ by
      by_cases hxV : f x ∈ V.unop
      · have hxU : f x ∈ U.unop := leOfHom i.unop hxV
        rw [dite_eq_left hxU, dite_eq_left hxV]
        change _ ≫ _ = _ ≫ (_root_.skyscraperSheaf (X := X) x A).obj.map ((Opens.map f).op.map i)
        rw [skyscraperObjMap_of_mem (X := X) x A ((Opens.map f).op.map i) hxU hxV,
          skyscraperObjMap_of_mem (X := Y) (f x) A i hxU hxV]
        simp
      · rw [dite_eq_right hxV]
        exact (isZero_skyscraperObjOfNotMem (X := X) x A
          (U := op ((Opens.map f).obj V.unop)) hxV).eq_of_tgt _ _ }⟩
  hom_inv_id := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    change (if hx : f x ∈ U.unop then _ else 0) ≫ (if hx : f x ∈ U.unop then _ else 0) = 𝟙 _
    by_cases hx : f x ∈ U.unop
    · rw [dite_eq_left hx, dite_eq_left hx]; simp
    · rw [dite_eq_right hx, dite_eq_right hx]
      exact (isZero_skyscraperObjOfNotMem (X := X) x A
        (U := op ((Opens.map f).obj U.unop)) hx).eq_of_tgt _ _
  inv_hom_id := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    change (if hx : f x ∈ U.unop then _ else 0) ≫ (if hx : f x ∈ U.unop then _ else 0) = 𝟙 _
    by_cases hx : f x ∈ U.unop
    · rw [dite_eq_left hx, dite_eq_left hx]; simp
    · rw [dite_eq_right hx, dite_eq_right hx]
      exact (isZero_skyscraperObjOfNotMem (X := Y) (f x) A (U := U) hx).eq_of_tgt _ _

/-- Pullback of a skyscraper sheaf along an inducing map `f : X ⟶ Y` recovers the skyscraper
sheaf at `x`. -/
def pullbackSkyscraperIsoOfIsInducing {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : IsInducing f)
    (x : X) (A : AddCommGrpCat.{u}) :
    (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj (_root_.skyscraperSheaf (X := Y) (f x) A) ≅
      _root_.skyscraperSheaf (X := X) x A :=
  (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).mapIso (pushforwardSkyscraperIso f x A).symm ≪≫
    @asIso _ _ _ _ _
      (isIso_pullbackPushforward_counit_of_isInducing hf (_root_.skyscraperSheaf (X := X) x A))

/-- Moving bounded-below K-injective degree-`0` skyscraper complex at `(s, 0) ∈ S^ℕ × [0, 1]`. -/
@[expose] def fiberSkyscraper (s : ThreePointSpace.Sequences.{u}) (A : AddCommGrpCat.{u}) :
    CochainComplex (TotalSpace.{u}.Sheaf AddCommGrpCat.{u}) ℤ :=
  (HomologicalComplex.single _ (.up ℤ) 0).obj
    (_root_.skyscraperSheaf (X := TotalSpace.{u}) (s, ULift.up (0 : unitInterval)) A)

instance instIsStrictlyGE_fiberSkyscraper (s : ThreePointSpace.Sequences.{u})
    (A : AddCommGrpCat.{u}) : (fiberSkyscraper.{u} s A).IsStrictlyGE 0 := by
  refine ⟨fun i hi ↦ ?_⟩
  have hne : i ≠ 0 := by
    intro h0; subst h0
    exact hi 0 rfl
  dsimp [fiberSkyscraper]
  exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hne

instance instIsKInjective_fiberSkyscraper (s : ThreePointSpace.Sequences.{u})
    (A : AddCommGrpCat.{u}) [Injective A] : (fiberSkyscraper.{u} s A).IsKInjective := by
  have : ∀ n : ℤ, Injective ((fiberSkyscraper.{u} s A).X n) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      dsimp [fiberSkyscraper]
      exact Injective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).symm inferInstance
    · exact Injective.of_iso
        ((HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).isoZero.symm) inferInstance
  exact CochainComplex.isKInjective_of_injective (fiberSkyscraper.{u} s A) 0

/-- For every nonzero `A`, the degree-`0` skyscraper on `*` is nonzero in `D(Shv_Ab(*))`. -/
theorem not_isZero_single_pointSkyscraper
    [HasDerivedCategory.{w} (PointSpace.{u}.Sheaf AddCommGrpCat.{u})]
    (A : AddCommGrpCat.{u}) (hA : ¬ IsZero A) :
    ¬ IsZero ((DerivedCategory.singleFunctor (PointSpace.{u}.Sheaf AddCommGrpCat.{u}) 0).obj
      (_root_.skyscraperSheaf (X := PointSpace.{u}) PUnit.unit A)) := by
  intro hZ
  apply hA
  have hH0 : IsZero (((HomologicalComplex.single _ (.up ℤ) 0).obj
      (_root_.skyscraperSheaf (X := PointSpace.{u}) PUnit.unit A)).homology 0) :=
    ((DerivedCategory.homologyFunctor _ 0).map_isZero hZ).of_iso
      ((DerivedCategory.homologyFunctorFactors _ 0).app _).symm
  have hS : IsZero (_root_.skyscraperSheaf (X := PointSpace.{u}) PUnit.unit A) :=
    hH0.of_iso (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 _).symm
  have hTop : IsZero ((_root_.skyscraperSheaf (X := PointSpace.{u}) PUnit.unit A).obj.obj (op ⊤)) := by
    rw [IsZero.iff_id_eq_zero]
    exact congrArg (fun f ↦ f.hom.app (op ⊤)) (hS.eq_of_src (𝟙 _) 0)
  exact hTop.of_iso
    (skyscraperObjIsoOfMem (X := PointSpace.{u}) PUnit.unit A (U := op ⊤)
      (show PUnit.unit ∈ (⊤ : Opens PointSpace.{u}) from trivial)).symm

/-- **Moving nonzero bounded-below positive contrast**: for every point
`s : ThreePointSpace.Sequences` and injective abelian group `A`, both sides of the proper base
change square on `fiberSkyscraper s A` are canonically isomorphic to the degree-`0` skyscraper
`(DerivedCategory.singleFunctor _ 0).obj (_root_.skyscraperSheaf PUnit.unit A)` (nonzero whenever
`¬ IsZero A`). -/
def iso_derivedBaseChange_sides_fiberSkyscraper
    (s : ThreePointSpace.Sequences.{u}) (A : AddCommGrpCat.{u}) [Injective A]
    [HasDerivedCategory.{w₁} (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (TotalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w} (PointSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{v} (SeqSpace.{u}.Sheaf AddCommGrpCat.{u})]
    {Rπ : DerivedCategory (TotalSpace.{u}.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})}
    {Rπ' : DerivedCategory (SeqSpace.{u}.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (PointSpace.{u}.Sheaf AddCommGrpCat.{u})}
    (adjπ : derivedPullback projMap.{u} ⊣ Rπ)
    (adjπ' : derivedPullback fiberProj.{u} ⊣ Rπ') :
    (derivedPullback zeroIncl.{u}).obj
        (Rπ.obj (DerivedCategory.Q.obj (fiberSkyscraper.{u} s A))) ≅
      Rπ'.obj ((derivedPullback fiberIncl.{u}).obj
        (DerivedCategory.Q.obj (fiberSkyscraper.{u} s A))) := by
  let ptSky := (DerivedCategory.singleFunctor (PointSpace.{u}.Sheaf AddCommGrpCat.{u}) 0).obj
    (_root_.skyscraperSheaf (X := PointSpace.{u}) PUnit.unit A)
  have hLHS : (derivedPullback zeroIncl.{u}).obj
      (Rπ.obj (DerivedCategory.Q.obj (fiberSkyscraper.{u} s A))) ≅ ptSky :=
    (derivedPullback zeroIncl.{u}).mapIso
      (rightAdjointObjIsoOfIsKInjective projMap.{u} adjπ (fiberSkyscraper.{u} s A)) ≪≫
    (derivedPullback zeroIncl.{u}).mapIso (DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} projMap.{u}) (.up ℤ) 0).app _ ≪≫
        (HomologicalComplex.single _ (.up ℤ) 0).mapIso
          (pushforwardSkyscraperIso projMap.{u} (s, ULift.up (0 : unitInterval)) A))) ≪≫
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} zeroIncl.{u}).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      (pullbackSkyscraperIsoOfIsInducing isClosedEmbedding_zeroIncl.isInducing PUnit.unit A)
  let seqSky : CochainComplex (SeqSpace.{u}.Sheaf AddCommGrpCat.{u}) ℤ :=
    (HomologicalComplex.single _ (.up ℤ) 0).obj (_root_.skyscraperSheaf (X := SeqSpace.{u}) s A)
  have hSeqKInj : seqSky.IsKInjective := by
    have : ∀ n : ℤ, Injective (seqSky.X n) := by
      intro n
      by_cases hn : n = 0
      · subst hn
        exact Injective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).symm inferInstance
      · exact Injective.of_iso
          ((HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).isoZero.symm) inferInstance
    exact CochainComplex.isKInjective_of_injective seqSky 0
  have hRHS : Rπ'.obj ((derivedPullback fiberIncl.{u}).obj
      (DerivedCategory.Q.obj (fiberSkyscraper.{u} s A))) ≅ ptSky :=
    Rπ'.mapIso
      (((TopCat.Sheaf.pullback AddCommGrpCat.{u} fiberIncl.{u}).mapDerivedCategorySingleFunctor 0).app _ ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso
          (pullbackSkyscraperIsoOfIsInducing isClosedEmbedding_fiberIncl.isInducing s A)) ≪≫
    @rightAdjointObjIsoOfIsKInjective _ _ fiberProj.{u} _ _ _ adjπ' seqSky hSeqKInj ≪≫
    DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} fiberProj.{u}) (.up ℤ) 0).app _ ≪≫
        (HomologicalComplex.single _ (.up ℤ) 0).mapIso
          (pushforwardSkyscraperIso fiberProj.{u} s A))
  exact hLHS ≪≫ hRHS.symm

end BoundedBelowContrasts

end
end UnboundedDerivedProperBaseChange
end HigherToposTheory

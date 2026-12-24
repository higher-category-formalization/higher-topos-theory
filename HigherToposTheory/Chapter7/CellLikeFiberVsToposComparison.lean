module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
public import HigherToposTheory.Chapter6.ToposFibrations
public import HigherToposTheory.Chapter7.CellLikeSheafMaps
public import HigherToposTheory.Chapter7.ContractibleSpaceShape
public import HigherToposTheory.Chapter7.IrreducibleSpaceShape
public import Mathlib.Topology.UnitInterval

import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.ClosedSubspaceSheaves
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter7.CoveringDimensionSpheres
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import HigherToposTheory.Chapter7.SheafPullbackSections
import HigherToposTheory.Chapter7.SkyscraperSheaves

/-!
# Topos-theoretic cell-like morphisms vs fiberwise trivial shape (HTT Warning 7.3.6.2)

This module formalizes the formal closure properties, positive comparisons, and topological
separation witnesses surrounding
[HTT Warning 7.3.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=799)
(April 9, 2017, printed p. 781).

## Main definitions and results

1. **Topos-theoretic cell-like morphisms (`HasFullyFaithfulInverseImage`, `IsToposCellLike`)**:
   - `HasFullyFaithfulInverseImage p`: the inverse image `p.inverseImage` of a geometric morphism
     `p : GeometricMorphism X Y` is fully faithful, equivalent to `p^* ≫ p_*` being homotopic to
     `𝟙 Y` (`hasFullyFaithfulInverseImage_iff_areHomotopic_id`) and to invertibility of the
     adjunction unit (`hasFullyFaithfulInverseImage_iff_isIso_unit`).
   - Closure under equivalences (`hasFullyFaithfulInverseImage_of_categoricalEquivalence`,
     `hasFullyFaithfulInverseImage_ofCategoricalEquivalences`, `hasFullyFaithfulInverseImage_ofIso`),
     invariance under homotopy (`hasFullyFaithfulInverseImage_iff_of_areHomotopic`), and
     unconditional closure under composition (`HasFullyFaithfulInverseImage.comp`).
   - `IsToposCellLike Proper p`: `Proper p ∧ HasFullyFaithfulInverseImage p`, parameterized over a
     predicate `Proper` of proper geometric morphisms (awaiting HTT Definition 7.3.1.4). Stability
     under equivalences (`isToposCellLike_of_categoricalEquivalence`, `isToposCellLike_ofIso`) and
     composition (`IsToposCellLike.comp`) for any composition-closed properness class.

2. **Topological specialization (`IsToposCellLikeMap`, `HasFiberwiseTrivialShape`)**:
   - `IsToposCellLikeMap p`: `IsProperMap p` and `HasFullyFaithfulInverseImage` of
     `sheafGeometricMorphism (uliftContinuousMap p)`.
   - Unconditional closure under identities (`isToposCellLikeMap_id`), homeomorphisms
     (`isToposCellLikeMap_of_homeomorph`), and composition (`IsToposCellLikeMap.comp`), plus shape
     invariance (`IsToposCellLikeMap.areHomotopic_shape`,
     `IsToposCellLikeMap.hasTrivialSheafShape_iff`).
   - Positive comparison with fiberwise trivial shape (`HasFiberwiseTrivialShape p`): every
     topos-theoretic cell-like map between Hausdorff spaces with locally compact target has
     fiberwise trivial shape (`IsToposCellLikeMap.hasFiberwiseTrivialShape`), and the converse holds
     for proper maps onto paracompact locally compact Hausdorff spaces of finite covering dimension
     (`isToposCellLikeMap_iff_hasFiberwiseTrivialShape_of_finiteDim`, via HTT Corollary 7.3.6.5).

3. **Indiscrete trivial shape and connectedness obstruction**:
   - `hasTrivialSheafShape_of_indiscrete` and `hasTrivialSheafShape_of_subsingleton`: every nonempty
     space with the indiscrete topology (in particular, every one-point space) has trivial sheaf
     shape, matching HTT Lemma 7.3.6.11 (`IrreducibleSpaceShape.shapeFunctor_eq_id`).
   - `connectedSpace_of_hasTrivialSheafShape` and `not_hasTrivialSheafShape_of_clopen_split`: every
     space of trivial sheaf shape is connected (proved via the binary-cover pullback square and
     skyscraper sheaves).

4. **Strict separation witnesses (fiberwise trivial shape ⇏ topos-theoretic cell-like)**:
   - Compact (non-Hausdorff) witness in every universe `u`: `discreteToIndiscreteBool` from discrete
     `ULift Bool` to indiscrete `ULift Bool` has singleton (hence trivial-shape) point fibers, yet
     its inverse image on sheaves fails to be fully faithful and the map fails to be cell-like.
   - Hausdorff / metric witness: `discreteToUnitInterval` from the discrete unit interval to the
     standard compact metric unit interval `I` has singleton (hence trivial-shape) point fibers, yet
     its inverse image on sheaves fails to be fully faithful and the map is not proper.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open TopologicalSpace Topology
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial unitInterval

namespace HigherToposTheory.CellLikeFiberVsToposComparison

noncomputable section

/-! ### 1. Topos-theoretic cell-like geometric morphisms -/

section GeometricMorphisms

universe u v

variable {X Y Z : SSet.{max (u + 1) v}}

/-- The fully-faithful-inverse-image condition of HTT Definition 7.3.6.1: the inverse image functor
`p^* : Y ⟶ X` of a geometric morphism `p_* : X ⟶ Y` is fully faithful. -/
@[expose] def HasFullyFaithfulInverseImage (p : GeometricMorphism.{u, v} X Y) : Prop :=
  SimplicialMap.IsFullyFaithful p.inverseImage

/-- **HTT Remark 7.3.6.3 (unit equivalence form).** The inverse image `p^*` of a geometric morphism
`p` is fully faithful if and only if `p^* ≫ p_*` is homotopic to `𝟙 Y`. -/
theorem hasFullyFaithfulInverseImage_iff_areHomotopic_id (p : GeometricMorphism.{u, v} X Y) :
    HasFullyFaithfulInverseImage p ↔ AreHomotopic (p.inverseImage ≫ p.pushforward) (𝟙 Y) := by
  have : Y.Quasicategory := p.leftExact.1
  have : X.Quasicategory := p.leftExact.2.1
  exact p.adjunction.isFullyFaithful_iff_areHomotopic_id

/-- The inverse image `p^*` is fully faithful if and only if the unit of the induced adjunction on
homotopy categories is an isomorphism at every object of `Y`. -/
theorem hasFullyFaithfulInverseImage_iff_isIso_unit (p : GeometricMorphism.{u, v} X Y)
    (adj : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward) :
    HasFullyFaithfulInverseImage p ↔ ∀ y, IsIso (adj.unit.app y) := by
  have : Y.Quasicategory := p.leftExact.1
  have : X.Quasicategory := p.leftExact.2.1
  exact p.adjunction.isFullyFaithful_iff_isIso_unit adj

/-- Full faithfulness of the inverse image depends only on the direct image up to homotopy. -/
theorem hasFullyFaithfulInverseImage_iff_of_areHomotopic {p q : GeometricMorphism.{u, v} X Y}
    (h : AreHomotopic p.pushforward q.pushforward) :
    HasFullyFaithfulInverseImage p ↔ HasFullyFaithfulInverseImage q := by
  have : Y.Quasicategory := p.leftExact.1
  have : X.Quasicategory := p.leftExact.2.1
  have hinv := (GeometricMorphism.areHomotopic_pushforward_iff_inverseImage p q).1 h
  exact ⟨isFullyFaithful_of_areHomotopic hinv, isFullyFaithful_of_areHomotopic hinv.symm⟩

/-- Every equivalence of ∞-topoi has a fully faithful inverse image. -/
theorem hasFullyFaithfulInverseImage_of_categoricalEquivalence (p : GeometricMorphism.{u, v} X Y)
    (hp : SimplicialMap.IsCategoricalEquivalence p.pushforward) :
    HasFullyFaithfulInverseImage p := by
  have : Y.Quasicategory := p.leftExact.1
  have : X.Quasicategory := p.leftExact.2.1
  obtain ⟨e, he, _, h2⟩ :=
    exists_geometricMorphism_of_equivalence p.sourceTopos p.targetTopos hp.categoricalEquivalences
  have hinv : AreHomotopic p.inverseImage e.inverseImage :=
    (GeometricMorphism.areHomotopic_pushforward_iff_inverseImage p e).1
      (he ▸ AreHomotopic.refl p.pushforward)
  have heff : HasFullyFaithfulInverseImage e :=
    (hasFullyFaithfulInverseImage_iff_areHomotopic_id e).2 (he ▸ h2)
  exact isFullyFaithful_of_areHomotopic hinv.symm heff

/-- Any geometric morphism arising from a categorical equivalence has fully faithful inverse
image. -/
theorem hasFullyFaithfulInverseImage_ofCategoricalEquivalences [X.Quasicategory]
    (hY : IsInfinityTopos.{u, v} Y) {e : X ⟶ Y} (he : SSet.categoricalEquivalences e) :
    HasFullyFaithfulInverseImage (GeometricMorphism.ofCategoricalEquivalences hY he) :=
  hasFullyFaithfulInverseImage_of_categoricalEquivalence _
    ((GeometricMorphism.ofCategoricalEquivalences_pushforward hY he).symm ▸
      (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences e).2 he)

/-- Any geometric morphism arising from a simplicial isomorphism has fully faithful inverse
image. -/
theorem hasFullyFaithfulInverseImage_ofIso (hY : IsInfinityTopos.{u, v} Y) (e : X ≅ Y) :
    HasFullyFaithfulInverseImage (GeometricMorphism.ofIso hY e) :=
  hasFullyFaithfulInverseImage_of_categoricalEquivalence _
    ((GeometricMorphism.ofIso_pushforward hY e).symm ▸
      SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)

/-- **Unconditional composition stability of fully faithful inverse images.** If `p` and `q` are
geometric morphisms with fully faithful inverse images, then `p.comp q` has a fully faithful inverse
image. -/
theorem HasFullyFaithfulInverseImage.comp {p : GeometricMorphism.{u, v} X Y}
    {q : GeometricMorphism.{u, v} Y Z} (hp : HasFullyFaithfulInverseImage p)
    (hq : HasFullyFaithfulInverseImage q) :
    HasFullyFaithfulInverseImage (p.comp q) :=
  SimplicialMap.IsFullyFaithful.comp hq hp

/-- **HTT Definition 7.3.6.1 (parameterized over properness).** Given a class `Proper` of proper
geometric morphisms of ∞-topoi, a geometric morphism `p : X ⟶ Y` is *cell-like* if it belongs to
`Proper` and its inverse image `p^* : Y ⟶ X` is fully faithful. -/
@[expose] def IsToposCellLike
    (Proper : ∀ {A B : SSet.{max (u + 1) v}}, GeometricMorphism.{u, v} A B → Prop)
    (p : GeometricMorphism.{u, v} X Y) : Prop :=
  Proper p ∧ HasFullyFaithfulInverseImage p

/-- Every equivalence of ∞-topoi is cell-like with respect to any properness class containing
equivalences. -/
theorem isToposCellLike_of_categoricalEquivalence
    {Proper : ∀ {A B : SSet.{max (u + 1) v}}, GeometricMorphism.{u, v} A B → Prop}
    (hProperEquiv : ∀ {A B : SSet.{max (u + 1) v}} (f : GeometricMorphism.{u, v} A B),
      SimplicialMap.IsCategoricalEquivalence f.pushforward → Proper f)
    (p : GeometricMorphism.{u, v} X Y)
    (hp : SimplicialMap.IsCategoricalEquivalence p.pushforward) :
    IsToposCellLike Proper p :=
  ⟨hProperEquiv p hp, hasFullyFaithfulInverseImage_of_categoricalEquivalence p hp⟩

/-- Every simplicial isomorphism of ∞-topoi is cell-like with respect to any properness class
containing equivalences. -/
theorem isToposCellLike_ofIso
    {Proper : ∀ {A B : SSet.{max (u + 1) v}}, GeometricMorphism.{u, v} A B → Prop}
    (hProperEquiv : ∀ {A B : SSet.{max (u + 1) v}} (f : GeometricMorphism.{u, v} A B),
      SimplicialMap.IsCategoricalEquivalence f.pushforward → Proper f)
    (hY : IsInfinityTopos.{u, v} Y) (e : X ≅ Y) :
    IsToposCellLike Proper (GeometricMorphism.ofIso hY e) :=
  isToposCellLike_of_categoricalEquivalence hProperEquiv _
    ((GeometricMorphism.ofIso_pushforward hY e).symm ▸
      SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)

/-- **HTT Warning 7.3.6.2 (stability under composition).** For any class `Proper` of proper
geometric morphisms that is closed under composition, the class of topos-theoretic cell-like
geometric morphisms is closed under composition. -/
theorem IsToposCellLike.comp
    {Proper : ∀ {A B : SSet.{max (u + 1) v}}, GeometricMorphism.{u, v} A B → Prop}
    (hProperComp : ∀ {A B C : SSet.{max (u + 1) v}} (f : GeometricMorphism.{u, v} A B)
      (g : GeometricMorphism.{u, v} B C), Proper f → Proper g → Proper (f.comp g))
    {p : GeometricMorphism.{u, v} X Y} {q : GeometricMorphism.{u, v} Y Z}
    (hp : IsToposCellLike Proper p) (hq : IsToposCellLike Proper q) :
    IsToposCellLike Proper (p.comp q) :=
  ⟨hProperComp p q hp.1 hq.1, hp.2.comp hq.2⟩

/-- Invariance of `IsToposCellLike Proper` under homotopy of pushforwards, whenever `Proper` is
homotopy-invariant. -/
theorem isToposCellLike_iff_of_areHomotopic
    {Proper : ∀ {A B : SSet.{max (u + 1) v}}, GeometricMorphism.{u, v} A B → Prop}
    (hProperHom : ∀ {A B : SSet.{max (u + 1) v}} {f g : GeometricMorphism.{u, v} A B},
      AreHomotopic f.pushforward g.pushforward → (Proper f ↔ Proper g))
    {p q : GeometricMorphism.{u, v} X Y} (h : AreHomotopic p.pushforward q.pushforward) :
    IsToposCellLike Proper p ↔ IsToposCellLike Proper q :=
  and_congr (hProperHom h) (hasFullyFaithfulInverseImage_iff_of_areHomotopic h)

end GeometricMorphisms

/-! ### 2. Topological cell-like maps vs fiberwise trivial shape -/

section TopologicalMaps

universe u

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Topos-theoretic cell-like condition for a continuous map `p : C(X, Y)`: `p` is topologically
proper (`IsProperMap p`) and the induced geometric morphism `p_* : Shv(X) ⟶ Shv(Y)` has fully
faithful inverse image `p^*`. -/
@[expose] def IsToposCellLikeMap (p : C(X, Y)) : Prop :=
  IsProperMap p ∧ HasFullyFaithfulInverseImage (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p))

/-- Classical point-set fiberwise trivial-shape condition from HTT Warning 7.3.6.2: every point
fiber `p ⁻¹' {y}` has trivial sheaf shape. -/
@[expose] def HasFiberwiseTrivialShape (p : C(X, Y)) : Prop :=
  ∀ y : Y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y}))

theorem isToposCellLikeMap_iff (p : C(X, Y)) :
    IsToposCellLikeMap p ↔
      IsProperMap p ∧ SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p)) :=
  Iff.rfl

/-- Every identity map is topos-theoretic cell-like. -/
theorem isToposCellLikeMap_id (X : Type u) [TopologicalSpace X] :
    IsToposCellLikeMap (ContinuousMap.id X) := by
  refine ⟨isProperMap_id, ?_⟩
  have hpush : (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} (ContinuousMap.id X))).pushforward =
      𝟙 _ := by
    change sheafDirectImage (uliftContinuousMap.{u, u + 1} (ContinuousMap.id X)) spaces.{u} = 𝟙 _
    have hid : uliftContinuousMap.{u, u + 1} (ContinuousMap.id X) = ContinuousMap.id (ULift.{u + 1} X) := by
      ext x
      rfl
    rw [hid, sheafDirectImage_id]
  exact hasFullyFaithfulInverseImage_of_categoricalEquivalence _
    (hpush ▸ SimplicialMap.IsCategoricalEquivalence.id _)

/-- Every homeomorphism induces a simplicial isomorphism on sheaves of spaces, and is therefore
topos-theoretic cell-like. -/
theorem isToposCellLikeMap_of_homeomorph (e : X ≃ₜ Y) :
    IsToposCellLikeMap (e : C(X, Y)) := by
  refine ⟨e.isProperMap, ?_⟩
  let uE : C(ULift.{u + 1} X, ULift.{u + 1} Y) := uliftContinuousMap.{u, u + 1} (e : C(X, Y))
  let uI : C(ULift.{u + 1} Y, ULift.{u + 1} X) := uliftContinuousMap.{u, u + 1} (e.symm : C(Y, X))
  have h1 : sheafDirectImage uE spaces.{u} ≫ sheafDirectImage uI spaces.{u} = 𝟙 _ := by
    rw [← sheafDirectImage_comp]
    have hcomp : uI.comp uE = ContinuousMap.id _ := by
      ext x
      exact e.symm_apply_apply x.down
    rw [hcomp, sheafDirectImage_id]
  have h2 : sheafDirectImage uI spaces.{u} ≫ sheafDirectImage uE spaces.{u} = 𝟙 _ := by
    rw [← sheafDirectImage_comp]
    have hcomp : uE.comp uI = ContinuousMap.id _ := by
      ext y
      exact e.apply_symm_apply y.down
    rw [hcomp, sheafDirectImage_id]
  let iso : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ≅
      (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) :=
    { hom := sheafDirectImage uE spaces.{u}
      inv := sheafDirectImage uI spaces.{u}
      hom_inv_id := h1
      inv_hom_id := h2 }
  have : IsIso (sheafGeometricMorphism uE).pushforward := iso.isIso_hom
  exact hasFullyFaithfulInverseImage_of_categoricalEquivalence _
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _)

/-- **HTT Warning 7.3.6.2 (unconditional composition stability for topological spaces).** The
composite of two topos-theoretic cell-like continuous maps is topos-theoretic cell-like. -/
theorem IsToposCellLikeMap.comp {p : C(X, Y)} {q : C(Y, Z)}
    (hp : IsToposCellLikeMap p) (hq : IsToposCellLikeMap q) :
    IsToposCellLikeMap (q.comp p) := by
  refine ⟨hq.1.comp hp.1, ?_⟩
  have hcomp : uliftContinuousMap.{u, u + 1} (q.comp p) =
      (uliftContinuousMap.{u, u + 1} q).comp (uliftContinuousMap.{u, u + 1} p) := by
    ext x
    rfl
  have hpush : (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} (q.comp p))).pushforward =
      ((sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)).comp
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} q))).pushforward := by
    change sheafDirectImage (uliftContinuousMap.{u, u + 1} (q.comp p)) spaces.{u} =
      sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u} ≫
        sheafDirectImage (uliftContinuousMap.{u, u + 1} q) spaces.{u}
    rw [hcomp, sheafDirectImage_comp]
  exact (hasFullyFaithfulInverseImage_iff_of_areHomotopic (hpush ▸ AreHomotopic.refl _)).2
    (hp.2.comp hq.2)

/-- A topos-theoretic cell-like map induces a homotopy equivalence on sheaf shapes (HTT Remark
7.3.6.3). -/
theorem IsToposCellLikeMap.areHomotopic_shape {p : C(X, Y)} (hp : IsToposCellLikeMap p) :
    AreHomotopic
      (constantSheafFunctor (ULift.{u + 1} X) ≫ sheafGlobalSections (ULift.{u + 1} X) spaces.{u})
      (constantSheafFunctor (ULift.{u + 1} Y) ≫ sheafGlobalSections (ULift.{u + 1} Y) spaces.{u}) :=
  areHomotopic_shape_of_isFullyFaithful hp.2

/-- A topos-theoretic cell-like map preserves and reflects trivial sheaf shape. -/
theorem IsToposCellLikeMap.hasTrivialSheafShape_iff {p : C(X, Y)} (hp : IsToposCellLikeMap p) :
    HasTrivialSheafShape (ULift.{u + 1} X) ↔ HasTrivialSheafShape (ULift.{u + 1} Y) :=
  hasTrivialSheafShape_iff_of_isFullyFaithful hp.2

/-- For any topological space `Y`, the projection `Y × PUnit ⟶ Y` is a homeomorphism and hence
topos-theoretic cell-like. -/
theorem isToposCellLikeMap_fst_punit (Y : Type u) [TopologicalSpace Y] :
    IsToposCellLikeMap (ContinuousMap.fst : C(Y × PUnit.{u + 1}, Y)) := by
  let e : Y × PUnit.{u + 1} ≃ₜ Y := Homeomorph.prodPUnit Y
  have he : (e : C(Y × PUnit.{u + 1}, Y)) = ContinuousMap.fst := by
    ext x
    rfl
  exact he ▸ isToposCellLikeMap_of_homeomorph e

/-- **Direction `(topos cell-like) ⇒ (fiberwise trivial shape)`.** Every topos-theoretic cell-like
map between Hausdorff spaces with locally compact target has fibers of trivial sheaf shape
(connecting to HTT Corollary 7.3.6.5). -/
theorem IsToposCellLikeMap.hasFiberwiseTrivialShape [T2Space X] [T2Space Y] [LocallyCompactSpace Y]
    {p : C(X, Y)} (hp : IsToposCellLikeMap p) :
    HasFiberwiseTrivialShape p :=
  hasTrivialSheafShape_preimage_of_isFullyFaithful hp.1 hp.2

/-- **Positive equivalence on finite-dimensional locally compact paracompact Hausdorff targets.**
When `Y` is locally compact, paracompact, Hausdorff, and of finite covering dimension, a proper map
`p : X ⟶ Y` from a Hausdorff space `X` is topos-theoretic cell-like if and only if every point fiber
has trivial sheaf shape (HTT Corollary 7.3.6.5 / positive clause of Warning 7.3.6.2). -/
theorem isToposCellLikeMap_iff_hasFiberwiseTrivialShape_of_finiteDim [T2Space X] [T2Space Y]
    [LocallyCompactSpace Y] [ParacompactSpace Y] {n : ℕ} (hY : HasCoveringDimLE Y n)
    {p : C(X, Y)} (hp : IsProperMap p) :
    IsToposCellLikeMap p ↔ HasFiberwiseTrivialShape p := by
  rw [isToposCellLikeMap_iff, and_iff_right hp]
  exact isFullyFaithful_sheafPullback_iff_forall_hasTrivialSheafShape hY hp

/-- The projection `Y × K ⟶ Y` is topos-theoretic cell-like when `Y` is locally compact,
paracompact, Hausdorff, and of finite covering dimension, and `K` is compact Hausdorff of trivial
sheaf shape. -/
theorem isToposCellLikeMap_fst_of_trivialShape [T2Space Y] [LocallyCompactSpace Y]
    [ParacompactSpace Y] {n : ℕ} (hY : HasCoveringDimLE Y n) {K : Type u} [TopologicalSpace K]
    [T2Space K] [CompactSpace K] (hK : HasTrivialSheafShape (ULift.{u + 1} K)) :
    IsToposCellLikeMap (ContinuousMap.fst : C(Y × K, Y)) :=
  ⟨isProperMap_fst_of_compactSpace, isFullyFaithful_sheafPullback_fst hY hK⟩

end TopologicalMaps

/-! ### 3. Indiscrete trivial shape and connectedness obstruction -/

section ShapeCriteria

universe u

/-- A nonempty space whose topology is indiscrete (every open subset is `⊥` or `⊤`) has trivial
sheaf shape: its open-set poset is isomorphic to that of a point, so `Shv(X) ≅ Shv(∗)`. -/
theorem hasTrivialSheafShape_of_indiscrete {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    [Nonempty X] (hInd : ∀ U : Opens X, U = ⊥ ∨ U = ⊤) :
    HasTrivialSheafShape X := by
  let q : C(X, PUnit.{u + 2}) := ⟨fun _ ↦ PUnit.unit, continuous_const⟩
  rw [hasTrivialSheafShape_iff_isFullyFaithful_sheafPullback q]
  classical
  let sFun : Opens X → Opens PUnit.{u + 2} :=
    fun U ↦ if (U : Set X).Nonempty then ⊤ else ⊥
  have hs_pre : ∀ V : Opens PUnit.{u + 2}, sFun (preimageOpens q V) = V := by
    intro V
    by_cases hV : PUnit.unit ∈ V
    · have hVt : V = ⊤ := Opens.ext (Set.eq_univ_of_forall fun ⟨⟩ ↦ hV)
      subst hVt
      simp [sFun]
    · have hVb : V = ⊥ := Opens.ext (Set.eq_empty_of_forall_notMem fun ⟨⟩ hx ↦ hV hx)
      subst hVb
      simp [sFun]
  have hpre_s : ∀ U : Opens X, preimageOpens q (sFun U) = U := by
    intro U
    rcases hInd U with rfl | rfl
    · simp [sFun]
      rfl
    · simp [sFun]
      rfl
  let e : Opens X ≃o Opens PUnit.{u + 2} :=
    { toFun := sFun
      invFun := preimageOpens q
      left_inv := hpre_s
      right_inv := hs_pre
      map_rel_iff' := by
        intro U V
        change sFun U ≤ sFun V ↔ U ≤ V
        constructor
        · intro h
          have := (preimageOpens q).monotone h
          rwa [hpre_s U, hpre_s V] at this
        · intro h
          dsimp only [sFun]
          split_ifs with hU hV
          · exact le_rfl
          · exact (hV (hU.mono h)).elim
          · exact bot_le
          · exact le_rfl }
  let eHom : Opens X →o Opens PUnit.{u + 2} := ⟨e, e.monotone⟩
  have hsSheaf : ∀ F : nerve (Opens PUnit.{u + 2})ᵒᵖ ⟶ spaces.{u},
      IsSheaf F → IsSheaf (nerveMap eHom.monotone.functor.op ≫ F) := by
    intro F hF U S hS
    let T : Set (Opens PUnit.{u + 2}) := {V | e.symm V ∈ S}
    have hT : IsCoveringSieve (e U) T := by
      refine ⟨fun V V' h hV ↦ hS.1 (e.symm.monotone h) hV,
        fun V hV ↦ (e.symm_apply_le).1 (hS.2.1 _ hV), fun y hy ↦ ?_⟩
      cases y
      have hUtop : U = ⊤ := by
        rcases hInd U with rfl | rfl
        · exfalso
          have : e ⊥ = ⊥ := by simp [e, sFun]
          rw [this] at hy
          exact hy
        · rfl
      subst hUtop
      obtain ⟨x⟩ := ‹Nonempty X›
      obtain ⟨U', hU'S, hxU'⟩ := Set.mem_iUnion₂.1 (hS.2.2 (show x ∈ (⊤ : Opens X) from trivial))
      have hU'top : U' = ⊤ := by
        rcases hInd U' with rfl | rfl
        · exact hxU'.elim
        · rfl
      subst hU'top
      refine Set.mem_iUnion₂.2 ⟨e ⊤, ?_, hy⟩
      change e.symm (e ⊤) ∈ S
      rwa [e.symm_apply_apply]
    exact (isLimitDiagram_posetCone_comp_iff_of_embedding eHom
      (fun h ↦ e.le_iff_le.1 h) F
      (fun U' _ ↦ by
        change U' ∈ S ↔ e.symm (e U') ∈ S
        rw [e.symm_apply_apply])
      (fun V _ _ ↦ ⟨e.symm V, e.apply_symm_apply V⟩)).2 (hF (e U) T hT)
  let invMap : (sheavesOfSpace PUnit.{u + 2} spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
    fullSubcategoryPre (nerveMap eHom.monotone.functor.op) fun F hF ↦
      (mem_sheavesOfSpace_vertex _).2 (hsSheaf F ((mem_sheavesOfSpace_vertex F).1 hF))
  have hcomp₁ : nerveMap (preimageOpens q).monotone.functor.op ≫
      nerveMap eHom.monotone.functor.op = 𝟙 _ :=
    congrArg nerveMap (CategoryTheory.Functor.ext
      (F := (preimageOpens q).monotone.functor.op ⋙ eHom.monotone.functor.op) (G := 𝟭 _)
      (fun V ↦ congrArg op (hs_pre V.unop)) fun _ _ _ ↦ Subsingleton.elim _ _)
  have hcomp₂ : nerveMap eHom.monotone.functor.op ≫
      nerveMap (preimageOpens q).monotone.functor.op = 𝟙 _ :=
    congrArg nerveMap (CategoryTheory.Functor.ext
      (F := eHom.monotone.functor.op ⋙ (preimageOpens q).monotone.functor.op) (G := 𝟭 _)
      (fun U ↦ congrArg op (hpre_s U.unop)) fun _ _ _ ↦ Subsingleton.elim _ _)
  have h1 : sheafDirectImage q spaces.{u} ≫ invMap = 𝟙 _ := by
    apply (cancel_mono (sheavesOfSpace X spaces.{u}).ι).1
    rw [Category.assoc, fullSubcategoryPre_ι, sheafDirectImage_ι_assoc, ← NatTrans.comp_app,
      ← MonoidalClosed.pre_map, hcomp₂, MonoidalClosed.pre_id, NatTrans.id_app,
      Category.comp_id, Category.id_comp]
  have h2 : invMap ≫ sheafDirectImage q spaces.{u} = 𝟙 _ := by
    apply (cancel_mono (sheavesOfSpace PUnit.{u + 2} spaces.{u}).ι).1
    rw [Category.assoc, sheafDirectImage_ι, fullSubcategoryPre_ι_assoc, ← NatTrans.comp_app,
      ← MonoidalClosed.pre_map, hcomp₁, MonoidalClosed.pre_id, NatTrans.id_app,
      Category.comp_id, Category.id_comp]
  let iso : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ≅
      (sheavesOfSpace PUnit.{u + 2} spaces.{u} : SSet.{u + 1}) :=
    { hom := sheafDirectImage q spaces.{u}
      inv := invMap
      hom_inv_id := h1
      inv_hom_id := h2 }
  have : IsIso (sheafGeometricMorphism q).pushforward := iso.isIso_hom
  exact hasFullyFaithfulInverseImage_of_categoricalEquivalence (sheafGeometricMorphism q)
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _)

/-- Every one-point space has trivial sheaf shape. -/
theorem hasTrivialSheafShape_of_subsingleton {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    [Subsingleton X] [Nonempty X] :
    HasTrivialSheafShape X :=
  hasTrivialSheafShape_of_indiscrete fun U ↦ by
    by_cases h : ∃ x, x ∈ U
    · obtain ⟨x, hx⟩ := h
      exact .inr (Opens.ext (Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx))
    · exact .inl (Opens.ext (Set.eq_empty_of_forall_notMem fun x hx ↦ h ⟨x, hx⟩))

/-- Every nonempty indiscrete space is irreducible, so its open-sheaf shape functor in the sense of
HTT Lemma 7.3.6.11 is strictly the identity. -/
theorem irreducibleSpace_of_indiscrete {X : Type u} [TopologicalSpace X] [Nonempty X]
    (hInd : ∀ U : Opens X, U = ⊥ ∨ U = ⊤) :
    IrreducibleSpace X where
  toPreirreducibleSpace := PreirreducibleSpace.of_forall_nonempty_inter fun U V hU hV hUne hVne ↦ by
    have hUt : (⟨U, hU⟩ : Opens X) = ⊤ := (hInd ⟨U, hU⟩).resolve_left fun h ↦ by
      have : U = ∅ := congrArg (fun W : Opens X ↦ (W : Set X)) h
      exact hUne.ne_empty this
    have hVt : (⟨V, hV⟩ : Opens X) = ⊤ := (hInd ⟨V, hV⟩).resolve_left fun h ↦ by
      have : V = ∅ := congrArg (fun W : Opens X ↦ (W : Set X)) h
      exact hVne.ne_empty this
    obtain ⟨x⟩ := ‹Nonempty X›
    refine ⟨x, ?_, ?_⟩
    · have : U = Set.univ := congrArg (fun W : Opens X ↦ (W : Set X)) hUt
      rw [this]; trivial
    · have : V = Set.univ := congrArg (fun W : Opens X ↦ (W : Set X)) hVt
      rw [this]; trivial
  toNonempty := inferInstance

private theorem eqToIso_homMk_eq {C : SSet.{u}} {x y x' y' : C _⦋0⦌}
    (e : SSet.Edge x y) (e' : SSet.Edge x' y') (hx : x = x') (hy : y = y')
    (he : e.edge = e'.edge) :
    (eqToIso (congrArg HomotopyCategory.mk hx)).hom ≫ homMk e' =
      homMk e ≫ (eqToIso (congrArg HomotopyCategory.mk hy)).hom := by
  subst hx hy
  simp [Edge.ext he]

/-- Helper: evaluating the constant sheaf `c(ULift Bool)` on any open subset containing a point `z`
admits a surjection from its path components onto `ULift Bool`, detected by the skyscraper sheaf at
`z`. -/
private theorem exists_surjective_π₀_constantSheaf_of_mem {X : Type (u + 1)} [TopologicalSpace X]
    [Small.{u} X] {W : Opens X} {z : X} (hz : z ∈ W) :
    let K : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan (ULift.{u} Bool))
    let F := (constantSheafFunctor X).app (op ⦋0⦌) K
    ∃ φ : π₀ (sheafSections F W) → ULift.{u} Bool, Function.Surjective φ := by
  intro K F
  let Sz := skyscraperSheaf z (ULift.{u} Bool)
  have hSzTop : sheafValue Sz ⊤ =
      spaces.ofKan (discreteKan (PLift (z ∈ (⊤ : Opens X)) → ULift.{u} Bool)) :=
    sheafValue_skyscraperSheaf z (ULift.{u} Bool) ⊤
  obtain ⟨fwd, hfwd⟩ := (bijective_spacesπ₀_map (x := K) hSzTop).2
    (fun c ↦ (skyscraperSectionsEquiv z (ULift.{u} Bool) ⊤).symm
      (fun _ ↦ (π₀DiscreteKanEquiv (ULift.{u} Bool)) c))
  have hEqTop (G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
      (sheafGlobalSections X spaces.{u}).app (op ⦋0⦌) G = sheafValue G ⊤ := by
    refine Eq.trans ?_ (evalAtVertex_functionSpaceVertexEquiv (sheafDiagram G) (posetOpVertex ⊤))
    rw [sheafDiagram, Equiv.apply_symm_apply]
    rfl
  obtain ⟨adj⟩ := (constantSheafFunctor_isLeftAdjoint X).nonempty_adjunction
  let eqSz : HomotopyCategory.mk (sheafValue Sz ⊤) ≅
      (mapHomotopyCategory (sheafGlobalSections X spaces.{u})).obj (HomotopyCategory.mk Sz) :=
    eqToIso (congrArg HomotopyCategory.mk (hEqTop Sz).symm)
  let αHom : HomotopyCategory.mk F ⟶ HomotopyCategory.mk Sz :=
    (adj.homEquiv (HomotopyCategory.mk K) (HomotopyCategory.mk Sz)).symm (fwd ≫ eqSz.hom)
  obtain ⟨α, hα⟩ : ∃ α : SSet.Edge F Sz, homMk α = αHom :=
    exists_edge_of_homotopyCategory_hom αHom
  have hUnitα : adj.unit.app (HomotopyCategory.mk K) ≫
      (mapHomotopyCategory (sheafGlobalSections X spaces.{u})).map (homMk α) =
      fwd ≫ eqSz.hom := by
    have h1 := adj.homEquiv_unit (X := HomotopyCategory.mk K) (Y := HomotopyCategory.mk Sz) (f := αHom)
    exact (congrArg (fun m ↦ adj.unit.app (HomotopyCategory.mk K) ≫
      (mapHomotopyCategory (sheafGlobalSections X spaces.{u})).map m) hα).trans
        (h1.symm.trans (Equiv.apply_symm_apply _ _))
  let φ : π₀ (sheafSections F W) → ULift.{u} Bool :=
    fun c ↦ skyscraperSectionsEquiv z (ULift.{u} Bool) W (mapπ₀ (sheafSectionsMap α W) c) ⟨hz⟩
  refine ⟨φ, fun b ↦ ?_⟩
  let eqF : (mapHomotopyCategory (sheafGlobalSections X spaces.{u})).obj (HomotopyCategory.mk F) ≅
      HomotopyCategory.mk (sheafValue F ⊤) :=
    eqToIso (congrArg HomotopyCategory.mk (hEqTop F))
  let d : π₀ (spaces.vertexEquiv K).obj := (π₀DiscreteKanEquiv (ULift.{u} Bool)).symm b
  let cTop : π₀ (sheafSections F ⊤) :=
    spacesπ₀.map (adj.unit.app (HomotopyCategory.mk K) ≫ eqF.hom) d
  refine ⟨mapπ₀ (sheafSectionsRestriction F le_top) cTop, ?_⟩
  dsimp only [φ]
  rw [mapπ₀_sheafSectionsMap_restriction α le_top cTop,
    skyscraperSectionsEquiv_restriction z (ULift.{u} Bool) le_top _ ⟨hz⟩]
  have hComm : eqF.hom ≫ homMk (sheafValueMap α ⊤) =
      (mapHomotopyCategory (sheafGlobalSections X spaces.{u})).map (homMk α) ≫ eqSz.inv :=
    eqToIso_homMk_eq (α.map (sheafGlobalSections X spaces.{u})) (sheafValueMap α ⊤)
      (hEqTop F) (hEqTop Sz) rfl
  have hMapTop : mapπ₀ (sheafSectionsMap α ⊤) cTop = spacesπ₀.map fwd d := by
    have h1 : mapπ₀ (sheafSectionsMap α ⊤) cTop =
        spacesπ₀.map (homMk (sheafValueMap α ⊤)) cTop :=
      (spacesπ₀_map_homMk (sheafValueMap α ⊤) cTop).symm
    have h2 : spacesπ₀.map (homMk (sheafValueMap α ⊤)) cTop =
        spacesπ₀.map ((adj.unit.app (HomotopyCategory.mk K) ≫ eqF.hom) ≫
          homMk (sheafValueMap α ⊤)) d :=
      (Functor.map_comp_apply spacesπ₀ (adj.unit.app (HomotopyCategory.mk K) ≫ eqF.hom)
        (homMk (sheafValueMap α ⊤)) d).symm
    have h3 : (adj.unit.app (HomotopyCategory.mk K) ≫ eqF.hom) ≫ homMk (sheafValueMap α ⊤) =
        fwd := by
      calc
        (adj.unit.app (HomotopyCategory.mk K) ≫ eqF.hom) ≫ homMk (sheafValueMap α ⊤)
          = adj.unit.app (HomotopyCategory.mk K) ≫ eqF.hom ≫ homMk (sheafValueMap α ⊤) :=
            Category.assoc _ _ _
        _ = adj.unit.app (HomotopyCategory.mk K) ≫
              (mapHomotopyCategory (sheafGlobalSections X spaces.{u})).map (homMk α) ≫ eqSz.inv :=
            congrArg (adj.unit.app (HomotopyCategory.mk K) ≫ ·) hComm
        _ = (adj.unit.app (HomotopyCategory.mk K) ≫
              (mapHomotopyCategory (sheafGlobalSections X spaces.{u})).map (homMk α)) ≫ eqSz.inv :=
            (Category.assoc _ _ _).symm
        _ = (fwd ≫ eqSz.hom) ≫ eqSz.inv := congrArg (· ≫ eqSz.inv) hUnitα
        _ = fwd := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact h1.trans (h2.trans
      (congrArg (fun m : HomotopyCategory.mk K ⟶ HomotopyCategory.mk (sheafValue Sz ⊤) ↦
        spacesπ₀.map m d) h3))
  refine (congrArg (fun t ↦ skyscraperSectionsEquiv z (ULift.{u} Bool) ⊤ t ⟨trivial⟩)
    (hMapTop.trans (congrFun hfwd d))).trans ?_
  rw [Equiv.apply_symm_apply]
  exact (π₀DiscreteKanEquiv (ULift.{u} Bool)).apply_symm_apply b

/-- **Connectedness obstruction for trivial sheaf shape.** No space admitting a clopen partition
into two disjoint nonempty open subsets has trivial sheaf shape. -/
theorem not_hasTrivialSheafShape_of_clopen_split {X : Type (u + 1)} [TopologicalSpace X]
    [Small.{u} X] {U V : Opens X} (hUV : U ⊔ V = ⊤) (hdisj : U ⊓ V = ⊥)
    (hU : (U : Set X).Nonempty) (hV : (V : Set X).Nonempty) :
    ¬ HasTrivialSheafShape X := by
  intro hShape
  let K : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan (ULift.{u} Bool))
  let F := (constantSheafFunctor X).app (op ⦋0⦌) K
  obtain ⟨x, hx⟩ := hU
  obtain ⟨y, hy⟩ := hV
  obtain ⟨φU, hφU⟩ := exists_surjective_π₀_constantSheaf_of_mem hx
  obtain ⟨φV, hφV⟩ := exists_surjective_π₀_constantSheaf_of_mem hy
  -- Build the pullback square `F(⊤) ⟶ F(U), F(V) ⟶ F(⊥)` from the sheaf condition on `U ⊔ V = ⊤`.
  let sq := posetSquare (w := (⊤ : Opens X)) (u := U) (v := V) (t := (⊥ : Opens X))
    le_top le_top bot_le bot_le
  let cov : Set (Opens X) := {W | W ≤ U ∨ W ≤ V}
  have hS : IsCoveringSieve (⊤ : Opens X) cov := by
    refine ⟨fun W W' h hW ↦ hW.imp h.trans h.trans, fun _ _ ↦ le_top, fun z _ ↦ ?_⟩
    have hz : z ∈ (U ⊔ V : Opens X) := by
      rw [hUV]
      trivial
    rw [Set.mem_iUnion₂]
    exact hz.elim (fun h ↦ ⟨U, .inl le_rfl, h⟩) fun h ↦ ⟨V, .inr le_rfl, h⟩
  have hpb : IsPullbackSquare (sq ≫ sheafDiagram F) :=
    (isLimitDiagram_posetCone_union_iff_isPullbackSquare (· ∈ cov)
      (sheafDiagram F) le_top le_top bot_le bot_le
      (fun W hWU hWV ↦ hdisj ▸ le_inf hWU hWV) fun _ _ ↦ Iff.rfl).1
        (isSheaf_sheafDiagram F ⊤ _ hS)
  have hSubBot : Subsingleton (π₀ (sheafSections F ⊥)) :=
    subsingleton_π₀_of_isFinal_spaces ((isSheaf_sheafDiagram F).isFinal_bot)
  have hSide {a b : Opens X} (hab : b ≤ a) (m : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1])
      (hm : m ≫ sq = SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE hab).op).edge) :
      SSet.yonedaEquiv.symm (sheafRestriction F hab).edge = m ≫ (sq ≫ sheafDiagram F) :=
    ((SSet.yonedaEquiv_symm_comp (nerve.edgeMk (homOfLE hab).op).edge (sheafDiagram F)).symm.trans
      (congrArg (· ≫ sheafDiagram F) hm.symm)).trans (Category.assoc _ _ _)
  have hSide_xa : SSet.yonedaEquiv.symm (sheafRestriction F (le_top : U ≤ ⊤)).edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ (sq ≫ sheafDiagram F) :=
    hSide le_top _ (SSet.yonedaEquiv.injective (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))
  have hSide_xb : SSet.yonedaEquiv.symm (sheafRestriction F (le_top : V ≤ ⊤)).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (sq ≫ sheafDiagram F) :=
    hSide le_top _ (SSet.yonedaEquiv.injective (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))
  have hSide_ac : SSet.yonedaEquiv.symm (sheafRestriction F (bot_le : ⊥ ≤ U)).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (sq ≫ sheafDiagram F) :=
    hSide bot_le _ (SSet.yonedaEquiv.injective (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))
  have hSide_bc : SSet.yonedaEquiv.symm (sheafRestriction F (bot_le : ⊥ ≤ V)).edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ (sq ≫ sheafDiagram F) :=
    hSide bot_le _ (SSet.yonedaEquiv.injective (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))
  -- Hence `π₀(F(⊤))` maps surjectively onto `Bool × Bool`.
  let ψ : π₀ (sheafSections F ⊤) → Bool × Bool := fun m ↦
    ((φU (mapπ₀ (sheafSectionsRestriction F le_top) m)).down,
      (φV (mapπ₀ (sheafSectionsRestriction F le_top) m)).down)
  have hψ : Function.Surjective ψ := by
    rintro ⟨b₁, b₂⟩
    obtain ⟨a, ha⟩ := hφU ⟨b₁⟩
    obtain ⟨b, hb⟩ := hφV ⟨b₂⟩
    obtain ⟨m, hmU, hmV⟩ := hpb.exists_π₀_spaces hSide_xa hSide_xb hSide_ac hSide_bc a b
      (Subsingleton.elim _ _)
    refine ⟨m, ?_⟩
    change ((φU (mapπ₀ (sheafSectionsRestriction F le_top) m)).down,
      (φV (mapπ₀ (sheafSectionsRestriction F le_top) m)).down) = (b₁, b₂)
    rw [hmU, hmV, ha, hb]
  -- On the other hand, `HasTrivialSheafShape X` yields `F(⊤) ≅ K`, so `π₀(F(⊤)) ≃ Bool`.
  obtain ⟨e⟩ := ((hasTrivialSheafShape_iff_areHomotopic X).1 hShape).nonempty_mapHomotopyCategory_iso
  have hEqTop : (constantSheafFunctor X ≫ sheafGlobalSections X spaces.{u}).app (op ⦋0⦌) K =
      sheafValue F ⊤ := by
    change (sheafGlobalSections X spaces.{u}).app (op ⦋0⦌) F = sheafValue F ⊤
    refine Eq.trans ?_ (evalAtVertex_functionSpaceVertexEquiv (sheafDiagram F) (posetOpVertex ⊤))
    rw [sheafDiagram, Equiv.apply_symm_apply]
    rfl
  let isoK : HomotopyCategory.mk (sheafValue F ⊤) ≅ HomotopyCategory.mk K :=
    eqToIso (congrArg HomotopyCategory.mk hEqTop.symm) ≪≫
      e.app (HomotopyCategory.mk K) ≪≫
      eqToIso (congrArg (fun G ↦ G.toFunctor.obj (HomotopyCategory.mk K)) (hoFunctor.map_id _))
  let g : Bool → Bool × Bool := fun b ↦
    ψ (spacesπ₀.map isoK.inv ((π₀DiscreteKanEquiv (ULift.{u} Bool)).symm ⟨b⟩))
  have hg : Function.Surjective g := by
    intro p
    obtain ⟨m, rfl⟩ := hψ p
    refine ⟨((π₀DiscreteKanEquiv (ULift.{u} Bool)) (spacesπ₀.map isoK.hom m)).down, ?_⟩
    refine congrArg ψ ?_
    have h1 : (π₀DiscreteKanEquiv (ULift.{u} Bool)).symm
        ⟨((π₀DiscreteKanEquiv (ULift.{u} Bool)) (spacesπ₀.map isoK.hom m)).down⟩ =
        spacesπ₀.map isoK.hom m :=
      (π₀DiscreteKanEquiv (ULift.{u} Bool)).symm_apply_apply _
    have h2 : spacesπ₀.map isoK.inv (spacesπ₀.map isoK.hom m) = m := by
      have hc := (Functor.map_comp_apply spacesπ₀ isoK.hom isoK.inv m).symm
      have hi : spacesπ₀.map (isoK.hom ≫ isoK.inv) m = m := by
        rw [Iso.hom_inv_id, spacesπ₀.map_id]
        rfl
      exact hc.trans hi
    exact (congrArg (spacesπ₀.map isoK.inv) h1).trans h2
  obtain ⟨b1, hb1⟩ := hg (false, false)
  obtain ⟨b2, hb2⟩ := hg (false, true)
  obtain ⟨b3, hb3⟩ := hg (true, false)
  cases b1 <;> cases b2 <;> cases b3 <;> simp_all

/-- Every topological space with trivial sheaf shape is connected. -/
theorem connectedSpace_of_hasTrivialSheafShape {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    (h : HasTrivialSheafShape X) : ConnectedSpace X where
  toPreconnectedSpace := ⟨by
    intro U V hU hV hcov hUne hVne
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hUV : (⟨U, hU⟩ : Opens X) ⊔ ⟨V, hV⟩ = ⊤ :=
      Opens.ext (Set.eq_univ_of_subset hcov rfl)
    have hInf : (⟨U, hU⟩ : Opens X) ⊓ ⟨V, hV⟩ = ⊥ := by
      apply Opens.ext
      simpa using hdisj
    exact not_hasTrivialSheafShape_of_clopen_split hUV hInf
      (by simpa using hUne) (by simpa using hVne) h⟩
  toNonempty := h.nonempty

/-- The discrete two-point space `ULift Bool` does not have trivial sheaf shape. -/
theorem not_hasTrivialSheafShape_bool : ¬ HasTrivialSheafShape (ULift.{u + 1} Bool) := by
  intro h
  have : ConnectedSpace (ULift.{u + 1} Bool) := connectedSpace_of_hasTrivialSheafShape h
  have hclopen : IsClopen ({⟨false⟩} : Set (ULift.{u + 1} Bool)) :=
    ⟨isClosed_discrete _, isOpen_discrete _⟩
  rcases isClopen_iff.1 hclopen with h0 | h1
  · exact Set.singleton_ne_empty _ h0
  · have : (⟨true⟩ : ULift.{u + 1} Bool) ∈ ({⟨false⟩} : Set (ULift.{u + 1} Bool)) :=
      h1.symm ▸ trivial
    exact Bool.noConfusion (congrArg ULift.down this)

end ShapeCriteria

/-! ### 4. Explicit strict separation witnesses (HTT Warning 7.3.6.2) -/

section SeparationWitnesses

universe u

/-- `ULift.{u} Bool` equipped with the indiscrete topology (`⊤`). Compact and irreducible, hence of
trivial sheaf shape. -/
@[expose] def IndiscreteBool : Type u := ULift.{u} Bool

instance : TopologicalSpace IndiscreteBool.{u} := ⊤

instance : Finite IndiscreteBool.{u} := inferInstanceAs (Finite (ULift.{u} Bool))

instance : CompactSpace IndiscreteBool.{u} :=
  Finite.compactSpace (X := IndiscreteBool.{u})

instance : Nonempty IndiscreteBool.{u} := ⟨⟨false⟩⟩

theorem indiscreteBool_opens_eq_bot_or_top (U : Opens IndiscreteBool.{u}) :
    U = ⊥ ∨ U = ⊤ := by
  rcases (TopologicalSpace.isOpen_top_iff U.1).1 U.isOpen with h | h
  · exact .inl (Opens.ext h)
  · exact .inr (Opens.ext h)

theorem uliftIndiscreteBool_opens_eq_bot_or_top (U : Opens (ULift.{u + 1} IndiscreteBool.{u})) :
    U = ⊥ ∨ U = ⊤ := by
  rcases (isOpen_induced_iff.1 U.isOpen) with ⟨s, hs, hpre⟩
  rcases (TopologicalSpace.isOpen_top_iff s).1 hs with rfl | rfl
  · exact .inl (Opens.ext hpre.symm)
  · exact .inr (Opens.ext hpre.symm)

instance : IrreducibleSpace IndiscreteBool.{u} :=
  irreducibleSpace_of_indiscrete indiscreteBool_opens_eq_bot_or_top

/-- The indiscrete two-point space has trivial sheaf shape (and strictly identity shape functor in
the sense of HTT Lemma 7.3.6.11). -/
theorem hasTrivialSheafShape_indiscreteBool :
    HasTrivialSheafShape (ULift.{u + 1} IndiscreteBool.{u}) :=
  hasTrivialSheafShape_of_indiscrete uliftIndiscreteBool_opens_eq_bot_or_top

/-- The continuous identity bijection from discrete `ULift.{u} Bool` to indiscrete
`IndiscreteBool.{u}`. -/
@[expose] def discreteToIndiscreteBool : C(ULift.{u} Bool, IndiscreteBool.{u}) :=
  ⟨id, continuous_of_discreteTopology⟩

/-- Every point fiber of `discreteToIndiscreteBool` is a singleton and therefore has trivial sheaf
shape. -/
theorem hasFiberwiseTrivialShape_discreteToIndiscreteBool :
    HasFiberwiseTrivialShape discreteToIndiscreteBool.{u} := by
  intro y
  have : Subsingleton (ULift.{u + 1} (discreteToIndiscreteBool.{u} ⁻¹' {y})) :=
    ⟨fun ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ ↦ by
      have ha' : a = y := ha
      have hb' : b = y := hb
      exact congrArg ULift.up (Subtype.ext (ha'.trans hb'.symm))⟩
  have : Nonempty (ULift.{u + 1} (discreteToIndiscreteBool.{u} ⁻¹' {y})) :=
    ⟨⟨⟨y, rfl⟩⟩⟩
  exact hasTrivialSheafShape_of_subsingleton

/-- The inverse image of sheaves along `discreteToIndiscreteBool` is NOT fully faithful. -/
theorem not_hasFullyFaithfulInverseImage_discreteToIndiscreteBool :
    ¬ HasFullyFaithfulInverseImage
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} discreteToIndiscreteBool.{u})) := by
  intro hff
  have hiff := hasTrivialSheafShape_iff_of_isFullyFaithful hff
  have hX : HasTrivialSheafShape (ULift.{u + 1} (ULift.{u} Bool)) :=
    hiff.2 hasTrivialSheafShape_indiscreteBool
  have : ConnectedSpace (ULift.{u + 1} (ULift.{u} Bool)) := connectedSpace_of_hasTrivialSheafShape hX
  have hclopen : IsClopen ({⟨⟨false⟩⟩} : Set (ULift.{u + 1} (ULift.{u} Bool))) :=
    ⟨isClosed_discrete _, isOpen_discrete _⟩
  rcases isClopen_iff.1 hclopen with h0 | h1
  · exact Set.singleton_ne_empty _ h0
  · have : (⟨⟨true⟩⟩ : ULift.{u + 1} (ULift.{u} Bool)) ∈
        ({⟨⟨false⟩⟩} : Set (ULift.{u + 1} (ULift.{u} Bool))) := h1.symm ▸ trivial
    exact Bool.noConfusion (congrArg (fun z : ULift.{u + 1} (ULift.{u} Bool) ↦ z.down.down) this)

/-- `discreteToIndiscreteBool` is not topos-theoretic cell-like (it fails full faithfulness of the
inverse image, and is also not closed). -/
theorem not_isToposCellLikeMap_discreteToIndiscreteBool :
    ¬ IsToposCellLikeMap discreteToIndiscreteBool.{u} :=
  fun h ↦ not_hasFullyFaithfulInverseImage_discreteToIndiscreteBool h.2

/-- The unit interval `I` equipped with the discrete topology (`⊥`): a Hausdorff, locally compact,
paracompact (and metrizable) space. -/
@[expose] def DiscreteUnitInterval : Type := I

instance : TopologicalSpace DiscreteUnitInterval := ⊥

instance : DiscreteTopology DiscreteUnitInterval := ⟨rfl⟩

instance : T2Space DiscreteUnitInterval := inferInstance

instance : LocallyCompactSpace DiscreteUnitInterval := inferInstance

instance : ParacompactSpace DiscreteUnitInterval where
  locallyFinite_refinement α s _ hcov := by
    refine ⟨DiscreteUnitInterval, fun x ↦ {x}, fun _ ↦ isOpen_discrete _,
      Set.iUnion_of_singleton _, ?_, fun x ↦ ?_⟩
    · intro x
      refine ⟨{x}, (isOpen_discrete _).mem_nhds (Set.mem_singleton x), ?_⟩
      refine (Set.finite_singleton x).subset ?_
      rintro y ⟨z, hz1, hz2⟩
      exact Set.mem_singleton_iff.2
        ((Set.mem_singleton_iff.1 hz2).symm.trans (Set.mem_singleton_iff.1 hz1)).symm
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov.symm ▸ Set.mem_univ x)
      exact ⟨i, Set.singleton_subset_iff.2 hi⟩

/-- The continuous identity bijection from the discrete unit interval to the standard compact
metric unit interval `I`. -/
@[expose] def discreteToUnitInterval : C(DiscreteUnitInterval, I) :=
  ⟨id, continuous_of_discreteTopology⟩

/-- Every point fiber of `discreteToUnitInterval` is a singleton and therefore has trivial sheaf
shape. -/
theorem hasFiberwiseTrivialShape_discreteToUnitInterval :
    HasFiberwiseTrivialShape discreteToUnitInterval := by
  intro y
  have : Subsingleton (ULift.{1} (discreteToUnitInterval ⁻¹' {y})) :=
    ⟨fun ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ ↦ by
      have ha' : a = y := ha
      have hb' : b = y := hb
      exact congrArg ULift.up (Subtype.ext (ha'.trans hb'.symm))⟩
  have : Nonempty (ULift.{1} (discreteToUnitInterval ⁻¹' {y})) :=
    ⟨⟨⟨y, rfl⟩⟩⟩
  exact hasTrivialSheafShape_of_subsingleton

/-- `DiscreteUnitInterval` does not have trivial sheaf shape (it is disconnected). -/
theorem not_hasTrivialSheafShape_discreteUnitInterval :
    ¬ HasTrivialSheafShape (ULift.{1} DiscreteUnitInterval) := by
  intro h
  have : ConnectedSpace (ULift.{1} DiscreteUnitInterval) := connectedSpace_of_hasTrivialSheafShape h
  let zero : ULift.{1} DiscreteUnitInterval := ⟨(0 : I)⟩
  let one : ULift.{1} DiscreteUnitInterval := ⟨(1 : I)⟩
  have hclopen : IsClopen ({zero} : Set (ULift.{1} DiscreteUnitInterval)) :=
    ⟨isClosed_discrete _, isOpen_discrete _⟩
  rcases isClopen_iff.1 hclopen with h0 | h1
  · exact Set.singleton_ne_empty _ h0
  · have hmem : one ∈ ({zero} : Set (ULift.{1} DiscreteUnitInterval)) := h1.symm ▸ trivial
    have hval : (1 : ℝ) = 0 :=
      congrArg (fun z : ULift.{1} DiscreteUnitInterval ↦ (show I from z.down).val) hmem
    exact one_ne_zero hval

/-- The inverse image of sheaves along `discreteToUnitInterval` is NOT fully faithful (since `I` has
trivial sheaf shape by `hasTrivialSheafShape_unitInterval` while `DiscreteUnitInterval` does not). -/
theorem not_hasFullyFaithfulInverseImage_discreteToUnitInterval :
    ¬ HasFullyFaithfulInverseImage
      (sheafGeometricMorphism (uliftContinuousMap.{0, 1} discreteToUnitInterval)) := by
  intro hff
  exact not_hasTrivialSheafShape_discreteUnitInterval
    ((hasTrivialSheafShape_iff_of_isFullyFaithful hff).2 hasTrivialSheafShape_unitInterval)

/-- `discreteToUnitInterval` is not proper (the preimage of the compact space `I` is infinite and
discrete, hence not compact). -/
theorem not_isProperMap_discreteToUnitInterval : ¬ IsProperMap discreteToUnitInterval := by
  intro hp
  have hcomp : IsCompact (Set.univ : Set DiscreteUnitInterval) := by
    simpa [discreteToUnitInterval] using hp.isCompact_preimage (isCompact_univ : IsCompact (Set.univ : Set I))
  have hfin : (Set.univ : Set DiscreteUnitInterval).Finite := hcomp.finite_of_discrete
  have hInf : Set.Infinite (Set.univ : Set I) := by
    have : Infinite I := by
      refine Infinite.of_injective (fun n : ℕ ↦ (⟨1 / ((n : ℝ) + 1), by positivity,
        div_le_one_of_le₀ (by linarith) (by positivity)⟩ : I)) fun m n h ↦ ?_
      have h1 : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := congrArg Subtype.val h
      have hm : (m : ℝ) + 1 ≠ 0 := by positivity
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (m : ℝ) + 1 = (n : ℝ) + 1 := by
        field_simp at h1
        exact h1.symm
      exact Nat.cast_injective (add_right_cancel h2)
    exact Set.infinite_univ
  exact hInf hfin

/-- `discreteToUnitInterval` is not topos-theoretic cell-like. -/
theorem not_isToposCellLikeMap_discreteToUnitInterval :
    ¬ IsToposCellLikeMap discreteToUnitInterval :=
  fun h ↦ not_hasFullyFaithfulInverseImage_discreteToUnitInterval h.2

/-- **Strict separation (compact spaces, every universe `u`).** There exist compact topological
spaces `X, Y` and a continuous map `p : C(X, Y)` whose every point fiber has trivial sheaf shape,
yet `p^* : Shv(Y) ⟶ Shv(X)` is not fully faithful (and `p` is not topos-theoretic cell-like). -/
theorem exists_compact_hasFiberwiseTrivialShape_not_isToposCellLikeMap :
    ∃ (X Y : Type u) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      CompactSpace X ∧ CompactSpace Y ∧
        ∃ p : C(X, Y),
          HasFiberwiseTrivialShape p ∧
            ¬ HasFullyFaithfulInverseImage (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) ∧
            ¬ IsToposCellLikeMap p :=
  ⟨ULift.{u} Bool, IndiscreteBool.{u}, inferInstance, inferInstance, inferInstance, inferInstance,
    discreteToIndiscreteBool.{u},
    hasFiberwiseTrivialShape_discreteToIndiscreteBool.{u},
    not_hasFullyFaithfulInverseImage_discreteToIndiscreteBool.{u},
    not_isToposCellLikeMap_discreteToIndiscreteBool.{u}⟩

/-- **Strict separation (Hausdorff, locally compact, paracompact spaces with compact metric
target).** There exist Hausdorff locally compact paracompact spaces `X, Y` (with `Y` compact
metric) and a continuous map `p : C(X, Y)` whose every point fiber has trivial sheaf shape, yet
`p^* : Shv(Y) ⟶ Shv(X)` is not fully faithful (and `p` is neither proper nor topos-theoretic
cell-like). -/
theorem exists_hausdorff_hasFiberwiseTrivialShape_not_isToposCellLikeMap :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      T2Space X ∧ LocallyCompactSpace X ∧ ParacompactSpace X ∧
        T2Space Y ∧ CompactSpace Y ∧
        ∃ p : C(X, Y),
          HasFiberwiseTrivialShape p ∧
            ¬ HasFullyFaithfulInverseImage (sheafGeometricMorphism (uliftContinuousMap.{0, 1} p)) ∧
            ¬ IsToposCellLikeMap p :=
  ⟨DiscreteUnitInterval, I, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    discreteToUnitInterval,
    hasFiberwiseTrivialShape_discreteToUnitInterval,
    not_hasFullyFaithfulInverseImage_discreteToUnitInterval,
    not_isToposCellLikeMap_discreteToUnitInterval⟩

end SeparationWitnesses

end

end HigherToposTheory.CellLikeFiberVsToposComparison

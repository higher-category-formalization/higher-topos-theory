module

public import HigherToposTheory.Chapter7.CellLikeSheafMaps
public import HigherToposTheory.Chapter7.CohomologicalDimension

import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.SphereExtensionHomotopyDimension
import all HigherToposTheory.Chapter6.HypercompletionWhitehead
import all HigherToposTheory.Chapter6.InfinityConnectiveLifting
import all HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Dimension and geometric morphisms with fully faithful inverse image

Let `f : X → Y` be a geometric morphism of `∞`-topoi such that the inverse image `f^* : Y ⟶ X` is
fully faithful. Then several bounds for `X` also hold for `Y`.

* `GeometricMorphism.hasHomotopyDimensionLE_of_isFullyFaithful`: if `X` has homotopy dimension
  `≤ n`, then so does `Y`. This is [HTT Proposition
  7.3.6.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=801) (April 9, 2017, printed p. 783).
* `GeometricMorphism.hasCohomologicalDimensionLE_of_isFullyFaithful`: the same for the cohomological
  dimension.
* `GeometricMorphism.hypercompletion_eq_top_of_isFullyFaithful`: if `X` is hypercomplete, then so is
  `Y`.
* `GeometricMorphism.isFullyFaithful_inverseImage_comp`: the condition on `f^*` is stable under
  composition.

The source states the proposition for cell-like morphisms. By [HTT Definition
7.3.6.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=798) these are the proper geometric
morphisms such that `f^*` is fully faithful. (The printed definition calls `f^*` the right adjoint.
It is the left adjoint of `f_*`, as in the printed proof of the proposition.) The proof does not use
that `f` is proper, and we do not assume it.

## Preservation properties

The proofs use that `f^*` preserves connectivity and Eilenberg-MacLane objects:

* `IsQuasicategoryLeftAdjoint.isNConnective_map`: a left exact left adjoint preserves `n`-connective
  morphisms, for `-1 ≤ n ≤ ∞`. This is [HTT Proposition
  6.5.1.16(4)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=681).
* `GeometricMorphism.isEilenbergMacLaneObject_inverseImage` and
  `GeometricMorphism.isAbelianEilenbergMacLaneObject_inverseImage`.

## Topological spaces

Let `p : X ⟶ Y` be a proper map of Hausdorff spaces with fibres of trivial shape, where `Y` is
locally compact, paracompact and of finite covering dimension. Then `p^* : Shv(Y) ⟶ Shv(X)` is fully
faithful (`Chapter7/CellLikeSheafMaps.lean`). So the homotopy dimension of `Shv(Y)` is at most that
of `Shv(X)` (`hasHomotopyDimensionLE_sheavesOfSpace_of_hasTrivialSheafShape_fibres`). If `X` is
paracompact, then the covering dimension of `Y` is at most that of `X`
(`coveringDim_le_of_hasTrivialSheafShape_fibres`). In other words, such a map does not raise the
dimension, once the dimension of `Y` is known to be finite.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Preservation by left exact functors -/

section LeftExact

variable {C D : SSet.{u}} {L : C ⟶ D}

/-- **HTT Proposition 6.5.1.16(4).** A left exact functor with a right adjoint preserves
`n`-connective morphisms, for every `n` with `-1 ≤ n ≤ ∞`. -/
theorem IsQuasicategoryLeftAdjoint.isNConnective_map (hC : ConnectivityAmbient C)
    (hD : ConnectivityAmbient D) {R : D ⟶ C} (hLR : IsQuasicategoryLeftAdjoint L R)
    (hL : IsLeftExact L) {n : WithBot (WithTop ℕ)} {x y : C _⦋0⦌} {f : Edge x y}
    (hf : IsNConnective n f) : IsNConnective n (f.map L) := by
  induction n using WithBot.recBotCoe with
  | bot => exact isNConnective_bot _
  | coe n =>
    induction n using WithTop.recTopCoe with
    | top => exact isNConnective_top_map hC hD hLR hL hf
    | coe m =>
      induction m generalizing x y with
      | zero =>
        exact (isNConnective_zero_iff _).2
          (hLR.isEffectiveEpimorphism_map hL ((isNConnective_zero_iff _).1 hf))
      | succ m ih =>
        obtain ⟨q, κ, h, hlim⟩ := exists_diagonal hC f
        obtain ⟨h₁, h₂⟩ := (hC.isNConnective_succ_iff h hlim m).1 hf
        exact (isNConnective_map_diagonal hD hC.quasicategory hL h hlim m).2
          ⟨hLR.isEffectiveEpimorphism_map hL h₁, ih h₂⟩

private theorem IsLeftExact.isPullbackSquare_comp (hL : IsLeftExact L)
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s) : IsPullbackSquare (s ≫ L) := by
  have h := hL.isLimitDiagram_postcomp
    (inferInstanceAs (horn 2 (2 : Fin 3) : SSet.{u}).Finite) hs
  rwa [Category.assoc] at h

/-- The image of an object of `Fun(Δ¹, C)` under a functor `L`. -/
private abbrev arrowImage (L : C ⟶ D) (p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    ((ihom (Δ[1] : SSet.{u})).obj D) _⦋0⦌ :=
  ((ihom (Δ[1] : SSet.{u})).map L).app (op ⦋0⦌) p

private theorem arrowEndpoint_arrowImage (p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) (i : Fin 2) :
    (arrowEndpoint D i).app (op ⦋0⦌) (arrowImage L p) =
      L.app (op ⦋0⦌) ((arrowEndpoint C i).app (op ⦋0⦌) p) :=
  congrArg (fun g ↦ g.app (op ⦋0⦌) p)
    (LeanFormalizations.Quasicategories.arrowEndpoint_postcomp i L)

private theorem isLoopObject_arrowImage (hL : IsLeftExact L)
    {p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {x : C _⦋0⦌} (h : IsLoopObject p x) :
    IsLoopObject (arrowImage L p) (L.app (op ⦋0⦌) x) := by
  obtain ⟨q, q', s, hs, hsq⟩ := isLoopObject_iff.1 h
  have h₀ := arrowEndpoint_arrowImage (L := L) p 0
  have key {e : C _⦋1⦌} {i : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
      (hi : SSet.yonedaEquiv.symm e = i ≫ s) :
      SSet.yonedaEquiv.symm (L.app (op ⦋1⦌) e) = i ≫ s ≫ L := by
    rw [← SSet.yonedaEquiv_symm_comp, hi, Category.assoc]
  exact isLoopObject_iff.2 ⟨
    Edge.mk (q.map L).edge (q.map L).src_eq ((q.map L).tgt_eq.trans h₀.symm),
    Edge.mk (q'.map L).edge (q'.map L).src_eq ((q'.map L).tgt_eq.trans h₀.symm), s ≫ L,
    hL.isPullbackSquare_comp hs, key hsq.left, key hsq.top, key hsq.bottom, key hsq.right⟩

end LeftExact

/-! ### Inverse images -/

namespace GeometricMorphism

variable {X Y Z : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} X Y)

/-- Inverse images preserve `n`-connective objects. -/
theorem isNConnectiveObject_inverseImage {n : WithBot (WithTop ℕ)} {y : Y _⦋0⦌}
    (hy : IsNConnectiveObject n y) :
    IsNConnectiveObject n (f.inverseImage.app (op ⦋0⦌) y) := by
  obtain ⟨t, g, ht, hg⟩ := isNConnectiveObject_iff_exists.1 hy
  exact isNConnectiveObject_iff_exists.2 ⟨_, g.map f.inverseImage, f.leftExact.isFinal_image ht,
    f.adjunction.isNConnective_map f.targetTopos.connectivityAmbient
      f.sourceTopos.connectivityAmbient f.leftExact hg⟩

/-- Inverse images preserve Eilenberg-MacLane objects of degree `k`. -/
theorem isEilenbergMacLaneObject_inverseImage {k : ℕ}
    {p : ((ihom (Δ[1] : SSet.{u + 1})).obj Y) _⦋0⦌} (hp : IsEilenbergMacLaneObject k p) :
    IsEilenbergMacLaneObject k
      (((ihom (Δ[1] : SSet.{u + 1})).map f.inverseImage).app (op ⦋0⦌) p) := by
  have hX := f.sourceTopos.connectivityAmbient
  have hY := f.targetTopos.connectivityAmbient
  have := hX.quasicategory
  have := hY.quasicategory
  rw [isEilenbergMacLaneObject_iff] at hp ⊢
  rw [arrowEndpoint_arrowImage, arrowEndpoint_arrowImage]
  refine ⟨f.leftExact.isFinal_image hp.1, f.leftExact.isTruncatedObject_map (fun K hK d ↦ ?_) _
    hp.2.1, f.isNConnectiveObject_inverseImage hp.2.2⟩
  obtain ⟨q, rfl, hlim⟩ := hY.exists_isLimitDiagram K d
  exact ⟨_, hlim⟩

/-- Inverse images preserve Eilenberg-MacLane objects with abelian coefficients. -/
theorem isAbelianEilenbergMacLaneObject_inverseImage {k : ℕ}
    {p : ((ihom (Δ[1] : SSet.{u + 1})).obj Y) _⦋0⦌} (hp : IsAbelianEilenbergMacLaneObject k p) :
    IsAbelianEilenbergMacLaneObject k
      (((ihom (Δ[1] : SSet.{u + 1})).map f.inverseImage).app (op ⦋0⦌) p) := by
  have hloop {q : ((ihom (Δ[1] : SSet.{u + 1})).obj Y) _⦋0⦌} {q' : _}
      (h : IsLoopObject q ((arrowEndpoint Y 1).app (op ⦋0⦌) q')) :
      IsLoopObject (arrowImage f.inverseImage q)
        ((arrowEndpoint X 1).app (op ⦋0⦌) (arrowImage f.inverseImage q')) := by
    rw [arrowEndpoint_arrowImage]
    exact isLoopObject_arrowImage f.leftExact h
  match k with
  | 0 =>
    obtain ⟨h, p₁, p₂, h₁, h₂, l₁, l₂⟩ := isAbelianEilenbergMacLaneObject_zero_iff.1 hp
    exact isAbelianEilenbergMacLaneObject_zero_iff.2 ⟨f.isEilenbergMacLaneObject_inverseImage h,
      _, _, f.isEilenbergMacLaneObject_inverseImage h₁, f.isEilenbergMacLaneObject_inverseImage h₂,
      hloop l₁, hloop l₂⟩
  | 1 =>
    obtain ⟨h, p₂, h₂, l₂⟩ := isAbelianEilenbergMacLaneObject_one_iff.1 hp
    exact isAbelianEilenbergMacLaneObject_one_iff.2 ⟨f.isEilenbergMacLaneObject_inverseImage h,
      _, f.isEilenbergMacLaneObject_inverseImage h₂, hloop l₂⟩
  | k + 2 =>
    exact (isAbelianEilenbergMacLaneObject_iff_of_two_le (by omega)).2
      (f.isEilenbergMacLaneObject_inverseImage hp.isEilenbergMacLaneObject)

/-! ### Fully faithful inverse images -/

section FullyFaithful

variable {f}

/-- **HTT Proposition 7.3.6.9.** Let `f : X → Y` be a geometric morphism with `f^*` fully faithful.
If `X` has homotopy dimension `≤ n`, then `Y` has homotopy dimension `≤ n`. The source assumes that
`f` is cell-like, that is, moreover proper. The dimension is tested at given final objects, and all
bounds `n ≥ -1` are allowed. -/
theorem hasHomotopyDimensionLE_of_isFullyFaithful
    (hf : SimplicialMap.IsFullyFaithful f.inverseImage) {t : X _⦋0⦌} (ht : IsFinal X t)
    {t' : Y _⦋0⦌} (ht' : IsFinal Y t') {n : WithBot ℕ}
    (hn : HigherToposTheory.HasHomotopyDimensionLE X t n) :
    HigherToposTheory.HasHomotopyDimensionLE Y t' n := by
  have hX := f.sourceTopos.connectivityAmbient
  have hY := f.targetTopos.connectivityAmbient
  have := hX.quasicategory
  have := hY.quasicategory
  intro y g hg
  obtain ⟨ff⟩ := hf.ordinary
  obtain ⟨e, he, he'⟩ := ht.exists_hom (f.inverseImage.app (op ⦋0⦌) y)
  obtain ⟨e₁, he₁, he₁'⟩ := ht.exists_hom (f.inverseImage.app (op ⦋0⦌) t')
  let s₁ : Edge (f.inverseImage.app (op ⦋0⦌) t') t := Edge.mk e₁ he₁ he₁'
  obtain ⟨s⟩ := hn _ (Edge.mk e he he') ((isNConnectiveObject_iff ht _).1
    (f.isNConnectiveObject_inverseImage ((isNConnectiveObject_iff ht' g).2 hg)))
  -- The composite `f^* t' ⟶ t ⟶ f^* y` comes from a morphism `t' ⟶ y`.
  obtain ⟨s', -⟩ := exists_edge_of_homotopyCategory_hom
    (ff.preimage (X := HomotopyCategory.mk t') (Y := HomotopyCategory.mk y)
      (homMk s₁ ≫ homMk s))
  exact ⟨s'⟩

/-- Let `f : X → Y` be a geometric morphism with `f^*` fully faithful. If `X` has cohomological
dimension `≤ n`, then `Y` has cohomological dimension `≤ n`. -/
theorem hasCohomologicalDimensionLE_of_isFullyFaithful
    (hf : SimplicialMap.IsFullyFaithful f.inverseImage) {t : X _⦋0⦌} (ht : IsFinal X t)
    {t' : Y _⦋0⦌} (ht' : IsFinal Y t') {n : WithBot ℕ} (hn : HasCohomologicalDimensionLE X t n) :
    HasCohomologicalDimensionLE Y t' n := by
  have := f.sourceTopos.connectivityAmbient.quasicategory
  have := f.targetTopos.connectivityAmbient.quasicategory
  refine hasCohomologicalDimensionLE_iff.2 fun k hk p hp ↦ ?_
  obtain ⟨ff⟩ := hf.ordinary
  have h := hasCohomologicalDimensionLE_iff.1
    ((hasCohomologicalDimensionLE_iff_of_isFinal ht (f.leftExact.isFinal_image ht')).1 hn) k hk _
      (f.isAbelianEilenbergMacLaneObject_inverseImage hp)
  rw [arrowEndpoint_arrowImage] at h
  exact ⟨fun a b ↦ ff.map_injective (h.elim _ _)⟩

/-- Let `f : X → Y` be a geometric morphism with `f^*` fully faithful. If `X` is hypercomplete, then
`Y` is hypercomplete. It suffices that `f^*` detects equivalences. -/
theorem hypercompletion_eq_top_of_isFullyFaithful
    (hf : SimplicialMap.IsFullyFaithful f.inverseImage) (hX : hypercompletion X = ⊤) :
    hypercompletion Y = ⊤ := by
  have := f.sourceTopos.connectivityAmbient.quasicategory
  have := f.targetTopos.connectivityAmbient.quasicategory
  obtain ⟨ff⟩ := hf.ordinary
  refine hypercompletion_eq_top_iff.2 fun g hg ↦ ?_
  let e := Edge.mk' (SSet.yonedaEquiv g)
  have hg : IsNConnective ⊤ e := hg
  have he : (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (e.map f.inverseImage).edge))).edge =
      (e.map f.inverseImage).edge := Equiv.apply_symm_apply _ _
  have h : IsIso (homMk (e.map f.inverseImage)) :=
    isIso_homMk_of_edge_eq _ _ he (hypercompletion_eq_top_iff.1 hX
      (SSet.yonedaEquiv.symm (e.map f.inverseImage).edge) ((isNConnective_iff_of_edge_eq he _).2
        (f.adjunction.isNConnective_map f.targetTopos.connectivityAmbient
          f.sourceTopos.connectivityAmbient f.leftExact hg)))
  have : IsIso ((mapHomotopyCategory f.inverseImage).map (homMk e)) := h
  exact ff.isIso_of_isIso_map (homMk e)

/-- Geometric morphisms with fully faithful inverse image are stable under composition. -/
theorem isFullyFaithful_inverseImage_comp {g : GeometricMorphism.{u, u + 1} Y Z}
    (hf : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hg : SimplicialMap.IsFullyFaithful g.inverseImage) :
    SimplicialMap.IsFullyFaithful (f.comp g).inverseImage :=
  hg.comp hf

end FullyFaithful

end GeometricMorphism

/-! ### Maps of topological spaces with fibres of trivial shape -/

section Spaces

open TopologicalSpace

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {p : C(X, Y)}

/-- Let `p : X ⟶ Y` be a continuous map with `p^* : Shv(Y) ⟶ Shv(X)` fully faithful. If `Shv(X)` has
homotopy dimension `≤ n`, then so does `Shv(Y)`. -/
theorem hasHomotopyDimensionLE_sheavesOfSpace_of_isFullyFaithful_sheafPullback
    (h : SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p)))
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {t' : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht' : IsFinal _ t')
    {n : WithBot ℕ} (hn : HasHomotopyDimensionLE
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t n) :
    HasHomotopyDimensionLE (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) t' n :=
  GeometricMorphism.hasHomotopyDimensionLE_of_isFullyFaithful
    (f := sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) h ht ht' hn

/-- **HTT Proposition 7.3.6.9 for the maps of HTT Corollary 7.3.6.5.** Let `p : X ⟶ Y` be a proper
map of Hausdorff spaces, with `Y` locally compact, paracompact and of finite covering dimension, and
suppose that every fibre of `p` has trivial shape. If `Shv(X)` has homotopy dimension `≤ n`, then so
does `Shv(Y)`. The given bound `m` for the dimension of `Y` does not occur in the conclusion. -/
theorem hasHomotopyDimensionLE_sheavesOfSpace_of_hasTrivialSheafShape_fibres [T2Space X] [T2Space Y]
    [LocallyCompactSpace Y] [ParacompactSpace Y] {m : ℕ} (hY : HasCoveringDimLE Y m)
    (hp : IsProperMap p) (h : ∀ y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y})))
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {t' : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht' : IsFinal _ t')
    {n : WithBot ℕ} (hn : HasHomotopyDimensionLE
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t n) :
    HasHomotopyDimensionLE (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) t' n :=
  hasHomotopyDimensionLE_sheavesOfSpace_of_isFullyFaithful_sheafPullback
    ((isFullyFaithful_sheafPullback_iff_forall_hasTrivialSheafShape hY hp).2 h) ht ht' hn

/-- Let `p : X ⟶ Y` be a continuous map of paracompact Hausdorff spaces with
`p^* : Shv(Y) ⟶ Shv(X)` fully faithful. If `X` has covering dimension `≤ n`, then so does `Y`. -/
theorem HasCoveringDimLE.of_isFullyFaithful_sheafPullback [T2Space X] [ParacompactSpace X]
    [T2Space Y] [ParacompactSpace Y] {n : ℕ} (hX : HasCoveringDimLE X n)
    (h : SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p))) :
    HasCoveringDimLE Y n := by
  obtain ⟨t, ht, hn⟩ := (exists_hasHomotopyDimensionLE_sheavesOfSpace_iff n).2 hX
  obtain ⟨t', ht'⟩ := exists_isFinal_sheavesOfSpace (C := spaces.{u}) (X := ULift.{u + 1} Y)
    ⟨_, isFinal_onePointSpace⟩
  exact (exists_hasHomotopyDimensionLE_sheavesOfSpace_iff n).1
    ⟨t', ht', hasHomotopyDimensionLE_sheavesOfSpace_of_isFullyFaithful_sheafPullback h ht ht' hn⟩

/-- **Maps with fibres of trivial shape do not raise the dimension.** Let `p : X ⟶ Y` be a proper
map of paracompact Hausdorff spaces, with `Y` locally compact and of finite covering dimension. If
every fibre of `p` has trivial shape, then the covering dimension of `Y` is at most that of `X`. -/
theorem coveringDim_le_of_hasTrivialSheafShape_fibres [T2Space X] [ParacompactSpace X] [T2Space Y]
    [LocallyCompactSpace Y] [ParacompactSpace Y] {m : ℕ} (hY : HasCoveringDimLE Y m)
    (hp : IsProperMap p) (h : ∀ y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y}))) :
    coveringDim Y ≤ coveringDim X := by
  have hff := (isFullyFaithful_sheafPullback_iff_forall_hasTrivialSheafShape hY hp).2 h
  generalize hd : coveringDim X = d
  induction d using WithBot.recBotCoe with
  | bot =>
    have := (coveringDim_eq_bot_iff X).1 hd
    have := (surjective_of_isFullyFaithful_sheafPullback hp hff).isEmpty
    exact ((coveringDim_eq_bot_iff Y).2 this).le
  | coe d =>
    induction d using ENat.recTopCoe with
    | top => exact le_top (a := coveringDim Y)
    | coe n => exact (coveringDim_le_nat_iff Y n).2 <|
        ((coveringDim_le_nat_iff X n).1 hd.le).of_isFullyFaithful_sheafPullback hff

end Spaces

end

end HigherToposTheory

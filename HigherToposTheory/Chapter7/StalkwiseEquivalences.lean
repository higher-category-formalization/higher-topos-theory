module

public import HigherToposTheory.Chapter7.InfinityToposPoints
public import HigherToposTheory.Chapter7.SheafStalks
public import HigherToposTheory.Chapter7.SheafTopos
public import HigherToposTheory.Chapter7.SkyscraperSheaves

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter7.ImageFactorization
import HigherToposTheory.Chapter7.LocalSurjectivityOnSections
import HigherToposTheory.Chapter7.StalkFunctors
import all HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import all HigherToposTheory.Chapter7.SkyscraperSheaves

/-!
# Stalkwise equivalences of sheaves of spaces are the `∞`-connective morphisms

Let `X` be a topological space, without any further condition. We show that a morphism of sheaves of
spaces on `X` is `∞`-connective if and only if it induces equivalences on the stalks at all points
of `X`.

* `pointOfSpace x` is the geometric morphism `x_* : 𝒮 ⟶ Shv(X)` of a point `x` of `X`. Its inverse
  image is the stalk (`exists_isStalkTransformation_pointOfSpace`, `isIso_map_pointOfSpace_iff`),
  and its direct image is the skyscraper sheaf functor (`pointOfSpace_pushforward`).
* `isNConnective_top_iff_forall_isIso_map` is the main result, and
  `isNConnective_top_iff_forall_isStalkEquivalence` is the version with stalks written as colimits.

In general an `∞`-connective morphism need not be an equivalence. So stalkwise equivalences are not
equivalences in general, see [HTT Counterexample
6.5.4.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=704). If `Shv(X)` is locally of finite
homotopy dimension, then they are, see `Chapter7/EnoughPointsSheaves.lean`.

## Proof

This is the first part of the proof of [HTT Corollary
7.2.1.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=742): by passing to diagonals it is
enough to show that a stalkwise equivalence `f : F ⟶ G` is an effective epimorphism. The book
reduces this statement to sheaves of sets by HTT Proposition 7.2.1.14. We argue with the image of
`f`. It is a monomorphism `m : M ⟶ G` which is a stalkwise equivalence too. If `s` is a component of
`G(V)` and `x` a point of `V`, then `s` comes from `M` near `x`: otherwise two different morphisms
from `G` to the skyscraper sheaf of truth values at `x` would become equal on `M`, but by adjunction
morphisms to skyscraper sheaves only depend on the stalk. Since `m` is a monomorphism, the local
lifts of `s` glue, and so `m` is an equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
  {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}

/-! ### The point of `Shv(X)` given by a point of `X` -/

/-- **The geometric morphism `x_* : 𝒮 ⟶ Shv(X)`** of a point `x` of a small topological space `X`.
Its direct image is the skyscraper sheaf functor (`pointOfSpace_pushforward`), and its inverse image
is the stalk at `x` (`exists_isStalkTransformation_pointOfSpace`). -/
def pointOfSpace (x : X) :
    InfinityToposPoint (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) where
  sourceTopos := isInfinityTopos_spaces
  targetTopos := isInfinityTopos_sheavesOfSpace X
  pushforward := (exists_stalkFunctor x).choose_spec.choose
  inverseImage := (exists_stalkFunctor x).choose
  adjunction := (exists_stalkFunctor x).choose_spec.choose_spec.1
  leftExact := (exists_stalkFunctor x).choose_spec.choose_spec.2.1

/-- **The inverse image of `x_*` is the stalk at `x`.** For a morphism `f : F ⟶ G` of sheaves, the
edge `x^*(f)` of `𝒮` is the map of the colimits of `F(V)` and `G(V)` over the open neighbourhoods
`V` of `x` which is induced by `f`. -/
theorem exists_isStalkTransformation_pointOfSpace (f : Edge F G) (x : X) :
    ∃ Q, IsStalkTransformation f x Q ∧ transformationEdge Q (simplicialRightConeVertex _) =
      SSet.yonedaEquiv.symm (f.map (pointOfSpace x).inverseImage).edge :=
  (exists_stalkFunctor x).choose_spec.choose_spec.2.2.1 f

/-- **The direct image of `x_*` is the skyscraper sheaf functor.** The sheaf `x_*(A)` is the
composite of `V ↦ (x ∈ V)` with a presheaf on the ordered set of propositions, which has the value
`A` at `True` and a contractible value at `False`. -/
theorem pointOfSpace_pushforward (x : X) (A : spaces.{u} _⦋0⦌) :
    ∃ P : nerve (ULift.{u + 1} Prop)ᵒᵖ ⟶ spaces.{u},
      sheafDiagram ((pointOfSpace x).pushforward.app (op ⦋0⦌) A) =
        nerveMap (memOrderHom x).monotone.functor.op ≫ P ∧
        P.app (op ⦋0⦌) (posetOpVertex ⊤) = A ∧
        ∀ p, p ≠ ⊤ → IsFinal spaces.{u} (P.app (op ⦋0⦌) (posetOpVertex p)) :=
  (exists_stalkFunctor x).choose_spec.choose_spec.2.2.2.1 A

/-- The skyscraper sheaf of a set `A` at `x` is equivalent to the direct image of a space, the
discrete space `A`. -/
theorem nonempty_iso_skyscraperSheaf_pushforward (x : X) (A : Type u) :
    ∃ a : spaces.{u} _⦋0⦌, Nonempty (HomotopyCategory.mk (skyscraperSheaf x A) ≅
      HomotopyCategory.mk ((pointOfSpace x).pushforward.app (op ⦋0⦌) a)) := by
  refine ⟨_, (exists_stalkFunctor x).choose_spec.choose_spec.2.2.2.2 (skyscraperSheaf x A)
    (discreteSpacesDiagram (propPower A)) ?_ fun p hp ↦ ?_⟩
  · exact sheafDiagram_sheafOfDiagram _ _
  · have : IsEmpty (PLift p.down) := ⟨fun h ↦ hp (ULift.down_injective (eq_true h.down))⟩
    have h : (discreteSpacesDiagram (propPower A)).app (op ⦋0⦌) (posetOpVertex p) =
        spaces.ofKan (discreteKan (PLift p.down → A)) := discreteSpacesDiagram_vertex _ _
    exact h ▸ isFinal_ofKan_discreteKan _

private theorem small_openNhds (x : X) :
    FunctorToTypes.Small.{u} (nerve {V : Opens X // x ∈ V}ᵒᵖ) := by
  have : Small.{u} (Opens X) :=
    small_of_injective (β := Set X) (f := fun U ↦ (U : Set X)) SetLike.coe_injective
  exact small_nerve_op

/-- **The inverse image of `x_*` inverts `f` exactly when `f` is an equivalence on stalks at
`x`**, that is, when the induced map of the colimits over the neighbourhoods of `x` is an
equivalence, for one or equivalently for every choice of these colimits. -/
theorem isIso_map_pointOfSpace_iff (f : Edge F G) (x : X) :
    IsIso (homMk (f.map (pointOfSpace x).inverseImage)) ↔ IsStalkEquivalence f x := by
  have := small_openNhds x
  obtain ⟨Q, hQ, h⟩ := exists_isStalkTransformation_pointOfSpace f x
  have key : IsIso (homMk (f.map (pointOfSpace x).inverseImage)) ↔
      IsEquivalenceEdge (transformationEdge Q (simplicialRightConeVertex _)) := by
    rw [h]
    exact ⟨isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm,
      isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _)⟩
  exact key.trans ⟨fun h Q' hQ' ↦ (isEquivalenceEdge_transformationEdge_iff_of_isColimitDiagram
    (hQ.base.trans hQ'.base.symm ▸ AreHomotopic.refl _) hQ.2 hQ.3 hQ'.2 hQ'.3).1 h, fun h ↦ h Q hQ⟩

/-! ### Local lifts of sections -/

/-- Let `f` be an equivalence on stalks at `x`. Then every component of `G(V)`, for a neighbourhood
`V` of `x`, comes from `F` on a smaller neighbourhood of `x`. -/
theorem exists_restriction_mem_range_of_isIso_map {f : Edge F G} {x : X}
    (hf : IsIso (homMk (f.map (pointOfSpace x).inverseImage))) {V : Opens X} (hx : x ∈ V)
    (c : π₀ (sheafSections G V)) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
      mapπ₀ (sheafSectionsRestriction G hWV) c ∈ Set.range (mapπ₀ (sheafSectionsMap f W)) := by
  refine exists_restriction_mem_range_of_injective_comp f (fun φ ψ h ↦ ?_) hx c
  obtain ⟨a, ⟨i⟩⟩ := nonempty_iso_skyscraperSheaf_pushforward x (ULift.{u} Prop)
  obtain ⟨adj⟩ := (pointOfSpace x).adjunction.nonempty_adjunction
  have hS : IsIso ((mapHomotopyCategory (pointOfSpace x).inverseImage).map (homMk f)) := hf
  have key (χ : HomotopyCategory.mk G ⟶ HomotopyCategory.mk (skyscraperSheaf x (ULift.{u} Prop))) :
      (adj.homEquiv (HomotopyCategory.mk F) (HomotopyCategory.mk a)).symm (homMk f ≫ χ ≫ i.hom) =
        (mapHomotopyCategory (pointOfSpace x).inverseImage).map (homMk f) ≫
          (adj.homEquiv (HomotopyCategory.mk G) (HomotopyCategory.mk a)).symm (χ ≫ i.hom) :=
    adj.homEquiv_naturality_left_symm _ _
  have h' : homMk f ≫ φ ≫ i.hom = homMk f ≫ ψ ≫ i.hom := by
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ i.hom) h
  have h₂ := (key φ).symm.trans ((congrArg _ h').trans (key ψ))
  exact (cancel_mono i.hom).1 ((adj.homEquiv _ _).symm.injective ((cancel_epi _).1 h₂))

/-- A monomorphism of sheaves which is an equivalence on all stalks is an equivalence. -/
private theorem isIso_of_isTruncatedMorphism {f : Edge F G} (hf : IsTruncatedMorphism (-1) f)
    (h : ∀ x : X, IsIso (homMk (f.map (pointOfSpace x).inverseImage))) : IsIso (homMk f) :=
  isIso_homMk_of_surjective_mapπ₀ hf fun _ c ↦ hf.mem_range_mapπ₀_of_local c fun x hx ↦
    exists_restriction_mem_range_of_isIso_map (h x) hx c

/-- **Stalkwise equivalences are effective epimorphisms.** Let `m` be the inclusion of the image of
`f`. On stalks `m` is a monomorphism through which an equivalence factors, so it is an equivalence.
Hence `m` is an equivalence. -/
theorem isEffectiveEpimorphism_of_forall_isIso_map {f : Edge F G}
    (h : ∀ x : X, IsIso (homMk (f.map (pointOfSpace x).inverseImage))) :
    IsEffectiveEpimorphism f := by
  obtain ⟨M, e, m, he, hm, hem⟩ := (isInfinityTopos_sheavesOfSpace X).exists_image f
  have hm' : IsIso (homMk m) := isIso_of_isTruncatedMorphism hm fun x ↦ by
    let S := (pointOfSpace x).inverseImage
    have hS : IsTruncatedMorphism (-1) (m.map S) :=
      (pointOfSpace x).leftExact.isTruncatedMorphism_map finiteLimits_sheavesOfSpace (-1) m hm
    have hem' : homMk (e.map S) ≫ homMk (m.map S) = homMk (f.map S) :=
      ((mapHomotopyCategory S).map_comp (homMk e) (homMk m)).symm.trans
        (congrArg (mapHomotopyCategory S).map hem)
    have := h x
    refine ⟨inv (homMk (f.map S)) ≫ homMk (e.map S), hS.homMk_cancel ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, hem', IsIso.inv_hom_id, Category.comp_id,
        Category.id_comp]
    · rw [Category.assoc, hem', IsIso.inv_hom_id]
  exact (isEffectiveEpimorphism_iff_of_areHomotopic (areHomotopic_of_commSq (Iso.refl _)
    (asIso (homMk m)) (hem.trans (Category.id_comp _).symm))).1 he

/-! ### Stalkwise equivalences and `∞`-connective morphisms -/

/-- **Equivalences on stalks are the `∞`-connective morphisms.** Let `X` be a topological space and
let `f` be a morphism of sheaves of spaces on `X`. Then `f` is `∞`-connective if and only if
`x^*(f)` is an equivalence for every point `x` of `X`. No condition on `X` is needed. -/
theorem isNConnective_top_iff_forall_isIso_map {f : Edge F G} :
    IsNConnective ⊤ f ↔ ∀ x : X, IsIso (homMk (f.map (pointOfSpace x).inverseImage)) := by
  refine ⟨fun hf x ↦ hf.isIso_map_inverseImage _, fun h ↦ ?_⟩
  have hS := isInfinityTopos_spaces.{u}.connectivityAmbient
  exact isNConnective_top_of_forall_map (isInfinityTopos_sheavesOfSpace X).connectivityAmbient
    (Y := fun _ : X ↦ spaces.{u}) (fun _ ↦ hS) (fun x ↦ (pointOfSpace x).leftExact)
    (fun _ _ _ hg ↦ isEffectiveEpimorphism_of_forall_isIso_map fun x ↦ (hg x).isIso_homMk_spaces)
    fun x ↦ isNConnective_top_of_isIso (h x)

/-- The same statement with stalks written as colimits over the open neighbourhoods. -/
theorem isNConnective_top_iff_forall_isStalkEquivalence {f : Edge F G} :
    IsNConnective ⊤ f ↔ ∀ x : X, IsStalkEquivalence f x :=
  isNConnective_top_iff_forall_isIso_map.trans
    (forall_congr' fun x ↦ isIso_map_pointOfSpace_iff f x)

end

end HigherToposTheory

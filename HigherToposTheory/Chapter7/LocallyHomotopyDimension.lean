module

public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter7.HomotopyDimension

import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import all HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import HigherToposTheory.Chapter7.YonedaPathComponents
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# ∞-topoi locally of homotopy dimension at most `n`

[HTT 7.2.1.8 and 7.2.1.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=738)
(April 9, 2017, PDF p. 738, printed p. 720). An ∞-topos is locally of homotopy dimension at most
`n` if it is generated under colimits by objects `U` whose slices have homotopy dimension at most
`n`. For a small ∞-category `C`, the ∞-topos `P(C)` is locally of homotopy dimension at most `0`.

## Proof of the example

The Yoneda images `j(c)` generate `P(C)` under small colimits (HTT Corollary 5.1.5.8). It remains
to see that the slice over `j(c)` has homotopy dimension at most `0`. The source identifies this
slice with `P(C_{/c})` by Corollary 5.1.6.12 and applies Example 7.2.1.3. We argue directly.

1. *Representables are projective.* Let `p : E ⟶ B` be an effective epimorphism in `P(C)`. Then
   `E(c) ⟶ B(c)` is an effective epimorphism of spaces, so it is surjective on path components.
   By the Yoneda lemma on path components, which is natural in the presheaf, every morphism
   `j(c) ⟶ B` of the homotopy category factors through `p`. For `B = j(c)` and the identity,
   `p` has a section.
2. *Slices.* An effective epimorphism `z ⟶ id_x` onto the final object of the slice over `x` maps
   to an effective epimorphism onto `x` (HTT Proposition 6.5.1.19). If the latter has a section
   up to homotopy, then this section lifts to a morphism `id_x ⟶ z` in the slice.

## Main results

- `IsLocallyOfHomotopyDimensionLE`: HTT Definition 7.2.1.8.
- `hasHomotopyDimensionLE_iff_of_isFinal`: the choice of the final object does not matter.
- `exists_comp_eq_of_corepresentableBy`: lifting morphisms out of an object which corepresents the
  path components of a functor to spaces.
- `exists_comp_eq_of_isEffectiveEpimorphism_presheaves`: step 1.
- `hasHomotopyDimensionLE_slice_of_forall_section`: step 2, for `n`-connective morphisms.
- `hasHomotopyDimensionLE_zero_slice_of_forall_section`: step 2.
- `isLocallyOfHomotopyDimensionLE_zero_presheaves`: HTT Example 7.2.1.9.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory.SimplicialMap
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- **HTT Definition 7.2.1.8.** `C` is locally of homotopy dimension at most `n` if there is a
small family of objects `U i` which generates `C` under small colimits, such that each slice
`C_{/U i}` has homotopy dimension at most `n`.

*Generation* is meant as in HTT Definition 5.1.5.7: every full subcategory which contains all the
`U i` and is stable under small colimits is all of `C`. Small means small in the universe `u`,
while `C` lies in the universe `v`, so `v = u + 1` for an ∞-topos such as `P(S)` or `Shv(X)`. The
source speaks of a collection of objects and does not mention its size. For a presentable `C` a
large generating collection has a small generating subcollection: each object is obtained from a
small part of it, and a small set of objects generates `C`. This remark is not proved here.

No condition is imposed on the simplicial set `C`. HTT Definition 5.1.5.7 is stated for
∞-categories with all small colimits, which every ∞-topos has. If `C` lacks some small colimits,
then stability only concerns those which exist in `C`.

The homotopy dimension of the slice is tested at its final object `id : U i ⟶ U i`. Any other
final object gives the same condition, by `hasHomotopyDimensionLE_iff_of_isFinal`. As in
`HasHomotopyDimensionLE`, the bound `n` is `⊥`, which stands for `−1`, or a natural number. -/
@[expose] def IsLocallyOfHomotopyDimensionLE (C : SSet.{v}) (n : WithBot ℕ) : Prop :=
  ∃ (ι : Type u) (U : ι → C _⦋0⦌), GeneratesUnderSmallColimits.{u} (Set.range U) ∧
    ∀ i, HasHomotopyDimensionLE
      (simplicialOvercategory (SSet.const (U i) : (Δ[0] : SSet.{v}) ⟶ C))
      (overcategoryVertex (Edge.id (U i))) n

/-- The condition on the homotopy dimension does not depend on the choice of the final object. -/
theorem hasHomotopyDimensionLE_iff_of_isFinal {C : SSet.{u}} [C.Quasicategory] {t t' : C _⦋0⦌}
    (ht : IsFinal C t) (ht' : IsFinal C t') (n : WithBot ℕ) :
    HasHomotopyDimensionLE C t n ↔ HasHomotopyDimensionLE C t' n := by
  have key {t t' : C _⦋0⦌} (ht : IsFinal C t) (ht' : IsFinal C t')
      (h : HasHomotopyDimensionLE C t n) : HasHomotopyDimensionLE C t' n := by
    intro x f hf
    obtain ⟨g, h₁, h₀⟩ := ht.exists_hom x
    obtain ⟨k, h₁', h₀'⟩ := ht.exists_hom t'
    obtain ⟨s⟩ := h x (Edge.mk g h₁ h₀)
      ((isNConnective_iff_of_isFinal ht' ht (Iso.refl _) f (Edge.mk g h₁ h₀) _).1 hf)
    exact ⟨(Edge.mk k h₁' h₀').comp s⟩
  exact ⟨key ht ht', key ht' ht⟩

/-! ### Slices over projective objects -/

/-- **Slices of homotopy dimension at most `n`.** If every `n`-connective morphism onto `x` has a
section in the homotopy category, then the slice over `x` has homotopy dimension at most `n`. The
existence of geometric realizations is used to project `n`-connective morphisms from the slice. -/
theorem hasHomotopyDimensionLE_slice_of_forall_section {C : SSet.{u}} [C.Quasicategory]
    (hColim : ∀ p : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit p c) (x : C _⦋0⦌)
    (n : WithBot ℕ)
    (h : ∀ (y : C _⦋0⦌) (p : Edge y x), IsNConnective (n.map fun k : ℕ ↦ (k : WithTop ℕ)) p →
      ∃ s : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y, s ≫ homMk p = 𝟙 _) :
    HasHomotopyDimensionLE (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
      (overcategoryVertex (Edge.id x)) n := by
  let := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  intro z f hf
  have hp := (isNConnective_iff_map_sliceProjection _ hColim f _).1 hf
  have h' : ∀ {x' : C _⦋0⦌}, x' = x → ∀ (y : C _⦋0⦌) (p : Edge y x'),
      IsNConnective (n.map fun k : ℕ ↦ (k : WithTop ℕ)) p →
      ∃ s : HomotopyCategory.mk x' ⟶ HomotopyCategory.mk y, s ≫ homMk p = 𝟙 _ := by
    rintro _ rfl
    exact h
  obtain ⟨s, hs⟩ := h' (simplicialOvercategoryProjection_overcategoryVertex (Edge.id x)) _ _ hp
  -- The section is a morphism over `x`, since `f` is one.
  let F := overHomotopyFunctor x
  let k : F.obj (HomotopyCategory.mk (overcategoryVertex (Edge.id x))) ⟶
      F.obj (HomotopyCategory.mk z) := Over.homMk s (by
    have hw := Over.w (F.map (homMk f))
    rw [overHomotopyFunctor_map_homMk] at hw
    refine (congrArg (s ≫ ·) hw.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ _) hs).trans (Category.id_comp _))
  obtain ⟨l, -⟩ := F.map_surjective k
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom l
  exact ⟨e⟩

/-- **Slices of homotopy dimension at most `0`.** If every effective epimorphism onto `x` has a
section in the homotopy category, then the slice over `x` has homotopy dimension at most `0`. See
`hasHomotopyDimensionLE_slice_of_forall_section` for the general case. -/
theorem hasHomotopyDimensionLE_zero_slice_of_forall_section {C : SSet.{u}} [C.Quasicategory]
    (hColim : ∀ p : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit p c) (x : C _⦋0⦌)
    (h : ∀ (y : C _⦋0⦌) (p : Edge y x), IsEffectiveEpimorphism p →
      ∃ s : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y, s ≫ homMk p = 𝟙 _) :
    HasHomotopyDimensionLE (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
      (overcategoryVertex (Edge.id x)) 0 :=
  hasHomotopyDimensionLE_slice_of_forall_section hColim x 0 fun y p hp ↦
    h y p ((isNConnective_zero_iff p).1 hp)

/-- **Lifting along surjections on path components.** Let `y` be an object which corepresents the
path components of `q : D ⟶ spaces`. Then morphisms from `y` to `B` in the homotopy category lift
along every edge `E ⟶ B` which `q` sends to a map surjective on path components. -/
theorem exists_comp_eq_of_corepresentableBy {D : SSet.{u + 1}} (q : D ⟶ spaces.{u})
    {y : D _⦋0⦌} (Y : (mapHomotopyCategory q ⋙ spacesπ₀).CorepresentableBy (HomotopyCategory.mk y))
    {E B : D _⦋0⦌} (p : Edge E B)
    (hp : Function.Surjective (mapπ₀ (spacesHom (p.map q)).hom))
    (g : HomotopyCategory.mk y ⟶ HomotopyCategory.mk B) :
    ∃ s : HomotopyCategory.mk y ⟶ HomotopyCategory.mk E, s ≫ homMk p = g := by
  obtain ⟨c, hc⟩ := hp (Y.homEquiv g)
  refine ⟨Y.homEquiv.symm c, Y.homEquiv.injective ?_⟩
  refine (Y.homEquiv_comp _ _).trans ((congrArg _
    ((Y.homEquiv (Y := HomotopyCategory.mk E)).apply_symm_apply c)).trans ?_)
  exact (spacesπ₀_map_homMk (p.map q) c).trans hc

/-! ### Presheaves -/

/-- **Representable presheaves are projective.** Let `p : E ⟶ B` be an effective epimorphism of
presheaves on a small simplicial set `A`. Then every morphism from a Yoneda image `j(x)` to `B` in
the homotopy category factors through `p`. -/
theorem exists_comp_eq_of_isEffectiveEpimorphism_presheaves {A : SSet.{u}} (x : A _⦋0⦌)
    {E B : (printedPresheaves A) _⦋0⦌} {p : Edge E B} (hp : IsEffectiveEpimorphism p)
    (g : HomotopyCategory.mk (printedYonedaVertex x) ⟶ HomotopyCategory.mk B) :
    ∃ s : HomotopyCategory.mk (printedYonedaVertex x) ⟶ HomotopyCategory.mk E,
      s ≫ homMk p = g :=
  (nonempty_corepresentableBy_printedYonedaVertex x).elim fun Y ↦
    exists_comp_eq_of_corepresentableBy _ Y p
      ((isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀ _).1
        (IsEffectiveEpimorphism.map_evalAtVertex hp (printedYonedaEvaluationVertex x))) g

/-- Presheaves on a small simplicial set admit geometric realizations. -/
private theorem exists_isInfinityColimit_presheaves (A : SSet.{u})
    (p : (simplexCategoryNerve.{u + 1}).op ⟶ presheaves A) : ∃ c, IsInfinityColimit p c := by
  have : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op :=
    small_simplexCategoryNerve_op
  obtain ⟨q, hq, hcol⟩ := exists_colimitDiagram_functorSpaces p
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨q, hq⟩,
    (isInfinityColimit_iff_isColimitDiagram p _).2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact hcol

/-- The slice of `P(A)` over the Yoneda image `j(x)` has homotopy dimension at most `0`. -/
theorem hasHomotopyDimensionLE_zero_slice_printedYonedaVertex {A : SSet.{u}} (x : A _⦋0⦌) :
    HasHomotopyDimensionLE (simplicialOvercategory
      (SSet.const (printedYonedaVertex x) : (Δ[0] : SSet.{u + 1}) ⟶ presheaves A))
      (overcategoryVertex (Edge.id (printedYonedaVertex x))) 0 :=
  hasHomotopyDimensionLE_zero_slice_of_forall_section (exists_isInfinityColimit_presheaves A) _
    fun _ _ hp ↦ exists_comp_eq_of_isEffectiveEpimorphism_presheaves x hp (𝟙 _)

/-- **HTT Example 7.2.1.9.** For a small ∞-category `C`, the ∞-topos `P(C)` is locally of homotopy
dimension at most `0`, with the Yoneda images `j(c)` as generators. The proof does not use that `C`
is a quasicategory. -/
theorem isLocallyOfHomotopyDimensionLE_zero_presheaves (C : SSet.{u}) :
    IsLocallyOfHomotopyDimensionLE.{u} (presheaves C) 0 := by
  refine ⟨C _⦋0⦌, printedYonedaVertex, ?_, hasHomotopyDimensionLE_zero_slice_printedYonedaVertex⟩
  have h : Set.range (printedYonedaVertex (A := C)) =
      Set.range ((printedYonedaEmbedding C).app (op ⦋0⦌)) :=
    (ULift.down_surjective.range_comp _).symm
  exact h ▸ printedYonedaEmbedding_generatesUnderSmallColimits C

end HigherToposTheory

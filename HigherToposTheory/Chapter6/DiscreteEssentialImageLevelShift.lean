module

public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter1.EquivalenceCore
public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter2.KanTruncationCharacterization
public import HigherToposTheory.Chapter2.MinimalInnerFibrations
public import HigherToposTheory.Chapter2.NCategories
public import HigherToposTheory.Chapter2.NCategoryTruncation
public import HigherToposTheory.Chapter5.TruncatedObjects
public import HigherToposTheory.Chapter5.TruncationEssentialImage
public import HigherToposTheory.Chapter6.NTopoi
public import HigherToposTheory.Chapter7.InfinityToposPoints
public import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity

import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter2.PathSpaceTruncation
import HigherToposTheory.Chapter5.TruncatedMorphisms
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Essential image of `0`-truncation and the `1`-vs-`0` truncation level shift

[HTT Remark 6.4.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=675)
(April 9, 2017, printed p. 657, PDF p. 675).

The notation `τ≤0 X` for the full subcategory of `0`-truncated (discrete) objects of an
∞-category (in particular, an ∞-topos) `X` can be misleading by analogy with the `1`-truncation
`τ≤1 X` of a homotopy type:

1. **Essential-image identification**: `τ≤0 X` (`truncatedObjects 0 X`) should not be regarded as
   applying a `0`-truncation operation to `X`; rather, whenever `τ≤0 : X ⟶ τ≤0 X` is a
   `0`-truncation localization reflector, `τ≤0 X` is the essential image of the associated
   endofunctor `τ≤0 : X ⟶ X` (and of any endofunctor naturally equivalent to it), via
   HTT Remark 5.5.6.19 (`essentialImageProperty_truncation`). For every ∞-topos `X`
   (including `spaces`), such a `0`-truncation reflector unconditionally exists.
2. **Truncation-level shift (`n` vs `n + 1`)**: for any quasicategory `X` and `n ≥ -2`, every
   right mapping space in `τ≤n X` is `n`-truncated, so `τ≤n X` is categorically equivalent to an
   `(n + 1)`-category (admitting an `(n + 1)`-categorical minimal model), and its underlying
   homotopy type `equivalenceCore (τ≤n X)` is an `(n + 1)`-truncated Kan complex. In particular,
   `τ≤0 X` is essentially a `1`-category (categorically equivalent to `nerve (Disc(X))`), and when
   `X` is an ∞-topos, `τ≤0 X` is a `1`-topos.
3. **Strict `1`-vs-`0` separation on `spaces`**: for `X = spaces`, `τ≤0 spaces` is a `1`-category
   and a `1`-topos that is **not** categorically equivalent to any `0`-category (and not a
   `0`-topos), and its underlying homotopy type `equivalenceCore (τ≤0 spaces)` is `1`-truncated
   and **not** `0`-truncated. This is witnessed explicitly by the discrete two-point space `Bool`,
   which admits two distinct equivalences (`id` and `swap`) in `τ≤0 spaces`, so
   `π₀ (rightMappingSpace boolDiscreteObj boolDiscreteObj)` is nontrivial.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial Topology

universe u

namespace HigherToposTheory.DiscreteEssentialImageLevelShift

noncomputable section

/-! ### Section 1: Essential-image identification for `τ≤0 X` -/

section EssentialImage

variable {X : SSet.{u}} [X.Quasicategory]

/-- **HTT Remark 6.4.5.10 (essential-image property).** For any `0`-truncation reflector
`R : X ⟶ τ≤0 X`, the essential-image object property of the endofunctor
`R ≫ (truncatedObjects 0 X).ι : X ⟶ X` coincides with `0`-truncatedness (`truncatedObjectProperty 0 X`). -/
theorem essentialImageProperty_zeroTruncation
    {R : X ⟶ (truncatedObjects 0 X : SSet.{u})}
    (hR : IsQuasicategoryLeftAdjoint R (truncatedObjects 0 X).ι) :
    essentialImageProperty (R ≫ (truncatedObjects 0 X).ι) = truncatedObjectProperty 0 X :=
  essentialImageProperty_truncation hR

/-- **HTT Remark 6.4.5.10 (essential-image subcategory).** For any `0`-truncation reflector
`R : X ⟶ τ≤0 X`, the full subcategory `τ≤0 X` equals the essential image of the truncation
endofunctor `R ≫ (truncatedObjects 0 X).ι : X ⟶ X`. -/
theorem essentialImageSubcategory_zeroTruncation
    {R : X ⟶ (truncatedObjects 0 X : SSet.{u})}
    (hR : IsQuasicategoryLeftAdjoint R (truncatedObjects 0 X).ι) :
    essentialImageSubcategory (R ≫ (truncatedObjects 0 X).ι) = truncatedObjects 0 X :=
  essentialImageSubcategory_truncation hR

/-- The canonical isomorphism over `X` identifying the essential image of the `0`-truncation
endofunctor with `τ≤0 X`. -/
@[expose] def zeroTruncationEssentialImageIso
    {R : X ⟶ (truncatedObjects 0 X : SSet.{u})}
    (hR : IsQuasicategoryLeftAdjoint R (truncatedObjects 0 X).ι) :
    (essentialImageSubcategory (R ≫ (truncatedObjects 0 X).ι) : SSet.{u}) ≅
      (truncatedObjects 0 X : SSet.{u}) :=
  truncationEssentialImageIso hR

@[reassoc (attr := simp)]
theorem zeroTruncationEssentialImageIso_hom_ι
    {R : X ⟶ (truncatedObjects 0 X : SSet.{u})}
    (hR : IsQuasicategoryLeftAdjoint R (truncatedObjects 0 X).ι) :
    (zeroTruncationEssentialImageIso hR).hom ≫ (truncatedObjects 0 X).ι =
      (essentialImageSubcategory (R ≫ (truncatedObjects 0 X).ι)).ι :=
  truncationEssentialImageIso_hom_ι hR

/-- Corestricting the `0`-truncation endofunctor to its essential image recovers the reflector `R`
under the canonical identification. -/
@[reassoc]
theorem toEssentialImage_zeroTruncation
    {R : X ⟶ (truncatedObjects 0 X : SSet.{u})}
    (hR : IsQuasicategoryLeftAdjoint R (truncatedObjects 0 X).ι) :
    toEssentialImage (R ≫ (truncatedObjects 0 X).ι) ≫ (zeroTruncationEssentialImageIso hR).hom = R :=
  toEssentialImage_truncation hR

/-- Naturally equivalent functors into a quasicategory have the same essential-image object
property. -/
theorem essentialImageProperty_eq_of_naturallyEquivalent {A C : SSet.{u}} [C.Quasicategory]
    {F G : A ⟶ C} (hFG : NaturallyEquivalent F G) :
    essentialImageProperty F = essentialImageProperty G := by
  obtain ⟨h, h₀, h₁, hinv⟩ := hFG
  have hIso (a : A _⦋0⦌) :
      Nonempty (HomotopyCategory.mk (F.app (op ⦋0⦌) a) ≅
        HomotopyCategory.mk (G.app (op ⦋0⦌) a)) := by
    let e : C.Edge (F.app (op ⦋0⦌) a) (G.app (op ⦋0⦌) a) :=
      (Edge.mk' (cylinderEdge h a)).ofEq
        (by rw [cylinderEdge_src, h₀])
        (by rw [cylinderEdge_tgt, h₁])
    obtain ⟨I⟩ := hinv a
    let I' : e.InvStruct := I.ofEq rfl
    exact ⟨{
      hom := HomotopyCategory.homMk e
      inv := HomotopyCategory.homMk I'.inv
      hom_inv_id := (HomotopyCategory.homMk_comp_homMk I'.homInvId).trans
        (HomotopyCategory.homMk_id _)
      inv_hom_id := (HomotopyCategory.homMk_comp_homMk I'.invHomId).trans
        (HomotopyCategory.homMk_id _) }⟩
  ext z
  constructor
  · rintro ⟨a, ⟨e⟩⟩
    induction a using HomotopyCategory.rec with
    | mk a =>
      obtain ⟨e'⟩ := hIso a
      exact ⟨HomotopyCategory.mk a, ⟨e'.symm ≪≫ e⟩⟩
  · rintro ⟨a, ⟨e⟩⟩
    induction a using HomotopyCategory.rec with
    | mk a =>
      obtain ⟨e'⟩ := hIso a
      exact ⟨HomotopyCategory.mk a, ⟨e' ≪≫ e⟩⟩

/-- Naturally equivalent functors into a quasicategory have the same essential-image full
subcategory. -/
theorem essentialImageSubcategory_eq_of_naturallyEquivalent {A C : SSet.{u}} [C.Quasicategory]
    {F G : A ⟶ C} (hFG : NaturallyEquivalent F G) :
    essentialImageSubcategory F = essentialImageSubcategory G :=
  congrArg (fullSubcategory C) (essentialImageProperty_eq_of_naturallyEquivalent hFG)

/-- **HTT Remark 6.4.5.10 (invariance under natural equivalence).** Any endofunctor `L : X ⟶ X`
naturally equivalent to the `0`-truncation endofunctor `R ≫ (truncatedObjects 0 X).ι` has
essential image equal to `τ≤0 X`. -/
theorem essentialImageSubcategory_of_naturallyEquivalent_zeroTruncation
    {R : X ⟶ (truncatedObjects 0 X : SSet.{u})}
    (hR : IsQuasicategoryLeftAdjoint R (truncatedObjects 0 X).ι)
    {L : X ⟶ X} (hL : NaturallyEquivalent L (R ≫ (truncatedObjects 0 X).ι)) :
    essentialImageSubcategory L = truncatedObjects 0 X :=
  (essentialImageSubcategory_eq_of_naturallyEquivalent hL).trans
    (essentialImageSubcategory_zeroTruncation hR)

/-- **HTT Remark 6.4.5.10 for every ∞-topos.** Every ∞-topos `X` admits a `0`-truncation
reflector `R : X ⟶ τ≤0 X`, and `τ≤0 X` coincides with the essential image of the associated
endofunctor `R ≫ (truncatedObjects 0 X).ι : X ⟶ X`. -/
theorem exists_zeroTruncation_essentialImage_of_isInfinityTopos
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) :
    ∃ (R : Y ⟶ (truncatedObjects 0 Y : SSet.{u + 1})),
      IsQuasicategoryLeftAdjoint R (truncatedObjects 0 Y).ι ∧
      essentialImageSubcategory (R ≫ (truncatedObjects 0 Y).ι) = truncatedObjects 0 Y := by
  obtain ⟨R, hR⟩ := hY.isReflectiveSubcategory_truncated (n := 0) (by omega)
  exact ⟨R, hR, essentialImageSubcategory_zeroTruncation hR⟩

end EssentialImage

/-! ### Section 2: General `(n + 1)`-categorical level shift for `τ≤n X` -/

section LevelShift

/-- Every right mapping space in `τ≤n X` is `n`-truncated. -/
theorem rightMappingSpace_truncatedObjects_isHomotopyTruncated
    {X : SSet.{u}} [X.Quasicategory] (n : ℤ)
    (x y : (truncatedObjects n X : SSet.{u}) _⦋0⦌) :
    IsHomotopyTruncated n (rightMappingSpace x y) :=
  isTruncatedObject_in_truncatedObjects n y x

/-- **Truncation-level shift (general `n ≥ -2`).** For any quasicategory `X` and `n ≥ -2`, the
full subcategory `τ≤n X` of `n`-truncated objects is categorically equivalent to an
`(n + 1)`-category, because its mapping spaces are `n = (n + 1) - 1`-truncated
(HTT Proposition 2.3.4.18). -/
theorem truncatedObjects_exists_categoricalEquivalence_isNCategory
    {X : SSet.{u}} [X.Quasicategory] {n : ℤ} (hn : -2 ≤ n) :
    ∃ (D : SSet.{u}) (f : D ⟶ (truncatedObjects n X : SSet.{u})),
      IsNCategory (n + 1) D ∧ SimplicialMap.IsCategoricalEquivalence f := by
  have hn' : -1 ≤ n + 1 := by omega
  refine ((tfae_categoricalEquivalence_isNCategory (C := (truncatedObjects n X : SSet.{u}))
    hn').out 3 2).1 fun x y ↦ ?_
  simpa only [add_sub_cancel_right] using
    rightMappingSpace_truncatedObjects_isHomotopyTruncated n x y

/-- For any quasicategory `X` and `n ≥ -2`, `τ≤n X` admits a minimal model that is strictly an
`(n + 1)`-category. -/
theorem truncatedObjects_exists_minimalModel_isNCategory
    {X : SSet.{u}} [X.Quasicategory] {n : ℤ} (hn : -2 ≤ n) :
    ∃ (A : (truncatedObjects n X : SSet.{u}).Subcomplex)
      (r : (truncatedObjects n X : SSet.{u}) ⟶ A),
      A.ι ≫ r = 𝟙 _ ∧ IsMinimalQuasicategory A ∧
        IsHomotopicRelOver (Limits.terminal.from _) A.ι A.ι (Limits.terminal.from _)
          (𝟙 _) (r ≫ A.ι) ∧ IsNCategory (n + 1) A := by
  have hn' : -1 ≤ n + 1 := by omega
  refine ((tfae_categoricalEquivalence_isNCategory (C := (truncatedObjects n X : SSet.{u}))
    hn').out 3 1).1 fun x y ↦ ?_
  simpa only [add_sub_cancel_right] using
    rightMappingSpace_truncatedObjects_isHomotopyTruncated n x y

/-- Any quasicategory subcomplex of a strict `m`-category (`m ≥ -1`) is itself a strict
`m`-category. -/
theorem isNCategory_of_subcomplex_quasicategory {C : SSet.{u}} {m : ℤ} (hm : -1 ≤ m)
    (hC : IsNCategory m C) (S : C.Subcomplex) [(S : SSet.{u}).Quasicategory] :
    IsNCategory m (S : SSet.{u}) where
  nonempty_iso_of_le h := absurd h (by omega)
  quasicategory := inferInstance
  eq_of_isHomotopicRelOver k hk σ σ' h := by
    apply (cancel_mono S.ι).1
    exact hC.eq_of_isHomotopicRelOver k hk (σ ≫ S.ι) (σ' ≫ S.ι)
      (by
        simpa only [Category.assoc] using isHomotopicRelOver_map h S.ι)
  eq_of_boundary_eq k hk σ σ' h := by
    apply (cancel_mono S.ι).1
    exact hC.eq_of_boundary_eq k hk (σ ≫ S.ι) (σ' ≫ S.ι)
      (by rw [← Category.assoc, h, Category.assoc])

/-- If `X` is already a strict `(n + 1)`-category (`n ≥ -2`), then `τ≤n X` is strictly an
`(n + 1)`-category. -/
theorem isNCategory_truncatedObjects_of_isNCategory {X : SSet.{u}} {n : ℤ} (hn : -2 ≤ n)
    (hX : IsNCategory (n + 1) X) :
    IsNCategory (n + 1) (truncatedObjects n X : SSet.{u}) := by
  let : X.Quasicategory := hX.quasicategory
  exact isNCategory_of_subcomplex_quasicategory (by omega) hX (truncatedObjects n X)

/-- If `X` is a strict `0`-category (for example `Δ[0]` or the nerve of a poset), then
`τ≤0 X` is strictly a `0`-category. -/
theorem isNCategory_zero_truncatedObjects_of_isNCategory_zero {X : SSet.{u}}
    (hX : IsNCategory 0 X) :
    IsNCategory 0 (truncatedObjects 0 X : SSet.{u}) := by
  let : X.Quasicategory := hX.quasicategory
  exact isNCategory_of_subcomplex_quasicategory (by omega) hX (truncatedObjects 0 X)

/-- Every object of a `0`-category is discrete (`0`-truncated). -/
theorem isDiscreteObject_of_isNCategory_zero {X : SSet.{u}} (hX : IsNCategory 0 X)
    (x : X _⦋0⦌) : IsDiscreteObject x := by
  let : X.Quasicategory := hX.quasicategory
  have h2 : ∃ (D : SSet.{u}) (f : D ⟶ X),
      IsNCategory 0 D ∧ SimplicialMap.IsCategoricalEquivalence f :=
    ⟨X, 𝟙 X, hX, SimplicialMap.IsCategoricalEquivalence.id X⟩
  have hrm : ∀ a b : X _⦋0⦌, IsHomotopyTruncated (0 - 1) (rightMappingSpace a b) :=
    ((tfae_categoricalEquivalence_isNCategory (C := X) (n := 0) (by omega)).out 2 3).1 h2
  intro d
  have : (rightMappingSpace d x).KanComplex := rightMappingSpace_kanComplex d x
  exact (hrm d x).mono (by omega)

/-- For a `0`-category `X`, the full subcategory `τ≤0 X` is all of `X`. -/
theorem truncatedObjects_zero_eq_top_of_isNCategory_zero {X : SSet.{u}}
    (hX : IsNCategory 0 X) :
    truncatedObjects 0 X = ⊤ := by
  refine le_antisymm le_top ?_
  rintro d x - v
  exact isDiscreteObject_of_isNCategory_zero hX _

/-- **Specialization to `n = 0`.** The nerve of the ordinary category `Disc(X)` of discrete
objects is a strict `1`-category. -/
theorem isNCategory_one_nerve_discreteObjectsCategory (X : SSet.{u}) :
    IsNCategory 1 (nerve (discreteObjectsCategory X)) :=
  isNCategory_one_nerve (discreteObjectsCategory X)

/-- **HTT Remark 6.4.5.10 (`1`-categorical level of `τ≤0 X`).** For any quasicategory `X`,
`τ≤0 X` is categorically equivalent to the strict `1`-category `nerve (Disc(X))` via the nerve
adjunction unit. -/
theorem truncatedObjects_zero_equiv_oneCategory (X : SSet.{u}) [X.Quasicategory] :
    IsNCategory 1 (nerve (discreteObjectsCategory X)) ∧
      SimplicialMap.IsCategoricalEquivalence
        (nerveAdjunction.unit.app (truncatedObjects 0 X : SSet.{u})) :=
  ⟨isNCategory_one_nerve_discreteObjectsCategory X,
    isCategoricalEquivalence_truncatedObjects_zero_nerveUnit X⟩

/-- **HTT Remark 6.4.5.10 (`1`-topos level of `τ≤0 X`).** For any ∞-topos `X`, `τ≤0 X` is a
`1`-topos. -/
theorem isNTopos_one_truncatedObjects_zero {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) :
    IsNTopos.{u, u + 1} 1 (truncatedObjects 0 Y : SSet.{u + 1}) := by
  simpa only [Nat.cast_one, sub_self] using hY.isNTopos_truncatedObjects 1

/-- **Underlying homotopy type of `τ≤n X` is `(n + 1)`-truncated.** For any quasicategory `X`
and `n ≥ -2`, the equivalence core (maximal sub-Kan complex) of `τ≤n X` is an
`(n + 1)`-truncated Kan complex. In particular, `equivalenceCore (τ≤0 X)` is a `1`-truncated
homotopy type. -/
theorem isHomotopyTruncated_equivalenceCore_truncatedObjects
    {X : SSet.{u}} [X.Quasicategory] {n : ℤ} (hn : -2 ≤ n) :
    IsHomotopyTruncated (n + 1)
      (equivalenceCore (truncatedObjects n X : SSet.{u}) : SSet.{u}) := by
  let T : SSet.{u} := truncatedObjects n X
  let K : SSet.{u} := equivalenceCore T
  let : K.KanComplex := equivalenceCore_kanComplex T
  obtain ⟨D, f, hND, hf⟩ :=
    truncatedObjects_exists_categoricalEquivalence_isNCategory (X := X) hn
  let : D.Quasicategory := hND.quasicategory
  let KD : SSet.{u} := equivalenceCore D
  let : KD.KanComplex := equivalenceCore_kanComplex D
  have hNKD : IsNCategory (n + 1) KD :=
    isNCategory_of_subcomplex_quasicategory (by omega) hND (equivalenceCore D)
  let coreMap : KD ⟶ K := equivalenceCoreMap f
  have hCoreInverse : HasSimplicialHomotopyInverse coreMap :=
    hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
      hf.categoricalEquivalences
  have hCoreEquiv : SimplicialMap.IsCategoricalEquivalence coreMap :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan coreMap).2 hCoreInverse)
  exact (kan_isHomotopyTruncated_iff_categoricallyEquivalentToNCategory (X := K)
    (n := n + 1) (by omega)).2 ⟨KD, coreMap, hNKD, hCoreEquiv⟩

/-- For any quasicategory `X`, the underlying homotopy type `equivalenceCore (τ≤0 X)` is
`1`-truncated. -/
theorem isHomotopyTruncated_one_equivalenceCore_truncatedObjects_zero
    (X : SSet.{u}) [X.Quasicategory] :
    IsHomotopyTruncated 1
      (equivalenceCore (truncatedObjects 0 X : SSet.{u}) : SSet.{u}) :=
  isHomotopyTruncated_equivalenceCore_truncatedObjects (X := X) (n := 0) (by omega)

end LevelShift

/-! ### Section 3: Strict `1`-vs-`0` separation witness in `spaces` -/

section SpacesSeparation

/-- The discrete two-point space `Bool` (lifted to universe `u`) as an object of `spaces.{u}`. -/
@[expose] def boolSpace : spaces.{u} _⦋0⦌ :=
  spaces.ofKan (discreteKan (ULift.{u} Bool))

/-- `boolSpace` is a `0`-truncated (discrete) object of `spaces.{u}`. -/
theorem isDiscreteObject_boolSpace : IsDiscreteObject (boolSpace.{u}) :=
  (isTruncatedObject_spaces_iff 0 (discreteKan (ULift.{u} Bool)).obj).2
    (isHomotopyTruncated_zero_const (ULift.{u} Bool))

/-- `boolSpace` regarded as an object of `τ≤0 spaces.{u}`. -/
@[expose] def boolDiscreteObj : (truncatedObjects 0 spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  ⟨boolSpace.{u}, (mem_fullSubcategory_obj_zero _ _).2 isDiscreteObject_boolSpace⟩

/-- The nontrivial involution `true ↔ false` on `ULift.{u} Bool`. -/
@[expose] def boolSwap : ULift.{u} Bool → ULift.{u} Bool :=
  fun b ↦ ⟨!b.down⟩

/-- The `discreteSpaces` functor lands inside the full subcategory `τ≤0 spaces.{u}`. -/
@[expose] def discreteSpacesToTruncated :
    nerve (Type u) ⟶ (truncatedObjects 0 spaces.{u} : SSet.{u + 1}) :=
  Subcomplex.lift discreteSpaces.{u} (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
    have hx : discreteSpaces.{u}.app (op ⦋0⦌) x = spaces.ofKan (discreteKan (nerveEquiv x)) := by
      have h := discreteSpaces_vertex (nerveEquiv x)
      have hsymm : (nerveEquiv (C := Type u)).symm (nerveEquiv x) = x :=
        (nerveEquiv (C := Type u)).symm_apply_apply x
      rwa [hsymm] at h
    rw [hx]
    exact (isTruncatedObject_spaces_iff 0 _).2 (isHomotopyTruncated_zero_const _))

@[reassoc (attr := simp)]
theorem discreteSpacesToTruncated_ι :
    discreteSpacesToTruncated.{u} ≫ (truncatedObjects 0 spaces.{u}).ι = discreteSpaces.{u} :=
  Subcomplex.lift_ι _ _

theorem discreteSpacesToTruncated_boolVertex :
    discreteSpacesToTruncated.{u}.app (op ⦋0⦌) (nerveEquiv.symm (ULift.{u} Bool)) =
      boolDiscreteObj.{u} := by
  apply Subtype.ext
  exact discreteSpaces_vertex (ULift.{u} Bool)

/-- The swap involution on `ULift.{u} Bool` as an edge in `τ≤0 spaces.{u}`. -/
@[expose] def boolSwapDiscreteEdge :
    SSet.Edge (boolDiscreteObj.{u}) (boolDiscreteObj.{u}) :=
  ((nerve.edgeMk (TypeCat.ofHom boolSwap.{u})).map discreteSpacesToTruncated.{u}).ofEq
    discreteSpacesToTruncated_boolVertex.{u}
    discreteSpacesToTruncated_boolVertex.{u}

/-- `boolSwapDiscreteEdge` squares to the identity in `h(τ≤0 spaces.{u})`. -/
theorem boolSwapDiscreteEdge_sq :
    HomotopyCategory.homMk (boolSwapDiscreteEdge.{u}) ≫
      HomotopyCategory.homMk (boolSwapDiscreteEdge.{u}) =
    𝟙 (HomotopyCategory.mk (boolDiscreteObj.{u})) := by
  let f : (ULift.{u} Bool : Type u) ⟶ ULift.{u} Bool := TypeCat.ofHom boolSwap.{u}
  have hf : f ≫ f = 𝟙 _ := by
    ext ⟨b⟩
    cases b <;> rfl
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff f f (𝟙 _)).2 hf
  have hcomp : Edge.CompStruct (boolSwapDiscreteEdge.{u}) (boolSwapDiscreteEdge.{u})
      (Edge.id (boolDiscreteObj.{u})) := by
    refine (c.map discreteSpacesToTruncated.{u}).ofEq rfl rfl ?_
    rw [nerve.edgeMk_id]
    refine (congrArg Edge.edge (Edge.map_id _ _)).trans ?_
    rw [discreteSpacesToTruncated_boolVertex]
  exact (HomotopyCategory.homMk_comp_homMk hcomp).trans (HomotopyCategory.homMk_id _)

/-- The swap edge represents a self-inverse automorphism of `boolDiscreteObj` in
`h(τ≤0 spaces.{u}) = Disc(spaces.{u})`. -/
@[expose] def boolSwapDiscreteAut :
    HomotopyCategory.mk (boolDiscreteObj.{u}) ≅ HomotopyCategory.mk (boolDiscreteObj.{u}) where
  hom := HomotopyCategory.homMk (boolSwapDiscreteEdge.{u})
  inv := HomotopyCategory.homMk (boolSwapDiscreteEdge.{u})
  hom_inv_id := boolSwapDiscreteEdge_sq.{u}
  inv_hom_id := boolSwapDiscreteEdge_sq.{u}

/-- Pushing `boolSwapDiscreteEdge` forward into `spaces` yields `spacesEdgeOfHom` of `boolSwap`. -/
private theorem boolSwapDiscreteEdge_map_ι :
    (boolSwapDiscreteEdge.{u}).map (truncatedObjects 0 spaces.{u}).ι =
      spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom boolSwap.{u})) := by
  apply Edge.ext
  let s : (nerve (Type u)) _⦋1⦌ := ComposableArrows.mk₁ (TypeCat.ofHom boolSwap.{u})
  have h1 : discreteSpaces.{u}.app (op ⦋1⦌) s =
      ordinaryChainSimplex ((nerveMap discreteKanFunctor.{u}).app (op ⦋1⦌) s) :=
    discreteSpaces_app (op ⦋1⦌) s
  change discreteSpaces.{u}.app (op ⦋1⦌) s =
    ordinaryChainSimplex (ComposableArrows.mk₁ (discreteKanFunctor.map (TypeCat.ofHom boolSwap.{u})))
  rw [h1]
  congr 1
  exact nerveMap_app_mk₁ discreteKanFunctor.{u} (TypeCat.ofHom boolSwap.{u})

/-- The swap automorphism of `boolDiscreteObj` is distinct from the identity in
`h(τ≤0 spaces.{u}) = Disc(spaces.{u})`. -/
theorem boolSwapDiscreteAut_hom_ne_id :
    (boolSwapDiscreteAut.{u}).hom ≠ 𝟙 (HomotopyCategory.mk (boolDiscreteObj.{u})) := by
  intro heq
  let ι := (truncatedObjects 0 spaces.{u}).ι
  have heq' : (SSet.mapHomotopyCategory ι).map (HomotopyCategory.homMk (boolSwapDiscreteEdge.{u})) =
      𝟙 (HomotopyCategory.mk (boolSpace.{u})) := by
    have h := congrArg (SSet.mapHomotopyCategory ι).map heq
    rw [CategoryTheory.Functor.map_id] at h
    exact h
  rw [SSet.mapHomotopyCategory_map_homMk, boolSwapDiscreteEdge_map_ι] at heq'
  have heq'' : HomotopyCategory.homMk
      (spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom boolSwap.{u}))) =
      𝟙 (HomotopyCategory.mk (spaces.ofKan (discreteKanFunctor.obj (ULift.{u} Bool)))) := heq'
  let c : π₀ (spaces.vertexEquiv (spaces.ofKan (discreteKanFunctor.obj (ULift.{u} Bool)))).obj :=
    π₀.mk (X := (discreteKan (ULift.{u} Bool)).obj) (ULift.up false)
  have h1 : spacesπ₀.map (HomotopyCategory.homMk
      (spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom boolSwap.{u})))) c = c := by
    rw [heq'', CategoryTheory.Functor.map_id]
    rfl
  rw [spacesπ₀_map_homMk, spacesHom_spacesEdgeOfHom] at h1
  have h2 := congrArg (π₀DiscreteKanEquiv (ULift.{u} Bool)) h1
  change (ULift.up true : ULift.{u} Bool) = ULift.up false at h2
  have h3 : true = false := congrArg ULift.down h2
  exact Bool.noConfusion h3

/-- `boolDiscreteObj` has at least two distinct automorphisms (`id` and `swap`) in
`Disc(spaces.{u})`. -/
theorem nontrivial_aut_boolDiscreteObj :
    Nontrivial (HomotopyCategory.mk (boolDiscreteObj.{u}) ≅
      HomotopyCategory.mk (boolDiscreteObj.{u})) :=
  ⟨⟨boolSwapDiscreteAut.{u}, Iso.refl _,
    fun h ↦ boolSwapDiscreteAut_hom_ne_id (congrArg Iso.hom h)⟩⟩

/-- `Hom_{Disc(spaces)}(Bool, Bool)` is nontrivial (has cardinality `≥ 2`). -/
theorem nontrivial_end_boolDiscreteObj :
    Nontrivial (HomotopyCategory.mk (boolDiscreteObj.{u}) ⟶
      HomotopyCategory.mk (boolDiscreteObj.{u})) :=
  ⟨⟨(boolSwapDiscreteAut.{u}).hom, 𝟙 _, boolSwapDiscreteAut_hom_ne_id⟩⟩

/-- Path components of the right mapping space `Map_{τ≤0 S}(Bool, Bool)` correspond bijectively to
endomorphisms of `Bool` in `Disc(spaces)` and hence are nontrivial. -/
theorem nontrivial_piZero_rightMappingSpace_boolDiscreteObj :
    Nontrivial (π₀ (rightMappingSpace (boolDiscreteObj.{u}) (boolDiscreteObj.{u}))) := by
  let x := boolDiscreteObj.{u}
  let g := rightMappingSpaceToCylinderMappingFiber x x
  have hg : simplicialGeometricWeakEquivalences g :=
    rightMappingSpaceToCylinderMappingFiber_geometricWeakEquivalence x x
  have hbij : Function.Bijective (mapπ₀ g) := by
    have hcomp : realizationComponentEquiv (cylinderMappingFiber x x) ∘ mapπ₀ g =
        zerothHomotopyMap (toTop.map g).hom ∘ realizationComponentEquiv (rightMappingSpace x x) :=
      funext (realizationComponentEquiv_naturality g)
    have hbi := hg.1.comp (realizationComponentEquiv (rightMappingSpace x x)).bijective
    rw [← hcomp] at hbi
    exact (Function.Bijective.of_comp_iff'
      (realizationComponentEquiv (cylinderMappingFiber x x)).bijective _).1 hbi
  let e : π₀ (rightMappingSpace x x) ≃ (HomotopyCategory.mk x ⟶ HomotopyCategory.mk x) :=
    (Equiv.ofBijective (mapπ₀ g) hbij).trans (cylinderMappingFiberComponentsEquiv x x)
  exact e.nontrivial_congr.2 nontrivial_end_boolDiscreteObj.{u}

/-- The topological `π₀` of the right mapping space `Map_{τ≤0 S}(Bool, Bool)` is not a
subsingleton. -/
theorem not_subsingleton_zerothHomotopy_rightMappingSpace_boolDiscreteObj :
    ¬ Subsingleton
      (ZerothHomotopy |(rightMappingSpace (boolDiscreteObj.{u}) (boolDiscreteObj.{u}))|) := by
  intro hsub
  have : Subsingleton (π₀ (rightMappingSpace (boolDiscreteObj.{u}) (boolDiscreteObj.{u}))) :=
    (realizationComponentEquiv _).subsingleton
  exact not_subsingleton_iff_nontrivial.2 nontrivial_piZero_rightMappingSpace_boolDiscreteObj
    inferInstance

/-- The right mapping space `Map_{τ≤0 S}(Bool, Bool)` is **not** `(-1)`-truncated (it is a
`0`-truncated set with at least two elements, not a truth value). -/
theorem not_isHomotopyTruncated_neg_one_rightMappingSpace_boolDiscreteObj :
    ¬ IsHomotopyTruncated (-1)
      (rightMappingSpace (boolDiscreteObj.{u}) (boolDiscreteObj.{u})) := by
  intro h
  simp only [IsHomotopyTruncated, show ¬ (-1 : ℤ) ≤ -2 by decide, ite_false,
    show (-1 : ℤ) < 0 by decide, true_implies] at h
  exact not_subsingleton_zerothHomotopy_rightMappingSpace_boolDiscreteObj h.1

/-- **HTT Remark 6.4.5.10 (strict non-`0`-categoricity of `τ≤0 S`).** The full subcategory
`τ≤0 spaces.{u}` of discrete spaces is **not** categorically equivalent to any `0`-category. -/
theorem not_exists_categoricalEquivalence_isNCategory_zero_truncatedObjects_spaces :
    ¬ ∃ (D : SSet.{u + 1}) (f : D ⟶ (truncatedObjects 0 spaces.{u} : SSet.{u + 1})),
      IsNCategory 0 D ∧ SimplicialMap.IsCategoricalEquivalence f := by
  intro h
  have hrm := ((tfae_categoricalEquivalence_isNCategory
    (C := (truncatedObjects 0 spaces.{u} : SSet.{u + 1})) (n := 0) (by omega)).out 2 3).1 h
  have hbb := hrm (boolDiscreteObj.{u}) (boolDiscreteObj.{u})
  rw [show (0 : ℤ) - 1 = -1 by norm_num] at hbb
  exact not_isHomotopyTruncated_neg_one_rightMappingSpace_boolDiscreteObj hbb

/-- `τ≤0 spaces.{u}` is not a strict `0`-category. -/
theorem not_isNCategory_zero_truncatedObjects_spaces :
    ¬ IsNCategory 0 (truncatedObjects 0 spaces.{u} : SSet.{u + 1}) := fun h ↦
  not_exists_categoricalEquivalence_isNCategory_zero_truncatedObjects_spaces
    ⟨_, 𝟙 _, h, SimplicialMap.IsCategoricalEquivalence.id _⟩

/-- The nerve of `Disc(spaces.{u})` is a strict `1`-category that is **not** a `0`-category. -/
theorem not_isNCategory_zero_nerve_discreteObjectsCategory_spaces :
    ¬ IsNCategory 0 (nerve (discreteObjectsCategory spaces.{u})) := by
  intro h0
  let T : SSet.{u + 1} := truncatedObjects 0 spaces.{u}
  let η : T ⟶ nerve T.HomotopyCategory := nerveAdjunction.unit.app T
  have hη : SimplicialMap.IsCategoricalEquivalence η :=
    isCategoricalEquivalence_truncatedObjects_zero_nerveUnit spaces.{u}
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse η).1 hη.categoricalEquivalences
  have hs : SimplicialMap.IsCategoricalEquivalence s :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      ((categoricalEquivalences_iff_exists_inverse s).2 ⟨η, h₂, h₁⟩)
  exact not_exists_categoricalEquivalence_isNCategory_zero_truncatedObjects_spaces
    ⟨nerve (discreteObjectsCategory spaces.{u}), s, h0, hs⟩

/-- `τ≤0 spaces.{u}` is a `1`-topos that is **not** a `0`-topos. -/
theorem not_isNTopos_zero_truncatedObjects_spaces :
    ¬ IsNTopos.{u, u + 1} 0 (truncatedObjects 0 spaces.{u} : SSet.{u + 1}) := by
  intro h0
  obtain ⟨D, f, hD, hf⟩ := h0.exists_isNCategory
  exact not_exists_categoricalEquivalence_isNCategory_zero_truncatedObjects_spaces
    ⟨D, f, by simpa using hD, hf⟩

/-- **Homotopy-level separation on the underlying homotopy type.** The equivalence core
`equivalenceCore (τ≤0 spaces.{u})` is a `1`-truncated Kan complex that is **not** `0`-truncated,
because `Bool` admits two distinct equivalences (`id` and `swap`). This explains directly why
`τ≤0 X` is analogous to the `1`-truncation `τ≤1 X` of a homotopy type rather than `τ≤0 X`. -/
theorem not_isHomotopyTruncated_zero_equivalenceCore_truncatedObjects_spaces :
    ¬ IsHomotopyTruncated 0
      (equivalenceCore (truncatedObjects 0 spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) := by
  let T : SSet.{u + 1} := truncatedObjects 0 spaces.{u}
  let K : SSet.{u + 1} := equivalenceCore T
  let : K.KanComplex := equivalenceCore_kanComplex T
  intro h0
  have hpaths := (kan_isHomotopyTruncated_iff_pathComplexes (X := K) (n := 0) (by omega)).1 h0
  let bK : K _⦋0⦌ :=
    ⟨boolDiscreteObj.{u}, by
      have hid : (Edge.id (boolDiscreteObj.{u})).edge ∈ (equivalenceCore T).obj (op ⦋1⦌) :=
        (edge_mem_equivalenceCore_iff_isIso_homMk _).2 (by
          rw [HomotopyCategory.homMk_id]; infer_instance)
      have hsrc : T.map (SimplexCategory.δ (1 : Fin 2)).op (Edge.id (boolDiscreteObj.{u})).edge ∈
          (equivalenceCore T).obj (op ⦋0⦌) :=
        (equivalenceCore T).map (SimplexCategory.δ (1 : Fin 2)).op hid
      have hsrc' : T.map (SimplexCategory.δ (1 : Fin 2)).op (Edge.id (boolDiscreteObj.{u})).edge =
          boolDiscreteObj.{u} := (Edge.id (boolDiscreteObj.{u})).src_eq
      rwa [hsrc'] at hsrc⟩
  have hbb : IsHomotopyTruncated (-1) (cylinderMappingFiber bK bK) := by
    simpa only [show (0 : ℤ) - 1 = -1 by norm_num] using hpaths bK bK
  simp only [IsHomotopyTruncated, show ¬ (-1 : ℤ) ≤ -2 by decide, ite_false,
    show (-1 : ℤ) < 0 by decide, true_implies] at hbb
  have : Subsingleton (ZerothHomotopy |cylinderMappingFiber bK bK|) := hbb.1
  have : Subsingleton (π₀ (cylinderMappingFiber bK bK)) :=
    (realizationComponentEquiv _).subsingleton
  have : Subsingleton (HomotopyCategory.mk bK ⟶ HomotopyCategory.mk bK) :=
    (cylinderMappingFiberComponentsEquiv bK bK).symm.subsingleton
  -- Lift `boolSwapDiscreteEdge` into `equivalenceCore T` since it is an isomorphism in `h(τ≤0 S)`.
  have hmemSwap : (boolSwapDiscreteEdge.{u}).edge ∈ (equivalenceCore T).obj (op ⦋1⦌) :=
    (edge_mem_equivalenceCore_iff_isIso_homMk _).2 (by
      change IsIso (boolSwapDiscreteAut.{u}).hom
      infer_instance)
  let swapK : K.Edge bK bK :=
    { edge := ⟨(boolSwapDiscreteEdge.{u}).edge, hmemSwap⟩
      src_eq := Subtype.ext (boolSwapDiscreteEdge.{u}).src_eq
      tgt_eq := Subtype.ext (boolSwapDiscreteEdge.{u}).tgt_eq }
  have heqK : HomotopyCategory.homMk swapK = 𝟙 (HomotopyCategory.mk bK) :=
    Subsingleton.elim _ _
  have heqT := congrArg (SSet.mapHomotopyCategory (equivalenceCore T).ι).map heqK
  rw [SSet.mapHomotopyCategory_map_homMk, CategoryTheory.Functor.map_id] at heqT
  have hmap : swapK.map (equivalenceCore T).ι = boolSwapDiscreteEdge.{u} :=
    Edge.ext rfl
  change HomotopyCategory.homMk (swapK.map (equivalenceCore T).ι) =
    𝟙 (HomotopyCategory.mk (boolDiscreteObj.{u})) at heqT
  rw [hmap] at heqT
  exact boolSwapDiscreteAut_hom_ne_id heqT

/-- **HTT Remark 6.4.5.10 (complete summary on `spaces`).** For the ∞-topos `spaces.{u}`:
1. `τ≤0 spaces.{u}` is the essential image of a `0`-truncation localization endofunctor
   `R ≫ (truncatedObjects 0 spaces.{u}).ι : spaces.{u} ⟶ spaces.{u}`;
2. `τ≤0 spaces.{u}` is a `1`-topos and categorically equivalent to the strict `1`-category
   `nerve (Disc(spaces.{u}))`;
3. `τ≤0 spaces.{u}` is **not** categorically equivalent to any `0`-category (and not a `0`-topos);
4. its underlying homotopy type `equivalenceCore (τ≤0 spaces.{u})` is `1`-truncated and **not**
   `0`-truncated. -/
theorem remark_6_4_5_10_spaces :
    (∃ (R : spaces.{u} ⟶ (truncatedObjects 0 spaces.{u} : SSet.{u + 1})),
      IsQuasicategoryLeftAdjoint R (truncatedObjects 0 spaces.{u}).ι ∧
      essentialImageSubcategory (R ≫ (truncatedObjects 0 spaces.{u}).ι) =
        truncatedObjects 0 spaces.{u}) ∧
    IsNTopos.{u, u + 1} 1 (truncatedObjects 0 spaces.{u} : SSet.{u + 1}) ∧
    ¬ IsNTopos.{u, u + 1} 0 (truncatedObjects 0 spaces.{u} : SSet.{u + 1}) ∧
    IsNCategory 1 (nerve (discreteObjectsCategory spaces.{u})) ∧
    SimplicialMap.IsCategoricalEquivalence
      (nerveAdjunction.unit.app (truncatedObjects 0 spaces.{u} : SSet.{u + 1})) ∧
    (¬ ∃ (D : SSet.{u + 1}) (f : D ⟶ (truncatedObjects 0 spaces.{u} : SSet.{u + 1})),
      IsNCategory 0 D ∧ SimplicialMap.IsCategoricalEquivalence f) ∧
    IsHomotopyTruncated 1
      (equivalenceCore (truncatedObjects 0 spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) ∧
    ¬ IsHomotopyTruncated 0
      (equivalenceCore (truncatedObjects 0 spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) :=
  ⟨exists_zeroTruncation_essentialImage_of_isInfinityTopos isInfinityTopos_spaces.{u},
    isNTopos_one_truncatedObjects_zero isInfinityTopos_spaces.{u},
    not_isNTopos_zero_truncatedObjects_spaces.{u},
    isNCategory_one_nerve_discreteObjectsCategory spaces.{u},
    isCategoricalEquivalence_truncatedObjects_zero_nerveUnit spaces.{u},
    not_exists_categoricalEquivalence_isNCategory_zero_truncatedObjects_spaces.{u},
    isHomotopyTruncated_one_equivalenceCore_truncatedObjects_zero spaces.{u},
    not_isHomotopyTruncated_zero_equivalenceCore_truncatedObjects_spaces.{u}⟩

end SpacesSeparation

end

end HigherToposTheory.DiscreteEssentialImageLevelShift

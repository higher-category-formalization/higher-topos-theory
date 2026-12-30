module

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.DiscreteEssentialImageLevelShift

/-!
Examples and boundary controls for **HTT Remark 6.4.5.10**
(`HigherToposTheory.Chapter6.DiscreteEssentialImageLevelShift`):

1. **Strict `1`-vs-`0` level shift on `spaces.{0}`**:
   - `τ≤0 spaces.{0}` is the essential image of a `0`-truncation localization endofunctor
     `R ≫ (truncatedObjects 0 spaces.{0}).ι`;
   - `τ≤0 spaces.{0}` is a `1`-topos and categorically equivalent to the strict `1`-category
     `nerve (Disc(spaces.{0}))`;
   - `τ≤0 spaces.{0}` is **not** categorically equivalent to any `0`-category (and not a
     `0`-topos), witnessed by the two distinct automorphisms `id` and `boolSwapDiscreteAut` of
     `boolDiscreteObj` (with nontrivial `π₀ (rightMappingSpace boolDiscreteObj boolDiscreteObj)`);
   - its underlying homotopy type `equivalenceCore (τ≤0 spaces.{0})` is `1`-truncated and
     **not** `0`-truncated.
2. **Boundary witness on `Δ[0]` (`0`-categorical case)**:
   - `Δ[0]` is a strict `0`-category, `τ≤0 Δ[0] = ⊤`, `τ≤0 Δ[0]` is strictly a `0`-category,
     and the canonical isomorphism `Δ[0] ⟶ τ≤0 Δ[0]` is a `0`-truncation reflector whose
     endofunctor equals `𝟙 Δ[0]` and has essential image `τ≤0 Δ[0]`; its equivalence core is
     `0`-truncated.
3. **Nontrivial poset boundary (`nerve (Fin 2)`)**:
   - `nerve (Fin 2)` has two distinct objects (`0 ≠ 1`), is a strict `0`-category, has
     `τ≤0 (nerve (Fin 2)) = ⊤` strictly a `0`-category, and admits an explicit `0`-truncation
     reflector whose essential image coincides with `τ≤0 (nerve (Fin 2))`.
4. **General `n` vs `n + 1` shift at `n = -1` on `nerve (Fin 2)`**:
   - `τ≤-1 (nerve (Fin 2))` is strictly a `0`-category (`-1 + 1 = 0`), illustrating the general
     level shift `τ≤n X` → `(n + 1)`-category.
-/

open CategoryTheory Opposite SSet
open HigherToposTheory HigherToposTheory.DiscreteEssentialImageLevelShift
open scoped Simplicial

namespace HigherToposTheory.Examples.DiscreteEssentialImageLevelShift

/-- Helper: when `τ≤0 X = ⊤`, the canonical isomorphism `X ≅ τ≤0 X` supplies an explicit
`0`-truncation left adjoint reflector whose associated endofunctor is `𝟙 X`. -/
private noncomputable def topZeroTruncationReflector {X : SSet.{0}} [X.Quasicategory]
    (htop : truncatedObjects 0 X = ⊤) :
    X ⟶ (truncatedObjects 0 X : SSet.{0}) :=
  (Subcomplex.topIso X).inv ≫ (Subcomplex.eqToIso htop).inv

private theorem topZeroTruncationReflector_comp_ι {X : SSet.{0}} [X.Quasicategory]
    (htop : truncatedObjects 0 X = ⊤) :
    topZeroTruncationReflector htop ≫ (truncatedObjects 0 X).ι = 𝟙 X := by
  unfold topZeroTruncationReflector
  rw [Category.assoc]
  have h1 : (Subcomplex.eqToIso htop).inv ≫ (truncatedObjects 0 X).ι =
      (⊤ : X.Subcomplex).ι := by
    rw [Subcomplex.eqToIso_inv, Subcomplex.homOfLE_ι]
  rw [h1]
  exact (Subcomplex.topIso X).inv_hom_id

private theorem isQuasicategoryLeftAdjoint_topZeroTruncationReflector {X : SSet.{0}}
    [X.Quasicategory] (htop : truncatedObjects 0 X = ⊤) :
    IsQuasicategoryLeftAdjoint (topZeroTruncationReflector htop) (truncatedObjects 0 X).ι := by
  let e : X ≅ (truncatedObjects 0 X : SSet.{0}) :=
    (Subcomplex.topIso X).symm ≪≫ (Subcomplex.eqToIso htop).symm
  have hinv : e.inv = (truncatedObjects 0 X).ι := by
    change (Subcomplex.eqToIso htop).hom ≫ (Subcomplex.topIso X).hom = (truncatedObjects 0 X).ι
    rw [Subcomplex.eqToIso_hom, Subcomplex.topIso_hom, Subcomplex.homOfLE_ι]
  rw [← hinv]
  exact isQuasicategoryLeftAdjoint_of_iso e

/-- **Witness 1 (strict `1`-vs-`0` level shift on `spaces.{0}`).**
`τ≤0 spaces.{0}` is the essential image of a `0`-truncation localization endofunctor, is a
`1`-topos equivalent to the strict `1`-category `nerve (Disc(spaces.{0}))`, is **not**
equivalent to any `0`-category (and not a `0`-topos), has nontrivial
`Aut(Bool)` and `π₀ (Map_{τ≤0 S}(Bool, Bool))`, and has underlying homotopy type
`equivalenceCore (τ≤0 spaces.{0})` that is `1`-truncated and **not** `0`-truncated. -/
example :
    (∃ (R : spaces.{0} ⟶ (truncatedObjects 0 spaces.{0} : SSet.{1})),
      IsQuasicategoryLeftAdjoint R (truncatedObjects 0 spaces.{0}).ι ∧
      essentialImageSubcategory (R ≫ (truncatedObjects 0 spaces.{0}).ι) =
        truncatedObjects 0 spaces.{0}) ∧
    IsNTopos.{0, 1} 1 (truncatedObjects 0 spaces.{0} : SSet.{1}) ∧
    ¬ IsNTopos.{0, 1} 0 (truncatedObjects 0 spaces.{0} : SSet.{1}) ∧
    IsNCategory 1 (nerve (discreteObjectsCategory spaces.{0})) ∧
    ¬ IsNCategory 0 (nerve (discreteObjectsCategory spaces.{0})) ∧
    (¬ ∃ (D : SSet.{1}) (f : D ⟶ (truncatedObjects 0 spaces.{0} : SSet.{1})),
      IsNCategory 0 D ∧ SimplicialMap.IsCategoricalEquivalence f) ∧
    (boolSwapDiscreteAut.{0}).hom ≠ 𝟙 (HomotopyCategory.mk (boolDiscreteObj.{0})) ∧
    Nontrivial (π₀ (rightMappingSpace (boolDiscreteObj.{0}) (boolDiscreteObj.{0}))) ∧
    IsHomotopyTruncated 1
      (equivalenceCore (truncatedObjects 0 spaces.{0} : SSet.{1}) : SSet.{1}) ∧
    ¬ IsHomotopyTruncated 0
      (equivalenceCore (truncatedObjects 0 spaces.{0} : SSet.{1}) : SSet.{1}) := by
  obtain ⟨hEss, hTop1, hNotTop0, hNCat1, _, hNotNCat0, hCore1, hCoreNot0⟩ :=
    remark_6_4_5_10_spaces.{0}
  exact ⟨hEss, hTop1, hNotTop0, hNCat1,
    not_isNCategory_zero_nerve_discreteObjectsCategory_spaces.{0}, hNotNCat0,
    boolSwapDiscreteAut_hom_ne_id.{0}, nontrivial_piZero_rightMappingSpace_boolDiscreteObj.{0},
    hCore1, hCoreNot0⟩

/-- **Witness 2 (boundary case `Δ[0]`, where `τ≤0 X` is `0`-categorical).**
For `X = Δ[0]`, `τ≤0 Δ[0]` equals `⊤`, is strictly a `0`-category, coincides with the essential
image of its explicit `0`-truncation reflector (whose endofunctor is `𝟙 Δ[0]`), and has
`0`-truncated equivalence core. -/
example :
    IsNCategory 0 (truncatedObjects 0 (Δ[0] : SSet.{0}) : SSet.{0}) ∧
    (∃ (R : (Δ[0] : SSet.{0}) ⟶ (truncatedObjects 0 (Δ[0] : SSet.{0}) : SSet.{0})),
      IsQuasicategoryLeftAdjoint R (truncatedObjects 0 (Δ[0] : SSet.{0})).ι ∧
      R ≫ (truncatedObjects 0 (Δ[0] : SSet.{0})).ι = 𝟙 (Δ[0] : SSet.{0}) ∧
      essentialImageSubcategory (R ≫ (truncatedObjects 0 (Δ[0] : SSet.{0})).ι) =
        truncatedObjects 0 (Δ[0] : SSet.{0})) ∧
    IsHomotopyTruncated 0
      (equivalenceCore (truncatedObjects 0 (Δ[0] : SSet.{0}) : SSet.{0}) : SSet.{0}) := by
  have h0 : IsNCategory 0 (Δ[0] : SSet.{0}) := isNCategory_stdSimplex_zero 0
  let : (Δ[0] : SSet.{0}).Quasicategory := h0.quasicategory
  have htop : truncatedObjects 0 (Δ[0] : SSet.{0}) = ⊤ :=
    truncatedObjects_zero_eq_top_of_isNCategory_zero h0
  let R := topZeroTruncationReflector htop
  have hR := isQuasicategoryLeftAdjoint_topZeroTruncationReflector htop
  have hT0 : IsNCategory 0 (truncatedObjects 0 (Δ[0] : SSet.{0}) : SSet.{0}) :=
    isNCategory_zero_truncatedObjects_of_isNCategory_zero h0
  let K : SSet.{0} := equivalenceCore (truncatedObjects 0 (Δ[0] : SSet.{0}) : SSet.{0})
  let : K.KanComplex := equivalenceCore_kanComplex _
  have hK0 : IsNCategory 0 K :=
    isNCategory_of_subcomplex_quasicategory (by omega) hT0 (equivalenceCore _)
  have hKtrunc : IsHomotopyTruncated 0 K :=
    (kan_isHomotopyTruncated_iff_categoricallyEquivalentToNCategory (X := K) (n := 0)
      (by omega)).2 ⟨K, 𝟙 K, hK0, SimplicialMap.IsCategoricalEquivalence.id K⟩
  exact ⟨hT0, ⟨R, hR, topZeroTruncationReflector_comp_ι htop,
    essentialImageSubcategory_zeroTruncation hR⟩, hKtrunc⟩

/-- **Witness 3 (nontrivial poset boundary `nerve (Fin 2)`).**
For the two-element poset `Fin 2`, `τ≤0 (nerve (Fin 2))` has two distinct objects (`0 ≠ 1`),
is strictly a `0`-category, coincides with the essential image of its `0`-truncation reflector,
and has `0`-truncated equivalence core. -/
example :
    IsNCategory 0 (truncatedObjects 0 (nerve (Fin 2)) : SSet.{0}) ∧
    (∃ (x y : (truncatedObjects 0 (nerve (Fin 2)) : SSet.{0}) _⦋0⦌), x ≠ y) ∧
    (∃ (R : nerve (Fin 2) ⟶ (truncatedObjects 0 (nerve (Fin 2)) : SSet.{0})),
      IsQuasicategoryLeftAdjoint R (truncatedObjects 0 (nerve (Fin 2))).ι ∧
      essentialImageSubcategory (R ≫ (truncatedObjects 0 (nerve (Fin 2))).ι) =
        truncatedObjects 0 (nerve (Fin 2))) ∧
    IsHomotopyTruncated 0
      (equivalenceCore (truncatedObjects 0 (nerve (Fin 2)) : SSet.{0}) : SSet.{0}) := by
  have h0 : IsNCategory 0 (nerve (Fin 2)) := isNCategory_zero_nerve (Fin 2)
  have htop : truncatedObjects 0 (nerve (Fin 2)) = ⊤ :=
    truncatedObjects_zero_eq_top_of_isNCategory_zero h0
  let R := topZeroTruncationReflector htop
  have hR := isQuasicategoryLeftAdjoint_topZeroTruncationReflector htop
  have hT0 : IsNCategory 0 (truncatedObjects 0 (nerve (Fin 2)) : SSet.{0}) :=
    isNCategory_zero_truncatedObjects_of_isNCategory_zero h0
  let v0 : (truncatedObjects 0 (nerve (Fin 2)) : SSet.{0}) _⦋0⦌ :=
    ⟨nerveEquiv.symm (0 : Fin 2), (mem_fullSubcategory_obj_zero _ _).2
      (isDiscreteObject_of_isNCategory_zero h0 _)⟩
  let v1 : (truncatedObjects 0 (nerve (Fin 2)) : SSet.{0}) _⦋0⦌ :=
    ⟨nerveEquiv.symm (1 : Fin 2), (mem_fullSubcategory_obj_zero _ _).2
      (isDiscreteObject_of_isNCategory_zero h0 _)⟩
  have hne : v0 ≠ v1 := by
    intro h
    have hv := congrArg (fun z : (truncatedObjects 0 (nerve (Fin 2)) : SSet.{0}) _⦋0⦌ ↦
      nerveEquiv z.val) h
    simp only [v0, v1, Equiv.apply_symm_apply] at hv
    exact (by decide : (0 : Fin 2) ≠ 1) hv
  let K : SSet.{0} := equivalenceCore (truncatedObjects 0 (nerve (Fin 2)) : SSet.{0})
  let : K.KanComplex := equivalenceCore_kanComplex _
  have hK0 : IsNCategory 0 K :=
    isNCategory_of_subcomplex_quasicategory (by omega) hT0 (equivalenceCore _)
  have hKtrunc : IsHomotopyTruncated 0 K :=
    (kan_isHomotopyTruncated_iff_categoricallyEquivalentToNCategory (X := K) (n := 0)
      (by omega)).2 ⟨K, 𝟙 K, hK0, SimplicialMap.IsCategoricalEquivalence.id K⟩
  exact ⟨hT0, ⟨v0, v1, hne⟩, ⟨R, hR, essentialImageSubcategory_zeroTruncation hR⟩, hKtrunc⟩

/-- **Witness 4 (general `n` vs `n + 1` shift at `n = -1`).**
For any quasicategory `X` (illustrated on `nerve (Fin 2)`), `τ≤-1 X` is categorically
equivalent to a `0`-category (`-1 + 1 = 0`), and its equivalence core is `0`-truncated. -/
example :
    (∃ (D : SSet.{0}) (f : D ⟶ (truncatedObjects (-1) (nerve (Fin 2)) : SSet.{0})),
      IsNCategory 0 D ∧ SimplicialMap.IsCategoricalEquivalence f) ∧
    IsHomotopyTruncated 0
      (equivalenceCore (truncatedObjects (-1) (nerve (Fin 2)) : SSet.{0}) : SSet.{0}) := by
  have hEq := truncatedObjects_exists_categoricalEquivalence_isNCategory
    (X := nerve (Fin 2)) (n := -1) (by omega)
  have hCore := isHomotopyTruncated_equivalenceCore_truncatedObjects
    (X := nerve (Fin 2)) (n := -1) (by omega)
  simpa only [show (-1 : ℤ) + 1 = 0 by norm_num] using And.intro hEq hCore

end HigherToposTheory.Examples.DiscreteEssentialImageLevelShift

module

public import HigherToposTheory.Chapter6.LocalicPresheafCharacterization
public import HigherToposTheory.Chapter6.TruncatedGeneratorLocality

import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter6.LocalicAlgebraicComparison
import HigherToposTheory.Chapter6.TopologicalLocalizations
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# HTT Lemma 6.4.5.6: Restriction equivalence for sheaves on a small `n`-category

Formalization of [HTT Lemma 6.4.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=673)
(April 9, 2017, printed pp. 655–656, PDF pp. 673–674) in full generality, for every finite
`n : ℕ`, every small `n`-category `C` which admits finite limits and is equipped with a
Grothendieck topology `J`, and every ∞-topos `Y`.

Note on the printed proof (source erratum, Hub `#3577`): the last line of the printed proof writes
`Shv≤n−1(Y)` where the intended target is `Shv≤n−1(C)`, matching the upper-right corner of the
printed commutative square. The statement of Lemma 6.4.5.6 is unaffected.

## Main results

1. **Truncation equivalence for `Shv(C)`** (for any site `(C, J)` without subcanonicality):
   - `isTruncatedObject_sheavesOnSite_iff_val`: a sheaf `A ∈ Shv(C)` is `k`-truncated in `Shv(C)`
     if and only if its underlying presheaf is `k`-truncated in `P(C)`.
   - `truncatedSheavesInPresheaves`: the full subcategory `Shv(C) ∩ P≤k(C)` of `P≤k(C)` spanned
     by `J`-sheaves.
   - `truncatedObjects_sheavesOnSite_iso_truncatedSheavesInPresheaves`: canonical isomorphism
     `τ≤k Shv(C) ≅ Shv(C) ∩ P≤k(C)` compatible with the inclusions into `P(C)`.

2. **The printed commutative square of HTT Lemma 6.4.5.6**:
   - `sheafGeometricInclusion` and `truncatedSheafGeometricInclusion`: the vertical inclusions of
     full subcategories `Fun_*(Y, Shv(C)) ⟶ Fun_*(Y, P(C))` and
     `Fun_*(τ≤k Y, τ≤k Shv(C)) ⟶ Fun_*(τ≤k Y, τ≤k P(C))`, proved monic and fully faithful.
   - `sheafTruncationRestriction_square`: commutativity of the printed square with
     `truncationRestriction`.
   - `isGeometricPushforward_factors_sheavesOnSite_iff_truncated`: a geometric morphism
     `f_* : Y ⟶ P(C)` factors through `Shv(C)` as a geometric morphism iff its restriction to
     `τ≤n-1 Y` takes values in `Shv(C)` (bridging directly to
     `GrothendieckSiteSheaves.exists_rightAdjoint_factor_of_truncated_isSheaf`).

3. **HTT Lemma 6.4.5.6 — full equivalence `θ`** (all models and universes):
   - `sheafTruncationRestriction_categoricalEquivalences`: for `SiteSheaves.sheavesOnSite J` in
     `SSet.{u + 1}`, restriction
     `θ : Fun_*(Y, Shv(C)) ⟶ Fun_*(τ≤n-1 Y, Shv≤n-1(C))` is a categorical equivalence.
   - `siteSheaves_truncationRestriction_categoricalEquivalences`: the same for `siteSheaves J`.
   - `sheafIntersectionRestriction` and `sheafIntersectionRestriction_categoricalEquivalences`:
     the same with target `Fun_*(τ≤n-1 Y, Shv(C) ∩ P≤n-1(C))`.
   - `ambientSiteSheaves`, `isLocalic_ambientSiteSheaves`, `LocalicSheafRestrictionEquivalence`,
     and `localicSheafRestrictionEquivalence`: arbitrary ambient-universe `{u, v}` form matching
     `LocalicRestrictionEquivalence.{u, v} n` (HTT Lemma 6.4.5.5).

4. **Dual left-exact left-adjoint form (via HTT Proposition 5.2.6.2)**:
   - `categoricalEquivalences_resLeft_of_resRight` and
     `categoricalEquivalences_leftExactRestriction_of_truncationRestriction`: the converse to
     `categoricalEquivalences_truncationRestriction_of_leftExactRestriction`.
   - `sheafLeftExactRestriction_categoricalEquivalences` and
     `ambientSiteSheaves_leftExactRestriction_categoricalEquivalences`: restriction of left exact
     left adjoints `Fun^{lex, L}(Shv(C), Y) ⟶ Fun^{lex, L}(Shv≤n-1(C), τ≤n-1 Y)` is a categorical
     equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.AdjointFunctorCategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Small helpers -/

private theorem isFullyFaithful_comp_sheaf {A B D : SSet.{w}} {f : A ⟶ B} {g : B ⟶ D}
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hf hg ⊢
  intro x y
  let : IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl) := hf x y
  let : IsIso (homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) :=
    hg _ _
  change IsIso (homotopyHomMap (f ≫ g) (x := x) (y := y) rfl rfl)
  rw [← homotopyHomMap_comp f g _ rfl (x := x) (y := y) rfl rfl rfl rfl rfl rfl]
  infer_instance

private theorem isFullyFaithful_of_comp_sheaf {A B D : SSet.{w}} {f : A ⟶ B} {g : B ⟶ D}
    (hfg : SimplicialMap.IsFullyFaithful (f ≫ g)) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful f := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hfg hg ⊢
  intro x y
  change IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl)
  let : IsIso (homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) :=
    hg _ _
  have h : IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl ≫
      homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) := by
    rw [homotopyHomMap_comp f g _ rfl (x := x) (y := y) rfl rfl rfl rfl rfl rfl]
    exact hfg x y
  exact (isIso_comp_right_iff _ _).1 h

/-- `presheaves C` admits finite limits. -/
theorem admitsFiniteColimits_op_printedPresheaves (C : SSet.{u}) :
    AdmitsFiniteColimits (presheaves C).op :=
  admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 (presheaves_hasFiniteLimits C)

/-! ### Section 1: Finite limits, geometric inclusion, and truncation of `Shv(C)` -/

section SiteModels

variable {C : SSet.{u}} [C.Quasicategory]

/-- `siteSheaves J` admits finite limits (as an ∞-topos). -/
theorem admitsFiniteColimits_op_siteSheaves (J : InfinityGrothendieckTopology C) :
    AdmitsFiniteColimits (siteSheaves J : SSet.{u + 1}).op :=
  (isInfinityTopos_siteSheaves J).admitsFiniteColimits_op

/-- `SiteSheaves.sheavesOnSite J` is an ∞-topos. -/
theorem isInfinityTopos_sheavesOnSite (J : InfinityGrothendieckTopology C) :
    IsInfinityTopos.{u, u + 1} (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) := by
  rw [← siteSheaves_eq_sheavesOnSite J]
  exact isInfinityTopos_siteSheaves J

/-- `SiteSheaves.sheavesOnSite J` admits finite limits (as an ∞-topos). -/
theorem admitsFiniteColimits_op_sheavesOnSite (J : InfinityGrothendieckTopology C) :
    AdmitsFiniteColimits (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).op :=
  (isInfinityTopos_sheavesOnSite J).admitsFiniteColimits_op

/-- The inclusion `siteSheaves J ⟶ presheaves C` is a geometric pushforward (admits a left exact
sheafification left adjoint). -/
theorem isGeometricPushforward_siteSheaves_ι (J : InfinityGrothendieckTopology C) :
    IsGeometricPushforward (siteSheaves J).ι := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let : (siteSheaves J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hAdj, hSat⟩ := isTopologicalReflectiveSubcategory_siteSheaves J
  have hTop : IsTopologicalLocalization.{u + 1, u} L :=
    ⟨⟨(siteSheaves J).ι, hAdj, isFullyFaithful_fullSubcategory_ι _⟩, hSat⟩
  have hLex : IsLeftExact L :=
    isLeftExact_of_isTopologicalLocalization L
      (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
        (admitsFiniteColimits_op_printedPresheaves C)) hTop
  exact ⟨L, hAdj, hLex⟩

/-- The inclusion `SiteSheaves.sheavesOnSite J ⟶ presheaves C` is a geometric pushforward. -/
theorem isGeometricPushforward_sheavesOnSite_ι (J : InfinityGrothendieckTopology C) :
    IsGeometricPushforward (SiteSheaves.sheavesOnSite J).ι := by
  have key : ∀ S₁ S₂ : (presheaves C).Subcomplex, S₁ = S₂ →
      IsGeometricPushforward S₁.ι → IsGeometricPushforward S₂.ι := by
    rintro S _ rfl h
    exact h
  exact key _ _ (siteSheaves_eq_sheavesOnSite J) (isGeometricPushforward_siteSheaves_ι J)

/-- For any Grothendieck topology `J` on any small ∞-category `C` (without assuming `J`
subcanonical), a sheaf `A ∈ Shv(C)` is `k`-truncated in `Shv(C)` if and only if its underlying
presheaf `A.val` is `k`-truncated in `P(C)`. -/
theorem isTruncatedObject_sheavesOnSite_iff_val (J : InfinityGrothendieckTopology C)
    (A : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) _⦋0⦌) (k : ℤ) :
    letI : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).Quasicategory :=
      GrothendieckSiteSheaves.quasicategory_sheavesOnSite J
    IsTruncatedObject k A ↔ IsTruncatedObject k A.val := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).Quasicategory :=
    GrothendieckSiteSheaves.quasicategory_sheavesOnSite J
  constructor
  · intro hA
    exact (isGeometricPushforward_sheavesOnSite_ι J).isTruncatedObject_map
      (admitsFiniteColimits_op_sheavesOnSite J) k A hA
  · intro hAval
    exact LocalicAlgebraicComparison.isTruncatedObject_of_isFullyFaithful
      (GrothendieckSiteSheaves.isFullyFaithful_sheavesOnSite_ι J) hAval

/-- The full subcategory `Shv(C) ∩ P≤k(C)` of `P≤k(C)` spanned by `J`-sheaves
(HTT §6.4.1 / Lemma 6.4.5.6). -/
@[expose] def truncatedSheavesInPresheaves (k : ℤ) (J : InfinityGrothendieckTopology C) :
    (truncatedObjects k (presheaves C) : SSet.{u + 1}).Subcomplex :=
  fullSubcategory (truncatedObjects k (presheaves C) : SSet.{u + 1})
    (fun z ↦ GrothendieckSiteSheaves.IsSheaf J (HomotopyCategory.objEquiv z).val)

/-- `Shv(C) ∩ P≤k(C)` is a quasicategory. -/
theorem quasicategory_truncatedSheavesInPresheaves (k : ℤ) (J : InfinityGrothendieckTopology C) :
    (truncatedSheavesInPresheaves k J : SSet.{u + 1}).Quasicategory := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let : (truncatedObjects k (presheaves C) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  exact fullSubcategory_quasicategory _

private theorem range_truncatedObjectsMap_le_truncatedSheavesInPresheaves (k : ℤ)
    (J : InfinityGrothendieckTopology C) :
    let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
    let : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).Quasicategory :=
      GrothendieckSiteSheaves.quasicategory_sheavesOnSite J
    Subcomplex.range (truncatedObjectsMap (SiteSheaves.sheavesOnSite J).ι k
      ((isGeometricPushforward_sheavesOnSite_ι J).isTruncatedObject_map
        (admitsFiniteColimits_op_sheavesOnSite J) k)) ≤ truncatedSheavesInPresheaves k J := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).Quasicategory :=
    GrothendieckSiteSheaves.quasicategory_sheavesOnSite J
  let toP : (truncatedObjects k (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) : SSet.{u + 1}) ⟶
      (truncatedObjects k (presheaves C) : SSet.{u + 1}) :=
    truncatedObjectsMap (SiteSheaves.sheavesOnSite J).ι k
      ((isGeometricPushforward_sheavesOnSite_ι J).isTruncatedObject_map
        (admitsFiniteColimits_op_sheavesOnSite J) k)
  refine range_le_fullSubcategory_of_vertices _ toP fun x ↦ ?_
  have hVal : (toP.app (op ⦋0⦌) x).val = x.val.val := by
    change (toP ≫ (truncatedObjects k (presheaves C)).ι).app (op ⦋0⦌) x = _
    rw [truncatedObjectsMap_ι]
    rfl
  change GrothendieckSiteSheaves.IsSheaf J (toP.app (op ⦋0⦌) x).val
  rw [hVal]
  exact (GrothendieckSiteSheaves.mem_sheavesOnSite_iff_isSheaf J _).1 x.val.property

/-- Canonical isomorphism `τ≤k Shv(C) ≅ Shv(C) ∩ P≤k(C)` identifying the `(k)`-truncated objects
of `Shv(C)` with the `J`-sheaves inside `P≤k(C)`. -/
def truncatedObjects_sheavesOnSite_iso_truncatedSheavesInPresheaves (k : ℤ)
    (J : InfinityGrothendieckTopology C) :
    (truncatedObjects k (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) : SSet.{u + 1}) ≅
      (truncatedSheavesInPresheaves k J : SSet.{u + 1}) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).Quasicategory :=
    GrothendieckSiteSheaves.quasicategory_sheavesOnSite J
  let toP : (truncatedObjects k (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) : SSet.{u + 1}) ⟶
      (truncatedObjects k (presheaves C) : SSet.{u + 1}) :=
    truncatedObjectsMap (SiteSheaves.sheavesOnSite J).ι k
      ((isGeometricPushforward_sheavesOnSite_ι J).isTruncatedObject_map
        (admitsFiniteColimits_op_sheavesOnSite J) k)
  let hom : (truncatedObjects k (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) : SSet.{u + 1}) ⟶
      (truncatedSheavesInPresheaves k J : SSet.{u + 1}) :=
    Subcomplex.lift toP (range_truncatedObjectsMap_le_truncatedSheavesInPresheaves k J)
  let invToShv : (truncatedSheavesInPresheaves k J : SSet.{u + 1}) ⟶
      (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) :=
    Subcomplex.lift ((truncatedSheavesInPresheaves k J).ι ≫
        (truncatedObjects k (presheaves C)).ι) <|
      range_le_fullSubcategory_of_vertices _ _ fun x ↦
        (mem_fullSubcategory_obj_zero _ _).1 x.property
  let inv : (truncatedSheavesInPresheaves k J : SSet.{u + 1}) ⟶
      (truncatedObjects k (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) : SSet.{u + 1}) :=
    Subcomplex.lift invToShv <| range_le_fullSubcategory_of_vertices _ invToShv fun x ↦ by
      have hVal : (invToShv.app (op ⦋0⦌) x).val = x.val.val := by
        change (invToShv ≫ (SiteSheaves.sheavesOnSite J).ι).app (op ⦋0⦌) x = _
        rw [Subcomplex.lift_ι]
        rfl
      exact (isTruncatedObject_sheavesOnSite_iff_val J (invToShv.app (op ⦋0⦌) x) k).2
        (hVal.symm ▸ isTruncatedObject_val x.val)
  refine ⟨hom, inv, ?_, ?_⟩
  · apply (cancel_mono ((truncatedObjects k (SiteSheaves.sheavesOnSite J : SSet.{u + 1})).ι ≫
      (SiteSheaves.sheavesOnSite J).ι)).1
    calc
      (hom ≫ inv) ≫ (truncatedObjects k _).ι ≫ (SiteSheaves.sheavesOnSite J).ι
          = hom ≫ (inv ≫ (truncatedObjects k _).ι) ≫ (SiteSheaves.sheavesOnSite J).ι := by
        simp only [Category.assoc]
      _ = hom ≫ (truncatedSheavesInPresheaves k J).ι ≫ (truncatedObjects k (presheaves C)).ι := by
        rw [Subcomplex.lift_ι, Subcomplex.lift_ι]
      _ = (hom ≫ (truncatedSheavesInPresheaves k J).ι) ≫ (truncatedObjects k (presheaves C)).ι := by
        rw [Category.assoc]
      _ = toP ≫ (truncatedObjects k (presheaves C)).ι := by
        rw [Subcomplex.lift_ι]
      _ = (truncatedObjects k _).ι ≫ (SiteSheaves.sheavesOnSite J).ι := truncatedObjectsMap_ι _ _ _
      _ = 𝟙 _ ≫ (truncatedObjects k _).ι ≫ (SiteSheaves.sheavesOnSite J).ι := by
        rw [Category.id_comp]
  · apply (cancel_mono ((truncatedSheavesInPresheaves k J).ι ≫
      (truncatedObjects k (presheaves C)).ι)).1
    calc
      (inv ≫ hom) ≫ (truncatedSheavesInPresheaves k J).ι ≫
          (truncatedObjects k (presheaves C)).ι
          = inv ≫ (hom ≫ (truncatedSheavesInPresheaves k J).ι) ≫
              (truncatedObjects k (presheaves C)).ι := by
        simp only [Category.assoc]
      _ = inv ≫ toP ≫ (truncatedObjects k (presheaves C)).ι := by
        rw [Subcomplex.lift_ι]
      _ = inv ≫ (truncatedObjects k _).ι ≫ (SiteSheaves.sheavesOnSite J).ι := by
        rw [truncatedObjectsMap_ι]
      _ = (inv ≫ (truncatedObjects k _).ι) ≫ (SiteSheaves.sheavesOnSite J).ι := by
        rw [Category.assoc]
      _ = (truncatedSheavesInPresheaves k J).ι ≫ (truncatedObjects k (presheaves C)).ι := by
        rw [Subcomplex.lift_ι, Subcomplex.lift_ι]
      _ = 𝟙 _ ≫ (truncatedSheavesInPresheaves k J).ι ≫
          (truncatedObjects k (presheaves C)).ι := by
        rw [Category.id_comp]

/-- The isomorphism `τ≤k Shv(C) ≅ Shv(C) ∩ P≤k(C)` commutes with the inclusions into `P≤k(C)`. -/
theorem truncatedObjects_sheavesOnSite_iso_hom_ι (k : ℤ) (J : InfinityGrothendieckTopology C) :
    (truncatedObjects_sheavesOnSite_iso_truncatedSheavesInPresheaves k J).hom ≫
        (truncatedSheavesInPresheaves k J).ι =
      truncatedObjectsMap (SiteSheaves.sheavesOnSite J).ι k
        ((isGeometricPushforward_sheavesOnSite_ι J).isTruncatedObject_map
          (admitsFiniteColimits_op_sheavesOnSite J) k) :=
  Subcomplex.lift_ι _ (range_truncatedObjectsMap_le_truncatedSheavesInPresheaves k J)

end SiteModels

/-! ### Section 2: The printed commutative square of HTT Lemma 6.4.5.6 -/

section PrintedSquare

variable {C : SSet.{u}} [C.Quasicategory]

/-- Left vertical arrow of the printed square in HTT Lemma 6.4.5.6: postcomposition with the
inclusion `Shv(C) ⊆ P(C)` on geometric morphisms,
`Fun_*(Y, Shv(C)) ⟶ Fun_*(Y, P(C))`. -/
def sheafGeometricInclusion (Y : SSet.{u + 1}) (J : InfinityGrothendieckTopology C) :
    (geometricMorphisms Y (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) : SSet.{u + 1}) ⟶
      (geometricMorphisms Y (presheaves C) : SSet.{u + 1}) :=
  Subcomplex.lift ((geometricMorphisms Y _).ι ≫ (ihom Y).map (SiteSheaves.sheavesOnSite J).ι) <|
    range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      have hx := isGeometricPushforward_vertex x
      change IsGeometricPushforward ((functionSpaceVertexEquiv Y (presheaves C)).symm
        (((ihom Y).map (SiteSheaves.sheavesOnSite J).ι).app (op ⦋0⦌) x.val))
      rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Y _) x.val,
        functionSpaceVertexEquiv_post, Equiv.symm_apply_apply]
      exact hx.comp (isGeometricPushforward_sheavesOnSite_ι J)

theorem sheafGeometricInclusion_ι (Y : SSet.{u + 1}) (J : InfinityGrothendieckTopology C) :
    sheafGeometricInclusion Y J ≫ (geometricMorphisms Y (presheaves C)).ι =
      (geometricMorphisms Y (SiteSheaves.sheavesOnSite J : SSet.{u + 1})).ι ≫
        (ihom Y).map (SiteSheaves.sheavesOnSite J).ι :=
  Subcomplex.lift_ι _ _

/-- Right vertical arrow of the printed square in HTT Lemma 6.4.5.6: postcomposition with the
restricted inclusion `τ≤k Shv(C) ⊆ τ≤k P(C)` on geometric morphisms,
`Fun_*(τ≤k Y, τ≤k Shv(C)) ⟶ Fun_*(τ≤k Y, τ≤k P(C))`. -/
def truncatedSheafGeometricInclusion (Y : SSet.{u + 1}) (k : ℤ)
    (J : InfinityGrothendieckTopology C) :
    (geometricMorphisms (truncatedObjects k Y : SSet.{u + 1})
        (truncatedObjects k (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) : SSet.{u + 1}) :
          SSet.{u + 1}) ⟶
      (geometricMorphisms (truncatedObjects k Y : SSet.{u + 1})
        (truncatedObjects k (presheaves C) : SSet.{u + 1}) : SSet.{u + 1}) :=
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).Quasicategory :=
    GrothendieckSiteSheaves.quasicategory_sheavesOnSite J
  let Rk := truncatedObjectsMap (SiteSheaves.sheavesOnSite J).ι k
    ((isGeometricPushforward_sheavesOnSite_ι J).isTruncatedObject_map
      (admitsFiniteColimits_op_sheavesOnSite J) k)
  have hRk : IsGeometricPushforward Rk :=
    (isGeometricPushforward_sheavesOnSite_ι J).restrict_truncatedObjects
      (admitsFiniteColimits_op_sheavesOnSite J) (admitsFiniteColimits_op_printedPresheaves C) k
  Subcomplex.lift ((geometricMorphisms _ _).ι ≫ (ihom _).map Rk) <|
    range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      have hx := isGeometricPushforward_vertex x
      change IsGeometricPushforward ((functionSpaceVertexEquiv _ _).symm
        (((ihom _).map Rk).app (op ⦋0⦌) x.val))
      rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv _ _) x.val,
        functionSpaceVertexEquiv_post, Equiv.symm_apply_apply]
      exact hx.comp hRk

theorem truncatedSheafGeometricInclusion_ι (Y : SSet.{u + 1}) (k : ℤ)
    (J : InfinityGrothendieckTopology C) :
    truncatedSheafGeometricInclusion Y k J ≫ (geometricMorphisms _ _).ι =
      (geometricMorphisms _ _).ι ≫
        (ihom (truncatedObjects k Y : SSet.{u + 1})).map
          (truncatedObjectsMap (SiteSheaves.sheavesOnSite J).ι k
            ((isGeometricPushforward_sheavesOnSite_ι J).isTruncatedObject_map
              (admitsFiniteColimits_op_sheavesOnSite J) k)) :=
  Subcomplex.lift_ι _ _

/-- The left vertical arrow `Fun_*(Y, Shv(C)) ⟶ Fun_*(Y, P(C))` is fully faithful. -/
theorem isFullyFaithful_sheafGeometricInclusion (Y : SSet.{u + 1})
    (J : InfinityGrothendieckTopology C) :
    SimplicialMap.IsFullyFaithful (sheafGeometricInclusion Y J) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).Quasicategory :=
    GrothendieckSiteSheaves.quasicategory_sheavesOnSite J
  let : ((ihom Y).obj (SiteSheaves.sheavesOnSite J : SSet.{u + 1})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom Y).obj (presheaves C)).Quasicategory := functorSimplicialSet_quasicategory _ _
  apply isFullyFaithful_of_comp_sheaf (g := (geometricMorphisms Y (presheaves C)).ι)
  · rw [sheafGeometricInclusion_ι]
    exact isFullyFaithful_comp_sheaf (isFullyFaithful_fullSubcategory_ι _)
      (FilteredDiagonalBaseChange.isFullyFaithful_ihom_map
        (GrothendieckSiteSheaves.isFullyFaithful_sheavesOnSite_ι J))
  · exact isFullyFaithful_fullSubcategory_ι _

/-- The left vertical arrow `Fun_*(Y, Shv(C)) ⟶ Fun_*(Y, P(C))` is a monomorphism. -/
theorem mono_sheafGeometricInclusion (Y : SSet.{u + 1}) (J : InfinityGrothendieckTopology C) :
    Mono (sheafGeometricInclusion Y J) := by
  have hComp : Mono (sheafGeometricInclusion Y J ≫ (geometricMorphisms Y (presheaves C)).ι) := by
    rw [sheafGeometricInclusion_ι]
    exact mono_comp _ _
  exact mono_of_mono (sheafGeometricInclusion Y J) (geometricMorphisms Y (presheaves C)).ι

/-- The right vertical arrow `Fun_*(τ≤k Y, τ≤k Shv(C)) ⟶ Fun_*(τ≤k Y, τ≤k P(C))` is fully
faithful. -/
theorem isFullyFaithful_truncatedSheafGeometricInclusion (Y : SSet.{u + 1}) (k : ℤ)
    (J : InfinityGrothendieckTopology C) :
    SimplicialMap.IsFullyFaithful (truncatedSheafGeometricInclusion Y k J) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).Quasicategory :=
    GrothendieckSiteSheaves.quasicategory_sheavesOnSite J
  let : (truncatedObjects k (presheaves C) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (truncatedObjects k (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : ((ihom (truncatedObjects k Y : SSet.{u + 1})).obj
      (truncatedObjects k (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) : SSet.{u + 1})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (truncatedObjects k Y : SSet.{u + 1})).obj
      (truncatedObjects k (presheaves C) : SSet.{u + 1})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hRkff : SimplicialMap.IsFullyFaithful (truncatedObjectsMap (SiteSheaves.sheavesOnSite J).ι k
      ((isGeometricPushforward_sheavesOnSite_ι J).isTruncatedObject_map
        (admitsFiniteColimits_op_sheavesOnSite J) k)) :=
    isFullyFaithful_restrict_fullSubcategories
      (GrothendieckSiteSheaves.isFullyFaithful_sheavesOnSite_ι J) (truncatedObjectsMap_ι _ k _)
  apply isFullyFaithful_of_comp_sheaf (g := (geometricMorphisms _ _).ι)
  · rw [truncatedSheafGeometricInclusion_ι]
    exact isFullyFaithful_comp_sheaf (isFullyFaithful_fullSubcategory_ι _)
      (FilteredDiagonalBaseChange.isFullyFaithful_ihom_map hRkff)
  · exact isFullyFaithful_fullSubcategory_ι _

/-- The right vertical arrow `Fun_*(τ≤k Y, τ≤k Shv(C)) ⟶ Fun_*(τ≤k Y, τ≤k P(C))` is a
monomorphism. -/
theorem mono_truncatedSheafGeometricInclusion (Y : SSet.{u + 1}) (k : ℤ)
    (J : InfinityGrothendieckTopology C) :
    Mono (truncatedSheafGeometricInclusion Y k J) := by
  have hComp : Mono (truncatedSheafGeometricInclusion Y k J ≫ (geometricMorphisms _ _).ι) := by
    rw [truncatedSheafGeometricInclusion_ι]
    have hMonoRk : Mono (truncatedObjectsMap (SiteSheaves.sheavesOnSite J).ι k
        ((isGeometricPushforward_sheavesOnSite_ι J).isTruncatedObject_map
          (admitsFiniteColimits_op_sheavesOnSite J) k)) := by
      have : Mono (truncatedObjectsMap (SiteSheaves.sheavesOnSite J).ι k
          ((isGeometricPushforward_sheavesOnSite_ι J).isTruncatedObject_map
            (admitsFiniteColimits_op_sheavesOnSite J) k) ≫
            (truncatedObjects k (presheaves C)).ι) := by
        rw [truncatedObjectsMap_ι]
        exact mono_comp _ _
      exact mono_of_mono _ (truncatedObjects k (presheaves C)).ι
    exact mono_comp _ _
  exact mono_of_mono (truncatedSheafGeometricInclusion Y k J) (geometricMorphisms _ _).ι

/-- **The commutative square of HTT Lemma 6.4.5.6**:
```
  Fun_*(Y, Shv(C))          ---θ--->  Fun_*(τ≤k Y, τ≤k Shv(C))
         |                                      |
         v                                      v
  Fun_*(Y, P(C))            ---θ'-->  Fun_*(τ≤k Y, τ≤k P(C))
```
commutes strictly as morphisms of simplicial sets. -/
theorem sheafTruncationRestriction_square {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : AdmitsFiniteColimits Y.op) (k : ℤ) (J : InfinityGrothendieckTopology C) :
    letI : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
    letI : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).Quasicategory :=
      GrothendieckSiteSheaves.quasicategory_sheavesOnSite J
    truncationRestriction hY (admitsFiniteColimits_op_sheavesOnSite J) k ≫
        truncatedSheafGeometricInclusion Y k J =
      sheafGeometricInclusion Y J ≫
        truncationRestriction hY (admitsFiniteColimits_op_printedPresheaves C) k := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).Quasicategory :=
    GrothendieckSiteSheaves.quasicategory_sheavesOnSite J
  apply (cancel_mono ((geometricMorphisms _ _).ι ≫
    (ihom (truncatedObjects k Y : SSet.{u + 1})).map (truncatedObjects k (presheaves C)).ι)).1
  calc
    (truncationRestriction hY (admitsFiniteColimits_op_sheavesOnSite J) k ≫
        truncatedSheafGeometricInclusion Y k J) ≫
          (geometricMorphisms _ _).ι ≫ (ihom _).map (truncatedObjects k (presheaves C)).ι
        = truncationRestriction hY (admitsFiniteColimits_op_sheavesOnSite J) k ≫
            (truncatedSheafGeometricInclusion Y k J ≫ (geometricMorphisms _ _).ι) ≫
              (ihom _).map (truncatedObjects k (presheaves C)).ι := by
      simp only [Category.assoc]
    _ = truncationRestriction hY (admitsFiniteColimits_op_sheavesOnSite J) k ≫
          (geometricMorphisms _ _).ι ≫
            (ihom _).map (truncatedObjectsMap (SiteSheaves.sheavesOnSite J).ι k
              ((isGeometricPushforward_sheavesOnSite_ι J).isTruncatedObject_map
                (admitsFiniteColimits_op_sheavesOnSite J) k) ≫
                  (truncatedObjects k (presheaves C)).ι) := by
      rw [truncatedSheafGeometricInclusion_ι, Category.assoc, ← Functor.map_comp]
    _ = truncationRestriction hY (admitsFiniteColimits_op_sheavesOnSite J) k ≫
          (geometricMorphisms _ _).ι ≫
            (ihom _).map ((truncatedObjects k (SiteSheaves.sheavesOnSite J : SSet.{u + 1})).ι ≫
              (SiteSheaves.sheavesOnSite J).ι) := by
      rw [truncatedObjectsMap_ι]
    _ = (truncationRestriction hY (admitsFiniteColimits_op_sheavesOnSite J) k ≫
          (geometricMorphisms _ _).ι ≫
            (ihom _).map (truncatedObjects k (SiteSheaves.sheavesOnSite J : SSet.{u + 1})).ι) ≫
          (ihom _).map (SiteSheaves.sheavesOnSite J).ι := by
      rw [Functor.map_comp, Category.assoc, Category.assoc]
    _ = (geometricMorphisms Y _).ι ≫ (pre (truncatedObjects k Y).ι).app _ ≫
          (ihom _).map (SiteSheaves.sheavesOnSite J).ι := by
      rw [truncationRestriction_ι_map, Category.assoc]
    _ = (geometricMorphisms Y _).ι ≫ (ihom Y).map (SiteSheaves.sheavesOnSite J).ι ≫
          (pre (truncatedObjects k Y).ι).app (presheaves C) := by
      rw [(pre (truncatedObjects k Y).ι).naturality (SiteSheaves.sheavesOnSite J).ι]
    _ = (sheafGeometricInclusion Y J ≫ (geometricMorphisms Y (presheaves C)).ι) ≫
          (pre (truncatedObjects k Y).ι).app (presheaves C) := by
      rw [sheafGeometricInclusion_ι, Category.assoc]
    _ = (sheafGeometricInclusion Y J ≫
          truncationRestriction hY (admitsFiniteColimits_op_printedPresheaves C) k) ≫
            (geometricMorphisms _ _).ι ≫ (ihom _).map (truncatedObjects k (presheaves C)).ι := by
      rw [Category.assoc, ← truncationRestriction_ι_map, Category.assoc]

/-- **Sheaf-factorization criterion in HTT Lemma 6.4.5.6** (bridging directly to
`GrothendieckSiteSheaves.exists_rightAdjoint_factor_of_truncated_isSheaf`): for a small
`n`-category `C` with topology `J`, an ∞-category `Y` with finite limits, and a geometric
pushforward `g : Y ⟶ P(C)`, `g` factors through `Shv(C)` as a geometric pushforward if and only if
`g` carries every `(n - 1)`-truncated object of `Y` to a `J`-sheaf. -/
theorem isGeometricPushforward_factors_sheavesOnSite_iff_truncated {n : ℕ}
    (hC : IsNCategory (n : ℤ) C) (J : InfinityGrothendieckTopology C)
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : AdmitsFiniteColimits Y.op)
    {g : Y ⟶ presheaves C} (hg : IsGeometricPushforward g) :
    (∃ r : Y ⟶ (SiteSheaves.sheavesOnSite J : SSet.{u + 1}),
        r ≫ (SiteSheaves.sheavesOnSite J).ι = g ∧ IsGeometricPushforward r) ↔
      ∀ y : Y _⦋0⦌, IsTruncatedObject ((n : ℤ) - 1) y →
        GrothendieckSiteSheaves.IsSheaf J (g.app (op ⦋0⦌) y) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).Quasicategory :=
    GrothendieckSiteSheaves.quasicategory_sheavesOnSite J
  constructor
  · rintro ⟨r, hr, -⟩ y -
    rw [← hr]
    exact (GrothendieckSiteSheaves.mem_sheavesOnSite_iff_isSheaf J _).1 (r.app (op ⦋0⦌) y).property
  · intro hTrunc
    obtain ⟨f, hAdj, hfLex⟩ := hg
    obtain ⟨r, hr⟩ := GrothendieckSiteSheaves.exists_rightAdjoint_factor_of_truncated_isSheaf
      (Int.natCast_nonneg n) hC J hAdj hfLex hY hTrunc
    -- Restrict the adjunction `f ⊣ g` along the full subcategory `Shv(C) ⊆ P(C)` and `⊤_Y ≅ Y`.
    let topY := fullSubcategory Y (⊤ : ObjectProperty Y.HomotopyCategory)
    let : (topY : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    have htopIso : IsIso topY.ι := by
      have htop : topY = ⊤ := le_antisymm le_top (fun _ _ _ _ ↦ trivial)
      have key : ∀ S : Y.Subcomplex, S = ⊤ → IsIso S.ι := by
        rintro S rfl
        exact (inferInstance : IsIso (Subcomplex.topIso Y).hom)
      exact key _ htop
    have hAdj' : IsQuasicategoryLeftAdjoint
        ((SiteSheaves.sheavesOnSite J).ι ≫ f ≫ inv topY.ι) (topY.ι ≫ r) :=
      hAdj.restrict_fullSubcategories
        (by
          change ((SiteSheaves.sheavesOnSite J).ι ≫ f ≫ inv topY.ι) ≫ topY.ι =
            (SiteSheaves.sheavesOnSite J).ι ≫ f
          simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id])
        (by
          change (topY.ι ≫ r) ≫ (SiteSheaves.sheavesOnSite J).ι = topY.ι ≫ g
          rw [Category.assoc, hr])
    have hAdjR : IsQuasicategoryLeftAdjoint ((SiteSheaves.sheavesOnSite J).ι ≫ f) r :=
      IsQuasicategoryLeftAdjoint.of_endpointIso hAdj' (Iso.refl _) (asIso topY.ι).symm
        (by simp) (by simp)
    have hLexι : IsLeftExact (SiteSheaves.sheavesOnSite J).ι :=
      (isLeftExact_iff_preservesFiniteLimitDiagrams (admitsFiniteColimits_op_sheavesOnSite J) _).2
        fun _ _ q hq ↦ (isGeometricPushforward_sheavesOnSite_ι J).choose_spec.1.isLimitDiagram_comp
          q hq
    exact ⟨r, hr, ⟨(SiteSheaves.sheavesOnSite J).ι ≫ f, hAdjR, hLexι.comp hfLex⟩⟩

end PrintedSquare

/-! ### Section 3: HTT Lemma 6.4.5.6 — full equivalence `θ` -/

section SheafEquivalence

variable {C : SSet.{u}} [C.Quasicategory]

/-- **HTT Lemma 6.4.5.6** (for `SiteSheaves.sheavesOnSite J`). Let `C` be a small `n`-category
which admits finite limits and is equipped with a Grothendieck topology `J`, and let `Y` be an
∞-topos. Then the restriction map
`θ : Fun_*(Y, Shv(C)) ⟶ Fun_*(τ≤n-1 Y, Shv≤n-1(C))`
is an equivalence of ∞-categories. -/
theorem sheafTruncationRestriction_categoricalEquivalences {n : ℕ}
    (hC : IsNCategory (n : ℤ) C) (hCfin : AdmitsFiniteColimits C.op)
    (J : InfinityGrothendieckTopology C)
    {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y) :
    letI : Y.Quasicategory := hY.quasicategory
    letI : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).Quasicategory :=
      GrothendieckSiteSheaves.quasicategory_sheavesOnSite J
    categoricalEquivalences (truncationRestriction hY.admitsFiniteColimits_op
      (admitsFiniteColimits_op_sheavesOnSite J) ((n : ℤ) - 1)) :=
  (isLocalic_sheavesOnSite hC hCfin J).2 Y hY

/-- **HTT Lemma 6.4.5.6** (for `siteSheaves J`). -/
theorem siteSheaves_truncationRestriction_categoricalEquivalences {n : ℕ}
    (hC : IsNCategory (n : ℤ) C) (hCfin : AdmitsFiniteColimits C.op)
    (J : InfinityGrothendieckTopology C)
    {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y) :
    letI : Y.Quasicategory := hY.quasicategory
    letI : (siteSheaves J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    categoricalEquivalences (truncationRestriction hY.admitsFiniteColimits_op
      (admitsFiniteColimits_op_siteSheaves J) ((n : ℤ) - 1)) :=
  (isLocalic_siteSheaves hC hCfin J).2 Y hY

/-- Restriction map `Fun_*(Y, Shv(C)) ⟶ Fun_*(τ≤k Y, Shv(C) ∩ P≤k(C))` into the intersection model
of `Shv≤k(C)`. -/
def sheafIntersectionRestriction {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : AdmitsFiniteColimits Y.op) (k : ℤ) (J : InfinityGrothendieckTopology C) :
    (geometricMorphisms Y (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) : SSet.{u + 1}) ⟶
      (geometricMorphisms (truncatedObjects k Y : SSet.{u + 1})
        (truncatedSheavesInPresheaves k J : SSet.{u + 1}) : SSet.{u + 1}) :=
  let : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).Quasicategory :=
    GrothendieckSiteSheaves.quasicategory_sheavesOnSite J
  let : (truncatedObjects k (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (truncatedSheavesInPresheaves k J : SSet.{u + 1}).Quasicategory :=
    quasicategory_truncatedSheavesInPresheaves k J
  truncationRestriction hY (admitsFiniteColimits_op_sheavesOnSite J) k ≫
    geometricPostcomp (truncatedObjects_sheavesOnSite_iso_truncatedSheavesInPresheaves k J).hom
      (categoricalEquivalences.of_isIso _)

/-- **HTT Lemma 6.4.5.6** with target `Fun_*(τ≤n-1 Y, Shv(C) ∩ P≤n-1(C))`. -/
theorem sheafIntersectionRestriction_categoricalEquivalences {n : ℕ}
    (hC : IsNCategory (n : ℤ) C) (hCfin : AdmitsFiniteColimits C.op)
    (J : InfinityGrothendieckTopology C)
    {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y) :
    letI : Y.Quasicategory := hY.quasicategory
    categoricalEquivalences
      (sheafIntersectionRestriction hY.admitsFiniteColimits_op ((n : ℤ) - 1) J) := by
  let : Y.Quasicategory := hY.quasicategory
  let : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).Quasicategory :=
    GrothendieckSiteSheaves.quasicategory_sheavesOnSite J
  let : (truncatedObjects ((n : ℤ) - 1) (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (truncatedSheavesInPresheaves ((n : ℤ) - 1) J : SSet.{u + 1}).Quasicategory :=
    quasicategory_truncatedSheavesInPresheaves ((n : ℤ) - 1) J
  have hPost : IsIso (geometricPostcomp
      (A := (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}))
      (truncatedObjects_sheavesOnSite_iso_truncatedSheavesInPresheaves ((n : ℤ) - 1) J).hom
      (categoricalEquivalences.of_isIso _)) :=
    isIso_geometricPostcomp _ _
  exact categoricalEquivalences.comp_mem _ _
    (sheafTruncationRestriction_categoricalEquivalences hC hCfin J hY)
    (categoricalEquivalences.of_isIso _)

/-! #### Arbitrary ambient universe `{u, v}` form (matching `LocalicRestrictionEquivalence.{u, v}`) -/

/-- Sheaves on `(C, J)` lifted to an arbitrary ambient universe `max (u + 1) v` via
`PresheafAmbient.ambientLift.{u, v}`, matching `PresheafAmbient.presheaves.{u, v} C`. -/
@[expose] def ambientSiteSheaves (J : InfinityGrothendieckTopology C) : SSet.{max (u + 1) v} :=
  PresheafAmbient.ambientLift.{u, v}.obj (siteSheaves J : SSet.{u + 1})

theorem quasicategory_ambientSiteSheaves (J : InfinityGrothendieckTopology C) :
    (ambientSiteSheaves.{u, v} J).Quasicategory := by
  let : (siteSheaves J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  exact (quasicategory_ulift_iff _).2 inferInstance

/-- `ambientSiteSheaves.{u, v} J` is an ∞-topos in `SSet.{max (u + 1) v}`. -/
theorem isInfinityTopos_ambientSiteSheaves (J : InfinityGrothendieckTopology C) :
    IsInfinityTopos.{u, v} (ambientSiteSheaves.{u, v} J) := by
  let : (siteSheaves J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (ambientSiteSheaves.{u, v} J).Quasicategory := quasicategory_ambientSiteSheaves.{u, v} J
  obtain ⟨LJ, hLJAdj, hLJSat⟩ := isTopologicalReflectiveSubcategory_siteSheaves J
  have hLJTop : IsTopologicalLocalization.{u + 1, u} LJ :=
    ⟨⟨(siteSheaves J).ι, hLJAdj, isFullyFaithful_fullSubcategory_ι _⟩, hLJSat⟩
  exact isInfinityTopos_of_isTopologicalLocalization_presheaves
    (isTopologicalLocalization_ambientLift_presheaves.{u, v} hLJTop)

/-- `ambientSiteSheaves.{u, v} J` is `n`-localic in arbitrary ambient universe `max (u + 1) v`. -/
theorem isLocalic_ambientSiteSheaves {n : ℕ} (hC : IsNCategory (n : ℤ) C)
    (hCfin : AdmitsFiniteColimits C.op) (J : InfinityGrothendieckTopology C) :
    IsLocalic.{u, v} n (ambientSiteSheaves.{u, v} J) := by
  let : (siteSheaves J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (ambientSiteSheaves.{u, v} J).Quasicategory := quasicategory_ambientSiteSheaves.{u, v} J
  obtain ⟨LJ, hLJAdj, hLJSat⟩ := isTopologicalReflectiveSubcategory_siteSheaves J
  have hLJTop : IsTopologicalLocalization.{u + 1, u} LJ :=
    ⟨⟨(siteSheaves J).ι, hLJAdj, isFullyFaithful_fullSubcategory_ι _⟩, hLJSat⟩
  exact isLocalic_of_isTopologicalLocalization_presheaves hC hCfin
    (isTopologicalLocalization_ambientLift_presheaves.{u, v} hLJTop)

/-- **The statement of HTT Lemma 6.4.5.6 in arbitrary universes `{u, v}`**, directly mirroring
`LocalicRestrictionEquivalence.{u, v} n` (HTT Lemma 6.4.5.5): for a small `n`-category `C`
admitting finite limits, a Grothendieck topology `J` on `C`, and any ∞-topos `Y` in
`SSet.{max (u + 1) v}`, restriction
`Fun_*(Y, Shv(C)) ⟶ Fun_*(τ≤n-1 Y, Shv≤n-1(C))` is a categorical equivalence. -/
@[expose] def LocalicSheafRestrictionEquivalence (n : ℕ) : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory], IsNCategory (n : ℤ) C → AdmitsFiniteColimits C.op →
    ∀ (J : InfinityGrothendieckTopology C)
      (Y : SSet.{max (u + 1) v}) (hY : IsInfinityTopos.{u, v} Y),
      letI : Y.Quasicategory := hY.quasicategory
      letI : (ambientSiteSheaves.{u, v} J).Quasicategory :=
        quasicategory_ambientSiteSheaves.{u, v} J
      categoricalEquivalences (truncationRestriction hY.admitsFiniteColimits_op
        (isInfinityTopos_ambientSiteSheaves.{u, v} J).admitsFiniteColimits_op ((n : ℤ) - 1))

/-- **HTT Lemma 6.4.5.6 unconditionally in all universes `{u, v}`.** -/
theorem localicSheafRestrictionEquivalence (n : ℕ) :
    LocalicSheafRestrictionEquivalence.{u, v} n :=
  fun _ _ hC hCfin J Y hY ↦ (isLocalic_ambientSiteSheaves.{u, v} hC hCfin J).2 Y hY

end SheafEquivalence

/-! ### Section 4: Dual left-exact left-adjoint form of HTT Lemma 6.4.5.6 -/

section LeftAdjointForm

/-- **Converse to `categoricalEquivalences_resRight_of_resLeft`** (HTT Proposition 5.2.6.2):
restriction of left adjoints is a categorical equivalence if restriction of right adjoints is. -/
theorem categoricalEquivalences_resLeft_of_resRight {C D : SSet.{w}} [C.Quasicategory]
    [D.Quasicategory] {V : ObjectProperty C.HomotopyCategory}
    {W : ObjectProperty D.HomotopyCategory}
    {Φ : (C ⟶ D) → Prop}
    {Φ' : ((fullSubcategory C V : SSet) ⟶ (fullSubcategory D W : SSet)) → Prop}
    (H : RestrictionData V W Φ Φ')
    (hΦ : ∀ f f' : C ⟶ D, AreHomotopic f f' → Φ f → Φ f')
    (hΦ' : ∀ f f' : (fullSubcategory C V : SSet) ⟶ (fullSubcategory D W : SSet),
      AreHomotopic f f' → Φ' f → Φ' f')
    (hR : categoricalEquivalences (resRight H)) : categoricalEquivalences (resLeft H) := by
  have hLE := categoricalEquivalence_of_rlp_monomorphisms (rlp_leftEndpointWith (Φ := Φ))
  have hLE' := categoricalEquivalence_of_rlp_monomorphisms (rlp_leftEndpointWith (Φ := Φ'))
  have hRE := categoricalEquivalence_of_rlp_monomorphisms (rlp_rightEndpointWith hΦ)
  have hRE' := categoricalEquivalence_of_rlp_monomorphisms (rlp_rightEndpointWith hΦ')
  have hρ : categoricalEquivalences (pairedRestriction H) := by
    refine categoricalEquivalences.of_postcomp _ (rightEndpointWith Φ') hRE' ?_
    rw [pairedRestriction_rightEndpointWith]
    exact categoricalEquivalences.comp_mem _ _ hRE ((categoricalEquivalences_op_iff _).2 hR)
  have h2 : categoricalEquivalences (leftEndpointWith Φ ≫ resLeft H) := by
    rw [← pairedRestriction_leftEndpointWith]
    exact categoricalEquivalences.comp_mem _ _ hρ hLE'
  exact categoricalEquivalences.of_precomp _ _ hLE h2

private theorem categoricalEquivalences_homOfLE_of_eq' {X : SSet.{w}} {S S' : X.Subcomplex}
    (h : S = S') : categoricalEquivalences (Subcomplex.homOfLE h.le) := by
  have : IsIso (Subcomplex.homOfLE h.le) := ⟨⟨Subcomplex.homOfLE h.ge, rfl, rfl⟩⟩
  exact categoricalEquivalences.of_isIso _

/-- **Converse to `categoricalEquivalences_truncationRestriction_of_leftExactRestriction`**:
if restriction of geometric morphisms `Fun_*(Y, P) ⟶ Fun_*(τ≤k Y, τ≤k P)` is a categorical
equivalence, then so is restriction of left exact left adjoints
`Fun^{lex, L}(P, Y) ⟶ Fun^{lex, L}(τ≤k P, τ≤k Y)`. -/
theorem categoricalEquivalences_leftExactRestriction_of_truncationRestriction
    {P Y : SSet.{w}} [P.Quasicategory] [Y.Quasicategory]
    (hP : AdmitsFiniteColimits P.op) (hY : AdmitsFiniteColimits Y.op) (k : ℤ)
    (h : categoricalEquivalences (truncationRestriction hY hP k)) :
    categoricalEquivalences (leftExactRestriction hP hY k) := by
  have e₁ := geometricMorphisms_eq_funRightWith P Y
  have e₂ := geometricMorphisms_eq_funRightWith (truncatedObjects k P : SSet)
    (truncatedObjects k Y : SSet)
  have he : truncationRestriction hY hP k = Subcomplex.homOfLE e₁.le ≫
      resRight (truncationRestrictionData hP hY k) ≫ Subcomplex.homOfLE e₂.ge := by
    apply (cancel_mono ((geometricMorphisms _ _).ι ≫
      (ihom (truncatedObjects k Y : SSet)).map (truncatedObjects k P).ι)).1
    rw [truncationRestriction_ι_map]
    change _ = Subcomplex.homOfLE e₁.le ≫ fullRestriction _ _ _ _ ≫ _
    rw [fullRestriction_spec]
    rfl
  have hR : categoricalEquivalences (resRight (truncationRestrictionData hP hY k)) := by
    rw [he] at h
    have h1 := categoricalEquivalences.of_precomp _ _ (categoricalEquivalences_homOfLE_of_eq' e₁) h
    exact categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences_homOfLE_of_eq' e₂.symm) h1
  exact categoricalEquivalences_resLeft_of_resRight (truncationRestrictionData hP hY k)
    (fun f f' hff' hf ↦ hf.of_areHomotopic_of_admitsFiniteColimits hP hff')
    (fun f f' hff' hf ↦ hf.of_areHomotopic_of_admitsFiniteColimits
      (admitsFiniteColimits_op_truncatedObjects hP k) hff') hR

/-- **HTT Lemma 6.4.5.6, left-exact left-adjoint form** (for `SiteSheaves.sheavesOnSite J`):
restriction of left exact left adjoints
`Fun^{lex, L}(Shv(C), Y) ⟶ Fun^{lex, L}(Shv≤n-1(C), τ≤n-1 Y)` is a categorical equivalence. -/
theorem sheafLeftExactRestriction_categoricalEquivalences {n : ℕ}
    {C : SSet.{u}} [C.Quasicategory] (hC : IsNCategory (n : ℤ) C)
    (hCfin : AdmitsFiniteColimits C.op) (J : InfinityGrothendieckTopology C)
    {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y) :
    letI : Y.Quasicategory := hY.quasicategory
    letI : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).Quasicategory :=
      GrothendieckSiteSheaves.quasicategory_sheavesOnSite J
    categoricalEquivalences (leftExactRestriction (admitsFiniteColimits_op_sheavesOnSite J)
      hY.admitsFiniteColimits_op ((n : ℤ) - 1)) := by
  let : Y.Quasicategory := hY.quasicategory
  let : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).Quasicategory :=
    GrothendieckSiteSheaves.quasicategory_sheavesOnSite J
  exact categoricalEquivalences_leftExactRestriction_of_truncationRestriction
    (admitsFiniteColimits_op_sheavesOnSite J) hY.admitsFiniteColimits_op ((n : ℤ) - 1)
    (sheafTruncationRestriction_categoricalEquivalences hC hCfin J hY)

/-- **HTT Lemma 6.4.5.6, left-exact left-adjoint form in arbitrary universes `{u, v}`**:
restriction of left exact left adjoints
`Fun^{lex, L}(Shv^{u, v}(C), Y) ⟶ Fun^{lex, L}(Shv^{u, v}_{≤n-1}(C), τ≤n-1 Y)` is a categorical
equivalence. -/
theorem ambientSiteSheaves_leftExactRestriction_categoricalEquivalences {n : ℕ}
    {C : SSet.{u}} [C.Quasicategory] (hC : IsNCategory (n : ℤ) C)
    (hCfin : AdmitsFiniteColimits C.op) (J : InfinityGrothendieckTopology C)
    {Y : SSet.{max (u + 1) v}} (hY : IsInfinityTopos.{u, v} Y) :
    letI : Y.Quasicategory := hY.quasicategory
    letI : (ambientSiteSheaves.{u, v} J).Quasicategory :=
      quasicategory_ambientSiteSheaves.{u, v} J
    categoricalEquivalences (leftExactRestriction
      (isInfinityTopos_ambientSiteSheaves.{u, v} J).admitsFiniteColimits_op
      hY.admitsFiniteColimits_op ((n : ℤ) - 1)) := by
  let : Y.Quasicategory := hY.quasicategory
  let : (ambientSiteSheaves.{u, v} J).Quasicategory :=
    quasicategory_ambientSiteSheaves.{u, v} J
  exact categoricalEquivalences_leftExactRestriction_of_truncationRestriction
    (isInfinityTopos_ambientSiteSheaves.{u, v} J).admitsFiniteColimits_op
    hY.admitsFiniteColimits_op ((n : ℤ) - 1)
    (localicSheafRestrictionEquivalence.{u, v} n C hC hCfin J Y hY)

end LeftAdjointForm

end

end HigherToposTheory

module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.SliceProducts
public import HigherToposTheory.Chapter6.SphereHomotopyGroups
public import HigherToposTheory.Chapter6.ConnectiveTruncatedOrthogonality
import HigherToposTheory.Chapter6.DiagonalConnectivity
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter7.InfinityToposConnectiveTruncatedFactorization
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import HigherToposTheory.Chapter6.SphereHomotopyGroups

/-!
# Existence of homotopy groups in an ∞-topos

Let `X` be an ∞-topos. We show that the homotopy groups of
[HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676),
defined by spheres, exist for every object (`IsInfinityTopos.exists_isSphereHomotopyGroup`) and for
every morphism (`IsInfinityTopos.exists_isRelativeSphereHomotopyGroup`) of `X`. They are unique by
`IsSphereHomotopyGroup.exists_iso` and `IsRelativeSphereHomotopyGroup.exists_iso`.

The cotensor with a sphere is a finite limit. The truncation in the slice over `x` is the
factorization of the structure map into a connective morphism followed by a truncated one
(`IsInfinityTopos.exists_isLocalizationMorphism_overcategory`). So a morphism of a slice with a
`0`-truncated target is a `0`-truncation if and only if its image in `X` is `1`-connective.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-! ### Truncations in slices -/

/-- A morphism of a slice whose image is `(n + 1)`-connective and whose target is `n`-truncated is
an `n`-truncation. -/
theorem ConnectivityAmbient.isLocalizationMorphism_overcategory (hX : ConnectivityAmbient X) {n : ℤ}
    {x : X _⦋0⦌} {a t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (τ : Edge a t) (hτ : IsNConnective (connectivityDegreeOfInt (n + 1))
      (τ.map (simplicialOvercategoryProjection _))) (ht : IsTruncatedObject n t) :
    IsLocalizationMorphism (truncatedObjectProperty n _) (SSet.yonedaEquiv.symm τ.edge) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ τ).2
    ⟨ht, fun _ hz ↦ hX.isIso_nativePrecomposition_overcategory τ hτ hz⟩

/-- **Truncations in slices of an ∞-topos.** For `n ≥ -2`, every object of the slice over `x` has an
`n`-truncation, and the image of this morphism in `X` is `(n + 1)`-connective. -/
theorem IsInfinityTopos.exists_isLocalizationMorphism_overcategory
    (hX : IsInfinityTopos.{u, u + 1} X) {n : ℤ} (hn : -2 ≤ n) {x : X _⦋0⦌}
    (a : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
    ∃ (t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
      (τ : Edge a t),
      IsLocalizationMorphism (truncatedObjectProperty n _) (SSet.yonedaEquiv.symm τ.edge) ∧
        IsNConnective (connectivityDegreeOfInt (n + 1))
          (τ.map (simplicialOvercategoryProjection _)) := by
  obtain ⟨z, g, p, hgp, hg, hp⟩ :=
    hX.exists_connective_truncated_factorization hn (overVertexEdgeStruct x a)
  obtain ⟨τ, hτ⟩ := exists_edge_overcategoryVertex hgp
  rw [← overcategoryVertex_overVertexEdgeStruct x a]
  have h := (isNConnective_iff_of_areHomotopic hτ _).2 hg
  exact ⟨_, τ, hX.connectivityAmbient.isLocalizationMorphism_overcategory τ h
    ((isTruncatedMorphism_iff_isTruncatedObject_overcategory n p).1 hp), h⟩

/-- A `0`-truncation in the slice of an ∞-topos has a connective image in the ∞-topos. -/
theorem IsInfinityTopos.isNConnective_map_of_isLocalizationMorphism_zero
    (hX : IsInfinityTopos.{u, u + 1} X) {x : X _⦋0⦌}
    {a t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌} (τ : Edge a t)
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge)) :
    IsNConnective (connectivityDegreeOfInt (0 + 1))
      (τ.map (simplicialOvercategoryProjection _)) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨t', τ', hτ', h⟩ := hX.exists_isLocalizationMorphism_overcategory (n := 0) (by simp) a
  have hp : IsPointedZeroTruncation (Edge.id a) τ := ⟨τ, hτ, by
    rw [HomotopyCategory.homMk_id, Category.id_comp]⟩
  have hp' : IsPointedZeroTruncation (Edge.id a) τ' := ⟨τ', hτ', by
    rw [HomotopyCategory.homMk_id, Category.id_comp]⟩
  obtain ⟨i, hi⟩ := hp'.exists_iso hp
  let G := mapHomotopyCategory
    (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
  refine (isNConnective_iff_of_commSq (Iso.refl _) (G.mapIso i) ?_ _).1 h
  exact (G.map_comp _ _).symm.trans ((congrArg G.map hi).trans (Category.id_comp _).symm)

/-! ### Existence -/

namespace IsInfinityTopos

variable (hX : IsInfinityTopos.{u, u + 1} X)

include hX

/-- For a finite simplicial set `S` with a vertex `k`, the components of `x ^ S` exist. -/
theorem exists_isCotensorComponents {S : SSet.{u + 1}} [S.Finite] (k : S _⦋0⦌) (x : X _⦋0⦌) :
    ∃ (t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
      (b : Edge (overcategoryVertex (Edge.id x)) t), IsCotensorComponents k b := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isLimitDiagram S (SSet.const x)
  obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
  obtain ⟨t, τ, hτ, -⟩ := hX.exists_isLocalizationMorphism_overcategory (n := 0) (by simp)
    (cotensorEvaluation q h.inr_comp_target k)
  obtain ⟨b, hb⟩ : ∃ b : Edge (overcategoryVertex (Edge.id x)) t,
      homMk b = homMk (h.constantPoint k) ≫ homMk τ :=
    exists_edge_of_homotopyCategory_hom (homMk (h.constantPoint k) ≫ homMk τ)
  exact ⟨t, b, q, κ, h, hlim, τ, hτ, hb.symm⟩

/-- **HTT Definition 6.5.1.1, existence.** In an ∞-topos every object `x` has a homotopy group in
every degree. By `IsSphereHomotopyGroup.exists_iso` it is unique up to equivalence. -/
theorem exists_isSphereHomotopyGroup (x : X _⦋0⦌) (n : ℕ)
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) :
    ∃ (t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
      (b : Edge (overcategoryVertex (Edge.id x)) t), IsSphereHomotopyGroup n k b :=
  hX.exists_isCotensorComponents k x

/-- For a finite simplicial set `S` with a vertex `k`, the components of the cotensor of a morphism
exist. -/
theorem exists_isRelativeCotensorComponents {S : SSet.{u + 1}} [S.Finite] (k : S _⦋0⦌) {y : X _⦋0⦌}
    (v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) {x : X _⦋0⦌}
    (hv : (simplicialOvercategoryProjection _).app (op ⦋0⦌) v = x) :
    ∃ (t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
      (b : Edge (overcategoryVertex (Edge.id x)) t),
        IsRelativeCotensorComponents (simplicialOvercategoryProjection _) hv k b := by
  subst hv
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (π.app (op ⦋0⦌) v) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨q, hq, hlim⟩ :=
    hX.connectivityAmbient.exists_isLimitDiagram_overcategory y S (SSet.const v)
  obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
  obtain ⟨t, τ, hτ, -⟩ := hX.exists_isLocalizationMorphism_overcategory (n := 0) (by simp)
    (cotensorEvaluation (q ≫ π) (h.comp π).inr_comp_target k)
  obtain ⟨b, hb⟩ : ∃ b : Edge (overcategoryVertex (Edge.id (π.app (op ⦋0⦌) v))) t,
      homMk b = homMk ((h.comp π).constantPoint k) ≫ homMk τ :=
    exists_edge_of_homotopyCategory_hom (homMk ((h.comp π).constantPoint k) ≫ homMk τ)
  exact ⟨t, b, (isRelativeCotensorComponents_iff
    (isRightFibration_simplicialOvercategoryProjection _) rfl k b h hlim (h.comp π)).2
      ⟨τ, hτ, hb.symm⟩⟩

/-- **Homotopy groups of morphisms, existence.** In an ∞-topos every morphism has a homotopy group
in every degree. -/
theorem exists_isRelativeSphereHomotopyGroup {x y : X _⦋0⦌} (f : Edge x y) (n : ℕ)
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) :
    ∃ (t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
      (b : Edge (overcategoryVertex (Edge.id x)) t), IsRelativeSphereHomotopyGroup f n k b :=
  hX.exists_isRelativeCotensorComponents k (overcategoryVertex f) _

end IsInfinityTopos

end

end HigherToposTheory

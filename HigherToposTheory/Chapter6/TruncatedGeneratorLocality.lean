module

public import HigherToposTheory.Chapter6.CanonicalTopologyAdjoint
public import HigherToposTheory.Chapter6.GrothendieckSiteSheaves
public import HigherToposTheory.Chapter6.LocalicTopoi
public import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter5.PrecompositionTransport
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.IndNCategories
import HigherToposTheory.Chapter5.TruncatedPresheaves
import HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.SubterminalPresheaves

/-!
# Locality of a right adjoint, tested on truncated objects

The sheaf step in the proof of
[HTT Lemma 6.4.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=673) (April 2017,
printed pp. 655–656). Let `L : P ⟶ D` be a left exact functor between ∞-categories with finite
limits, with right adjoint `R`. Let `W` be a class of arrows of `P` whose endpoints are
`k`-truncated. Then the following are equivalent:

1. `R d` is `W`-local for every `k`-truncated object `d` of `D`;
2. `L` carries every arrow of `W` to an equivalence;
3. `R d` is `W`-local for every object `d` of `D`.

So `R` factors through the full subcategory of `W`-local objects. For a small `n`-category `C`
with `0 ≤ n` and a topology `J` on `C`, the covering monomorphisms `U ⟶ j(c)` of HTT
Definition 6.2.2.6 have `(n - 1)`-truncated endpoints. Hence a right adjoint `R` into presheaves
on `C`, with left exact left adjoint, factors through the sheaves as soon as it carries
`(n - 1)`-truncated objects to sheaves.

## Main results

- `IsQuasicategoryLeftAdjoint.forall_isIso_map_iff_truncated_isLocal`: (2) ⟺ (1).
- `IsQuasicategoryLeftAdjoint.forall_isLocal_iff_truncated_isLocal`: (3) ⟺ (1).
- `IsQuasicategoryLeftAdjoint.exists_factor_localObjects_of_truncated_isLocal`: the factorization
  of `R` through the `W`-local objects.
- `GrothendieckSiteSheaves.coveringSubobjectMaps_truncated_endpoints`: the endpoints of a
  covering monomorphism on an `n`-category are `(n - 1)`-truncated.
- `GrothendieckSiteSheaves.exists_rightAdjoint_factor_of_truncated_isSheaf`: the factorization of
  `R` through `sheavesOnSite J`.

## Route

Adapted from Yonoha's [draft](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4111#issuecomment-8029790097)
on Hub #4111. Both `L` and `R`
preserve `k`-truncated objects, so the adjunction restricts to `τ≤k L ⊣ τ≤k R`
(`IsQuasicategoryLeftAdjoint.restrict_fullSubcategories`). An arrow `w` of `W` lifts to an arrow
`w'` of `τ≤k P` along the inclusion, since its endpoints are `k`-truncated. Locality of `R d` for
`w` is locality of `τ≤k R d` for `w'`, because the inclusion is fully faithful. By
`IsQuasicategoryLeftAdjoint.forall_isIso_map_iff_forall_isLocal` for the restricted adjunction,
`τ≤k L` inverts `w'`. Its image under the inclusion `τ≤k D ⟶ D` is the same `1`-simplex as
`L w`, so `L` inverts `w`. The same criterion for `L ⊣ R` gives (3).

No reflector onto the local objects, presentability or sheafification is used. The full printed
Lemma 6.4.5.6 is not proved here: it also needs the restriction of geometric morphisms of HTT
Lemma 6.4.5.5 and the comparison of the printed square.

## Hypotheses

The endpoint hypothesis on `W` cannot be dropped: for `L = R = id` on spaces, `k = 0` and
`W = {S¹ ⟶ *}`, every discrete space is local but `S¹` is not.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.LocalEquivalences
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- **Locality tested on truncated objects.** Let `L ⊣ R` with `L` left exact between
∞-categories with finite limits, and let `W` be a class of arrows of `P` with `k`-truncated
endpoints. Then `L` inverts `W` exactly when `R d` is `W`-local for every `k`-truncated `d`. -/
theorem IsQuasicategoryLeftAdjoint.forall_isIso_map_iff_truncated_isLocal
    {P D : SSet.{v}} [P.Quasicategory] [D.Quasicategory]
    {L : P ⟶ D} {R : D ⟶ P}
    (adj : IsQuasicategoryLeftAdjoint L R) (hL : IsLeftExact L)
    (hP : AdmitsFiniteColimits P.op) (hD : AdmitsFiniteColimits D.op)
    (k : ℤ) (W : Set ((Δ[1] : SSet.{v}) ⟶ P))
    (hW : ∀ w ∈ W, ∀ i : Fin 2, IsTruncatedObject k (edgeVertex w i)) :
    (∀ w ∈ W, IsIso (homMk ((edgeOfMap w).map L))) ↔
      ∀ d : D _⦋0⦌, IsTruncatedObject k d → IsLocal W (R.app (Opposite.op ⦋0⦌) d) := by
  constructor
  · intro h d _
    exact (adj.forall_isIso_map_iff_forall_isLocal W).1 h d
  · intro h
    have hLk : ∀ x : P _⦋0⦌, IsTruncatedObject k x →
        IsTruncatedObject k (L.app (Opposite.op ⦋0⦌) x) :=
      fun x hx ↦ hL.isTruncatedObject_map
        (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hP K p) k hx
    have hRG : IsGeometricPushforward R := ⟨L, adj, hL⟩
    have hRk := hRG.isTruncatedObject_map hD k
    let Pk := (truncatedObjects k P : SSet.{v})
    let Dk := (truncatedObjects k D : SSet.{v})
    let : Pk.Quasicategory := fullSubcategory_quasicategory _
    let : Dk.Quasicategory := fullSubcategory_quasicategory _
    let iP : Pk ⟶ P := (truncatedObjects k P).ι
    let iD : Dk ⟶ D := (truncatedObjects k D).ι
    let Lk : Pk ⟶ Dk := truncatedObjectsMap L k hLk
    let Rk : Dk ⟶ Pk := truncatedObjectsMap R k hRk
    have hLi : Lk ≫ iD = iP ≫ L := truncatedObjectsMap_ι _ _ _
    have hRi : Rk ≫ iP = iD ≫ R := truncatedObjectsMap_ι _ _ _
    have adjk : IsQuasicategoryLeftAdjoint Lk Rk :=
      adj.restrict_fullSubcategories hLi hRi
    let Wk : Set ((Δ[1] : SSet.{v}) ⟶ Pk) := {w | w ≫ iP ∈ W}
    have hiP : SimplicialMap.IsFullyFaithful iP :=
      isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty k P)
    have hliftLocal : ∀ y : Dk _⦋0⦌, IsLocal Wk (Rk.app (Opposite.op ⦋0⦌) y) := by
      intro y
      refine (isLocal_iff_nativePrecomposition _ _).2 fun wk hwk ↦ ?_
      have hyk : IsTruncatedObject k y.val := isTruncatedObject_val y
      have hwy : wk ≫ iP ∈ W := hwk
      have hy : iP.app (Opposite.op ⦋0⦌) (Rk.app (Opposite.op ⦋0⦌) y) =
          R.app (Opposite.op ⦋0⦌) y.val :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hRi (Opposite.op ⦋0⦌)) y
      apply (isIso_nativePrecomposition_comp_iff_of_isFullyFaithful hiP
        (Rk.app (Opposite.op ⦋0⦌) y) wk).1
      rw [hy]
      exact (isLocal_iff_nativePrecomposition W _).1 (h y.val hyk) _ hwy
    have hinv := (adjk.forall_isIso_map_iff_forall_isLocal Wk).2 hliftLocal
    intro w hw
    have hrange : Subcomplex.range w ≤ truncatedObjects k P := by
      apply range_le_fullSubcategory_of_vertices (truncatedObjectProperty k P)
      intro x
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      exact hW w hw i
    let wk : (Δ[1] : SSet.{v}) ⟶ Pk := Subcomplex.lift w hrange
    have hwk : wk ≫ iP = w := Subcomplex.lift_ι _ _
    have hwkm : wk ∈ Wk := by
      change wk ≫ iP ∈ W
      rwa [hwk]
    let : IsIso (homMk ((edgeOfMap wk).map Lk)) := hinv wk hwkm
    have hm : IsIso ((SSet.mapHomotopyCategory iD).map
        (homMk ((edgeOfMap wk).map Lk))) := inferInstance
    rw [SSet.mapHomotopyCategory_map_homMk] at hm
    have hpath : (wk ≫ Lk) ≫ iD = w ≫ L := by
      rw [Category.assoc, hLi, ← Category.assoc, hwk]
    have he : (((edgeOfMap wk).map Lk).map iD).edge = ((edgeOfMap w).map L).edge := by
      change iD.app (Opposite.op ⦋1⦌) (Lk.app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv wk)) =
        L.app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv w)
      simpa only [SSet.yonedaEquiv_comp] using
        congrArg (fun g : (Δ[1] : SSet.{v}) ⟶ D ↦ SSet.yonedaEquiv g) hpath
    exact isIso_homMk_of_edge_eq _ _ he hm

/-- **Locality of all values from locality of truncated values.** Under the hypotheses of
`forall_isIso_map_iff_truncated_isLocal`, `R d` is `W`-local for every object `d` exactly when it
is `W`-local for every `k`-truncated object `d`. -/
theorem IsQuasicategoryLeftAdjoint.forall_isLocal_iff_truncated_isLocal
    {P D : SSet.{v}} [P.Quasicategory] [D.Quasicategory]
    {L : P ⟶ D} {R : D ⟶ P}
    (adj : IsQuasicategoryLeftAdjoint L R) (hL : IsLeftExact L)
    (hP : AdmitsFiniteColimits P.op) (hD : AdmitsFiniteColimits D.op)
    (k : ℤ) (W : Set ((Δ[1] : SSet.{v}) ⟶ P))
    (hW : ∀ w ∈ W, ∀ i : Fin 2, IsTruncatedObject k (edgeVertex w i)) :
    (∀ d : D _⦋0⦌, IsLocal W (R.app (Opposite.op ⦋0⦌) d)) ↔
      ∀ d : D _⦋0⦌, IsTruncatedObject k d → IsLocal W (R.app (Opposite.op ⦋0⦌) d) :=
  (adj.forall_isIso_map_iff_forall_isLocal W).symm.trans
    (adj.forall_isIso_map_iff_truncated_isLocal hL hP hD k W hW)

/-- **Factorization through the local objects.** Under the hypotheses of
`forall_isIso_map_iff_truncated_isLocal`, if `R d` is `W`-local for every `k`-truncated `d`, then
`R` factors through the full subcategory of `W`-local objects. -/
theorem IsQuasicategoryLeftAdjoint.exists_factor_localObjects_of_truncated_isLocal
    {P D : SSet.{v}} [P.Quasicategory] [D.Quasicategory]
    {L : P ⟶ D} {R : D ⟶ P}
    (adj : IsQuasicategoryLeftAdjoint L R) (hL : IsLeftExact L)
    (hP : AdmitsFiniteColimits P.op) (hD : AdmitsFiniteColimits D.op)
    (k : ℤ) (W : Set ((Δ[1] : SSet.{v}) ⟶ P))
    (hW : ∀ w ∈ W, ∀ i : Fin 2, IsTruncatedObject k (edgeVertex w i))
    (h : ∀ d : D _⦋0⦌, IsTruncatedObject k d → IsLocal W (R.app (Opposite.op ⦋0⦌) d)) :
    ∃ r : D ⟶ (fullSubcategory P (fun z ↦ IsLocal W (HomotopyCategory.objEquiv z)) : SSet.{v}),
      r ≫ (fullSubcategory P (fun z ↦ IsLocal W (HomotopyCategory.objEquiv z))).ι = R :=
  ⟨Subcomplex.lift R (range_le_fullSubcategory_of_vertices _ R
      ((adj.forall_isLocal_iff_truncated_isLocal hL hP hD k W hW).2 h)),
    Subcomplex.lift_ι _ _⟩

namespace GrothendieckSiteSheaves

/-- Presheaves have finite limits. -/
private theorem admitsFiniteColimits_op_presheaves (C : SSet.{u}) :
    AdmitsFiniteColimits (presheaves C).op :=
  admitsFiniteColimits_op_iff_exists_isInfinityLimit.2
    (fun _ _ p ↦ presheaves.finiteLimits_functorSpace _ inferInstance p)

/-- On an `n`-category `C` with `0 ≤ n`, both endpoints of a covering monomorphism `U ⟶ j(c)` of
HTT Definition 6.2.2.6 are `(n - 1)`-truncated presheaves. -/
theorem coveringSubobjectMaps_truncated_endpoints
    {C : SSet.{u}} [C.Quasicategory] {n : ℤ} (hn : 0 ≤ n)
    (hC : IsNCategory n C) (J : InfinityGrothendieckTopology C)
    (w : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C)
    (hw : w ∈ SiteSheaves.coveringSubobjectMaps J) (i : Fin 2) :
    IsTruncatedObject (n - 1) (edgeVertex w i) := by
  obtain ⟨hm, c, hc, _⟩ := (mem_coveringSubobjectMaps_iff_sieveOfMap J w).1 hw
  have hEq : ∃ (D : SSet.{u}) (f : D ⟶ C), IsNCategory n D ∧
      SimplicialMap.IsCategoricalEquivalence f :=
    ⟨C, 𝟙 C, hC, SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences.of_isIso _)⟩
  have hMaps : ∀ x y : C _⦋0⦌, IsHomotopyTruncated (n - 1) (rightMappingSpace x y) :=
    ((tfae_categoricalEquivalence_isNCategory (C := C) (by omega : -1 ≤ n)).out 2 3).1 hEq
  have ht : IsTruncatedObject (n - 1) (edgeVertex w 1) := by
    rw [hc]
    exact (isTruncatedObject_printedPresheaves_iff _ (n - 1)).2
      (fun a ↦ isTruncatedObject_value_printedYonedaVertex hMaps a c)
  have hm' : IsTruncatedMorphism (-1) (edgeOfMap w) := hm
  have hs : IsTruncatedObject (n - 1) (edgeVertex w 0) :=
    (isTruncatedObject_source_iff_isTruncatedMorphism ht (edgeOfMap w)).2
      (hm'.mono (by omega))
  fin_cases i
  · exact hs
  · exact ht

/-- **The sheaf step of HTT Lemma 6.4.5.6.** Let `C` be a small `n`-category with `0 ≤ n` and `J`
a topology on `C`. Let `L ⊣ R` with `L : presheaves C ⟶ D` left exact, where `D` has finite
limits. If `R` carries every `(n - 1)`-truncated object of `D` to a `J`-sheaf, then `R` factors
through `sheavesOnSite J`. -/
theorem exists_rightAdjoint_factor_of_truncated_isSheaf
    {C : SSet.{u}} [C.Quasicategory] {n : ℤ} (hn : 0 ≤ n)
    (hC : IsNCategory n C) (J : InfinityGrothendieckTopology C)
    {D : SSet.{u + 1}} [D.Quasicategory]
    {L : presheaves C ⟶ D} {R : D ⟶ presheaves C}
    (adj : IsQuasicategoryLeftAdjoint L R) (hL : IsLeftExact L)
    (hD : AdmitsFiniteColimits D.op)
    (h : ∀ d : D _⦋0⦌, IsTruncatedObject (n - 1) d → IsSheaf J (R.app (op ⦋0⦌) d)) :
    ∃ r : D ⟶ (SiteSheaves.sheavesOnSite J : SSet.{u + 1}),
      r ≫ (SiteSheaves.sheavesOnSite J).ι = R :=
  adj.exists_factor_localObjects_of_truncated_isLocal hL (admitsFiniteColimits_op_presheaves C) hD
    (n - 1) (SiteSheaves.coveringSubobjectMaps J)
    (coveringSubobjectMaps_truncated_endpoints hn hC J) h

end GrothendieckSiteSheaves

end

end HigherToposTheory

module

public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter6.ConnectiveObjects
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.PathSpaceTruncation
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.ComponentsOfDiagrams
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import all HigherToposTheory.Chapter6.DiagonalConnectivity
import all HigherToposTheory.Chapter6.MapsToDiscreteObjects

/-!
# Connected objects

An object `x` of an `∞`-topos is connected if it is `1`-connective
([HTT Definition 6.5.1.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679), April 9, 2017,
printed p. 661). HTT adds that this means that the truncation `τ≤0 x` is a final object. Here the
truncation is given by its universal property: a morphism `u : x ⟶ y` exhibits `y` as a
`0`-truncation of `x` if it is a localization of `x` with respect to the `0`-truncated objects
(`IsLocalizationMorphism (truncatedObjectProperty 0 X)`, HTT Definition 5.2.7.6). By that universal
property `y` is determined by `x` up to equivalence, so no choice of a truncation functor is needed.

## Main results

- `ConnectivityAmbient.isFinal_of_isLocalizationMorphism`: a `0`-truncation of a connected object is
  final.
- `IsInfinityTopos.isConnectedObject_iff_isFinal`: if `u : x ⟶ y` is a `0`-truncation in an
  `∞`-topos, then `x` is connected if and only if `y` is final.
- `IsInfinityTopos.exists_isLocalizationMorphism_truncatedObjectProperty_zero`: every object of an
  `∞`-topos has a `0`-truncation.
- `IsInfinityTopos.isConnectedObject_iff_exists`: `x` is connected if and only if it has a final
  `0`-truncation.
- `IsInfinityTopos.isConnectedObject_iff_bijective`: `x` is connected if and only if `x ⟶ 1` induces
  bijections on homotopy classes of morphisms to `0`-truncated objects.

## Proofs

Let `f : x ⟶ 1`. It is `1`-connective if and only if `f` and the diagonal `δ : x ⟶ x × x` are
effective epimorphisms, that is, if composition with `f` and with `δ` is injective on homotopy
classes of morphisms to `0`-truncated objects.

Suppose that `x` is connected and that `u : x ⟶ y` is a `0`-truncation. Then `u` is an effective
epimorphism, so `y ⟶ 1` is `1`-connective. Hence the two projections `y × y ⟶ y` agree, because they
agree on the diagonal and `y` is `0`-truncated. So `y` is `(-1)`-truncated, and the effective
epimorphism `y ⟶ 1` is an equivalence.

Conversely, suppose that `1` is a `0`-truncation of `x`. Then `f` is an effective epimorphism. By
`IsInfinityTopos.exists_comp_eq_of_isProductDiagram` every morphism from `x × x` to a `0`-truncated
object factors through `1`, so it is determined by its composite with `δ`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal cylinderMappingFiber
  cylinderMappingFiberComponentsEquiv exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

/-- **HTT Definition 6.5.1.11.** An object is connected if it is `1`-connective. -/
def IsConnectedObject (x : C _⦋0⦌) : Prop :=
  IsNConnectiveObject 1 x

/-- Defining unfolding of `IsConnectedObject`. -/
theorem isConnectedObject_iff {x : C _⦋0⦌} : IsConnectedObject x ↔ IsNConnectiveObject 1 x :=
  Iff.rfl

/-! ### Objects with at most one morphism from every object -/

/-- A `0`-truncated object which receives at most one homotopy class of morphisms from every object
is `(-1)`-truncated. -/
theorem IsTruncatedObject.neg_one_of_subsingleton [C.Quasicategory] {y : C _⦋0⦌}
    (hy : IsTruncatedObject 0 y)
    (h : ∀ w : C _⦋0⦌, Subsingleton (HomotopyCategory.mk w ⟶ HomotopyCategory.mk y)) :
    IsTruncatedObject (-1) y := by
  intro w
  have hw := rightMappingSpaceToCylinderMappingFiber_geometricWeakEquivalence w y
  have h₀ := (isHomotopyTruncated_iff_of_geometricWeakEquivalence hw 0).1 (hy w)
  refine (isHomotopyTruncated_iff_of_geometricWeakEquivalence hw (-1)).2 ?_
  have : Subsingleton (π₀ (cylinderMappingFiber w y)) :=
    (cylinderMappingFiberComponentsEquiv w y).subsingleton
  simp only [IsHomotopyTruncated, show ¬ (-1 : ℤ) ≤ -2 by decide, show ¬ (0 : ℤ) ≤ -2 by decide,
    ite_false] at h₀ ⊢
  exact ⟨fun _ ↦ (realizationComponentEquiv _).symm.subsingleton, fun d _ x ↦ h₀.2 d (by omega) x⟩

/-! ### The diagonal of an object -/

/-- The index set of a product of two objects. -/
private abbrev Two : Type u := ULift.{u} WalkingPair

private def twoIso : nerve (Discrete Two.{u}) ≅ (∂Δ[1] : SSet.{u}) :=
  discreteNerveIsoCoproduct Two ≪≫
    (Sigma.whiskerEquiv (f := fun _ ↦ (Δ[0] : SSet.{u})) (g := fun _ ↦ (Δ[0] : SSet.{u}))
      Equiv.ulift fun _ ↦ Iso.refl _) ≪≫
      HasColimit.isoOfNatIso (diagramIsoPair
        (Discrete.functor fun _ : WalkingPair ↦ (Δ[0] : SSet.{u}))) ≪≫ twoPointsBoundaryIso

private theorem homMk_ofEq_right {x y y' : C _⦋0⦌} (e : Edge x y) (h : y = y') :
    homMk (e.ofEq rfl h) = homMk e ≫ eqToHom (congrArg HomotopyCategory.mk h) := by
  subst h
  exact (Category.comp_id _).symm

private theorem categoricalEquivalences_sliceProjection {t : C _⦋0⦌} (ht : IsFinal C t) :
    categoricalEquivalences
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) := by
  have h := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  exact categoricalEquivalence_of_rlp_monomorphisms h

/-- Let `S' ⟶ S` be a weak homotopy equivalence. The constant map `v ⟶ v ^ S` is an effective
epimorphism if and only if the constant map `v ⟶ v ^ S'` is. -/
private theorem effectiveEpimorphism_apexEdge_congr {C : SSet.{u}} [C.Quasicategory] {y : C _⦋0⦌}
    {S S' : SSet.{u}}
    {v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    {q' : simplicialJoin (Δ[0] : SSet.{u}) S' ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    {κ' : simplicialJoin (Δ[1] : SSet.{u}) S' ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    (h : IsConstantConeMorphism v q κ) (hlim : IsLimitDiagram q)
    (h' : IsConstantConeMorphism v q' κ') (hlim' : IsLimitDiagram q') (g : S' ⟶ S)
    (hg : simplicialGeometricWeakEquivalences g) :
    IsEffectiveEpimorphism (h.apexEdge.map (simplicialOvercategoryProjection _)) ↔
      IsEffectiveEpimorphism (h'.apexEdge.map (simplicialOvercategoryProjection _)) := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hh := ((h.precomp g).areHomotopic_apexEdge h'
    (hlim.precomp_of_weakEquivalence h.inr_comp_target g hg) hlim').comp_right
      (simplicialOvercategoryProjection _)
  rw [h.precomp_apexEdge_edge, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at hh
  exact isEffectiveEpimorphism_iff_of_areHomotopic hh

/-- Let `f : x ⟶ t` be a morphism to a final object. The homotopy group of `f` in degree `0` is
trivial if and only if the diagonal `δ : x ⟶ x × x` is an effective epimorphism. -/
private theorem exists_diagonal (hC : ConnectivityAmbient C) {x t : C _⦋0⦌} (ht : IsFinal C t)
    (f : Edge x t) : ∃ x' : C _⦋0⦌, x' = x ∧
      ∃ (q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete Two)) ⟶ C)
        (hv : ∀ a, (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a) = x')
        (δ : Edge x' (limitConeApex q)), IsProductDiagram q ∧
          (∀ a, homMk δ ≫ homMk (limitConeLeg q (discreteVertex a)) =
            eqToHom (congrArg HomotopyCategory.mk (hv a).symm)) ∧
          (HasTrivialHomotopyGroup (overcategoryVertex f) 0 ↔ IsEffectiveEpimorphism δ) := by
  let := hC.quasicategory
  let D := simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
  let : D.Quasicategory := quasicategory_simplicialOvercategory _
  let π := simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
  let v : D _⦋0⦌ := overcategoryVertex f
  have hπ := categoricalEquivalences_sliceProjection ht
  have hJ : (nerve (Discrete Two.{u})).Finite :=
    SSet.finite_of_iso (discreteNerveIsoCoproduct _).symm
  obtain ⟨q₀, hq₀, hlim₀⟩ := hC.exists_isLimitDiagram_overcategory t (∂Δ[0 + 1] : SSet.{u})
    (SSet.const v)
  obtain ⟨κ₀, h₀⟩ := hlim₀.exists_isConstantConeMorphism hq₀
  obtain ⟨q, hq, hlim⟩ := hC.exists_isLimitDiagram_overcategory t (nerve (Discrete Two.{u}))
    (SSet.const v)
  obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
  have h' := h.comp π
  have hv (a : Two) : (simplicialJoinInr _ _ ≫ q ≫ π).app (op ⦋0⦌) (discreteVertex a) =
      π.app (op ⦋0⦌) v := by
    rw [h'.inr_comp_target]
    exact const_app_vertex _ _
  refine ⟨π.app (op ⦋0⦌) v, simplicialOvercategoryProjection_overcategoryVertex f, q ≫ π, hv,
    h'.apexEdge, (isLimitDiagram_comp_iff_of_categoricalEquivalences hπ q).2 hlim, fun a ↦ ?_, ?_⟩
  · have hleg := h'.homMk_apexEdge_comp (discreteVertex a)
      (ev := (limitConeLeg (q ≫ π) (discreteVertex a)).ofEq rfl (hv a)) (by
        change SSet.yonedaEquiv.symm (limitConeLeg (q ≫ π) (discreteVertex a)).edge = _
        rw [limitConeLeg_edge, Equiv.symm_apply_apply])
    rw [homMk_ofEq_right, ← Category.assoc] at hleg
    exact (cancel_mono (eqToHom (congrArg HomotopyCategory.mk (hv a)))).1
      (hleg.trans (by rw [eqToHom_trans, eqToHom_refl]))
  · rw [hC.hasTrivialHomotopyGroup_iff h₀ hlim₀]
    exact effectiveEpimorphism_apexEdge_congr h₀ hlim₀ h hlim twoIso.hom
      (simplicialGeometricWeakEquivalences.of_isIso _)

private theorem isNConnective_one_iff {x y : C _⦋0⦌} (f : Edge x y) : IsNConnective 1 f ↔
    IsEffectiveEpimorphism f ∧ HasTrivialHomotopyGroup (overcategoryVertex f) 0 := by
  refine (isNConnective_coe_iff f 1).trans (and_congr_right' ⟨fun h ↦ h 0 (by simp), ?_⟩)
  intro h k hk
  obtain rfl : k = 0 := by
    have : k < 1 := by exact_mod_cast hk
    omega
  exact h

private theorem nonempty_isTerminal_mk [C.Quasicategory] {t : C _⦋0⦌} (ht : IsFinal C t) :
    Nonempty (IsTerminal (HomotopyCategory.mk t)) :=
  ((isTruncatedObject_neg_two_iff_isHFinal t).1
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)).isTerminal_homotopyCategory

/-! ### The `0`-truncation of a connected object -/

/-- A `0`-truncated connected object is final. -/
theorem ConnectivityAmbient.isFinal_of_isTruncatedObject_zero (hC : ConnectivityAmbient C)
    {y : C _⦋0⦌} (hy : IsConnectedObject y) (hy₀ : IsTruncatedObject 0 y) : IsFinal C y := by
  let := hC.quasicategory
  obtain ⟨t, f, ht, hf⟩ := isNConnectiveObject_iff_exists.1 hy
  obtain ⟨hterm⟩ := nonempty_isTerminal_mk ht
  obtain ⟨hf, hf'⟩ := (isNConnective_one_iff f).1 hf
  obtain ⟨y', rfl, q, hv, δ, hq, hδ, hiff⟩ := exists_diagonal hC ht f
  -- The two projections agree, so there is at most one morphism from every object.
  have hinj := (hiff.1 hf').injective_homMk_comp hy₀
  have hpr (a b : Two) : homMk (limitConeLeg q (discreteVertex a)) ≫
      eqToHom (congrArg HomotopyCategory.mk (hv a)) =
        homMk (limitConeLeg q (discreteVertex b)) ≫ eqToHom (congrArg HomotopyCategory.mk (hv b)) :=
    hinj (by
      dsimp only
      rw [← Category.assoc, hδ, ← Category.assoc, hδ, eqToHom_trans, eqToHom_trans])
  have hsub (w : C _⦋0⦌) : Subsingleton (HomotopyCategory.mk w ⟶ HomotopyCategory.mk y') := by
    refine ⟨fun α β ↦ ?_⟩
    obtain ⟨χ, hχ⟩ := hq.exists_comp_leg fun a : Two ↦
      (WalkingPair.rec α β a.down : HomotopyCategory.mk w ⟶ HomotopyCategory.mk y') ≫
        eqToHom (congrArg HomotopyCategory.mk (hv a).symm)
    have h := congrArg (χ ≫ ·) (hpr ⟨.left⟩ ⟨.right⟩)
    dsimp only at h
    rw [← Category.assoc, hχ, ← Category.assoc, hχ] at h
    simpa using h
  -- So `f` is a monomorphism, and an effective epimorphism.
  have hm : IsTruncatedMorphism (-1) f := by
    let := quasicategory_simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
    rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory,
      ← isTruncatedObject_iff_of_categoricalEquivalence
        (categoricalEquivalences_sliceProjection ht),
      simplicialOvercategoryProjection_overcategoryVertex]
    exact hy₀.neg_one_of_subsingleton hsub
  have := hf.isIso_of_isTruncatedMorphism hC.exists_isInfinityColimit hm (𝟙 _) (Category.id_comp _)
  exact (isTruncatedObject_neg_two_iff_isFinal _).1 ((isTruncatedObject_iff_of_iso
    (asIso (homMk f)) (-2)).2 ((isTruncatedObject_neg_two_iff_isFinal t).2 ht))

/-- **The `0`-truncation of a connected object is final.** -/
theorem ConnectivityAmbient.isFinal_of_isLocalizationMorphism (hC : ConnectivityAmbient C)
    {x y : C _⦋0⦌} (hx : IsConnectedObject x) {u : Edge x y}
    (hu : IsLocalizationMorphism (truncatedObjectProperty 0 C) (SSet.yonedaEquiv.symm u.edge)) :
    IsFinal C y := by
  let := hC.quasicategory
  have hy : IsTruncatedObject 0 y := ((isLocalizationMorphism_iff_isIso_precompose_edge _ u).1 hu).1
  refine hC.isFinal_of_isTruncatedObject_zero ?_ hy
  obtain ⟨t, f, ht, hf⟩ := isNConnectiveObject_iff_exists.1 hx
  obtain ⟨hterm⟩ := nonempty_isTerminal_mk ht
  obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom (hterm.from (HomotopyCategory.mk y))
  refine isNConnectiveObject_iff_exists.2 ⟨t, g, ht, ?_⟩
  have hu' : IsEffectiveEpimorphism u := hC.isEffectiveEpimorphism_of_injective u fun T hT ↦
    (hu.bijective_homMk_comp hT).1
  exact hC.isNConnective_succ_of_comp (n := 0) (hterm.hom_ext _ (homMk f))
    ((isNConnective_zero_iff u).2 hu') hf

/-! ### Objects of an `∞`-topos -/

section InfinityTopos

variable {X : SSet.{u + 1}}

/-- Let `f : x ⟶ t` be the morphism to a final object of an `∞`-topos. If for every `0`-truncated
object `Z` composition with `f` is a bijection from the homotopy classes of morphisms `t ⟶ Z` to
those of morphisms `x ⟶ Z`, then `x` is connected. -/
theorem IsInfinityTopos.isConnectedObject_of_bijective (hX : IsInfinityTopos.{u, u + 1} X)
    {x t : X _⦋0⦌} (ht : IsFinal X t) (f : Edge x t)
    (h : ∀ Z : X _⦋0⦌, IsTruncatedObject 0 Z → Function.Bijective
      fun c : HomotopyCategory.mk t ⟶ HomotopyCategory.mk Z ↦ homMk f ≫ c) :
    IsConnectedObject x := by
  have hC := hX.connectivityAmbient
  let := hC.quasicategory
  obtain ⟨hterm⟩ := nonempty_isTerminal_mk ht
  refine isNConnectiveObject_iff_exists.2 ⟨t, f, ht, (isNConnective_one_iff f).2
    ⟨hC.isEffectiveEpimorphism_of_injective f fun Z hZ ↦ (h Z hZ).1, ?_⟩⟩
  obtain ⟨x', rfl, q, hv, δ, hq, -, hiff⟩ := exists_diagonal hC ht f
  refine hiff.2 (hC.isEffectiveEpimorphism_of_injective δ fun Z hZ φ ψ hφ ↦ ?_)
  have hq' (a : Two) (g : HomotopyCategory.mk ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌)
      (discreteVertex a)) ⟶ HomotopyCategory.mk t) (Z : X _⦋0⦌) (hZ : IsTruncatedObject 0 Z) :
      Function.Bijective fun c : HomotopyCategory.mk t ⟶ HomotopyCategory.mk Z ↦ g ≫ c := by
    revert g
    rw [hv a]
    intro g
    rw [hterm.hom_ext g (homMk f)]
    exact h Z hZ
  obtain ⟨c, rfl⟩ := hX.exists_comp_eq_of_isProductDiagram ht hq hq' hZ (hterm.from _) φ
  obtain ⟨d, rfl⟩ := hX.exists_comp_eq_of_isProductDiagram ht hq hq' hZ (hterm.from _) ψ
  dsimp only at hφ
  rw [← Category.assoc, ← Category.assoc, hterm.hom_ext (homMk δ ≫ hterm.from _) (homMk f)] at hφ
  rw [(h Z hZ).1 hφ]

/-- **HTT Definition 6.5.1.11, comparison with the `0`-truncation.** Let `u : x ⟶ y` exhibit `y` as
a `0`-truncation of the object `x` of an `∞`-topos. Then `x` is connected if and only if `y` is a
final object. -/
theorem IsInfinityTopos.isConnectedObject_iff_isFinal (hX : IsInfinityTopos.{u, u + 1} X)
    {x y : X _⦋0⦌} {u : Edge x y}
    (hu : IsLocalizationMorphism (truncatedObjectProperty 0 X) (SSet.yonedaEquiv.symm u.edge)) :
    IsConnectedObject x ↔ IsFinal X y := by
  let := hX.connectivityAmbient.quasicategory
  exact ⟨fun hx ↦ hX.connectivityAmbient.isFinal_of_isLocalizationMorphism hx hu,
    fun hy ↦ hX.isConnectedObject_of_bijective hy u fun Z hZ ↦ hu.bijective_homMk_comp hZ⟩

/-- **HTT Definition 6.5.1.11, existence form.** An object of an `∞`-topos is connected if and only
if it has a `0`-truncation which is a final object. -/
theorem IsInfinityTopos.isConnectedObject_iff_exists (hX : IsInfinityTopos.{u, u + 1} X)
    {x : X _⦋0⦌} : IsConnectedObject x ↔ ∃ (y : X _⦋0⦌) (u : Edge x y),
      IsLocalizationMorphism (truncatedObjectProperty 0 X) (SSet.yonedaEquiv.symm u.edge) ∧
        IsFinal X y := by
  let := hX.connectivityAmbient.quasicategory
  refine ⟨fun hx ↦ ?_, fun ⟨y, u, hu, hy⟩ ↦ (hX.isConnectedObject_iff_isFinal hu).2 hy⟩
  obtain ⟨y, u, hu⟩ := hX.exists_isLocalizationMorphism_truncatedObjectProperty_zero x
  exact ⟨y, u, hu, (hX.isConnectedObject_iff_isFinal hu).1 hx⟩

/-- An object of an `∞`-topos is connected if and only if the morphism to a final object induces
bijections on homotopy classes of morphisms to `0`-truncated objects. -/
theorem IsInfinityTopos.isConnectedObject_iff_bijective (hX : IsInfinityTopos.{u, u + 1} X)
    {x t : X _⦋0⦌} (ht : IsFinal X t) (f : Edge x t) :
    IsConnectedObject x ↔ ∀ Z : X _⦋0⦌, IsTruncatedObject 0 Z → Function.Bijective
      fun c : HomotopyCategory.mk t ⟶ HomotopyCategory.mk Z ↦ homMk f ≫ c := by
  let := hX.connectivityAmbient.quasicategory
  refine ⟨fun hx Z hZ ↦ ?_, hX.isConnectedObject_of_bijective ht f⟩
  obtain ⟨y, u, hu, hy⟩ := hX.isConnectedObject_iff_exists.1 hx
  obtain ⟨hterm⟩ := nonempty_isTerminal_mk ht
  obtain ⟨hterm'⟩ := nonempty_isTerminal_mk hy
  let e := hterm.uniqueUpToIso hterm'
  have heq : (fun c : HomotopyCategory.mk t ⟶ HomotopyCategory.mk Z ↦ homMk f ≫ c) =
      (fun c ↦ homMk u ≫ c) ∘ fun c ↦ e.inv ≫ c := by
    funext c
    exact (congrArg (· ≫ c) (hterm.hom_ext (homMk f) (homMk u ≫ e.inv))).trans
      (Category.assoc _ _ _)
  rw [heq]
  exact (hu.bijective_homMk_comp hZ).comp
    ⟨fun _ _ h ↦ (cancel_epi e.inv).1 h, fun c ↦ ⟨e.hom ≫ c, e.inv_hom_id_assoc c⟩⟩

end InfinityTopos

end

end HigherToposTheory

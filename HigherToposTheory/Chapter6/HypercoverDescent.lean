module

public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
public import HigherToposTheory.Chapter6.GeneralizedHypercoverings
public import HigherToposTheory.Chapter6.HypercompletionLocalization
public import HigherToposTheory.Chapter6.HypercoverRealization
import HigherToposTheory.Chapter6.ConstantHypercoverings
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.HypercompletionExistenceAmbient
import HigherToposTheory.Chapter7.InfinityToposConnectivityAmbient

/-!
# Ordinary hypercovers and hypercompletion

In every ambient universe, ordinary hypercover realization arrows identify the
hypercomplete objects and characterize hypercomplete ∞-topoi (HTT Theorem 6.5.3.12 and
Corollary 6.5.3.13). The proof follows
[Yonoha's source route in Hub #4094](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4094#issuecomment-8077810617),
using the original point slices.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

open LocalEquivalences

noncomputable section

/-- The actual morphisms obtained by realizing an ordinary hypercover in a point slice. -/
@[expose] def hypercoverRealizationArrows (X : SSet.{w}) : Set ((Δ[1] : SSet.{w}) ⟶ X) :=
  realizationArrows fun _ ↦ {U | IsHypercovering U}

private theorem mem_infinityConnectiveEdges_iff {X : SSet.{w}} {a x : X _⦋0⦌}
    (e : Edge a x) :
    SSet.yonedaEquiv.symm e.edge ∈ infinityConnectiveEdges X ↔ IsNConnective ⊤ e := by
  obtain ⟨g, rfl, rfl⟩ := e
  rw [infinityConnectiveEdges, Set.mem_ofPred_eq, Equiv.apply_symm_apply]
  rfl

/-- Connectivity of an actual slice object is connectivity of its structural edge. -/
theorem IsInfinityTopos.isNConnectiveObject_overcategoryVertex_iff_anyUniverse {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) {a x : X _⦋0⦌} (e : Edge a x)
    (n : WithBot (WithTop ℕ)) :
    IsNConnectiveObject n (overcategoryVertex e) ↔ IsNConnective n e := by
  let := hX.quasicategory_ambient
  let := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{max (u + 1) v}) ⟶ X)
  have ht := isFinal_overcategoryVertex_id x
  obtain ⟨f, h₀, h₁⟩ := ht.exists_hom (overcategoryVertex e)
  let g := Edge.mk f h₀ h₁
  rw [isNConnectiveObject_iff ht g, isNConnective_iff_map_sliceProjection _
    hX.connectivityAmbient_anyUniverse.exists_isInfinityColimit]
  have hi : IsIso (homMk (overVertexEdgeStruct x (overcategoryVertex (Edge.id x)))) := by
    refine isIso_homMk_of_edge_eq (Edge.id x) _
      (overVertexEdgeStruct_overcategoryVertex (Edge.id x)).symm ?_
    rw [HomotopyCategory.homMk_id]
    infer_instance
  have hconn := isNConnective_iff_of_commSq (Iso.refl _)
    (asIso (homMk (overVertexEdgeStruct x (overcategoryVertex (Edge.id x)))))
    (by rw [asIso_hom, Iso.refl_hom, Category.id_comp]; exact overEdge_comp_homMk x g) n
  exact hconn.trans (isNConnective_iff_of_edge_eq (overVertexEdgeStruct_overcategoryVertex e) n)

/-- The ordinary hypercover realization class is the class of
∞-connective morphisms. The slice, its realization vertex and the classified edge are the
original ones. -/
theorem IsInfinityTopos.hypercoverRealizationArrows_eq_anyUniverse {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) :
    hypercoverRealizationArrows X = infinityConnectiveEdges X := by
  let := hX.quasicategory_ambient
  apply Set.Subset.antisymm
  · rintro f ⟨a, x, e, he, U, hU, V, hV, hVertex⟩
    have hf : f = SSet.yonedaEquiv.symm e.edge := SSet.yonedaEquiv.injective
      (he.trans (Equiv.apply_symm_apply _ _).symm)
    rw [hf, mem_infinityConnectiveEdges_iff]
    have hS := isInfinityTopos_simplicialOvercategory_anyUniverse hX x
    exact (hX.isNConnectiveObject_overcategoryVertex_iff_anyUniverse e ⊤).1
      (hVertex ▸ hS.isNConnectiveObject_of_isHypercovering hU hV)
  · intro f hf
    let e := Edge.mk' (SSet.yonedaEquiv f)
    let x := X.δ 0 (SSet.yonedaEquiv f)
    let S := simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{max (u + 1) v}) ⟶ X)
    let : S.Quasicategory := quasicategory_simplicialOvercategory _
    let z := overcategoryVertex e
    have hz : IsNConnectiveObject ⊤ z :=
      (hX.isNConnectiveObject_overcategoryVertex_iff_anyUniverse e ⊤).2 hf
    refine ⟨_, x, e, rfl, SSet.const z, ?_, SSet.const z, isGeometricRealization_const z, ?_⟩
    · exact (isInfinityTopos_simplicialOvercategory_anyUniverse hX x).isHypercovering_const_anyUniverse hz
    · apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, SSet.comp_const, SSet.yonedaEquiv_symm_zero]

/-- **HTT Theorem 6.5.3.12.** An ∞-topos is hypercomplete
if and only if every ordinary hypercover in every actual point slice is effective. -/
theorem IsInfinityTopos.hypercomplete_iff_effectiveHypercoverings_anyUniverse {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) :
    hypercompletion X = ⊤ ↔
      ∀ (x : X _⦋0⦌)
        (U : SimplicialObjectIn (simplicialOvercategory (SSet.const x : Δ[0] ⟶ X))),
        IsHypercovering U → IsEffectiveHypercovering U := by
  let := hX.quasicategory_ambient
  rw [hypercompletion_eq_top_iff, ← hX.hypercoverRealizationArrows_eq_anyUniverse]
  constructor
  · intro h x U hU
    let S := simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{max (u + 1) v}) ⟶ X)
    let : S.Quasicategory := quasicategory_simplicialOvercategory _
    let hS := isInfinityTopos_simplicialOvercategory_anyUniverse hX x
    obtain ⟨c, hc⟩ := hS.connectivityAmbient_anyUniverse.exists_isInfinityColimit U
    let V := (geometricRealizationVertexEquiv U).symm c
    have hV := (isGeometricRealization_iff_isInfinityColimit U V.1 V.2).2
      (by rwa [Equiv.apply_symm_apply])
    let z := V.1.app (op ⦋0⦌) augmentedEmptyVertex
    let e := overVertexEdgeStruct x z
    have he : IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge) := h _
      ⟨_, x, e, Equiv.apply_symm_apply _ _, U, hU, V.1, hV,
        (overcategoryVertex_overVertexEdgeStruct x z).symm⟩
    have heIso : IsIso (homMk e) := isIso_homMk_of_edge_eq _ e (Equiv.apply_symm_apply _ _) he
    have hFinal := (isFinal_overcategoryVertex_iff e).2 heIso
    rw [overcategoryVertex_overVertexEdgeStruct] at hFinal
    exact (isEffectiveHypercovering_iff_of_isGeometricRealization hV).2 ⟨hU, hFinal⟩
  · rintro h f ⟨a, x, e, he, U, hU, V, hV, hVertex⟩
    let := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{max (u + 1) v}) ⟶ X)
    have hFinal := (h x U hU).isFinal_of_isGeometricRealization hV
    exact isIso_homMk_of_edge_eq e _ he.symm
      ((isFinal_overcategoryVertex_iff e).1 (hVertex ▸ hFinal))

/-- **The local-object form of HTT Corollary 6.5.3.13.** -/
theorem IsInfinityTopos.mem_hypercompletion_iff_isLocal_hypercoverRealizationArrows_anyUniverse
    {X : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X) (x : X _⦋0⦌) :
    x ∈ (hypercompletion X).obj (op ⦋0⦌) ↔ IsLocal (hypercoverRealizationArrows X) x := by
  rw [hX.hypercoverRealizationArrows_eq_anyUniverse, mem_hypercompletion_vertex_iff]

/-- Connectivity of an actual slice object in the minimal ambient universe. -/
theorem IsInfinityTopos.isNConnectiveObject_overcategoryVertex_iff {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {a x : X _⦋0⦌} (e : Edge a x)
    (n : WithBot (WithTop ℕ)) :
    IsNConnectiveObject n (overcategoryVertex e) ↔ IsNConnective n e :=
  hX.isNConnectiveObject_overcategoryVertex_iff_anyUniverse e n

/-- In the minimal ambient universe, ordinary hypercover realization arrows are ∞-connective. -/
theorem IsInfinityTopos.hypercoverRealizationArrows_eq {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    hypercoverRealizationArrows X = infinityConnectiveEdges X :=
  hX.hypercoverRealizationArrows_eq_anyUniverse

/-- **HTT Theorem 6.5.3.12 in the minimal ambient universe.** -/
theorem IsInfinityTopos.hypercomplete_iff_effectiveHypercoverings {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    hypercompletion X = ⊤ ↔
      ∀ (x : X _⦋0⦌)
        (U : SimplicialObjectIn (simplicialOvercategory (SSet.const x : Δ[0] ⟶ X))),
        IsHypercovering U → IsEffectiveHypercovering U :=
  hX.hypercomplete_iff_effectiveHypercoverings_anyUniverse

/-- **The local-object form of HTT Corollary 6.5.3.13 in the minimal ambient universe.** -/
theorem IsInfinityTopos.mem_hypercompletion_iff_isLocal_hypercoverRealizationArrows
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (x : X _⦋0⦌) :
    x ∈ (hypercompletion X).obj (op ⦋0⦌) ↔ IsLocal (hypercoverRealizationArrows X) x :=
  hX.mem_hypercompletion_iff_isLocal_hypercoverRealizationArrows_anyUniverse x

private theorem isLocalizationAt_hypercoverRealizationArrows_of_inverts
    {X : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X)
    {L : X ⟶ (fullSubcategory X (hypercompleteObjects X) : SSet.{max (u + 1) v})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory X (hypercompleteObjects X)).ι)
    (hInv : ∀ ⦃a b⦄ (e : Edge a b), IsIso (homMk (e.map L)) ↔ IsNConnective ⊤ e) :
    IsLocalizationAt (fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ hypercoverRealizationArrows X) L := by
  let := hX.quasicategory_ambient
  let : (fullSubcategory X (hypercompleteObjects X) : SSet.{max (u + 1) v}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hclass : (fun ⦃a x : X _⦋0⦌⦄ (e : Edge a x) ↦
      SSet.yonedaEquiv.symm e.edge ∈ hypercoverRealizationArrows X) =
      fun _ _ e ↦ IsIso (homMk (e.map L)) := by
    funext a x e
    rw [hX.hypercoverRealizationArrows_eq_anyUniverse, mem_infinityConnectiveEdges_iff]
    exact propext (hInv e).symm
  rw [hclass]
  exact IsLocalizationFunctor.isLocalizationAt ⟨_, hL, isFullyFaithful_fullSubcategory_ι _⟩

/-- In the minimal ambient universe, an accessible left exact hypercompletion reflector
exhibits the localization at the actual slice-hypercover realization arrows. -/
theorem IsInfinityTopos.isLocalizationAt_hypercoverRealizationArrows {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X)
    {L : X ⟶ (fullSubcategory X (hypercompleteObjects X) : SSet.{u + 1})}
    (hL : IsAccessibleLeftExactLocalization (hypercompleteObjects X) L) :
    IsLocalizationAt (fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ hypercoverRealizationArrows X) L := by
  let := hX.quasicategory_ambient
  exact isLocalizationAt_hypercoverRealizationArrows_of_inverts hX hL.adjunction
    (fun _ _ e ↦ hL.isIso_homMk_map_iff_isNConnective_top hX e)

/-- **HTT Corollary 6.5.3.13.** In any ambient universe, the hypercompletion is obtained
by inverting the realization morphisms of ordinary hypercovers in the actual point slices. -/
theorem IsInfinityTopos.exists_isLocalizationAt_hypercoverRealizationArrows_anyUniverse
    {X : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X) :
    ∃ L : X ⟶ (fullSubcategory X (hypercompleteObjects X) : SSet.{max (u + 1) v}),
      IsLocalizationAt
        (fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ hypercoverRealizationArrows X) L := by
  obtain ⟨L, hL, hInv⟩ := hX.exists_hypercompletion_reflector_anyUniverse
  exact ⟨L, isLocalizationAt_hypercoverRealizationArrows_of_inverts hX hL hInv⟩

/-- **HTT Corollary 6.5.3.13 in the minimal ambient universe.** -/
theorem IsInfinityTopos.exists_isLocalizationAt_hypercoverRealizationArrows {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ L : X ⟶ (fullSubcategory X (hypercompleteObjects X) : SSet.{u + 1}),
      IsLocalizationAt
        (fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ hypercoverRealizationArrows X) L :=
  hX.exists_isLocalizationAt_hypercoverRealizationArrows_anyUniverse

end

end HigherToposTheory

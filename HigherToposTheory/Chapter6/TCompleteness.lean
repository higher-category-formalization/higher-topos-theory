module

public import HigherToposTheory.Chapter6.ConnectiveMorphisms
public import HigherToposTheory.Chapter6.ConnectiveTruncatedOrthogonality
public import HigherToposTheory.Chapter6.HypercompletionWhitehead
public import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
public import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter7.HypercompleteSheaves
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all LeanFormalizations.Quasicategories.EnrichedEquivalence

/-!
# t-completeness

[HTT Remark 6.5.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=687), printed p. 669,
says that Toën and Vezzosi use the term *t-completeness* for the property that HTT calls
hypercompleteness. Their definition ([Toën–Vezzosi, *Segal topoi and stacks over Segal
categories*, Definition 3.3.6](https://arxiv.org/abs/math/0212330)) asks that truncated objects
detect isomorphisms in the homotopy category: a morphism `u : x ⟶ y` of `hC` is an isomorphism if
it induces bijections `[y, a] ⟶ [x, a]` for every truncated object `a`. Only sets of homotopy
classes are tested, not mapping spaces.

* `IsTComplete C`: the definition of Toën and Vezzosi, for a simplicial set `C`. An object is
  truncated if it is `n`-truncated (HTT Definition 5.5.6.1) for some integer `n`.
* `ConnectivityAmbient.hypercompletion_eq_top_of_isTComplete`: a t-complete quasicategory with the
  exactness properties of `ConnectivityAmbient` is hypercomplete.
* `IsInfinityTopos.isTComplete_iff_hypercompletion_eq_top`: an ∞-topos is t-complete if and only
  if it is hypercomplete, that is, its hypercompletion is all of it.

## Proof

If `u` is `∞`-connective, then every truncated object is local with respect to `u` (Lemma
6.5.2.9), so `u` induces bijections on homotopy classes into truncated objects. Conversely, let
`u : x ⟶ y` induce such bijections and let `n ≥ 0`. Choose `n`-truncations `x ⟶ τx` and
`y ⟶ τy`. By the universal properties the induced map `τx ⟶ τy` is an isomorphism in `hC`. The
two truncation maps are `(n + 1)`-connective, so the composite `x ⟶ y ⟶ τy` is
`(n + 1)`-connective, and cancellation (Proposition 6.5.1.16(5)) shows that `u` is
`n`-connective. Hence `u` is `∞`-connective.
-/

@[expose] public section

open CategoryTheory Opposite SSet
open HigherToposTheory.LocalEquivalences
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- **Toën–Vezzosi t-completeness** (HTT Remark 6.5.2.11). Truncated objects detect isomorphisms
in the homotopy category: a morphism `f : x ⟶ y` of `hC` is an isomorphism as soon as composition
with `f` is a bijection `[y, a] ⟶ [x, a]` for every object `a` that is `n`-truncated for some
integer `n`. The converse implication holds for every isomorphism. -/
def IsTComplete (C : SSet.{u}) : Prop :=
  ∀ ⦃x y : C _⦋0⦌⦄ (f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y),
    (∀ (n : ℤ) (a : C _⦋0⦌), IsTruncatedObject n a →
      Function.Bijective fun s : HomotopyCategory.mk y ⟶ HomotopyCategory.mk a ↦ f ≫ s) →
    IsIso f

section Precomposition

local notation "H" => SimplicialGeometricHomotopyCategory

/-- If precomposition with `e : a ⟶ b` is an equivalence `Map(b, z) ⟶ Map(a, z)`, then
composition with `e` is a bijection `[b, z] ⟶ [a, z]` of homotopy classes. -/
theorem bijective_homMk_comp_of_isIso_nativePrecomposition {C : SSet.{u}} [C.Quasicategory]
    {a b z : C _⦋0⦌} (e : Edge a b)
    (h : IsIso (nativePrecomposition z (SSet.yonedaEquiv.symm e.edge))) :
    Function.Bijective fun s : HomotopyCategory.mk b ⟶ HomotopyCategory.mk z ↦ homMk e ≫ s := by
  let f := SSet.yonedaEquiv.symm e.edge
  have step {a' b' : C _⦋0⦌} (e' : Edge a' b')
      (ha : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a')
      (hb : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b')
      (he' : (edgeOfSimplicialMap f).edge = e'.edge) :
      IsIso (eHomWhiskerRight H (eEdge e') (eVertex C z)) := by
    subst a' b'
    rw [← Edge.ext he']
    unfold eEdge
    rw [homotopyEnrichmentEdge_raw]
    exact (isIso_nativePrecomposition_iff_isIso_eHomWhiskerRight z f).1 h
  have hiso : IsIso (eHomWhiskerRight H (eEdge e) (eVertex C z)) :=
    step e (edgeMap_source e) (edgeMap_target e) (Equiv.apply_symm_apply _ _)
  have hcomp (k : eVertex C b ⟶ eVertex C z) :
      eHomEquiv H k ≫ eHomWhiskerRight H (eEdge e) (eVertex C z) = eHomEquiv H (eEdge e ≫ k) :=
    LeanFormalizations.Quasicategories.EnrichedEquivalence.precomp _ (eEdge e) k
  have hb : Function.Bijective fun k : eVertex C b ⟶ eVertex C z ↦ eEdge e ≫ k := by
    constructor
    · intro k l hkl
      apply (eHomEquiv H).injective
      rw [← cancel_mono (eHomWhiskerRight H (eEdge e) (eVertex C z)), hcomp, hcomp]
      exact congrArg _ hkl
    · intro g
      refine ⟨(eHomEquiv H).symm
        (eHomEquiv H g ≫ inv (eHomWhiskerRight H (eEdge e) (eVertex C z))), ?_⟩
      apply (eHomEquiv H).injective
      dsimp only
      rw [← hcomp, Equiv.apply_symm_apply, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id]
  let conj (x : C _⦋0⦌) : (HomotopyCategory.mk x ⟶ HomotopyCategory.mk z) ≃
      (eVertex C x ⟶ eVertex C z) :=
    (hoToForgetEnrichmentFF C).homEquiv.trans
      (Iso.homCongr (eqToIso (hoToForgetEnrichment_obj x)) (eqToIso (hoToForgetEnrichment_obj z)))
  have hconj (s : HomotopyCategory.mk b ⟶ HomotopyCategory.mk z) :
      conj a (homMk e ≫ s) = eEdge e ≫ conj b s := by
    rw [eEdge_eq]
    simp [conj, Functor.FullyFaithful.homEquiv]
  have heq : (fun s : HomotopyCategory.mk b ⟶ HomotopyCategory.mk z ↦ homMk e ≫ s) =
      (conj a).symm ∘ (fun k ↦ eEdge e ≫ k) ∘ conj b := by
    funext s
    simp only [Function.comp_apply, ← hconj, Equiv.symm_apply_apply]
  rw [heq]
  exact (conj a).symm.bijective.comp (hb.comp (conj b).bijective)

end Precomposition

namespace ConnectivityAmbient

variable {C : SSet.{u}}

/-- An `∞`-connective morphism `e : a ⟶ b` induces bijections `[b, w] ⟶ [a, w]` for every
truncated object `w`. -/
theorem bijective_homMk_comp_of_isNConnective_top [C.Quasicategory] (hC : ConnectivityAmbient C)
    {a b : C _⦋0⦌} {e : Edge a b} (he : IsNConnective ⊤ e) {n : ℤ} {w : C _⦋0⦌}
    (hw : IsTruncatedObject n w) :
    Function.Bijective fun s : HomotopyCategory.mk b ⟶ HomotopyCategory.mk w ↦ homMk e ≫ s := by
  refine bijective_homMk_comp_of_isIso_nativePrecomposition e
    (hC.isIso_nativePrecomposition e (he.mono ?_) hw)
  unfold connectivityDegreeOfInt
  split_ifs
  · exact WithBot.coe_le_coe.2 le_top
  · exact bot_le

/-- **HTT Remark 6.5.2.11**, one direction. A t-complete quasicategory with the exactness
properties of `ConnectivityAmbient`, for example a t-complete ∞-topos, is hypercomplete: its
hypercompletion is all of it. -/
theorem hypercompletion_eq_top_of_isTComplete (hC : ConnectivityAmbient C)
    (h : IsTComplete C) : hypercompletion C = ⊤ := by
  let := hC.quasicategory
  refine hypercompletion_eq_top_iff.2 fun f hf ↦ ?_
  exact h _ fun _ _ hw ↦ hC.bijective_homMk_comp_of_isNConnective_top hf hw

end ConnectivityAmbient

namespace IsInfinityTopos

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- In an ∞-topos, a morphism which induces bijections on homotopy classes of maps into all
`n`-truncated objects is `n`-connective, for every natural number `n`. -/
theorem isNConnective_of_forall_bijective (hX : IsInfinityTopos.{u, u + 1} X)
    {x y : X _⦋0⦌} (u : Edge x y) (n : ℕ)
    (hu : ∀ a : X _⦋0⦌, IsTruncatedObject n a →
      Function.Bijective fun s : HomotopyCategory.mk y ⟶ HomotopyCategory.mk a ↦ homMk u ≫ s) :
    IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) u := by
  have hn : (-2 : ℤ) ≤ n := by omega
  obtain ⟨tx, τx, hτx, hcx⟩ := hX.exists_isLocalizationMorphism_truncated hn x
  obtain ⟨ty, τy, hτy, hcy⟩ := hX.exists_isLocalizationMorphism_truncated hn y
  have htx : IsTruncatedObject n tx :=
    ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ τx).1 hτx).1
  have hty : IsTruncatedObject n ty :=
    ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ τy).1 hτy).1
  have bx := fun {z : X _⦋0⦌} (hz : IsTruncatedObject n z) ↦
    hτx.bijective_homMk_comp (z := z) hz
  have by' := fun {z : X _⦋0⦌} (hz : IsTruncatedObject n z) ↦
    hτy.bijective_homMk_comp (z := z) hz
  -- The induced map `g : τx ⟶ τy` and a candidate inverse `k : τy ⟶ τx`.
  obtain ⟨g, hg⟩ := (bx hty).2 (homMk u ≫ homMk τy)
  obtain ⟨k', hk'⟩ := (hu tx htx).2 (homMk τx)
  obtain ⟨k, hk⟩ := (by' htx).2 k'
  dsimp only at hg hk' hk
  have hgk : g ≫ k = 𝟙 _ := (bx htx).1 (by
    dsimp only
    rw [← Category.assoc, hg, Category.assoc, hk, hk', Category.comp_id])
  have hkg : k ≫ g = 𝟙 _ := (by' hty).1 (by
    dsimp only
    rw [← Category.assoc, hk, Category.comp_id]
    exact (hu ty hty).1 (by
      dsimp only
      rw [← Category.assoc, hk', hg]))
  let i : HomotopyCategory.mk tx ≅ HomotopyCategory.mk ty := ⟨g, k, hgk, hkg⟩
  -- The composite `x ⟶ y ⟶ τy` is `(n + 1)`-connective.
  obtain ⟨c, hc⟩ : ∃ c : Edge x ty, homMk c = homMk u ≫ homMk τy :=
    exists_edge_of_homotopyCategory_hom (x := HomotopyCategory.mk x)
      (y := HomotopyCategory.mk ty) (homMk u ≫ homMk τy)
  have hcomp : IsNConnective (connectivityDegreeOfInt ((n : ℤ) + 1)) c :=
    (isNConnective_iff_of_commSq (Iso.refl _) i
      (by rw [hc, ← hg]; exact (Category.id_comp _).symm) _).1 hcx
  rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
    connectivityDegreeOfInt_natCast] at hcx hcy hcomp
  exact hX.connectivityAmbient.isNConnective_of_comp_of_succ hc.symm hcy
    (hcomp.mono (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 n.le_succ)))

/-- **HTT Remark 6.5.2.11.** An ∞-topos is t-complete in the sense of Toën and Vezzosi if and only
if it is hypercomplete: truncated objects detect isomorphisms in the homotopy category exactly
when every `∞`-connective morphism is an equivalence. -/
theorem isTComplete_iff_hypercompletion_eq_top (hX : IsInfinityTopos.{u, u + 1} X) :
    IsTComplete X ↔ hypercompletion X = ⊤ := by
  refine ⟨hX.connectivityAmbient.hypercompletion_eq_top_of_isTComplete, fun h x y f hf ↦ ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u : Edge x y, homMk u = f := exists_edge_of_homotopyCategory_hom f
  have hu : IsNConnective ⊤ u := isNConnective_top_iff.2 fun n ↦
    hX.isNConnective_of_forall_bijective u n fun a ha ↦ hf n a ha
  have he := hypercompletion_eq_top_iff.1 h (SSet.yonedaEquiv.symm u.edge)
    (by
      change IsNConnective ⊤ (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm u.edge)))
      exact (isNConnective_iff_of_edge_eq (Equiv.apply_symm_apply _ _).symm ⊤).1 hu)
  exact isIso_homMk_of_edge_eq _ u (by simp) he

end IsInfinityTopos

end

end HigherToposTheory

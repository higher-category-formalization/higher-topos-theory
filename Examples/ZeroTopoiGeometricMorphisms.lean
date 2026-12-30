module

import HigherToposTheory.Chapter6.ZeroTopoiGeometricMorphisms
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Int.Basic

/-!
# Examples for HTT Remark 6.4.5.3

1. **Points of `Spec R`.** For every commutative ring `R` the ∞-category `Fun_*(pt, Spec R)` of
   geometric morphisms between the `0`-topoi of open subsets of a point and of `Spec R` is
   isomorphic to the nerve of the set of prime ideals of `R` ordered by inclusion. An inclusion
   `𝔭 ⊆ 𝔮` is a specialization `𝔭 ⤳ 𝔮`.
2. **The pointwise order on homomorphisms is wrong.** `Fun_*(pt, Spec ℤ)` is not equivalent to the
   nerve of the set of homomorphisms of locales `Opens (Spec ℤ) → Opens pt` with the pointwise
   order: `Spec ℤ` has a least prime ideal but no greatest one.
3. **Sobriety is needed.** Let `Y` be an infinite set with the cofinite topology. It is `T₁` but not
   sober, and `Fun_*(pt, Y)` is not equivalent to the nerve of the set of continuous maps `pt → Y`
   ordered by specialization: this set is discrete, but `Opens Y` has a further point `η` (`η^* V`
   is nonempty iff `V` is) which specializes to every point of `Y`.
-/

open CategoryTheory HigherToposTheory Opposite OrderDual SSet TopologicalSpace
open scoped Simplicial

namespace HigherToposTheoryExamples.ZeroTopoiGeometricMorphisms

noncomputable section

theorem quasicategory_geometricMorphisms_nerve (A B : Type) [PartialOrder A] [PartialOrder B] :
    (geometricMorphisms (nerve A) (nerve B) : SSet.{0}).Quasicategory :=
  have : ((ihom (nerve A)).obj (nerve B)).Quasicategory := functorSimplicialSet_quasicategory _ _
  fullSubcategory_quasicategory _

/-! ### Points of the spectrum of a ring -/

/-- Maps from a point to `Spec R`, ordered by specialization, are the prime ideals of `R` ordered by
inclusion. -/
def pointsOfSpec (R : Type) [CommRing R] :
    SpecializationOrderedMap PUnit.{1} (PrimeSpectrum R) ≃o PrimeSpectrum R where
  toFun f := f.toContinuousMap PUnit.unit
  invFun p := ContinuousMap.const _ p
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := (PrimeSpectrum.le_iff_specializes _ _).trans
    ⟨fun h _ ↦ h, fun h ↦ h PUnit.unit⟩

/-- `Fun_*(pt, Spec R)` is the nerve of the set of prime ideals of `R` ordered by inclusion. A prime
ideal `𝔭` corresponds to the `g_*` such that `𝔭 ∈ V` iff `V ⊈ g_* ∅`. -/
theorem exists_points_spec_iso (R : Type) [CommRing R] :
    ∃ Θ : (geometricMorphisms (nerve (Opens PUnit.{1})) (nerve (Opens (PrimeSpectrum R))) :
        SSet.{0}) ≅ nerve (PrimeSpectrum R), ∀ x (V : Opens (PrimeSpectrum R)),
      posetNerveEval Θ.hom x ∈ V ↔
        ¬ V ≤ posetNerveOrderHom ((functionSpaceVertexEquiv _ _).symm x.val) ⊥ := by
  obtain ⟨Θ, hΘ⟩ := exists_geometricMorphisms_nerve_iso
    ((pointsOfSpec R).symm.trans (specializationOrderIsoFrameHom PUnit (PrimeSpectrum R)))
  refine ⟨Θ, fun x V ↦ ?_⟩
  have h := hΘ x
  rw [OrderIso.trans_apply, specializationOrderIsoFrameHom_apply] at h
  rw [← h V ⊥]
  exact ⟨fun h h' ↦ h' (show PUnit.unit ∈ _ from h), fun h ↦ by_contra fun h' ↦ h fun _ hx ↦ h' hx⟩

/-! ### The pointwise order on homomorphisms -/

/-- An equivalence of nerves of partially ordered sets preserves least elements. -/
theorem exists_isLeast_of_equivalence {X : SSet.{0}} [X.Quasicategory] {P Q : Type}
    [PartialOrder P] [PartialOrder Q] {e : X ⟶ nerve P} (he : categoricalEquivalences e)
    {θ : X ⟶ nerve Q} (hθ : categoricalEquivalences θ) (h : ∃ p : P, ∀ p', p ≤ p') :
    ∃ q : Q, ∀ q', q ≤ q' := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations
    (trivialKanFibrations_of_categoricalEquivalences_nerve_poset e he)
  obtain ⟨t, ht⟩ := exists_section_of_trivialKanFibrations
    (trivialKanFibrations_of_categoricalEquivalences_nerve_poset θ hθ)
  obtain ⟨p, hp⟩ := h
  have hsp : posetNerveEval e (s.app (op ⦋0⦌) (nerveEquiv.symm p)) = p :=
    congrArg (fun k : nerve P ⟶ nerve P ↦ nerveEquiv (k.app (op ⦋0⦌) (nerveEquiv.symm p))) hs
  refine ⟨posetNerveEval θ (s.app (op ⦋0⦌) (nerveEquiv.symm p)), fun q' ↦ ?_⟩
  have htq : posetNerveEval θ (t.app (op ⦋0⦌) (nerveEquiv.symm q')) = q' :=
    congrArg (fun k : nerve Q ⟶ nerve Q ↦ nerveEquiv (k.app (op ⦋0⦌) (nerveEquiv.symm q'))) ht
  rw [← htq]
  exact posetNerveEval_le_of_categoricalEquivalences he θ (hsp.le.trans (hp _))

/-- `Spec ℤ` has no greatest prime ideal. -/
theorem not_exists_greatest_spec_int : ¬ ∃ p : PrimeSpectrum ℤ, ∀ q, q ≤ p := by
  rintro ⟨p, hp⟩
  have h (n : ℕ) (hn : n.Prime) : (n : ℤ) ∈ p.asIdeal :=
    hp ⟨Ideal.span {(n : ℤ)}, (Ideal.span_singleton_prime (by exact_mod_cast hn.ne_zero)).2
      (Nat.prime_iff_prime_int.1 hn)⟩ (Ideal.mem_span_singleton_self _)
  refine p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have := p.asIdeal.sub_mem (h 3 Nat.prime_three) (h 2 Nat.prime_two)
  norm_num at this
  exact this

/-- With the pointwise order on homomorphisms of locales, the first assertion of HTT Remark 6.4.5.3
fails for `X = pt` and `Y = Spec ℤ`. -/
theorem not_exists_equivalence_pointwise_order :
    ¬ ∃ θ : (geometricMorphisms (nerve (Opens PUnit.{1})) (nerve (Opens (PrimeSpectrum ℤ))) :
        SSet.{0}) ⟶ nerve (FrameHom (Opens (PrimeSpectrum ℤ)) (Opens PUnit.{1})),
      categoricalEquivalences θ := by
  rintro ⟨θ, hθ⟩
  obtain ⟨Θ, -⟩ := exists_points_spec_iso ℤ
  have : (geometricMorphisms (nerve (Opens PUnit.{1})) (nerve (Opens (PrimeSpectrum ℤ))) :
      SSet.{0}).Quasicategory := quasicategory_geometricMorphisms_nerve _ _
  obtain ⟨f, hf⟩ := exists_isLeast_of_equivalence (categoricalEquivalences.of_isIso Θ.hom) hθ
    ⟨⊥, fun _ ↦ bot_le⟩
  let r := (specializationOrderIsoFrameHom PUnit.{1} (PrimeSpectrum ℤ)).symm.trans (pointsOfSpec ℤ)
  exact not_exists_greatest_spec_int ⟨r (toDual f), fun q ↦ by
    rw [← r.symm_apply_le]
    exact hf (ofDual (r.symm q))⟩

/-! ### An infinite set with the cofinite topology -/

/-- `ℕ` with the cofinite topology. -/
abbrev Cof := CofiniteTopology ℕ

theorem isOpen_compl_singleton (a : Cof) : IsOpen ({a}ᶜ : Set Cof) :=
  CofiniteTopology.isOpen_iff.2 fun _ ↦ by rw [compl_compl]; exact Set.finite_singleton a

instance : T1Space Cof := ⟨fun a ↦ ⟨isOpen_compl_singleton a⟩⟩

/-- The generic point of the locale `Opens Cof`: the inverse image of `V` is nonempty iff `V` is. -/
def genericPoint : FrameHom (Opens Cof) (Opens PUnit.{1}) where
  toFun V := ⟨{_x | (V : Set Cof).Nonempty}, isOpen_discrete _⟩
  map_inf' U V := by
    ext x
    refine ⟨fun ⟨y, hU, hV⟩ ↦ ⟨⟨y, hU⟩, ⟨y, hV⟩⟩, fun ⟨hU, hV⟩ ↦ ?_⟩
    exact nonempty_preirreducible_inter U.isOpen V.isOpen hU hV
  map_top' := by
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨CofiniteTopology.of 0, trivial⟩⟩
  map_sSup' s := by
    ext x
    refine Iff.trans ?_ (Opens.mem_sSup.trans Set.exists_mem_image).symm
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨V, hV, hyV⟩ := Opens.mem_sSup.1 hy
      exact ⟨V, hV, y, hyV⟩
    · rintro ⟨V, hV, y, hyV⟩
      exact ⟨y, Opens.mem_sSup.2 ⟨V, hV, hyV⟩⟩

/-- `Fun_*(pt, Y)` is not the nerve of the set of continuous maps `pt → Y` ordered by specialization
if `Y` is `ℕ` with the cofinite topology. -/
theorem not_exists_equivalence_cofinite :
    ¬ ∃ θ : (geometricMorphisms (nerve (Opens PUnit.{1})) (nerve (Opens Cof)) : SSet.{0}) ⟶
        nerve (SpecializationOrderedMap PUnit.{1} Cof), categoricalEquivalences θ := by
  rintro ⟨θ, hθ⟩
  obtain ⟨Θ, -⟩ := exists_geometricMorphisms_nerve_iso (A := Opens PUnit.{1}) (B := Opens Cof)
    (OrderIso.refl _)
  have : (geometricMorphisms (nerve (Opens PUnit.{1})) (nerve (Opens Cof)) :
      SSet.{0}).Quasicategory := quasicategory_geometricMorphisms_nerve _ _
  -- The homomorphism `f^{-1}` of the point `0` is strictly smaller than the generic point.
  let f : C(PUnit.{1}, Cof) := ContinuousMap.const _ (CofiniteTopology.of 0)
  have hle : Opens.comap f ≤ genericPoint := fun V _ hx ↦ ⟨_, hx⟩
  have hnle : ¬ genericPoint ≤ Opens.comap f := fun h ↦
    (h ⟨{CofiniteTopology.of 0}ᶜ, isOpen_compl_singleton _⟩
      (show PUnit.unit ∈ _ from ⟨CofiniteTopology.of 1, by simp⟩)) rfl
  -- So the two points give vertices `x` and `y` with an edge `x ⟶ y` and no edge `y ⟶ x`.
  let v (h : FrameHom (Opens Cof) (Opens PUnit.{1})) :=
    Θ.inv.app (op ⦋0⦌) (nerveEquiv.symm (toDual h))
  have hv (h) : posetNerveEval Θ.hom (v h) = toDual h :=
    congrArg (fun k : nerve _ ⟶ nerve _ ↦ nerveEquiv (k.app (op ⦋0⦌) (nerveEquiv.symm (toDual h))))
      Θ.inv_hom_id
  have h₁ : posetNerveEval θ (v genericPoint) ≤ posetNerveEval θ (v (Opens.comap f)) :=
    posetNerveEval_le_of_categoricalEquivalences (categoricalEquivalences.of_isIso Θ.hom) θ
      (by rw [hv, hv]; exact hle)
  have h₂ : posetNerveEval θ (v (Opens.comap f)) ≤ posetNerveEval θ (v genericPoint) :=
    fun x ↦ specializes_of_eq (h₁ x).eq.symm
  have h₃ := posetNerveEval_le_of_categoricalEquivalences hθ Θ.hom h₂
  rw [hv, hv] at h₃
  exact hnle h₃

end

end HigherToposTheoryExamples.ZeroTopoiGeometricMorphisms

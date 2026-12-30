module

public import HigherToposTheory.Chapter7.NisnevichClosedPointFactorization
public import HigherToposTheory.Chapter7.NisnevichClosedComplement
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Sites.BigZariski

/-!
# The separating Zariski cover of a Nisnevich self-overlap

Let `U ⟶ X` be an open immersion and `V ⟶ X` an étale map that becomes
an isomorphism over a supplied closed complement of `U`. A point of the
actual self-overlap `V ×[X] V` lies in either the diagonal or its pullback
over `U`. Testing the point by its own residue-field inclusion ensures
that the two lifts outside `U` agree as scheme maps, including their residue
field data.

The two original covering legs lift every field-valued point. The two
separating arrows are open immersions and generate a covering sieve
for the original Zariski topology on schemes. This is the geometric input
to the Type-valued distinguished-square descent argument of Hub #3771,
towards HTT Remark 7.2.4.22 (April 2017, printed p. 749) and the upper
Nisnevich distinguished squares of Voevodsky's cd-structure.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace HigherToposTheory.NisnevichGeometricCover

noncomputable section

variable {U V X Z : Scheme.{u}}

/-- If the base change of `p` over a closed subscheme is an isomorphism,
two actual lifts of a field point supported there coincide. -/
theorem equal_field_lifts_over_closed (p : V ⟶ X) (c : Z ⟶ X)
    [IsClosedImmersion c] [IsIso (pullback.snd p c)]
    {K : Type u} [Field K] (a b : Spec (.of K) ⟶ V)
    (h : a ≫ p = b ≫ p) (hx : (a ≫ p) (closedPoint K) ∈ Set.range c) :
    a = b := by
  obtain ⟨t, ht⟩ := exists_factor_fieldPoint_closed c (a ≫ p) hx
  let l₁ : Spec (.of K) ⟶ pullback p c := pullback.lift a t ht.symm
  let l₂ : Spec (.of K) ⟶ pullback p c := pullback.lift b t (h.symm.trans ht.symm)
  have he : l₁ = l₂ := (cancel_mono (pullback.snd p c)).1 (by simp [l₁, l₂])
  simpa [l₁, l₂] using congrArg (fun l ↦ l ≫ pullback.fst p c) he

/-- The original binary family has the field-valued lifting property.
A field point in the open part factors through the open immersion. A field
point outside it factors through the supplied closed complement and lifts
along the original isomorphism on the pullback. -/
theorem binary_fieldPoint_lifts (j : U ⟶ X) (p : V ⟶ X) (c : Z ⟶ X)
    [IsOpenImmersion j] [IsClosedImmersion c] [IsIso (pullback.snd p c)]
    (hc : Set.range c = (Set.range j)ᶜ) {K : Type u} [Field K]
    (t : Spec (.of K) ⟶ X) :
    (∃ a : Spec (.of K) ⟶ U, a ≫ j = t) ∨
      (∃ b : Spec (.of K) ⟶ V, b ≫ p = t) := by
  by_cases hx : t (closedPoint K) ∈ Set.range j
  · exact Or.inl (exists_factor_fieldPoint_open j t hx)
  · have hx' : t (closedPoint K) ∈ Set.range c := by
      rw [hc]
      exact hx
    obtain ⟨s, hs⟩ := exists_factor_fieldPoint_closed c t hx'
    refine Or.inr ⟨s ≫ inv (pullback.snd p c) ≫ pullback.fst p c, ?_⟩
    rw [Category.assoc, Category.assoc, pullback.condition,
      IsIso.inv_hom_id_assoc, hs]

/-- In particular, the field-valued tests lift for the canonical reduced
closed complement condition of a distinguished square. -/
theorem binary_fieldPoint_lifts_of_closedComplement
    (j : U ⟶ X) (p : V ⟶ X) [IsOpenImmersion j]
    [IsIso (pullback.snd p (closedComplementι j))] {K : Type u} [Field K]
    (t : Spec (.of K) ⟶ X) :
    (∃ a : Spec (.of K) ⟶ U, a ≫ j = t) ∨
      (∃ b : Spec (.of K) ⟶ V, b ≫ p = t) :=
  binary_fieldPoint_lifts j p (closedComplementι j) (range_closedComplementι j) t

/-- The part of the actual self-overlap lying over the open leg. -/
abbrev selfOverlapOpenMap (j : U ⟶ X) (p : V ⟶ X) :
    pullback j (pullback.fst p p ≫ p) ⟶ pullback p p :=
  pullback.snd j (pullback.fst p p ≫ p)

set_option backward.isDefEq.respectTransparency false in
/-- For the actual supplied complement on which the second leg is an
isomorphism, the diagonal and the original open part of the self-overlap
are jointly surjective on points. The diagonal argument uses the field
point of the overlap itself. -/
theorem separating_arrows_cover_points (j : U ⟶ X) (p : V ⟶ X) (c : Z ⟶ X)
    [IsOpenImmersion j] [IsClosedImmersion c] [IsIso (pullback.snd p c)]
    (hc : Set.range c = (Set.range j)ᶜ) (r : ↥(pullback p p : Scheme.{u})) :
    r ∈ Set.range (pullback.diagonal p) ∨ r ∈ Set.range (selfOverlapOpenMap j p) := by
  let R : Scheme.{u} := pullback p p
  let K : Type u := R.residueField r
  let : Field K := inferInstanceAs (Field (R.residueField r))
  let t : Spec (.of K) ⟶ R := R.fromSpecResidueField r
  let a : Spec (.of K) ⟶ V := t ≫ pullback.fst p p
  let b : Spec (.of K) ⟶ V := t ≫ pullback.snd p p
  have ht : t (closedPoint K) = r := Scheme.fromSpecResidueField_apply _ _
  have hab : a ≫ p = b ≫ p := by
    simp only [a, b, Category.assoc, pullback.condition]
  by_cases hx : (a ≫ p) (closedPoint K) ∈ Set.range j
  · obtain ⟨l, hl⟩ := exists_factor_fieldPoint_open j (a ≫ p) hx
    have hs : l ≫ j = t ≫ (pullback.fst p p ≫ p) := by
      simpa only [a, Category.assoc] using hl
    let s : Spec (.of K) ⟶ pullback j (pullback.fst p p ≫ p) := pullback.lift l t hs
    right
    refine ⟨s (closedPoint K), ?_⟩
    change (s ≫ pullback.snd j (pullback.fst p p ≫ p)) (closedPoint K) = r
    rw [show s ≫ pullback.snd j (pullback.fst p p ≫ p) = t from
      pullback.lift_snd l t hs]
    exact ht
  · have hx' : (a ≫ p) (closedPoint K) ∈ Set.range c := by
      rw [hc]
      exact hx
    have he := equal_field_lifts_over_closed p c a b hab hx'
    have hd : a ≫ pullback.diagonal p = t := by
      apply pullback.hom_ext
      · simp [a]
      · simpa only [Category.assoc, pullback.diagonal_snd, Category.comp_id] using he
    left
    refine ⟨a (closedPoint K), ?_⟩
    change (a ≫ pullback.diagonal p) (closedPoint K) = r
    rw [hd, ht]

/-- The literal diagonal and open-part arrows form a Zariski covering sieve
of the actual scheme self-pullback. -/
theorem separating_sieve_mem_zariskiTopology
    (j : U ⟶ X) (p : V ⟶ X) (c : Z ⟶ X)
    [IsOpenImmersion j] [Etale p] [IsClosedImmersion c] [IsIso (pullback.snd p c)]
    (hc : Set.range c = (Set.range j)ᶜ) :
    Sieve.ofTwoArrows (pullback.diagonal p) (selfOverlapOpenMap j p) ∈
      Scheme.zariskiTopology (pullback p p) := by
  apply Precoverage.generate_mem_toGrothendieck
  rw [Scheme.ofArrows_mem_precoverage_iff]
  constructor
  · intro r
    rcases separating_arrows_cover_points j p c hc r with h | h
    · exact ⟨WalkingPair.left, h⟩
    · exact ⟨WalkingPair.right, h⟩
  · intro i
    cases i
    · exact inferInstanceAs (IsOpenImmersion (pullback.diagonal p))
    · exact inferInstanceAs (IsOpenImmersion (selfOverlapOpenMap j p))

/-- The canonical reduced closed complement condition for an étale
distinguished square suffices for the actual separating Zariski sieve. -/
theorem separating_sieve_mem_zariskiTopology_of_closedComplement
    (j : U ⟶ X) (p : V ⟶ X) [IsOpenImmersion j] [Etale p]
    [IsIso (pullback.snd p (closedComplementι j))] :
    Sieve.ofTwoArrows (pullback.diagonal p) (selfOverlapOpenMap j p) ∈
      Scheme.zariskiTopology (pullback p p) :=
  separating_sieve_mem_zariskiTopology j p (closedComplementι j) (range_closedComplementι j)

/-- The separating family covers for every topology containing the original
Zariski topology on schemes, as needed for the binary sheaf calculation. -/
theorem separating_sieve_mem_of_zariskiTopology_le
    (j : U ⟶ X) (p : V ⟶ X) (c : Z ⟶ X)
    [IsOpenImmersion j] [Etale p] [IsClosedImmersion c] [IsIso (pullback.snd p c)]
    (hc : Set.range c = (Set.range j)ᶜ)
    (J : GrothendieckTopology Scheme.{u}) (hJ : Scheme.zariskiTopology ≤ J) :
    Sieve.ofTwoArrows (pullback.diagonal p) (selfOverlapOpenMap j p) ∈ J (pullback p p) :=
  hJ _ (separating_sieve_mem_zariskiTopology j p c hc)

end

end HigherToposTheory.NisnevichGeometricCover

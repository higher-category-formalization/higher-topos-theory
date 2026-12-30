module

import HigherToposTheory.Chapter7.NisnevichGeometricCover
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.Data.Rat.Defs

/-!
# Both parts of the separating family can be necessary

Take a one-point affine scheme S = Spec ℚ. Let X be the coproduct of two
copies of S, and V the coproduct of a doubled first summand and a single
second summand. The covering morphism V ⟶ X folds the doubled summand
and is the identity on the other. The first summand of X is open, with
the second as its nonempty closed complement. On that complement the
actual base change of the covering morphism is an isomorphism.

The cross-sheet point of the étale self-pullback cannot lie on the
diagonal. The point on the other summand lies outside the range of
the pullback to the open part. The geometric cover theorem applies to
these original scheme morphisms.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Set

namespace HigherToposTheory.Examples.NisnevichGeometricCover

noncomputable section

private abbrev S := Spec (CommRingCat.of ℚ)
private abbrev X := S ⨿ S
private abbrev V := (S ⨿ S) ⨿ S

private abbrev j : S ⟶ X := coprod.inl
private abbrev c : S ⟶ X := coprod.inr

private def fold : S ⨿ S ⟶ S := coprod.desc (𝟙 _) (𝟙 _)
private def p : V ⟶ X := coprod.map fold (𝟙 S)

private instance : Etale fold := by
  let : IsZariskiLocalAtSource @Etale.{0} :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ @RingHom.Etale inferInstance
  apply IsZariskiLocalAtSource.of_openCover (P := @Etale) (coprodOpenCover.{_,0} S S)
  rintro (_ | _)
  · change Etale ((coprod.inl : S ⟶ S ⨿ S) ≫ fold)
    rw [fold, coprod.inl_desc]
    infer_instance
  · change Etale ((coprod.inr : S ⟶ S ⨿ S) ≫ fold)
    rw [fold, coprod.inr_desc]
    infer_instance

instance : Etale p := by
  let : IsZariskiLocalAtSource @Etale.{0} :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ @RingHom.Etale inferInstance
  apply IsZariskiLocalAtSource.of_openCover (P := @Etale) (coprodOpenCover.{_,0} (S ⨿ S) S)
  rintro (_ | _)
  · change Etale ((coprod.inl : S ⨿ S ⟶ V) ≫ p)
    rw [p, coprod.inl_map]
    infer_instance
  · change Etale ((coprod.inr : S ⟶ V) ≫ p)
    rw [p, coprod.inr_map]
    infer_instance

theorem complement_range : Set.range c = (Set.range j)ᶜ :=
  (isCompl_range_inl_inr S S).symm.eq_compl

instance : IsClosedImmersion c := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [complement_range]
  exact j.isOpenEmbedding.isOpen_range.isClosed_compl

instance : IsIso (pullback.snd p c) := by
  have h : IsPullback (𝟙 S) (coprod.inr : S ⟶ V) c p :=
    isPullback_inr_inr_coprodMap fold (𝟙 S)
  exact IsIso.of_isIso_fac_left h.flip.isoPullback_hom_snd

/-- The canonical reduced complement also satisfies the isomorphism condition.
It factors through the second summand, which is itself an open immersion. -/
instance : IsIso (pullback.snd p (HigherToposTheory.NisnevichGeometricCover.closedComplementι j)) := by
  let d := HigherToposTheory.NisnevichGeometricCover.closedComplementι j
  have hd : Set.range d ⊆ Set.range c := by
    rw [show Set.range d = (Set.range j)ᶜ from
      HigherToposTheory.NisnevichGeometricCover.range_closedComplementι j, complement_range]
  let l := IsOpenImmersion.lift c d hd
  have h : IsPullback (𝟙 S) (coprod.inr : S ⟶ V) c p :=
    isPullback_inr_inr_coprodMap fold (𝟙 S)
  have hl : IsPullback l (𝟙 _) (𝟙 _) l := IsPullback.of_id_snd
  have h' : IsPullback (l ≫ (coprod.inr : S ⟶ V)) (𝟙 _) p d := by
    simpa only [l, Category.id_comp, IsOpenImmersion.lift_fac] using hl.paste_horiz h.flip
  exact IsIso.of_isIso_fac_left h'.isoPullback_hom_snd

theorem proper_complement :
    (Set.range j).Nonempty ∧ (Set.range c).Nonempty ∧ (Set.range j) ≠ univ := by
  let x : S := IsLocalRing.closedPoint ℚ
  refine ⟨⟨j x, mem_range_self x⟩, ⟨c x, mem_range_self x⟩, ?_⟩
  intro h
  have he := (isCompl_range_inl_inr S S).disjoint
  exact Set.disjoint_left.mp he (h ▸ mem_univ (c x)) (mem_range_self x)

theorem p_not_mono : ¬ Mono p := by
  intro hp
  let a : S ⟶ V := (coprod.inl : S ⟶ S ⨿ S) ≫ coprod.inl
  let b : S ⟶ V := (coprod.inr : S ⟶ S ⨿ S) ≫ coprod.inl
  have h : a = b := by
    apply (cancel_mono p).1
    simp [a, b, p, fold]
  have h' : (coprod.inl : S ⟶ S ⨿ S) = coprod.inr :=
    (cancel_mono (coprod.inl : S ⨿ S ⟶ V)).1 h
  have he := congrArg (fun f : S ⟶ S ⨿ S ↦ f (IsLocalRing.closedPoint ℚ)) h'
  exact inl_ne_inr S S _ _ he

/-- The actual point of the self-overlap on the two different sheets over the
open summand is outside the range of the diagonal. -/
theorem diagonal_alone_does_not_cover :
    ∃ z : ↥(pullback p p : Scheme), z ∉ Set.range (pullback.diagonal p) := by
  let a : S ⟶ V := (coprod.inl : S ⟶ S ⨿ S) ≫ coprod.inl
  let b : S ⟶ V := (coprod.inr : S ⟶ S ⨿ S) ≫ coprod.inl
  have h : a ≫ p = b ≫ p := by simp [a, b, p, fold]
  let l : S ⟶ pullback p p := pullback.lift a b h
  let x : S := IsLocalRing.closedPoint ℚ
  refine ⟨l x, ?_⟩
  rintro ⟨y, hy⟩
  have hd₁ : pullback.fst p p (pullback.diagonal p y) = y :=
    congrArg (fun f : V ⟶ V => f y) (pullback.diagonal_fst p)
  have hd₂ : pullback.snd p p (pullback.diagonal p y) = y :=
    congrArg (fun f : V ⟶ V => f y) (pullback.diagonal_snd p)
  have hl₁ : pullback.fst p p (l x) = a x :=
    congrArg (fun f : S ⟶ V => f x) (pullback.lift_fst a b h)
  have hl₂ : pullback.snd p p (l x) = b x :=
    congrArg (fun f : S ⟶ V => f x) (pullback.lift_snd a b h)
  have hfst := hd₁.symm.trans ((congrArg (fun z => pullback.fst p p z) hy).trans hl₁)
  have hsnd := hd₂.symm.trans ((congrArg (fun z => pullback.snd p p z) hy).trans hl₂)
  have hab := hfst.symm.trans hsnd
  change (coprod.inl : S ⨿ S ⟶ V) ((coprod.inl : S ⟶ S ⨿ S) x) =
    (coprod.inl : S ⨿ S ⟶ V) ((coprod.inr : S ⟶ S ⨿ S) x) at hab
  exact inl_ne_inr S S x x ((coprod.inl : S ⨿ S ⟶ V).isOpenEmbedding.injective hab)

/-- The point of the diagonal over the closed complement is outside the
range of the pullback to the open part. -/
theorem open_part_alone_does_not_cover :
    ∃ z : ↥(pullback p p : Scheme),
      z ∉ Set.range (pullback.snd j (pullback.fst p p ≫ p)) := by
  let x : S := IsLocalRing.closedPoint ℚ
  let y := (coprod.inr : S ⟶ V) x
  refine ⟨pullback.diagonal p y, ?_⟩
  rintro ⟨s, hs⟩
  let q := pullback.fst p p ≫ p
  have hcond : j (pullback.fst j q s) = q (pullback.snd j q s) :=
    congrArg (fun f : pullback j q ⟶ X => f s) pullback.condition
  have e := hcond.trans (congrArg (fun z => q z) hs)
  change j (pullback.fst j q s) = p (pullback.fst p p (pullback.diagonal p y)) at e
  have hd : pullback.fst p p (pullback.diagonal p y) = y :=
    congrArg (fun f : V ⟶ V => f y) (pullback.diagonal_fst p)
  rw [hd] at e
  have hp : p y = c x := by
    change ((coprod.inr : S ⟶ V) ≫ p) x = c x
    rw [p, coprod.inr_map, Category.id_comp]
  exact inl_ne_inr S S _ x (e.trans hp)

/-- The literal two-arrow sieve is a Zariski cover of the actual
self-pullback in this example. -/
theorem actual_separating_cover :
    Sieve.ofTwoArrows (pullback.diagonal p)
      (pullback.snd j (pullback.fst p p ≫ p)) ∈ Scheme.zariskiTopology (pullback p p) :=
  HigherToposTheory.NisnevichGeometricCover.separating_sieve_mem_zariskiTopology
    j p c complement_range

/-- The same two-arrow sieve covers via the canonical reduced complement. -/
theorem actual_separating_cover_of_closedComplement :
    Sieve.ofTwoArrows (pullback.diagonal p)
      (pullback.snd j (pullback.fst p p ≫ p)) ∈ Scheme.zariskiTopology (pullback p p) :=
  HigherToposTheory.NisnevichGeometricCover.separating_sieve_mem_zariskiTopology_of_closedComplement
    j p

/-- Every field-valued point of the original base lifts along one of the
original binary covering legs. -/
theorem actual_binary_fieldPoint_lifts {K : Type} [Field K] (t : Spec (.of K) ⟶ X) :
    (∃ a : Spec (.of K) ⟶ S, a ≫ j = t) ∨ (∃ b : Spec (.of K) ⟶ V, b ≫ p = t) :=
  HigherToposTheory.NisnevichGeometricCover.binary_fieldPoint_lifts_of_closedComplement j p t

end

end HigherToposTheory.Examples.NisnevichGeometricCover

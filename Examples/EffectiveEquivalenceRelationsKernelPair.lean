module

import HigherToposTheory.Chapter6.EffectiveEquivalenceRelationsKernelPair

/-!
# Examples for the kernel-pair criterion of HTT Example 6.4.3.3

1. **The criterion holds without pullbacks (`SmallNE`).** In the small category of nonempty finite
   ordinals and all functions, every morphism has a kernel pair, because the set-theoretic kernel
   pair contains the diagonal and is therefore nonempty. Hence the comparison of 1-efficient
   groupoid objects with internal equivalence relations is a categorical equivalence there
   (`isCategoricalEquivalence_comparison_smallNE`), although `SmallNE` has no pullback of two
   distinct points (`not_hasPullbacks_smallNE`). This case was pointed out by `@Yonoha` in
   [Hub #3698](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3698#issuecomment-8127014137).
2. **The criterion fails, and degree two for one relation is not enough (`BoundedFin8`).** In the
   small category of finite ordinals of cardinality at most `8`, the total relation
   `Bool × Bool ⇉ Bool` has a representing object for related triples, of cardinality `8`
   (`boolRelTripleRep`), so its first projection has a kernel pair. Related `4`-tuples would need
   an object of cardinality `16` (`not_hasFiniteChainRepresentations_boolRel`). By the criterion
   some other equivalence relation of `BoundedFin8` has a first projection with no kernel pair
   (`exists_not_hasPullback_fst_boundedFin8`), and the comparison is not a categorical equivalence
   (`not_isCategoricalEquivalence_comparison_boundedFin8`).
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.EffectiveEquivalenceRelationsComplete
open scoped Simplicial

namespace HigherToposTheory.Examples.EffectiveEquivalenceRelationsKernelPair

noncomputable section

/-! ### 1. Nonempty finite ordinals -/

/-- The small category of nonempty finite ordinals and all functions. -/
private abbrev SmallNE : Type := { n : ℕ // 0 < n }

private instance : SmallCategory SmallNE where
  Hom a b := Fin a.1 → Fin b.1
  id _ := id
  comp f g := g ∘ f

/-- `SmallNE` has no pullback of the two points of a two-element set. -/
theorem not_hasPullbacks_smallNE : ¬ HasPullbacks SmallNE := by
  intro h
  let one : SmallNE := ⟨1, by omega⟩
  let two : SmallNE := ⟨2, by omega⟩
  let l : one ⟶ two := fun _ ↦ (0 : Fin 2)
  let r : one ⟶ two := fun _ ↦ (1 : Fin 2)
  let P : SmallNE := pullback l r
  have hcond := congrFun (pullback.condition (f := l) (g := r)) ⟨0, P.2⟩
  change (0 : Fin 2) = 1 at hcond
  exact absurd hcond (by decide)

/-- Every morphism of `SmallNE` has a kernel pair. -/
theorem hasPullback_self_smallNE {a b : SmallNE} (f : a ⟶ b) : HasPullback f f := by
  let S : Type := { p : Fin a.1 × Fin a.1 // f p.1 = f p.2 }
  have : Nonempty S := ⟨⟨(⟨0, a.2⟩, ⟨0, a.2⟩), rfl⟩⟩
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let P : SmallNE := ⟨Fintype.card S, Fintype.card_pos⟩
  let p₁ : P ⟶ a := fun x ↦ (e.symm x).1.1
  let p₂ : P ⟶ a := fun x ↦ (e.symm x).1.2
  have hw : p₁ ≫ f = p₂ ≫ f := funext fun x ↦ (e.symm x).2
  have hP : IsPullback p₁ p₂ f f :=
    ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
      (fun s ↦ fun x ↦ e ⟨(s.fst x, s.snd x), congrFun s.condition x⟩)
      (fun s ↦ funext fun x ↦ by
        change (e.symm (e ⟨(s.fst x, s.snd x), _⟩)).1.1 = s.fst x
        rw [e.symm_apply_apply])
      (fun s ↦ funext fun x ↦ by
        change (e.symm (e ⟨(s.fst x, s.snd x), _⟩)).1.2 = s.snd x
        rw [e.symm_apply_apply])
      (fun s m hm₁ hm₂ ↦ funext fun x ↦ by
        apply e.symm.injective
        rw [e.symm_apply_apply]
        exact Subtype.ext (Prod.ext (congrFun hm₁ x) (congrFun hm₂ x)))⟩⟩
  exact hP.hasPullback

/-- On `SmallNE` the comparison of HTT Example 6.4.3.3 is a categorical equivalence, although
`SmallNE` does not have pullbacks. -/
theorem isCategoricalEquivalence_comparison_smallNE :
    SimplicialMap.IsCategoricalEquivalence (oneEfficientGroupoidNerveComparison SmallNE) :=
  (isCategoricalEquivalence_oneEfficientGroupoidNerveComparison_iff SmallNE).2
    fun E ↦ hasPullback_self_smallNE E.fst

/-! ### 2. Finite ordinals of cardinality at most `8` -/

/-- The small category of finite ordinals of cardinality at most `8` and all functions. -/
private abbrev BoundedFin8 : Type := { n : ℕ // n ≤ 8 }

private instance : SmallCategory BoundedFin8 where
  Hom a b := Fin a.1 → Fin b.1
  id _ := id
  comp f g := g ∘ f

private abbrev b8Unit : BoundedFin8 := ⟨1, by omega⟩
private abbrev b8Bool : BoundedFin8 := ⟨2, by omega⟩
private abbrev b8Square : BoundedFin8 := ⟨4, by omega⟩
private abbrev b8Cube : BoundedFin8 := ⟨8, by omega⟩

private def b8Fst : b8Square ⟶ b8Bool :=
  fun k ↦ (⟨k.1 / 2, by have hk : k.1 < 4 := k.2; omega⟩ : Fin 2)

private def b8Snd : b8Square ⟶ b8Bool :=
  fun k ↦ (⟨k.1 % 2, by omega⟩ : Fin 2)

private def b8Pair {W : BoundedFin8} (a b : W ⟶ b8Bool) : W ⟶ b8Square :=
  fun x ↦ (⟨2 * (a x).1 + (b x).1, by
    have ha : (a x).1 < 2 := (a x).2
    have hb : (b x).1 < 2 := (b x).2
    omega⟩ : Fin 4)

private theorem b8Pair_fst {W : BoundedFin8} (a b : W ⟶ b8Bool) : b8Pair a b ≫ b8Fst = a := by
  funext x
  apply Fin.ext
  change (2 * (a x).1 + (b x).1) / 2 = (a x).1
  have hb : (b x).1 < 2 := (b x).2
  omega

private theorem b8Pair_snd {W : BoundedFin8} (a b : W ⟶ b8Bool) : b8Pair a b ≫ b8Snd = b := by
  funext x
  apply Fin.ext
  change (2 * (a x).1 + (b x).1) % 2 = (b x).1
  have hb : (b x).1 < 2 := (b x).2
  omega

/-- The total equivalence relation `Bool × Bool ⇉ Bool` in `BoundedFin8`. -/
private def boolRel : InternalEquivalenceRelation BoundedFin8 where
  obj := b8Bool
  rel := b8Square
  fst := b8Fst
  snd := b8Snd
  isHomEquivalenceRelation := by
    refine ⟨⟨fun {_} f g h1 h2 ↦ ?_⟩, fun W ↦ ⟨?_, ?_, ?_⟩⟩
    · funext x
      apply Fin.ext
      have h1x := congrArg Fin.val (congrFun h1 x)
      have h2x := congrArg Fin.val (congrFun h2 x)
      change (f x).1 / 2 = (g x).1 / 2 at h1x
      change (f x).1 % 2 = (g x).1 % 2 at h2x
      omega
    · intro a; exact ⟨b8Pair a a, b8Pair_fst a a, b8Pair_snd a a⟩
    · intro a b _; exact ⟨b8Pair b a, b8Pair_fst b a, b8Pair_snd b a⟩
    · intro a b c _ _; exact ⟨b8Pair a c, b8Pair_fst a c, b8Pair_snd a c⟩

/-- Any two morphisms into `Bool` are related for the total relation. -/
private theorem related_boolRel {W : BoundedFin8} (a b : W ⟶ b8Bool) : Related boolRel a b :=
  ⟨b8Pair a b, b8Pair_fst a b, b8Pair_snd a b⟩

/-- The three binary digits of an element of an eight-element set. -/
private def b8Digit (i : Fin 3) : b8Cube ⟶ b8Bool :=
  fun k ↦ (⟨k.1 / 2 ^ (2 - i.1) % 2, by omega⟩ : Fin 2)

/-- Related triples of the total relation are represented by an eight-element set. -/
def boolRelTripleRep : RelationChainRep boolRel (Fin 3) where
  pt := b8Cube
  leg := b8Digit
  rel i j := related_boolRel _ _
  uniq f g hfg := by
    funext x
    apply Fin.ext
    have h0 := congrArg Fin.val (congrFun (hfg 0) x)
    have h1 := congrArg Fin.val (congrFun (hfg 1) x)
    have h2 := congrArg Fin.val (congrFun (hfg 2) x)
    change (f x).1 / 2 ^ 2 % 2 = (g x).1 / 2 ^ 2 % 2 at h0
    change (f x).1 / 2 ^ 1 % 2 = (g x).1 / 2 ^ 1 % 2 at h1
    change (f x).1 / 2 ^ 0 % 2 = (g x).1 / 2 ^ 0 % 2 at h2
    have hf : (f x).1 < 8 := (f x).2
    have hg : (g x).1 < 8 := (g x).2
    omega
  existsLift {W} a _ := by
    let a' : Fin 3 → Fin W.1 → Fin 2 := a
    refine ⟨fun x ↦ (⟨4 * (a' 0 x).1 + 2 * (a' 1 x).1 + (a' 2 x).1, by omega⟩ : Fin 8),
      fun i ↦ funext fun x ↦ Fin.ext ?_⟩
    have h0 : (a' 0 x).1 < 2 := (a' 0 x).2
    have h1 : (a' 1 x).1 < 2 := (a' 1 x).2
    have h2 : (a' 2 x).1 < 2 := (a' 2 x).2
    fin_cases i
    · change (4 * (a' 0 x).1 + 2 * (a' 1 x).1 + (a' 2 x).1) / 2 ^ 2 % 2 = (a' 0 x).1
      omega
    · change (4 * (a' 0 x).1 + 2 * (a' 1 x).1 + (a' 2 x).1) / 2 ^ 1 % 2 = (a' 1 x).1
      omega
    · change (4 * (a' 0 x).1 + 2 * (a' 1 x).1 + (a' 2 x).1) / 2 ^ 0 % 2 = (a' 2 x).1
      omega

/-- The first projection of the total relation has a kernel pair in `BoundedFin8`. -/
theorem hasPullback_fst_boolRel : HasPullback boolRel.fst boolRel.fst :=
  boolRelTripleRep.hasPullback_fst

/-- Related `4`-tuples of the total relation are not representable in `BoundedFin8`: the
sixteen `4`-tuples of points of `Bool` would be distinct points of the representing object. -/
theorem not_hasFiniteChainRepresentations_boolRel : ¬ HasFiniteChainRepresentations boolRel := by
  intro h
  obtain ⟨A⟩ := h 3
  let pts (v : Fin 4 → Fin 2) : Fin 4 → (b8Unit ⟶ b8Bool) := fun i _ ↦ v i
  choose m hm using fun v : Fin 4 → Fin 2 ↦
    A.existsLift (pts v) (fun i j ↦ related_boolRel _ _)
  let g : (Fin 4 → Fin 2) → Fin A.pt.1 := fun v ↦ m v 0
  let leg : Fin 4 → Fin A.pt.1 → Fin 2 := A.leg
  have hleg (v : Fin 4 → Fin 2) (i : Fin 4) : leg i (g v) = v i := congrFun (hm v i) 0
  have hg : Function.Injective g := by
    intro v w hvw
    funext i
    rw [← hleg v i, ← hleg w i, hvw]
  have hcard := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ] at hcard
  have := A.pt.2
  omega

/-- Some equivalence relation of `BoundedFin8` has a first projection without a kernel pair. It
cannot be `boolRel`, by `hasPullback_fst_boolRel`. -/
theorem exists_not_hasPullback_fst_boundedFin8 :
    ∃ E : InternalEquivalenceRelation BoundedFin8, ¬ HasPullback E.fst E.fst :=
  not_forall.1 fun h ↦ not_hasFiniteChainRepresentations_boolRel
    (hasFiniteChainRepresentations_of_forall_hasPullback_fst h boolRel)

/-- On `BoundedFin8` the comparison of HTT Example 6.4.3.3 is not a categorical equivalence. -/
theorem not_isCategoricalEquivalence_comparison_boundedFin8 :
    ¬ SimplicialMap.IsCategoricalEquivalence (oneEfficientGroupoidNerveComparison BoundedFin8) := by
  intro h
  obtain ⟨E, hE⟩ := exists_not_hasPullback_fst_boundedFin8
  exact hE ((isCategoricalEquivalence_oneEfficientGroupoidNerveComparison_iff BoundedFin8).1 h E)

end

end HigherToposTheory.Examples.EffectiveEquivalenceRelationsKernelPair

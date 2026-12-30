module

import HigherToposTheory.Chapter6.EffectiveEquivalenceRelationsComplete

/-!
# Positive witnesses and negative controls for `EffectiveEquivalenceRelationsComplete` (HTT 6.4.3.3)

1. **Positive witness WITHOUT `[HasPullbacks D]` (`SmallNE`):** the small category of nonempty
   finite ordinals (`{ n : ℕ // 0 < n }` with arbitrary functions) fails `HasPullbacks` (two
   distinct point inclusions `1 ⟶ 2` have no pullback because the empty set is omitted). Yet the
   total equivalence relation `neBoolRel` (`4 ⇉ 2`, i.e., `Bool × Bool ⇉ Bool`) satisfies
   `HasFiniteChainRepresentations` via `2^(n + 1)`-element chain objects, lies in the essential
   image of `oneEfficientGroupoidToRelation SmallNE`, and produces a genuine non-constant
   1-efficient groupoid object in `nerve SmallNE` (`δ 1 ≠ δ 0`), demonstrating that
   `HasFiniteChainRepresentations` is strictly weaker than global `[HasPullbacks D]`.
   (Small-category adaptation of `@Yonoha`'s `NEType` fixture in
   [Hub #3698 comment 8030441069](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3698#issuecomment-8030441069).)
2. **Negative control — non-representability obstruction (`BoundedFin16`):** the small category of
   finite ordinals of cardinality `≤ 16` admits the indiscrete internal equivalence relation
   `b16BoolRel` (`4 ⇉ 2`), and even represents its chains in degrees `0, 1, 2, 3` (sizes `2, 4, 8, 16`),
   yet fails `HasFiniteChainRepresentations` at degree `n = 4` because any representing object would
   need cardinality `≥ 2^5 = 32 > 16`. Hence
   `b16BoolRel ∉ (oneEfficientGroupoidToRelation BoundedFin16).essImage`, proving that
   `oneEfficientGroupoidToRelation BoundedFin16` is NOT essentially surjective onto all of
   `InternalEquivalenceRelation BoundedFin16`.
   (Small-category adaptation of `@Yonoha`'s `≤ 16` counterexample in
   [Hub #3698 comment 7976896065](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3698#issuecomment-7976896065).)
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.EffectiveEquivalenceRelationsComplete
open scoped Simplicial

namespace HigherToposTheory.Examples.EffectiveEquivalenceRelationsComplete

noncomputable section

/-! ### 1. Positive witness WITHOUT `HasPullbacks`: nonempty finite ordinals `SmallNE` -/

/-- The small category of nonempty finite ordinals (`Fin n` for `n > 0` and all functions). -/
private abbrev SmallNE : Type := { n : ℕ // 0 < n }

private instance : SmallCategory SmallNE where
  Hom a b := Fin a.1 → Fin b.1
  id _ := id
  comp f g := g ∘ f

private abbrev neUnit : SmallNE := ⟨1, by omega⟩
private abbrev neBool : SmallNE := ⟨2, by omega⟩
private abbrev neSquare : SmallNE := ⟨4, by omega⟩

private def neLeftPt : neUnit ⟶ neBool := fun _ ↦ (⟨0, by decide⟩ : Fin 2)
private def neRightPt : neUnit ⟶ neBool := fun _ ↦ (⟨1, by decide⟩ : Fin 2)

/-- `SmallNE` does NOT have pullbacks: two distinct point inclusions `1 ⟶ 2` have no pullback. -/
private theorem not_hasPullbacks_smallNE : ¬ HasPullbacks SmallNE := by
  intro h
  have : HasPullbacks SmallNE := h
  let P : SmallNE := pullback neLeftPt neRightPt
  have hcond := congrFun (pullback.condition (f := neLeftPt) (g := neRightPt)) ⟨0, P.2⟩
  change (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ at hcond
  exact absurd (congrArg Fin.val hcond) (by decide)

private def neFst : neSquare ⟶ neBool :=
  fun k ↦ (⟨k.1 / 2, by have hk : k.1 < 4 := k.2; omega⟩ : Fin 2)
private def neSnd : neSquare ⟶ neBool :=
  fun k ↦ (⟨k.1 % 2, by omega⟩ : Fin 2)

private def nePair {W : SmallNE} (a b : W ⟶ neBool) : W ⟶ neSquare :=
  fun x ↦ (⟨2 * (a x).1 + (b x).1, by
    have ha : (a x).1 < 2 := (a x).2
    have hb : (b x).1 < 2 := (b x).2
    omega⟩ : Fin 4)

private theorem nePair_fst {W : SmallNE} (a b : W ⟶ neBool) :
    nePair a b ≫ neFst = a := by
  funext x
  apply Fin.ext
  change (2 * (a x).1 + (b x).1) / 2 = (a x).1
  have hb : (b x).1 < 2 := (b x).2
  omega

private theorem nePair_snd {W : SmallNE} (a b : W ⟶ neBool) :
    nePair a b ≫ neSnd = b := by
  funext x
  apply Fin.ext
  change (2 * (a x).1 + (b x).1) % 2 = (b x).1
  have hb : (b x).1 < 2 := (b x).2
  omega

/-- The total equivalence relation `Bool × Bool ⇉ Bool` inside `SmallNE`. -/
private def neBoolRel : InternalEquivalenceRelation SmallNE where
  obj := neBool
  rel := neSquare
  fst := neFst
  snd := neSnd
  isHomEquivalenceRelation := by
    refine ⟨⟨fun {_} f g h1 h2 ↦ ?_⟩, fun W ↦ ⟨?_, ?_, ?_⟩⟩
    · funext x
      apply Fin.ext
      have h1x := congrArg Fin.val (congrFun h1 x)
      have h2x := congrArg Fin.val (congrFun h2 x)
      change (f x).1 / 2 = (g x).1 / 2 at h1x
      change (f x).1 % 2 = (g x).1 % 2 at h2x
      omega
    · intro a; exact ⟨nePair a a, nePair_fst a a, nePair_snd a a⟩
    · intro a b _; exact ⟨nePair b a, nePair_fst b a, nePair_snd b a⟩
    · intro a b c _ _; exact ⟨nePair a c, nePair_fst a c, nePair_snd a c⟩

/-- Bit-vector encoding `(Fin k → Fin 2) ≃ Fin (2 ^ k)`. -/
private def bitsToNat (k : ℕ) : (Fin k → Fin 2) → Fin (2 ^ k) :=
  match k with
  | 0 => fun _ ↦ ⟨0, by simp⟩
  | k + 1 => fun v ↦
    let rest := bitsToNat k (fun i : Fin k ↦ v i.succ)
    ⟨(v 0).1 + 2 * rest.1, by
      have h0 : (v 0).1 < 2 := (v 0).2
      have hr : rest.1 < 2 ^ k := rest.2
      rw [pow_succ']
      omega⟩

private def natToBits (k : ℕ) : Fin (2 ^ k) → (Fin k → Fin 2) :=
  match k with
  | 0 => fun _ ↦ Fin.elim0
  | k + 1 => fun m ↦
    Fin.cons ⟨m.1 % 2, by omega⟩
      (natToBits k ⟨m.1 / 2, by
        have hm : m.1 < 2 * 2 ^ k := by simpa [pow_succ'] using m.2
        omega⟩)

private theorem natToBits_bitsToNat (k : ℕ) (v : Fin k → Fin 2) :
    natToBits k (bitsToNat k v) = v := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · apply Fin.ext
      change ((v 0).1 + 2 * (bitsToNat k (fun j : Fin k ↦ v j.succ)).1) % 2 = (v 0).1
      have h0 : (v 0).1 < 2 := (v 0).2
      omega
    · have hdiv : ((v 0).1 + 2 * (bitsToNat k (fun j : Fin k ↦ v j.succ)).1) / 2 =
          (bitsToNat k (fun j : Fin k ↦ v j.succ)).1 := by
        have h0 : (v 0).1 < 2 := (v 0).2
        omega
      have hsub : (⟨(bitsToNat (k + 1) v).1 / 2, by
          have hm : (bitsToNat (k + 1) v).1 < 2 * 2 ^ k := by
            simpa [pow_succ'] using (bitsToNat (k + 1) v).2
          omega⟩ : Fin (2 ^ k)) = bitsToNat k (fun j : Fin k ↦ v j.succ) :=
        Fin.ext hdiv
      change natToBits k _ j = v j.succ
      rw [hsub, ih]

private theorem bitsToNat_natToBits (k : ℕ) (m : Fin (2 ^ k)) :
    bitsToNat k (natToBits k m) = m := by
  induction k with
  | zero =>
    apply Fin.ext
    have hm := m.2
    simp at hm
    omega
  | succ k ih =>
    apply Fin.ext
    change m.1 % 2 + 2 * (bitsToNat k (natToBits k ⟨m.1 / 2, _⟩)).1 = m.1
    rw [ih]
    change m.1 % 2 + 2 * (m.1 / 2) = m.1
    omega

/-- `neBoolRel` admits finite chain representations of every degree `n` inside `SmallNE`. -/
private theorem hasFiniteChainRepresentations_neBoolRel :
    HasFiniteChainRepresentations neBoolRel := by
  intro n
  refine ⟨{
    pt := ⟨2 ^ (n + 1), by positivity⟩
    leg := fun i m ↦ natToBits (n + 1) m i
    rel := fun i j ↦ ⟨nePair (fun m ↦ natToBits (n + 1) m i) (fun m ↦ natToBits (n + 1) m j),
      nePair_fst _ _, nePair_snd _ _⟩
    uniq := fun f g hfg ↦ by
      funext x
      have hbits : natToBits (n + 1) (f x) = natToBits (n + 1) (g x) :=
        funext fun i ↦ congrFun (hfg i) x
      have h := congrArg (bitsToNat (n + 1)) hbits
      rwa [bitsToNat_natToBits, bitsToNat_natToBits] at h
    existsLift := fun a _ ↦
      ⟨fun x ↦ bitsToNat (n + 1) (fun i ↦ a i x), fun i ↦ by
        funext x
        exact congrFun (natToBits_bitsToNat (n + 1) (fun j ↦ a j x)) i⟩ }⟩

/-- **Positive witness without `[HasPullbacks]`:** `SmallNE` lacks pullbacks, yet `neBoolRel`
lies in the essential image of `oneEfficientGroupoidToRelation SmallNE`, yields a genuine
non-constant 1-efficient groupoid object in `nerve SmallNE` (`δ 1 ≠ δ 0`), and the nerve
comparison `oneEfficientGroupoidRepresentableNerveComparison SmallNE` is a categorical
equivalence. -/
example :
    ¬ HasPullbacks SmallNE ∧
    (oneEfficientGroupoidToRelation SmallNE).essImage neBoolRel ∧
    IsNEfficientGroupoid 1 (ordinarySimplicialObjectToNerve
      (groupoidSimplicialObjectOfChainRep neBoolRel hasFiniteChainRepresentations_neBoolRel)) ∧
    (groupoidSimplicialObjectOfChainRep neBoolRel hasFiniteChainRepresentations_neBoolRel).δ
        (1 : Fin 2) ≠
      (groupoidSimplicialObjectOfChainRep neBoolRel hasFiniteChainRepresentations_neBoolRel).δ
        (0 : Fin 2) ∧
    SimplicialMap.IsCategoricalEquivalence
      (oneEfficientGroupoidRepresentableNerveComparison SmallNE) := by
  refine ⟨not_hasPullbacks_smallNE,
    (mem_essImage_oneEfficientGroupoidToRelation_iff neBoolRel).2
      hasFiniteChainRepresentations_neBoolRel,
    isNEfficientGroupoid_one_of_chainRep neBoolRel hasFiniteChainRepresentations_neBoolRel,
    ?_,
    isCategoricalEquivalence_oneEfficientGroupoidRepresentableNerveComparison SmallNE⟩
  rw [groupoidSimplicialObjectOfChainRep_δ_one, groupoidSimplicialObjectOfChainRep_δ_zero]
  intro h
  have h1 := congrArg Fin.val (congrFun h (⟨1, by decide⟩ : Fin 4))
  change (1 : ℕ) / 2 = 1 % 2 at h1
  omega

/-! ### 2. Negative control: finite ordinals of size `≤ 16` (`BoundedFin16`) -/

/-- The small full subcategory of finite ordinals of cardinality `≤ 16`. -/
private abbrev BoundedFin16 : Type := { n : ℕ // n ≤ 16 }

private instance : SmallCategory BoundedFin16 where
  Hom a b := Fin a.1 → Fin b.1
  id _ := id
  comp f g := g ∘ f

private abbrev b16Unit : BoundedFin16 := ⟨1, by omega⟩
private abbrev b16Bool : BoundedFin16 := ⟨2, by omega⟩
private abbrev b16Square : BoundedFin16 := ⟨4, by omega⟩

private def b16Fst : b16Square ⟶ b16Bool :=
  fun k ↦ (⟨k.1 / 2, by have hk : k.1 < 4 := k.2; omega⟩ : Fin 2)
private def b16Snd : b16Square ⟶ b16Bool :=
  fun k ↦ (⟨k.1 % 2, by omega⟩ : Fin 2)

private def b16Pair {W : BoundedFin16} (a b : W ⟶ b16Bool) : W ⟶ b16Square :=
  fun x ↦ (⟨2 * (a x).1 + (b x).1, by
    have ha : (a x).1 < 2 := (a x).2
    have hb : (b x).1 < 2 := (b x).2
    omega⟩ : Fin 4)

private theorem b16Pair_fst {W : BoundedFin16} (a b : W ⟶ b16Bool) :
    b16Pair a b ≫ b16Fst = a := by
  funext x
  apply Fin.ext
  change (2 * (a x).1 + (b x).1) / 2 = (a x).1
  have hb : (b x).1 < 2 := (b x).2
  omega

private theorem b16Pair_snd {W : BoundedFin16} (a b : W ⟶ b16Bool) :
    b16Pair a b ≫ b16Snd = b := by
  funext x
  apply Fin.ext
  change (2 * (a x).1 + (b x).1) % 2 = (b x).1
  have hb : (b x).1 < 2 := (b x).2
  omega

/-- The indiscrete equivalence relation `Bool × Bool ⇉ Bool` in `BoundedFin16`. -/
private def b16BoolRel : InternalEquivalenceRelation BoundedFin16 where
  obj := b16Bool
  rel := b16Square
  fst := b16Fst
  snd := b16Snd
  isHomEquivalenceRelation := by
    refine ⟨⟨fun {_} f g h1 h2 ↦ ?_⟩, fun W ↦ ⟨?_, ?_, ?_⟩⟩
    · funext x
      apply Fin.ext
      have h1x := congrArg Fin.val (congrFun h1 x)
      have h2x := congrArg Fin.val (congrFun h2 x)
      change (f x).1 / 2 = (g x).1 / 2 at h1x
      change (f x).1 % 2 = (g x).1 % 2 at h2x
      omega
    · intro a; exact ⟨b16Pair a a, b16Pair_fst a a, b16Pair_snd a a⟩
    · intro a b _; exact ⟨b16Pair b a, b16Pair_fst b a, b16Pair_snd b a⟩
    · intro a b c _ _; exact ⟨b16Pair a c, b16Pair_fst a c, b16Pair_snd a c⟩

/-- In `BoundedFin16`, `b16BoolRel` cannot represent 5-tuples (`n = 4`): `2^5 = 32 > 16`. -/
private theorem not_hasFiniteChainRepresentations_b16BoolRel :
    ¬ HasFiniteChainRepresentations b16BoolRel := by
  intro hRep
  obtain ⟨R⟩ := hRep 4
  have hRelTuple (v : Fin 5 → Fin 2) (i j : Fin 5) :
      Related b16BoolRel (W := b16Unit) (fun _ ↦ v i) (fun _ ↦ v j) :=
    ⟨b16Pair (fun _ ↦ v i) (fun _ ↦ v j), b16Pair_fst _ _, b16Pair_snd _ _⟩
  let u0 : Fin b16Unit.1 := (⟨0, by decide⟩ : Fin 1)
  let toPt : (Fin 5 → Fin 2) → Fin R.pt.1 := fun v ↦
    (Classical.choose (R.existsLift (W := b16Unit) (fun i _ ↦ v i) (hRelTuple v))) u0
  have hInj : Function.Injective toPt := by
    intro v w hvw
    funext i
    have hv := Classical.choose_spec
      (R.existsLift (W := b16Unit) (fun k _ ↦ v k) (hRelTuple v)) i
    have hw := Classical.choose_spec
      (R.existsLift (W := b16Unit) (fun k _ ↦ w k) (hRelTuple w)) i
    have hvi := congrFun hv u0
    have hwi := congrFun hw u0
    change R.leg i (toPt v) = v i at hvi
    change R.leg i (toPt w) = w i at hwi
    rw [← hvi, hvw, hwi]
  have hcard : Fintype.card (Fin 5 → Fin 2) ≤ Fintype.card (Fin R.pt.1) :=
    Fintype.card_le_of_injective toPt hInj
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  have hle : R.pt.1 ≤ 16 := R.pt.2
  omega

/-- **Negative control (non-representability obstruction):** in `BoundedFin16`, `b16BoolRel` is a
valid `InternalEquivalenceRelation` that fails `HasFiniteChainRepresentations` at degree `4`
(`32 > 16`), hence does NOT belong to the essential image of `oneEfficientGroupoidToRelation`,
disproving unconditional essential surjectivity onto all `InternalEquivalenceRelation` in an
arbitrary ordinary category. -/
example :
    ¬ HasFiniteChainRepresentations b16BoolRel ∧
    ¬ (oneEfficientGroupoidToRelation BoundedFin16).essImage b16BoolRel ∧
    ¬ (oneEfficientGroupoidToRelation BoundedFin16).EssSurj := by
  have hNotEss : ¬ (oneEfficientGroupoidToRelation BoundedFin16).essImage b16BoolRel := by
    rw [mem_essImage_oneEfficientGroupoidToRelation_iff]
    exact not_hasFiniteChainRepresentations_b16BoolRel
  exact ⟨not_hasFiniteChainRepresentations_b16BoolRel, hNotEss,
    fun hSurj ↦ hNotEss (hSurj.mem_essImage b16BoolRel)⟩

end

end HigherToposTheory.Examples.EffectiveEquivalenceRelationsComplete

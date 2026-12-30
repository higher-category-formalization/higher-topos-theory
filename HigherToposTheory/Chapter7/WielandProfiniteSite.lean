module

public import HigherToposTheory.Chapter6.GrothendieckTopologies
public import HigherToposTheory.Chapter6.InitialSheaves
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.NumberTheory.Padics.RingHoms

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Wieland's profinite `ℤ_p`-site and continuous `ℤ_p`-sets

This file formalizes the site construction, atomic Grothendieck topology, and ordinary topos
identification from [HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754)
(April 9, 2017, printed pp. 736–737).

For a prime `p`, let `G = ℤ_[p]` be the profinite additive group of `p`-adic integers.
Wieland's site `C_p` has objects `{ℤ_p / p^n ℤ_p}_{n ≥ 0}` (represented here by `WielandObj p`,
indexed by `level : ℕ` with underlying finite quotient `ZMod (p ^ n)`) and `ℤ_[p]`-equivariant maps
as morphisms, equipped with the atomic Grothendieck topology in which every nonempty sieve is
covering.

## Main results

- `WielandObj` and `WielandHom`: the small category `C_p` of finite quotients `ℤ / p^n ℤ` and
  `ℤ_[p]`-equivariant maps.
- `le_of_hom`, `hom_apply_eq_castHom_add_zero`, `homEquiv`, `nonempty_hom_iff`, `card_hom`, and
  `surjective_hom`: complete classification of morphisms in `C_p` (nonempty iff `n ≤ m`,
  cardinality `p ^ n`, every morphism surjective, determined by its value at `0`).
- `wielandRightOre`, `wielandTopology`, and `mem_wielandTopology_iff`: `C_p` satisfies the right
  Ore condition, so nonempty sieves form a genuine Grothendieck topology `wielandTopology p`
  (the atomic topology).
- `wielandInfinityTopology`, `wielandInfinitySheaves`,
  `emptyCoverSieve_wielandInfinityTopology_eq_bot`, and `isInitial_wielandInfinitySheaves_iff`:
  the induced ∞-Grothendieck topology on `nerve (WielandObj p)` and its ∞-category of sheaves
  `Shv(N(C_p))`, where no object is covered by the empty sieve.
- `isSheaf_wielandTopology_iff` and `wielandTopology_subcanonical`: Galois-descent / fixed-point
  characterization of set-valued sheaves on `(C_p, wielandTopology p)` and subcanonicality.
- `ContinuousZpSet`, `isOpen_stabilizer_iff_exists_level`, and
  `isOpen_stabilizer_iff_continuous_vadd`: the category `Bℤ_p` of continuous `ℤ_[p]`-sets (sets
  with a `ℤ_[p]`-action in which every point has an open stabilizer, equivalently containing
  `p^n ℤ_p` for some `n`).
- `wielandSheafEquivContinuousZpSet`: explicit equivalence of categories
  `Sheaf (wielandTopology p) (Type u) ≌ ContinuousZpSet.{u} p`.
- `yonedaContinuousZpSetIso`: under this equivalence, the representable sheaf on `⟨n⟩` corresponds
  to the finite quotient `quotientContinuousZpSet p n` (`ZMod (p ^ n)`).

## Scope relative to HTT Warning 7.2.2.31

The 1-localic comparison `h τ_{≤ 0} Shv(N(C_p)) ≃ Shv_Set(C_p)`, the cohomological dimension 2
computation for `ℤ_[p]`, and the non-hypercompleteness of `Shv(N(C_p))` (which uses the Sullivan
conjecture on a finite `p`-torsion CW complex `K` and the ∞-connective non-equivalence
`Sing K → Sing (K^{ℝ/p^n ℤ})`) are not formalized here.
-/

public section

noncomputable section

open CategoryTheory Opposite SSet

universe u

namespace HigherToposTheory.WielandProfiniteSite

section Category

/-- An object of Wieland's profinite `ℤ_p`-site (HTT Warning 7.2.2.31), representing the finite
quotient `ℤ_p / p^n ℤ_p ≃ ZMod (p ^ n)` at level `n = level`. -/
structure WielandObj (p : ℕ) : Type where
  /-- The exponent `n` of the quotient `ℤ_p / p^n ℤ_p`. -/
  level : ℕ
deriving DecidableEq

variable {p : ℕ} [hp : Fact p.Prime]

private lemma neZero_pow_level (n : ℕ) : NeZero (p ^ n) :=
  ⟨pow_ne_zero n hp.out.ne_zero⟩

/-- A morphism `X ⟶ Y` in Wieland's profinite `ℤ_p`-site: a `ℤ_[p]`-equivariant map
`ZMod (p ^ X.level) → ZMod (p ^ Y.level)` for the canonical translation action
`g +ᵥ x = PadicInt.toZModPow _ g + x`. -/
structure WielandHom (X Y : WielandObj p) : Type where
  /-- The underlying function on finite cyclic quotients. -/
  toFun : ZMod (p ^ X.level) → ZMod (p ^ Y.level)
  /-- Equivariance for the additive action of `ℤ_[p]`. -/
  map_add_toZModPow :
    ∀ (g : ℤ_[p]) (x : ZMod (p ^ X.level)),
      toFun (PadicInt.toZModPow X.level g + x) = PadicInt.toZModPow Y.level g + toFun x

@[ext]
theorem WielandHom.ext {X Y : WielandObj p} {f g : WielandHom X Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

instance : SmallCategory.{0} (WielandObj p) where
  Hom := WielandHom
  id X :=
    { toFun := id
      map_add_toZModPow := fun _ _ ↦ rfl }
  comp f g :=
    { toFun := g.toFun ∘ f.toFun
      map_add_toZModPow := fun a x ↦ by
        simp only [Function.comp_apply, f.map_add_toZModPow, g.map_add_toZModPow] }
  id_comp _ := WielandHom.ext fun _ ↦ rfl
  comp_id _ := WielandHom.ext fun _ ↦ rfl
  assoc _ _ _ := WielandHom.ext fun _ ↦ rfl

@[ext]
theorem hom_ext {X Y : WielandObj p} {f g : X ⟶ Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g :=
  WielandHom.ext h

@[simp]
theorem id_toFun (X : WielandObj p) (x : ZMod (p ^ X.level)) :
    (𝟙 X : X ⟶ X).toFun x = x := rfl

@[simp]
theorem comp_toFun {X Y Z : WielandObj p} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : ZMod (p ^ X.level)) :
    (f ≫ g).toFun x = g.toFun (f.toFun x) := rfl

/-- The existence of a `ℤ_[p]`-equivariant map `ZMod (p ^ m) → ZMod (p ^ n)` forces `n ≤ m`. -/
theorem le_of_hom {X Y : WielandObj p} (f : X ⟶ Y) : Y.level ≤ X.level := by
  have h := f.map_add_toZModPow ((p : ℤ_[p]) ^ X.level) 0
  have hleft : PadicInt.toZModPow X.level ((p : ℤ_[p]) ^ X.level) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
    exact Ideal.subset_span rfl
  rw [hleft, zero_add] at h
  have hzero : PadicInt.toZModPow Y.level ((p : ℤ_[p]) ^ X.level) = 0 := by
    have h' := congrArg (· - f.toFun 0) h.symm
    simpa [add_sub_cancel_right] using h'
  rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff] at hzero
  exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hzero

/-- Every morphism in `WielandObj p` is the canonical quotient projection shifted by its value at
`0`. -/
theorem hom_apply_eq_castHom_add_zero {X Y : WielandObj p} (f : X ⟶ Y)
    (x : ZMod (p ^ X.level)) :
    f.toFun x =
      ZMod.castHom (pow_dvd_pow p (le_of_hom f)) (ZMod (p ^ Y.level)) x + f.toFun 0 := by
  have : NeZero (p ^ X.level) := neZero_pow_level X.level
  have h := f.map_add_toZModPow (x.val : ℤ_[p]) 0
  have hX : PadicInt.toZModPow X.level (x.val : ℤ_[p]) = x := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hY : PadicInt.toZModPow Y.level (x.val : ℤ_[p]) =
      ZMod.castHom (pow_dvd_pow p (le_of_hom f)) (ZMod (p ^ Y.level)) x := by
    rw [map_natCast, ← ZMod.natCast_zmod_val x, map_natCast]
    simp
  rw [hX, add_zero, hY] at h
  exact h

/-- Two morphisms in `WielandObj p` are equal if and only if they agree at `0`. -/
theorem hom_ext_zero {X Y : WielandObj p} {f g : X ⟶ Y} (h : f.toFun 0 = g.toFun 0) :
    f = g := by
  apply hom_ext
  intro x
  rw [hom_apply_eq_castHom_add_zero f x, hom_apply_eq_castHom_add_zero g x, h]

/-- Construct the unique morphism `⟨m⟩ ⟶ ⟨n⟩` (for `n ≤ m`) sending `0 ↦ c`. -/
@[expose]
def homOf {m n : ℕ} (h : n ≤ m) (c : ZMod (p ^ n)) :
    (⟨m⟩ : WielandObj p) ⟶ ⟨n⟩ where
  toFun x := ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)) x + c
  map_add_toZModPow g x := by
    rw [map_add, add_assoc]
    have hcomp := RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow (p := p) n m h) g
    simpa [RingHom.comp_apply] using
      congrArg (· + (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)) x + c)) hcomp

@[simp]
theorem homOf_toFun {m n : ℕ} (h : n ≤ m) (c : ZMod (p ^ n)) (x : ZMod (p ^ m)) :
    (homOf (p := p) h c).toFun x =
      ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)) x + c := rfl

@[simp]
theorem homOf_zero {m n : ℕ} (h : n ≤ m) (c : ZMod (p ^ n)) :
    (homOf (p := p) h c).toFun 0 = c := by
  simp [homOf]

/-- The canonical projection `ℤ / p^m ℤ → ℤ / p^n ℤ` for `n ≤ m` (sending `0 ↦ 0`). -/
@[expose]
def proj {m n : ℕ} (h : n ≤ m) : (⟨m⟩ : WielandObj p) ⟶ ⟨n⟩ :=
  homOf h 0

@[simp]
theorem proj_toFun {m n : ℕ} (h : n ≤ m) (x : ZMod (p ^ m)) :
    (proj (p := p) h).toFun x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)) x := by
  simp [proj]

@[simp]
theorem proj_zero {m n : ℕ} (h : n ≤ m) : (proj (p := p) h).toFun 0 = 0 := by
  simp [proj]

@[simp]
theorem proj_rfl (n : ℕ) : proj (p := p) (le_refl n) = 𝟙 (⟨n⟩ : WielandObj p) :=
  hom_ext_zero (by simp)

@[simp]
theorem proj_comp {k m n : ℕ} (h₁ : m ≤ k) (h₂ : n ≤ m) :
    proj (p := p) h₁ ≫ proj h₂ = proj (h₂.trans h₁) :=
  hom_ext_zero (by simp)

/-- Translation by `a : ZMod (p ^ n)` as an endomorphism of `⟨n⟩` in `WielandObj p`. -/
@[expose]
def translate (n : ℕ) (a : ZMod (p ^ n)) : (⟨n⟩ : WielandObj p) ⟶ ⟨n⟩ :=
  homOf le_rfl a

@[simp]
theorem translate_toFun (n : ℕ) (a x : ZMod (p ^ n)) :
    (translate (p := p) n a).toFun x = x + a := by
  simp [translate, ZMod.castHom_self]

@[simp]
theorem translate_zero_apply (n : ℕ) (a : ZMod (p ^ n)) :
    (translate (p := p) n a).toFun 0 = a := by
  simp

@[simp]
theorem translate_zero (n : ℕ) : translate (p := p) n 0 = 𝟙 (⟨n⟩ : WielandObj p) :=
  hom_ext_zero (by simp)

@[simp]
theorem translate_comp (n : ℕ) (a b : ZMod (p ^ n)) :
    translate (p := p) n a ≫ translate n b = translate n (a + b) :=
  hom_ext_zero (by simp)

/-- Every morphism `f : ⟨m⟩ ⟶ ⟨n⟩` factors as `proj (le_of_hom f) ≫ translate n (f.toFun 0)`. -/
theorem hom_eq_proj_comp_translate {m n : ℕ} (f : (⟨m⟩ : WielandObj p) ⟶ ⟨n⟩) :
    f = proj (le_of_hom f) ≫ translate n (f.toFun 0) :=
  hom_ext_zero (by simp)

/-- Commutation of translation with canonical projection. -/
theorem translate_comp_proj {m n : ℕ} (h : n ≤ m) (a : ZMod (p ^ m)) :
    translate (p := p) m a ≫ proj h =
      proj h ≫ translate n (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)) a) :=
  hom_ext_zero (by simp)

/-- Translation by an element in `ker (ZMod.castHom)` fixes the projection `proj h`. -/
theorem translate_comp_proj_eq_proj {m n : ℕ} (h : n ≤ m) {a : ZMod (p ^ m)}
    (ha : ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)) a = 0) :
    translate (p := p) m a ≫ proj h = proj h := by
  rw [translate_comp_proj, ha, translate_zero, Category.comp_id]

/-- Every translation in `WielandObj p` is an isomorphism with inverse `translate n (-a)`. -/
@[expose]
def translateIso (n : ℕ) (a : ZMod (p ^ n)) : (⟨n⟩ : WielandObj p) ≅ ⟨n⟩ where
  hom := translate n a
  inv := translate n (-a)
  hom_inv_id := by rw [translate_comp, add_neg_cancel, translate_zero]
  inv_hom_id := by rw [translate_comp, neg_add_cancel, translate_zero]

instance isIso_translate (n : ℕ) (a : ZMod (p ^ n)) : IsIso (translate (p := p) n a) :=
  ⟨translate n (-a), by rw [translate_comp, add_neg_cancel, translate_zero],
    by rw [translate_comp, neg_add_cancel, translate_zero]⟩

/-- For `n ≤ m`, morphisms `⟨m⟩ ⟶ ⟨n⟩` in `WielandObj p` are in explicit bijection with
`ZMod (p ^ n)` via evaluation at `0`. -/
@[expose]
def homEquiv {m n : ℕ} (h : n ≤ m) :
    ((⟨m⟩ : WielandObj p) ⟶ ⟨n⟩) ≃ ZMod (p ^ n) where
  toFun f := f.toFun 0
  invFun c := homOf h c
  left_inv f := hom_ext_zero (homOf_zero h (f.toFun 0))
  right_inv c := homOf_zero h c

/-- There are no morphisms `⟨m⟩ ⟶ ⟨n⟩` when `m < n`. -/
theorem isEmpty_hom_of_lt {m n : ℕ} (h : m < n) :
    IsEmpty ((⟨m⟩ : WielandObj p) ⟶ ⟨n⟩) :=
  ⟨fun f ↦ Nat.not_le_of_gt h (le_of_hom f)⟩

/-- `Hom_{C_p}(⟨m⟩, ⟨n⟩)` is nonempty if and only if `n ≤ m`. -/
theorem nonempty_hom_iff {m n : ℕ} :
    Nonempty ((⟨m⟩ : WielandObj p) ⟶ ⟨n⟩) ↔ n ≤ m :=
  ⟨fun ⟨f⟩ ↦ le_of_hom f, fun h ↦ ⟨proj h⟩⟩

/-- For `n ≤ m`, `Hom_{C_p}(⟨m⟩, ⟨n⟩)` has cardinality `p ^ n`. -/
theorem card_hom {m n : ℕ} (h : n ≤ m) :
    Nat.card ((⟨m⟩ : WielandObj p) ⟶ ⟨n⟩) = p ^ n := by
  have : NeZero (p ^ n) := neZero_pow_level n
  rw [Nat.card_congr (homEquiv (p := p) h), Nat.card_eq_fintype_card, ZMod.card]

/-- Every morphism in `WielandObj p` is surjective on underlying finite quotients. -/
theorem surjective_hom {X Y : WielandObj p} (f : X ⟶ Y) :
    Function.Surjective f.toFun := by
  have : NeZero (p ^ Y.level) := neZero_pow_level Y.level
  intro y
  let z : ZMod (p ^ Y.level) := y - f.toFun 0
  refine ⟨(z.val : ZMod (p ^ X.level)), ?_⟩
  rw [hom_apply_eq_castHom_add_zero, map_natCast, ZMod.natCast_zmod_val]
  exact sub_add_cancel y (f.toFun 0)

end Category

section Topology

variable (p : ℕ) [hp : Fact p.Prime]

/-- Wieland's category `C_p` satisfies the right Ore condition: any cospan `Y ⟶ X ⟵ Z` admits a
compatible span `Y ⟵ W ⟶ Z` (explicitly at level `max Y.level Z.level`). -/
theorem wielandRightOre : GrothendieckTopology.RightOreCondition (WielandObj p) := by
  intro X Y Z f g
  let w : ℕ := max Y.level Z.level
  obtain ⟨c, hc⟩ := surjective_hom g (f.toFun 0)
  refine ⟨⟨w⟩, proj (le_max_left Y.level Z.level), homOf (le_max_right Y.level Z.level) c, ?_⟩
  apply hom_ext_zero
  simp [hc]

/-- The atomic Grothendieck topology on Wieland's profinite `ℤ_p`-site `C_p` (HTT Warning
7.2.2.31), in which a sieve is covering if and only if it is nonempty. -/
@[expose]
def wielandTopology : GrothendieckTopology (WielandObj p) :=
  GrothendieckTopology.atomic (wielandRightOre p)

/-- A sieve on `X` is covering for `wielandTopology p` if and only if it is nonempty. -/
theorem mem_wielandTopology_iff {X : WielandObj p} (S : Sieve X) :
    S ∈ wielandTopology p X ↔ ∃ (Y : WielandObj p) (f : Y ⟶ X), S f :=
  Iff.rfl

/-- The empty sieve is not covering at any object of `WielandObj p`. -/
theorem bot_not_mem_wielandTopology (X : WielandObj p) :
    (⊥ : Sieve X) ∉ wielandTopology p X := by
  rintro ⟨_, _, h⟩
  exact h

/-- Every nonempty sieve on `⟨n⟩` contains a canonical projection `proj h : ⟨m⟩ ⟶ ⟨n⟩`. -/
theorem exists_proj_mem_of_mem_wielandTopology {n : ℕ} {S : Sieve (⟨n⟩ : WielandObj p)}
    (hS : S ∈ wielandTopology p ⟨n⟩) :
    ∃ (m : ℕ) (h : n ≤ m), S (proj (p := p) h) := by
  obtain ⟨⟨m⟩, f, hf⟩ := hS
  have hnm : n ≤ m := le_of_hom f
  have : NeZero (p ^ n) := neZero_pow_level n
  let a : ZMod (p ^ m) := -((f.toFun 0).val : ZMod (p ^ m))
  refine ⟨m, hnm, ?_⟩
  have heq : translate (p := p) m a ≫ f = proj hnm := by
    apply hom_ext_zero
    rw [comp_toFun, translate_zero_apply, hom_apply_eq_castHom_add_zero]
    dsimp only [a]
    rw [map_neg, map_natCast, ZMod.natCast_zmod_val, neg_add_cancel, proj_zero]
  rw [← heq]
  exact S.downward_closed hf _

/-- The ∞-Grothendieck topology on `nerve (WielandObj p)` induced by `wielandTopology p`
via HTT Remark 6.2.2.3. -/
@[expose]
def wielandInfinityTopology : InfinityGrothendieckTopology (nerve (WielandObj p)) :=
  (infinityGrothendieckTopologyNerveEquiv (WielandObj p)).symm (wielandTopology p)

/-- The ∞-category of sheaves `Shv(N(C_p))` of HTT Warning 7.2.2.31 (via HTT Definition
6.2.2.6). -/
abbrev wielandInfinitySheaves : (presheaves (nerve (WielandObj p))).Subcomplex :=
  SiteSheaves.sheavesOnSite (wielandInfinityTopology p)

/-- No object of `nerve (WielandObj p)` is covered by the empty sieve in `wielandInfinityTopology p`. -/
theorem emptyCoverSieve_wielandInfinityTopology_eq_bot :
    SiteSheaves.emptyCoverSieve (wielandInfinityTopology p) = ⊥ := by
  ext X
  obtain ⟨c, hc⟩ := HomotopyCategory.objEquiv.symm.surjective X
  have hmk : HomotopyCategory.objEquiv.symm c = HomotopyCategory.mk c := rfl
  rw [hmk] at hc
  subst hc
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective c
  simp only [InfinitySieve.bot_obj, iff_false]
  rw [wielandInfinityTopology, SiteSheaves.emptyCoverSieve_nerve_iff]
  exact bot_not_mem_wielandTopology p a

open scoped Simplicial in
/-- By HTT Proposition 6.2.2.18, a sheaf in `Shv(N(C_p))` is initial if and only if all of its
values are empty. -/
theorem isInitial_wielandInfinitySheaves_iff
    (F : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial (wielandInfinitySheaves p : SSet.{1}) F ↔
      ∀ c : (nerve (WielandObj p)) _⦋0⦌,
        IsEmpty ((presheaves.kanValue F.val c).obj _⦋0⦌) := by
  rw [SiteSheaves.isInitial_sheavesOnSite_iff,
    emptyCoverSieve_wielandInfinityTopology_eq_bot p]
  simp [InfinitySieve.bot_obj]

end Topology

section SheafCharacterization

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Galois-descent / fixed-point characterization of sheaves on `(WielandObj p, wielandTopology p)`**:
a presheaf `F : (WielandObj p)ᵒᵖ ⥤ Type u` is a sheaf for the atomic nonempty-sieve topology
if and only if for every `n ≤ m`, the restriction `F(proj h) : F(⟨n⟩) → F(⟨m⟩)` is injective and
its image consists precisely of the sections fixed by `ker(ZMod (p ^ m) → ZMod (p ^ n))`. -/
theorem isSheaf_wielandTopology_iff (F : (WielandObj p)ᵒᵖ ⥤ Type u) :
    Presieve.IsSheaf (wielandTopology p) F ↔
      ∀ ⦃m n : ℕ⦄ (h : n ≤ m),
        Function.Injective (F.map (proj (p := p) h).op) ∧
        ∀ y : F.obj (op ⟨m⟩),
          (∀ a : ZMod (p ^ m),
            ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)) a = 0 →
            F.map (translate (p := p) m a).op y = y) →
          ∃ x : F.obj (op ⟨n⟩), F.map (proj (p := p) h).op x = y := by
  constructor
  · intro hF m n h
    have hcov : Sieve.generate (Presieve.singleton (proj (p := p) h)) ∈
        wielandTopology p ⟨n⟩ :=
      ⟨⟨m⟩, proj h, Sieve.le_generate _ _ _ (Presieve.singleton_self (proj h))⟩
    have hsh : Presieve.IsSheafFor F (Presieve.singleton (proj (p := p) h)) :=
      (Presieve.isSheafFor_iff_generate _).2 (hF _ hcov)
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ hx
      exact hsh.isSeparatedFor.ext fun Y f hf ↦ by
        cases hf
        exact hx
    · intro y hy
      let fam : Presieve.FamilyOfElements F (Presieve.singleton (proj (p := p) h)) :=
        (Presieve.FamilyOfElements.singletonEquiv F (proj h)).symm y
      have hcompat : fam.Compatible := by
        rintro Y₁ Y₂ Z g₁ g₂ _ _ ⟨⟩ ⟨⟩ hcomm
        simp only [fam, Presieve.FamilyOfElements.singletonEquiv_symm_apply_self]
        let a : ZMod (p ^ m) := g₁.toFun 0 - g₂.toFun 0
        have ha : ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)) a = 0 := by
          have h0 := congrArg (fun φ : Z ⟶ ⟨n⟩ ↦ φ.toFun 0) hcomm
          simp only [comp_toFun, proj_toFun] at h0
          simp [a, map_sub, h0]
        have hg : g₂ ≫ translate m a = g₁ := by
          apply hom_ext_zero
          simp [a]
        calc
          F.map g₁.op y = F.map (g₂ ≫ translate m a).op y := by rw [hg]
          _ = F.map g₂.op (F.map (translate m a).op y) := by
            rw [op_comp, F.map_comp]; rfl
          _ = F.map g₂.op y := by rw [hy a ha]
      obtain ⟨x, hx, _⟩ := hsh fam hcompat
      refine ⟨x, ?_⟩
      simpa [fam] using hx (proj h) (Presieve.singleton_self (proj h))
  · intro hF X S hS
    obtain ⟨n⟩ := X
    obtain ⟨m₀, hm₀, hproj₀⟩ := exists_proj_mem_of_mem_wielandTopology p hS
    intro fam hcompat
    have hy_inv : ∀ a : ZMod (p ^ m₀),
        ZMod.castHom (pow_dvd_pow p hm₀) (ZMod (p ^ n)) a = 0 →
        F.map (translate (p := p) m₀ a).op (fam (proj hm₀) hproj₀) = fam (proj hm₀) hproj₀ := by
      intro a ha
      have hcomm : translate (p := p) m₀ a ≫ proj hm₀ = 𝟙 (⟨m₀⟩ : WielandObj p) ≫ proj hm₀ := by
        rw [translate_comp_proj_eq_proj hm₀ ha, Category.id_comp]
      have h1 := hcompat (translate m₀ a) (𝟙 (⟨m₀⟩ : WielandObj p)) hproj₀ hproj₀ hcomm
      simpa using h1
    obtain ⟨t, ht⟩ := (hF hm₀).2 (fam (proj hm₀) hproj₀) hy_inv
    refine ⟨t, ?_, ?_⟩
    · intro Y f hf
      obtain ⟨m⟩ := Y
      let w : ℕ := max m₀ m
      obtain ⟨c, hc⟩ := surjective_hom (proj (p := p) hm₀) (f.toFun 0)
      let u₁ : (⟨w⟩ : WielandObj p) ⟶ ⟨m₀⟩ := homOf (le_max_left m₀ m) c
      let u₂ : (⟨w⟩ : WielandObj p) ⟶ ⟨m⟩ := proj (le_max_right m₀ m)
      have hcomm : u₁ ≫ proj hm₀ = u₂ ≫ f := by
        apply hom_ext_zero
        rw [comp_toFun, comp_toFun]
        change (proj hm₀).toFun ((homOf (le_max_left m₀ m) c).toFun 0) =
          f.toFun ((proj (le_max_right m₀ m)).toFun 0)
        rw [homOf_zero, proj_zero, hc]
      apply (hF (le_max_right m₀ m)).1
      calc
        F.map u₂.op (F.map f.op t) = F.map (u₂ ≫ f).op t := by
          rw [op_comp, F.map_comp]; rfl
        _ = F.map (u₁ ≫ proj hm₀).op t := by rw [hcomm]
        _ = F.map u₁.op (F.map (proj hm₀).op t) := by
          rw [op_comp, F.map_comp]; rfl
        _ = F.map u₁.op (fam (proj hm₀) hproj₀) := by rw [ht]
        _ = F.map u₂.op (fam f hf) := hcompat u₁ u₂ hproj₀ hf hcomm
    · intro t' ht'
      apply (hF hm₀).1
      rw [ht, ht' (proj hm₀) hproj₀]

/-- Every representable presheaf `yoneda.obj ⟨k⟩` is a sheaf for `wielandTopology p`, so
`wielandTopology p` is subcanonical. -/
instance wielandTopology_subcanonical (p : ℕ) [hp : Fact p.Prime] :
    (wielandTopology p).Subcanonical := by
  refine GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _ fun ⟨k⟩ ↦ ?_
  rw [isSheaf_wielandTopology_iff]
  intro m n h
  refine ⟨?_, ?_⟩
  · intro f₁ f₂ hf
    apply hom_ext_zero
    have h0 := congrArg (fun φ : (⟨m⟩ : WielandObj p) ⟶ ⟨k⟩ ↦ φ.toFun 0) hf
    simpa [yoneda] using h0
  · intro y hy
    have hkm : k ≤ m := le_of_hom y
    by_cases hkn : k ≤ n
    · refine ⟨homOf hkn (y.toFun 0), ?_⟩
      apply hom_ext_zero
      simp [yoneda]
    · exfalso
      have hnk : n < k := Nat.lt_of_not_ge hkn
      let a : ZMod (p ^ m) := ((p ^ n : ℕ) : ZMod (p ^ m))
      have ha : ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)) a = 0 := by
        dsimp only [a]
        rw [map_natCast, ZMod.natCast_self]
      have hfix : (translate (p := p) m a ≫ y).toFun 0 = y.toFun 0 :=
        congrArg (fun φ : (⟨m⟩ : WielandObj p) ⟶ ⟨k⟩ ↦ φ.toFun 0) (hy a ha)
      rw [comp_toFun, translate_zero_apply, hom_apply_eq_castHom_add_zero y a] at hfix
      have hcast0 : ZMod.castHom (pow_dvd_pow p hkm) (ZMod (p ^ k)) a = 0 := by
        have h' := congrArg (· - y.toFun 0) hfix
        simpa [add_sub_cancel_right] using h'
      dsimp only [a] at hcast0
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at hcast0
      exact Nat.not_le_of_gt hnk ((Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hcast0)

end SheafCharacterization

section ContinuousZpSets

variable {p : ℕ} [hp : Fact p.Prime]

/-- For an additive action of `ℤ_[p]` on a type `X`, the stabilizer of a point `x : X` is open
in `ℤ_[p]` if and only if it contains `p^n ℤ_p = ker (PadicInt.toZModPow n)` for some `n : ℕ`. -/
theorem isOpen_stabilizer_iff_exists_level {X : Type u} [AddAction ℤ_[p] X] (x : X) :
    IsOpen {g : ℤ_[p] | g +ᵥ x = x} ↔
      ∃ n : ℕ, ∀ g : ℤ_[p], PadicInt.toZModPow n g = 0 → g +ᵥ x = x := by
  constructor
  · intro hopen
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen 0 (zero_vadd ℤ_[p] x)
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨n, fun g hg ↦ hball ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hmem : g ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
      rw [← PadicInt.ker_toZModPow]
      exact hg
    exact ((PadicInt.norm_le_pow_iff_mem_span_pow g n).mpr hmem).trans_lt hn
  · rintro ⟨n, hn⟩
    rw [Metric.isOpen_iff]
    intro h hh
    have hpos : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) :=
      zpow_pos (Nat.cast_pos.mpr hp.out.pos) _
    refine ⟨(p : ℝ) ^ (-(n : ℤ)), hpos, fun g hg ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hg
    have hmem : g - h ∈ Ideal.span {(p : ℤ_[p]) ^ n} :=
      (PadicInt.norm_le_pow_iff_mem_span_pow (g - h) n).mp hg.le
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker] at hmem
    have hgh : (g - h) +ᵥ x = x := hn (g - h) hmem
    change g +ᵥ x = x
    calc
      g +ᵥ x = ((g - h) + h) +ᵥ x := by rw [sub_add_cancel]
      _ = (g - h) +ᵥ (h +ᵥ x) := add_vadd (g - h) h x
      _ = (g - h) +ᵥ x := by rw [hh]
      _ = x := hgh

/-- The stabilizer of `x` is open in `ℤ_[p]` if and only if the orbit map `g ↦ g +ᵥ x` is
continuous into `X` equipped with the discrete topology. -/
theorem isOpen_stabilizer_iff_continuous_vadd {X : Type u} [AddAction ℤ_[p] X] (x : X) :
    IsOpen {g : ℤ_[p] | g +ᵥ x = x} ↔
      @Continuous ℤ_[p] X _ ⊥ (fun g ↦ g +ᵥ x) := by
  let _ : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  constructor
  · intro hopen
    rw [continuous_discrete_rng]
    intro y
    rw [Metric.isOpen_iff]
    intro h hh
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen 0 (zero_vadd ℤ_[p] x)
    refine ⟨ε, hε, fun g hg ↦ ?_⟩
    have hdiff : (g - h) +ᵥ x = x := by
      apply hball
      simpa [Metric.mem_ball, dist_eq_norm] using hg
    change g +ᵥ x = y
    calc
      g +ᵥ x = ((g - h) + h) +ᵥ x := by rw [sub_add_cancel]
      _ = h +ᵥ ((g - h) +ᵥ x) := by rw [add_comm (g - h) h, add_vadd]
      _ = h +ᵥ x := by rw [hdiff]
      _ = y := hh
  · intro hcont
    exact hcont.isOpen_preimage {x} (isOpen_discrete _)

/-- A continuous `ℤ_[p]`-set (an object of `Bℤ_p` in HTT Warning 7.2.2.31): a type equipped with
an additive `ℤ_[p]`-action such that the stabilizer of every element is an open subgroup of
`ℤ_[p]`. -/
structure ContinuousZpSet (p : ℕ) [Fact p.Prime] : Type (u + 1) where
  /-- The underlying set. -/
  carrier : Type u
  /-- The additive `ℤ_[p]`-action. -/
  action : AddAction ℤ_[p] carrier
  /-- Every point has open stabilizer in `ℤ_[p]`. -/
  isOpen_stabilizer : ∀ x : carrier, IsOpen {g : ℤ_[p] | @VAdd.vadd _ _ action.toVAdd g x = x}

attribute [instance] ContinuousZpSet.action

namespace ContinuousZpSet

/-- A morphism of continuous `ℤ_[p]`-sets is a `ℤ_[p]`-equivariant function. -/
structure Hom (X Y : ContinuousZpSet.{u} p) : Type u where
  /-- The underlying function. -/
  toFun : X.carrier → Y.carrier
  /-- Equivariance for the `ℤ_[p]`-action. -/
  map_vadd' : ∀ (g : ℤ_[p]) (x : X.carrier), toFun (g +ᵥ x) = g +ᵥ toFun x

@[ext]
theorem Hom.ext {X Y : ContinuousZpSet.{u} p} {f g : Hom X Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

instance : Category.{u} (ContinuousZpSet.{u} p) where
  Hom := Hom
  id X :=
    { toFun := id
      map_vadd' := fun _ _ ↦ rfl }
  comp f g :=
    { toFun := g.toFun ∘ f.toFun
      map_vadd' := fun a x ↦ by
        simp only [Function.comp_apply, f.map_vadd', g.map_vadd'] }
  id_comp _ := Hom.ext fun _ ↦ rfl
  comp_id _ := Hom.ext fun _ ↦ rfl
  assoc _ _ _ := Hom.ext fun _ ↦ rfl

@[simp]
theorem id_toFun (X : ContinuousZpSet.{u} p) (x : X.carrier) :
    (𝟙 X : X ⟶ X).toFun x = x := rfl

@[simp]
theorem comp_toFun {X Y Z : ContinuousZpSet.{u} p} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) :
    (f ≫ g).toFun x = g.toFun (f.toFun x) := rfl

/-- Construct an isomorphism in `ContinuousZpSet p` from a bijective equivariant map. -/
@[expose]
def isoOfBijective {X Y : ContinuousZpSet.{u} p} (f : X ⟶ Y)
    (hf : Function.Bijective f.toFun) : X ≅ Y :=
  let e := Equiv.ofBijective f.toFun hf
  { hom := f
    inv :=
      { toFun := e.symm
        map_vadd' := fun g y ↦ by
          apply hf.1
          rw [f.map_vadd']
          have h1 : f.toFun (e.symm (g +ᵥ y)) = g +ᵥ y := e.apply_symm_apply (g +ᵥ y)
          have h2 : f.toFun (e.symm y) = y := e.apply_symm_apply y
          rw [h1, h2] }
    hom_inv_id := Hom.ext fun x ↦ e.symm_apply_apply x
    inv_hom_id := Hom.ext fun y ↦ e.apply_symm_apply y }

/-- Every element of a continuous `ℤ_[p]`-set is fixed by `p^n ℤ_p` for some `n : ℕ`. -/
theorem exists_level_fixed (X : ContinuousZpSet.{u} p) (x : X.carrier) :
    ∃ n : ℕ, ∀ g : ℤ_[p], PadicInt.toZModPow n g = 0 → g +ᵥ x = x :=
  (isOpen_stabilizer_iff_exists_level x).mp (X.isOpen_stabilizer x)

/-- The action of `ℤ_[p]` on a continuous `ℤ_[p]`-set is jointly continuous when `X.carrier`
carries the discrete topology. -/
theorem continuous_vadd (X : ContinuousZpSet.{u} p) :
    @Continuous (ℤ_[p] × X.carrier) X.carrier
      (@instTopologicalSpaceProd _ _ _ ⊥) ⊥ (fun q ↦ q.1 +ᵥ q.2) := by
  let _ : TopologicalSpace X.carrier := ⊥
  have : DiscreteTopology X.carrier := ⟨rfl⟩
  rw [continuous_discrete_rng]
  intro y
  rw [isOpen_prod_iff]
  intro g x hgx
  have hcontx : Continuous (fun a : ℤ_[p] ↦ a +ᵥ x) :=
    (isOpen_stabilizer_iff_continuous_vadd x).mp (X.isOpen_stabilizer x)
  refine ⟨(fun a : ℤ_[p] ↦ a +ᵥ x) ⁻¹' {y}, {x},
    hcontx.isOpen_preimage {y} (isOpen_discrete _), isOpen_discrete _, hgx, rfl, ?_⟩
  rintro ⟨a, x'⟩ ⟨ha, hx'⟩
  have hxeq : x' = x := hx'
  subst hxeq
  exact ha

end ContinuousZpSet

/-- The canonical additive action of `ℤ_[p]` on `ZMod (p ^ n)`. -/
@[expose, instance_reducible]
def quotientAddAction (p : ℕ) [Fact p.Prime] (n : ℕ) : AddAction ℤ_[p] (ZMod (p ^ n)) where
  vadd g x := PadicInt.toZModPow n g + x
  zero_vadd x := by
    change PadicInt.toZModPow n 0 + x = x
    rw [map_zero, zero_add]
  add_vadd g₁ g₂ x := by
    change PadicInt.toZModPow n (g₁ + g₂) + x = PadicInt.toZModPow n g₁ + (PadicInt.toZModPow n g₂ + x)
    rw [map_add, add_assoc]

/-- The finite cyclic quotient `ZMod (p ^ n)` as a continuous `ℤ_[p]`-set. -/
@[expose]
def quotientContinuousZpSet (p : ℕ) [Fact p.Prime] (n : ℕ) : ContinuousZpSet.{0} p where
  carrier := ZMod (p ^ n)
  action := quotientAddAction p n
  isOpen_stabilizer x :=
    (@isOpen_stabilizer_iff_exists_level p _ (ZMod (p ^ n)) (quotientAddAction p n) x).mpr
      ⟨n, fun g hg ↦ by change PadicInt.toZModPow n g + x = x; rw [hg, zero_add]⟩

/-- The trivial additive action of `ℤ_[p]` on any type `X`. -/
@[expose, instance_reducible]
def trivialAddAction (p : ℕ) [Fact p.Prime] (X : Type u) : AddAction ℤ_[p] X where
  vadd _ x := x
  zero_vadd _ := rfl
  add_vadd _ _ _ := rfl

/-- Any type equipped with the trivial `ℤ_[p]`-action is a continuous `ℤ_[p]`-set. -/
@[expose]
def trivialContinuousZpSet (p : ℕ) [Fact p.Prime] (X : Type u) : ContinuousZpSet.{u} p where
  carrier := X
  action := trivialAddAction p X
  isOpen_stabilizer x := by
    have hset : {g : ℤ_[p] | @VAdd.vadd _ _ (trivialAddAction p X).toVAdd g x = x} = Set.univ := by
      ext g
      exact iff_true_intro rfl
    rw [hset]
    exact isOpen_univ

end ContinuousZpSets

section Equivalence

variable (p : ℕ) [hp : Fact p.Prime]

/-- The `p^n ℤ_p`-fixed points of a continuous `ℤ_[p]`-set `X`. -/
@[expose]
def fixedPoints (X : ContinuousZpSet.{u} p) (n : ℕ) : Type u :=
  {x : X.carrier // ∀ g : ℤ_[p], PadicInt.toZModPow n g = 0 → g +ᵥ x = x}

private lemma vadd_eq_of_toZModPow_eq {X : ContinuousZpSet.{u} p} {n : ℕ}
    {x : fixedPoints p X n} {g₁ g₂ : ℤ_[p]}
    (h : PadicInt.toZModPow n g₁ = PadicInt.toZModPow n g₂) :
    g₁ +ᵥ x.1 = g₂ +ᵥ x.1 := by
  have hsub : PadicInt.toZModPow n (g₁ - g₂) = 0 := by
    rw [map_sub, h, sub_self]
  calc
    g₁ +ᵥ x.1 = ((g₁ - g₂) + g₂) +ᵥ x.1 := by rw [sub_add_cancel]
    _ = g₂ +ᵥ ((g₁ - g₂) +ᵥ x.1) := by rw [add_comm (g₁ - g₂) g₂, add_vadd]
    _ = g₂ +ᵥ x.1 := by rw [x.2 (g₁ - g₂) hsub]

/-- The underlying presheaf `(WielandObj p)ᵒᵖ ⥤ Type u` associated to a continuous `ℤ_[p]`-set `X`,
sending `⟨n⟩ ↦ X^{p^n ℤ_p}`. -/
@[expose]
def continuousZpSetToPresheafObj (X : ContinuousZpSet.{u} p) :
    (WielandObj p)ᵒᵖ ⥤ Type u where
  obj n := fixedPoints p X n.unop.level
  map {n m} f :=
    TypeCat.ofHom fun x ↦
      ⟨((f.unop.toFun 0).val : ℤ_[p]) +ᵥ x.1, fun g hg ↦ by
        have hnm : n.unop.level ≤ m.unop.level := le_of_hom f.unop
        have hgn : PadicInt.toZModPow n.unop.level g = 0 := by
          have hc := RingHom.congr_fun
            (PadicInt.zmod_cast_comp_toZModPow (p := p) n.unop.level m.unop.level hnm) g
          simpa [RingHom.comp_apply, hg] using hc.symm
        calc
          g +ᵥ (((f.unop.toFun 0).val : ℤ_[p]) +ᵥ x.1)
              = ((f.unop.toFun 0).val : ℤ_[p]) +ᵥ (g +ᵥ x.1) := by
                rw [← add_vadd, add_comm, add_vadd]
          _ = ((f.unop.toFun 0).val : ℤ_[p]) +ᵥ x.1 := by rw [x.2 g hgn]⟩
  map_id n := by
    ext x
    apply Subtype.ext
    change ((0 : ZMod (p ^ n.unop.level)).val : ℤ_[p]) +ᵥ x.1 = x.1
    simp
  map_comp {k m n} f g := by
    ext x
    apply Subtype.ext
    have : NeZero (p ^ k.unop.level) := neZero_pow_level k.unop.level
    have : NeZero (p ^ m.unop.level) := neZero_pow_level m.unop.level
    change (((g.unop ≫ f.unop).toFun 0).val : ℤ_[p]) +ᵥ x.1 =
      ((g.unop.toFun 0).val : ℤ_[p]) +ᵥ (((f.unop.toFun 0).val : ℤ_[p]) +ᵥ x.1)
    rw [← add_vadd]
    apply vadd_eq_of_toZModPow_eq p
    rw [map_natCast, map_add, map_natCast, map_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, comp_toFun, hom_apply_eq_castHom_add_zero f.unop (g.unop.toFun 0)]
    congr 1
    rw [← ZMod.natCast_zmod_val (g.unop.toFun 0), map_natCast]
    simp

@[simp]
theorem continuousZpSetToPresheafObj_map_val (X : ContinuousZpSet.{u} p)
    {n m : (WielandObj p)ᵒᵖ} (f : n ⟶ m)
    (x : (continuousZpSetToPresheafObj p X).obj n) :
    ((continuousZpSetToPresheafObj p X).map f x).1 = ((f.unop.toFun 0).val : ℤ_[p]) +ᵥ x.1 :=
  rfl

/-- `continuousZpSetToPresheafObj p X` is a sheaf for `wielandTopology p`. -/
theorem isSheaf_continuousZpSetToPresheafObj (X : ContinuousZpSet.{u} p) :
    Presheaf.IsSheaf (wielandTopology p) (continuousZpSetToPresheafObj p X) := by
  rw [isSheaf_iff_isSheaf_of_type, isSheaf_wielandTopology_iff]
  intro m n h
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ hx
    apply Subtype.ext
    have hval := congrArg Subtype.val hx
    rw [continuousZpSetToPresheafObj_map_val, continuousZpSetToPresheafObj_map_val] at hval
    simpa using hval
  · intro y hy
    have hy_n : ∀ g : ℤ_[p], PadicInt.toZModPow n g = 0 → g +ᵥ y.1 = y.1 := by
      intro g hg
      let a : ZMod (p ^ m) := PadicInt.toZModPow m g
      have ha : ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)) a = 0 := by
        have hc := RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow (p := p) n m h) g
        simpa [a, RingHom.comp_apply] using hc.trans hg
      have hfix : (a.val : ℤ_[p]) +ᵥ y.1 = y.1 := by
        have hv := congrArg Subtype.val (hy a ha)
        rw [continuousZpSetToPresheafObj_map_val] at hv
        simpa using hv
      have hga : g +ᵥ y.1 = (a.val : ℤ_[p]) +ᵥ y.1 := by
        apply vadd_eq_of_toZModPow_eq p (x := y)
        have : NeZero (p ^ m) := neZero_pow_level m
        rw [map_natCast, ZMod.natCast_zmod_val]
      exact hga.trans hfix
    refine ⟨⟨y.1, hy_n⟩, ?_⟩
    apply Subtype.ext
    change (((proj (p := p) h).toFun 0).val : ℤ_[p]) +ᵥ y.1 = y.1
    simp

/-- The functor `ContinuousZpSet.{u} p ⥤ Sheaf (wielandTopology p) (Type u)` sending a continuous
`ℤ_[p]`-set `X` to the sheaf `⟨n⟩ ↦ X^{p^n ℤ_p}`. -/
@[expose]
def continuousZpSetToSheaf :
    ContinuousZpSet.{u} p ⥤ Sheaf (wielandTopology p) (Type u) where
  obj X := ⟨continuousZpSetToPresheafObj p X, isSheaf_continuousZpSetToPresheafObj p X⟩
  map {X Y} φ :=
    ⟨{ app := fun _ ↦
        TypeCat.ofHom fun x ↦ ⟨φ.toFun x.1, fun g hg ↦ by rw [← φ.map_vadd', x.2 g hg]⟩
       naturality := fun {n m} f ↦ by
        ext x
        apply Subtype.ext
        change φ.toFun (((f.unop.toFun 0).val : ℤ_[p]) +ᵥ x.1) =
          ((f.unop.toFun 0).val : ℤ_[p]) +ᵥ φ.toFun x.1
        exact φ.map_vadd' _ _ }⟩
  map_id _ := by
    apply Sheaf.hom_ext
    ext _ _
    rfl
  map_comp _ _ := by
    apply Sheaf.hom_ext
    ext _ _
    rfl

/-- Pre-stalk elements of a sheaf `F` on `WielandObj p`: pairs `(n, x)` with `x ∈ F(⟨n⟩)`. -/
abbrev StalkPre (F : Sheaf (wielandTopology p) (Type u)) : Type u :=
  Σ n : ℕ, F.obj.obj (op ⟨n⟩)

/-- Equivalence relation on `StalkPre p F` forming the filtered colimit `colim_n F(⟨n⟩)`. -/
@[expose]
def StalkRel (F : Sheaf (wielandTopology p) (Type u)) (a b : StalkPre p F) : Prop :=
  ∃ (m : ℕ) (h₁ : a.1 ≤ m) (h₂ : b.1 ≤ m),
    F.obj.map (proj (p := p) h₁).op a.2 = F.obj.map (proj (p := p) h₂).op b.2

/-- `StalkRel p F` is an equivalence relation. -/
theorem stalkRel_equivalence (F : Sheaf (wielandTopology p) (Type u)) :
    _root_.Equivalence (StalkRel p F) where
  refl a := ⟨a.1, le_rfl, le_rfl, rfl⟩
  symm := fun ⟨m, h₁, h₂, h⟩ ↦ ⟨m, h₂, h₁, h.symm⟩
  trans := by
    rintro ⟨n₁, x₁⟩ ⟨n₂, x₂⟩ ⟨n₃, x₃⟩ ⟨m₁, h₁, h₂, heq₁⟩ ⟨m₂, h₂', h₃, heq₂⟩
    let m : ℕ := max m₁ m₂
    refine ⟨m, h₁.trans (le_max_left m₁ m₂), h₃.trans (le_max_right m₁ m₂), ?_⟩
    have step1 : F.obj.map (proj (p := p) (h₁.trans (le_max_left m₁ m₂))).op x₁ =
        F.obj.map (proj (p := p) (h₂.trans (le_max_left m₁ m₂))).op x₂ := by
      rw [← proj_comp (le_max_left m₁ m₂) h₁, ← proj_comp (le_max_left m₁ m₂) h₂,
        op_comp, op_comp, F.obj.map_comp, F.obj.map_comp]
      exact congrArg (F.obj.map (proj (p := p) (le_max_left m₁ m₂)).op) heq₁
    have step2 : F.obj.map (proj (p := p) (h₂'.trans (le_max_right m₁ m₂))).op x₂ =
        F.obj.map (proj (p := p) (h₃.trans (le_max_right m₁ m₂))).op x₃ := by
      rw [← proj_comp (le_max_right m₁ m₂) h₂', ← proj_comp (le_max_right m₁ m₂) h₃,
        op_comp, op_comp, F.obj.map_comp, F.obj.map_comp]
      exact congrArg (F.obj.map (proj (p := p) (le_max_right m₁ m₂)).op) heq₂
    exact step1.trans step2

/-- The setoid defining the stalk `colim_n F(⟨n⟩)`. -/
@[expose]
def stalkSetoid (F : Sheaf (wielandTopology p) (Type u)) : Setoid (StalkPre p F) where
  r := StalkRel p F
  iseqv := stalkRel_equivalence p F

/-- The stalk `colim_n F(⟨n⟩)` of a sheaf `F` on `WielandObj p`. -/
abbrev Stalk (F : Sheaf (wielandTopology p) (Type u)) : Type u :=
  Quotient (stalkSetoid p F)

/-- Canonical map `F(⟨n⟩) → Stalk p F`. -/
@[expose]
def stalkMk (F : Sheaf (wielandTopology p) (Type u)) (n : ℕ)
    (x : F.obj.obj (op ⟨n⟩)) : Stalk p F :=
  Quotient.mk (stalkSetoid p F) ⟨n, x⟩

/-- Restrictions along canonical projections represent the same stalk element. -/
theorem stalkMk_proj (F : Sheaf (wielandTopology p) (Type u)) {m n : ℕ} (h : n ≤ m)
    (x : F.obj.obj (op ⟨n⟩)) :
    stalkMk p F m (F.obj.map (proj (p := p) h).op x) = stalkMk p F n x :=
  Quotient.sound ⟨m, le_rfl, h, by rw [proj_rfl, op_id, F.obj.map_id]; rfl⟩

/-- For a sheaf `F`, `stalkMk p F n : F(⟨n⟩) → Stalk p F` is injective. -/
theorem stalkMk_injective (F : Sheaf (wielandTopology p) (Type u)) (n : ℕ) :
    Function.Injective (stalkMk p F n) := by
  intro x₁ x₂ h
  obtain ⟨m, h₁, _, heq⟩ := Quotient.exact h
  have hsh := ((isSheaf_wielandTopology_iff F.obj).mp
    ((isSheaf_iff_isSheaf_of_type (wielandTopology p) F.obj).mp F.property) h₁).1
  exact hsh heq

/-- The `ℤ_[p]`-action on `Stalk p F` induced by translations in `WielandObj p`. -/
@[expose]
def stalkVAdd (F : Sheaf (wielandTopology p) (Type u)) (g : ℤ_[p]) :
    Stalk p F → Stalk p F :=
  Quotient.lift
    (fun a ↦ stalkMk p F a.1 (F.obj.map (translate (p := p) a.1 (PadicInt.toZModPow a.1 g)).op a.2))
    (by
      rintro ⟨n₁, x₁⟩ ⟨n₂, x₂⟩ ⟨m, h₁, h₂, heq⟩
      apply Quotient.sound
      refine ⟨m, h₁, h₂, ?_⟩
      have hcomm (n : ℕ) (h : n ≤ m) :
          translate (p := p) m (PadicInt.toZModPow m g) ≫ proj h =
            proj h ≫ translate n (PadicInt.toZModPow n g) := by
        rw [translate_comp_proj]
        have hc := RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow (p := p) n m h) g
        simpa [RingHom.comp_apply] using congrArg (fun z ↦ proj (p := p) h ≫ translate n z) hc
      have hside (n : ℕ) (h : n ≤ m) (x : F.obj.obj (op ⟨n⟩)) :
          F.obj.map (proj (p := p) h).op
            (F.obj.map (translate (p := p) n (PadicInt.toZModPow n g)).op x) =
          F.obj.map (translate (p := p) m (PadicInt.toZModPow m g)).op
            (F.obj.map (proj (p := p) h).op x) := by
        change (F.obj.map (translate (p := p) n (PadicInt.toZModPow n g)).op ≫
            F.obj.map (proj (p := p) h).op) x =
          (F.obj.map (proj (p := p) h).op ≫
            F.obj.map (translate (p := p) m (PadicInt.toZModPow m g)).op) x
        rw [← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp, hcomm n h]
      rw [hside n₁ h₁ x₁, hside n₂ h₂ x₂, heq])

/-- `AddAction ℤ_[p] (Stalk p F)` for a sheaf `F` on `(WielandObj p, wielandTopology p)`. -/
@[expose, instance_reducible]
def stalkAddAction (F : Sheaf (wielandTopology p) (Type u)) :
    AddAction ℤ_[p] (Stalk p F) where
  vadd := stalkVAdd p F
  zero_vadd s := by
    refine Quotient.inductionOn s fun ⟨n, x⟩ ↦ ?_
    change stalkMk p F n (F.obj.map (translate (p := p) n (PadicInt.toZModPow n 0)).op x) =
      stalkMk p F n x
    rw [map_zero, translate_zero, op_id, F.obj.map_id]
    rfl
  add_vadd g₁ g₂ s := by
    refine Quotient.inductionOn s fun ⟨n, x⟩ ↦ ?_
    change stalkMk p F n
        (F.obj.map (translate (p := p) n (PadicInt.toZModPow n (g₁ + g₂))).op x) =
      stalkMk p F n
        (F.obj.map (translate (p := p) n (PadicInt.toZModPow n g₁)).op
          (F.obj.map (translate (p := p) n (PadicInt.toZModPow n g₂)).op x))
    congr 1
    change F.obj.map (translate (p := p) n (PadicInt.toZModPow n (g₁ + g₂))).op x =
      (F.obj.map (translate (p := p) n (PadicInt.toZModPow n g₂)).op ≫
        F.obj.map (translate (p := p) n (PadicInt.toZModPow n g₁)).op) x
    rw [← F.obj.map_comp, ← op_comp, translate_comp, map_add]

/-- The continuous `ℤ_[p]`-set associated to a sheaf `F` on `(WielandObj p, wielandTopology p)`. -/
@[expose]
def sheafToContinuousZpSetObj (F : Sheaf (wielandTopology p) (Type u)) :
    ContinuousZpSet.{u} p where
  carrier := Stalk p F
  action := stalkAddAction p F
  isOpen_stabilizer s := by
    refine (@isOpen_stabilizer_iff_exists_level p _ (Stalk p F) (stalkAddAction p F) s).mpr ?_
    refine Quotient.inductionOn s fun ⟨n, x⟩ ↦ ⟨n, fun g hg ↦ ?_⟩
    change stalkMk p F n (F.obj.map (translate (p := p) n (PadicInt.toZModPow n g)).op x) =
      stalkMk p F n x
    rw [hg, translate_zero, op_id, F.obj.map_id]
    rfl

/-- The functor `Sheaf (wielandTopology p) (Type u) ⥤ ContinuousZpSet.{u} p` taking a sheaf `F`
to its stalk `colim_n F(⟨n⟩)` with its continuous `ℤ_[p]`-action. -/
@[expose]
def sheafToContinuousZpSet :
    Sheaf (wielandTopology p) (Type u) ⥤ ContinuousZpSet.{u} p where
  obj := sheafToContinuousZpSetObj p
  map {F G} φ :=
    { toFun := Quotient.lift (fun a ↦ stalkMk p G a.1 (φ.hom.app (op ⟨a.1⟩) a.2)) (by
        rintro ⟨n₁, x₁⟩ ⟨n₂, x₂⟩ ⟨m, h₁, h₂, heq⟩
        apply Quotient.sound
        refine ⟨m, h₁, h₂, ?_⟩
        have hnat₁ := congrArg (fun f ↦ f x₁) (φ.hom.naturality (proj (p := p) h₁).op)
        have hnat₂ := congrArg (fun f ↦ f x₂) (φ.hom.naturality (proj (p := p) h₂).op)
        change G.obj.map (proj (p := p) h₁).op (φ.hom.app (op ⟨n₁⟩) x₁) =
          G.obj.map (proj (p := p) h₂).op (φ.hom.app (op ⟨n₂⟩) x₂)
        exact hnat₁.symm.trans ((congrArg (φ.hom.app (op ⟨m⟩)) heq).trans hnat₂))
      map_vadd' := fun g s ↦ by
        refine Quotient.inductionOn s fun ⟨n, x⟩ ↦ ?_
        have hnat := congrArg (fun f ↦ f x)
          (φ.hom.naturality (translate (p := p) n (PadicInt.toZModPow n g)).op)
        change stalkMk p G n
            (φ.hom.app (op ⟨n⟩)
              (F.obj.map (translate (p := p) n (PadicInt.toZModPow n g)).op x)) =
          stalkMk p G n
            (G.obj.map (translate (p := p) n (PadicInt.toZModPow n g)).op
              (φ.hom.app (op ⟨n⟩) x))
        exact congrArg (stalkMk p G n) hnat }
  map_id F := ContinuousZpSet.Hom.ext fun s ↦ by
    refine Quotient.inductionOn s fun ⟨n, x⟩ ↦ rfl
  map_comp φ ψ := ContinuousZpSet.Hom.ext fun s ↦ by
    refine Quotient.inductionOn s fun ⟨n, x⟩ ↦ rfl

private lemma stalkMk_map_eq_vadd (F : Sheaf (wielandTopology p) (Type u))
    {m n : ℕ} (f : (⟨m⟩ : WielandObj p) ⟶ ⟨n⟩) (x : F.obj.obj (op ⟨n⟩)) :
    stalkMk p F m (F.obj.map f.op x) =
      @VAdd.vadd _ _ (sheafToContinuousZpSetObj p F).action.toVAdd
        ((f.toFun 0).val : ℤ_[p]) (stalkMk p F n x) := by
  have : NeZero (p ^ n) := neZero_pow_level n
  have hfac : f = proj (le_of_hom f) ≫ translate n (f.toFun 0) := hom_eq_proj_comp_translate f
  have hto : PadicInt.toZModPow n ((f.toFun 0).val : ℤ_[p]) = f.toFun 0 := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  calc
    stalkMk p F m (F.obj.map f.op x)
        = stalkMk p F m (F.obj.map (proj (le_of_hom f)).op
            (F.obj.map (translate n (f.toFun 0)).op x)) := by
          congr 1
          conv_lhs => rw [hfac]
          rw [op_comp, F.obj.map_comp]
          rfl
    _ = stalkMk p F n (F.obj.map (translate n (f.toFun 0)).op x) :=
          stalkMk_proj p F (le_of_hom f) _
    _ = stalkMk p F n (F.obj.map (translate n (PadicInt.toZModPow n ((f.toFun 0).val : ℤ_[p]))).op x) := by
          rw [hto]

/-- Component of the unit `F ⟶ (continuousZpSetToSheaf p).obj ((sheafToContinuousZpSet p).obj F)`. -/
@[expose]
def unitComponentHom (F : Sheaf (wielandTopology p) (Type u)) :
    F ⟶ (continuousZpSetToSheaf p).obj ((sheafToContinuousZpSet p).obj F) :=
  ⟨{ app := fun n ↦
      TypeCat.ofHom fun x ↦
        ⟨stalkMk p F n.unop.level x, fun g hg ↦ by
          change stalkMk p F n.unop.level
              (F.obj.map (translate (p := p) n.unop.level (PadicInt.toZModPow n.unop.level g)).op x) =
            stalkMk p F n.unop.level x
          rw [hg, translate_zero, op_id, F.obj.map_id]
          rfl⟩
     naturality := fun {n m} f ↦ by
      ext x
      apply Subtype.ext
      exact stalkMk_map_eq_vadd p F f.unop x }⟩

/-- Each component of the unit morphism is bijective. -/
theorem unitComponent_bijective (F : Sheaf (wielandTopology p) (Type u))
    (n : (WielandObj p)ᵒᵖ) :
    Function.Bijective ((unitComponentHom p F).hom.app n) := by
  obtain ⟨⟨n⟩⟩ := n
  constructor
  · intro x₁ x₂ hx
    exact stalkMk_injective p F n (congrArg Subtype.val hx)
  · rintro ⟨s, hs⟩
    refine Quotient.inductionOn s (fun ⟨m, y⟩ hs ↦ ?_) hs
    let k : ℕ := max m n
    let y' : F.obj.obj (op ⟨k⟩) := F.obj.map (proj (p := p) (le_max_left m n)).op y
    have hs' : stalkMk p F k y' = stalkMk p F m y := stalkMk_proj p F (le_max_left m n) y
    have hinv : ∀ a : ZMod (p ^ k),
        ZMod.castHom (pow_dvd_pow p (le_max_right m n)) (ZMod (p ^ n)) a = 0 →
        F.obj.map (translate (p := p) k a).op y' = y' := by
      intro a ha
      have : NeZero (p ^ k) := neZero_pow_level k
      let g : ℤ_[p] := (a.val : ℤ_[p])
      have hgk : PadicInt.toZModPow k g = a := by
        rw [map_natCast, ZMod.natCast_zmod_val]
      have hgn : PadicInt.toZModPow n g = 0 := by
        have hc := RingHom.congr_fun
          (PadicInt.zmod_cast_comp_toZModPow (p := p) n k (le_max_right m n)) g
        rw [← hc, RingHom.comp_apply, hgk, ha]
      have hfix : @VAdd.vadd _ _ (stalkAddAction p F).toVAdd g (stalkMk p F m y) =
          stalkMk p F m y := hs g hgn
      rw [← hs'] at hfix
      apply stalkMk_injective p F k
      change stalkMk p F k (F.obj.map (translate (p := p) k (PadicInt.toZModPow k g)).op y') =
        stalkMk p F k y' at hfix
      rwa [hgk] at hfix
    have hsh := ((isSheaf_wielandTopology_iff F.obj).mp
      ((isSheaf_iff_isSheaf_of_type (wielandTopology p) F.obj).mp F.property)
      (le_max_right m n)).2
    obtain ⟨x, hx⟩ := hsh y' hinv
    refine ⟨x, Subtype.ext ?_⟩
    calc
      stalkMk p F n x = stalkMk p F k (F.obj.map (proj (p := p) (le_max_right m n)).op x) :=
        (stalkMk_proj p F (le_max_right m n) x).symm
      _ = stalkMk p F k y' := by rw [hx]
      _ = stalkMk p F m y := hs'

/-- Isomorphism component of the unit of `wielandSheafEquivContinuousZpSet p`. -/
@[expose]
def unitComponentIso (F : Sheaf (wielandTopology p) (Type u)) :
    F ≅ (continuousZpSetToSheaf p).obj ((sheafToContinuousZpSet p).obj F) := by
  have : IsIso (unitComponentHom p F).hom := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    exact (isIso_iff_bijective _).2 (unitComponent_bijective p F n)
  exact (fullyFaithfulSheafToPresheaf (wielandTopology p) (Type u)).preimageIso
    (asIso (unitComponentHom p F).hom)

/-- Component of the counit `(sheafToContinuousZpSet p).obj ((continuousZpSetToSheaf p).obj X) ⟶ X`. -/
@[expose]
def counitComponentHom (X : ContinuousZpSet.{u} p) :
    (sheafToContinuousZpSet p).obj ((continuousZpSetToSheaf p).obj X) ⟶ X where
  toFun := Quotient.lift (fun a ↦ a.2.1) (by
    rintro ⟨n₁, x₁⟩ ⟨n₂, x₂⟩ ⟨m, h₁, h₂, heq⟩
    have hval := congrArg Subtype.val heq
    change (((proj (p := p) h₁).toFun 0).val : ℤ_[p]) +ᵥ x₁.1 =
      (((proj (p := p) h₂).toFun 0).val : ℤ_[p]) +ᵥ x₂.1 at hval
    simpa using hval)
  map_vadd' g s := by
    refine Quotient.inductionOn s fun ⟨n, x⟩ ↦ ?_
    have : NeZero (p ^ n) := neZero_pow_level n
    change (((translate (p := p) n (PadicInt.toZModPow n g)).toFun 0).val : ℤ_[p]) +ᵥ x.1 = g +ᵥ x.1
    rw [translate_zero_apply]
    apply vadd_eq_of_toZModPow_eq p (x := x)
    rw [map_natCast, ZMod.natCast_zmod_val]

/-- Each component of the counit morphism is bijective. -/
theorem counitComponent_bijective (X : ContinuousZpSet.{u} p) :
    Function.Bijective (counitComponentHom p X).toFun := by
  constructor
  · intro s₁ s₂ h
    refine Quotient.inductionOn₂ s₁ s₂ (fun ⟨n₁, x₁⟩ ⟨n₂, x₂⟩ h ↦ ?_) h
    change x₁.1 = x₂.1 at h
    apply Quotient.sound
    refine ⟨max n₁ n₂, le_max_left n₁ n₂, le_max_right n₁ n₂, ?_⟩
    apply Subtype.ext
    change (((proj (p := p) (le_max_left n₁ n₂)).toFun 0).val : ℤ_[p]) +ᵥ x₁.1 =
      (((proj (p := p) (le_max_right n₁ n₂)).toFun 0).val : ℤ_[p]) +ᵥ x₂.1
    simpa using h
  · intro x
    obtain ⟨n, hn⟩ := X.exists_level_fixed x
    exact ⟨stalkMk p ((continuousZpSetToSheaf p).obj X) n ⟨x, hn⟩, rfl⟩

/-- Isomorphism component of the counit of `wielandSheafEquivContinuousZpSet p`. -/
@[expose]
def counitComponentIso (X : ContinuousZpSet.{u} p) :
    (sheafToContinuousZpSet p).obj ((continuousZpSetToSheaf p).obj X) ≅ X :=
  ContinuousZpSet.isoOfBijective (counitComponentHom p X) (counitComponent_bijective p X)

/-- **HTT Warning 7.2.2.31 (ordinary topos identification).**
The category of set-valued sheaves on Wieland's profinite `ℤ_p`-site `(C_p, wielandTopology p)` is
equivalent to the category `ContinuousZpSet.{u} p` (`Bℤ_p`) of continuous `ℤ_[p]`-sets. -/
@[expose]
def wielandSheafEquivContinuousZpSet :
    Sheaf (wielandTopology p) (Type u) ≌ ContinuousZpSet.{u} p :=
  CategoryTheory.Equivalence.mk
    (sheafToContinuousZpSet p)
    (continuousZpSetToSheaf p)
    (NatIso.ofComponents (unitComponentIso p) fun {F G} φ ↦ by
      apply Sheaf.hom_ext
      ext n x
      apply Subtype.ext
      rfl)
    (NatIso.ofComponents (counitComponentIso p) fun {X Y} φ ↦ by
      apply ContinuousZpSet.Hom.ext
      intro s
      refine Quotient.inductionOn s fun ⟨n, x⟩ ↦ rfl)

/-- Under `sheafToContinuousZpSet p`, the representable sheaf `(wielandTopology p).yoneda.obj ⟨n⟩`
is isomorphic to the finite quotient continuous `ℤ_[p]`-set `quotientContinuousZpSet p n`
(`ZMod (p ^ n)`). -/
@[expose]
def yonedaContinuousZpSetIso (n : ℕ) :
    (sheafToContinuousZpSet.{0} p).obj ((wielandTopology p).yoneda.obj ⟨n⟩) ≅
      quotientContinuousZpSet p n := by
  let φ : (sheafToContinuousZpSet.{0} p).obj ((wielandTopology p).yoneda.obj ⟨n⟩) ⟶
      quotientContinuousZpSet p n :=
    { toFun := Quotient.lift (fun a ↦ a.2.toFun 0) (by
        rintro ⟨m₁, f₁⟩ ⟨m₂, f₂⟩ ⟨k, h₁, h₂, heq⟩
        have h0 := congrArg (fun ψ : (⟨k⟩ : WielandObj p) ⟶ ⟨n⟩ ↦ ψ.toFun 0) heq
        simpa [GrothendieckTopology.yoneda, yoneda, quotientContinuousZpSet] using h0)
      map_vadd' := fun g s ↦ by
        refine Quotient.inductionOn s fun ⟨m, f⟩ ↦ ?_
        have hnm : n ≤ m := le_of_hom f
        change (translate (p := p) m (PadicInt.toZModPow m g) ≫ f).toFun 0 =
          PadicInt.toZModPow n g + f.toFun 0
        rw [comp_toFun, translate_zero_apply, hom_apply_eq_castHom_add_zero]
        have hc := RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow (p := p) n m hnm) g
        simpa [RingHom.comp_apply] using congrArg (· + f.toFun 0) hc }
  refine ContinuousZpSet.isoOfBijective φ ⟨?_, ?_⟩
  · intro s₁ s₂ h
    refine Quotient.inductionOn₂ s₁ s₂ (fun ⟨m₁, f₁⟩ ⟨m₂, f₂⟩ h ↦ ?_) h
    change f₁.toFun 0 = f₂.toFun 0 at h
    apply Quotient.sound
    refine ⟨max m₁ m₂, le_max_left m₁ m₂, le_max_right m₁ m₂, ?_⟩
    apply hom_ext_zero
    simpa [GrothendieckTopology.yoneda, yoneda] using h
  · intro c
    exact ⟨stalkMk p ((wielandTopology p).yoneda.obj ⟨n⟩) n (homOf le_rfl c), homOf_zero le_rfl c⟩

end Equivalence

end HigherToposTheory.WielandProfiniteSite

end

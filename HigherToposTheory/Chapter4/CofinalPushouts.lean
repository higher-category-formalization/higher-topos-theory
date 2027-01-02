module

public import HigherToposTheory.Chapter4.Cofinality
public import HigherToposTheory.Chapter4.CofinalComposition
public import HigherToposTheory.Chapter4.SectionSpaceGluing
public import HigherToposTheory.Chapter2.OneSidedFibrationDuality
public import LeanFormalizations.Quasicategories.Cofinality
import HigherToposTheory.Chapter2.ContravariantModelStructure
import HigherToposTheory.Chapter2.CovariantModelStructure

/-!
# Pushout stability and gluing of cofinal and right anodyne maps

This module formalizes:

1. **HTT Corollary 4.1.2.7** (April 9, 2017, printed p. 230,
   [PDF p. 248](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=248)):
   In a pushout square of simplicial sets
   ```
   A --g--> A'
   | f      | f'
   v        v
   B --g'-> B'
   ```
   if `f` is cofinal and either `f` or `g` is a monomorphism (cofibration), then `f'` is cofinal
   (`isCofinal_of_isPushout`, with specializations `isCofinal_of_isPushout_of_mono_left` and
   `isCofinal_of_isPushout_of_mono_top`).
   - Rather than appealing to left properness of the contravariant model structure of §2.1.4,
     when `f` is a monomorphism it is right anodyne (`isCofinal_iff_isRightAnodyne_of_mono`) and
     right anodyne maps are stable under all pushouts (`isRightAnodyne_of_isPushout`); when `g`
     is a monomorphism, we apply section-space pushout gluing
     (`SectionSpaceGluing.isRightCofinal_of_isPushout`) to the morphism of pushout spans
     `(A' ←g— A —id→ A) ⟶ (A' ←g— A —f→ B)`.
   - We also prove the dual pushout stability for left cofinal maps (`IsLeftCofinal`) and left
     anodyne maps (`IsLeftAnodyne`) via `SSet.opFunctor`
     (`isLeftCofinal_iff_isCofinal_opFunctor`, `isLeftCofinal_of_isPushout`).

2. **HTT Corollary 4.1.2.3** (April 9, 2017, printed p. 229,
   [PDF p. 247](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=247)) and its source erratum:
   Given a commutative diagram of pushout spans `A' ←u— A —a→ A''` and `B' ←v— B —b→ B''` with
   monomorphisms `u` and `v` and vertical maps `f, f', f''`:
   - If `f, f', f''` are cofinal (in particular, right anodyne), then the induced map
     `φ : P_A ⟶ P_B` on pushouts is cofinal (`isCofinal_of_isPushout_of_isCofinal`,
     `isCofinal_of_isPushout_of_isRightAnodyne`).
   - If moreover `φ` is a monomorphism, then `φ` is right anodyne
     (`isRightAnodyne_of_isPushout_of_isRightAnodyne_of_mono`, and dual
     `isLeftAnodyne_of_isPushout_of_isLeftAnodyne_of_mono`).
   - Without assuming `Mono φ`, the printed right-anodyne conclusion of Corollary 4.1.2.3 fails:
     taking `A = Δ[0]`, `A' = A'' = Δ[1]`, `B = B' = B'' = Δ[1]`, `u = d⁰`, `v = 𝟙 Δ[1]`,
     `f = d⁰`, `f' = f'' = 𝟙 Δ[1]`, all hypotheses of printed Corollary 4.1.2.3 hold, yet the
     induced map `P_A ⟶ Δ[1]` identifies the two distinct initial vertices of `P_A = Δ[1] ⨿_{Δ[0]} Δ[1]`
     and is therefore neither a monomorphism nor right anodyne
     (`exists_isPushout_isRightAnodyne_not_isRightAnodyne`).
-/

@[expose] public section

open CategoryTheory Limits Opposite MorphismProperty
open LeanFormalizations.Quasicategories
  (IsLeftCofinal IsRightCofinal leftAnodyneExtensions rightAnodyneExtensions
   leftFibrations rightFibrations isLeftCofinal_iff_rlp_leftFactor
   isRightCofinal_iff_rlp_rightFactor)
open scoped Simplicial

universe u

namespace HigherToposTheory

open SSet

noncomputable section

/-! ### Part I: Pushout stability of right anodyne and cofinal maps (HTT Corollary 4.1.2.7) -/

/-- Right anodyne maps are stable under pushout along arbitrary maps of simplicial sets. -/
theorem isRightAnodyne_of_isPushout {A B A' B' : SSet.{u}}
    {g : A ⟶ A'} {f : A ⟶ B} {f' : A' ⟶ B'} {g' : B ⟶ B'}
    (h : IsPushout g f f' g') (hf : IsRightAnodyne f) :
    IsRightAnodyne f' := by
  rw [isRightAnodyne_iff_rightAnodyneExtensions] at hf ⊢
  exact rightFibrations.llp.of_isPushout h hf

/-- **HTT Corollary 4.1.2.7 (case `f` is a cofibration).**
In a pushout square of simplicial sets, if `f` is a cofinal monomorphism, then its pushout `f'`
is right anodyne and in particular cofinal. -/
theorem isCofinal_of_isPushout_of_mono_left {A B A' B' : SSet.{u}}
    {g : A ⟶ A'} {f : A ⟶ B} {f' : A' ⟶ B'} {g' : B ⟶ B'}
    (h : IsPushout g f f' g') [Mono f] (hf : IsCofinal f) :
    IsCofinal f' :=
  isCofinal_of_isRightAnodyne
    (isRightAnodyne_of_isPushout h ((isCofinal_iff_isRightAnodyne_of_mono f).1 hf))

/-- **HTT Corollary 4.1.2.7 (case `g` is a cofibration).**
In a pushout square of simplicial sets, if `f` is cofinal and `g` is a monomorphism, then `f'` is
cofinal. -/
theorem isCofinal_of_isPushout_of_mono_top {A B A' B' : SSet.{u}}
    {g : A ⟶ A'} {f : A ⟶ B} {f' : A' ⟶ B'} {g' : B ⟶ B'}
    (h : IsPushout g f f' g') [Mono g] (hf : IsCofinal f) :
    IsCofinal f' := by
  have htop : IsPushout (𝟙 A) g g (𝟙 A') := IsPushout.of_horiz_isIso ⟨by simp⟩
  rw [isCofinal_iff_isRightCofinal] at hf ⊢
  exact isRightCofinal_of_isPushout (αA := 𝟙 A) (αB := 𝟙 A') (αT := f) h.flip htop f'
    (by simp) (by simp) (by simpa using h.w) (by simp)
    ((isCofinal_iff_isRightCofinal _).1 (isCofinal_of_isIso (𝟙 A)))
    ((isCofinal_iff_isRightCofinal _).1 (isCofinal_of_isIso (𝟙 A')))
    hf

/-- **HTT Corollary 4.1.2.7 (April 9, 2017, printed p. 230, PDF p. 248).**
Suppose we are given a pushout square
```
A --g--> A'
| f      | f'
v        v
B --g'-> B'
```
of simplicial sets. If `f` is cofinal and either `f` or `g` is a monomorphism (cofibration), then
`f'` is cofinal. -/
theorem isCofinal_of_isPushout {A B A' B' : SSet.{u}}
    {g : A ⟶ A'} {f : A ⟶ B} {f' : A' ⟶ B'} {g' : B ⟶ B'}
    (h : IsPushout g f f' g') (hf : IsCofinal f) (hmono : Mono f ∨ Mono g) :
    IsCofinal f' := by
  rcases hmono with _ | _
  · exact isCofinal_of_isPushout_of_mono_left h hf
  · exact isCofinal_of_isPushout_of_mono_top h hf

/-! ### Opposite duality and dual of HTT Corollary 4.1.2.7 for left cofinal maps -/

private theorem opFunctor_rlp_monomorphisms_imp {X Y : SSet.{u}} (q : X ⟶ Y)
    (hq : (monomorphisms SSet.{u}).rlp (SSet.opFunctor.map q)) :
    (monomorphisms SSet.{u}).rlp q :=
  (LeanFormalizations.Quasicategories.rlp_monomorphisms_op_iff q).1 hq

private theorem opFunctor_rlp_monomorphisms_iff {X Y : SSet.{u}} (q : X ⟶ Y) :
    (monomorphisms SSet.{u}).rlp (SSet.opFunctor.map q) ↔ (monomorphisms SSet.{u}).rlp q :=
  LeanFormalizations.Quasicategories.rlp_monomorphisms_op_iff q

private theorem rightFibrations_opFunctor_of_leftFibrations {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : leftFibrations p) : rightFibrations (SSet.opFunctor.map p) :=
  (LeanFormalizations.Quasicategories.leftFibrations_iff_op_rightFibrations p).1 hp

/-- A map of simplicial sets is left cofinal if and only if its opposite is cofinal. -/
theorem isLeftCofinal_iff_isCofinal_opFunctor {A B : SSet.{u}} (f : A ⟶ B) :
    IsLeftCofinal f ↔ IsCofinal (SSet.opFunctor.map f) := by
  let F := factorizationData leftAnodyneExtensions leftFibrations f
  have hF_op_hi : rightAnodyneExtensions (SSet.opFunctor.map F.i) :=
    (isRightAnodyne_iff_rightAnodyneExtensions _).1
      ((isLeftAnodyne_iff_op_isRightAnodyne F.i).1
        ((isLeftAnodyne_iff_leftAnodyneExtensions F.i).2 F.hi))
  have hF_op_hp : rightFibrations (SSet.opFunctor.map F.p) :=
    rightFibrations_opFunctor_of_leftFibrations F.hp
  let Fop : MapFactorizationData rightAnodyneExtensions rightFibrations (SSet.opFunctor.map f) :=
    { Z := SSet.opFunctor.obj F.Z
      i := SSet.opFunctor.map F.i
      p := SSet.opFunctor.map F.p
      fac := by rw [← Functor.map_comp, F.fac]
      hi := hF_op_hi
      hp := hF_op_hp }
  rw [isLeftCofinal_iff_rlp_leftFactor f F, isCofinal_iff_isRightCofinal,
    isRightCofinal_iff_rlp_rightFactor (SSet.opFunctor.map f) Fop]
  exact (opFunctor_rlp_monomorphisms_iff F.p).symm

/-- Left anodyne maps are stable under pushout along arbitrary maps of simplicial sets. -/
theorem isLeftAnodyne_of_isPushout {A B A' B' : SSet.{u}}
    {g : A ⟶ A'} {f : A ⟶ B} {f' : A' ⟶ B'} {g' : B ⟶ B'}
    (h : IsPushout g f f' g') (hf : IsLeftAnodyne f) :
    IsLeftAnodyne f' := by
  rw [isLeftAnodyne_iff_leftAnodyneExtensions] at hf ⊢
  exact leftFibrations.llp.of_isPushout h hf

/-- **Dual of HTT Corollary 4.1.2.7 (case `f` is a cofibration).**
In a pushout square of simplicial sets, if `f` is a left cofinal monomorphism, then `f'` is left
cofinal. -/
theorem isLeftCofinal_of_isPushout_of_mono_left {A B A' B' : SSet.{u}}
    {g : A ⟶ A'} {f : A ⟶ B} {f' : A' ⟶ B'} {g' : B ⟶ B'}
    (h : IsPushout g f f' g') [Mono f] (hf : IsLeftCofinal f) :
    IsLeftCofinal f' := by
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  rw [isLeftCofinal_iff_isCofinal_opFunctor] at hf ⊢
  have : Mono (SSet.opFunctor.map f) := inferInstance
  exact isCofinal_of_isPushout_of_mono_left (h.map SSet.opFunctor) hf

/-- **Dual of HTT Corollary 4.1.2.7 (case `g` is a cofibration).**
In a pushout square of simplicial sets, if `f` is left cofinal and `g` is a monomorphism, then
`f'` is left cofinal. -/
theorem isLeftCofinal_of_isPushout_of_mono_top {A B A' B' : SSet.{u}}
    {g : A ⟶ A'} {f : A ⟶ B} {f' : A' ⟶ B'} {g' : B ⟶ B'}
    (h : IsPushout g f f' g') [Mono g] (hf : IsLeftCofinal f) :
    IsLeftCofinal f' := by
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  rw [isLeftCofinal_iff_isCofinal_opFunctor] at hf ⊢
  have : Mono (SSet.opFunctor.map g) := inferInstance
  exact isCofinal_of_isPushout_of_mono_top (h.map SSet.opFunctor) hf

/-- **Dual of HTT Corollary 4.1.2.7.**
In a pushout square of simplicial sets, if `f` is left cofinal and either `f` or `g` is a
monomorphism, then `f'` is left cofinal. -/
theorem isLeftCofinal_of_isPushout {A B A' B' : SSet.{u}}
    {g : A ⟶ A'} {f : A ⟶ B} {f' : A' ⟶ B'} {g' : B ⟶ B'}
    (h : IsPushout g f f' g') (hf : IsLeftCofinal f) (hmono : Mono f ∨ Mono g) :
    IsLeftCofinal f' := by
  rcases hmono with _ | _
  · exact isLeftCofinal_of_isPushout_of_mono_left h hf
  · exact isLeftCofinal_of_isPushout_of_mono_top h hf

/-! ### Part II: Pushout gluing of cofinal and right anodyne maps (HTT Corollary 4.1.2.3) -/

/-- Cofinal maps glue along pushouts of spans whose left leg is a monomorphism.
Given pushouts `P_A` of `A' ←u— A —a→ A''` and `P_B` of `B' ←v— B —b→ B''` with `u` and `v`
monomorphisms and compatible cofinal maps `f : A ⟶ B`, `f' : A' ⟶ B'`, `f'' : A'' ⟶ B''`, the
induced map `φ : P_A ⟶ P_B` is cofinal. -/
theorem isCofinal_of_isPushout_of_isCofinal
    {A A' A'' PA B B' B'' PB : SSet.{u}}
    {u : A ⟶ A'} {a : A ⟶ A''} {lA : A' ⟶ PA} {rA : A'' ⟶ PA} (hA : IsPushout u a lA rA) [Mono u]
    {v : B ⟶ B'} {b : B ⟶ B''} {lB : B' ⟶ PB} {rB : B'' ⟶ PB} (hB : IsPushout v b lB rB) [Mono v]
    {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} (φ : PA ⟶ PB)
    (hu : u ≫ f' = f ≫ v) (ha : a ≫ f'' = f ≫ b)
    (hl : lA ≫ φ = f' ≫ lB) (hr : rA ≫ φ = f'' ≫ rB)
    (hf : IsCofinal f) (hf' : IsCofinal f') (hf'' : IsCofinal f'') :
    IsCofinal φ := by
  rw [isCofinal_iff_isRightCofinal] at hf hf' hf'' ⊢
  exact isRightCofinal_of_isPushout (αA := f) (αB := f') (αT := f'')
    hB.flip hA.flip φ ha hu hr hl hf hf' hf''

/-- **Cofinal conclusion of HTT Corollary 4.1.2.3.**
Given pushouts `P_A` of `A' ←u— A —a→ A''` and `P_B` of `B' ←v— B —b→ B''` with `u` and `v`
monomorphisms and compatible right anodyne maps `f`, `f'`, `f''`, the induced map `φ : P_A ⟶ P_B`
is always cofinal (even when `φ` fails to be a monomorphism). -/
theorem isCofinal_of_isPushout_of_isRightAnodyne
    {A A' A'' PA B B' B'' PB : SSet.{u}}
    {u : A ⟶ A'} {a : A ⟶ A''} {lA : A' ⟶ PA} {rA : A'' ⟶ PA} (hA : IsPushout u a lA rA) [Mono u]
    {v : B ⟶ B'} {b : B ⟶ B''} {lB : B' ⟶ PB} {rB : B'' ⟶ PB} (hB : IsPushout v b lB rB) [Mono v]
    {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} (φ : PA ⟶ PB)
    (hu : u ≫ f' = f ≫ v) (ha : a ≫ f'' = f ≫ b)
    (hl : lA ≫ φ = f' ≫ lB) (hr : rA ≫ φ = f'' ≫ rB)
    (hf : IsRightAnodyne f) (hf' : IsRightAnodyne f') (hf'' : IsRightAnodyne f'') :
    IsCofinal φ :=
  isCofinal_of_isPushout_of_isCofinal hA hB φ hu ha hl hr
    (isCofinal_of_isRightAnodyne hf) (isCofinal_of_isRightAnodyne hf')
    (isCofinal_of_isRightAnodyne hf'')

/-- **Corrected HTT Corollary 4.1.2.3 (April 9, 2017, printed p. 229, PDF p. 247).**
Under the hypotheses of Corollary 4.1.2.3, if moreover the induced pushout comparison map
`φ : P_A ⟶ P_B` is a monomorphism, then `φ` is right anodyne. -/
theorem isRightAnodyne_of_isPushout_of_isRightAnodyne_of_mono
    {A A' A'' PA B B' B'' PB : SSet.{u}}
    {u : A ⟶ A'} {a : A ⟶ A''} {lA : A' ⟶ PA} {rA : A'' ⟶ PA} (hA : IsPushout u a lA rA) [Mono u]
    {v : B ⟶ B'} {b : B ⟶ B''} {lB : B' ⟶ PB} {rB : B'' ⟶ PB} (hB : IsPushout v b lB rB) [Mono v]
    {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} (φ : PA ⟶ PB) [Mono φ]
    (hu : u ≫ f' = f ≫ v) (ha : a ≫ f'' = f ≫ b)
    (hl : lA ≫ φ = f' ≫ lB) (hr : rA ≫ φ = f'' ≫ rB)
    (hf : IsRightAnodyne f) (hf' : IsRightAnodyne f') (hf'' : IsRightAnodyne f'') :
    IsRightAnodyne φ :=
  (isCofinal_iff_isRightAnodyne_of_mono φ).1
    (isCofinal_of_isPushout_of_isRightAnodyne hA hB φ hu ha hl hr hf hf' hf'')

/-- **Dual of corrected HTT Corollary 4.1.2.3 for left anodyne maps.**
Given pushouts of spans with left-leg monomorphisms and compatible left anodyne maps, if the
induced map `φ : P_A ⟶ P_B` is a monomorphism, then `φ` is left anodyne. -/
theorem isLeftAnodyne_of_isPushout_of_isLeftAnodyne_of_mono
    {A A' A'' PA B B' B'' PB : SSet.{u}}
    {u : A ⟶ A'} {a : A ⟶ A''} {lA : A' ⟶ PA} {rA : A'' ⟶ PA} (hA : IsPushout u a lA rA) [Mono u]
    {v : B ⟶ B'} {b : B ⟶ B''} {lB : B' ⟶ PB} {rB : B'' ⟶ PB} (hB : IsPushout v b lB rB) [Mono v]
    {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} (φ : PA ⟶ PB) [Mono φ]
    (hu : u ≫ f' = f ≫ v) (ha : a ≫ f'' = f ≫ b)
    (hl : lA ≫ φ = f' ≫ lB) (hr : rA ≫ φ = f'' ≫ rB)
    (hf : IsLeftAnodyne f) (hf' : IsLeftAnodyne f') (hf'' : IsLeftAnodyne f'') :
    IsLeftAnodyne φ := by
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  rw [isLeftAnodyne_iff_op_isRightAnodyne] at hf hf' hf'' ⊢
  have : Mono (SSet.opFunctor.map u) := inferInstance
  have : Mono (SSet.opFunctor.map v) := inferInstance
  have : Mono (SSet.opFunctor.map φ) := inferInstance
  exact isRightAnodyne_of_isPushout_of_isRightAnodyne_of_mono
    (hA.map SSet.opFunctor) (hB.map SSet.opFunctor) (SSet.opFunctor.map φ)
    (by rw [← Functor.map_comp, ← Functor.map_comp, hu])
    (by rw [← Functor.map_comp, ← Functor.map_comp, ha])
    (by rw [← Functor.map_comp, ← Functor.map_comp, hl])
    (by rw [← Functor.map_comp, ← Functor.map_comp, hr])
    hf hf' hf''

/-! ### Source erratum counterexample to printed HTT Corollary 4.1.2.3 -/

/-- **Counterexample to the printed statement of HTT Corollary 4.1.2.3 (without `Mono φ`).**
Take `A = Δ[0]`, `A' = A'' = Δ[1]`, `u = a = d⁰ : Δ[0] ↪ Δ[1]` (the terminal vertex `{1}`),
`B = B' = B'' = Δ[1]`, `v = b = 𝟙 Δ[1]`, `f = d⁰`, and `f' = f'' = 𝟙 Δ[1]`.
Then `u` and `v` are monomorphisms and `f`, `f'`, `f''` are right anodyne, yet the induced map
`φ : Δ[1] ⨿_{Δ[0]} Δ[1] ⟶ Δ[1]` identifies the two distinct copies of vertex `0`, so `φ` is
neither a monomorphism nor right anodyne (although it is cofinal by
`isCofinal_of_isPushout_of_isRightAnodyne`). -/
theorem exists_isPushout_isRightAnodyne_not_isRightAnodyne :
    ∃ (A A' A'' PA B B' B'' PB : SSet.{u})
      (u : A ⟶ A') (a : A ⟶ A'') (lA : A' ⟶ PA) (rA : A'' ⟶ PA)
      (v : B ⟶ B') (b : B ⟶ B'') (lB : B' ⟶ PB) (rB : B'' ⟶ PB)
      (f : A ⟶ B) (f' : A' ⟶ B') (f'' : A'' ⟶ B'') (φ : PA ⟶ PB),
      IsPushout u a lA rA ∧ IsPushout v b lB rB ∧
      Mono u ∧ Mono v ∧
      u ≫ f' = f ≫ v ∧ a ≫ f'' = f ≫ b ∧
      lA ≫ φ = f' ≫ lB ∧ rA ≫ φ = f'' ≫ rB ∧
      IsRightAnodyne f ∧ IsRightAnodyne f' ∧ IsRightAnodyne f'' ∧
      ¬ Mono φ ∧ ¬ IsRightAnodyne φ := by
  let d0 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.δ (0 : Fin 2)
  have hd0_ra : IsRightAnodyne d0 :=
    (isCofinal_iff_isRightAnodyne_of_mono d0).1 isCofinal_terminalEndpoint
  have hid_ra : IsRightAnodyne (𝟙 (Δ[1] : SSet.{u})) :=
    (isCofinal_iff_isRightAnodyne_of_mono (𝟙 _)).1 (isCofinal_of_isIso _)
  let PA : SSet.{u} := pushout d0 d0
  let φ : PA ⟶ (Δ[1] : SSet.{u}) := pushout.desc (𝟙 Δ[1]) (𝟙 Δ[1]) rfl
  have hNotMono : ¬ Mono φ := by
    intro hMono
    let mL : (Δ[1] : SSet.{u}) ⟶ Δ[2] := SSet.stdSimplex.δ (1 : Fin 3)
    let mR : (Δ[1] : SSet.{u}) ⟶ Δ[2] := SSet.stdSimplex.δ (0 : Fin 3)
    have hcomm : d0 ≫ mL = d0 ≫ mR := by
      change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
        SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
    let sep : PA ⟶ (Δ[2] : SSet.{u}) := pushout.desc mL mR hcomm
    let v0 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.δ (1 : Fin 2)
    have heq_φ : (v0 ≫ pushout.inl d0 d0) ≫ φ = (v0 ≫ pushout.inr d0 d0) ≫ φ := by
      simp only [Category.assoc, φ, pushout.inl_desc, pushout.inr_desc]
    have heq_PA : v0 ≫ pushout.inl d0 d0 = v0 ≫ pushout.inr d0 d0 :=
      (cancel_mono φ).1 heq_φ
    have heq_sep : (v0 ≫ pushout.inl d0 d0) ≫ sep = (v0 ≫ pushout.inr d0 d0) ≫ sep :=
      congrArg (· ≫ sep) heq_PA
    simp only [Category.assoc, sep, pushout.inl_desc, pushout.inr_desc] at heq_sep
    have hval := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦
      (SSet.yonedaEquiv g).down.toOrderHom 0) heq_sep
    change (0 : Fin 3) = (1 : Fin 3) at hval
    exact absurd hval (by decide)
  exact ⟨Δ[0], Δ[1], Δ[1], PA, Δ[1], Δ[1], Δ[1], Δ[1],
    d0, d0, pushout.inl d0 d0, pushout.inr d0 d0,
    𝟙 Δ[1], 𝟙 Δ[1], 𝟙 Δ[1], 𝟙 Δ[1],
    d0, 𝟙 Δ[1], 𝟙 Δ[1], φ,
    IsPushout.of_hasPushout d0 d0, IsPushout.of_horiz_isIso ⟨rfl⟩,
    inferInstance, inferInstance,
    by simp, by simp,
    by simp [φ], by simp [φ],
    hd0_ra, hid_ra, hid_ra, hNotMono, fun hRA ↦ hNotMono (mono_of_isRightAnodyne hRA)⟩

end

end HigherToposTheory

module

public import HigherToposTheory.Chapter1.KanRealizationHomotopyGroupComparison
public import HigherToposTheory.Chapter7.ClassicalSheafCohomologyComplete
public import HigherToposTheory.Chapter7.WielandPowerAttachment
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Nonvanishing and prime exact order for the sphere power attachment

Combining `HigherToposTheory.Chapter1.KanRealizationHomotopyGroupComparison` with
`ClassicalSheafCohomologyComplete.emKanSpaceHomotopyGroupMulEquiv` gives a pointed-set
receiver from `Multiplicative M` to Mathlib's topological homotopy group
`π_{n+1}(|K(M, n + 1)|, realizedVertex 0)` preserving `1`.

Specializing to `M = ZMod k` in degree `2` and feeding the resulting finite group of
cardinality `k` into `WielandPowerAttachment.exists_restriction_iff` establishes on the
literal formal geometric model `WielandPowerAttachment.space k`:
- nonvanishing of the literal bottom class `SpherePower.classAt WielandPowerAttachment.pole (WielandPowerAttachment.bottom k) rfl ≠ 1` for every `k ≥ 2`;
- exact order `orderOf (SpherePower.classAt WielandPowerAttachment.pole (WielandPowerAttachment.bottom p) rfl) = p` for every prime `p` (with concrete witness `p = 2`).

**Scope:** This is a scoped prerequisite on the formal geometric model
`WielandPowerAttachment.space k` toward the coefficient space in
[HTT Warning 7.2.2.31, printed p. 736](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754).
It does not establish HTT Warning 7.2.2.31, Moore-space homology, `π_2 ≅ ZMod k`,
`p`-power torsion of all homotopy groups, or the cyclic diagonal property.
A pointed-set bijection `emRealizationPi2Equiv k` preserving `1` alone does not establish
exact composite order (e.g., at `k = 4`, as witnessed in
`Examples/WielandPowerAttachmentOrder.lean`), without excluding other possible proofs.
-/

public section

open CategoryTheory Simplicial SSet
open scoped Topology

universe u

namespace HigherToposTheory

noncomputable section

/-- Pointed-set equivalence from `Multiplicative M` to Mathlib's topological homotopy group
`π_{n+1}(|K(M, n + 1)|, realizedVertex 0)` preserving `1`. -/
def emRealizationHomotopyGroupEquiv (M : AddCommGrpCat.{u}) (n : ℕ) :
    Multiplicative M ≃
      π_ (n + 1) |(ClassicalSheafCohomologyComplete.emKanSpace M (n + 1)).obj|
        (realizedVertex (0 : (ClassicalSheafCohomologyComplete.emKanSpace M (n + 1)).obj _⦋0⦌)) := by
  letI : (ClassicalSheafCohomologyComplete.doldKanSSet
      (ClassicalSheafCohomologyComplete.singleChainObj M (n + 1))).KanComplex :=
    ClassicalSheafCohomologyComplete.kanComplex_doldKanSSet _
  exact (ClassicalSheafCohomologyComplete.emKanSpaceHomotopyGroupMulEquiv M n).symm.toEquiv.trans
    (kanRealizationHomotopyGroupEquiv _ n 0)

/-- `emRealizationHomotopyGroupEquiv` preserves the neutral element `1`. -/
theorem emRealizationHomotopyGroupEquiv_one (M : AddCommGrpCat.{u}) (n : ℕ) :
    emRealizationHomotopyGroupEquiv M n 1 = 1 := by
  let : (ClassicalSheafCohomologyComplete.doldKanSSet
      (ClassicalSheafCohomologyComplete.singleChainObj M (n + 1))).KanComplex :=
    ClassicalSheafCohomologyComplete.kanComplex_doldKanSSet _
  change kanRealizationHomotopyGroupEquiv _ n 0
    ((ClassicalSheafCohomologyComplete.emKanSpaceHomotopyGroupMulEquiv M n).symm 1) = 1
  rw [map_one, kanRealizationHomotopyGroupEquiv_one]

/-- Concrete `K(ZMod k, 2)` pointed-set receiver: a bijection from `Multiplicative (ZMod k)` to
Mathlib's topological `π_ 2 |K(ZMod k, 2)| (realizedVertex 0)` preserving `1`. -/
def emRealizationPi2Equiv (k : ℕ) :
    Multiplicative (ZMod k) ≃
      π_ 2 |(ClassicalSheafCohomologyComplete.emKanSpace
        (AddCommGrpCat.of (ZMod k)) 2).obj|
        (realizedVertex (0 : (ClassicalSheafCohomologyComplete.emKanSpace
          (AddCommGrpCat.of (ZMod k)) 2).obj _⦋0⦌)) :=
  emRealizationHomotopyGroupEquiv (AddCommGrpCat.of (ZMod k)) 1

/-- `emRealizationPi2Equiv` preserves the neutral element `1`. -/
theorem emRealizationPi2Equiv_one (k : ℕ) :
    emRealizationPi2Equiv k 1 = 1 :=
  emRealizationHomotopyGroupEquiv_one (AddCommGrpCat.of (ZMod k)) 1

namespace WielandPowerAttachment

private theorem classAt_comp_eq_one_of_eq_one {n : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (o : EuclideanSphere (n + 1)) (k : C(X, Y)) (f : C(EuclideanSphere (n + 1), X))
    (hf : f o = x) (hky : k x = y)
    (h1 : SpherePower.classAt o f hf = 1) :
    SpherePower.classAt o (k.comp f) ((congrArg k hf).trans hky) = 1 := by
  subst hky
  rw [← SpherePower.homotopyGroupMap_classAt o k f hf, h1, map_one]

/-- Nonvanishing of the literal bottom class in `WielandPowerAttachment.space k` for every
`k ≥ 2`, obtained from `emRealizationPi2Equiv k`, Lagrange's theorem on the finite group
`π_ 2 |K(ZMod k, 2)|` of cardinality `k`, and `WielandPowerAttachment.exists_restriction_iff`. -/
theorem bottomClass_ne_one (k : ℕ) (hk : 2 ≤ k) :
    SpherePower.classAt pole (bottom k) rfl ≠ 1 := by
  have : NeZero k := ⟨by omega⟩
  have : Fact (1 < k) := ⟨by omega⟩
  let T := |(ClassicalSheafCohomologyComplete.emKanSpace (AddCommGrpCat.of (ZMod k)) 2).obj|
  let t₀ : T := realizedVertex (0 : (ClassicalSheafCohomologyComplete.emKanSpace
    (AddCommGrpCat.of (ZMod k)) 2).obj _⦋0⦌)
  let e : Multiplicative (ZMod k) ≃ π_ 2 T t₀ := emRealizationPi2Equiv k
  let : Fintype (π_ 2 T t₀) := Fintype.ofEquiv (Multiplicative (ZMod k)) e
  have hcard : Fintype.card (π_ 2 T t₀) = k := by
    rw [Fintype.card_congr e.symm, Fintype.card_congr Multiplicative.toAdd]
    exact ZMod.card k
  let a : π_ 2 T t₀ := e (Multiplicative.ofAdd (1 : ZMod k))
  have ha_ne : a ≠ 1 := by
    intro h
    have h' : e (Multiplicative.ofAdd (1 : ZMod k)) = e 1 :=
      h.trans (emRealizationPi2Equiv_one k).symm
    have h10 : (1 : ZMod k) = 0 := e.injective h'
    exact one_ne_zero h10
  have ha_pow : a ^ k = 1 := by
    rw [← hcard]
    exact pow_card_eq_one
  obtain ⟨F, hF, hclass⟩ := (exists_restriction_iff k a).mpr ha_pow
  intro hbot
  have htriv : SpherePower.classAt pole (F.comp (bottom k)) hF = 1 :=
    classAt_comp_eq_one_of_eq_one pole F (bottom k) rfl hF hbot
  exact ha_ne (hclass.symm.trans htriv)

/-- Exact order of the literal bottom class in `WielandPowerAttachment.space p` for every
prime `p`, combining `bottomClass_ne_one` with `bottomClass_pow`. -/
theorem bottomClass_orderOf_of_prime (p : ℕ) (hp : p.Prime) :
    orderOf (SpherePower.classAt pole (bottom p) rfl) = p := by
  have hne : SpherePower.classAt pole (bottom p) rfl ≠ 1 :=
    bottomClass_ne_one p hp.two_le
  have hpow : SpherePower.classAt pole (bottom p) rfl ^ p = 1 :=
    bottomClass_pow p
  have hdvd : orderOf (SpherePower.classAt pole (bottom p) rfl) ∣ p :=
    orderOf_dvd_of_pow_eq_one hpow
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
  · exact (hne (orderOf_eq_one_iff.mp h1)).elim
  · exact hp'

/-- Concrete `k = 2` witness: the literal bottom class in `WielandPowerAttachment.space 2`
has exact order `2`. -/
theorem bottomClass_two_orderOf :
    orderOf (SpherePower.classAt pole (bottom 2) rfl) = 2 :=
  bottomClass_orderOf_of_prime 2 Nat.prime_two

end WielandPowerAttachment

end

end HigherToposTheory

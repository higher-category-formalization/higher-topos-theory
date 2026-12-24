module

public import HigherToposTheory.Chapter6.ConnectiveMorphisms
public import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter7.HomotopyDimension
import HigherToposTheory.Chapter7.HypercompleteSheaves
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Connective objects and their finite products

An object `x` of an `∞`-topos is `n`-connective when the morphism `x ⟶ 1` to a final object is
`n`-connective ([HTT Definition 6.5.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679),
April 9, 2017, printed p. 661). This is `IsNConnectiveObject n x`. As for morphisms, the degree is
an element of `WithBot (WithTop ℕ)`, so that `-1` and `∞` are included.

## Main results

- `isNConnectiveObject_iff`: the final object and the morphism to it do not matter.
- `ConnectivityAmbient.isNConnective_of_retract`: `n`-connective morphisms with a fixed target are
  stable under retracts, in every degree.
- `IsInfinityTopos.isNConnectiveObject_of_isProductDiagram`:
  [HTT Corollary 6.5.1.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=680), the cone point
  of a finite product diagram of `n`-connective objects is `n`-connective. The empty product, which
  is a final object, is included. `IsInfinityTopos.exists_isProductDiagram_isNConnectiveObject`
  adds that these products exist.

## Proofs

HTT deduces the corollary from Proposition 6.5.1.12 and Lemma 6.5.1.2, so from properties of the
truncation functors. Here Proposition 6.5.1.16 is used, with its
two-out-of-three statements for composites. For two objects, `x × y ⟶ y` is a base
change of `x ⟶ 1`, so it is `n`-connective, and so is its composite with `y ⟶ 1`. By induction, a
finite family has an `n`-connective iterated pullback `Q` over the final object. Every family of
morphisms from `w` to the members of the family factors through `Q` in the homotopy category. So the
cone point of a product diagram is a retract of `Q`.

For retracts, let `x ⟶ Q ⟶ x` be an identity, let `Q` be `(n + 1)`-connective, and let `x` be
`n`-connective by induction. Then `x ⟶ Q` is `n`-connective
(`ConnectivityAmbient.isNConnective_of_comp_of_succ`), so its retraction `Q ⟶ x` is
`(n + 1)`-connective (`ConnectivityAmbient.isNConnective_succ_of_comp`), and hence `x` is
`(n + 1)`-connective.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

/-! ### Connective objects -/

/-- **HTT Definition 6.5.1.10 for objects.** An object `x` is `n`-connective if the morphism from
`x` to a final object is `n`-connective. See `isNConnectiveObject_iff` for the independence of the
choices. -/
def IsNConnectiveObject (n : WithBot (WithTop ℕ)) (x : C _⦋0⦌) : Prop :=
  ∃ (t : C _⦋0⦌) (f : Edge x t), IsFinal C t ∧ IsNConnective n f

/-- Defining unfolding of `IsNConnectiveObject`. -/
theorem isNConnectiveObject_iff_exists {n : WithBot (WithTop ℕ)} {x : C _⦋0⦌} :
    IsNConnectiveObject n x ↔ ∃ (t : C _⦋0⦌) (f : Edge x t), IsFinal C t ∧ IsNConnective n f :=
  Iff.rfl

/-- The connectivity of `x` can be tested on any morphism from `x` to any final object. -/
theorem isNConnectiveObject_iff [C.Quasicategory] {n : WithBot (WithTop ℕ)} {x t : C _⦋0⦌}
    (ht : IsFinal C t) (f : Edge x t) : IsNConnectiveObject n x ↔ IsNConnective n f := by
  refine ⟨?_, fun hf ↦ ⟨t, f, ht, hf⟩⟩
  rintro ⟨s, g, hs, hg⟩
  have hterm {t : C _⦋0⦌} (ht : IsFinal C t) : Nonempty (IsTerminal (HomotopyCategory.mk t)) :=
    ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory
  exact (isNConnective_iff_of_commSq (Iso.refl _) ((hterm hs).some.uniqueUpToIso (hterm ht).some)
    ((hterm ht).some.hom_ext _ _) n).1 hg

/-- An `n`-connective object is `m`-connective for all `m ≤ n`. -/
theorem IsNConnectiveObject.mono {m n : WithBot (WithTop ℕ)} {x : C _⦋0⦌}
    (hx : IsNConnectiveObject n x) (hmn : m ≤ n) : IsNConnectiveObject m x := by
  obtain ⟨t, f, ht, hf⟩ := hx
  exact ⟨t, f, ht, hf.mono hmn⟩

/-- A final object is `n`-connective for all `n`, including `∞`. -/
theorem isNConnectiveObject_of_isFinal [C.Quasicategory] {t : C _⦋0⦌} (ht : IsFinal C t)
    (n : WithBot (WithTop ℕ)) : IsNConnectiveObject n t :=
  ⟨t, Edge.id t, ht, isNConnective_of_isIso _ (by
    rw [HomotopyCategory.homMk_id]
    infer_instance) n⟩

/-- If there is a final object, then every object is `(-1)`-connective. -/
theorem isNConnectiveObject_bot {x t : C _⦋0⦌} (ht : IsFinal C t) : IsNConnectiveObject ⊥ x := by
  obtain ⟨e, he, he'⟩ := ht.exists_hom x
  exact ⟨t, Edge.mk e he he', ht, isNConnective_bot _⟩

namespace ConnectivityAmbient

/-! ### Retracts -/

/-- **Retracts.** Let `f : x ⟶ z` be a retract of `g : y ⟶ z` over `z` in the homotopy category. If
`g` is `n`-connective, then so is `f`. -/
theorem isNConnective_of_retract (hC : ConnectivityAmbient C) {x y z : C _⦋0⦌} {f : Edge x z}
    {g : Edge y z} (i : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)
    (r : HomotopyCategory.mk y ⟶ HomotopyCategory.mk x) (hir : i ≫ r = 𝟙 _)
    (hi : i ≫ homMk g = homMk f) (hr : r ≫ homMk f = homMk g) {n : WithBot (WithTop ℕ)}
    (hg : IsNConnective n g) : IsNConnective n f := by
  have := hC.quasicategory
  obtain ⟨i, rfl⟩ := exists_edge_of_homotopyCategory_hom i
  obtain ⟨r, rfl⟩ := exists_edge_of_homotopyCategory_hom r
  have key (k : ℕ) : IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) g →
      IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) f := by
    induction k with
    | zero =>
      rw [show (((0 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) = 0 from rfl, isNConnective_zero_iff,
        isNConnective_zero_iff]
      exact hC.isEffectiveEpimorphism_of_comp hr
    | succ k ih =>
      intro hg
      have hk := ih (hg.mono (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 k.le_succ)))
      have hid := isNConnective_of_isIso (Edge.id x) (by
        rw [HomotopyCategory.homMk_id]
        infer_instance) (((k + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      have hr' := hC.isNConnective_succ_of_comp (hir.trans (HomotopyCategory.homMk_id x).symm)
        (hC.isNConnective_of_comp_of_succ hi hg hk) hid
      exact (hC.isNConnective_iff_comp hr hr').2 hg
  cases n with
  | bot => exact isNConnective_bot f
  | coe n =>
    cases n with
    | top => exact isNConnective_top_iff.2 fun n ↦ key n (isNConnective_top_iff.1 hg n)
    | coe n => exact key n hg

/-- A retract of an `n`-connective object in the homotopy category is `n`-connective. -/
theorem isNConnectiveObject_of_retract (hC : ConnectivityAmbient C) {x y : C _⦋0⦌}
    (i : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)
    (r : HomotopyCategory.mk y ⟶ HomotopyCategory.mk x) (hir : i ≫ r = 𝟙 _)
    {n : WithBot (WithTop ℕ)} (hy : IsNConnectiveObject n y) : IsNConnectiveObject n x := by
  have := hC.quasicategory
  obtain ⟨t, g, ht, hg⟩ := hy
  obtain ⟨e, he, he'⟩ := ht.exists_hom x
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal t).1
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)).isTerminal_homotopyCategory
  exact ⟨t, Edge.mk e he he', ht, hC.isNConnective_of_retract i r hir (hterm.hom_ext _ _)
    (hterm.hom_ext _ _) hg⟩

/-! ### Finite products -/

/-- A finite family of `n`-connective objects admits an `n`-connective object `Q` with morphisms to
its members, through which every family of morphisms from one object factors. -/
private theorem exists_weakProduct (hC : ConnectivityAmbient C) {n : WithBot (WithTop ℕ)}
    (A : Type u) [Finite A] : ∀ x : A → C _⦋0⦌, (∀ a, IsNConnectiveObject n (x a)) →
      ∃ (Q : C _⦋0⦌) (π : ∀ a, HomotopyCategory.mk Q ⟶ HomotopyCategory.mk (x a)),
        IsNConnectiveObject n Q ∧
          ∀ (w : C _⦋0⦌) (φ : ∀ a, HomotopyCategory.mk w ⟶ HomotopyCategory.mk (x a)),
            ∃ χ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk Q, ∀ a, χ ≫ π a = φ a := by
  have := hC.quasicategory
  obtain ⟨t, ht⟩ := hC.exists_isFinal
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal t).1
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)).isTerminal_homotopyCategory
  induction A using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro x hx
    obtain ⟨Q, π, hQ, h⟩ := ih (x ∘ e) fun a ↦ hx _
    refine ⟨Q, Equiv.piCongrLeft (fun b ↦ HomotopyCategory.mk Q ⟶ HomotopyCategory.mk (x b)) e π,
      hQ, fun w φ ↦ ?_⟩
    obtain ⟨χ, hχ⟩ := h w fun a ↦ φ (e a)
    refine ⟨χ, e.surjective.forall.2 fun a ↦ ?_⟩
    exact (congrArg (χ ≫ ·) (Equiv.piCongrLeft_apply_apply
      (fun b ↦ HomotopyCategory.mk Q ⟶ HomotopyCategory.mk (x b)) e π a)).trans (hχ a)
  | h_empty =>
    exact fun x _ ↦ ⟨t, fun a ↦ a.elim, isNConnectiveObject_of_isFinal ht n,
      fun w _ ↦ ⟨hterm.from _, fun a ↦ a.elim⟩⟩
  | h_option ih =>
    intro x hx
    obtain ⟨Q, π, hQ, h⟩ := ih (fun a ↦ x (some a)) fun a ↦ hx _
    obtain ⟨f, hf, hf'⟩ := ht.exists_hom Q
    obtain ⟨g, hg, hg'⟩ := ht.exists_hom (x none)
    obtain ⟨P, p₁, p₂, S, hS, hsq⟩ := exists_isPullbackSquare_isSquareWithSides
      hC.isCartesianFibration (Edge.mk f hf hf') (Edge.mk g hg hg')
    have hP : IsNConnectiveObject n P := by
      obtain ⟨k, hk⟩ := exists_edge_of_homotopyCategory_hom
        (homMk p₁ ≫ homMk (Edge.mk f hf hf'))
      refine ⟨t, k, ht, hC.isNConnective_comp hk.symm ?_ ((isNConnectiveObject_iff ht _).1 hQ)⟩
      exact hC.isNConnective_of_isPullbackSquare hS hsq ((isNConnectiveObject_iff ht _).1 (hx none))
    refine ⟨P, fun a ↦ match a with
      | none => homMk p₂
      | some a => homMk p₁ ≫ π a, hP, fun w φ ↦ ?_⟩
    obtain ⟨χ, hχ⟩ := h w fun a ↦ φ (some a)
    obtain ⟨ψ, hψ₁, hψ₂⟩ := hS.exists_hom hsq.left hsq.top hsq.bottom hsq.right χ (φ none)
      (hterm.hom_ext _ _)
    refine ⟨ψ, fun a ↦ ?_⟩
    cases a with
    | none => exact hψ₂
    | some a => exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π a) hψ₁).trans (hχ a))

/-- **HTT Corollary 6.5.1.13.** The cone point of a product diagram of finitely many `n`-connective
objects is `n`-connective. The degree is arbitrary, including `-1` and `∞`, and the family may be
empty. -/
theorem isNConnectiveObject_of_isProductDiagram (hC : ConnectivityAmbient C)
    {n : WithBot (WithTop ℕ)} {A : Type u} [Finite A]
    {q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C} (hq : IsProductDiagram q)
    (h : ∀ a, IsNConnectiveObject n
      ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a))) :
    IsNConnectiveObject n (limitConeApex q) := by
  have := hC.quasicategory
  obtain ⟨Q, π, hQ, hπ⟩ := hC.exists_weakProduct A _ h
  obtain ⟨i, hi⟩ := hπ _ fun a ↦ homMk (limitConeLeg q (discreteVertex a))
  obtain ⟨r, hr⟩ := hq.exists_comp_leg π
  refine hC.isNConnectiveObject_of_retract i r (hq.hom_ext fun a ↦ ?_) hQ
  rw [Category.assoc, hr, hi, Category.id_comp]

/-- Every finite family of objects has a product diagram. -/
theorem exists_isProductDiagram (hC : ConnectivityAmbient C) {A : Type u} [Finite A]
    (x : A → C _⦋0⦌) : ∃ q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C,
      simplicialJoinInr _ _ ≫ q = discreteDiagram x ∧ IsProductDiagram q := by
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  exact hC.exists_isLimitDiagram _ _

end ConnectivityAmbient

/-! ### Objects of an `∞`-topos -/

section InfinityTopos

variable {X : SSet.{u + 1}}

/-- **HTT Corollary 6.5.1.13.** Let `q` be a product diagram of a finite family of `n`-connective
objects of an `∞`-topos. Then its cone point is `n`-connective. The degree is arbitrary, including
`-1` and `∞`, and the family may be empty. -/
theorem IsInfinityTopos.isNConnectiveObject_of_isProductDiagram
    (hX : IsInfinityTopos.{u, u + 1} X) {n : WithBot (WithTop ℕ)} {A : Type (u + 1)} [Finite A]
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ⟶ X} (hq : IsProductDiagram q)
    (h : ∀ a, IsNConnectiveObject n
      ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a))) :
    IsNConnectiveObject n (limitConeApex q) :=
  hX.connectivityAmbient.isNConnectiveObject_of_isProductDiagram hq h

/-- **HTT Corollary 6.5.1.13, with existence.** Every finite family of `n`-connective objects of an
`∞`-topos has a product diagram, and its cone point is `n`-connective. -/
theorem IsInfinityTopos.exists_isProductDiagram_isNConnectiveObject
    (hX : IsInfinityTopos.{u, u + 1} X) {n : WithBot (WithTop ℕ)} {A : Type (u + 1)} [Finite A]
    (x : A → X _⦋0⦌) (h : ∀ a, IsNConnectiveObject n (x a)) :
    ∃ q : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ⟶ X,
      simplicialJoinInr _ _ ≫ q = discreteDiagram x ∧ IsProductDiagram q ∧
        IsNConnectiveObject n (limitConeApex q) := by
  obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isProductDiagram x
  refine ⟨q, hq, hlim, hX.isNConnectiveObject_of_isProductDiagram hlim fun a ↦ ?_⟩
  rw [hq, discreteDiagram_app_zero]
  exact h a

end InfinityTopos

end

end HigherToposTheory

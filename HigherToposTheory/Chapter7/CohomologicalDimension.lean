module

public import HigherToposTheory.Chapter7.EilenbergMacLaneObjects
public import HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension
public import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

/-!
# Cohomological dimension

An `∞`-topos of homotopy dimension `≤ n` has cohomological dimension `≤ n`. This is the first
sentence of [HTT Corollary 7.2.2.30](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754)
(April 9, 2017, printed p. 736). The converse, for `n ≥ 2` and finite homotopy dimension, is not
treated.

## Global sections of highly connective objects

Let `X` be an `∞`-topos of homotopy dimension `≤ n` with final object `1`, and let `x` be an
`(n + 1)`-connective object of `X`. Then `π₀ Map(1, x)` is a point
(`HasHomotopyDimensionLE.nonempty_unique_globalSection`). Neither a base point nor truncatedness is
needed. The proof: a global section `1 ⟶ x` is `n`-connective, because `x ⟶ 1` is
`(n + 1)`-connective. So for two global sections `s` and `s'` the pullback `1 ×_x 1 ⟶ 1` is
`n`-connective. Hence `1 ×_x 1` has a global section, that is, `s` and `s'` are homotopic.

More generally, for a geometric morphism `f : X → 𝒮` the space `f_* x` of global sections of an
`(n + m)`-connective object `x` is `m`-connective
(`GeometricMorphism.isNConnectiveObject_pushforward`). This is HTT Lemma 7.2.1.7 for `x ⟶ 1`.

## Cohomological dimension

By [HTT Definition 7.2.2.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=747) the `k`-th
cohomology group of `X` with coefficients in a sheaf `A` of abelian groups is
`H^k(X; A) = π₀ Map(1, K(A, k))`. By
[HTT Definition 7.2.2.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=748) the `∞`-topos `X`
has cohomological dimension `≤ n` if these groups vanish for all `A` and all `k > n`.

The Eilenberg-MacLane objects `K(A, k)` are not constructed here. So the definition
`HasCohomologicalDimensionLE` quantifies over the Eilenberg-MacLane objects of degree `k` which are
of the form `K(A, k)` with `A` abelian (`IsAbelianEilenbergMacLaneObject`). By HTT Proposition
7.2.2.12 these are all Eilenberg-MacLane objects if `k ≥ 2`. For `k = 1` they are the ones with an
abelian fundamental group, that is, the loop objects of Eilenberg-MacLane objects of degree `2`. If
the condition on `k = 1` were dropped, the definition for `n ≤ 0` would include `H¹` with
coefficients in sheaves of nonabelian groups, and this is stronger than the printed one. For `n ≥ 1`
this makes no difference (`hasCohomologicalDimensionLE_iff_of_one_le`). The vanishing theorem itself
also holds for nonabelian groups (`IsInfinityTopos.nonempty_unique_of_isEilenbergMacLaneObject`).
HTT Remark 7.2.2.19 mentions still stronger conditions in low degrees, for coefficients defined up
to inner automorphisms.

## Main results

- `HasHomotopyDimensionLE.nonempty_unique_globalSection`,
  `HasHomotopyDimensionLE.nonempty_unique_π₀_mappingSpace`: `π₀ Map(1, x)` is a point.
- `IsInfinityTopos.nonempty_unique_of_isEilenbergMacLaneObject`: the case of an Eilenberg-MacLane
  object of degree `k > n`.
- `HasCohomologicalDimensionLE`: cohomological dimension `≤ n`, with the equivalent form
  `hasCohomologicalDimensionLE_iff_π₀` in terms of mapping spaces.
- `IsInfinityTopos.hasCohomologicalDimensionLE`: HTT Corollary 7.2.2.30, first sentence.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint cylinderMappingFiber
  cylinderMappingFiberComponentsEquiv)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

/-! ### Global sections of highly connective objects -/

private theorem isTerminal_mk_of_isFinal [C.Quasicategory] {t : C _⦋0⦌} (ht : IsFinal C t) :
    Nonempty (IsTerminal (HomotopyCategory.mk t)) :=
  ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory

/-- A global section `1 ⟶ x` of an `(n + 1)`-connective object is an `n`-connective morphism. Here
`n ≥ -1`, and `connectivityDegree n 1` is `n + 1`. -/
theorem ConnectivityAmbient.isNConnective_globalSection (hC : ConnectivityAmbient C)
    {n : WithBot ℕ} {t x : C _⦋0⦌} (ht : IsFinal C t)
    (hx : IsNConnectiveObject (connectivityDegree n 1) x) (s : Edge t x) :
    IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) s := by
  have := hC.quasicategory
  cases n with
  | bot => exact isNConnective_bot s
  | coe n =>
    obtain ⟨e, he, he'⟩ := ht.exists_hom x
    let g : Edge x t := Edge.mk e he he'
    obtain ⟨hT⟩ := isTerminal_mk_of_isFinal ht
    refine hC.isNConnective_of_comp_of_succ (g := g) (h := Edge.id t) (hT.hom_ext _ _)
      ((isNConnectiveObject_iff ht g).1 hx) (isNConnective_of_isIso _ ?_ _)
    rw [HomotopyCategory.homMk_id]
    infer_instance

/-- Let `C` have homotopy dimension `≤ n`, where `n ≥ -1`, and let `x` be `(n + 1)`-connective. Then
any two global sections of `x` are homotopic. -/
theorem HasHomotopyDimensionLE.homMk_globalSection_eq (hC : ConnectivityAmbient C)
    {n : WithBot ℕ} {t x : C _⦋0⦌} (ht : IsFinal C t) (hn : HasHomotopyDimensionLE C t n)
    (hx : IsNConnectiveObject (connectivityDegree n 1) x) (s s' : Edge t x) :
    homMk s = homMk s' := by
  have := hC.quasicategory
  obtain ⟨w, q, q', σ, hσ, h⟩ :=
    exists_isPullbackSquare_isSquareWithSides hC.isCartesianFibration s s'
  obtain ⟨r⟩ := hn w q (hC.isNConnective_of_isPullbackSquare hσ h
    (hC.isNConnective_globalSection ht hx s'))
  obtain ⟨hT⟩ := isTerminal_mk_of_isFinal ht
  have hq : homMk r ≫ homMk q = 𝟙 _ := hT.hom_ext _ _
  have hq' : homMk r ≫ homMk q' = 𝟙 _ := hT.hom_ext _ _
  have := congrArg (homMk r ≫ ·) h.homMk_comp_eq
  rwa [← Category.assoc, ← Category.assoc, hq, hq', Category.id_comp, Category.id_comp] at this

/-- **`π₀ Map(1, x)` is a point.** Let `C` have homotopy dimension `≤ n`, where `n ≥ -1`, and let
`x` be `(n + 1)`-connective. Then `x` has a global section, and it is unique up to homotopy. No
truncatedness and no base point are needed. -/
theorem HasHomotopyDimensionLE.nonempty_unique_globalSection (hC : ConnectivityAmbient C)
    {n : WithBot ℕ} {t x : C _⦋0⦌} (ht : IsFinal C t) (hn : HasHomotopyDimensionLE C t n)
    (hx : IsNConnectiveObject (connectivityDegree n 1) x) :
    Nonempty (Unique (HomotopyCategory.mk t ⟶ HomotopyCategory.mk x)) := by
  have := hC.quasicategory
  obtain ⟨e, he, he'⟩ := ht.exists_hom x
  let g : Edge x t := Edge.mk e he he'
  obtain ⟨s⟩ := hn x g (((isNConnectiveObject_iff ht g).1 hx).mono (by
    cases n with
    | bot => exact bot_le
    | coe n => exact WithBot.coe_le_coe.2 le_self_add))
  refine ⟨⟨⟨homMk s⟩, fun φ ↦ ?_⟩⟩
  obtain ⟨s', rfl⟩ :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ
  exact hn.homMk_globalSection_eq hC ht hx s' s

/-- The mapping space form of `HasHomotopyDimensionLE.nonempty_unique_globalSection`. The simplicial
set `cylinderMappingFiber t x` is the fibre of `Fun(Δ¹, C) ⟶ C × C` over `(t, x)`. -/
theorem HasHomotopyDimensionLE.nonempty_unique_π₀_mappingSpace (hC : ConnectivityAmbient C)
    {n : WithBot ℕ} {t x : C _⦋0⦌} (ht : IsFinal C t) (hn : HasHomotopyDimensionLE C t n)
    (hx : IsNConnectiveObject (connectivityDegree n 1) x) :
    Nonempty (Unique (π₀ (cylinderMappingFiber t x))) := by
  have := hC.quasicategory
  obtain ⟨h⟩ := hn.nonempty_unique_globalSection hC ht hx
  exact ⟨(cylinderMappingFiberComponentsEquiv t x).unique⟩

/-! ### The connectivity of the space of global sections -/

/-- **Lowering of the connectivity by global sections.** Let `f : X → 𝒮` be a geometric morphism of
an `∞`-topos `X` of homotopy dimension `≤ n`, and let `x` be `(n + m)`-connective, where `n ≥ -1`
and `0 ≤ m ≤ ∞`. Then the space `f_* x` of global sections of `x` is `m`-connective. -/
theorem GeometricMorphism.isNConnectiveObject_pushforward {X : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} X spaces.{u}) {n : WithBot ℕ} {t : X _⦋0⦌}
    (ht : IsFinal X t) (hn : HigherToposTheory.HasHomotopyDimensionLE X t n) {m : WithTop ℕ}
    {x : X _⦋0⦌} (hx : IsNConnectiveObject (connectivityDegree n m) x) :
    IsNConnectiveObject (m : WithBot (WithTop ℕ)) (f.pushforward.app (op ⦋0⦌) x) := by
  obtain ⟨t', g, ht', hg⟩ := isNConnectiveObject_iff_exists.1 hx
  exact isNConnectiveObject_iff_exists.2 ⟨_, g.map f.pushforward, f.adjunction.isFinal_map ht',
    (f.hasHomotopyDimensionLE_iff ht n).2 hn m g hg⟩

/-! ### Eilenberg-MacLane objects -/

/-- For `n < k` the degree `n + 1` is at most `k`. -/
private theorem connectivityDegree_one_le {n : WithBot ℕ} {k : ℕ} (hk : n < k) :
    connectivityDegree n 1 ≤ ((k : WithTop ℕ) : WithBot (WithTop ℕ)) := by
  cases n with
  | bot => exact WithBot.coe_le_coe.2 bot_le
  | coe n =>
    refine WithBot.coe_le_coe.2 ?_
    exact_mod_cast Nat.succ_le_of_lt (WithBot.coe_lt_coe.1 hk)

/-- Every object `t` has a morphism to an Eilenberg-MacLane object, through the base point. For a
final object `t` this is a global section. -/
theorem IsEilenbergMacLaneObject.nonempty_hom [C.Quasicategory] {k : ℕ}
    {p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (hp : IsEilenbergMacLaneObject k p) (t : C _⦋0⦌) :
    Nonempty (HomotopyCategory.mk t ⟶
      HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) p)) := by
  obtain ⟨hT⟩ := isTerminal_mk_of_isFinal (isEilenbergMacLaneObject_iff.1 hp).1
  exact ⟨hT.from _ ≫ homMk (evaluatedEdge p)⟩

/-- **Vanishing in degrees above the homotopy dimension.** Let `C` have homotopy dimension `≤ n`,
where `n ≥ -1`, and let `1 ⟶ E` be an Eilenberg-MacLane object of degree `k > n`. Then
`π₀ Map(1, E)` is a point. For `k = 1` the group of `E` need not be abelian. -/
theorem HasHomotopyDimensionLE.nonempty_unique_of_isEilenbergMacLaneObject
    (hC : ConnectivityAmbient C) {n : WithBot ℕ} {t : C _⦋0⦌} (ht : IsFinal C t)
    (hn : HasHomotopyDimensionLE C t n) {k : ℕ} (hk : n < k)
    {p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (hp : IsEilenbergMacLaneObject k p) :
    Nonempty (Unique (HomotopyCategory.mk t ⟶
      HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) p))) :=
  hn.nonempty_unique_globalSection hC ht ((isEilenbergMacLaneObject_iff.1 hp).2.2.mono
    (connectivityDegree_one_le hk))

/-! ### Cohomological dimension -/

/-- The object `x` is a loop object `1 ×_y 1` of the pointed object `p : 1 ⟶ y`: there is a pullback
square with vertex `x` in which both sides ending in `y` are `p`. -/
def IsLoopObject (p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) (x : C _⦋0⦌) : Prop :=
  ∃ (q q' : Edge x ((arrowEndpoint C 0).app (op ⦋0⦌) p)) (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C),
    IsPullbackSquare s ∧ IsSquareWithSides s q q' (evaluatedEdge p) (evaluatedEdge p)

/-- Defining unfolding of `IsLoopObject`. -/
theorem isLoopObject_iff {p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {x : C _⦋0⦌} :
    IsLoopObject p x ↔ ∃ (q q' : Edge x ((arrowEndpoint C 0).app (op ⦋0⦌) p))
      (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C), IsPullbackSquare s ∧
        IsSquareWithSides s q q' (evaluatedEdge p) (evaluatedEdge p) :=
  Iff.rfl

/-- **The coefficient objects of cohomology.** An Eilenberg-MacLane object `p : 1 ⟶ E` of degree `k`
is *abelian* if it is of the form `K(A, k)` for a sheaf `A` of abelian groups. This is expressed
without the homotopy group `A`:

* for `k ≥ 2` there is no further condition;
* for `k = 1` the object `E` is a loop object of an Eilenberg-MacLane object of degree `2`;
* for `k = 0` it is a loop object of an Eilenberg-MacLane object of degree `1` which is itself a
  loop object of one of degree `2`.

That these are the objects `K(A, k)` of the source is HTT Proposition 7.2.2.12, together with
`Ω K(A, k + 1) = K(A, k)`. It is not proved here. -/
def IsAbelianEilenbergMacLaneObject (k : ℕ) (p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) : Prop :=
  IsEilenbergMacLaneObject k p ∧
    match k with
    | 0 => ∃ p₁ p₂ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌,
        IsEilenbergMacLaneObject 1 p₁ ∧ IsEilenbergMacLaneObject 2 p₂ ∧
          IsLoopObject p₁ ((arrowEndpoint C 1).app (op ⦋0⦌) p) ∧
            IsLoopObject p₂ ((arrowEndpoint C 1).app (op ⦋0⦌) p₁)
    | 1 => ∃ p₂ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌,
        IsEilenbergMacLaneObject 2 p₂ ∧ IsLoopObject p₂ ((arrowEndpoint C 1).app (op ⦋0⦌) p)
    | _ + 2 => True

section Abelian

variable {p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}

theorem IsAbelianEilenbergMacLaneObject.isEilenbergMacLaneObject {k : ℕ}
    (hp : IsAbelianEilenbergMacLaneObject k p) : IsEilenbergMacLaneObject k p :=
  hp.1

/-- In degree `0` two deloopings are required. -/
theorem isAbelianEilenbergMacLaneObject_zero_iff :
    IsAbelianEilenbergMacLaneObject 0 p ↔ IsEilenbergMacLaneObject 0 p ∧
      ∃ p₁ p₂ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌,
        IsEilenbergMacLaneObject 1 p₁ ∧ IsEilenbergMacLaneObject 2 p₂ ∧
          IsLoopObject p₁ ((arrowEndpoint C 1).app (op ⦋0⦌) p) ∧
            IsLoopObject p₂ ((arrowEndpoint C 1).app (op ⦋0⦌) p₁) :=
  Iff.rfl

/-- In degree `1` one delooping is required. -/
theorem isAbelianEilenbergMacLaneObject_one_iff :
    IsAbelianEilenbergMacLaneObject 1 p ↔ IsEilenbergMacLaneObject 1 p ∧
      ∃ p₂ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌,
        IsEilenbergMacLaneObject 2 p₂ ∧ IsLoopObject p₂ ((arrowEndpoint C 1).app (op ⦋0⦌) p) :=
  Iff.rfl

/-- In degrees `k ≥ 2` every Eilenberg-MacLane object is allowed. -/
theorem isAbelianEilenbergMacLaneObject_iff_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    IsAbelianEilenbergMacLaneObject k p ↔ IsEilenbergMacLaneObject k p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact and_iff_left trivial

end Abelian

variable (C) in
/-- **Cohomological dimension** `≤ n`, compare HTT Definition 7.2.2.18. Let `t` be a final object of
`C`. For every `k > n` and every sheaf `A` of abelian groups, any two maps `t ⟶ K(A, k)` are
homotopic; so the pointed set `H^k(C; A) = π₀ Map(t, K(A, k))` of HTT Definition 7.2.2.14 is
trivial. The bound `n` runs through `WithBot ℕ`, as in `HasHomotopyDimensionLE`, and `⊥` stands for
`-1`.

The quantifier over `A` is replaced by one over the abelian Eilenberg-MacLane objects of degree `k`,
because the objects `K(A, k)` of HTT Proposition 7.2.2.12 are not constructed. -/
def HasCohomologicalDimensionLE (t : C _⦋0⦌) (n : WithBot ℕ) : Prop :=
  ∀ (k : ℕ), n < k → ∀ p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌,
    IsAbelianEilenbergMacLaneObject k p → Subsingleton (HomotopyCategory.mk t ⟶
      HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) p))

section CohomologicalDimension

variable {t : C _⦋0⦌} {n : WithBot ℕ}

/-- Defining unfolding of `HasCohomologicalDimensionLE`. -/
theorem hasCohomologicalDimensionLE_iff : HasCohomologicalDimensionLE C t n ↔
    ∀ (k : ℕ), n < k → ∀ p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌,
      IsAbelianEilenbergMacLaneObject k p → Subsingleton (HomotopyCategory.mk t ⟶
        HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) p)) :=
  Iff.rfl

/-- The definition in terms of mapping spaces: `π₀ Map(t, K(A, k))` is a point for `k > n`. -/
theorem hasCohomologicalDimensionLE_iff_π₀ [C.Quasicategory] :
    HasCohomologicalDimensionLE C t n ↔
      ∀ (k : ℕ), n < k → ∀ p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌,
        IsAbelianEilenbergMacLaneObject k p → Nonempty (Unique
          (π₀ (cylinderMappingFiber t ((arrowEndpoint C 1).app (op ⦋0⦌) p)))) := by
  refine forall₂_congr fun k _ ↦ forall₂_congr fun p hp ↦ ?_
  let e := cylinderMappingFiberComponentsEquiv t ((arrowEndpoint C 1).app (op ⦋0⦌) p)
  refine e.subsingleton_congr.symm.trans ⟨fun h ↦ ?_, fun ⟨h⟩ ↦ inferInstance⟩
  exact unique_iff_subsingleton_and_nonempty _ |>.2
    ⟨h, (hp.isEilenbergMacLaneObject.nonempty_hom t).map e.symm⟩

theorem HasCohomologicalDimensionLE.mono {n' : WithBot ℕ} (h : HasCohomologicalDimensionLE C t n)
    (hn : n ≤ n') : HasCohomologicalDimensionLE C t n' :=
  fun k hk ↦ h k (hn.trans_lt hk)

/-- The condition does not depend on the final object. -/
theorem hasCohomologicalDimensionLE_iff_of_isFinal [C.Quasicategory] {t' : C _⦋0⦌}
    (ht : IsFinal C t) (ht' : IsFinal C t') :
    HasCohomologicalDimensionLE C t n ↔ HasCohomologicalDimensionLE C t' n := by
  obtain ⟨h⟩ := isTerminal_mk_of_isFinal ht
  obtain ⟨h'⟩ := isTerminal_mk_of_isFinal ht'
  exact forall₂_congr fun k _ ↦ forall₂_congr fun p _ ↦
    ((h.uniqueUpToIso h').homCongr (Iso.refl _)).subsingleton_congr

/-- For `n ≥ 1` only degrees `k ≥ 2` occur, and the condition is about all Eilenberg-MacLane
objects. -/
theorem hasCohomologicalDimensionLE_iff_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    HasCohomologicalDimensionLE C t n ↔
      ∀ (k : ℕ), n < k → ∀ p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌,
        IsEilenbergMacLaneObject k p → Subsingleton (HomotopyCategory.mk t ⟶
          HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) p)) := by
  refine forall_congr' fun k ↦ ⟨fun h hk p hp ↦ h (by exact_mod_cast hk) p ?_,
    fun h hk p hp ↦ h (by exact_mod_cast hk) p hp.1⟩
  exact (isAbelianEilenbergMacLaneObject_iff_of_two_le (by omega)).2 hp

/-- **HTT Corollary 7.2.2.30, first sentence**, for the exactness properties used in the proof. -/
theorem HasHomotopyDimensionLE.hasCohomologicalDimensionLE (hC : ConnectivityAmbient C)
    (ht : IsFinal C t) (hn : HasHomotopyDimensionLE C t n) :
    HasCohomologicalDimensionLE C t n := by
  intro k hk p hp
  obtain ⟨h⟩ := hn.nonempty_unique_of_isEilenbergMacLaneObject hC ht hk
    hp.isEilenbergMacLaneObject
  infer_instance

end CohomologicalDimension

section InfinityTopos

variable {X : SSet.{u + 1}} {t : X _⦋0⦌} {n : WithBot ℕ}

/-- **HTT Corollary 7.2.2.30, first sentence.** An `∞`-topos of homotopy dimension `≤ n` has
cohomological dimension `≤ n`. Here `n ≥ -1`. The converse in the source is not treated. -/
theorem IsInfinityTopos.hasCohomologicalDimensionLE (hX : IsInfinityTopos.{u, u + 1} X)
    (ht : IsFinal X t) (hn : HasHomotopyDimensionLE X t n) : HasCohomologicalDimensionLE X t n :=
  hn.hasCohomologicalDimensionLE hX.connectivityAmbient ht

/-- **Vanishing of cohomology above the homotopy dimension**, for one Eilenberg-MacLane object
`1 ⟶ E` of degree `k > n` in an `∞`-topos of homotopy dimension `≤ n`: up to homotopy `E` has
exactly one global section. This includes `H¹` with coefficients in a sheaf of nonabelian groups. -/
theorem IsInfinityTopos.nonempty_unique_of_isEilenbergMacLaneObject
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t) (hn : HasHomotopyDimensionLE X t n)
    {k : ℕ} (hk : n < k) {p : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌}
    (hp : IsEilenbergMacLaneObject k p) :
    Nonempty (Unique (HomotopyCategory.mk t ⟶
      HomotopyCategory.mk ((arrowEndpoint X 1).app (op ⦋0⦌) p))) :=
  hn.nonempty_unique_of_isEilenbergMacLaneObject hX.connectivityAmbient ht hk hp

end InfinityTopos

end

end HigherToposTheory

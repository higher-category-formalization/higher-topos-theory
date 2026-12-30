module

public import HigherToposTheory.Chapter7.HeytingDimension

/-!
# Finite Upper Alexandrov Chains and the HTT Proposition 7.2.4.7 Strict-Inequality Erratum

This module formalizes the proof-text erratum analysis and strict-inequality witness from
[Hub `#4216`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4216)
(work unit
[Hub `#4687`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4687))
for Jacob Lurie, *Higher Topos Theory* (April 9, 2017), **Proposition 7.2.4.7**
([PDF p. 761](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=761), printed pp. 743–744)
and the recursive definition of Heyting dimension immediately preceding **Remark 7.2.4.4**
([PDF pp. 760–761](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=760), printed pp. 742–743).

## Erratum Scope (Proof-Text Correction, Not Refutation)

In the forward transfinite induction of the printed proof of HTT Proposition 7.2.4.7
(printed p. 743 / PDF p. 761; same wording in arXiv:math/0608040v4, printed p. 585 / PDF p. 586),
the text takes an open subset $U \subseteq X$ with boundary $Y$ and states as the induction goal
that $Y$ has Heyting dimension $\le \alpha$ (non-strict inequality).

By the recursive definition of Heyting dimension immediately preceding Remark 7.2.4.4, showing
that $X$ has Heyting dimension $\le \alpha$ requires the **strict** inequality that the boundary
$Y$ of every compact open $U \subseteq X$ has Heyting dimension $< \alpha$, not merely
$\le \alpha$.

Proposition 7.2.4.7 itself remains true and is already proved using the strict inequality and
finite-supremum argument in `HigherToposTheory/Chapter7/HeytingDimension.lean`
(`hasHeytingDimLE_iff_krullDim_le`, `heytingDim_eq_krullDim`). This module records both sides of
Hub `#4216`:

1. **Exact characterization of the non-strict boundary condition**
   (`HasNonStrictBoundaryHeytingDimLE`): requiring every compact open boundary `frontier U` to
   have Heyting dimension `≤ α` is strictly weaker than `HasHeytingDimLE X α` — it is equivalent
   to `HasHeytingDimLE X ↑(Order.succ β)` when `α = ↑β`
   (`hasNonStrictBoundaryHeytingDimLE_coe_iff`), and to `HasHeytingDimLE X ↑0` when `α = ⊥`
   (`hasNonStrictBoundaryHeytingDimLE_bot_iff`).
2. **All-`n` strict-inequality witness (`AlexandrovChain.{u} m`)**: for every `m : ℕ`, the finite
   chain `{0, …, m}` equipped with the upper Alexandrov topology is a `T0Space`,
   `IrreducibleSpace`, `NoetherianSpace` Heyting space with
   `AlexandrovChain.{u} m ≃o IrreducibleCloseds (AlexandrovChain.{u} m)`, exact
   `krullDim = m`, and exact `heytingDim = m` (`AlexandrovChain.krullDim_eq`,
   `AlexandrovChain.heytingDim_eq`). At `m = 1` it is homeomorphic to `SierpinskiTwo.{u}`
   (`AlexandrovChain.homeoSierpinskiTwo`). For every `n : ℕ`, `AlexandrovChain.{u} (n + 1)` has
   Heyting and Krull dimension `n + 1` (not `≤ n`), yet every open subset has boundary of Heyting
   dimension `≤ n`, with equality attained at `U = {⊤}` whose boundary is homeomorphic to
   `AlexandrovChain.{u} n` (`AlexandrovChain.strictBoundaryWitness`,
   `AlexandrovChain.frontierTopHomeo`).
3. **Corrected strict boundary bound for arbitrary irreducible Noetherian spaces**: for every
   irreducible Noetherian space `X` (of arbitrary ordinal Krull dimension, successor or limit)
   and every open subset `U ⊆ X`, finite irreducible decomposition gives the strict inequalities
   `krullDim (frontier U) < krullDim X` (`krullDim_frontier_lt_krullDim_of_irreducible`),
   `heytingDim (frontier U) < heytingDim X` (`heytingDim_frontier_lt_heytingDim_of_irreducible`),
   and `∃ γ < ↑β, HasHeytingDimLE (frontier U) γ` whenever `krullDim X ≤ ↑β`
   (`exists_lt_hasHeytingDimLE_frontier_of_irreducible`).

## Attribution

- **Mathematical analysis, strict-bound fix, and Alexandrov `{0, …, n + 1}` witness**:
  adapted from the issue body of
  [Hub `#4216`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4216)
  (which has no comments) opened by `Yonoha` (Keima Akasaka), documenting the proof-text strict
  inequality correction for HTT Proposition 7.2.4.7, the finite-component strict bound for
  irreducible Noetherian spaces (including limit ordinals), and the upper Alexandrov chain
  `{0, …, n + 1}` control (reducing to the Sierpiński space at `n = 0`).
- **Base HTT §7.2.4 formalization**: imports directly from
  `HigherToposTheory.Chapter7.HeytingDimension` (tracked by
  [Hub `#2986`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2986)).
-/

public section

open TopologicalSpace Topology

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Finite upper Alexandrov chains `AlexandrovChain.{u} m` -/

/-- The finite chain `{0, …, m}` (`m + 1` points) in universe `u`, equipped with the upper
Alexandrov topology (open sets are upward-closed; closed sets are downward-closed). -/
structure AlexandrovChain (m : ℕ) : Type u where
  /-- Underlying index lifted to universe `u`. -/
  ofULift : ULift.{u} (Fin (m + 1))

namespace AlexandrovChain

/-- The underlying `Fin (m + 1)` index of a point in `AlexandrovChain.{u} m`. -/
@[expose]
def val {m : ℕ} (x : AlexandrovChain.{u} m) : Fin (m + 1) :=
  x.ofULift.down

/-- Construct a point of `AlexandrovChain.{u} m` from an index in `Fin (m + 1)`. -/
@[expose]
def ofFin {m : ℕ} (i : Fin (m + 1)) : AlexandrovChain.{u} m :=
  ⟨ULift.up i⟩

@[simp]
theorem val_ofFin {m : ℕ} (i : Fin (m + 1)) : (ofFin.{u} i).val = i :=
  rfl

@[simp]
theorem ofFin_val {m : ℕ} (x : AlexandrovChain.{u} m) : ofFin.{u} x.val = x := by
  cases x with
  | mk y => cases y; rfl

@[ext]
theorem ext {m : ℕ} {x y : AlexandrovChain.{u} m} (h : x.val = y.val) : x = y := by
  cases x with
  | mk a =>
    cases y with
    | mk b =>
      cases a; cases b
      exact congrArg (fun k ↦ AlexandrovChain.mk (ULift.up k)) h

theorem val_injective {m : ℕ} : Function.Injective (val.{u} (m := m)) :=
  fun _ _ h ↦ ext h

/-- Equivalence between `AlexandrovChain.{u} m` and `Fin (m + 1)`. -/
@[expose]
def equivFin (m : ℕ) : AlexandrovChain.{u} m ≃ Fin (m + 1) where
  toFun := val
  invFun := ofFin
  left_inv := ofFin_val
  right_inv := val_ofFin

instance (m : ℕ) : DecidableEq (AlexandrovChain.{u} m) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) ⟨ext, congrArg val⟩

instance (m : ℕ) : LinearOrder (AlexandrovChain.{u} m) :=
  LinearOrder.lift' val val_injective

@[simp]
theorem le_iff_val_le {m : ℕ} {x y : AlexandrovChain.{u} m} : x ≤ y ↔ x.val ≤ y.val :=
  Iff.rfl

@[simp]
theorem lt_iff_val_lt {m : ℕ} {x y : AlexandrovChain.{u} m} : x < y ↔ x.val < y.val :=
  Iff.rfl

instance (m : ℕ) : BoundedOrder (AlexandrovChain.{u} m) where
  bot := ofFin 0
  bot_le x := Fin.zero_le x.val
  top := ofFin (Fin.last m)
  le_top x := Fin.le_last x.val

@[simp]
theorem val_bot (m : ℕ) : (⊥ : AlexandrovChain.{u} m).val = 0 :=
  rfl

@[simp]
theorem val_top (m : ℕ) : (⊤ : AlexandrovChain.{u} m).val = Fin.last m :=
  rfl

instance (m : ℕ) : Fintype (AlexandrovChain.{u} m) :=
  Fintype.ofEquiv (Fin (m + 1)) (equivFin m).symm

instance (m : ℕ) : Nonempty (AlexandrovChain.{u} m) :=
  ⟨⊤⟩

/-- The upper Alexandrov topology on `AlexandrovChain.{u} m`: a subset is open iff it is
upward-closed. -/
instance (m : ℕ) : TopologicalSpace (AlexandrovChain.{u} m) where
  IsOpen S := ∀ ⦃i j : AlexandrovChain.{u} m⦄, i ∈ S → i ≤ j → j ∈ S
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter _ _ hS hT _ _ hi hij := ⟨hS hi.1 hij, hT hi.2 hij⟩
  isOpen_sUnion 𝒜 h𝒜 _ _ hi hij := by
    obtain ⟨S, hS𝒜, hiS⟩ := hi
    exact ⟨S, hS𝒜, h𝒜 S hS𝒜 hiS hij⟩

theorem isOpen_iff {m : ℕ} {S : Set (AlexandrovChain.{u} m)} :
    IsOpen S ↔ ∀ ⦃i j : AlexandrovChain.{u} m⦄, i ∈ S → i ≤ j → j ∈ S :=
  Iff.rfl

theorem isClosed_iff {m : ℕ} {S : Set (AlexandrovChain.{u} m)} :
    IsClosed S ↔ ∀ ⦃i j : AlexandrovChain.{u} m⦄, j ∈ S → i ≤ j → i ∈ S := by
  rw [← isOpen_compl_iff, isOpen_iff]
  constructor
  · intro h i j hj hij
    by_contra hi
    exact h hi hij hj
  · intro h i j hi hij hj
    exact hi (h hj hij)

instance (m : ℕ) : NoetherianSpace (AlexandrovChain.{u} m) :=
  noetherianSpace_iff_isCompact.2 fun s ↦ s.toFinite.isCompact

theorem isHeytingSpace (m : ℕ) : IsHeytingSpace (AlexandrovChain.{u} m) :=
  IsHeytingSpace.of_noetherianSpace (AlexandrovChain.{u} m)

instance (m : ℕ) : T0Space (AlexandrovChain.{u} m) where
  t0 x y h := by
    rw [inseparable_iff_forall_isOpen] at h
    have hUpOpen (z : AlexandrovChain.{u} m) : IsOpen ({ w : AlexandrovChain.{u} m | z ≤ w }) :=
      fun _ _ hz hij ↦ hz.trans hij
    have hxy : x ≤ y := (h { w | x ≤ w } (hUpOpen x)).mp (le_rfl : x ≤ x)
    have hyx : y ≤ x := (h { w | y ≤ w } (hUpOpen y)).mpr (le_rfl : y ≤ y)
    exact le_antisymm hxy hyx

theorem top_mem_of_isOpen_nonempty {m : ℕ} {U : Set (AlexandrovChain.{u} m)}
    (hUo : IsOpen U) (hUne : U.Nonempty) :
    (⊤ : AlexandrovChain.{u} m) ∈ U := by
  obtain ⟨x, hx⟩ := hUne
  exact hUo hx le_top

instance (m : ℕ) : IrreducibleSpace (AlexandrovChain.{u} m) where
  isPreirreducible_univ U V hUo hVo hU hV := by
    have hUne : U.Nonempty := by obtain ⟨x, _, hx⟩ := hU; exact ⟨x, hx⟩
    have hVne : V.Nonempty := by obtain ⟨x, _, hx⟩ := hV; exact ⟨x, hx⟩
    exact ⟨⊤, trivial, top_mem_of_isOpen_nonempty hUo hUne, top_mem_of_isOpen_nonempty hVo hVne⟩
  toNonempty := inferInstance

theorem isOpen_singleton_top (m : ℕ) :
    IsOpen ({(⊤ : AlexandrovChain.{u} m)} : Set (AlexandrovChain.{u} m)) := by
  intro i j hi hij
  rw [Set.mem_singleton_iff] at hi ⊢
  subst hi
  exact le_antisymm le_top hij

theorem closure_eq_univ_of_isOpen_nonempty {m : ℕ} {U : Set (AlexandrovChain.{u} m)}
    (hUo : IsOpen U) (hUne : U.Nonempty) :
    closure U = Set.univ := by
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro x _
  rw [mem_closure_iff]
  intro O hOo hxO
  exact ⟨⊤, top_mem_of_isOpen_nonempty hOo ⟨x, hxO⟩, top_mem_of_isOpen_nonempty hUo hUne⟩

theorem frontier_eq_compl_of_isOpen_nonempty {m : ℕ} {U : Set (AlexandrovChain.{u} m)}
    (hUo : IsOpen U) (hUne : U.Nonempty) :
    frontier U = Uᶜ := by
  rw [frontier, closure_eq_univ_of_isOpen_nonempty hUo hUne, hUo.interior_eq]
  ext x
  simp

/-- At `m = 1`, `AlexandrovChain.{u} 1` is homeomorphic to `SierpinskiTwo.{u}` (sending `⊥` to
`closedPt` and `⊤` to `openPt`). -/
@[expose]
def homeoSierpinskiTwo : AlexandrovChain.{u} 1 ≃ₜ SierpinskiTwo.{u} where
  toFun x := if x.val = 0 then SierpinskiTwo.closedPt else SierpinskiTwo.openPt
  invFun y := if y.down then (⊤ : AlexandrovChain.{u} 1) else (⊥ : AlexandrovChain.{u} 1)
  left_inv x := by
    apply ext
    rcases x with ⟨⟨⟨k, hk⟩⟩⟩
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
  right_inv y := by
    rcases y with ⟨_ | _⟩ <;> rfl
  continuous_toFun := by
    rw [continuous_def]
    rintro S (rfl | rfl | rfl)
    · exact isOpen_empty
    · intro i j hi hij
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hi ⊢
      split_ifs at hi with hi0
      · exact (SierpinskiTwo.openPt_ne_closedPt hi.symm).elim
      · have hj0 : j.val ≠ 0 := fun h ↦ hi0 (le_antisymm (h ▸ hij) (Fin.zero_le _))
        simp [hj0]
    · exact isOpen_univ
  continuous_invFun := by
    rw [continuous_def]
    intro S hS
    by_cases hBot : (⊥ : AlexandrovChain.{u} 1) ∈ S
    · right; right
      ext y
      rcases SierpinskiTwo.eq_openPt_or_closedPt y with rfl | rfl
      · exact iff_true_intro (hS hBot (bot_le : (⊥ : AlexandrovChain.{u} 1) ≤ ⊤))
      · exact iff_true_intro hBot
    · by_cases hTop : (⊤ : AlexandrovChain.{u} 1) ∈ S
      · right; left
        ext y
        rcases SierpinskiTwo.eq_openPt_or_closedPt y with rfl | rfl
        · exact ⟨fun _ ↦ rfl, fun _ ↦ hTop⟩
        · exact ⟨fun h ↦ (hBot h).elim, fun h ↦ (SierpinskiTwo.openPt_ne_closedPt h.symm).elim⟩
      · left
        ext y
        rcases SierpinskiTwo.eq_openPt_or_closedPt y with rfl | rfl
        · exact iff_false_intro hTop
        · exact iff_false_intro hBot

@[simp]
theorem homeoSierpinskiTwo_bot :
    homeoSierpinskiTwo.{u} (⊥ : AlexandrovChain.{u} 1) = SierpinskiTwo.closedPt :=
  rfl

@[simp]
theorem homeoSierpinskiTwo_top :
    homeoSierpinskiTwo.{u} (⊤ : AlexandrovChain.{u} 1) = SierpinskiTwo.openPt :=
  rfl

/-! ### Section 2: Irreducible closed subsets, Krull dimension, and Heyting dimension -/

/-- The principal downward-closed subset `{ x | x ≤ k }` of `AlexandrovChain.{u} m`. -/
@[expose]
def downSet {m : ℕ} (k : AlexandrovChain.{u} m) : Set (AlexandrovChain.{u} m) :=
  { x | x ≤ k }

theorem isClosed_downSet {m : ℕ} (k : AlexandrovChain.{u} m) : IsClosed (downSet k) := by
  rw [isClosed_iff]
  intro i j hj hij
  exact hij.trans hj

theorem isIrreducible_downSet {m : ℕ} (k : AlexandrovChain.{u} m) : IsIrreducible (downSet k) := by
  refine ⟨⟨k, (le_rfl : k ≤ k)⟩, fun U V hUo hVo ⟨i, hi, hiU⟩ ⟨j, hj, hjV⟩ ↦ ?_⟩
  exact ⟨k, (le_rfl : k ≤ k), hUo hiU hi, hVo hjV hj⟩

/-- The irreducible closed subset `downSet k = { x | x ≤ k }` of `AlexandrovChain.{u} m`. -/
@[expose]
def irrDown {m : ℕ} (k : AlexandrovChain.{u} m) : IrreducibleCloseds (AlexandrovChain.{u} m) :=
  ⟨downSet k, isIrreducible_downSet k, isClosed_downSet k⟩

@[simp]
theorem mem_irrDown_iff {m : ℕ} (k x : AlexandrovChain.{u} m) :
    x ∈ (irrDown k : Set (AlexandrovChain.{u} m)) ↔ x ≤ k :=
  Iff.rfl

theorem irrDown_le_iff {m : ℕ} {a b : AlexandrovChain.{u} m} :
    irrDown a ≤ irrDown b ↔ a ≤ b := by
  constructor
  · intro h
    exact h (le_rfl : a ≤ a)
  · intro hab x hx
    exact hx.trans hab

theorem irrDown_lt_iff {m : ℕ} {a b : AlexandrovChain.{u} m} :
    irrDown a < irrDown b ↔ a < b := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, irrDown_le_iff, irrDown_le_iff]

/-- Every irreducible closed subset of `AlexandrovChain.{u} m` is `irrDown k` for a unique `k`. -/
theorem exists_eq_irrDown {m : ℕ} (K : IrreducibleCloseds (AlexandrovChain.{u} m)) :
    ∃ k : AlexandrovChain.{u} m, K = irrDown k := by
  classical
  have hFin : ((K : Set (AlexandrovChain.{u} m)).toFinset).Nonempty := by
    obtain ⟨x, hx⟩ := K.isIrreducible.nonempty
    exact ⟨x, Set.mem_toFinset.mpr hx⟩
  let k : AlexandrovChain.{u} m := (K : Set (AlexandrovChain.{u} m)).toFinset.max' hFin
  have hkMem : k ∈ (K : Set (AlexandrovChain.{u} m)) :=
    Set.mem_toFinset.mp (Finset.max'_mem _ hFin)
  have hDown := isClosed_iff.mp K.isClosed
  refine ⟨k, IrreducibleCloseds.ext ?_⟩
  ext x
  constructor
  · intro hx
    exact Finset.le_max' _ x (Set.mem_toFinset.mpr hx)
  · intro hxk
    exact hDown hkMem hxk

/-- Exact order isomorphism `AlexandrovChain.{u} m ≃o IrreducibleCloseds (AlexandrovChain.{u} m)`. -/
@[expose]
def irreducibleClosedsOrderIso (m : ℕ) :
    AlexandrovChain.{u} m ≃o IrreducibleCloseds (AlexandrovChain.{u} m) := by
  refine OrderIso.ofRelIsoLT
    { toEquiv := Equiv.ofBijective (irrDown.{u} (m := m)) ⟨?_, ?_⟩
      map_rel_iff' := irrDown_lt_iff }
  · intro a b h
    exact le_antisymm (irrDown_le_iff.mp h.le) (irrDown_le_iff.mp h.symm.le)
  · intro K
    obtain ⟨k, rfl⟩ := exists_eq_irrDown K
    exact ⟨k, rfl⟩

/-- Exact Krull rank of every irreducible closed subset of `AlexandrovChain.{u} m`. -/
theorem krullRank_irrDown {m : ℕ} (k : AlexandrovChain.{u} m) :
    krullRank (irrDown k) = (k.val.1 : Ordinal.{u}) := by
  have hMain : ∀ (r : ℕ) (x : AlexandrovChain.{u} m), x.val.1 = r →
      krullRank (irrDown x) = (r : Ordinal.{u}) := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro x hxr
      apply le_antisymm
      · rw [krullRank_le_iff]
        intro K' hK'
        obtain ⟨y, rfl⟩ := exists_eq_irrDown K'
        have hyx : y.val.1 < r := by
          rw [← hxr]
          exact irrDown_lt_iff.mp hK'
        rw [ih y.val.1 hyx y rfl]
        exact Nat.cast_lt.mpr hyx
      · cases r with
        | zero => exact zero_le
        | succ r' =>
          have hxLt : r' + 1 < m + 1 := by rw [← hxr]; exact x.val.2
          have hr'Lt : r' < m + 1 := Nat.lt_trans (Nat.lt_succ_self r') hxLt
          let y : AlexandrovChain.{u} m := ofFin ⟨r', hr'Lt⟩
          have hyx : y < x := by
            change r' < x.val.1
            rw [hxr]
            exact Nat.lt_succ_self r'
          have hRankLt : krullRank (irrDown y) < krullRank (irrDown x) :=
            krullRank_lt_of_lt (irrDown_lt_iff.mpr hyx)
          rw [ih r' (Nat.lt_succ_self r') y rfl] at hRankLt
          have hSucc : Order.succ (r' : Ordinal.{u}) ≤ krullRank (irrDown x) :=
            Order.succ_le_iff.mpr hRankLt
          simpa only [Order.succ_eq_add_one, Nat.cast_succ] using hSucc
  exact hMain k.val.1 k rfl

/-- Exact Krull dimension of `AlexandrovChain.{u} m`: `krullDim (AlexandrovChain.{u} m) = m`. -/
theorem krullDim_eq (m : ℕ) :
    krullDim (AlexandrovChain.{u} m) = ((m : Ordinal.{u}) : WithBot Ordinal.{u}) := by
  apply le_antisymm
  · rw [krullDim_le_coe_iff]
    intro K
    obtain ⟨k, rfl⟩ := exists_eq_irrDown K
    rw [krullRank_irrDown]
    exact Nat.cast_le.mpr (Nat.le_of_lt_succ k.val.2)
  · have hTop : krullRank (irrDown (⊤ : AlexandrovChain.{u} m)) = (m : Ordinal.{u}) := by
      rw [krullRank_irrDown]
      rfl
    rw [← hTop]
    unfold krullDim
    split_ifs with hE
    · exact (hE.false (irrDown (⊤ : AlexandrovChain.{u} m))).elim
    · exact WithBot.coe_le_coe.mpr
        (Ordinal.le_iSup (krullRank (X := AlexandrovChain.{u} m)) (irrDown ⊤))

/-- Exact Heyting dimension of `AlexandrovChain.{u} m`:
`heytingDim (AlexandrovChain.{u} m) = m`. -/
theorem heytingDim_eq (m : ℕ) :
    heytingDim (AlexandrovChain.{u} m) =
      (((m : Ordinal.{u}) : WithBot Ordinal.{u}) : WithTop (WithBot Ordinal.{u})) := by
  rw [heytingDim_eq_krullDim, krullDim_eq]

theorem hasHeytingDimLE_iff (m : ℕ) (α : WithBot Ordinal.{u}) :
    HasHeytingDimLE (AlexandrovChain.{u} m) α ↔
      ((m : Ordinal.{u}) : WithBot Ordinal.{u}) ≤ α := by
  rw [hasHeytingDimLE_iff_krullDim_le, krullDim_eq]

theorem hasHeytingDimLE_self (m : ℕ) :
    HasHeytingDimLE (AlexandrovChain.{u} m) ((m : Ordinal.{u}) : WithBot Ordinal.{u}) :=
  (hasHeytingDimLE_iff m _).2 le_rfl

theorem not_hasHeytingDimLE_of_lt {n m : ℕ} (h : n < m) :
    ¬ HasHeytingDimLE (AlexandrovChain.{u} m) ((n : Ordinal.{u}) : WithBot Ordinal.{u}) := by
  rw [hasHeytingDimLE_iff]
  exact not_le.mpr (WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr h))

/-- Every principal lower set `downSet k` in `AlexandrovChain.{u} m` is homeomorphic to
`AlexandrovChain.{u} k.val.1`. -/
@[expose]
def downSetHomeo {m : ℕ} (k : AlexandrovChain.{u} m) :
    downSet k ≃ₜ AlexandrovChain.{u} k.val.1 where
  toFun x := ofFin ⟨x.1.val.1, Nat.lt_succ_of_le x.2⟩
  invFun y := ⟨ofFin ⟨y.val.1, Nat.lt_of_lt_of_le y.val.2 (Nat.succ_le_succ (Nat.le_of_lt_succ k.val.2))⟩,
    Nat.le_of_lt_succ y.val.2⟩
  left_inv x := Subtype.ext (ext (Fin.ext rfl))
  right_inv y := ext (Fin.ext rfl)
  continuous_toFun := by
    rw [continuous_def]
    intro S hS
    rw [isOpen_induced_iff]
    refine ⟨{ z : AlexandrovChain.{u} m | ∃ hzk : z ≤ k, ofFin ⟨z.val.1, Nat.lt_succ_of_le hzk⟩ ∈ S } ∪
        { z : AlexandrovChain.{u} m | k < z }, ?_, ?_⟩
    · intro i j hi hij
      rcases hi with ⟨hik, hiS⟩ | hki
      · by_cases hjk : j ≤ k
        · exact Or.inl ⟨hjk, hS hiS hij⟩
        · exact Or.inr (lt_of_not_ge hjk)
      · exact Or.inr (lt_of_lt_of_le hki hij)
    · ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨_, hxS⟩ | hkx)
        · exact hxS
        · exact (not_lt.mpr x.2 hkx).elim
      · intro hxS
        exact Or.inl ⟨x.2, hxS⟩
  continuous_invFun := by
    rw [continuous_def]
    intro S hS
    rw [isOpen_induced_iff] at hS
    obtain ⟨U, hUo, rfl⟩ := hS
    intro i j hi hij
    exact hUo hi hij

/-- In `AlexandrovChain.{u} (n + 1)`, the boundary of the open singleton `{⊤}` is `{ x | x ≤ n }`,
homeomorphic to `AlexandrovChain.{u} n`. -/
@[expose]
def frontierTopHomeo (n : ℕ) :
    frontier ({(⊤ : AlexandrovChain.{u} (n + 1))} : Set (AlexandrovChain.{u} (n + 1))) ≃ₜ
      AlexandrovChain.{u} n := by
  let k : AlexandrovChain.{u} (n + 1) :=
    ofFin ⟨n, Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_succ_self (n + 1))⟩
  have hFrEq : frontier ({(⊤ : AlexandrovChain.{u} (n + 1))} : Set (AlexandrovChain.{u} (n + 1))) =
      downSet k := by
    rw [frontier_eq_compl_of_isOpen_nonempty (isOpen_singleton_top (n + 1)) (Set.singleton_nonempty _)]
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, downSet, Set.mem_ofPred_eq, le_iff_val_le]
    constructor
    · intro hNe
      have hValNe : x.val.1 ≠ n + 1 := fun h ↦ hNe (ext (Fin.ext h))
      exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ x.val.2) hValNe)
    · intro hLe hEq
      have hTopVal : x.val.1 = n + 1 := congrArg (fun z : AlexandrovChain.{u} (n + 1) ↦ z.val.1) hEq
      have hLe' : x.val.1 ≤ n := hLe
      rw [hTopVal] at hLe'
      exact Nat.not_succ_le_self n hLe'
  exact (Homeomorph.setCongr hFrEq).trans (downSetHomeo k)

/-- The boundary of `{⊤}` in `AlexandrovChain.{u} (n + 1)` has exact Heyting dimension `n`. -/
theorem heytingDim_frontier_top (n : ℕ) :
    heytingDim (frontier ({(⊤ : AlexandrovChain.{u} (n + 1))} : Set (AlexandrovChain.{u} (n + 1)))) =
      (((n : Ordinal.{u}) : WithBot Ordinal.{u}) : WithTop (WithBot Ordinal.{u})) := by
  have hHomeo := frontierTopHomeo.{u} n
  have hEq : heytingDim (frontier ({(⊤ : AlexandrovChain.{u} (n + 1))} : Set (AlexandrovChain.{u} (n + 1)))) =
      heytingDim (AlexandrovChain.{u} n) := by
    apply le_antisymm
    · rw [heytingDim_eq, heytingDim_le_iff]
      exact (hasHeytingDimLE_self n).of_homeomorph hHomeo.symm
    · rw [heytingDim_eq]
      by_contra hNot
      have hLt := lt_of_not_ge hNot
      cases hD : heytingDim (frontier ({(⊤ : AlexandrovChain.{u} (n + 1))} : Set (AlexandrovChain.{u} (n + 1)))) with
      | top => rw [hD] at hLt; exact (not_top_lt hLt).elim
      | coe α =>
        rw [hD] at hLt
        have hDimFr : HasHeytingDimLE
            (frontier ({(⊤ : AlexandrovChain.{u} (n + 1))} : Set (AlexandrovChain.{u} (n + 1)))) α :=
          (heytingDim_le_iff _ α).1 (by rw [hD])
        have hDimN : HasHeytingDimLE (AlexandrovChain.{u} n) α := hDimFr.of_homeomorph hHomeo
        have hLe : ((n : Ordinal.{u}) : WithBot Ordinal.{u}) ≤ α := (hasHeytingDimLE_iff n α).1 hDimN
        exact (not_lt.mpr (WithTop.coe_le_coe.mpr hLe)) hLt
  exact hEq.trans (heytingDim_eq n)

/-- Every open subset of `AlexandrovChain.{u} (n + 1)` has boundary of Heyting dimension `≤ n`. -/
theorem hasHeytingDimLE_frontier_of_isOpen (n : ℕ) {U : Set (AlexandrovChain.{u} (n + 1))}
    (hUo : IsOpen U) :
    HasHeytingDimLE (frontier U) ((n : Ordinal.{u}) : WithBot Ordinal.{u}) := by
  rcases Set.eq_empty_or_nonempty U with rfl | hUne
  · rw [frontier_empty]
    exact hasHeytingDimLE_of_isEmpty _ _
  · have hTopMem : (⊤ : AlexandrovChain.{u} (n + 1)) ∈ U := top_mem_of_isOpen_nonempty hUo hUne
    have hFrSub : frontier U ⊆ frontier ({(⊤ : AlexandrovChain.{u} (n + 1))} : Set (AlexandrovChain.{u} (n + 1))) := by
      rw [frontier_eq_compl_of_isOpen_nonempty hUo hUne,
        frontier_eq_compl_of_isOpen_nonempty (isOpen_singleton_top (n + 1)) (Set.singleton_nonempty _)]
      intro x hxNotU hxTop
      rw [Set.mem_singleton_iff] at hxTop
      exact hxNotU (hxTop ▸ hTopMem)
    let F := frontier ({(⊤ : AlexandrovChain.{u} (n + 1))} : Set (AlexandrovChain.{u} (n + 1)))
    have : IsHeytingSpace F := IsHeytingSpace.of_noetherianSpace F
    have hDimF : HasHeytingDimLE F ((n : Ordinal.{u}) : WithBot Ordinal.{u}) :=
      (hasHeytingDimLE_self n).of_homeomorph (frontierTopHomeo.{u} n).symm
    let K : Set F := (↑) ⁻¹' frontier U
    have hKClosed : IsClosed K := isClosed_frontier.preimage continuous_subtype_val
    have hKCocomp : IsCocompactClosed K := ⟨hKClosed.isOpen_compl, NoetherianSpace.isCompact _⟩
    have hDimK : HasHeytingDimLE K ((n : Ordinal.{u}) : WithBot Ordinal.{u}) :=
      hDimF.of_cocompactClosed hKCocomp
    let eK : K ≃ₜ frontier U :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hFrSub y.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by
          simp only [continuous_induced_rng, Function.comp_def]
          exact continuous_subtype_val.comp continuous_subtype_val
        continuous_invFun := by
          simp only [continuous_induced_rng, Function.comp_def]
          exact continuous_subtype_val }
    exact hDimK.of_homeomorph eK

end AlexandrovChain

/-! ### Section 3: Non-strict boundary condition and the `#4216` strict-inequality witness -/

/-- The weaker, non-strict boundary-dimension condition printed in the forward induction of HTT
Proposition 7.2.4.7 (printed p. 743 / PDF p. 761): every compact open subset `U ⊆ X` has
boundary `frontier U` of Heyting dimension `≤ α` (rather than `< α`). -/
@[expose]
def HasNonStrictBoundaryHeytingDimLE (X : Type u) [TopologicalSpace X]
    (α : WithBot Ordinal.{u}) : Prop :=
  ∀ U : Set X, IsOpen U → IsCompact U → HasHeytingDimLE (frontier U) α

/-- At `α = ⊥`, the non-strict boundary condition (`frontier U` empty for every compact open `U`)
is equivalent to Heyting dimension `≤ 0` (not `≤ ⊥`). -/
theorem hasNonStrictBoundaryHeytingDimLE_bot_iff (X : Type u) [TopologicalSpace X] :
    HasNonStrictBoundaryHeytingDimLE X ⊥ ↔
      HasHeytingDimLE X ((0 : Ordinal.{u}) : WithBot Ordinal.{u}) := by
  rw [HasNonStrictBoundaryHeytingDimLE, hasHeytingDimLE_coe_iff]
  constructor
  · intro h U hUo hUc
    exact ⟨⊥, WithBot.bot_lt_coe 0, h U hUo hUc⟩
  · intro h U hUo hUc
    obtain ⟨γ, hγ, hDim⟩ := h U hUo hUc
    have hγBot : γ = ⊥ := by
      cases γ with
      | bot => rfl
      | coe δ => exact (not_lt.mpr zero_le (WithBot.coe_lt_coe.mp hγ)).elim
    exact hγBot ▸ hDim

/-- At `α = ↑β` (`β : Ordinal.{u}`), the non-strict boundary condition (`frontier U` has Heyting
dimension `≤ ↑β` for every compact open `U`) is equivalent to `HasHeytingDimLE X ↑(Order.succ β)`,
strictly weaker than `HasHeytingDimLE X ↑β`. -/
theorem hasNonStrictBoundaryHeytingDimLE_coe_iff (X : Type u) [TopologicalSpace X]
    (β : Ordinal.{u}) :
    HasNonStrictBoundaryHeytingDimLE X (β : WithBot Ordinal.{u}) ↔
      HasHeytingDimLE X ((Order.succ β : Ordinal.{u}) : WithBot Ordinal.{u}) := by
  rw [HasNonStrictBoundaryHeytingDimLE, hasHeytingDimLE_coe_iff]
  constructor
  · intro h U hUo hUc
    exact ⟨(β : WithBot Ordinal.{u}), WithBot.coe_lt_coe.mpr (Order.lt_succ β), h U hUo hUc⟩
  · intro h U hUo hUc
    obtain ⟨γ, hγ, hDim⟩ := h U hUo hUc
    have hLe : γ ≤ (β : WithBot Ordinal.{u}) := by
      cases γ with
      | bot => exact bot_le
      | coe δ =>
        exact WithBot.coe_le_coe.mpr (Order.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hγ))
    exact hDim.mono hLe

/-- `HasHeytingDimLE X α` always implies the weaker non-strict boundary condition. -/
theorem hasNonStrictBoundaryHeytingDimLE_of_hasHeytingDimLE {X : Type u} [TopologicalSpace X]
    {α : WithBot Ordinal.{u}} (h : HasHeytingDimLE X α) :
    HasNonStrictBoundaryHeytingDimLE X α := by
  cases α with
  | bot =>
    exact (hasNonStrictBoundaryHeytingDimLE_bot_iff X).2 (h.mono bot_le)
  | coe β =>
    exact (hasNonStrictBoundaryHeytingDimLE_coe_iff X β).2
      (h.mono (WithBot.coe_le_coe.mpr (Order.le_succ β)))

namespace AlexandrovChain

/-- **HTT Proposition 7.2.4.7 strict-inequality witness (Hub `#4216`).** For every `n : ℕ`, the
upper Alexandrov topology on `{0, …, n + 1}` (`AlexandrovChain.{u} (n + 1)`) is a Noetherian
Heyting space that:
1. satisfies `HasNonStrictBoundaryHeytingDimLE _ n` (every open subset has boundary of Heyting
   dimension `≤ n`), with equality attained on `{⊤}` (`heytingDim (frontier {⊤}) = n`);
2. fails `HasHeytingDimLE _ n`, having exact Krull dimension and Heyting dimension `n + 1`. -/
theorem strictBoundaryWitness (n : ℕ) :
    IsHeytingSpace (AlexandrovChain.{u} (n + 1)) ∧
      HasNonStrictBoundaryHeytingDimLE (AlexandrovChain.{u} (n + 1))
        ((n : Ordinal.{u}) : WithBot Ordinal.{u}) ∧
      (∀ U : Set (AlexandrovChain.{u} (n + 1)), IsOpen U →
        HasHeytingDimLE (frontier U) ((n : Ordinal.{u}) : WithBot Ordinal.{u})) ∧
      heytingDim (frontier ({(⊤ : AlexandrovChain.{u} (n + 1))} : Set (AlexandrovChain.{u} (n + 1)))) =
        (((n : Ordinal.{u}) : WithBot Ordinal.{u}) : WithTop (WithBot Ordinal.{u})) ∧
      ¬ HasHeytingDimLE (AlexandrovChain.{u} (n + 1)) ((n : Ordinal.{u}) : WithBot Ordinal.{u}) ∧
      krullDim (AlexandrovChain.{u} (n + 1)) = (((n + 1 : ℕ) : Ordinal.{u}) : WithBot Ordinal.{u}) ∧
      heytingDim (AlexandrovChain.{u} (n + 1)) =
        ((((n + 1 : ℕ) : Ordinal.{u}) : WithBot Ordinal.{u}) : WithTop (WithBot Ordinal.{u})) :=
  ⟨isHeytingSpace (n + 1),
   fun _ hUo _ ↦ hasHeytingDimLE_frontier_of_isOpen n hUo,
   fun _ hUo ↦ hasHeytingDimLE_frontier_of_isOpen n hUo,
   heytingDim_frontier_top n,
   not_hasHeytingDimLE_of_lt (Nat.lt_succ_self n),
   krullDim_eq (n + 1),
   heytingDim_eq (n + 1)⟩

/-- For every `n : ℕ`, there exists an irreducible `T0` Noetherian Heyting space satisfying the
non-strict boundary condition `≤ n` while failing `HasHeytingDimLE _ n`. -/
theorem nonStrictBoundary_not_implies_hasHeytingDimLE (n : ℕ) :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      NoetherianSpace X ∧ IsHeytingSpace X ∧ T0Space X ∧ IrreducibleSpace X ∧
        HasNonStrictBoundaryHeytingDimLE X ((n : Ordinal.{u}) : WithBot Ordinal.{u}) ∧
        ¬ HasHeytingDimLE X ((n : Ordinal.{u}) : WithBot Ordinal.{u}) :=
  ⟨AlexandrovChain.{u} (n + 1), inferInstance, inferInstance, isHeytingSpace (n + 1),
    inferInstance, inferInstance,
    (strictBoundaryWitness n).2.1, (strictBoundaryWitness n).2.2.2.2.1⟩

/-- Bottom-case (`α = ⊥`) strictness witness: the one-point space `AlexandrovChain.{u} 0`
satisfies `HasNonStrictBoundaryHeytingDimLE _ ⊥` yet fails `HasHeytingDimLE _ ⊥`. -/
theorem strictBoundaryWitness_bot :
    HasNonStrictBoundaryHeytingDimLE (AlexandrovChain.{u} 0) ⊥ ∧
      ¬ HasHeytingDimLE (AlexandrovChain.{u} 0) ⊥ :=
  ⟨(hasNonStrictBoundaryHeytingDimLE_bot_iff _).2 (hasHeytingDimLE_self 0),
   fun h ↦ ((hasHeytingDimLE_bot_iff _).1 h).false (⊤ : AlexandrovChain.{u} 0)⟩

end AlexandrovChain

/-! ### Section 4: Corrected strict boundary bound for arbitrary irreducible Noetherian spaces -/

private theorem finset_sup_lt_coe_withBot {ι : Type*} (s : Finset ι)
    (f : ι → WithBot Ordinal.{u}) {β : Ordinal.{u}}
    (hf : ∀ i ∈ s, f i < (β : WithBot Ordinal.{u})) :
    s.sup f < (β : WithBot Ordinal.{u}) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact WithBot.bot_lt_coe β
  | @insert a t _ ih =>
    rw [Finset.sup_insert]
    exact max_lt (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For an irreducible Noetherian space `X`, `krullDim X` equals the `krullRank` of `Set.univ`
as the top irreducible closed subset. -/
theorem krullDim_eq_krullRank_top_of_irreducible (X : Type u) [TopologicalSpace X]
    [NoetherianSpace X] [IrreducibleSpace X] :
    krullDim X =
      (krullRank (⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩ :
        IrreducibleCloseds X) : WithBot Ordinal.{u}) := by
  let topK : IrreducibleCloseds X := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  apply le_antisymm
  · rw [krullDim_le_coe_iff]
    intro K
    have hLe : K ≤ topK := fun _ _ ↦ trivial
    rcases hLe.eq_or_lt with rfl | hLt
    · exact le_rfl
    · exact (krullRank_lt_of_lt hLt).le
  · unfold krullDim
    split_ifs with hE
    · exact (hE.false topK).elim
    · exact WithBot.coe_le_coe.mpr (Ordinal.le_iSup (krullRank (X := X)) topK)

/-- **Strict proper-closed Krull-dimension drop (Hub `#4216`).** In any irreducible Noetherian
space `X` (of arbitrary ordinal Krull dimension, successor or limit), every proper closed subset
`Y ⊂ X` satisfies `krullDim Y < krullDim X`. -/
theorem krullDim_lt_krullDim_of_isClosed_ne_univ {X : Type u} [TopologicalSpace X]
    [NoetherianSpace X] [IrreducibleSpace X] {Y : Set X}
    (hY : IsClosed Y) (hYProper : Y ≠ Set.univ) :
    krullDim Y < krullDim X := by
  let topK : IrreducibleCloseds X := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have hXDim : krullDim X = (krullRank topK : WithBot Ordinal.{u}) :=
    krullDim_eq_krullRank_top_of_irreducible X
  obtain ⟨T, hTFin, hTClosed, hTIrr, hTCover⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (α := Y) isClosed_univ
  have : Fintype T := hTFin.fintype
  have : IsHeytingSpace Y := IsHeytingSpace.of_noetherianSpace Y
  -- Each irreducible component `W ∈ T` of `Y` embeds as a proper irreducible closed subset of `X`.
  let pushW (W : T) : IrreducibleCloseds X :=
    ⟨((↑) : Y → X) '' W.1,
     (hTIrr W.1 W.2).image _ continuous_subtype_val.continuousOn,
     hY.isClosedEmbedding_subtypeVal.isClosedMap _ (hTClosed W.1 W.2)⟩
  have hPushLt (W : T) : pushW W < topK := by
    refine lt_of_le_of_ne (fun _ _ ↦ trivial) fun hEq ↦ hYProper ?_
    apply Set.eq_univ_of_forall
    intro x
    have hxMem : x ∈ (pushW W : Set X) := by rw [hEq]; trivial
    obtain ⟨y, _, rfl⟩ := hxMem
    exact y.2
  have hRankLt (W : T) : (krullRank (pushW W) : WithBot Ordinal.{u}) <
      (krullRank topK : WithBot Ordinal.{u}) :=
    WithBot.coe_lt_coe.mpr (krullRank_lt_of_lt (hPushLt W))
  have hDimW (W : T) : HasHeytingDimLE W.1 (krullRank (pushW W) : WithBot Ordinal.{u}) := by
    have hPushHeyt : HasHeytingDimLE (pushW W : Set X) (krullRank (pushW W) : WithBot Ordinal.{u}) :=
      (hasHeytingDimLE_iff_krullDim_le _ _).2 (by rw [krullDim_irreducibleClosed (pushW W)])
    let eW : (pushW W : Set X) ≃ₜ W.1 :=
      { toFun := fun x ↦
          ⟨⟨x.1, by obtain ⟨y, _, hyx⟩ := x.2; exact hyx ▸ y.2⟩,
           by
            obtain ⟨y, hyW, hyx⟩ := x.2
            exact (Subtype.ext hyx : y = ⟨x.1, hyx ▸ y.2⟩) ▸ hyW⟩
        invFun := fun w ↦ ⟨w.1.1, ⟨w.1, w.2, rfl⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by
          simp only [continuous_induced_rng, Function.comp_def]
          exact continuous_subtype_val
        continuous_invFun := by
          simp only [continuous_induced_rng, Function.comp_def]
          exact continuous_subtype_val.comp continuous_subtype_val }
    exact hPushHeyt.of_homeomorph eW
  let γ : WithBot Ordinal.{u} :=
    Finset.univ.sup fun W : T ↦ (krullRank (pushW W) : WithBot Ordinal.{u})
  have hγLt : γ < krullDim X := by
    rw [hXDim]
    exact finset_sup_lt_coe_withBot Finset.univ _ fun W _ ↦ hRankLt W
  have hYHeyt : HasHeytingDimLE Y γ :=
    HasHeytingDimLE.of_finite_iUnion_cocompactClosed (ι := T) (K := fun W ↦ W.1)
      (fun W ↦ ⟨(hTClosed W.1 W.2).isOpen_compl, NoetherianSpace.isCompact _⟩)
      (by rw [Set.iUnion_coe_set, ← Set.sUnion_eq_biUnion, ← hTCover])
      (fun W ↦ (hDimW W).mono
        (Finset.le_sup (f := fun W : T ↦ (krullRank (pushW W) : WithBot Ordinal.{u}))
          (Finset.mem_univ W)))
  exact lt_of_le_of_lt ((hasHeytingDimLE_iff_krullDim_le Y γ).1 hYHeyt) hγLt

/-- **Corrected strict boundary Krull-dimension bound for HTT Proposition 7.2.4.7 (Hub `#4216`).**
For any irreducible Noetherian space `X` and any open subset `U ⊆ X`,
`krullDim (frontier U) < krullDim X`. -/
theorem krullDim_frontier_lt_krullDim_of_irreducible {X : Type u} [TopologicalSpace X]
    [NoetherianSpace X] [IrreducibleSpace X] {U : Set X} (hUo : IsOpen U) :
    krullDim (frontier U) < krullDim X := by
  have hProper : frontier U ≠ Set.univ := by
    rcases Set.eq_empty_or_nonempty U with rfl | ⟨u, hu⟩
    · rw [frontier_empty]
      intro hEq
      obtain ⟨x⟩ := ‹IrreducibleSpace X›.toNonempty
      exact Set.notMem_empty x (hEq.symm ▸ Set.mem_univ x)
    · intro hEq
      have huFr : u ∈ frontier U := hEq.symm ▸ Set.mem_univ u
      have huNotU := huFr.2
      rw [hUo.interior_eq] at huNotU
      exact huNotU hu
  exact krullDim_lt_krullDim_of_isClosed_ne_univ isClosed_frontier hProper

/-- **Corrected strict boundary Heyting-dimension bound for HTT Proposition 7.2.4.7 (Hub `#4216`).**
For any irreducible Noetherian space `X` and any open subset `U ⊆ X`,
`heytingDim (frontier U) < heytingDim X`. -/
theorem heytingDim_frontier_lt_heytingDim_of_irreducible {X : Type u} [TopologicalSpace X]
    [NoetherianSpace X] [IrreducibleSpace X] {U : Set X} (hUo : IsOpen U) :
    heytingDim (frontier U) < heytingDim X := by
  rw [heytingDim_eq_krullDim, heytingDim_eq_krullDim]
  exact WithTop.coe_lt_coe.mpr (krullDim_frontier_lt_krullDim_of_irreducible hUo)

/-- **Corrected forward-induction strict boundary obligation for HTT Proposition 7.2.4.7
(Hub `#4216`).** For any irreducible Noetherian space `X` with `krullDim X ≤ ↑β` (`β` any ordinal,
successor or limit) and any open subset `U ⊆ X`, there exists a strict bound `γ < ↑β` with
`HasHeytingDimLE (frontier U) γ`. -/
theorem exists_lt_hasHeytingDimLE_frontier_of_irreducible {X : Type u} [TopologicalSpace X]
    [NoetherianSpace X] [IrreducibleSpace X] {β : Ordinal.{u}}
    (hX : krullDim X ≤ (β : WithBot Ordinal.{u})) {U : Set X} (hUo : IsOpen U) :
    ∃ γ : WithBot Ordinal.{u}, γ < (β : WithBot Ordinal.{u}) ∧
      HasHeytingDimLE (frontier U) γ :=
  ⟨krullDim (frontier U),
   lt_of_lt_of_le (krullDim_frontier_lt_krullDim_of_irreducible hUo) hX,
   (hasHeytingDimLE_iff_krullDim_le (frontier U) (krullDim (frontier U))).2 le_rfl⟩

end

end HigherToposTheory

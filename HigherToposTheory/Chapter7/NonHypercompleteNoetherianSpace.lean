module

public import HigherToposTheory.Chapter7.EnoughPointsSheaves
public import HigherToposTheory.Chapter7.HeytingDimension
public import HigherToposTheory.Chapter7.LocallyHomotopyDimension
public import Mathlib.Topology.Order.UpperLowerSetTopology

import HigherToposTheory.Chapter7.ChainSheaves
import HigherToposTheory.Chapter7.LocalHomotopyDimensionHypercomplete

/-!
# A noetherian space whose sheaves of spaces are not hypercomplete

Let `X` be the space with two points `aₙ, bₙ` of each level `n ≥ 0`, whose nonempty open subsets are

* `Pₙ`, the set of all points of levels `≥ n`,
* `Aₙ = {aₙ} ∪ Pₙ₊₁` and `Bₙ = {bₙ} ∪ Pₙ₊₁`.

In other words, the open subsets are the lower sets for the partial order in which every point is
smaller than all points of smaller levels. We call `X` the infinite pseudosphere, because the closed
subspace of the points of levels `< n` is a finite space with the weak homotopy type of the sphere
of dimension `n - 1`. This remark is not used and not proved here.

The example is known. It is Example A.13 of K. Aoki, *Tensor triangular geometry of filtered objects
and sheaves* ([arXiv:2001.00319](https://arxiv.org/abs/2001.00319)), where the proof compares the
compactness of final objects. Aoki refers to Example A.10 of D. Dugger, S. Hollander and D. C.
Isaksen, *Hypercovers and simplicial presheaves*
([arXiv:math/0205027](https://arxiv.org/abs/math/0205027); the number is that of the arXiv version,
Aoki cites it as A9), which has a site of the same shape and a
presheaf of simplicial abelian groups built from hemispheres and spheres. According to its authors,
it is a slight modification of an example suggested by C. Simpson.

The space `X` is noetherian, so it is coherent, and every point has a smallest neighbourhood. We
show that `Shv(X)` is not hypercomplete, so it does not have enough points. The space of
[HTT Counterexample 6.5.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=702) is another
coherent space with this property, but it is not noetherian.

* `PseudoSphere.krullDim_eq_omega0`: the Krull dimension of `X` is `ω`.
* `hypercompletion_sheavesOfSpace_pseudoSphere_ne_top`: `Shv(X)` is not hypercomplete.
* `not_hasEnoughPoints_sheavesOfSpace_pseudoSphere`: `Shv(X)` does not have enough points.
* `not_isLocallyOfHomotopyDimensionLE_sheavesOfSpace_pseudoSphere`: `Shv(X)` is not locally of
  homotopy dimension `≤ n` for any `n`. For a noetherian space of finite Krull dimension it is, by
  [HTT Remark 7.2.4.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=766), since the Heyting
  dimension is the Krull dimension by
  [HTT Proposition 7.2.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=761), and then it is
  hypercomplete. So one cannot omit the condition that the dimension is finite.
* `exists_sheaf_pseudoSphere_isFinal_nhds`: there is a sheaf of spaces on `X` whose values on the
  smallest neighbourhoods of all points are contractible, but whose space of global sections is not.
  So a sheaf of spaces on a space with smallest neighbourhoods is not always the right Kan extension
  of its restriction to them: for this sheaf the values of the right Kan extension are limits of
  contractible spaces, so they are contractible. This last step is not formalized.

## Proof

Let `N(X)` be the nerve of the partially ordered set `X`, and let `A` be a nonzero abelian group. A
simplex `x₀ ≤ ⋯ ≤ xₖ` has a vertex in the open subset `U` if and only if `x₀ ∈ U`. The simplices
without this property form the nerve of `X ∖ U`. We consider the sheaf of simplicial abelian groups
`G(U) = A[N(X)] / A[N(X ∖ U)]`.

* The nerve of `X` is contractible, and the nerve of `X ∖ Aₙ` is a cone with the vertex `bₙ`. So
  `G(Aₙ)` is contractible. We use the following maps of partially ordered sets, which are the
  identity on `X ∖ Aₙ`. The map `f` sends the other points of level `k` to `bₖ₊₁`, and the map `g`
  sends all of them to `bₙ`. Then `f ≤ id` and `f ≤ g`, and `g` has values in `X ∖ Aₙ`.
* The sum of the coefficients is a surjection from `G(X) = A[N(X)]` to `A`, so `G(X)` is not
  contractible.

The only nonzero homotopy group of `G(Pₙ)` is `A` in degree `n`, because `X ∖ Pₙ` is the
pseudosphere of dimension `n - 1`. This remark is not used and not proved here.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace Topology
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Ordinal

universe u

namespace HigherToposTheory

/-! ### The space -/

/-- The infinite pseudosphere: it has two points of each level `n`. -/
@[ext] structure PseudoSphere : Type where
  /-- The level of a point. -/
  level : ℕ
  /-- The two points of a level are distinguished by a truth value. -/
  side : Bool

namespace PseudoSphere

/-- Every point is smaller than all points of smaller levels. -/
instance : PartialOrder PseudoSphere where
  le x y := x = y ∨ y.level < x.level
  le_refl _ := .inl rfl
  le_trans := by
    rintro x y z (rfl | h) (rfl | h')
    exacts [.inl rfl, .inr h', .inr h, .inr (h'.trans h)]
  le_antisymm := by
    rintro x y (rfl | h) (h' | h')
    exacts [rfl, rfl, h'.symm, (lt_asymm h h').elim]

theorem le_iff_eq_or_level_lt {x y : PseudoSphere} : x ≤ y ↔ x = y ∨ y.level < x.level := Iff.rfl

theorem level_le_of_le {x y : PseudoSphere} (h : x ≤ y) : y.level ≤ x.level := by
  rcases h with rfl | h
  exacts [le_rfl, h.le]

/-- A point which is not smaller than or equal to `x` has at most the level of `x`. -/
theorem level_le_of_not_le {x y : PseudoSphere} (h : ¬ y ≤ x) : y.level ≤ x.level :=
  not_lt.1 fun h' ↦ h (.inr h')

/-- The open subsets are the lower sets. -/
instance : TopologicalSpace PseudoSphere := Topology.lowerSet _

instance : Topology.IsLowerSet PseudoSphere := ⟨rfl⟩

instance : Nonempty PseudoSphere := ⟨⟨0, true⟩⟩

theorem isOpen_iff_isLowerSet {U : Set PseudoSphere} : IsOpen U ↔ IsLowerSet U := Iff.rfl

/-- **The open subsets.** A nonempty open subset is the smallest neighbourhood of a point, or it
consists of all points of levels `≥ n`. -/
theorem isOpen_iff {U : Set PseudoSphere} :
    IsOpen U ↔ U = ∅ ∨ (∃ x, U = Set.Iic x) ∨ ∃ n, U = {x | n ≤ x.level} := by
  constructor
  · intro hU
    rcases U.eq_empty_or_nonempty with rfl | hne
    · exact .inl rfl
    obtain ⟨x, hx, hmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ U) level hne
    have hmin (y) (hy : y ∈ U) : x.level ≤ y.level := (le_total _ _).elim id (hmin hy)
    refine .inr ?_
    by_cases h : ∃ y ∈ U, ¬ y ≤ x
    · obtain ⟨y, hy, hyx⟩ := h
      have hl : y.level = x.level := (level_le_of_not_le hyx).antisymm (hmin y hy)
      refine .inr ⟨x.level, Set.Subset.antisymm hmin fun z hz ↦ ?_⟩
      rcases (show x.level ≤ z.level from hz).lt_or_eq with hz | hz
      · exact hU (.inr hz) hx
      have hs : y.side ≠ x.side := fun h ↦ hyx (.inl (PseudoSphere.ext hl h))
      by_cases hzx : z.side = x.side
      · exact PseudoSphere.ext hz.symm hzx ▸ hx
      · have : z.side = y.side := by
          revert hs hzx
          cases z.side <;> cases y.side <;> cases x.side <;> decide
        exact PseudoSphere.ext (hz.symm.trans hl.symm) this ▸ hy
    · push Not at h
      exact .inl ⟨x, Set.Subset.antisymm h fun y hy ↦ hU hy hx⟩
  · rintro (rfl | ⟨x, rfl⟩ | ⟨n, rfl⟩)
    · exact isOpen_empty
    · exact IsLowerSet.Iic x
    · exact fun x y h hx ↦ le_trans hx (level_le_of_le h)

/-- Every point has a smallest open neighbourhood. -/
theorem isLeast_nhds (x : PseudoSphere) :
    IsLeast {U : Opens PseudoSphere | x ∈ U} ⟨Set.Iic x, IsLowerSet.Iic x⟩ :=
  ⟨le_refl x, fun U hU _ hy ↦ U.2 hy hU⟩

private theorem finite_level_le (n : ℕ) : {x : PseudoSphere | x.level ≤ n}.Finite :=
  (((Set.finite_Iic n).prod (Set.toFinite (Set.univ : Set Bool))).image
    fun p ↦ (⟨p.1, p.2⟩ : PseudoSphere)).subset fun x hx ↦ ⟨(x.level, x.side), ⟨hx, trivial⟩, rfl⟩

/-- The infinite pseudosphere is a noetherian space. All but finitely many points belong to any
given neighbourhood of a point. -/
instance : NoetherianSpace PseudoSphere := by
  refine ((noetherianSpace_tfae _).out 1 3).2 fun s ↦ ?_
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact isCompact_empty
  rw [← Set.inter_union_sdiff s (Set.Iic x)]
  refine IsCompact.union (fun f _ hf ↦ ⟨x, ⟨hx, le_refl x⟩, ClusterPt.of_le_nhds ?_⟩)
    (Set.Finite.isCompact ((finite_level_le x.level).subset
      fun y (hy : y ∈ s \ Set.Iic x) ↦ level_le_of_not_le hy.2))
  rw [Topology.IsLowerSet.nhds_eq_principal_Iic]
  exact hf.trans (Filter.principal_mono.2 Set.inter_subset_right)

/-! ### The Krull dimension -/

/-- The closure of a point is an irreducible closed subset. -/
private def pointClosure (x : PseudoSphere) : IrreducibleCloseds PseudoSphere :=
  ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩

private theorem mem_pointClosure {x y : PseudoSphere} : y ∈ pointClosure x ↔ x ≤ y := by
  change y ∈ closure {x} ↔ _
  rw [Topology.IsLowerSet.closure_singleton, Set.mem_Ici]

private theorem le_krullRank_pointClosure (n : ℕ) :
    (n : Ordinal) ≤ krullRank (pointClosure ⟨n, true⟩) := by
  induction n with
  | zero => exact zero_le
  | succ n ih =>
    have h : pointClosure ⟨n, true⟩ < pointClosure ⟨n + 1, true⟩ := by
      refine lt_of_le_of_ne (fun y hy ↦ mem_pointClosure.2 (le_trans (.inr n.lt_succ_self)
        (mem_pointClosure.1 hy))) fun h ↦ ?_
      have : (⟨n + 1, true⟩ : PseudoSphere) ∈ pointClosure ⟨n, true⟩ :=
        h ▸ mem_pointClosure.2 le_rfl
      exact absurd (level_le_of_le (mem_pointClosure.1 this)) (by simp)
    rw [Nat.cast_succ, ← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt (ih.trans_lt (krullRank_lt_of_lt h))

private theorem mem_of_le {K : IrreducibleCloseds PseudoSphere} {x y : PseudoSphere} (hx : x ∈ K)
    (h : x ≤ y) : y ∈ K := by
  by_contra hy
  exact (isOpen_iff_isLowerSet.1 K.isClosed.isOpen_compl) h hy hx

/-- An irreducible closed subset of the points of levels `< n` has at most the rank `n`. It does not
contain both points of its largest level. -/
private theorem krullRank_le {n : ℕ} {K : IrreducibleCloseds PseudoSphere}
    (hK : ∀ x ∈ K, x.level < n) : krullRank K ≤ n := by
  induction n generalizing K with
  | zero =>
    obtain ⟨x, hx⟩ := K.isIrreducible.nonempty
    exact absurd (hK x hx) (Nat.not_lt_zero _)
  | succ n ih =>
    refine (krullRank_le_iff _ _).2 fun K' hK' ↦ (ih fun x hx ↦ ?_).trans_lt (by
      exact_mod_cast n.lt_succ_self)
    by_contra! hn
    refine hK'.not_ge fun y hy ↦ ?_
    by_cases hyx : x ≤ y
    · exact mem_of_le hx hyx
    obtain ⟨z, hz, hzx, hzy⟩ := K.isIrreducible.isPreirreducible (Set.Iic x) (Set.Iic y)
      (IsLowerSet.Iic x) (IsLowerSet.Iic y) ⟨x, hK'.le hx, le_refl x⟩
      ⟨y, hy, le_refl y⟩
    have h₁ : z.level < n + 1 := hK z hz
    rcases hzx with rfl | hzx
    · exact (hyx hzy).elim
    · omega

/-- The Krull dimension of the infinite pseudosphere is the first infinite ordinal. -/
theorem krullDim_eq_omega0 : krullDim PseudoSphere = (ω : Ordinal) := by
  refine le_antisymm ((krullDim_le_coe_iff _ _).2 fun K ↦ (krullRank_le_iff _ _).2 fun K' hK' ↦ ?_)
    ?_
  · -- A proper closed subset is finite.
    obtain ⟨z, hz⟩ : ∃ z, z ∉ K' := by
      by_contra! h
      exact hK'.not_ge fun y _ ↦ h y
    refine (krullRank_le (n := z.level + 1) fun x hx ↦ ?_).trans_lt (Ordinal.natCast_lt_omega0 _)
    by_contra! h
    exact hz (mem_of_le hx (.inr h))
  · rcases h : krullDim PseudoSphere with _ | β
    · exact ((krullDim_le_bot_iff PseudoSphere).1 h.le).elim ⟨0, true⟩
    · refine WithBot.coe_le_coe.2 (Ordinal.omega0_le.2 fun n ↦ ?_)
      exact (le_krullRank_pointClosure n).trans ((krullDim_le_coe_iff _ β).1 h.le _)

/-! ### Simplices of the nerve -/

open SequenceChains

/-- The simplices `x₀ ≤ ⋯ ≤ xₙ` of the nerve with a vertex in the open subset `U`. -/
private def nerveOver (U : (CompactOpen (ULift.{u} PseudoSphere))ᵒᵖ) (n : SimplexCategoryᵒᵖ) :
    Set (Chain PseudoSphere n) :=
  {σ | Monotone σ} ∩ {σ | ∃ j, ULift.up (σ j) ∈ U.unop.1}

private theorem up_mem_of_le {U : Opens (ULift.{u} PseudoSphere)} {x y : PseudoSphere} (h : x ≤ y)
    (hy : ULift.up y ∈ U) : ULift.up x ∈ U :=
  isOpen_iff_isLowerSet.1 (U.2.preimage continuous_uliftUp) h hy

private theorem monotone_map {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) {σ : Chain PseudoSphere m}
    (hσ : Monotone σ) : Monotone (Chain.map θ σ) := hσ.comp θ.unop.toOrderHom.monotone

instance : NoetherianSpace (ULift.{u} PseudoSphere) :=
  Homeomorph.ulift.isInducing.noetherianSpace

private theorem isChainSheaf_nerveOver : IsChainSheaf nerveOver.{u} where
  isChainFamily := .of_inter (J := (CompactOpen (ULift.{u} PseudoSphere))ᵒᵖ)
    (s := fun _ _ ↦ {σ | Monotone σ}) (t := fun U _ ↦ {σ | ∃ j, ULift.up (σ j) ∈ U.unop.1})
    (fun _ _ _ θ _ ↦ monotone_map θ) (fun _ _ _ θ _ ⟨_, hj⟩ ↦ ⟨_, hj⟩) (fun _ _ ↦ subset_rfl)
    fun f _ _ ⟨j, hj⟩ ↦ ⟨j, leOfHom f.unop hj⟩
  empty _ := Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h⟩ ↦ h
  union _ _ _ := by
    ext σ
    exact ⟨fun ⟨h, j, hj⟩ ↦ hj.imp (fun h' ↦ ⟨h, j, h'⟩) fun h' ↦ ⟨h, j, h'⟩,
      fun h ↦ h.elim (fun ⟨h, j, hj⟩ ↦ ⟨h, j, .inl hj⟩) fun ⟨h, j, hj⟩ ↦ ⟨h, j, .inr hj⟩⟩
  inter _ _ _ := by
    ext σ
    exact ⟨fun ⟨h, j, hj⟩ ↦ ⟨⟨h, j, hj.1⟩, h, j, hj.2⟩, fun ⟨⟨h, j, hj⟩, _, j', hj'⟩ ↦
      ⟨h, min j j', up_mem_of_le (h (min_le_left _ _)) hj,
        up_mem_of_le (h (min_le_right _ _)) hj'⟩⟩

/-- Two maps `f ≤ g` of partially ordered sets which preserve the complement of `V` give homotopic
maps on chains. -/
private theorem isChainHomotopy_nerveOver {U V : (CompactOpen (ULift.{u} PseudoSphere))ᵒᵖ}
    (hVU : V.unop ≤ U.unop) {f g : PseudoSphere → PseudoSphere} (hf : Monotone f) (hg : Monotone g)
    (hfg : ∀ x, f x ≤ g x) (hfV : ∀ x, ULift.up (f x) ∈ V.unop.1 → ULift.up x ∈ V.unop.1)
    (hgV : ∀ x, ULift.up (g x) ∈ V.unop.1 → ULift.up x ∈ V.unop.1) :
    IsChainHomotopy (nerveOver U) (nerveOver V) f g := by
  rintro m n θ b hb σ ⟨hσ, -⟩ ⟨-, j, hj⟩
  refine ⟨⟨monotone_map θ hσ, j, hVU ?_⟩, fun i i' hi ↦ ?_, _, hj⟩
  · change ULift.up (vertexPrism f g b σ (θ.unop.toOrderHom j)) ∈ _ at hj
    unfold vertexPrism at hj
    split_ifs at hj
    exacts [hgV _ hj, hfV _ hj]
  · have := hb hi
    unfold vertexPrism
    split_ifs
    · exact hg (hσ hi)
    · omega
    · exact (hfg _).trans (hg (hσ hi))
    · exact hf (hσ hi)

open Classical in
/-- **Contraction.** The simplices of the nerve can be contracted over the smallest neighbourhood of
a point `x`: let `y` be the other point of the same level. The points `z ≤ x` are first moved to the
next level on the side of `y`, and then to `y`. -/
private theorem isChainContraction_nerveOver {U V : (CompactOpen (ULift.{u} PseudoSphere))ᵒᵖ}
    (hVU : V.unop ≤ U.unop) (x : PseudoSphere) (hV : ∀ y, ULift.up y ∈ V.unop.1 ↔ y ≤ x) :
    IsChainContraction (nerveOver U) (nerveOver V) := by
  let f (z : PseudoSphere) : PseudoSphere := if z ≤ x then ⟨z.level + 1, !x.side⟩ else z
  let g (z : PseudoSphere) : PseudoSphere := if z ≤ x then ⟨x.level, !x.side⟩ else z
  have hf : Monotone f := fun z z' h ↦ by
    dsimp only [f]
    split_ifs with h₁ h₂ h₂
    · rcases h with rfl | h
      exacts [le_rfl, .inr (Nat.succ_lt_succ h)]
    · exact .inr (Nat.lt_succ_of_le ((level_le_of_not_le h₂).trans (level_le_of_le h₁)))
    · exact (h₁ (h.trans h₂)).elim
    · exact h
  have hg : Monotone g := fun z z' h ↦ by
    dsimp only [g]
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · rcases (level_le_of_not_le h₂).lt_or_eq with h₃ | h₃
      · exact .inr h₃
      · refine .inl (PseudoSphere.ext h₃.symm (Bool.eq_not.2 fun h₄ ↦ ?_).symm)
        exact h₂ (.inl (PseudoSphere.ext h₃ h₄))
    · exact (h₁ (h.trans h₂)).elim
    · exact h
  have hfV (z) (h : ULift.up (f z) ∈ V.unop.1) : ULift.up z ∈ V.unop.1 := by
    by_cases hz : z ≤ x
    · exact (hV z).2 hz
    · rwa [show f z = z from ite_eq_right hz] at h
  have hgV (z) : ULift.up (g z) ∉ V.unop.1 := by
    rw [hV]
    dsimp only [g]
    split_ifs with hz
    · rintro (h | h)
      · exact Bool.not_ne_self _ (congrArg side h)
      · exact lt_irrefl _ h
    · exact hz
  refine ⟨f, g, isChainHomotopy_nerveOver hVU hf monotone_id (fun z ↦ ?_) hfV fun _ ↦ id,
    isChainHomotopy_nerveOver hVU hf hg (fun z ↦ ?_) hfV fun z h ↦ (hgV z h).elim,
    fun n σ _ ⟨_, j, hj⟩ ↦ hgV _ hj⟩
  · dsimp only [f]
    split_ifs
    exacts [.inr (Nat.lt_succ_self _), le_rfl]
  · dsimp only [f, g]
    split_ifs with hz
    exacts [.inr (Nat.lt_succ_of_le (level_le_of_le (y := x) hz)), le_rfl]

/-- The smallest neighbourhood of a point. -/
private def smallestNhd (x : PseudoSphere) : CompactOpen (ULift.{u} PseudoSphere) :=
  ⟨⟨ULift.down ⁻¹' Set.Iic x,
    (isOpen_iff_isLowerSet.2 (IsLowerSet.Iic x)).preimage continuous_uliftDown⟩,
      NoetherianSpace.isCompact _⟩

private theorem mem_nerveOver_top {n : SimplexCategoryᵒᵖ} {σ : Chain PseudoSphere n}
    (hσ : Monotone σ) : σ ∈ nerveOver.{u} (op ⟨⊤, isCompact_univ⟩) n := ⟨hσ, 0, trivial⟩

end PseudoSphere

open PseudoSphere SequenceChains
open scoped Simplicial

/-- **A noetherian space whose sheaves of spaces are not hypercomplete.** The infinite pseudosphere
`X` has two points of each level `n ≥ 0`, and its open subsets are the lower sets for the partial
order in which every point is smaller than all points of smaller levels. The space `X` is
noetherian, but the `∞`-topos `Shv(X)` is not hypercomplete. -/
theorem hypercompletion_sheavesOfSpace_pseudoSphere_ne_top :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} (ULift.{u} PseudoSphere)) spaces.{u} :
      SSet.{u + 1}) ≠ ⊤ :=
  isChainSheaf_nerveOver.hypercompletion_ne_top (fun U x hx ↦
    have h : smallestNhd x.down ≤ U := fun _ hy ↦ up_mem_of_le hy hx
    ⟨smallestNhd x.down, h, le_refl x.down,
      isChainContraction_nerveOver h x.down fun _ ↦ Iff.rfl⟩)
    ⟨0, true⟩ (fun _ ↦ mem_nerveOver_top monotone_const)
    fun θ _ hσ ↦ mem_nerveOver_top (monotone_map θ hσ.1)

/-- For the noetherian space `X` of `hypercompletion_sheavesOfSpace_pseudoSphere_ne_top`, the
`∞`-topos `Shv(X)` does not have enough points. -/
theorem not_hasEnoughPoints_sheavesOfSpace_pseudoSphere :
    ¬ HasEnoughPoints (sheavesOfSpace (ULift.{u + 1} (ULift.{u} PseudoSphere)) spaces.{u} :
      SSet.{u + 1}) := fun h ↦
  hypercompletion_sheavesOfSpace_pseudoSphere_ne_top (hasEnoughPoints_sheavesOfSpace_iff.1 h)

/-- For the noetherian space `X` of `hypercompletion_sheavesOfSpace_pseudoSphere_ne_top`, the
`∞`-topos `Shv(X)` is not locally of homotopy dimension `≤ n` for any `n`. So
[HTT Remark 7.2.4.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=766) does not hold for
noetherian spaces of infinite Krull dimension, which is their Heyting dimension by HTT Proposition
7.2.4.7. -/
theorem not_isLocallyOfHomotopyDimensionLE_sheavesOfSpace_pseudoSphere (n : WithBot ℕ) :
    ¬ IsLocallyOfHomotopyDimensionLE.{u} (sheavesOfSpace
      (ULift.{u + 1} (ULift.{u} PseudoSphere)) spaces.{u} : SSet.{u + 1}) n := fun h ↦
  hypercompletion_sheavesOfSpace_pseudoSphere_ne_top.{u}
    (h.hypercompletion_eq_top (isInfinityTopos_sheavesOfSpace _))

/-- **Sheaves are not determined by their values on smallest neighbourhoods.** There is a sheaf of
spaces on the infinite pseudosphere whose value on the smallest neighbourhood of every point is
contractible, but whose space of global sections is not contractible. -/
theorem exists_sheaf_pseudoSphere_isFinal_nhds :
    ∃ F : (sheavesOfSpace (ULift.{u + 1} (ULift.{u} PseudoSphere)) spaces.{u} :
        SSet.{u + 1}) _⦋0⦌,
      (∀ (x : ULift.{u + 1} (ULift.{u} PseudoSphere)) (U : Opens _),
        x ∈ U → (∀ V : Opens _, x ∈ V → U ≤ V) → IsFinal spaces.{u} (sheafValue F U)) ∧
      ¬ IsFinal spaces.{u} (sheafValue F ⊤) := by
  obtain ⟨F, hF⟩ := isChainSheaf_nerveOver.exists_sheaf (ULift.{u} ℤ)
  refine ⟨F, fun x U hx hU ↦ ?_, fun h ↦ ?_⟩
  · let V : CompactOpen (ULift.{u + 1} (ULift.{u} PseudoSphere)) :=
      (compactOpenLiftIso _).symm (smallestNhd x.down.down)
    have hV : U = V.1 := le_antisymm (hU _ (le_refl x.down.down)) fun y hy ↦
      isOpen_iff_isLowerSet.1 (U.2.preimage (continuous_uliftUp.comp continuous_uliftUp)) hy hx
    rw [hV, hF, OrderIso.apply_symm_apply]
    exact isChainSheaf_nerveOver.isFinal_of_isChainContraction _ _
      (isChainContraction_nerveOver le_rfl x.down.down fun _ ↦ Iff.rfl)
  · have h' := hF ⟨⊤, isCompact_univ⟩
    rw [h'] at h
    exact not_isFinal_chainDiagram ⟨0, true⟩ (fun _ ↦ mem_nerveOver_top monotone_const)
      (fun θ _ hσ ↦ mem_nerveOver_top (monotone_map θ hσ.1)) h

end HigherToposTheory

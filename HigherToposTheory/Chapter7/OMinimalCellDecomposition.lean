module

public import HigherToposTheory.Chapter7.OMinimalCells

/-!
# O-Minimal Cell Decomposition Theorem (HTT Example 7.2.4.21 prerequisite)

Proves the simultaneous Cell Decomposition Theorem `(I_n)` and `(II_n)` (van den Dries,
*Tame Topology and O-minimal Structures*, Ch. 3, Theorem 2.11) for any o-minimal dense linear
order without endpoints `M` satisfying `HasUniformFrontierBound L M` (in particular, every model
of an o-minimal theory `T` by `hasUniformFrontierBound_of_isOMinimalTheory`):

- **`cell_decomposition_I` `(I_n)`:** Every finite family of parametrically definable subsets of
  `Fin n → M` admits a compatible cell decomposition `𝒟 : CellDecomp L M n`.
- **`cell_decomposition_II` `(II_n)`:** Every parametrically definable function `f : A → M` on a
  definable set `A ⊆ Fin n → M` admits a cell decomposition `𝒟 : CellDecomp L M n` compatible with
  `A` such that `f` is continuous on every cell `c ∈ 𝒟.cells` contained in `A`.

The proof of `(II_{m+1})` works in a pure dense linear order without endpoints (requiring no
group or field structure on `M`).
-/

@[expose] public section

open Set Topology Filter FirstOrder Language
open HigherToposTheory.UnaryOMinimalTransfer HigherToposTheory.FormulaLoci
open scoped FirstOrder

namespace HigherToposTheory.OMinimal

universe u v w

section Statements

variable (L : Language.{u, v}) [L.IsOrdered] (M : Type w)
  [L.Structure M] [LinearOrder M] [TopologicalSpace M]

/-- Cell Decomposition `(I_n)`: every finite family of definable subsets of `Fin n → M` admits a
compatible cell decomposition. -/
def CD_I (n : ℕ) : Prop :=
  ∀ 𝒜 : Finset (Set (Fin n → M)),
    (∀ A ∈ 𝒜, (Set.univ : Set M).Definable L A) →
    ∃ 𝒟 : CellDecomp L M n, ∀ A ∈ 𝒜, 𝒟.CompatibleWith A

/-- Cell Decomposition `(II_n)`: every definable function on a definable subset of `Fin n → M`
becomes continuous on every cell of a compatible cell decomposition. -/
def CD_II (n : ℕ) : Prop :=
  ∀ (A : Set (Fin n → M)) (f : (Fin n → M) → M),
    (Set.univ : Set M).Definable L A → DefinableFn L A f →
    ∃ 𝒟 : CellDecomp L M n, 𝒟.CompatibleWith A ∧
      ∀ c ∈ 𝒟.cells, c.carrier ⊆ A → ContinuousOn f c.carrier

end Statements

section Helpers

variable {L : Language.{u, v}} [L.IsOrdered]
variable {M : Type w} [L.Structure M] [LinearOrder M] [L.OrderedStructure M]
  [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]
  [TopologicalSpace M] [OrderTopology M]

omit [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [Nonempty M] in
/-- On any open interval `(Piece.interval lo hi).carrier` (bounded or unbounded) disjoint from
`frontier s` of a `Presented` set `s`, membership in `s` is constant. -/
private theorem presented_const_on_interval_of_disjoint_frontier
    {s : Set M} (hs : Presented s) {lo hi : Option M}
    (hdisj : Disjoint (Piece.interval lo hi).carrier (frontier s))
    {x y : M} (hx : x ∈ (Piece.interval lo hi).carrier) (hy : y ∈ (Piece.interval lo hi).carrier) :
    x ∈ s ↔ y ∈ s := by
  have hu_ex : ∃ u : M, u < min x y ∧ ∀ a, lo = some a → a ≤ u := by
    cases lo with
    | none =>
      obtain ⟨u, hu⟩ := exists_lt (min x y)
      exact ⟨u, hu, fun _ h ↦ by cases h⟩
    | some a =>
      have hax : a < x := by cases hi <;> [exact hx; exact hx.1]
      have hay : a < y := by cases hi <;> [exact hy; exact hy.1]
      exact ⟨a, lt_min hax hay, fun a' ha' ↦ by cases ha'; exact le_rfl⟩
  have hv_ex : ∃ v : M, max x y < v ∧ ∀ b, hi = some b → v ≤ b := by
    cases hi with
    | none =>
      obtain ⟨v, hv⟩ := exists_gt (max x y)
      exact ⟨v, hv, fun _ h ↦ by cases h⟩
    | some b =>
      have hxb : x < b := by cases lo <;> [exact hx; exact hx.2]
      have hyb : y < b := by cases lo <;> [exact hy; exact hy.2]
      exact ⟨b, max_lt hxb hyb, fun b' hb' ↦ by cases hb'; exact le_rfl⟩
  obtain ⟨u, hu, hulo⟩ := hu_ex
  obtain ⟨v, hv, hvhi⟩ := hv_ex
  have hsub : Ioo u v ⊆ (Piece.interval lo hi).carrier := by
    intro t ht
    cases lo with
    | none =>
      cases hi with
      | none => trivial
      | some b => exact lt_of_lt_of_le ht.2 (hvhi b rfl)
    | some a =>
      cases hi with
      | none => exact lt_of_le_of_lt (hulo a rfl) ht.1
      | some b => exact ⟨lt_of_le_of_lt (hulo a rfl) ht.1, lt_of_lt_of_le ht.2 (hvhi b rfl)⟩
  exact presented_const_on_Ioo_of_disjoint_frontier hs (hdisj.mono_left hsub)
    ⟨lt_of_lt_of_le hu (min_le_left _ _), lt_of_le_of_lt (le_max_left _ _) hv⟩
    ⟨lt_of_lt_of_le hu (min_le_right _ _), lt_of_le_of_lt (le_max_right _ _) hv⟩

omit [OrderTopology M] in
/-- **Common Refinement Lemma:** Given `CD_I L M n`, any finite family of definable sets and any
finite family of cell decompositions (each making a function continuous on subcells of a definable
set) admit a single common cell decomposition compatible with all sets and making all functions
continuous on subcells of their respective domains. -/
private theorem cd_common_refinement {n : ℕ} (hI : CD_I L M n)
    (𝒜 : Finset (Set (Fin n → M))) (h𝒜 : ∀ A ∈ 𝒜, (Set.univ : Set M).Definable L A)
    {ι : Type*} (s : Finset ι)
    (dom : ι → Set (Fin n → M)) (fn : ι → (Fin n → M) → M)
    (hdom : ∀ i ∈ s, (Set.univ : Set M).Definable L (dom i))
    (hde : ∀ i ∈ s, ∃ 𝒟 : CellDecomp L M n, 𝒟.CompatibleWith (dom i) ∧
      ∀ c ∈ 𝒟.cells, c.carrier ⊆ dom i → ContinuousOn (fn i) c.carrier) :
    ∃ 𝒟 : CellDecomp L M n,
      (∀ A ∈ 𝒜, 𝒟.CompatibleWith A) ∧
      (∀ i ∈ s, 𝒟.CompatibleWith (dom i)) ∧
      (∀ i ∈ s, ∀ c ∈ 𝒟.cells, c.carrier ⊆ dom i → ContinuousOn (fn i) c.carrier) := by
  classical
  have hde' : ∀ i : s, ∃ 𝒟 : CellDecomp L M n, 𝒟.CompatibleWith (dom i.1) ∧
      ∀ c ∈ 𝒟.cells, c.carrier ⊆ dom i.1 → ContinuousOn (fn i.1) c.carrier :=
    fun i ↦ hde i.1 i.2
  choose 𝒟i h𝒟i_comp h𝒟i_cont using hde'
  let ℬ : Finset (Set (Fin n → M)) :=
    𝒜 ∪ (s.image dom) ∪ (s.attach.biUnion fun i ↦ (𝒟i i).cells.image RawCell.carrier)
  have hℬ : ∀ B ∈ ℬ, (Set.univ : Set M).Definable L B := by
    intro B hB
    simp only [ℬ, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_attach,
      true_and] at hB
    rcases hB with (hB | ⟨i, hi, rfl⟩) | ⟨i, c, hc, rfl⟩
    · exact h𝒜 B hB
    · exact hdom i hi
    · exact (RawCell.definable ((𝒟i i).valid c hc))
  obtain ⟨𝒟, h𝒟⟩ := hI ℬ hℬ
  refine ⟨𝒟, ?_, ?_, ?_⟩
  · intro A hA
    exact h𝒟 A (Finset.mem_union_left _ (Finset.mem_union_left _ hA))
  · intro i hi
    exact h𝒟 (dom i) (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))
  · intro i hi c hc hcSub
    obtain ⟨x, hx⟩ := (RawCell.nonempty (𝒟.valid c hc))
    obtain ⟨d, hd, hxd⟩ := (𝒟i ⟨i, hi⟩).cover x
    have hc_in_d : c.carrier ⊆ d.carrier := by
      have hcomp := h𝒟 d.carrier (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, Finset.mem_image_of_mem _ hd⟩)) c hc
      rcases hcomp with hsub | hdisj
      · exact hsub
      · exact (Set.disjoint_left.mp hdisj hx hxd).elim
    have hd_sub : d.carrier ⊆ dom i := by
      rcases h𝒟i_comp ⟨i, hi⟩ d hd with hsub | hdisj
      · exact hsub
      · exact (Set.disjoint_left.mp hdisj hxd (hcSub hx)).elim
    exact (h𝒟i_cont ⟨i, hi⟩ d hd hd_sub).mono hc_in_d

omit [L.OrderedStructure M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] in
/-- Base case `n = 0`: both `(I_0)` and `(II_0)` hold trivially. -/
private theorem cd_zero : CD_I L M 0 ∧ CD_II L M 0 := by
  let 𝒟0 : CellDecomp L M 0 :=
    { cells := {RawCell.zero}
      valid := fun c hc ↦ by rw [Finset.mem_singleton.mp hc]; trivial
      disjoint := fun c₁ h₁ c₂ h₂ hne ↦ by
        rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂] at hne
        exact (hne rfl).elim
      cover := fun _ ↦ ⟨RawCell.zero, Finset.mem_singleton_self _, trivial⟩ }
  constructor
  · intro 𝒜 _
    refine ⟨𝒟0, fun A _ c hc ↦ ?_⟩
    rw [Finset.mem_singleton.mp hc]
    by_cases h0 : (Fin.elim0 : Fin 0 → M) ∈ A
    · left; intro x _; rwa [Subsingleton.elim x Fin.elim0]
    · right; exact Set.disjoint_left.mpr fun x _ hxA ↦ h0 (Subsingleton.elim Fin.elim0 x ▸ hxA)
  · intro A f _ _
    refine ⟨𝒟0, fun c hc ↦ ?_, fun c hc _ ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hc]
      by_cases h0 : (Fin.elim0 : Fin 0 → M) ∈ A
      · left; intro x _; rwa [Subsingleton.elim x Fin.elim0]
      · right; exact Set.disjoint_left.mpr fun x _ hxA ↦ h0 (Subsingleton.elim Fin.elim0 x ▸ hxA)
    · exact continuous_of_discreteTopology.continuousOn

omit [L.IsOrdered] [LinearOrder M] [L.OrderedStructure M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [Nonempty M] [TopologicalSpace M] [OrderTopology M] in
/-- Helper: given a definable function `f` on `A ⊆ M^{m+1}`, restricting to a fixed `x : Fin m → M`
gives a 1D definable function `y ↦ f (Fin.snoc x y)` on `{ y | Fin.snoc x y ∈ A }`. -/
private theorem definableOn_fiber {m : ℕ} {A : Set (Fin (m + 1) → M)} {f : (Fin (m + 1) → M) → M}
    (hf : DefinableFn L A f) (x : Fin m → M) :
    DefinableOn L { y : M | Fin.snoc x y ∈ A } (fun y ↦ f (Fin.snoc x y)) := by
  have h0 := definable_snoc_graph hf
  show (Set.univ : Set M).Definable L
    { v : Fin 2 → M | Fin.snoc x (v 0) ∈ A ∧ f (Fin.snoc x (v 0)) = v 1 }
  rw [Set.definable_iff_exists_formula_sum] at h0 ⊢
  obtain ⟨φ, hφ⟩ := h0
  -- Substitute `x` into the first `m` coordinates of `φ` as constants in `Set.univ : Set M`!
  let rel : (Set.univ : Set M) ⊕ (Fin (m + 1) ⊕ Unit) → (Set.univ : Set M) ⊕ Fin 2
    | Sum.inl c => Sum.inl c
    | Sum.inr (Sum.inl i) =>
        Fin.lastCases (Sum.inr (0 : Fin 2)) (fun j ↦ Sum.inl ⟨x j, trivial⟩) i
    | Sum.inr (Sum.inr ()) => Sum.inr (1 : Fin 2)
  refine ⟨φ.relabel rel, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
  have hmem := Set.ext_iff.mp hφ (Sum.elim (Fin.snoc x (v 0)) (fun _ ↦ v 1))
  simp only [Set.mem_ofPred_eq] at hmem
  have hcomp : Sum.elim (fun c : (Set.univ : Set M) ↦ (c : M)) v ∘ rel =
      Sum.elim (fun c : (Set.univ : Set M) ↦ (c : M))
        (Sum.elim (Fin.snoc x (v 0)) (fun _ : Unit ↦ v 1)) := by
    funext z
    cases z with
    | inl c => rfl
    | inr b =>
      cases b with
      | inl i =>
        refine Fin.lastCases ?_ ?_ i <;> simp [rel]
      | inr u => cases u; rfl
  have hcomp2 : Sum.elim (Fin.snoc x (v 0)) (fun _ : Unit ↦ v 1) ∘ Sum.inl = Fin.snoc x (v 0) := by
    funext i; rfl
  rw [hcomp2, Sum.elim_inr] at hmem
  rw [hcomp]
  exact hmem

omit [L.IsOrdered] [LinearOrder M] [L.OrderedStructure M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [Nonempty M] [TopologicalSpace M] [OrderTopology M] in
/-- Helper: given a definable set `A ⊆ M^{m+1}` and `x : Fin m → M`, the 1D fiber
`{ y | Fin.snoc x y ∈ A }` is `Definable₁`. -/
private theorem definable₁_fiber_set {m : ℕ} {A : Set (Fin (m + 1) → M)}
    (hA : (Set.univ : Set M).Definable L A) (x : Fin m → M) :
    (Set.univ : Set M).Definable₁ L { y : M | Fin.snoc x y ∈ A } := by
  show (Set.univ : Set M).Definable L { v : Fin 1 → M | v 0 ∈ { y : M | Fin.snoc x y ∈ A } }
  rw [Set.definable_iff_exists_formula_sum] at hA ⊢
  obtain ⟨φ, hφ⟩ := hA
  let rel : (Set.univ : Set M) ⊕ Fin (m + 1) → (Set.univ : Set M) ⊕ Fin 1
    | Sum.inl c => Sum.inl c
    | Sum.inr i => Fin.lastCases (Sum.inr (0 : Fin 1)) (fun j ↦ Sum.inl ⟨x j, trivial⟩) i
  refine ⟨φ.relabel rel, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
  have hmem := Set.ext_iff.mp hφ (Fin.snoc x (v 0))
  simp only [Set.mem_ofPred_eq] at hmem
  have hcomp : Sum.elim (fun c : (Set.univ : Set M) ↦ (c : M)) v ∘ rel =
      Sum.elim (fun c : (Set.univ : Set M) ↦ (c : M)) (Fin.snoc x (v 0)) := by
    funext z
    cases z with
    | inl c => rfl
    | inr i => refine Fin.lastCases ?_ ?_ i <;> simp [rel]
  rw [hcomp]
  exact hmem

/-! ### Induction Step `(I_m) ∧ (II_m) ⇒ (I_{m+1})` -/

/-- The `j`-th lower bound function among `r` ordered functions `g : Fin r → (Fin m → M) → M`
(`j = 0 ↦ none`, `j = k + 1 ↦ some (g k)`). -/
private def bandLo {m r : ℕ} (g : Fin r → (Fin m → M) → M) (j : Fin (r + 1)) :
    Option ((Fin m → M) → M) :=
  if h : j.1 = 0 then none else some (g ⟨j.1 - 1, by omega⟩)

/-- The `j`-th upper bound function among `r` ordered functions `g : Fin r → (Fin m → M) → M`
(`j < r ↦ some (g j)`, `j = r ↦ none`). -/
private def bandHi {m r : ℕ} (g : Fin r → (Fin m → M) → M) (j : Fin (r + 1)) :
    Option ((Fin m → M) → M) :=
  if h : j.1 < r then some (g ⟨j.1, h⟩) else none

private theorem cd_step_I (hOM : IsOMinimalStructure L M) (hUFB : HasUniformFrontierBound L M)
    {m : ℕ} (hIm : CD_I L M m) (hIIm : CD_II L M m) : CD_I L M (m + 1) := by
  classical
  intro 𝒜 h𝒜
  -- 1. Build the combined fiberwise frontier set `F ⊆ M^{m+1}`.
  let F : Set (Fin (m + 1) → M) :=
    ⋃ A ∈ 𝒜, { z : Fin (m + 1) → M | z (Fin.last m) ∈ frontier { y : M | Fin.snoc (Fin.init z) y ∈ A } }
  have hF_def : (Set.univ : Set M).Definable L F := by
    have hstep : ∀ s : Finset (Set (Fin (m + 1) → M)),
        (∀ A ∈ s, (Set.univ : Set M).Definable L A) →
        (Set.univ : Set M).Definable L
          (⋃ A ∈ s, { z : Fin (m + 1) → M |
            z (Fin.last m) ∈ frontier { y : M | Fin.snoc (Fin.init z) y ∈ A } }) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert A t _ ih =>
        simp only [Finset.set_biUnion_insert]
        exact (definable_mem_frontier_fiber (hs A (Finset.mem_insert_self _ _))).union
          (ih fun B hB ↦ hs B (Finset.mem_insert_of_mem hB))
    exact hstep 𝒜 h𝒜
  -- 2. Every fiber `F_x` is finite with uniformly bounded cardinality `≤ N`.
  have hF_fin : ∀ x : Fin m → M, { y : M | Fin.snoc x y ∈ F }.Finite := by
    intro x
    have hEq : { y : M | Fin.snoc x y ∈ F } = ⋃ A ∈ 𝒜, frontier { y : M | Fin.snoc x y ∈ A } := by
      ext y; simp [F]
    rw [hEq]
    exact 𝒜.finite_toSet.biUnion fun A hA ↦
      presented_frontier_finite (hOM _ (definable₁_fiber_set (h𝒜 A hA) x))
  have hBound_each : ∀ A : 𝒜, ∃ N_A : ℕ, ∀ x : Fin m → M,
      (frontier { y : M | Fin.snoc x y ∈ A.1 }).ncard ≤ N_A := by
    intro A
    let PA : Set ((Fin m → M) × M) := { p | Fin.snoc p.1 p.2 ∈ A.1 }
    have hA_snoc : (Set.univ : Set M).Definable L
        { v : (Fin m ⊕ Unit) → M | (v ∘ Sum.inl, v (Sum.inr ())) ∈ PA } :=
      definable_iff_snoc.mp (h𝒜 A.1 A.2)
    exact hUFB m PA hA_snoc
  choose N_A hN_A using hBound_each
  let N : ℕ := ∑ A ∈ 𝒜.attach, N_A A
  have hF_card : ∀ x : Fin m → M, { y : M | Fin.snoc x y ∈ F }.ncard ≤ N := by
    intro x
    have hEq : { y : M | Fin.snoc x y ∈ F } =
        ⋃ A ∈ 𝒜.attach, frontier { y : M | Fin.snoc x y ∈ A.1 } := by
      ext y; simp [F]
    rw [hEq]
    have hstep : ∀ s : Finset 𝒜,
        (⋃ A ∈ s, frontier { y : M | Fin.snoc x y ∈ A.1 }).ncard ≤ ∑ A ∈ s, N_A A := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert A t hAt ih =>
        rw [Finset.sum_insert hAt, Finset.set_biUnion_insert]
        calc (frontier { y : M | Fin.snoc x y ∈ A.1 } ∪
              ⋃ B ∈ t, frontier { y : M | Fin.snoc x y ∈ B.1 }).ncard
            ≤ (frontier { y : M | Fin.snoc x y ∈ A.1 }).ncard +
              (⋃ B ∈ t, frontier { y : M | Fin.snoc x y ∈ B.1 }).ncard := Set.ncard_union_le _ _
          _ ≤ N_A A + ∑ B ∈ t, N_A B := Nat.add_le_add (hN_A A x) ih
    exact hstep 𝒜.attach
  -- 3. For each `r : Fin (N + 1)`, extract `S r` and ordered boundary functions `g r : Fin r → M^m → M`.
  let S : Fin (N + 1) → Set (Fin m → M) := fun r ↦
    { x | { y : M | Fin.snoc x y ∈ F }.Finite ∧ { y : M | Fin.snoc x y ∈ F }.ncard = r.1 }
  have hExtr : ∀ r : Fin (N + 1),
      (Set.univ : Set M).Definable L (S r) ∧
      ∃ g : Fin r.1 → (Fin m → M) → M,
        (∀ k : Fin r.1, DefinableFn L (S r) (g k)) ∧
        (∀ x ∈ S r, StrictMono (fun k : Fin r.1 ↦ g k x)) ∧
        (∀ x ∈ S r, ∀ y : M, Fin.snoc x y ∈ F ↔ ∃ k : Fin r.1, g k x = y) :=
    fun r ↦ definable_fiber_card_eq_and_nth hF_def r.1
  have hS_def : ∀ r : Fin (N + 1), (Set.univ : Set M).Definable L (S r) := fun r ↦ (hExtr r).1
  choose g hg_def hg_mono hg_mem using fun r ↦ (hExtr r).2
  -- 4. Build the base sets `P r k A` (graph truth) and `Q r j A` (band truth) to make every `A ∈ 𝒜` compatible.
  let P : (r : Fin (N + 1)) → Fin r.1 → 𝒜 → Set (Fin m → M) := fun r k A ↦
    { x : Fin m → M | x ∈ S r ∧ Fin.snoc x (g r k x) ∈ A.1 }
  let Q : (r : Fin (N + 1)) → Fin (r.1 + 1) → 𝒜 → Set (Fin m → M) := fun r j A ↦
    { x : Fin m → M | x ∈ S r ∧ ∃ y : M,
      (∀ f, bandLo (g r) j = some f → f x < y) ∧
      (∀ f, bandHi (g r) j = some f → y < f x) ∧
      Fin.snoc x y ∈ A.1 }
  have hP_def : ∀ r k A, (Set.univ : Set M).Definable L (P r k A) := fun r k A ↦
    (hg_def r k).definable_preimage_snoc (h𝒜 A.1 A.2)
  have hQ_def : ∀ r j A, (Set.univ : Set M).Definable L (Q r j A) := by
    intro r j A
    have hS' : (Set.univ : Set M).Definable L { v : (Fin m ⊕ Unit) → M | v ∘ Sum.inl ∈ S r } :=
      (hS_def r).preimage_comp Sum.inl
    have hlo' : (Set.univ : Set M).Definable L
        { v : (Fin m ⊕ Unit) → M | v ∘ Sum.inl ∈ S r ∧
          ∀ f, bandLo (g r) j = some f → f (v ∘ Sum.inl) < v (Sum.inr ()) } := by
      cases hlo : bandLo (g r) j with
      | none => convert hS' using 1; ext v; simp
      | some f =>
        have hf_def : DefinableFn L (S r) f := by
          simp only [bandLo] at hlo
          split_ifs at hlo with h0
          cases hlo; exact hg_def r _
        have h := definable_iff_snoc.mp hf_def.definable_lt_last
        convert h using 1; ext v; simp
    have hhi' : (Set.univ : Set M).Definable L
        { v : (Fin m ⊕ Unit) → M | v ∘ Sum.inl ∈ S r ∧
          ∀ f, bandHi (g r) j = some f → v (Sum.inr ()) < f (v ∘ Sum.inl) } := by
      cases hhi : bandHi (g r) j with
      | none => convert hS' using 1; ext v; simp
      | some f =>
        have hf_def : DefinableFn L (S r) f := by
          simp only [bandHi] at hhi
          split_ifs at hhi with hlt
          cases hhi; exact hg_def r _
        have h := definable_iff_snoc.mp hf_def.definable_last_lt
        convert h using 1; ext v; simp
    have hA' := definable_iff_snoc.mp (h𝒜 A.1 A.2)
    have h := definable_exists ((hlo'.inter hhi').inter hA')
    convert h using 1
    ext x
    simp only [Q, Set.mem_ofPred_eq, Set.mem_inter_iff]
    have hcomp : ∀ u : Unit → M, Sum.elim x u ∘ Sum.inl = x := fun u ↦ by funext i; rfl
    simp only [hcomp, Sum.elim_inr]
    constructor
    · rintro ⟨hxS, y, h1, h2, h3⟩; exact ⟨fun _ ↦ y, ⟨⟨hxS, h1⟩, ⟨hxS, h2⟩⟩, h3⟩
    · rintro ⟨u, ⟨⟨hxS, h1⟩, ⟨_, h2⟩⟩, h3⟩; exact ⟨hxS, u (), h1, h2, h3⟩
  -- 5. Apply `cd_common_refinement` in `M^m` to obtain a base cell decomposition `𝒟_base`
  -- compatible with all `S r`, `P r k A`, `Q r j A` and making every `g r k` continuous on subcells of `S r`.
  let baseSets : Finset (Set (Fin m → M)) :=
    (Finset.univ.image S) ∪
    (Finset.univ.biUnion fun p : (r : Fin (N + 1)) × Fin r.1 × 𝒜 ↦ {P p.1 p.2.1 p.2.2}) ∪
    (Finset.univ.biUnion fun p : (r : Fin (N + 1)) × Fin (r.1 + 1) × 𝒜 ↦ {Q p.1 p.2.1 p.2.2})
  have hbaseSets : ∀ B ∈ baseSets, (Set.univ : Set M).Definable L B := by
    intro B hB
    simp only [baseSets, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_singleton] at hB
    rcases hB with (⟨r, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩
    · exact hS_def r
    · exact hP_def p.1 p.2.1 p.2.2
    · exact hQ_def p.1 p.2.1 p.2.2
  let Idx := (r : Fin (N + 1)) × Fin r.1
  obtain ⟨𝒟b, h𝒟b_sets, _, h𝒟b_cont⟩ := cd_common_refinement hIm baseSets hbaseSets
    (Finset.univ : Finset Idx) (fun p ↦ S p.1) (fun p ↦ g p.1 p.2)
    (fun p _ ↦ hS_def p.1)
    (fun p _ ↦ hIIm (S p.1) (g p.1 p.2) (hS_def p.1) (hg_def p.1 p.2))
  -- Every base cell `B ∈ 𝒟b.cells` lies in a unique `S (rOf B)`.
  have hr_ex : ∀ B : 𝒟b.cells, ∃ r : Fin (N + 1), B.1.carrier ⊆ S r := by
    intro B
    obtain ⟨x, hx⟩ := (RawCell.nonempty (𝒟b.valid B.1 B.2))
    let r : Fin (N + 1) := ⟨{ y : M | Fin.snoc x y ∈ F }.ncard, Nat.lt_succ_of_le (hF_card x)⟩
    have hxSr : x ∈ S r := ⟨hF_fin x, rfl⟩
    have hcomp := h𝒟b_sets (S r)
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))))
      B.1 B.2
    rcases hcomp with hsub | hdisj
    · exact ⟨r, hsub⟩
    · exact (Set.disjoint_left.mp hdisj hx hxSr).elim
  choose rOf hrOf using hr_ex
  -- 6. Build the lifted cells over each `B ∈ 𝒟b.cells`: `rOf B` graphs and `rOf B + 1` bands.
  let liftedOver (B : 𝒟b.cells) : Finset (RawCell M (m + 1)) :=
    (Finset.univ.image fun k : Fin (rOf B).1 ↦ RawCell.graph B.1 (g (rOf B) k)) ∪
    (Finset.univ.image fun j : Fin ((rOf B).1 + 1) ↦
      RawCell.band B.1 (bandLo (g (rOf B)) j) (bandHi (g (rOf B)) j))
  let allCells : Finset (RawCell M (m + 1)) := 𝒟b.cells.attach.biUnion liftedOver
  -- Verify validity of every lifted cell.
  have hvalid : ∀ c ∈ allCells, c.IsValid L := by
    intro c hc
    rcases Finset.mem_biUnion.mp hc with ⟨B, _, hcB⟩
    have hBval := 𝒟b.valid B.1 B.2
    have hBdef := (RawCell.definable hBval)
    have hBsub := hrOf B
    rcases Finset.mem_union.mp hcB with hG | hBd
    · rcases Finset.mem_image.mp hG with ⟨k, _, rfl⟩
      exact ⟨hBval, (hg_def (rOf B) k).restrict hBdef hBsub,
        h𝒟b_cont ⟨rOf B, k⟩ (Finset.mem_univ _) B.1 B.2 hBsub⟩
    · rcases Finset.mem_image.mp hBd with ⟨j, _, rfl⟩
      refine ⟨hBval, ?_, ?_, ?_⟩
      · intro f hf
        simp only [bandLo] at hf
        split_ifs at hf with h0
        cases hf
        exact ⟨(hg_def (rOf B) _).restrict hBdef hBsub,
          h𝒟b_cont ⟨rOf B, _⟩ (Finset.mem_univ _) B.1 B.2 hBsub⟩
      · intro f hf
        simp only [bandHi] at hf
        split_ifs at hf with hlt
        cases hf
        exact ⟨(hg_def (rOf B) _).restrict hBdef hBsub,
          h𝒟b_cont ⟨rOf B, _⟩ (Finset.mem_univ _) B.1 B.2 hBsub⟩
      · intro f₁ f₂ hf₁ hf₂ x hxB
        simp only [bandLo] at hf₁
        simp only [bandHi] at hf₂
        split_ifs at hf₁ with h0
        split_ifs at hf₂ with hlt
        cases hf₁; cases hf₂
        exact hg_mono (rOf B) x (hBsub hxB) (Fin.mk_lt_mk.mpr (by omega))
  -- Verify pairwise disjointness.
  have hdisj : ∀ c₁ ∈ allCells, ∀ c₂ ∈ allCells, c₁ ≠ c₂ → Disjoint c₁.carrier c₂.carrier := by
    intro c₁ hc₁ c₂ hc₂ hne
    rcases Finset.mem_biUnion.mp hc₁ with ⟨B₁, _, hc₁B⟩
    rcases Finset.mem_biUnion.mp hc₂ with ⟨B₂, _, hc₂B⟩
    by_cases hBeq : B₁ = B₂
    · subst hBeq
      refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      have hbase₁ : c₁.base = B₁.1 := by
        rcases Finset.mem_union.mp hc₁B with hG | hBd
        · rcases Finset.mem_image.mp hG with ⟨k, _, rfl⟩; rfl
        · rcases Finset.mem_image.mp hBd with ⟨j, _, rfl⟩; rfl
      have hxS : Fin.init z ∈ S (rOf B₁) := hrOf B₁ (hbase₁ ▸ RawCell.mem_base_of_mem hz₁)
      have hmono := hg_mono (rOf B₁) (Fin.init z) hxS
      rcases Finset.mem_union.mp hc₁B with hG₁ | hBd₁ <;>
        rcases Finset.mem_union.mp hc₂B with hG₂ | hBd₂
      · rcases Finset.mem_image.mp hG₁ with ⟨k₁, _, rfl⟩
        rcases Finset.mem_image.mp hG₂ with ⟨k₂, _, rfl⟩
        have hk : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
        exact hk (hmono.injective (hz₁.2.symm.trans hz₂.2))
      · rcases Finset.mem_image.mp hG₁ with ⟨k₁, _, rfl⟩
        rcases Finset.mem_image.mp hBd₂ with ⟨j₂, _, rfl⟩
        by_cases hlt : k₁.1 < j₂.1
        · have h0 : j₂.1 ≠ 0 := by omega
          have hlo := hz₂.2.1 (g (rOf B₁) ⟨j₂.1 - 1, by omega⟩) (by simp [bandLo, h0])
          rw [hz₁.2] at hlo
          have hle : g (rOf B₁) k₁ (Fin.init z) ≤ g (rOf B₁) ⟨j₂.1 - 1, by omega⟩ (Fin.init z) :=
            hmono.monotone (Fin.mk_le_mk.mpr (by omega))
          exact not_lt_of_ge hle hlo
        · have hjlt : j₂.1 < (rOf B₁).1 := by omega
          have hhi := hz₂.2.2 (g (rOf B₁) ⟨j₂.1, hjlt⟩) (by simp [bandHi, hjlt])
          rw [hz₁.2] at hhi
          have hle : g (rOf B₁) ⟨j₂.1, hjlt⟩ (Fin.init z) ≤ g (rOf B₁) k₁ (Fin.init z) :=
            hmono.monotone (Fin.mk_le_mk.mpr (by omega))
          exact not_lt_of_ge hle hhi
      · rcases Finset.mem_image.mp hBd₁ with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hG₂ with ⟨k₂, _, rfl⟩
        by_cases hlt : k₂.1 < j₁.1
        · have h0 : j₁.1 ≠ 0 := by omega
          have hlo := hz₁.2.1 (g (rOf B₁) ⟨j₁.1 - 1, by omega⟩) (by simp [bandLo, h0])
          rw [hz₂.2] at hlo
          have hle : g (rOf B₁) k₂ (Fin.init z) ≤ g (rOf B₁) ⟨j₁.1 - 1, by omega⟩ (Fin.init z) :=
            hmono.monotone (Fin.mk_le_mk.mpr (by omega))
          exact not_lt_of_ge hle hlo
        · have hjlt : j₁.1 < (rOf B₁).1 := by omega
          have hhi := hz₁.2.2 (g (rOf B₁) ⟨j₁.1, hjlt⟩) (by simp [bandHi, hjlt])
          rw [hz₂.2] at hhi
          have hle : g (rOf B₁) ⟨j₁.1, hjlt⟩ (Fin.init z) ≤ g (rOf B₁) k₂ (Fin.init z) :=
            hmono.monotone (Fin.mk_le_mk.mpr (by omega))
          exact not_lt_of_ge hle hhi
      · rcases Finset.mem_image.mp hBd₁ with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hBd₂ with ⟨j₂, _, rfl⟩
        have hjne : j₁ ≠ j₂ := fun h ↦ hne (by subst h; rfl)
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · have hj1lt : j₁.1 < (rOf B₁).1 := by omega
          have hj2ne : j₂.1 ≠ 0 := by omega
          have hhi := hz₁.2.2 (g (rOf B₁) ⟨j₁.1, hj1lt⟩) (by simp [bandHi, hj1lt])
          have hlo := hz₂.2.1 (g (rOf B₁) ⟨j₂.1 - 1, by omega⟩) (by simp [bandLo, hj2ne])
          have hle : g (rOf B₁) ⟨j₁.1, hj1lt⟩ (Fin.init z) ≤
              g (rOf B₁) ⟨j₂.1 - 1, by omega⟩ (Fin.init z) :=
            hmono.monotone (Fin.mk_le_mk.mpr (by omega))
          exact not_lt_of_ge hle (hlo.trans hhi)
        · have hj2lt : j₂.1 < (rOf B₁).1 := by omega
          have hj1ne : j₁.1 ≠ 0 := by omega
          have hhi := hz₂.2.2 (g (rOf B₁) ⟨j₂.1, hj2lt⟩) (by simp [bandHi, hj2lt])
          have hlo := hz₁.2.1 (g (rOf B₁) ⟨j₁.1 - 1, by omega⟩) (by simp [bandLo, hj1ne])
          have hle : g (rOf B₁) ⟨j₂.1, hj2lt⟩ (Fin.init z) ≤
              g (rOf B₁) ⟨j₁.1 - 1, by omega⟩ (Fin.init z) :=
            hmono.monotone (Fin.mk_le_mk.mpr (by omega))
          exact not_lt_of_ge hle (hlo.trans hhi)
    · have hBne : B₁.1 ≠ B₂.1 := fun h ↦ hBeq (Subtype.ext h)
      have hBdisj := 𝒟b.disjoint B₁.1 B₁.2 B₂.1 B₂.2 hBne
      have hb₁ : c₁.base = B₁.1 := by
        rcases Finset.mem_union.mp hc₁B with hG | hBd
        · rcases Finset.mem_image.mp hG with ⟨_, _, rfl⟩; rfl
        · rcases Finset.mem_image.mp hBd with ⟨_, _, rfl⟩; rfl
      have hb₂ : c₂.base = B₂.1 := by
        rcases Finset.mem_union.mp hc₂B with hG | hBd
        · rcases Finset.mem_image.mp hG with ⟨_, _, rfl⟩; rfl
        · rcases Finset.mem_image.mp hBd with ⟨_, _, rfl⟩; rfl
      exact Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
        Set.disjoint_left.mp hBdisj (hb₁ ▸ RawCell.mem_base_of_mem hz₁)
          (hb₂ ▸ RawCell.mem_base_of_mem hz₂)
  -- Verify covering of `Set.univ`.
  have hcover : ∀ z : Fin (m + 1) → M, ∃ c ∈ allCells, z ∈ c.carrier := by
    intro z
    obtain ⟨B0, hB0, hxB⟩ := 𝒟b.cover (Fin.init z)
    let B : 𝒟b.cells := ⟨B0, hB0⟩
    let r := rOf B
    have hxS : Fin.init z ∈ S r := hrOf B hxB
    let y := z (Fin.last m)
    by_cases hEq : ∃ k : Fin r.1, g r k (Fin.init z) = y
    · obtain ⟨k, hk⟩ := hEq
      refine ⟨RawCell.graph B.1 (g r k), Finset.mem_biUnion.mpr ⟨B, Finset.mem_attach _ _,
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩, hxB, hk.symm⟩
    · push Not at hEq
      -- Count how many `k : Fin r.1` satisfy `g r k (Fin.init z) < y`.
      let below : Finset (Fin r.1) := Finset.univ.filter fun k ↦ g r k (Fin.init z) < y
      let j : Fin (r.1 + 1) := ⟨below.card, Nat.lt_succ_of_le (by
        calc below.card ≤ (Finset.univ : Finset (Fin r.1)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = r.1 := Fintype.card_fin _)⟩
      have hmono := hg_mono r (Fin.init z) hxS
      have hbelow_iff : ∀ k : Fin r.1, k ∈ below ↔ k.1 < j.1 := by
        intro k
        have hdown : ∀ k₁ k₂ : Fin r.1, k₁ ≤ k₂ → k₂ ∈ below → k₁ ∈ below := by
          intro k₁ k₂ hle hk₂
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_le_of_lt (hmono.monotone hle) (Finset.mem_filter.mp hk₂).2⟩
        constructor
        · intro hk
          have hsub : Finset.univ.filter (fun i : Fin r.1 ↦ i.1 ≤ k.1) ⊆ below :=
            fun i hi ↦ hdown i k (Finset.mem_filter.mp hi).2 hk
          have hcard_le : (Finset.univ.filter (fun i : Fin r.1 ↦ i.1 ≤ k.1)).card ≤ below.card :=
            Finset.card_le_card hsub
          have hcard_eq : (Finset.univ.filter (fun i : Fin r.1 ↦ i.1 ≤ k.1)).card = k.1 + 1 := by
            have hbi : (Finset.univ.filter (fun i : Fin r.1 ↦ i.1 ≤ k.1)) =
                (Finset.range (k.1 + 1)).attach.image (fun t ↦ ⟨t.1, by
                  have := Finset.mem_range.mp t.2; omega⟩) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              constructor
              · intro hi; exact ⟨i.1, by omega, rfl⟩
              · rintro ⟨t, ht, hEq⟩; have := congrArg Fin.val hEq; dsimp at this; omega
            rw [hbi, Finset.card_image_of_injective _ (fun a b h ↦ by
              ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
          dsimp only [j]; omega
        · intro hlt
          by_contra hk_not
          have hsub : below ⊆ Finset.univ.filter (fun i : Fin r.1 ↦ i.1 < k.1) := by
            intro i hi
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hge; push Not at hge
            exact hk_not (hdown k i hge hi)
          have hcard_le : below.card ≤ (Finset.univ.filter (fun i : Fin r.1 ↦ i.1 < k.1)).card :=
            Finset.card_le_card hsub
          have hcard_eq : (Finset.univ.filter (fun i : Fin r.1 ↦ i.1 < k.1)).card = k.1 := by
            have hbi : (Finset.univ.filter (fun i : Fin r.1 ↦ i.1 < k.1)) =
                (Finset.range k.1).attach.image (fun t ↦ ⟨t.1, by
                  have := Finset.mem_range.mp t.2; omega⟩) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              constructor
              · intro hi; exact ⟨i.1, hi, rfl⟩
              · rintro ⟨t, ht, hEq⟩; cases hEq; exact ht
            rw [hbi, Finset.card_image_of_injective _ (fun a b h ↦ by
              ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
          dsimp only [j] at hlt; omega
      refine ⟨RawCell.band B.1 (bandLo (g r) j) (bandHi (g r) j),
        Finset.mem_biUnion.mpr ⟨B, Finset.mem_attach _ _,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩,
        hxB, ?_, ?_⟩
      · intro f hf
        simp only [bandLo] at hf
        split_ifs at hf with h0
        cases hf
        exact (Finset.mem_filter.mp ((hbelow_iff ⟨j.1 - 1, by omega⟩).mpr (by dsimp; omega))).2
      · intro f hf
        simp only [bandHi] at hf
        split_ifs at hf with hjlt
        cases hf
        have hnot : ¬ g r ⟨j.1, hjlt⟩ (Fin.init z) < y := fun hlt ↦ by
          have hmem : (⟨j.1, hjlt⟩ : Fin r.1) ∈ below :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          have := (hbelow_iff ⟨j.1, hjlt⟩).mp hmem
          dsimp at this; omega
        exact lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm (hEq ⟨j.1, hjlt⟩))
  refine ⟨⟨allCells, hvalid, hdisj, hcover⟩, ?_⟩
  -- 7. Verify compatibility with every `A ∈ 𝒜`.
  intro A hA c hc
  rcases Finset.mem_biUnion.mp hc with ⟨B, _, hcB⟩
  let A' : 𝒜 := ⟨A, hA⟩
  let r := rOf B
  rcases Finset.mem_union.mp hcB with hG | hBd
  · rcases Finset.mem_image.mp hG with ⟨k, _, rfl⟩
    have hcomp := h𝒟b_sets (P r k A')
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨⟨r, k, A'⟩, Finset.mem_univ _, Finset.mem_singleton_self _⟩)))
      B.1 B.2
    rcases hcomp with hsub | hdisjP
    · left
      intro z hz
      have hmem := (hsub hz.1).2
      rwa [← hz.2, Fin.snoc_init_self] at hmem
    · right
      refine Set.disjoint_left.mpr fun z hz hzA ↦ ?_
      refine Set.disjoint_left.mp hdisjP hz.1 ⟨hrOf B hz.1, ?_⟩
      rwa [← hz.2, Fin.snoc_init_self]
  · rcases Finset.mem_image.mp hBd with ⟨j, _, rfl⟩
    have hcomp := h𝒟b_sets (Q r j A')
      (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨⟨r, j, A'⟩, Finset.mem_univ _, Finset.mem_singleton_self _⟩))
      B.1 B.2
    -- Helper: for `x ∈ B.1.carrier`, the open interval `I_x = (bandLo x, bandHi x)` is disjoint from `frontier A_x`.
    have hI_disj : ∀ x ∈ B.1.carrier,
        Disjoint (Piece.interval ((bandLo (g r) j).map (· x)) ((bandHi (g r) j).map (· x))).carrier
          (frontier { y : M | Fin.snoc x y ∈ A }) := by
      intro x hxB
      refine Set.disjoint_left.mpr fun y hyI hyfr ↦ ?_
      have hyF : Fin.snoc x y ∈ F := by
        simp only [F, mem_iUnion, exists_prop]
        exact ⟨A, hA, by simpa using hyfr⟩
      obtain ⟨k, hk⟩ := (hg_mem r x (hrOf B hxB) y).mp hyF
      have hmono := hg_mono r x (hrOf B hxB)
      by_cases hlt : k.1 < j.1
      · have h0 : j.1 ≠ 0 := by omega
        have hlo : g r ⟨j.1 - 1, by omega⟩ x < y := by
          have h1 : (bandLo (g r) j).map (· x) = some (g r ⟨j.1 - 1, by omega⟩ x) := by
            simp [bandLo, h0]
          rw [h1] at hyI
          cases h2 : (bandHi (g r) j).map (· x) <;> rw [h2] at hyI
          · exact hyI
          · exact hyI.1
        rw [← hk] at hlo
        exact not_lt_of_ge (hmono.monotone (Fin.mk_le_mk.mpr (by omega))) hlo
      · have hjlt : j.1 < r.1 := by omega
        have hhi : y < g r ⟨j.1, hjlt⟩ x := by
          have h2 : (bandHi (g r) j).map (· x) = some (g r ⟨j.1, hjlt⟩ x) := by
            simp [bandHi, hjlt]
          rw [h2] at hyI
          cases h1 : (bandLo (g r) j).map (· x) <;> rw [h1] at hyI
          · exact hyI
          · exact hyI.2
        rw [← hk] at hhi
        exact not_lt_of_ge (hmono.monotone (Fin.mk_le_mk.mpr (by omega))) hhi
    have hmem_I : ∀ (x : Fin m → M) (y : M),
        ((∀ f, bandLo (g r) j = some f → f x < y) ∧ (∀ f, bandHi (g r) j = some f → y < f x)) ↔
        y ∈ (Piece.interval ((bandLo (g r) j).map (· x)) ((bandHi (g r) j).map (· x))).carrier := by
      intro x y
      cases h1 : bandLo (g r) j <;> cases h2 : bandHi (g r) j <;> simp [Piece.carrier]
    rcases hcomp with hsub | hdisjQ
    · left
      intro z hz
      obtain ⟨_, y0, hy0_lo, hy0_hi, hy0_A⟩ := hsub hz.1
      have hpres := hOM _ (definable₁_fiber_set (h𝒜 A hA) (Fin.init z))
      have hiff := presented_const_on_interval_of_disjoint_frontier hpres (hI_disj _ hz.1)
        ((hmem_I _ _).mp ⟨hz.2.1, hz.2.2⟩) ((hmem_I _ _).mp ⟨hy0_lo, hy0_hi⟩)
      have hzA : Fin.snoc (Fin.init z) (z (Fin.last m)) ∈ A := hiff.mpr hy0_A
      rwa [Fin.snoc_init_self] at hzA
    · right
      refine Set.disjoint_left.mpr fun z hz hzA ↦ ?_
      refine Set.disjoint_left.mp hdisjQ hz.1 ⟨hrOf B hz.1, z (Fin.last m), hz.2.1, hz.2.2, ?_⟩
      rwa [Fin.snoc_init_self]

/-! ### Induction Step `(I_{m+1}) ∧ (II_m) ⇒ (II_{m+1})` -/

omit [OrderTopology M] in
/-- Helper: `CD_II` on a `graph` cell `D = RawCell.graph B h` reduces directly to `CD_II` on `M^m`. -/
private theorem cd_step_II_graph {m : ℕ} (hIIm : CD_II L M m) (hI1 : CD_I L M (m + 1))
    {B : RawCell M m} {h : (Fin m → M) → M} (hD : (RawCell.graph B h).IsValid L)
    {f : (Fin (m + 1) → M) → M} (hf : DefinableFn L (RawCell.graph B h).carrier f) :
    ∃ 𝒟 : CellDecomp L M (m + 1), 𝒟.CompatibleWith (RawCell.graph B h).carrier ∧
      ∀ c ∈ 𝒟.cells, c.carrier ⊆ (RawCell.graph B h).carrier → ContinuousOn f c.carrier := by
  classical
  let g : (Fin m → M) → M := fun x ↦ f (Fin.snoc x (h x))
  have hg_def : DefinableFn L B.carrier g := by
    -- `x ∈ B ∧ g x = t ↔ ∃ y, x ∈ B ∧ h x = y ∧ (x, y) ∈ D ∧ f (x, y) = t`.
    have h1 := hD.2.1.definable_graph_coords (α := Fin (m + 1) ⊕ Unit)
      (fun i ↦ Sum.inl i.castSucc) (Sum.inr ())
    have h2 := hf.definable_graph_coords (α := Fin (m + 1) ⊕ Unit)
      (Fin.snoc (fun i ↦ Sum.inl i.castSucc) (Sum.inr ())) (Sum.inl (Fin.last m))
    have hEx := definable_exists (h1.inter h2)
    refine definableFn_of_definable hEx fun z ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    have hc1 : ∀ u : Unit → M, Sum.elim z u ∘ (fun i : Fin m ↦ Sum.inl i.castSucc) = Fin.init z :=
      fun u ↦ by funext i; rfl
    have hc2 : ∀ u : Unit → M,
        Sum.elim z u ∘ Fin.snoc (fun i : Fin m ↦ Sum.inl i.castSucc) (Sum.inr ()) =
        Fin.snoc (Fin.init z) (u ()) := by
      intro u; funext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.init]
    simp only [hc1, hc2, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨hzB, hfg⟩
      exact ⟨fun _ ↦ h (Fin.init z), ⟨hzB, rfl⟩, ⟨by simp [RawCell.carrier, hzB], hfg⟩⟩
    · rintro ⟨u, ⟨hzB, hu⟩, ⟨_, hfu⟩⟩
      refine ⟨hzB, ?_⟩
      show f (Fin.snoc (Fin.init z) (h (Fin.init z))) = z (Fin.last m)
      exact hu ▸ hfu
  obtain ⟨𝒟B, h𝒟B_comp, h𝒟B_cont⟩ := hIIm B.carrier g (RawCell.definable hD.1) hg_def
  let subGraphs : Finset (Set (Fin (m + 1) → M)) :=
    (𝒟B.cells.filter fun B' ↦ B'.carrier ⊆ B.carrier).image fun B' ↦ (RawCell.graph B' h).carrier
  have hsub_def : ∀ S ∈ insert (RawCell.graph B h).carrier subGraphs, (Set.univ : Set M).Definable L S := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS'
    · exact (RawCell.definable hD)
    · rcases Finset.mem_image.mp hS' with ⟨B', hB', rfl⟩
      rcases Finset.mem_filter.mp hB' with ⟨hB'mem, hB'sub⟩
      have hval : (RawCell.graph B' h).IsValid L :=
        ⟨𝒟B.valid B' hB'mem, hD.2.1.restrict (RawCell.definable (𝒟B.valid B' hB'mem)) hB'sub, hD.2.2.mono hB'sub⟩
      exact (RawCell.definable hval)
  obtain ⟨𝒟, h𝒟⟩ := hI1 (insert (RawCell.graph B h).carrier subGraphs) hsub_def
  refine ⟨𝒟, h𝒟 _ (Finset.mem_insert_self _ _), fun c hc hcSub ↦ ?_⟩
  obtain ⟨z₀, hz₀⟩ := (RawCell.nonempty (𝒟.valid c hc))
  obtain ⟨B', hB'mem, hxB'⟩ := 𝒟B.cover (Fin.init z₀)
  have hB'sub : B'.carrier ⊆ B.carrier := by
    rcases h𝒟B_comp B' hB'mem with hsub | hdisj
    · exact hsub
    · exact (Set.disjoint_left.mp hdisj hxB' (hcSub hz₀).1).elim
  have hc_sub_B' : c.carrier ⊆ (RawCell.graph B' h).carrier := by
    have hmem : (RawCell.graph B' h).carrier ∈ insert (RawCell.graph B h).carrier subGraphs :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨B', Finset.mem_filter.mpr ⟨hB'mem, hB'sub⟩, rfl⟩)
    rcases h𝒟 _ hmem c hc with hsub | hdisj
    · exact hsub
    · exact (Set.disjoint_left.mp hdisj hz₀ ⟨hxB', (hcSub hz₀).2⟩).elim
  have hinit : Continuous (Fin.init : (Fin (m + 1) → M) → (Fin m → M)) :=
    continuous_pi fun i ↦ continuous_apply i.castSucc
  have hcomp : ContinuousOn (fun z : Fin (m + 1) → M ↦ g (Fin.init z)) c.carrier :=
    (h𝒟B_cont B' hB'mem hB'sub).comp hinit.continuousOn (fun z hz ↦ (hc_sub_B' hz).1)
  refine hcomp.congr fun z hz ↦ ?_
  have hzD := hcSub hz
  change f z = f (Fin.snoc (Fin.init z) (h (Fin.init z)))
  rw [← hzD.2, Fin.snoc_init_self]

/-- Helper: `CD_II` on a band cell `E = RawCell.band B lo hi` where `y ↦ f(x, y)` is fiberwise
continuous and strictly monotone (increasing if `sInc = true`, decreasing if `sInc = false`),
proved by strong induction on `B.dim` without using arithmetic. -/
private theorem cd_step_II_band_mono {m : ℕ} (hIm : CD_I L M m) (hIIm : CD_II L M m)
    (hI1 : CD_I L M (m + 1)) (sInc : Bool) :
    ∀ (d : ℕ) (B : RawCell M m) (lo hi : Option ((Fin m → M) → M)),
      B.dim ≤ d → (RawCell.band B lo hi).IsValid L →
      ∀ {f : (Fin (m + 1) → M) → M}, DefinableFn L (RawCell.band B lo hi).carrier f →
      (∀ x ∈ B.carrier,
        let Ix := { y : M | Fin.snoc x y ∈ (RawCell.band B lo hi).carrier }
        ContinuousOn (fun y ↦ f (Fin.snoc x y)) Ix ∧
        (if sInc then StrictMonoOn (fun y ↦ f (Fin.snoc x y)) Ix
         else StrictAntiOn (fun y ↦ f (Fin.snoc x y)) Ix)) →
      ∃ 𝒟 : CellDecomp L M (m + 1), 𝒟.CompatibleWith (RawCell.band B lo hi).carrier ∧
        ∀ c ∈ 𝒟.cells, c.carrier ⊆ (RawCell.band B lo hi).carrier → ContinuousOn f c.carrier := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro B lo hi hBdim hE f hf hMono
    let E := RawCell.band B lo hi
    let Bad : Set (Fin (m + 1) → M) := { z | z ∈ E.carrier ∧ ¬ ContinuousWithinAt f E.carrier z }
    have hBad_def : (Set.univ : Set M).Definable L Bad := by
      have hGood := definable_continuousWithinAt hf
      convert (RawCell.definable hE).inter hGood.compl using 1
      ext z; simp only [Bad, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]; tauto
    obtain ⟨𝒟0, h𝒟0⟩ := hI1 {E.carrier, Bad} (fun S hS ↦ by
      rcases Finset.mem_insert.mp hS with rfl | hS'
      · exact (RawCell.definable hE)
      · rw [Finset.mem_singleton.mp hS']; exact hBad_def)
    -- Show every cell `F ∈ 𝒟0.cells` contained in `E.carrier` admits a continuity decomposition.
    have hEach : ∀ F ∈ 𝒟0.cells.filter (fun c ↦ c.carrier ⊆ E.carrier),
        ∃ 𝒟 : CellDecomp L M (m + 1), 𝒟.CompatibleWith F.carrier ∧
          ∀ c ∈ 𝒟.cells, c.carrier ⊆ F.carrier → ContinuousOn f c.carrier := by
      intro F hFmem
      rcases Finset.mem_filter.mp hFmem with ⟨hF0, hFE⟩
      have hFval := 𝒟0.valid F hF0
      rcases h𝒟0 Bad (by simp) F hF0 with hFBad | hFDisj
      · -- `F ⊆ Bad`: either `F` is a graph (handled by `cd_step_II_graph`), or `F` is a band
        -- with `F.base.dim < B.dim` (handled by `ih`)!
        cases F with
        | graph B1 h1 =>
          exact cd_step_II_graph hIIm hI1 hFval (hf.restrict (RawCell.definable hFval) hFE)
        | band B1 lo1 hi1 =>
          have hB1_sub : B1.carrier ⊆ B.carrier := fun x hx ↦ by
            obtain ⟨y, hy⟩ := (RawCell.exists_snoc_mem hFval) hx
            have := RawCell.mem_base_of_mem (hFE hy)
            rwa [Fin.init_snoc] at this
          have hB1_le : B1.dim ≤ B.dim := RawCell.dim_le_of_subset hFval.1 hE.1 hB1_sub
          -- Prove `B1.dim < B.dim` by contradiction!
          have hB1_lt : B1.dim < B.dim := by
            by_contra hge
            have hB1_eq : B1.dim = B.dim := le_antisymm hB1_le (not_lt.mp hge)
            have hF_dim_eq : (RawCell.band B1 lo1 hi1).dim = E.dim := by
              simp [E, RawCell.dim, hB1_eq]
            -- Since `F ⊆ E` and `F.dim = E.dim`, `F` is relatively open in `E`!
            obtain ⟨UFE, hUFE_open, hUFE_eq⟩ :=
              RawCell.isOpen_in_of_subset_of_dim_eq hFval hE hFE hF_dim_eq
            -- Pick `z₁ = (x₁, y₁') ∈ F` and a box `U × Ioo y₁ y₂ ⊆ F` around `z₁`.
            obtain ⟨z₁, hz₁⟩ := (RawCell.nonempty hFval)
            have hz₁_B1 : Fin.init z₁ ∈ B1.carrier := hz₁.1
            obtain ⟨y₁, hy₁_lt, hy₁_mem⟩ : ∃ y₁ < z₁ (Fin.last m),
                Fin.snoc (Fin.init z₁) y₁ ∈ (RawCell.band B1 lo1 hi1).carrier := by
              cases lo1 with
              | none =>
                obtain ⟨y₁, hy₁⟩ := exists_lt (z₁ (Fin.last m))
                exact ⟨y₁, hy₁, by simpa using hz₁_B1,
                  (fun _ h ↦ by cases h),
                  fun h hh ↦ by simpa using hy₁.trans (hz₁.2.2 h hh)⟩
              | some g1 =>
                obtain ⟨y₁, h1, h2⟩ := exists_between (hz₁.2.1 g1 rfl)
                exact ⟨y₁, h2, by simpa using hz₁_B1,
                  (fun g' hg' ↦ by cases hg'; simpa using h1),
                  fun h hh ↦ by simpa using h2.trans (hz₁.2.2 h hh)⟩
            obtain ⟨y₂, hy₂_gt, hy₂_mem⟩ : ∃ y₂ > z₁ (Fin.last m),
                Fin.snoc (Fin.init z₁) y₂ ∈ (RawCell.band B1 lo1 hi1).carrier := by
              cases hi1 with
              | none =>
                obtain ⟨y₂, hy₂⟩ := exists_gt (z₁ (Fin.last m))
                exact ⟨y₂, hy₂, by simpa using hz₁_B1,
                  fun g hg ↦ by simpa using (hz₁.2.1 g hg).trans hy₂,
                  fun _ h ↦ by cases h⟩
              | some h1 =>
                obtain ⟨y₂, h1', h2'⟩ := exists_between (hz₁.2.2 h1 rfl)
                exact ⟨y₂, h1', by simpa using hz₁_B1,
                  fun g hg ↦ by simpa using (hz₁.2.1 g hg).trans h1',
                  fun h' hh' ↦ by cases hh'; simpa using h2'⟩
            have hy₁₂ : y₁ < y₂ := hy₁_lt.trans hy₂_gt
            -- Shrink `B1` around `Fin.init z₁` to a valid subcell `B2` of dim `B1.dim` where
            -- `lo1 < y₁` and `y₂ < hi1`, so `B2 × Ioo y₁ y₂ ⊆ F`!
            have hWlo : ∃ W : Set (Fin m → M), IsOpen W ∧ Fin.init z₁ ∈ W ∧
                ∀ x ∈ W ∩ B1.carrier, ∀ g, lo1 = some g → g x < y₁ := by
              cases lo1 with
              | none => exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ h ↦ by cases h⟩
              | some g1 =>
                have hpre := (hFval.2.1 g1 rfl).2 (Fin.init z₁) hz₁_B1
                  (Iio_mem_nhds (by simpa using hy₁_mem.2.1 g1 rfl))
                rw [Filter.mem_map, mem_nhdsWithin] at hpre
                obtain ⟨W, hWo, hxW, hWsub⟩ := hpre
                exact ⟨W, hWo, hxW, fun x hx g' hg' ↦ by cases hg'; exact hWsub hx⟩
            have hWhi : ∃ W : Set (Fin m → M), IsOpen W ∧ Fin.init z₁ ∈ W ∧
                ∀ x ∈ W ∩ B1.carrier, ∀ h, hi1 = some h → y₂ < h x := by
              cases hi1 with
              | none => exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ h ↦ by cases h⟩
              | some h1 =>
                have hpre := (hFval.2.2.1 h1 rfl).2 (Fin.init z₁) hz₁_B1
                  (Ioi_mem_nhds (by simpa using hy₂_mem.2.2 h1 rfl))
                rw [Filter.mem_map, mem_nhdsWithin] at hpre
                obtain ⟨W, hWo, hxW, hWsub⟩ := hpre
                exact ⟨W, hWo, hxW, fun x hx h' hh' ↦ by cases hh'; exact hWsub hx⟩
            obtain ⟨Wlo, hWlo_o, hxWlo, hWlo_sub⟩ := hWlo
            obtain ⟨Whi, hWhi_o, hxWhi, hWhi_sub⟩ := hWhi
            obtain ⟨B2, hB2_val, hB2_sub, _, hB2_dim⟩ :=
              RawCell.exists_cell_subset_open_inter hFval.1 (hWlo_o.inter hWhi_o)
                ⟨hxWlo, hxWhi⟩ hz₁_B1
            let Box := RawCell.band B2 (some fun _ ↦ y₁) (some fun _ ↦ y₂)
            have hBox_val : Box.IsValid L :=
              ⟨hB2_val,
               fun g hg ↦ by cases hg; exact ⟨definableFn_const L (RawCell.definable hB2_val) y₁, continuousOn_const⟩,
               fun h hh ↦ by cases hh; exact ⟨definableFn_const L (RawCell.definable hB2_val) y₂, continuousOn_const⟩,
               fun g h hg hh _ _ ↦ by cases hg; cases hh; exact hy₁₂⟩
            have hBox_sub_F : Box.carrier ⊆ (RawCell.band B1 lo1 hi1).carrier := by
              intro w hw
              have hw0 := hB2_sub hw.1
              have hwl1 : y₁ < w (Fin.last m) := hw.2.1 _ rfl
              have hwl2 : w (Fin.last m) < y₂ := hw.2.2 _ rfl
              exact ⟨hw0.2,
                fun g hg ↦ (hWlo_sub (Fin.init w) ⟨hw0.1.1, hw0.2⟩ g hg).trans hwl1,
                fun h hh ↦ hwl2.trans (hWhi_sub (Fin.init w) ⟨hw0.1.2, hw0.2⟩ h hh)⟩
            -- Define `W := { (x, y) ∈ Box | ContinuousWithinAt (fun x' ↦ f (Fin.snoc x' y)) B2.carrier x }`.
            let W : Set (Fin (m + 1) → M) :=
              { z | z ∈ Box.carrier ∧
                ContinuousWithinAt (fun x' ↦ f (Fin.snoc x' (z (Fin.last m)))) B2.carrier (Fin.init z) }
            have hW_def : (Set.univ : Set M).Definable L W := by
              -- Direct first-order definition of horizontal continuity on `B2` (mirroring `definable_continuousWithinAt`).
              let α0 := Fin (m + 1)               -- z = (x, y)
              let α1 := α0 ⊕ Fin 2                -- (z, p, q)
              let α2 := α1 ⊕ (Fin m ⊕ Fin m)      -- (z, p, q, a, b)
              let α3 := α2 ⊕ Fin m                -- (z, p, q, a, b, x')
              have hB2_def := (RawCell.definable hB2_val)
              have hBox_def := (RawCell.definable hBox_val)
              have hMBox : ∀ {β : Type} (a x b : Fin m → β),
                  (Set.univ : Set M).Definable L
                    { v : β → M | ∀ i : Fin m, v (a i) < v (x i) ∧ v (x i) < v (b i) } := by
                intro β a x b
                have hstep : ∀ s : Finset (Fin m), (Set.univ : Set M).Definable L
                    (⋂ i ∈ s, { v : β → M | v (a i) < v (x i) ∧ v (x i) < v (b i) }) := by
                  intro s
                  induction s using Finset.induction_on with
                  | empty => simp
                  | @insert i t _ ih =>
                    simp only [Finset.set_biInter_insert]
                    exact ((definable_lt L (M := M) (a i) (x i)).inter
                      (definable_lt L (M := M) (x i) (b i))).inter ih
                convert hstep Finset.univ using 1
                ext v; simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_ofPred_eq]
              have hx'_hyp : (Set.univ : Set M).Definable L
                  { v : α3 → M |
                    (∀ i : Fin m, v (Sum.inl (Sum.inr (Sum.inl i))) < v (Sum.inr i) ∧
                      v (Sum.inr i) < v (Sum.inl (Sum.inr (Sum.inr i)))) ∧
                    v ∘ Sum.inr ∈ B2.carrier } :=
                (hMBox (fun i ↦ Sum.inl (Sum.inr (Sum.inl i))) Sum.inr
                  (fun i ↦ Sum.inl (Sum.inr (Sum.inr i)))).inter (hB2_def.preimage_comp Sum.inr)
              let coords_x'y : Fin (m + 1) → α3 ⊕ Unit :=
                Fin.snoc (fun i ↦ Sum.inl (Sum.inr i))
                  (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Fin.last m)))))
              have hfx'_pq : (Set.univ : Set M).Definable L
                  { v : α3 → M |
                    Fin.snoc (v ∘ Sum.inr) (v (Sum.inl (Sum.inl (Sum.inl (Fin.last m))))) ∈ E.carrier ∧
                    v (Sum.inl (Sum.inl (Sum.inr 0))) <
                      f (Fin.snoc (v ∘ Sum.inr) (v (Sum.inl (Sum.inl (Sum.inl (Fin.last m)))))) ∧
                    f (Fin.snoc (v ∘ Sum.inr) (v (Sum.inl (Sum.inl (Sum.inl (Fin.last m)))))) <
                      v (Sum.inl (Sum.inl (Sum.inr 1))) } := by
                have hg := hf.definable_graph_coords (α := α3 ⊕ Unit) coords_x'y (Sum.inr ())
                have h1 := definable_lt L (M := M) (α := α3 ⊕ Unit)
                  (Sum.inl (Sum.inl (Sum.inl (Sum.inr 0)))) (Sum.inr ())
                have h2 := definable_lt L (M := M) (α := α3 ⊕ Unit)
                  (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl (Sum.inr 1))))
                have h := definable_exists (hg.inter (h1.inter h2))
                convert h using 1
                ext v
                simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
                have hcomp : ∀ u : Unit → M, Sum.elim v u ∘ coords_x'y =
                    Fin.snoc (v ∘ Sum.inr) (v (Sum.inl (Sum.inl (Sum.inl (Fin.last m))))) := by
                  intro u; funext i; refine Fin.lastCases ?_ ?_ i <;> simp [coords_x'y]
                simp only [hcomp, Sum.elim_inl, Sum.elim_inr]
                exact ⟨fun ⟨hE', hp, hq⟩ ↦ ⟨fun _ ↦ f _, ⟨hE', rfl⟩, hp, hq⟩,
                  fun ⟨u, ⟨hE', hu⟩, hp, hq⟩ ↦ ⟨hE', hu.symm ▸ hp, hu.symm ▸ hq⟩⟩
              have hAll_x' := definable_forall (definable_imp hx'_hyp hfx'_pq)
              have hab_x := hMBox (β := α2) (fun i ↦ Sum.inr (Sum.inl i))
                (fun i ↦ Sum.inl (Sum.inl i.castSucc)) (fun i ↦ Sum.inr (Sum.inr i))
              have hEx_ab := definable_exists (hab_x.inter hAll_x')
              have hfz_pq : (Set.univ : Set M).Definable L
                  { v : α1 → M | v ∘ Sum.inl ∈ E.carrier ∧
                    v (Sum.inr 0) < f (v ∘ Sum.inl) ∧ f (v ∘ Sum.inl) < v (Sum.inr 1) } := by
                have hg := hf.definable_graph_coords (α := α1 ⊕ Unit)
                  (fun i ↦ Sum.inl (Sum.inl i)) (Sum.inr ())
                have h1 := definable_lt L (M := M) (α := α1 ⊕ Unit) (Sum.inl (Sum.inr 0)) (Sum.inr ())
                have h2 := definable_lt L (M := M) (α := α1 ⊕ Unit) (Sum.inr ()) (Sum.inl (Sum.inr 1))
                have h := definable_exists (hg.inter (h1.inter h2))
                convert h using 1
                ext v
                simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
                have hcomp : ∀ u : Unit → M, Sum.elim v u ∘ (fun i : Fin (m + 1) ↦ Sum.inl (Sum.inl i)) =
                    v ∘ Sum.inl := fun u ↦ by funext i; rfl
                simp only [hcomp, Sum.elim_inl, Sum.elim_inr]
                exact ⟨fun ⟨hE', hp, hq⟩ ↦ ⟨fun _ ↦ f _, ⟨hE', rfl⟩, hp, hq⟩,
                  fun ⟨u, ⟨hE', hu⟩, hp, hq⟩ ↦ ⟨hE', hu.symm ▸ hp, hu.symm ▸ hq⟩⟩
              have hAll_pq := definable_forall (definable_imp hfz_pq hEx_ab)
              convert hBox_def.inter hAll_pq using 1
              ext z
              simp only [W, Set.mem_inter_iff, Set.mem_ofPred_eq]
              have hcomp1 : ∀ pq : Fin 2 → M, Sum.elim z pq ∘ Sum.inl = z :=
                fun pq ↦ by funext i; rfl
              constructor
              · rintro ⟨hzBox, hcont⟩
                refine ⟨hzBox, fun pq ⟨_, hp, hq⟩ ↦ ?_⟩
                simp only [hcomp1, Sum.elim_inr] at hp hq
                have hfz_eq : f (Fin.snoc (Fin.init z) (z (Fin.last m))) = f z := by
                  rw [Fin.snoc_init_self]
                have hpre := hcont (Ioo_mem_nhds (hfz_eq.symm ▸ hp) (hfz_eq.symm ▸ hq))
                rw [Filter.mem_map, mem_nhdsWithin] at hpre
                obtain ⟨U, hUo, hxU, hUsub⟩ := hpre
                have hxInt : Fin.init z ∈ interior U := by rwa [hUo.interior_eq]
                obtain ⟨a, b, hab, hbox⟩ := (mem_interior_iff_ordered_box U (Fin.init z)).mp hxInt
                refine ⟨Sum.elim a b, hab, fun x' ⟨hx'box, hx'B2⟩ ↦ ?_⟩
                have hx'_comp : Sum.elim (Sum.elim (Sum.elim z pq) (Sum.elim a b)) x' ∘ Sum.inr = x' := by
                  funext i; rfl
                have hx'box' : ∀ i : Fin m, a i < x' i ∧ x' i < b i := hx'box
                have hx'B2' : x' ∈ B2.carrier := by rwa [hx'_comp] at hx'B2
                have hfx' := hUsub ⟨hbox x' hx'box', hx'B2'⟩
                have hx'y_E : Fin.snoc x' (z (Fin.last m)) ∈ E.carrier :=
                  hFE (hBox_sub_F ⟨by simpa using hx'B2',
                    fun g hg ↦ by cases hg; simpa using hzBox.2.1 _ rfl,
                    fun h hh ↦ by cases hh; simpa using hzBox.2.2 _ rfl⟩)
                show Fin.snoc (Sum.elim (Sum.elim (Sum.elim z pq) (Sum.elim a b)) x' ∘ Sum.inr)
                    (z (Fin.last m)) ∈ E.carrier ∧
                  pq 0 < f (Fin.snoc (Sum.elim (Sum.elim (Sum.elim z pq) (Sum.elim a b)) x' ∘ Sum.inr)
                    (z (Fin.last m))) ∧
                  f (Fin.snoc (Sum.elim (Sum.elim (Sum.elim z pq) (Sum.elim a b)) x' ∘ Sum.inr)
                    (z (Fin.last m))) < pq 1
                rw [hx'_comp]
                exact ⟨hx'y_E, hfx'.1, hfx'.2⟩
              · rintro ⟨hzBox, hfo⟩
                refine ⟨hzBox, ?_⟩
                rw [ContinuousWithinAt, tendsto_order]
                have hfz_eq : f (Fin.snoc (Fin.init z) (z (Fin.last m))) = f z := by
                  rw [Fin.snoc_init_self]
                have hzE : z ∈ E.carrier := hFE (hBox_sub_F hzBox)
                constructor
                · intro p hp
                  rw [hfz_eq] at hp
                  obtain ⟨q, hq⟩ := exists_gt (f z)
                  obtain ⟨ab, hab, hall⟩ := hfo ![p, q]
                    (by simpa only [hcomp1, Sum.elim_inl, Sum.elim_inr] using ⟨hzE, hp, hq⟩)
                  have hab' : ∀ i : Fin m, ab (Sum.inl i) < Fin.init z i ∧
                      Fin.init z i < ab (Sum.inr i) := hab
                  let boxSet : Set (Fin m → M) :=
                    Set.univ.pi fun i ↦ Ioo (ab (Sum.inl i)) (ab (Sum.inr i))
                  have hbox_open : IsOpen boxSet := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
                  have hx_box : Fin.init z ∈ boxSet := fun i _ ↦ hab' i
                  refine Filter.mem_of_superset
                    (mem_nhdsWithin.2 ⟨boxSet, hbox_open, hx_box, Subset.rfl⟩) ?_
                  rintro x' ⟨hx'box, hx'B2⟩
                  have hx'_res := hall x' ⟨fun i ↦ hx'box i trivial, hx'B2⟩
                  have hx'_comp : Sum.elim (Sum.elim (Sum.elim z ![p, q]) ab) x' ∘ Sum.inr = x' := by
                    funext i; rfl
                  have hres : p < f (Fin.snoc x' (z (Fin.last m))) ∧
                      f (Fin.snoc x' (z (Fin.last m))) < q := by
                    have h1 : Fin.snoc (Sum.elim (Sum.elim (Sum.elim z ![p, q]) ab) x' ∘ Sum.inr)
                        (z (Fin.last m)) ∈ E.carrier ∧
                      p < f (Fin.snoc (Sum.elim (Sum.elim (Sum.elim z ![p, q]) ab) x' ∘ Sum.inr)
                        (z (Fin.last m))) ∧
                      f (Fin.snoc (Sum.elim (Sum.elim (Sum.elim z ![p, q]) ab) x' ∘ Sum.inr)
                        (z (Fin.last m))) < q := hx'_res
                    rw [hx'_comp] at h1
                    exact h1.2
                  exact hres.1
                · intro q hq
                  rw [hfz_eq] at hq
                  obtain ⟨p, hp⟩ := exists_lt (f z)
                  obtain ⟨ab, hab, hall⟩ := hfo ![p, q]
                    (by simpa only [hcomp1, Sum.elim_inl, Sum.elim_inr] using ⟨hzE, hp, hq⟩)
                  have hab' : ∀ i : Fin m, ab (Sum.inl i) < Fin.init z i ∧
                      Fin.init z i < ab (Sum.inr i) := hab
                  let boxSet : Set (Fin m → M) :=
                    Set.univ.pi fun i ↦ Ioo (ab (Sum.inl i)) (ab (Sum.inr i))
                  have hbox_open : IsOpen boxSet := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
                  have hx_box : Fin.init z ∈ boxSet := fun i _ ↦ hab' i
                  refine Filter.mem_of_superset
                    (mem_nhdsWithin.2 ⟨boxSet, hbox_open, hx_box, Subset.rfl⟩) ?_
                  rintro x' ⟨hx'box, hx'B2⟩
                  have hx'_res := hall x' ⟨fun i ↦ hx'box i trivial, hx'B2⟩
                  have hx'_comp : Sum.elim (Sum.elim (Sum.elim z ![p, q]) ab) x' ∘ Sum.inr = x' := by
                    funext i; rfl
                  have hres : p < f (Fin.snoc x' (z (Fin.last m))) ∧
                      f (Fin.snoc x' (z (Fin.last m))) < q := by
                    have h1 : Fin.snoc (Sum.elim (Sum.elim (Sum.elim z ![p, q]) ab) x' ∘ Sum.inr)
                        (z (Fin.last m)) ∈ E.carrier ∧
                      p < f (Fin.snoc (Sum.elim (Sum.elim (Sum.elim z ![p, q]) ab) x' ∘ Sum.inr)
                        (z (Fin.last m))) ∧
                      f (Fin.snoc (Sum.elim (Sum.elim (Sum.elim z ![p, q]) ab) x' ∘ Sum.inr)
                        (z (Fin.last m))) < q := hx'_res
                    rw [hx'_comp] at h1
                    exact h1.2
                  exact hres.2
            -- Apply `(I_{m+1})` to `{Box.carrier, W}` and `(I_m)` to `{B2.carrier} ∪ {c.base.carrier}`.
            obtain ⟨𝒟W, h𝒟W⟩ := hI1 {Box.carrier, W} (fun S hS ↦ by
              rcases Finset.mem_insert.mp hS with rfl | hS'
              · exact (RawCell.definable hBox_val)
              · rw [Finset.mem_singleton.mp hS']; exact hW_def)
            let baseFam : Finset (Set (Fin m → M)) :=
              insert B2.carrier (𝒟W.cells.image fun c ↦ c.base.carrier)
            obtain ⟨𝒟B3, h𝒟B3⟩ := hIm baseFam (fun S hS ↦ by
              rcases Finset.mem_insert.mp hS with rfl | hS'
              · exact (RawCell.definable hB2_val)
              · rcases Finset.mem_image.mp hS' with ⟨c, hc, rfl⟩
                exact (RawCell.definable (𝒟W.valid c hc).base))
            -- Pick `B3 ∈ 𝒟B3.cells` contained in `B2.carrier` with `B3.dim = B2.dim`.
            have hB2_cov : B2.carrier ⊆ ⋃ c ∈ 𝒟B3.cells.filter (fun c ↦ c.carrier ⊆ B2.carrier),
                c.carrier := by
              intro x hx
              obtain ⟨c, hc, hxc⟩ := 𝒟B3.cover x
              have hcSub : c.carrier ⊆ B2.carrier := by
                rcases h𝒟B3 B2.carrier (Finset.mem_insert_self _ _) c hc with hsub | hdisj
                · exact hsub
                · exact (Set.disjoint_left.mp hdisj hxc hx).elim
              exact mem_iUnion₂.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hcSub⟩, hxc⟩
            obtain ⟨B3, hB3f, hB3dim_ge⟩ := RawCell.subset_finite_union_exists_dim_ge hB2_val
              (fun c hc ↦ 𝒟B3.valid c (Finset.mem_filter.mp hc).1) hB2_cov
            rcases Finset.mem_filter.mp hB3f with ⟨hB3mem, hB3sub⟩
            have hB3val := 𝒟B3.valid B3 hB3mem
            have hB3dim : B3.dim = B2.dim :=
              le_antisymm (RawCell.dim_le_of_subset hB3val hB2_val hB3sub) hB3dim_ge
            -- Claim: some BAND cell `c ∈ 𝒟W.cells` contained in `W` meets `B3 × Ioo y₁ y₂`!
            have hWinBand : ∃ (bc : RawCell M m) (loc hic : Option ((Fin m → M) → M)),
                RawCell.band bc loc hic ∈ 𝒟W.cells ∧
                (RawCell.band bc loc hic).carrier ⊆ W ∧
                B3.carrier ⊆ bc.carrier ∧
                ∃ z0 : Fin (m + 1) → M, z0 ∈ (RawCell.band bc loc hic).carrier ∧
                  Fin.init z0 ∈ B3.carrier ∧ z0 (Fin.last m) ∈ Ioo y₁ y₂ := by
              by_contra hNoBand
              push Not at hNoBand
              -- Every cell `c ∈ 𝒟W.cells` contained in `W` that meets `B3 × Ioo y₁ y₂` must be a graph cell!
              let graphW : Finset (RawCell M (m + 1)) :=
                𝒟W.cells.filter fun c ↦ c.carrier ⊆ W ∧
                  ∃ z0, z0 ∈ c.carrier ∧ Fin.init z0 ∈ B3.carrier ∧ z0 (Fin.last m) ∈ Ioo y₁ y₂
              obtain ⟨x0, hx0_B3⟩ := (RawCell.nonempty hB3val)
              -- Extract the single value of each `c ∈ graphW` at `x0`.
              have hval_graph : ∀ c ∈ graphW, ∃ (bc : RawCell M m) (hcFn : (Fin m → M) → M),
                  c = RawCell.graph bc hcFn ∧ B3.carrier ⊆ bc.carrier ∧ ContinuousOn hcFn B3.carrier := by
                intro c hc
                rcases Finset.mem_filter.mp hc with ⟨hc𝒟, hcW, z0, hz0c, hz0B3, hz0I⟩
                have hcB3 : B3.carrier ⊆ c.base.carrier := by
                  have hmem : c.base.carrier ∈ baseFam :=
                    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc𝒟)
                  rcases h𝒟B3 c.base.carrier hmem B3 hB3mem with hsub | hdisj
                  · exact hsub
                  · exact (Set.disjoint_left.mp hdisj hz0B3 (RawCell.mem_base_of_mem hz0c)).elim
                cases c with
                | band bc loc hic =>
                  exact (hNoBand bc loc hic hc𝒟 hcW hcB3 z0 hz0c hz0B3 hz0I).elim
                | graph bc hcFn =>
                  exact ⟨bc, hcFn, rfl, hcB3, (𝒟W.valid _ hc𝒟).2.2.mono hcB3⟩
              -- Pick `y0 ∈ Ioo y₁ y₂` avoiding the finite set of values `{ hcFn x0 | c ∈ graphW }`.
              let badVals : Finset M := graphW.attach.image fun c ↦
                (hval_graph c.1 c.2).choose_spec.choose x0
              have hgood_ne : (Ioo y₁ y₂ \ (badVals : Set M)).Nonempty := by
                by_contra hemp
                rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
                exact ioo_infinite hy₁₂ (badVals.finite_toSet.subset hemp)
              obtain ⟨y0, hy0I, hy0_not⟩ := hgood_ne
              -- Shrink to an open neighborhood `V` of `x0` where every `hcFn x ≠ y0` for `x ∈ V ∩ B3`.
              have hAvoid : ∀ c : graphW, ∃ V : Set (Fin m → M), IsOpen V ∧ x0 ∈ V ∧
                  ∀ x ∈ V ∩ B3.carrier, Fin.snoc x y0 ∉ c.1.carrier := by
                intro c
                let bc := (hval_graph c.1 c.2).choose
                let hcFn := (hval_graph c.1 c.2).choose_spec.choose
                have hspec := (hval_graph c.1 c.2).choose_spec.choose_spec
                have hne : hcFn x0 ≠ y0 := fun heq ↦
                  hy0_not (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨c, Finset.mem_attach _ _, heq⟩))
                have hpre := hspec.2.2 x0 hx0_B3 (isOpen_ne.mem_nhds hne)
                rw [Filter.mem_map, mem_nhdsWithin] at hpre
                obtain ⟨V, hVo, hxV, hVsub⟩ := hpre
                refine ⟨V, hVo, hxV, fun x hx hmem ↦ ?_⟩
                rw [hspec.1] at hmem
                simp only [RawCell.carrier, Fin.init_snoc, Fin.snoc_last, Set.mem_ofPred_eq] at hmem
                exact hVsub hx hmem.2.symm
              choose Vc hVc_o hVc_x0 hVc_avoid using hAvoid
              let V : Set (Fin m → M) := ⋂ c ∈ graphW.attach, Vc c
              have hV_o : IsOpen V := isOpen_biInter_finset fun c _ ↦ hVc_o c
              have hx0_V : x0 ∈ V := mem_iInter₂.mpr fun c _ ↦ hVc_x0 c
              -- Every `x ∈ V ∩ B3` has `(x, y0) ∉ W`!
              have hV_disj_W : ∀ x ∈ V ∩ B3.carrier, Fin.snoc x y0 ∉ W := by
                intro x hx hmemW
                obtain ⟨c, hc𝒟, hxc⟩ := 𝒟W.cover (Fin.snoc x y0)
                have hcW : c.carrier ⊆ W := by
                  rcases h𝒟W W (by simp) c hc𝒟 with hsub | hdisj
                  · exact hsub
                  · exact (Set.disjoint_left.mp hdisj hxc hmemW).elim
                have hcg : c ∈ graphW := Finset.mem_filter.mpr
                  ⟨hc𝒟, hcW, Fin.snoc x y0, hxc, by simpa using hx.2, by simpa using hy0I⟩
                exact hVc_avoid ⟨c, hcg⟩ x ⟨mem_iInter₂.mp hx.1 ⟨c, hcg⟩ (Finset.mem_attach _ _), hx.2⟩ hxc
              -- On the other hand, `V ∩ B3` contains a valid cell `B4` of dim `B3.dim = B2.dim`!
              obtain ⟨B4, hB4_val, hB4_sub, _, hB4_dim⟩ :=
                RawCell.exists_cell_subset_open_inter hB3val hV_o hx0_V hx0_B3
              -- Apply `(II_m)` to `B4` and `x ↦ f (Fin.snoc x y0)`!
              have hfy0_def : DefinableFn L B4.carrier (fun x ↦ f (Fin.snoc x y0)) := by
                have h1 := hf.definable_graph_coords (α := Fin (m + 1) ⊕ Unit)
                  (Fin.snoc (fun i ↦ Sum.inl i.castSucc) (Sum.inr ())) (Sum.inl (Fin.last m))
                have h2 := definable_eq_const L (M := M) (α := Fin (m + 1) ⊕ Unit) (Sum.inr ()) y0
                have h3 := definable_preimage_init (RawCell.definable hB4_val)
                have hEx := definable_exists (h1.inter h2)
                refine definableFn_of_definable (h3.inter hEx) fun z ↦ ?_
                simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
                have hc : ∀ u : Unit → M,
                    Sum.elim z u ∘ Fin.snoc (fun i : Fin m ↦ Sum.inl i.castSucc) (Sum.inr ()) =
                    Fin.snoc (Fin.init z) (u ()) := by
                  intro u; funext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.init]
                simp only [hc, Sum.elim_inl, Sum.elim_inr]
                constructor
                · rintro ⟨hzB4, hfz⟩
                  have hzE : Fin.snoc (Fin.init z) y0 ∈ E.carrier :=
                    hFE (hBox_sub_F ⟨by simpa using hB3sub (hB4_sub hzB4).2,
                      fun g hg ↦ by cases hg; simpa using hy0I.1,
                      fun h hh ↦ by cases hh; simpa using hy0I.2⟩)
                  exact ⟨hzB4, fun _ ↦ y0, ⟨hzE, hfz⟩, rfl⟩
                · rintro ⟨hzB4, u, ⟨_, hfu⟩, huy⟩
                  exact ⟨hzB4, huy ▸ hfu⟩
              obtain ⟨𝒟4, h𝒟4_comp, h𝒟4_cont⟩ := hIIm B4.carrier (fun x ↦ f (Fin.snoc x y0))
                (RawCell.definable hB4_val) hfy0_def
              have hB4_cov : B4.carrier ⊆ ⋃ c ∈ 𝒟4.cells.filter (fun c ↦ c.carrier ⊆ B4.carrier),
                  c.carrier := by
                intro x hx
                obtain ⟨c, hc, hxc⟩ := 𝒟4.cover x
                have hcSub : c.carrier ⊆ B4.carrier := by
                  rcases h𝒟4_comp c hc with hsub | hdisj
                  · exact hsub
                  · exact (Set.disjoint_left.mp hdisj hxc hx).elim
                exact mem_iUnion₂.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hcSub⟩, hxc⟩
              obtain ⟨B5, hB5f, hB5dim_ge⟩ := RawCell.subset_finite_union_exists_dim_ge hB4_val
                (fun c hc ↦ 𝒟4.valid c (Finset.mem_filter.mp hc).1) hB4_cov
              rcases Finset.mem_filter.mp hB5f with ⟨hB5mem, hB5sub⟩
              have hB5val := 𝒟4.valid B5 hB5mem
              have hB5_B2 : B5.carrier ⊆ B2.carrier := fun x hx ↦ hB3sub (hB4_sub (hB5sub hx)).2
              have hB5_dim : B5.dim = B2.dim :=
                le_antisymm (RawCell.dim_le_of_subset hB5val hB2_val hB5_B2) (by omega)
              obtain ⟨UB5, hUB5_o, hUB5_eq⟩ :=
                RawCell.isOpen_in_of_subset_of_dim_eq hB5val hB2_val hB5_B2 hB5_dim
              obtain ⟨x5, hx5⟩ := (RawCell.nonempty hB5val)
              have hx5_W : Fin.snoc x5 y0 ∈ W := by
                refine ⟨⟨by simpa using hB5_B2 hx5,
                  fun g hg ↦ by cases hg; simpa using hy0I.1,
                  fun h hh ↦ by cases hh; simpa using hy0I.2⟩, ?_⟩
                simp only [Fin.init_snoc, Fin.snoc_last]
                have hcont5 := h𝒟4_cont B5 hB5mem hB5sub x5 hx5
                have hnhds_eq : nhdsWithin x5 B5.carrier = nhdsWithin x5 B2.carrier := by
                  rw [hUB5_eq, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hUB5_o.mem_nhds (hUB5_eq ▸ hx5).1))]
                rwa [ContinuousWithinAt, ← hnhds_eq]
              exact hV_disj_W x5 (hB4_sub (hB5sub hx5)) hx5_W
            -- Now use the winning band cell `c = band bc loc hic ⊆ W` to get a point of joint continuity in `F`!
            obtain ⟨bc, loc, hic, hc𝒟, hcW, hB3_bc, z0, hz0c, hz0B3, hz0I⟩ := hWinBand
            have hcval := 𝒟W.valid _ hc𝒟
            let x0 := Fin.init z0
            let y0 := z0 (Fin.last m)
            have hz0_F : z0 ∈ (RawCell.band B1 lo1 hi1).carrier := hBox_sub_F (hcW hz0c).1
            have hz0_E : z0 ∈ E.carrier := hFE hz0_F
            -- Show `ContinuousWithinAt f F.carrier z0` by sandwiching!
            have hCont_F : ContinuousWithinAt f (RawCell.band B1 lo1 hi1).carrier z0 := by
              -- First note `B3` is relatively open in `B1` (`B3 ⊆ B2 ⊆ B1` and `B3.dim = B1.dim`).
              have hB3_B1 : B3.carrier ⊆ B1.carrier := fun x hx ↦ (hB2_sub (hB3sub hx)).2
              obtain ⟨UB3, hUB3_o, hUB3_eq⟩ :=
                RawCell.isOpen_in_of_subset_of_dim_eq hB3val hFval.1 hB3_B1 (hB3dim.trans hB2_dim)
              -- Also `B2` is relatively open in `B1`.
              have hB2_B1 : B2.carrier ⊆ B1.carrier := fun x hx ↦ (hB2_sub hx).2
              obtain ⟨UB2, hUB2_o, hUB2_eq⟩ :=
                RawCell.isOpen_in_of_subset_of_dim_eq hB2_val hFval.1 hB2_B1 hB2_dim
              have hfib := hMono x0 (hB1_sub hz0_F.1)
              have hy0_Ix : y0 ∈ { y : M | Fin.snoc x0 y ∈ E.carrier } := by
                show Fin.snoc (Fin.init z0) (z0 (Fin.last m)) ∈ E.carrier
                rwa [Fin.snoc_init_self]
              have hy0_fz : f (Fin.snoc x0 y0) = f z0 := by
                change f (Fin.snoc (Fin.init z0) (z0 (Fin.last m))) = f z0
                rw [Fin.snoc_init_self]
              -- Pick `w < y0 < u` inside `c_{x0} ∩ Ioo y₁ y₂` for any given `p < f z0 < q`!
              have hPick : ∀ p q : M, p < f z0 → f z0 < q →
                  ∃ w u : M, w < y0 ∧ y0 < u ∧
                    Fin.snoc x0 w ∈ (RawCell.band bc loc hic).carrier ∧
                    Fin.snoc x0 u ∈ (RawCell.band bc loc hic).carrier ∧
                    p < f (Fin.snoc x0 w) ∧ f (Fin.snoc x0 w) < q ∧
                    p < f (Fin.snoc x0 u) ∧ f (Fin.snoc x0 u) < q := by
                intro p q hp hq
                have hpre := hfib.1 y0 hy0_Ix (Ioo_mem_nhds (hy0_fz.symm ▸ hp) (hy0_fz.symm ▸ hq))
                rw [Filter.mem_map, mem_nhdsWithin] at hpre
                obtain ⟨J, hJo, hy0J, hJsub⟩ := hpre
                obtain ⟨aJ, bJ, hyJ, hJbox⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJo.mem_nhds hy0J)
                have hlo_b : ∃ a0 < y0, aJ < a0 ∧ y₁ < a0 ∧ ∀ g, loc = some g → g x0 < a0 := by
                  cases loc with
                  | none =>
                    obtain ⟨a0, ha1, ha2⟩ := exists_between (max_lt hyJ.1 hz0I.1)
                    exact ⟨a0, ha2, lt_of_le_of_lt (le_max_left _ _) ha1,
                      lt_of_le_of_lt (le_max_right _ _) ha1, fun _ h ↦ by cases h⟩
                  | some g =>
                    obtain ⟨a0, ha1, ha2⟩ :=
                      exists_between (max_lt (max_lt hyJ.1 hz0I.1) (hz0c.2.1 g rfl))
                    exact ⟨a0, ha2,
                      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) ha1,
                      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) ha1,
                      fun g' hg' ↦ by cases hg'; exact lt_of_le_of_lt (le_max_right _ _) ha1⟩
                have hhi_b : ∃ b0 > y0, b0 < bJ ∧ b0 < y₂ ∧ ∀ h, hic = some h → b0 < h x0 := by
                  cases hic with
                  | none =>
                    obtain ⟨b0, hb1, hb2⟩ := exists_between (lt_min hyJ.2 hz0I.2)
                    exact ⟨b0, hb1, lt_of_lt_of_le hb2 (min_le_left _ _),
                      lt_of_lt_of_le hb2 (min_le_right _ _), fun _ h ↦ by cases h⟩
                  | some h =>
                    obtain ⟨b0, hb1, hb2⟩ :=
                      exists_between (lt_min (lt_min hyJ.2 hz0I.2) (hz0c.2.2 h rfl))
                    exact ⟨b0, hb1,
                      lt_of_lt_of_le hb2 ((min_le_left _ _).trans (min_le_left _ _)),
                      lt_of_lt_of_le hb2 ((min_le_left _ _).trans (min_le_right _ _)),
                      fun h' hh' ↦ by cases hh'; exact lt_of_lt_of_le hb2 (min_le_right _ _)⟩
                obtain ⟨w, hwy, haJw, hy1w, hlocw⟩ := hlo_b
                obtain ⟨u, hyu, hubJ, huy2, hhicw⟩ := hhi_b
                have hw_c : Fin.snoc x0 w ∈ (RawCell.band bc loc hic).carrier :=
                  ⟨by simpa using hz0c.1,
                   fun g hg ↦ by simpa using hlocw g hg,
                   fun h hh ↦ by simpa using hwy.trans (hz0c.2.2 h hh)⟩
                have hu_c : Fin.snoc x0 u ∈ (RawCell.band bc loc hic).carrier :=
                  ⟨by simpa using hz0c.1,
                   fun g hg ↦ by simpa using (hz0c.2.1 g hg).trans hyu,
                   fun h hh ↦ by simpa using hhicw h hh⟩
                have hfw := hJsub ⟨hJbox ⟨haJw, hwy.trans hyJ.2⟩, hFE (hBox_sub_F (hcW hw_c).1)⟩
                have hfu := hJsub ⟨hJbox ⟨hyJ.1.trans hyu, hubJ⟩, hFE (hBox_sub_F (hcW hu_c).1)⟩
                exact ⟨w, u, hwy, hyu, hw_c, hu_c, hfw.1, hfw.2, hfu.1, hfu.2⟩
              -- Prove `Tendsto f (nhdsWithin z0 F.carrier) (nhds (f z0))`!
              rw [ContinuousWithinAt, tendsto_order]
              have hinit_cont : Continuous (Fin.init : (Fin (m + 1) → M) → (Fin m → M)) :=
                continuous_pi fun i ↦ continuous_apply i.castSucc
              have hlast_cont : Continuous (fun z : Fin (m + 1) → M ↦ z (Fin.last m)) :=
                continuous_apply (Fin.last m)
              -- Common sandwich helper for both bounds `p < f z0` and `f z0 < q`!
              have hSandwich : ∀ p q : M, p < f z0 → f z0 < q →
                  ∀ᶠ z in nhdsWithin z0 (RawCell.band B1 lo1 hi1).carrier, p < f z ∧ f z < q := by
                intro p q hp hq
                obtain ⟨w, u, hwy, hyu, hw_c, hu_c, hpw, hwq, hpu, huq⟩ := hPick p q hp hq
                have hw_W := (hcW hw_c).2
                have hu_W := (hcW hu_c).2
                simp only [Fin.init_snoc, Fin.snoc_last] at hw_W hu_W
                have hpre_w := hw_W (Ioo_mem_nhds hpw hwq)
                have hpre_u := hu_W (Ioo_mem_nhds hpu huq)
                rw [Filter.mem_map, mem_nhdsWithin] at hpre_w hpre_u
                obtain ⟨Vw, hVwo, hxVw, hVw_sub⟩ := hpre_w
                obtain ⟨Vu, hVuo, hxVu, hVu_sub⟩ := hpre_u
                let V0 : Set (Fin m → M) := UB2 ∩ (Vw ∩ Vu)
                have hV0_o : IsOpen V0 := hUB2_o.inter (hVwo.inter hVuo)
                have hx0_V0 : x0 ∈ V0 := ⟨(hUB2_eq ▸ hB3sub hz0B3).1, hxVw, hxVu⟩
                let O : Set (Fin (m + 1) → M) :=
                  (Fin.init ⁻¹' V0) ∩ ((fun z ↦ z (Fin.last m)) ⁻¹' Ioo w u)
                have hO_o : IsOpen O :=
                  (hV0_o.preimage hinit_cont).inter (isOpen_Ioo.preimage hlast_cont)
                have hz0_O : z0 ∈ O := ⟨hx0_V0, hwy, hyu⟩
                refine Filter.mem_of_superset (mem_nhdsWithin.2 ⟨O, hO_o, hz0_O, Subset.rfl⟩) ?_
                rintro z ⟨⟨hzV0, hzw, hzu⟩, hzF⟩
                have hxB2 : Fin.init z ∈ B2.carrier := hUB2_eq.symm ▸ ⟨hzV0.1, hzF.1⟩
                have hfw_pq : f (Fin.snoc (Fin.init z) w) ∈ Ioo p q := hVw_sub ⟨hzV0.2.1, hxB2⟩
                have hfu_pq : f (Fin.snoc (Fin.init z) u) ∈ Ioo p q := hVu_sub ⟨hzV0.2.2, hxB2⟩
                have hw_in_E : Fin.snoc (Fin.init z) w ∈ E.carrier :=
                  hFE (hBox_sub_F ⟨by simpa using hxB2,
                    fun g hg ↦ by cases hg; simpa using (hcW hw_c).1.2.1 _ rfl,
                    fun h hh ↦ by cases hh; simpa using (hcW hw_c).1.2.2 _ rfl⟩)
                have hu_in_E : Fin.snoc (Fin.init z) u ∈ E.carrier :=
                  hFE (hBox_sub_F ⟨by simpa using hxB2,
                    fun g hg ↦ by cases hg; simpa using (hcW hu_c).1.2.1 _ rfl,
                    fun h hh ↦ by cases hh; simpa using (hcW hu_c).1.2.2 _ rfl⟩)
                have hz_in_E : Fin.snoc (Fin.init z) (z (Fin.last m)) ∈ E.carrier := by
                  rw [Fin.snoc_init_self]; exact hFE hzF
                have hmono_x := (hMono (Fin.init z) (hB1_sub hzF.1)).2
                have hfz_snoc : f (Fin.snoc (Fin.init z) (z (Fin.last m))) = f z := by
                  rw [Fin.snoc_init_self]
                cases sInc with
                | true =>
                  simp only [↓reduceIte] at hmono_x
                  have h1 : f (Fin.snoc (Fin.init z) w) < f z :=
                    hfz_snoc ▸ hmono_x hw_in_E hz_in_E hzw
                  have h2 : f z < f (Fin.snoc (Fin.init z) u) :=
                    hfz_snoc ▸ hmono_x hz_in_E hu_in_E hzu
                  exact ⟨hfw_pq.1.trans h1, h2.trans hfu_pq.2⟩
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hmono_x
                  have h1 : f z < f (Fin.snoc (Fin.init z) w) :=
                    hfz_snoc ▸ hmono_x hw_in_E hz_in_E hzw
                  have h2 : f (Fin.snoc (Fin.init z) u) < f z :=
                    hfz_snoc ▸ hmono_x hz_in_E hu_in_E hzu
                  exact ⟨hfu_pq.1.trans h2, h1.trans hfw_pq.2⟩
              constructor
              · intro p hp
                obtain ⟨q, hq⟩ := exists_gt (f z0)
                exact Filter.mem_of_superset (hSandwich p q hp hq) fun _ h ↦ h.1
              · intro q hq
                obtain ⟨p, hp⟩ := exists_lt (f z0)
                exact Filter.mem_of_superset (hSandwich p q hp hq) fun _ h ↦ h.2
            -- Since `F` is relatively open in `E`, `ContinuousWithinAt f F.carrier z0` implies
            -- `ContinuousWithinAt f E.carrier z0`, contradicting `z0 ∈ F ⊆ Bad`!
            have hnhds_eq : nhdsWithin z0 (RawCell.band B1 lo1 hi1).carrier = nhdsWithin z0 E.carrier := by
              rw [hUFE_eq, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hUFE_open.mem_nhds (hUFE_eq ▸ hz0_F).1))]
            have hCont_E : ContinuousWithinAt f E.carrier z0 := by
              rwa [ContinuousWithinAt, ← hnhds_eq]
            exact (hFBad hz0_F).2 hCont_E
          -- Now `B1.dim < B.dim ≤ d`, so apply the strong induction hypothesis `ih`!
          refine ih B1.dim (lt_of_lt_of_le hB1_lt hBdim) B1 lo1 hi1 le_rfl hFval
            (hf.restrict (RawCell.definable hFval) hFE) fun x hx ↦ ?_
          have hsub_fib : { y : M | Fin.snoc x y ∈ (RawCell.band B1 lo1 hi1).carrier } ⊆
              { y : M | Fin.snoc x y ∈ E.carrier } := fun y hy ↦ hFE hy
          have hmx := hMono x (hB1_sub hx)
          refine ⟨hmx.1.mono hsub_fib, ?_⟩
          cases sInc with
          | true => simpa using hmx.2.mono hsub_fib
          | false => simpa using hmx.2.mono hsub_fib
      · -- `Disjoint F Bad`: `f` is ALREADY continuous on `F`!
        refine ⟨𝒟0, fun c hc ↦ ?_, fun c hc hcSub ↦ ?_⟩
        · by_cases hEq : c = F
          · left; rw [hEq]
          · right; exact 𝒟0.disjoint c hc F hF0 hEq
        · intro z hz
          have hzE : z ∈ E.carrier := hFE (hcSub hz)
          have hnotBad : z ∉ Bad := Set.disjoint_left.mp hFDisj (hcSub hz)
          have hcontE : ContinuousWithinAt f E.carrier z := by
            by_contra hnc; exact hnotBad ⟨hzE, hnc⟩
          exact hcontE.mono (hcSub.trans hFE)
    -- Common refinement over all `F ∈ 𝒟0.cells` contained in `E.carrier`!
    obtain ⟨𝒟, h𝒟_E, h𝒟_dom, h𝒟_cont⟩ := cd_common_refinement hI1 {E.carrier}
      (fun S hS ↦ by rw [Finset.mem_singleton.mp hS]; exact (RawCell.definable hE))
      (𝒟0.cells.filter fun c ↦ c.carrier ⊆ E.carrier)
      RawCell.carrier (fun _ ↦ f)
      (fun F hF ↦ (RawCell.definable (𝒟0.valid F (Finset.mem_filter.mp hF).1)))
      hEach
    refine ⟨𝒟, h𝒟_E E.carrier (Finset.mem_singleton_self _), fun c hc hcSub ↦ ?_⟩
    obtain ⟨z, hz⟩ := (RawCell.nonempty (𝒟.valid c hc))
    obtain ⟨F, hF0, hzF⟩ := 𝒟0.cover z
    have hFE : F.carrier ⊆ E.carrier := by
      rcases h𝒟0 E.carrier (by simp) F hF0 with hsub | hdisj
      · exact hsub
      · exact (Set.disjoint_left.mp hdisj hzF (hcSub hz)).elim
    have hFf : F ∈ 𝒟0.cells.filter (fun c ↦ c.carrier ⊆ E.carrier) :=
      Finset.mem_filter.mpr ⟨hF0, hFE⟩
    have hcF : c.carrier ⊆ F.carrier := by
      rcases h𝒟_dom F hFf c hc with hsub | hdisj
      · exact hsub
      · exact (Set.disjoint_left.mp hdisj hz hzF).elim
    exact h𝒟_cont F hFf c hc hcF

/-- Helper: `CD_II` on any valid band cell `D = RawCell.band B lo hi` by decomposing into
fiberwise locally constant / locally continuous & strictly increasing / locally continuous &
strictly decreasing regions via `monotonicity_theorem`. -/
private theorem cd_step_II_band (hOM : IsOMinimalStructure L M)
    {m : ℕ} (hIm : CD_I L M m) (hIIm : CD_II L M m) (hI1 : CD_I L M (m + 1))
    {B : RawCell M m} {lo hi : Option ((Fin m → M) → M)}
    (hD : (RawCell.band B lo hi).IsValid L)
    {f : (Fin (m + 1) → M) → M} (hf : DefinableFn L (RawCell.band B lo hi).carrier f) :
    ∃ 𝒟 : CellDecomp L M (m + 1), 𝒟.CompatibleWith (RawCell.band B lo hi).carrier ∧
      ∀ c ∈ 𝒟.cells, c.carrier ⊆ (RawCell.band B lo hi).carrier → ContinuousOn f c.carrier := by
  classical
  let D := RawCell.band B lo hi
  have hD_def := (RawCell.definable hD)
  -- Define the 3 fiberwise monotonicity regions `R_const, R_inc, R_dec ⊆ D.carrier`.
  let R_const : Set (Fin (m + 1) → M) :=
    { z | z ∈ D.carrier ∧ ∃ u v : M, u < z (Fin.last m) ∧ z (Fin.last m) < v ∧
      (∀ t ∈ Ioo u v, Fin.snoc (Fin.init z) t ∈ D.carrier) ∧
      ∀ t₁ ∈ Ioo u v, ∀ t₂ ∈ Ioo u v, f (Fin.snoc (Fin.init z) t₁) = f (Fin.snoc (Fin.init z) t₂) }
  let R_inc : Set (Fin (m + 1) → M) :=
    { z | z ∈ D.carrier ∧ ∃ u v : M, u < z (Fin.last m) ∧ z (Fin.last m) < v ∧
      (∀ t ∈ Ioo u v, Fin.snoc (Fin.init z) t ∈ D.carrier) ∧
      ContinuousOn (fun t ↦ f (Fin.snoc (Fin.init z) t)) (Ioo u v) ∧
      StrictMonoOn (fun t ↦ f (Fin.snoc (Fin.init z) t)) (Ioo u v) }
  let R_dec : Set (Fin (m + 1) → M) :=
    { z | z ∈ D.carrier ∧ ∃ u v : M, u < z (Fin.last m) ∧ z (Fin.last m) < v ∧
      (∀ t ∈ Ioo u v, Fin.snoc (Fin.init z) t ∈ D.carrier) ∧
      ContinuousOn (fun t ↦ f (Fin.snoc (Fin.init z) t)) (Ioo u v) ∧
      StrictAntiOn (fun t ↦ f (Fin.snoc (Fin.init z) t)) (Ioo u v) }
  -- Helper: `(z, u, v) ↦ (Ioo u v ⊆ D_{init z}) ∧ ContinuousOn (f (init z, ·)) (Ioo u v)` is definable.
  have hSubUV_def : (Set.univ : Set M).Definable L
      { w : (Fin (m + 1) ⊕ Fin 2) → M |
        ∀ t : M, w (Sum.inr 0) < t ∧ t < w (Sum.inr 1) →
          Fin.snoc (w ∘ Sum.inl ∘ Fin.castSucc) t ∈ D.carrier } := by
    have h1 := (definable_lt L (M := M) (α := (Fin (m + 1) ⊕ Fin 2) ⊕ Unit)
      (Sum.inl (Sum.inr 0)) (Sum.inr ())).inter
      (definable_lt L (M := M) (α := (Fin (m + 1) ⊕ Fin 2) ⊕ Unit)
        (Sum.inr ()) (Sum.inl (Sum.inr 1)))
    let gD : Fin (m + 1) → (Fin (m + 1) ⊕ Fin 2) ⊕ Unit :=
      Fin.snoc (fun i ↦ Sum.inl (Sum.inl i.castSucc)) (Sum.inr ())
    have h2 := hD_def.preimage_comp gD
    have h := definable_forall (definable_imp h1 h2)
    convert h using 1; ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    have hgD : ∀ u : Unit → M, Sum.elim w u ∘ gD = Fin.snoc (w ∘ Sum.inl ∘ Fin.castSucc) (u ()) := by
      intro u; funext i; refine Fin.lastCases ?_ ?_ i <;> simp [gD]
    constructor
    · intro h' u hu
      have hu' : w (Sum.inr 0) < u () ∧ u () < w (Sum.inr 1) := hu
      show Sum.elim w u ∘ gD ∈ D.carrier; rw [hgD]; exact h' (u ()) hu'
    · intro h' t ht
      have ht' : Sum.elim w (fun _ ↦ t) ∘ gD ∈ D.carrier := h' (fun _ ↦ t) ht
      rwa [hgD] at ht'
  have hContUV_def : (Set.univ : Set M).Definable L
      { w : (Fin (m + 1) ⊕ Fin 2) → M |
        (∀ t ∈ Ioo (w (Sum.inr 0)) (w (Sum.inr 1)),
          Fin.snoc (w ∘ Sum.inl ∘ Fin.castSucc) t ∈ D.carrier) ∧
        ContinuousOn (fun t ↦ f (Fin.snoc (w ∘ Sum.inl ∘ Fin.castSucc) t))
          (Ioo (w (Sum.inr 0)) (w (Sum.inr 1))) } := by
    let α0 := Fin (m + 1) ⊕ Fin 2
    let α1 := α0 ⊕ Fin 3  -- (w, t, p, q)
    let α2 := α1 ⊕ Fin 2  -- (w, t, p, q, w1, w2)
    let α3 := α2 ⊕ Unit   -- (w, t, p, q, w1, w2, z)
    have hz_in : (Set.univ : Set M).Definable L
        { v : α3 → M | v (Sum.inl (Sum.inr 0)) < v (Sum.inr ()) ∧
          v (Sum.inr ()) < v (Sum.inl (Sum.inr 1)) } :=
      (definable_lt L (M := M) (Sum.inl (Sum.inr 0)) (Sum.inr ())).inter
        (definable_lt L (M := M) (Sum.inr ()) (Sum.inl (Sum.inr 1)))
    let gZ : Fin (m + 1) → α3 ⊕ Unit :=
      Fin.snoc (fun i ↦ Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i.castSucc)))))
        (Sum.inl (Sum.inr ()))
    have hfz_pq : (Set.univ : Set M).Definable L
        { v : α3 → M | ∃ y : Unit → M,
          Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr ())) ∈ D.carrier ∧
          f (Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr ()))) = y () ∧
          v (Sum.inl (Sum.inl (Sum.inr 1))) < y () ∧ y () < v (Sum.inl (Sum.inl (Sum.inr 2))) } := by
      have hg := hf.definable_graph_coords (α := α3 ⊕ Unit) gZ (Sum.inr ())
      have h1 := definable_lt L (M := M) (α := α3 ⊕ Unit)
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr 1)))) (Sum.inr ())
      have h2 := definable_lt L (M := M) (α := α3 ⊕ Unit)
        (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl (Sum.inr 2))))
      have h := definable_exists (hg.inter (h1.inter h2))
      convert h using 1; ext v
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      have hcomp : ∀ u : Unit → M, Sum.elim v u ∘ gZ =
          Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr ())) := by
        intro u; funext i; refine Fin.lastCases ?_ ?_ i <;> simp [gZ]
      simp only [D, hcomp, Sum.elim_inl, Sum.elim_inr, and_assoc]
    have hAll_z := definable_forall (definable_imp hz_in hfz_pq)
    have hw12_ok : (Set.univ : Set M).Definable L
        { v : α2 → M | v (Sum.inl (Sum.inl (Sum.inr 0))) < v (Sum.inr 0) ∧
          v (Sum.inr 0) < v (Sum.inl (Sum.inr 0)) ∧ v (Sum.inl (Sum.inr 0)) < v (Sum.inr 1) ∧
          v (Sum.inr 1) < v (Sum.inl (Sum.inl (Sum.inr 1))) } :=
      (definable_lt L (M := M) (Sum.inl (Sum.inl (Sum.inr 0))) (Sum.inr 0)).inter
        ((definable_lt L (M := M) (Sum.inr 0) (Sum.inl (Sum.inr 0))).inter
          ((definable_lt L (M := M) (Sum.inl (Sum.inr 0)) (Sum.inr 1)).inter
            (definable_lt L (M := M) (Sum.inr 1) (Sum.inl (Sum.inl (Sum.inr 1))))))
    have hEx_w12 := definable_exists (hw12_ok.inter hAll_z)
    let gT : Fin (m + 1) → α1 ⊕ Unit :=
      Fin.snoc (fun i ↦ Sum.inl (Sum.inl (Sum.inl i.castSucc))) (Sum.inl (Sum.inr 0))
    have htpq_hyp : (Set.univ : Set M).Definable L
        { v : α1 → M | v (Sum.inl (Sum.inr 0)) < v (Sum.inr 0) ∧ v (Sum.inr 0) < v (Sum.inl (Sum.inr 1)) ∧
          ∃ y : Unit → M,
            Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr 0)) ∈ D.carrier ∧
            f (Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr 0))) = y () ∧
            v (Sum.inr 1) < y () ∧ y () < v (Sum.inr 2) } := by
      have ht := (definable_lt L (M := M) (α := α1) (Sum.inl (Sum.inr 0)) (Sum.inr 0)).inter
        (definable_lt L (M := M) (α := α1) (Sum.inr 0) (Sum.inl (Sum.inr 1)))
      have hg := hf.definable_graph_coords (α := α1 ⊕ Unit) gT (Sum.inr ())
      have h1 := definable_lt L (M := M) (α := α1 ⊕ Unit) (Sum.inl (Sum.inr 1)) (Sum.inr ())
      have h2 := definable_lt L (M := M) (α := α1 ⊕ Unit) (Sum.inr ()) (Sum.inl (Sum.inr 2))
      have hy := definable_exists (hg.inter (h1.inter h2))
      convert ht.inter hy using 1; ext v
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      have hcomp : ∀ u : Unit → M, Sum.elim v u ∘ gT =
          Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr 0)) := by
        intro u; funext i; refine Fin.lastCases ?_ ?_ i <;> simp [gT]
      simp only [D, hcomp, Sum.elim_inl, Sum.elim_inr, and_assoc]
    have hAll_tpq := definable_forall (definable_imp htpq_hyp hEx_w12)
    convert hSubUV_def.inter hAll_tpq using 1
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    have hc1 : ∀ (tpq : Fin 3 → M), Sum.elim w tpq ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc =
        w ∘ Sum.inl ∘ Fin.castSucc := fun _ ↦ by funext i; rfl
    have hc2 : ∀ (tpq : Fin 3 → M) (w12 : Fin 2 → M) (u : Unit → M),
        Sum.elim (Sum.elim (Sum.elim w tpq) w12) u ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc =
        w ∘ Sum.inl ∘ Fin.castSucc := fun _ _ _ ↦ by funext i; rfl
    constructor
    · rintro ⟨hsub, hcont⟩
      refine ⟨fun t ht ↦ hsub t ht, fun tpq htpq ↦ ?_⟩
      obtain ⟨ht1, ht2, y, htD, hft, hp, hq⟩ := htpq
      simp only [hc1, Sum.elim_inl, Sum.elim_inr] at ht1 ht2 htD hft hp hq
      have hpre := hcont (tpq 0) ⟨ht1, ht2⟩ (Ioo_mem_nhds (hft ▸ hp) (hft ▸ hq))
      rw [Filter.mem_map, mem_nhdsWithin] at hpre
      obtain ⟨U, hUo, htU, hUsub⟩ := hpre
      obtain ⟨w1, w2, htw, hwsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hUo.mem_nhds htU)
      obtain ⟨a1, ha1_1, ha1_2⟩ := exists_between (max_lt htw.1 ht1)
      obtain ⟨a2, ha2_1, ha2_2⟩ := exists_between (lt_min htw.2 ht2)
      refine ⟨![a1, a2],
        ⟨lt_of_le_of_lt (le_max_right _ _) ha1_1, ha1_2, ha2_1,
         lt_of_lt_of_le ha2_2 (min_le_right _ _)⟩, fun u hu ↦ ?_⟩
      have hu' : a1 < u () ∧ u () < a2 := hu
      have hu_Ioo : u () ∈ Ioo (w (Sum.inr 0)) (w (Sum.inr 1)) :=
        ⟨(lt_of_le_of_lt (le_max_right _ _) ha1_1).trans hu'.1,
         hu'.2.trans (lt_of_lt_of_le ha2_2 (min_le_right _ _))⟩
      have hu_U : u () ∈ U := hwsub
        ⟨(lt_of_le_of_lt (le_max_left _ _) ha1_1).trans hu'.1,
         hu'.2.trans (lt_of_lt_of_le ha2_2 (min_le_left _ _))⟩
      have hfu := hUsub ⟨hu_U, hu_Ioo⟩
      refine ⟨fun _ ↦ f (Fin.snoc (w ∘ Sum.inl ∘ Fin.castSucc) (u ())), ?_⟩
      rw [hc2]
      exact ⟨hsub _ hu_Ioo, rfl, hfu.1, hfu.2⟩
    · rintro ⟨hsub, hfo⟩
      refine ⟨fun t ht ↦ hsub t ht, fun t ht ↦ ?_⟩
      rw [ContinuousWithinAt, tendsto_order]
      constructor
      · intro p hp
        obtain ⟨q, hq⟩ := exists_gt (f (Fin.snoc (w ∘ Sum.inl ∘ Fin.castSucc) t))
        obtain ⟨w12, hw12, hall⟩ := hfo ![t, p, q] (by
          refine ⟨ht.1, ht.2, fun _ ↦ f (Fin.snoc (w ∘ Sum.inl ∘ Fin.castSucc) t), ?_⟩
          rw [hc1]; exact ⟨hsub t ht, rfl, hp, hq⟩)
        have hw12' : w (Sum.inr 0) < w12 0 ∧ w12 0 < t ∧ t < w12 1 ∧ w12 1 < w (Sum.inr 1) := hw12
        refine Filter.mem_of_superset (mem_nhdsWithin.2 ⟨Ioo (w12 0) (w12 1), isOpen_Ioo,
          ⟨hw12'.2.1, hw12'.2.2.1⟩, Subset.rfl⟩) ?_
        rintro z ⟨hz, _⟩
        obtain ⟨y, _, hfy, hpy, _⟩ := hall (fun _ ↦ z) hz
        rw [hc2] at hfy
        show p < f (Fin.snoc (w ∘ Sum.inl ∘ Fin.castSucc) z)
        exact hfy.symm ▸ hpy
      · intro q hq
        obtain ⟨p, hp⟩ := exists_lt (f (Fin.snoc (w ∘ Sum.inl ∘ Fin.castSucc) t))
        obtain ⟨w12, hw12, hall⟩ := hfo ![t, p, q] (by
          refine ⟨ht.1, ht.2, fun _ ↦ f (Fin.snoc (w ∘ Sum.inl ∘ Fin.castSucc) t), ?_⟩
          rw [hc1]; exact ⟨hsub t ht, rfl, hp, hq⟩)
        have hw12' : w (Sum.inr 0) < w12 0 ∧ w12 0 < t ∧ t < w12 1 ∧ w12 1 < w (Sum.inr 1) := hw12
        refine Filter.mem_of_superset (mem_nhdsWithin.2 ⟨Ioo (w12 0) (w12 1), isOpen_Ioo,
          ⟨hw12'.2.1, hw12'.2.2.1⟩, Subset.rfl⟩) ?_
        rintro z ⟨hz, _⟩
        obtain ⟨y, _, hfy, _, hyq⟩ := hall (fun _ ↦ z) hz
        rw [hc2] at hfy
        show f (Fin.snoc (w ∘ Sum.inl ∘ Fin.castSucc) z) < q
        exact hfy.symm ▸ hyq
  -- Prove `R_const`, `R_inc`, `R_dec` are definable.
  have huxv_def : (Set.univ : Set M).Definable L
      { w : (Fin (m + 1) ⊕ Fin 2) → M |
        w (Sum.inr 0) < w (Sum.inl (Fin.last m)) ∧ w (Sum.inl (Fin.last m)) < w (Sum.inr 1) } :=
    (definable_lt L (M := M) (Sum.inr 0) (Sum.inl (Fin.last m))).inter
      (definable_lt L (M := M) (Sum.inl (Fin.last m)) (Sum.inr 1))
  let αT := (Fin (m + 1) ⊕ Fin 2) ⊕ Fin 2
  have hT_in : (Set.univ : Set M).Definable L
      { v : αT → M |
        v (Sum.inl (Sum.inr 0)) < v (Sum.inr 0) ∧ v (Sum.inr 0) < v (Sum.inl (Sum.inr 1)) ∧
        v (Sum.inl (Sum.inr 0)) < v (Sum.inr 1) ∧ v (Sum.inr 1) < v (Sum.inl (Sum.inr 1)) } := by
    have h := ((definable_lt L (M := M) (α := αT) (Sum.inl (Sum.inr 0)) (Sum.inr 0)).inter
      (definable_lt L (M := M) (α := αT) (Sum.inr 0) (Sum.inl (Sum.inr 1)))).inter
      ((definable_lt L (M := M) (α := αT) (Sum.inl (Sum.inr 0)) (Sum.inr 1)).inter
        (definable_lt L (M := M) (α := αT) (Sum.inr 1) (Sum.inl (Sum.inr 1))))
    convert h using 1; ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  have hApplyEq : (Set.univ : Set M).Definable L
      { v : αT → M |
        Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr 0)) ∈ D.carrier ∧
        Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr 1)) ∈ D.carrier ∧
        f (Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr 0))) =
        f (Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr 1))) } := by
    let g0 : Fin (m + 1) → αT ⊕ Unit :=
      Fin.snoc (fun i ↦ Sum.inl (Sum.inl (Sum.inl i.castSucc))) (Sum.inl (Sum.inr 0))
    let g1 : Fin (m + 1) → αT ⊕ Unit :=
      Fin.snoc (fun i ↦ Sum.inl (Sum.inl (Sum.inl i.castSucc))) (Sum.inl (Sum.inr 1))
    have h0 := hf.definable_graph_coords (α := αT ⊕ Unit) g0 (Sum.inr ())
    have h1 := hf.definable_graph_coords (α := αT ⊕ Unit) g1 (Sum.inr ())
    have h := definable_exists (h0.inter h1)
    convert h using 1; ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    have hc0 : ∀ u : Unit → M, Sum.elim v u ∘ g0 =
        Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr 0)) := by
      intro u; funext i; refine Fin.lastCases ?_ ?_ i <;> simp [g0]
    have hc1 : ∀ u : Unit → M, Sum.elim v u ∘ g1 =
        Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr 1)) := by
      intro u; funext i; refine Fin.lastCases ?_ ?_ i <;> simp [g1]
    simp only [hc0, hc1, Sum.elim_inr]
    exact ⟨fun ⟨h0, h1, heq⟩ ↦ ⟨fun _ ↦ f _, ⟨h0, rfl⟩, ⟨h1, heq.symm⟩⟩,
      fun ⟨u, ⟨h0, hu0⟩, ⟨h1, hu1⟩⟩ ↦ ⟨h0, h1, hu0.trans hu1.symm⟩⟩
  have hApplyLt : ∀ (rev : Bool), (Set.univ : Set M).Definable L
      { v : αT → M |
        Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr 0)) ∈ D.carrier ∧
        Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr 1)) ∈ D.carrier ∧
        (if rev then
          f (Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr 1))) <
          f (Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr 0)))
         else
          f (Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr 0))) <
          f (Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr 1)))) } := by
    intro rev
    let g0 : Fin (m + 1) → αT ⊕ Fin 2 :=
      Fin.snoc (fun i ↦ Sum.inl (Sum.inl (Sum.inl i.castSucc))) (Sum.inl (Sum.inr 0))
    let g1 : Fin (m + 1) → αT ⊕ Fin 2 :=
      Fin.snoc (fun i ↦ Sum.inl (Sum.inl (Sum.inl i.castSucc))) (Sum.inl (Sum.inr 1))
    have h0 := hf.definable_graph_coords (α := αT ⊕ Fin 2) g0 (Sum.inr 0)
    have h1 := hf.definable_graph_coords (α := αT ⊕ Fin 2) g1 (Sum.inr 1)
    have hlt : (Set.univ : Set M).Definable L
        { w : (αT ⊕ Fin 2) → M | if rev then w (Sum.inr 1) < w (Sum.inr 0)
          else w (Sum.inr 0) < w (Sum.inr 1) } := by
      cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact definable_lt L (M := M) (Sum.inr 0) (Sum.inr 1)
      · exact definable_lt L (M := M) (Sum.inr 1) (Sum.inr 0)
    have h := definable_exists ((h0.inter h1).inter hlt)
    convert h using 1; ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    have hc0 : ∀ u : Fin 2 → M, Sum.elim v u ∘ g0 =
        Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr 0)) := by
      intro u; funext i; refine Fin.lastCases ?_ ?_ i <;> simp [g0]
    have hc1 : ∀ u : Fin 2 → M, Sum.elim v u ∘ g1 =
        Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr 1)) := by
      intro u; funext i; refine Fin.lastCases ?_ ?_ i <;> simp [g1]
    simp only [hc0, hc1, Sum.elim_inr]
    constructor
    · rintro ⟨h0, h1, hlt'⟩
      refine ⟨![f (Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr 0))),
                f (Fin.snoc (v ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (v (Sum.inr 1)))],
        ⟨⟨h0, rfl⟩, ⟨h1, rfl⟩⟩, ?_⟩
      cases rev <;> simpa using hlt'
    · rintro ⟨u, ⟨⟨h0, hu0⟩, ⟨h1, hu1⟩⟩, hlt'⟩
      refine ⟨h0, h1, ?_⟩
      cases rev <;> simpa [hu0, hu1] using hlt'
  have hR_const_def : (Set.univ : Set M).Definable L R_const := by
    have hAll := definable_forall (definable_imp hT_in hApplyEq)
    have hEx := definable_exists ((huxv_def.inter hSubUV_def).inter hAll)
    convert hD_def.inter hEx using 1; ext z
    simp only [R_const, Set.mem_inter_iff, Set.mem_ofPred_eq]
    have hcz : ∀ uv : Fin 2 → M, Sum.elim z uv ∘ Sum.inl ∘ Fin.castSucc = Fin.init z :=
      fun _ ↦ by funext i; rfl
    have hcz2 : ∀ (uv : Fin 2 → M) (t : Fin 2 → M),
        Sum.elim (Sum.elim z uv) t ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc = Fin.init z :=
      fun _ _ ↦ by funext i; rfl
    constructor
    · rintro ⟨hzD, u, v, hu, hv, hsub, hconst⟩
      refine ⟨hzD, ![u, v], ⟨⟨hu, hv⟩, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
      · rw [hcz]; exact hsub t ht
      · have ht' : u < t 0 ∧ t 0 < v ∧ u < t 1 ∧ t 1 < v := ht
        show Fin.snoc (Sum.elim (Sum.elim z ![u, v]) t ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (t 0) ∈ D.carrier ∧
          Fin.snoc (Sum.elim (Sum.elim z ![u, v]) t ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (t 1) ∈ D.carrier ∧
          f (Fin.snoc (Sum.elim (Sum.elim z ![u, v]) t ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (t 0)) =
          f (Fin.snoc (Sum.elim (Sum.elim z ![u, v]) t ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (t 1))
        rw [hcz2]
        exact ⟨hsub (t 0) ⟨ht'.1, ht'.2.1⟩, hsub (t 1) ⟨ht'.2.2.1, ht'.2.2.2⟩,
          hconst _ ⟨ht'.1, ht'.2.1⟩ _ ⟨ht'.2.2.1, ht'.2.2.2⟩⟩
    · rintro ⟨hzD, uv, ⟨⟨hu, hv⟩, hsub⟩, hall⟩
      refine ⟨hzD, uv 0, uv 1, hu, hv, fun t ht ↦ ?_, fun t₁ h1 t₂ h2 ↦ ?_⟩
      · have h1 := hsub t ht; rwa [hcz] at h1
      · have hres := hall ![t₁, t₂] ⟨h1.1, h1.2, h2.1, h2.2⟩
        have hres' : Fin.snoc (Sum.elim (Sum.elim z uv) ![t₁, t₂] ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) t₁ ∈ D.carrier ∧
          Fin.snoc (Sum.elim (Sum.elim z uv) ![t₁, t₂] ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) t₂ ∈ D.carrier ∧
          f (Fin.snoc (Sum.elim (Sum.elim z uv) ![t₁, t₂] ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) t₁) =
          f (Fin.snoc (Sum.elim (Sum.elim z uv) ![t₁, t₂] ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) t₂) := hres
        rw [hcz2] at hres'
        exact hres'.2.2
  have hR_inc_def : (Set.univ : Set M).Definable L R_inc := by
    have hAll := definable_forall (definable_imp
      (hT_in.inter (definable_lt L (M := M) (α := αT) (Sum.inr 0) (Sum.inr 1))) (hApplyLt false))
    have hEx := definable_exists ((huxv_def.inter hContUV_def).inter hAll)
    convert hD_def.inter hEx using 1; ext z
    simp only [R_inc, Set.mem_inter_iff, Set.mem_ofPred_eq]
    have hcz : ∀ uv : Fin 2 → M, Sum.elim z uv ∘ Sum.inl ∘ Fin.castSucc = Fin.init z :=
      fun _ ↦ by funext i; rfl
    have hcz2 : ∀ (uv : Fin 2 → M) (t : Fin 2 → M),
        Sum.elim (Sum.elim z uv) t ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc = Fin.init z :=
      fun _ _ ↦ by funext i; rfl
    constructor
    · rintro ⟨hzD, u, v, hu, hv, hsub, hcont, hmono⟩
      refine ⟨hzD, ![u, v], ⟨⟨hu, hv⟩, ?_⟩, fun t ⟨ht, hlt⟩ ↦ ?_⟩
      · show (∀ t ∈ Ioo u v, Fin.snoc (Sum.elim z ![u, v] ∘ Sum.inl ∘ Fin.castSucc) t ∈ D.carrier) ∧
          ContinuousOn (fun t ↦ f (Fin.snoc (Sum.elim z ![u, v] ∘ Sum.inl ∘ Fin.castSucc) t)) (Ioo u v)
        rw [hcz]; exact ⟨hsub, hcont⟩
      · have ht' : u < t 0 ∧ t 0 < v ∧ u < t 1 ∧ t 1 < v := ht
        have hlt' : t 0 < t 1 := hlt
        show Fin.snoc (Sum.elim (Sum.elim z ![u, v]) t ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (t 0) ∈ D.carrier ∧
          Fin.snoc (Sum.elim (Sum.elim z ![u, v]) t ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (t 1) ∈ D.carrier ∧
          (if false = true then _ else
            f (Fin.snoc (Sum.elim (Sum.elim z ![u, v]) t ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (t 0)) <
            f (Fin.snoc (Sum.elim (Sum.elim z ![u, v]) t ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (t 1)))
        rw [hcz2]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hsub (t 0) ⟨ht'.1, ht'.2.1⟩, hsub (t 1) ⟨ht'.2.2.1, ht'.2.2.2⟩,
          hmono ⟨ht'.1, ht'.2.1⟩ ⟨ht'.2.2.1, ht'.2.2.2⟩ hlt'⟩
    · rintro ⟨hzD, uv, ⟨⟨hu, hv⟩, hsub, hcont⟩, hall⟩
      rw [hcz] at hsub hcont
      refine ⟨hzD, uv 0, uv 1, hu, hv, hsub, hcont, fun t₁ h1 t₂ h2 hlt ↦ ?_⟩
      have hres := hall ![t₁, t₂] ⟨⟨h1.1, h1.2, h2.1, h2.2⟩, hlt⟩
      have hres' : Fin.snoc (Sum.elim (Sum.elim z uv) ![t₁, t₂] ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) t₁ ∈ D.carrier ∧
        Fin.snoc (Sum.elim (Sum.elim z uv) ![t₁, t₂] ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) t₂ ∈ D.carrier ∧
        (if false = true then
          f (Fin.snoc (Sum.elim (Sum.elim z uv) ![t₁, t₂] ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) t₂) <
          f (Fin.snoc (Sum.elim (Sum.elim z uv) ![t₁, t₂] ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) t₁)
         else
          f (Fin.snoc (Sum.elim (Sum.elim z uv) ![t₁, t₂] ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) t₁) <
          f (Fin.snoc (Sum.elim (Sum.elim z uv) ![t₁, t₂] ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) t₂)) := hres
      simp only [Bool.false_eq_true, ↓reduceIte, hcz2] at hres'
      exact hres'.2.2
  have hR_dec_def : (Set.univ : Set M).Definable L R_dec := by
    have hAll := definable_forall (definable_imp
      (hT_in.inter (definable_lt L (M := M) (α := αT) (Sum.inr 0) (Sum.inr 1))) (hApplyLt true))
    have hEx := definable_exists ((huxv_def.inter hContUV_def).inter hAll)
    convert hD_def.inter hEx using 1; ext z
    simp only [R_dec, Set.mem_inter_iff, Set.mem_ofPred_eq]
    have hcz : ∀ uv : Fin 2 → M, Sum.elim z uv ∘ Sum.inl ∘ Fin.castSucc = Fin.init z :=
      fun _ ↦ by funext i; rfl
    have hcz2 : ∀ (uv : Fin 2 → M) (t : Fin 2 → M),
        Sum.elim (Sum.elim z uv) t ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc = Fin.init z :=
      fun _ _ ↦ by funext i; rfl
    constructor
    · rintro ⟨hzD, u, v, hu, hv, hsub, hcont, hanti⟩
      refine ⟨hzD, ![u, v], ⟨⟨hu, hv⟩, ?_⟩, fun t ⟨ht, hlt⟩ ↦ ?_⟩
      · show (∀ t ∈ Ioo u v, Fin.snoc (Sum.elim z ![u, v] ∘ Sum.inl ∘ Fin.castSucc) t ∈ D.carrier) ∧
          ContinuousOn (fun t ↦ f (Fin.snoc (Sum.elim z ![u, v] ∘ Sum.inl ∘ Fin.castSucc) t)) (Ioo u v)
        rw [hcz]; exact ⟨hsub, hcont⟩
      · have ht' : u < t 0 ∧ t 0 < v ∧ u < t 1 ∧ t 1 < v := ht
        have hlt' : t 0 < t 1 := hlt
        show Fin.snoc (Sum.elim (Sum.elim z ![u, v]) t ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (t 0) ∈ D.carrier ∧
          Fin.snoc (Sum.elim (Sum.elim z ![u, v]) t ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (t 1) ∈ D.carrier ∧
          (if true = true then
            f (Fin.snoc (Sum.elim (Sum.elim z ![u, v]) t ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (t 1)) <
            f (Fin.snoc (Sum.elim (Sum.elim z ![u, v]) t ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (t 0))
           else
            f (Fin.snoc (Sum.elim (Sum.elim z ![u, v]) t ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (t 0)) <
            f (Fin.snoc (Sum.elim (Sum.elim z ![u, v]) t ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) (t 1)))
        rw [hcz2]; simp only [↓reduceIte]
        exact ⟨hsub (t 0) ⟨ht'.1, ht'.2.1⟩, hsub (t 1) ⟨ht'.2.2.1, ht'.2.2.2⟩,
          hanti ⟨ht'.1, ht'.2.1⟩ ⟨ht'.2.2.1, ht'.2.2.2⟩ hlt'⟩
    · rintro ⟨hzD, uv, ⟨⟨hu, hv⟩, hsub, hcont⟩, hall⟩
      rw [hcz] at hsub hcont
      refine ⟨hzD, uv 0, uv 1, hu, hv, hsub, hcont, fun t₁ h1 t₂ h2 hlt ↦ ?_⟩
      have hres := hall ![t₁, t₂] ⟨⟨h1.1, h1.2, h2.1, h2.2⟩, hlt⟩
      have hres' : Fin.snoc (Sum.elim (Sum.elim z uv) ![t₁, t₂] ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) t₁ ∈ D.carrier ∧
        Fin.snoc (Sum.elim (Sum.elim z uv) ![t₁, t₂] ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) t₂ ∈ D.carrier ∧
        (if true = true then
          f (Fin.snoc (Sum.elim (Sum.elim z uv) ![t₁, t₂] ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) t₂) <
          f (Fin.snoc (Sum.elim (Sum.elim z uv) ![t₁, t₂] ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) t₁)
         else
          f (Fin.snoc (Sum.elim (Sum.elim z uv) ![t₁, t₂] ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) t₁) <
          f (Fin.snoc (Sum.elim (Sum.elim z uv) ![t₁, t₂] ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) t₂)) := hres
      simp only [↓reduceIte, hcz2] at hres'
      exact hres'.2.2
  -- Apply `(I_{m+1})` to `{D.carrier, R_const, R_inc, R_dec}`.
  obtain ⟨𝒟0, h𝒟0⟩ := hI1 {D.carrier, R_const, R_inc, R_dec} (fun S hS ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact hD_def
    · exact hR_const_def
    · exact hR_inc_def
    · exact hR_dec_def)
  -- Handle each cell `E ∈ 𝒟0.cells` contained in `D.carrier`!
  have hEach : ∀ E ∈ 𝒟0.cells.filter (fun c ↦ c.carrier ⊆ D.carrier),
      ∃ 𝒟 : CellDecomp L M (m + 1), 𝒟.CompatibleWith E.carrier ∧
        ∀ c ∈ 𝒟.cells, c.carrier ⊆ E.carrier → ContinuousOn f c.carrier := by
    intro E hEmem
    rcases Finset.mem_filter.mp hEmem with ⟨hE0, hED⟩
    have hEval := 𝒟0.valid E hE0
    cases E with
    | graph B' h' =>
      exact cd_step_II_graph hIIm hI1 hEval (hf.restrict (RawCell.definable hEval) hED)
    | band B' lo' hi' =>
      -- By `monotonicity_theorem` on any fiber `x ∈ B'`, `E` MUST lie in `R_const`, `R_inc`, or `R_dec`!
      have hOne : (RawCell.band B' lo' hi').carrier ⊆ R_const ∨
          (RawCell.band B' lo' hi').carrier ⊆ R_inc ∨
          (RawCell.band B' lo' hi').carrier ⊆ R_dec := by
        obtain ⟨x, hxB'⟩ := (RawCell.nonempty hEval.1)
        have hxB : x ∈ B.carrier := by
          obtain ⟨y, hy⟩ := (RawCell.exists_snoc_mem hEval) hxB'
          have := RawCell.mem_base_of_mem (hED hy); rwa [Fin.init_snoc] at this
        have hfib_eq : { y : M | Fin.snoc x y ∈ D.carrier } =
            (Piece.interval (lo.map (· x)) (hi.map (· x))).carrier := by
          ext y; cases lo <;> cases hi <;> simp [D, RawCell.carrier, Piece.carrier, hxB]
        have hfx_def : DefinableOn L (Piece.interval (lo.map (· x)) (hi.map (· x))).carrier
            (fun y ↦ f (Fin.snoc x y)) := hfib_eq ▸ definableOn_fiber hf x
        obtain ⟨Efin, _, hmono_x⟩ := monotonicity_theorem hOM (lo.map (· x)) (hi.map (· x)) hfx_def
        have hEx_inf : { y : M | Fin.snoc x y ∈ (RawCell.band B' lo' hi').carrier }.Infinite :=
          RawCell.infinite_fiber_band hEval hxB'
        -- Pick an open interval `Ioo c d ⊆ E_x \ Efin`!
        have hEx_pres : Presented ({ y : M | Fin.snoc x y ∈ (RawCell.band B' lo' hi').carrier } \
            (Efin : Set M)) := by
          have h1 := definable₁_fiber_set (RawCell.definable hEval) x
          have h2 : (Set.univ : Set M).Definable₁ L (Efin : Set M) := by
            have hstep : ∀ s : Finset M, (Set.univ : Set M).Definable₁ L (s : Set M) := by
              intro s
              induction s using Finset.induction_on with
              | empty => exact definable₁_of_definable Set.definable_empty fun _ ↦ by simp
              | @insert a t _ ih =>
                rw [Finset.coe_insert, Set.insert_eq]
                exact definable₁_union
                  (definable₁_of_definable (definable_eq_const L (M := M) (0 : Fin 1) a)
                    fun _ ↦ Iff.rfl) ih
            exact hstep Efin
          exact hOM _ (definable₁_sdiff h1 h2)
        have hdiff_inf : ({ y : M | Fin.snoc x y ∈ (RawCell.band B' lo' hi').carrier } \
            (Efin : Set M)).Infinite := hEx_inf.sdiff Efin.finite_toSet
        obtain ⟨c, d, hcd, hcd_sub⟩ := (presented_infinite_iff_exists_Ioo hEx_pres).mp hdiff_inf
        have hcd_I : Ioo c d ⊆ (Piece.interval (lo.map (· x)) (hi.map (· x))).carrier \ (Efin : Set M) :=
          fun y hy ↦ ⟨hfib_eq ▸ hED (hcd_sub hy).1, (hcd_sub hy).2⟩
        obtain ⟨hcont_cd, hcase_cd⟩ := hmono_x c d hcd_I
        obtain ⟨y0, hy0⟩ := exists_between hcd
        have hz0_E : Fin.snoc x y0 ∈ (RawCell.band B' lo' hi').carrier := (hcd_sub hy0).1
        have hsub_D : ∀ t ∈ Ioo c d, Fin.snoc (Fin.init (Fin.snoc x y0)) t ∈ D.carrier := by
          intro t ht; rw [Fin.init_snoc]; exact hED (hcd_sub ht).1
        rcases hcase_cd with hC | hInc | hDec
        · have hz0_R : Fin.snoc x y0 ∈ R_const :=
            ⟨hED hz0_E, c, d, by simpa using hy0.1, by simpa using hy0.2, hsub_D,
             fun t₁ h1 t₂ h2 ↦ by simp only [Fin.init_snoc]; exact hC t₁ h1 t₂ h2⟩
          left
          rcases h𝒟0 R_const (by simp) _ hE0 with hsub | hdisj
          · exact hsub
          · exact (Set.disjoint_left.mp hdisj hz0_E hz0_R).elim
        · have hz0_R : Fin.snoc x y0 ∈ R_inc :=
            ⟨hED hz0_E, c, d, by simpa using hy0.1, by simpa using hy0.2, hsub_D,
             by simpa only [Fin.init_snoc] using hcont_cd,
             by simpa only [Fin.init_snoc] using hInc⟩
          right; left
          rcases h𝒟0 R_inc (by simp) _ hE0 with hsub | hdisj
          · exact hsub
          · exact (Set.disjoint_left.mp hdisj hz0_E hz0_R).elim
        · have hz0_R : Fin.snoc x y0 ∈ R_dec :=
            ⟨hED hz0_E, c, d, by simpa using hy0.1, by simpa using hy0.2, hsub_D,
             by simpa only [Fin.init_snoc] using hcont_cd,
             by simpa only [Fin.init_snoc] using hDec⟩
          right; right
          rcases h𝒟0 R_dec (by simp) _ hE0 with hsub | hdisj
          · exact hsub
          · exact (Set.disjoint_left.mp hdisj hz0_E hz0_R).elim
      -- Helper: for any `x ∈ B'`, any two points `y₁ < y₂` in `E_x` lie in a bounded open interval
      -- `Ioo a b ⊆ E_x`.
      have hEx_bound : ∀ x ∈ B'.carrier, ∀ y₁ y₂ : M,
          Fin.snoc x y₁ ∈ (RawCell.band B' lo' hi').carrier →
          Fin.snoc x y₂ ∈ (RawCell.band B' lo' hi').carrier →
          ∃ a b : M, a < y₁ ∧ y₁ < b ∧ a < y₂ ∧ y₂ < b ∧
            ∀ t ∈ Ioo a b, Fin.snoc x t ∈ (RawCell.band B' lo' hi').carrier := by
        intro x hxB' y₁ y₂ hy₁ hy₂
        have ha_ex : ∃ a : M, a < min y₁ y₂ ∧ ∀ g, lo' = some g → g x < a := by
          cases lo' with
          | none =>
            obtain ⟨a, ha⟩ := exists_lt (min y₁ y₂)
            exact ⟨a, ha, fun _ h ↦ by cases h⟩
          | some g =>
            obtain ⟨a, ha1, ha2⟩ := exists_between (lt_min (by simpa using hy₁.2.1 g rfl)
              (by simpa using hy₂.2.1 g rfl))
            exact ⟨a, ha2, fun g' hg' ↦ by cases hg'; exact ha1⟩
        have hb_ex : ∃ b : M, max y₁ y₂ < b ∧ ∀ h, hi' = some h → b < h x := by
          cases hi' with
          | none =>
            obtain ⟨b, hb⟩ := exists_gt (max y₁ y₂)
            exact ⟨b, hb, fun _ h ↦ by cases h⟩
          | some h =>
            obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt (by simpa using hy₁.2.2 h rfl)
              (by simpa using hy₂.2.2 h rfl))
            exact ⟨b, hb1, fun h' hh' ↦ by cases hh'; exact hb2⟩
        obtain ⟨a, ha, halo⟩ := ha_ex
        obtain ⟨b, hb, hbhi⟩ := hb_ex
        refine ⟨a, b, lt_of_lt_of_le ha (min_le_left _ _), lt_of_le_of_lt (le_max_left _ _) hb,
          lt_of_lt_of_le ha (min_le_right _ _), lt_of_le_of_lt (le_max_right _ _) hb, fun t ht ↦
            ⟨by simpa using hxB',
             fun g hg ↦ by simpa using (halo g hg).trans ht.1,
             fun h hh ↦ by simpa using ht.2.trans (hbhi h hh)⟩⟩
      rcases hOne with hC | hInc | hDec
      · -- Subcase `E ⊆ R_const`: `f(x, y)` is independent of `y` on `E_x`!
        have hConst_fib : ∀ x ∈ B'.carrier, ∀ y₁ y₂ : M,
            Fin.snoc x y₁ ∈ (RawCell.band B' lo' hi').carrier →
            Fin.snoc x y₂ ∈ (RawCell.band B' lo' hi').carrier →
            f (Fin.snoc x y₁) = f (Fin.snoc x y₂) := by
          intro x hxB' y₁ y₂ hy₁ hy₂
          obtain ⟨a, b, ha1, h1b, ha2, h2b, hab⟩ := hEx_bound x hxB' y₁ y₂ hy₁ hy₂
          have hfx_def : DefinableOn L (Ioo a b) (fun y ↦ f (Fin.snoc x y)) :=
            (definableOn_fiber hf x).restrict_Ioo fun t ht ↦ hED (hab t ht)
          refine const_of_locally_const hOM hfx_def (fun t ht ↦ ?_) y₁ ⟨ha1, h1b⟩ y₂ ⟨ha2, h2b⟩
          obtain ⟨_, u, v, hu, hv, _, hloc⟩ := hC (hab t ht)
          simp only [Fin.init_snoc, Fin.snoc_last] at hu hv hloc
          exact ⟨u, v, hu, hv, fun s hs _ ↦ hloc s hs t ⟨hu, hv⟩⟩
        let g : (Fin m → M) → M := fun x ↦
          if hx : x ∈ B'.carrier then f (Fin.snoc x ((RawCell.exists_snoc_mem hEval) hx).choose)
          else Classical.arbitrary M
        have hg_eq : ∀ z ∈ (RawCell.band B' lo' hi').carrier, f z = g (Fin.init z) := by
          intro z hz
          have hx : Fin.init z ∈ B'.carrier := hz.1
          simp only [g, hx, ↓reduceDIte]
          have h1 : f (Fin.snoc (Fin.init z) (z (Fin.last m))) =
              f (Fin.snoc (Fin.init z) ((RawCell.exists_snoc_mem hEval) hx).choose) :=
            hConst_fib (Fin.init z) hx _ _ (by rwa [Fin.snoc_init_self]) ((RawCell.exists_snoc_mem hEval) hx).choose_spec
          rwa [Fin.snoc_init_self] at h1
        have hg_def : DefinableFn L B'.carrier g := by
          -- `x ∈ B' ∧ g x = t ↔ x ∈ B' ∧ ∃ y, (x, y) ∈ E ∧ f (x, y) = t`.
          have h1 := (hf.restrict (RawCell.definable hEval) hED).definable_graph_coords
            (α := Fin (m + 1) ⊕ Unit)
            (Fin.snoc (fun i ↦ Sum.inl i.castSucc) (Sum.inr ())) (Sum.inl (Fin.last m))
          have hEx := definable_exists h1
          refine definableFn_of_definable ((definable_preimage_init (RawCell.definable hEval.1)).inter hEx)
            fun z ↦ ?_
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
          have hc : ∀ u : Unit → M,
              Sum.elim z u ∘ Fin.snoc (fun i : Fin m ↦ Sum.inl i.castSucc) (Sum.inr ()) =
              Fin.snoc (Fin.init z) (u ()) := by
            intro u; funext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.init]
          simp only [hc, Sum.elim_inl]
          constructor
          · rintro ⟨hzB', hgz⟩
            have hy := (RawCell.exists_snoc_mem hEval) hzB'
            refine ⟨hzB', fun _ ↦ hy.choose, hy.choose_spec, ?_⟩
            have hEq := hg_eq (Fin.snoc (Fin.init z) hy.choose) hy.choose_spec
            rw [Fin.init_snoc] at hEq
            exact hEq.trans hgz
          · rintro ⟨hzB', u, huE, hfu⟩
            have hEq := hg_eq (Fin.snoc (Fin.init z) (u ())) huE
            rw [Fin.init_snoc] at hEq
            exact ⟨hzB', hEq.symm.trans hfu⟩
        obtain ⟨𝒟B', h𝒟B'_comp, h𝒟B'_cont⟩ := hIIm B'.carrier g (RawCell.definable hEval.1) hg_def
        let subBands : Finset (Set (Fin (m + 1) → M)) :=
          (𝒟B'.cells.filter fun B'' ↦ B''.carrier ⊆ B'.carrier).image
            fun B'' ↦ (RawCell.band B'' lo' hi').carrier
        have hsub_def : ∀ S ∈ insert (RawCell.band B' lo' hi').carrier subBands,
            (Set.univ : Set M).Definable L S := by
          intro S hS
          rcases Finset.mem_insert.mp hS with rfl | hS'
          · exact (RawCell.definable hEval)
          · rcases Finset.mem_image.mp hS' with ⟨B'', hB'', rfl⟩
            rcases Finset.mem_filter.mp hB'' with ⟨hB''mem, hB''sub⟩
            have hB''val := 𝒟B'.valid B'' hB''mem
            have hval : (RawCell.band B'' lo' hi').IsValid L :=
              ⟨hB''val,
               fun fn hfn ↦ ⟨(hEval.2.1 fn hfn).1.restrict (RawCell.definable hB''val) hB''sub,
                 (hEval.2.1 fn hfn).2.mono hB''sub⟩,
               fun fn hfn ↦ ⟨(hEval.2.2.1 fn hfn).1.restrict (RawCell.definable hB''val) hB''sub,
                 (hEval.2.2.1 fn hfn).2.mono hB''sub⟩,
               fun g1 h1 hg1 hh1 x hx ↦ hEval.2.2.2 g1 h1 hg1 hh1 x (hB''sub hx)⟩
            exact (RawCell.definable hval)
        obtain ⟨𝒟, h𝒟⟩ := hI1 (insert (RawCell.band B' lo' hi').carrier subBands) hsub_def
        refine ⟨𝒟, h𝒟 _ (Finset.mem_insert_self _ _), fun c hc hcSub ↦ ?_⟩
        obtain ⟨z0, hz0⟩ := (RawCell.nonempty (𝒟.valid c hc))
        obtain ⟨B'', hB''mem, hxB''⟩ := 𝒟B'.cover (Fin.init z0)
        have hB''sub : B''.carrier ⊆ B'.carrier := by
          rcases h𝒟B'_comp B'' hB''mem with hsub | hdisj
          · exact hsub
          · exact (Set.disjoint_left.mp hdisj hxB'' (hcSub hz0).1).elim
        have hc_sub_B'' : c.carrier ⊆ (RawCell.band B'' lo' hi').carrier := by
          have hmem : (RawCell.band B'' lo' hi').carrier ∈
              insert (RawCell.band B' lo' hi').carrier subBands :=
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨B'',
              Finset.mem_filter.mpr ⟨hB''mem, hB''sub⟩, rfl⟩)
          rcases h𝒟 _ hmem c hc with hsub | hdisj
          · exact hsub
          · exact (Set.disjoint_left.mp hdisj hz0 ⟨hxB'', (hcSub hz0).2⟩).elim
        have hinit : Continuous (Fin.init : (Fin (m + 1) → M) → (Fin m → M)) :=
          continuous_pi fun i ↦ continuous_apply i.castSucc
        exact ((h𝒟B'_cont B'' hB''mem hB''sub).comp hinit.continuousOn
          (fun z hz ↦ (hc_sub_B'' hz).1)).congr fun z hz ↦ hg_eq z (hcSub hz)
      · -- Subcase `E ⊆ R_inc`: fiberwise continuous & strictly increasing!
        refine cd_step_II_band_mono hIm hIIm hI1 true B'.dim B' lo' hi' le_rfl hEval
          (hf.restrict (RawCell.definable hEval) hED) fun x hxB' ↦ ?_
        simp only [↓reduceIte]
        constructor
        · intro y hy
          obtain ⟨_, u, v, hu, hv, _, hcont, _⟩ := hInc hy
          simp only [Fin.init_snoc, Fin.snoc_last] at hu hv hcont
          exact (hcont.continuousAt (Ioo_mem_nhds hu hv)).continuousWithinAt
        · intro y₁ hy₁ y₂ hy₂ hlt
          obtain ⟨a, b, ha1, h1b, ha2, h2b, hab⟩ := hEx_bound x hxB' y₁ y₂ hy₁ hy₂
          have hfx_def : DefinableOn L (Ioo a b) (fun y ↦ f (Fin.snoc x y)) :=
            (definableOn_fiber hf x).restrict_Ioo fun t ht ↦ hED (hab t ht)
          refine strictMonoOn_of_locally_inc hOM hfx_def (fun t ht ↦ ?_) ⟨ha1, h1b⟩ ⟨ha2, h2b⟩ hlt
          obtain ⟨_, u, v, hu, hv, _, _, hmono⟩ := hInc (hab t ht)
          simp only [Fin.init_snoc, Fin.snoc_last] at hu hv hmono
          exact ⟨u, v, hu, hv,
            fun s hs _ ↦ hmono ⟨hs.1, hs.2.trans hv⟩ ⟨hu, hv⟩ hs.2,
            fun s hs _ ↦ hmono ⟨hu, hv⟩ ⟨hu.trans hs.1, hs.2⟩ hs.1⟩
      · -- Subcase `E ⊆ R_dec`: fiberwise continuous & strictly decreasing!
        refine cd_step_II_band_mono hIm hIIm hI1 false B'.dim B' lo' hi' le_rfl hEval
          (hf.restrict (RawCell.definable hEval) hED) fun x hxB' ↦ ?_
        simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro y hy
          obtain ⟨_, u, v, hu, hv, _, hcont, _⟩ := hDec hy
          simp only [Fin.init_snoc, Fin.snoc_last] at hu hv hcont
          exact (hcont.continuousAt (Ioo_mem_nhds hu hv)).continuousWithinAt
        · intro y₁ hy₁ y₂ hy₂ hlt
          obtain ⟨a, b, ha1, h1b, ha2, h2b, hab⟩ := hEx_bound x hxB' y₁ y₂ hy₁ hy₂
          have hfx_def : DefinableOn L (Ioo a b) (fun y ↦ f (Fin.snoc x y)) :=
            (definableOn_fiber hf x).restrict_Ioo fun t ht ↦ hED (hab t ht)
          refine strictAntiOn_of_locally_dec hOM hfx_def (fun t ht ↦ ?_) ⟨ha1, h1b⟩ ⟨ha2, h2b⟩ hlt
          obtain ⟨_, u, v, hu, hv, _, _, hanti⟩ := hDec (hab t ht)
          simp only [Fin.init_snoc, Fin.snoc_last] at hu hv hanti
          exact ⟨u, v, hu, hv,
            fun s hs _ ↦ hanti ⟨hs.1, hs.2.trans hv⟩ ⟨hu, hv⟩ hs.2,
            fun s hs _ ↦ hanti ⟨hu, hv⟩ ⟨hu.trans hs.1, hs.2⟩ hs.1⟩
  obtain ⟨𝒟, h𝒟_D, h𝒟_dom, h𝒟_cont⟩ := cd_common_refinement hI1 {D.carrier}
    (fun S hS ↦ by rw [Finset.mem_singleton.mp hS]; exact hD_def)
    (𝒟0.cells.filter fun c ↦ c.carrier ⊆ D.carrier)
    RawCell.carrier (fun _ ↦ f)
    (fun E hE ↦ (RawCell.definable (𝒟0.valid E (Finset.mem_filter.mp hE).1)))
    hEach
  refine ⟨𝒟, h𝒟_D D.carrier (Finset.mem_singleton_self _), fun c hc hcSub ↦ ?_⟩
  obtain ⟨z, hz⟩ := (RawCell.nonempty (𝒟.valid c hc))
  obtain ⟨E, hE0, hzE⟩ := 𝒟0.cover z
  have hED : E.carrier ⊆ D.carrier := by
    rcases h𝒟0 D.carrier (by simp) E hE0 with hsub | hdisj
    · exact hsub
    · exact (Set.disjoint_left.mp hdisj hzE (hcSub hz)).elim
  have hEf : E ∈ 𝒟0.cells.filter (fun c ↦ c.carrier ⊆ D.carrier) :=
    Finset.mem_filter.mpr ⟨hE0, hED⟩
  have hcE : c.carrier ⊆ E.carrier := by
    rcases h𝒟_dom E hEf c hc with hsub | hdisj
    · exact hsub
    · exact (Set.disjoint_left.mp hdisj hz hzE).elim
  exact h𝒟_cont E hEf c hc hcE

private theorem cd_step_II (hOM : IsOMinimalStructure L M)
    {m : ℕ} (hIm : CD_I L M m) (hIIm : CD_II L M m) (hI1 : CD_I L M (m + 1)) :
    CD_II L M (m + 1) := by
  classical
  intro A f hA hf
  obtain ⟨𝒟0, h𝒟0⟩ := hI1 {A} (fun S hS ↦ by rw [Finset.mem_singleton.mp hS]; exact hA)
  have hEach : ∀ D ∈ 𝒟0.cells.filter (fun c ↦ c.carrier ⊆ A),
      ∃ 𝒟 : CellDecomp L M (m + 1), 𝒟.CompatibleWith D.carrier ∧
        ∀ c ∈ 𝒟.cells, c.carrier ⊆ D.carrier → ContinuousOn f c.carrier := by
    intro D hDmem
    rcases Finset.mem_filter.mp hDmem with ⟨hD0, hDA⟩
    have hDval := 𝒟0.valid D hD0
    cases D with
    | graph B h => exact cd_step_II_graph hIIm hI1 hDval (hf.restrict (RawCell.definable hDval) hDA)
    | band B lo hi => exact cd_step_II_band hOM hIm hIIm hI1 hDval (hf.restrict (RawCell.definable hDval) hDA)
  obtain ⟨𝒟, h𝒟_A, h𝒟_dom, h𝒟_cont⟩ := cd_common_refinement hI1 {A}
    (fun S hS ↦ by rw [Finset.mem_singleton.mp hS]; exact hA)
    (𝒟0.cells.filter fun c ↦ c.carrier ⊆ A)
    RawCell.carrier (fun _ ↦ f)
    (fun D hD ↦ (RawCell.definable (𝒟0.valid D (Finset.mem_filter.mp hD).1)))
    hEach
  refine ⟨𝒟, h𝒟_A A (Finset.mem_singleton_self _), fun c hc hcSub ↦ ?_⟩
  obtain ⟨z, hz⟩ := (RawCell.nonempty (𝒟.valid c hc))
  obtain ⟨D, hD0, hzD⟩ := 𝒟0.cover z
  have hDA : D.carrier ⊆ A := by
    rcases h𝒟0 A (Finset.mem_singleton_self _) D hD0 with hsub | hdisj
    · exact hsub
    · exact (Set.disjoint_left.mp hdisj hzD (hcSub hz)).elim
  have hDf : D ∈ 𝒟0.cells.filter (fun c ↦ c.carrier ⊆ A) :=
    Finset.mem_filter.mpr ⟨hD0, hDA⟩
  have hcD : c.carrier ⊆ D.carrier := by
    rcases h𝒟_dom D hDf c hc with hsub | hdisj
    · exact hsub
    · exact (Set.disjoint_left.mp hdisj hz hzD).elim
  exact h𝒟_cont D hDf c hc hcD

end Helpers

/-! ### The O-Minimal Cell Decomposition Theorem (van den Dries, Ch. 3, Theorem 2.11) -/

section MainTheorem

variable {L : Language.{u, v}} [L.IsOrdered]
variable {M : Type w} [L.Structure M] [LinearOrder M] [L.OrderedStructure M]
  [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]
  [TopologicalSpace M] [OrderTopology M]

/-- **Simultaneous Cell Decomposition Theorem `(I_n)` and `(II_n)`.** -/
theorem cell_decomposition (hOM : IsOMinimalStructure L M) (hUFB : HasUniformFrontierBound L M) :
    ∀ n : ℕ, CD_I L M n ∧ CD_II L M n
  | 0 => cd_zero
  | m + 1 =>
    let ⟨hIm, hIIm⟩ := cell_decomposition hOM hUFB m
    let hI1 := cd_step_I hOM hUFB hIm hIIm
    ⟨hI1, cd_step_II hOM hIm hIIm hI1⟩

/-- **Cell Decomposition `(I_n)`:** Every finite family of parametrically definable subsets of
`Fin n → M` admits a compatible cell decomposition. -/
theorem cell_decomposition_I (hOM : IsOMinimalStructure L M) (hUFB : HasUniformFrontierBound L M)
    (n : ℕ) : CD_I L M n :=
  (cell_decomposition hOM hUFB n).1

/-- **Cell Decomposition `(II_n)`:** Every parametrically definable function on a definable subset
of `Fin n → M` becomes continuous on every cell of a compatible cell decomposition. -/
theorem cell_decomposition_II (hOM : IsOMinimalStructure L M) (hUFB : HasUniformFrontierBound L M)
    (n : ℕ) : CD_II L M n :=
  (cell_decomposition hOM hUFB n).2

end MainTheorem

end HigherToposTheory.OMinimal

module

public import HigherToposTheory.Chapter7.OMinimalUniformBound

/-!
# O-Minimal Cells, Definability Combinators, and Topological Properties (HTT Example 7.2.4.21)

Defines cells in `Fin n → M` (`RawCell`, `RawCell.carrier`, `RawCell.dim`, `RawCell.IsValid`) and
cell decompositions (`CellDecomp`, `CellDecomp.CompatibleWith`), together with the multivariate
definability combinators and core topological properties needed for Cell Decomposition and
Frontier Dimension Drop:

1. `DefinableFn L A f`: graph-definable functions `f : (Fin m → M) → M` on `A : Set (Fin m → M)`.
2. `definable_mem_frontier_fiber` and `definable_card_eq_and_nth`: fiberwise frontier membership
   and `k`-th smallest element selection for uniformly finite definable fibers.
3. `definable_continuousWithinAt`: first-order definability of continuity of a definable function
   at points of a definable domain in the product order topology.
4. `RawCell.nonempty`, `RawCell.definable`, `RawCell.isOpen_of_dim_eq`, `RawCell.dim_le_of_subset`,
   `RawCell.subset_finite_union_exists_dim_ge`, `RawCell.isOpen_in_of_subset_of_dim_eq`,
   `RawCell.exists_cell_subset_open_inter`, and `RawCell.interior_closure_eq_empty_of_dim_lt`.
-/

@[expose] public section

open Set Topology Filter FirstOrder Language
open HigherToposTheory.UnaryOMinimalTransfer HigherToposTheory.FormulaLoci
open scoped FirstOrder

namespace HigherToposTheory.OMinimal

universe u v w

/-! ### Multivariate definability combinators on `Fin m → M` -/

section SnocHelpers

variable {M : Type w}

/-- Equivalence between `Fin (m + 1)` and `Fin m ⊕ Unit` sending `castSucc i ↦ inl i` and
`last m ↦ inr ()`. -/
def finSnocEquiv (m : ℕ) : Fin (m + 1) ≃ Fin m ⊕ Unit where
  toFun := Fin.lastCases (Sum.inr ()) Sum.inl
  invFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last m)
  left_inv i := by
    refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv x := by
    cases x <;> simp

@[simp]
theorem finSnocEquiv_castSucc {m : ℕ} (i : Fin m) :
    finSnocEquiv m i.castSucc = Sum.inl i := by
  simp [finSnocEquiv]

@[simp]
theorem finSnocEquiv_last (m : ℕ) :
    finSnocEquiv m (Fin.last m) = Sum.inr () := by
  simp [finSnocEquiv]

theorem snoc_eq_comp_finSnocEquiv {m : ℕ} (x : Fin m → M) (y : M) :
    Fin.snoc (α := fun _ ↦ M) x y = Sum.elim x (fun _ ↦ y) ∘ finSnocEquiv m := by
  funext i
  refine Fin.lastCases ?_ ?_ i <;> simp

theorem sumElim_init_last {m : ℕ} (z : Fin (m + 1) → M) :
    Sum.elim (Fin.init z) (fun _ : Unit ↦ z (Fin.last m)) = z ∘ (finSnocEquiv m).symm := by
  funext x
  cases x <;> simp [finSnocEquiv, Fin.init]

end SnocHelpers

section GeneralMultivariateDefinability

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- A function `f : (Fin m → M) → M` is parametrically definable on `A : Set (Fin m → M)` if
its restricted graph `{ z : Fin (m + 1) → M | Fin.init z ∈ A ∧ f (Fin.init z) = z (Fin.last m) }`
is parametrically definable over `Set.univ : Set M`. -/
def DefinableFn (L : Language.{u, v}) {M : Type w} [L.Structure M] {m : ℕ}
    (A : Set (Fin m → M)) (f : (Fin m → M) → M) : Prop :=
  (Set.univ : Set M).Definable L
    { z : Fin (m + 1) → M | Fin.init z ∈ A ∧ f (Fin.init z) = z (Fin.last m) }

theorem definableFn_of_definable {m : ℕ} {A : Set (Fin m → M)} {f : (Fin m → M) → M}
    {t : Set (Fin (m + 1) → M)} (ht : (Set.univ : Set M).Definable L t)
    (heq : ∀ z : Fin (m + 1) → M, (Fin.init z ∈ A ∧ f (Fin.init z) = z (Fin.last m)) ↔ z ∈ t) :
    DefinableFn L A f := by
  have h : { z : Fin (m + 1) → M | Fin.init z ∈ A ∧ f (Fin.init z) = z (Fin.last m) } = t :=
    Set.ext heq
  simpa [DefinableFn, h] using ht

theorem definable_iff_snoc {m : ℕ} {A : Set (Fin (m + 1) → M)} :
    (Set.univ : Set M).Definable L A ↔
      (Set.univ : Set M).Definable L
        { v : (Fin m ⊕ Unit) → M | Fin.snoc (v ∘ Sum.inl) (v (Sum.inr ())) ∈ A } := by
  constructor
  · intro hA
    have h := hA.preimage_comp (finSnocEquiv m)
    convert h using 1
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have heq : Fin.snoc (α := fun _ ↦ M) (v ∘ Sum.inl) (v (Sum.inr ())) = v ∘ finSnocEquiv m := by
      funext i; refine Fin.lastCases ?_ ?_ i <;> simp
    rw [heq]
  · intro hA
    have h := hA.preimage_comp (finSnocEquiv m).symm
    convert h using 1
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have heq : Fin.snoc (α := fun _ ↦ M) ((z ∘ (finSnocEquiv m).symm) ∘ Sum.inl)
        ((z ∘ (finSnocEquiv m).symm) (Sum.inr ())) = z := by
      funext i; refine Fin.lastCases ?_ ?_ i <;> simp [finSnocEquiv]
    rw [heq]

theorem definable_preimage_init {m : ℕ} {A : Set (Fin m → M)}
    (hA : (Set.univ : Set M).Definable L A) :
    (Set.univ : Set M).Definable L { z : Fin (m + 1) → M | Fin.init z ∈ A } :=
  hA.preimage_comp (Fin.castSucc : Fin m → Fin (m + 1))

theorem definable_snoc_graph {m : ℕ} {A : Set (Fin m → M)} {f : (Fin m → M) → M}
    (hf : DefinableFn L A f) :
    (Set.univ : Set M).Definable L
      { v : (Fin m ⊕ Unit) → M | v ∘ Sum.inl ∈ A ∧ f (v ∘ Sum.inl) = v (Sum.inr ()) } := by
  have h := definable_iff_snoc.mp hf
  convert h using 1
  ext v
  simp only [Set.mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]

theorem DefinableFn.restrict {m : ℕ} {A B : Set (Fin m → M)} {f : (Fin m → M) → M}
    (hf : DefinableFn L A f) (hB : (Set.univ : Set M).Definable L B) (hBA : B ⊆ A) :
    DefinableFn L B f := by
  have hB' : (Set.univ : Set M).Definable L { z : Fin (m + 1) → M | Fin.init z ∈ B } :=
    definable_preimage_init hB
  refine definableFn_of_definable (hf.inter hB') fun z ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hBA h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩

theorem DefinableFn.congr {m : ℕ} {A : Set (Fin m → M)} {f g : (Fin m → M) → M}
    (hf : DefinableFn L A f) (hfg : ∀ x ∈ A, f x = g x) : DefinableFn L A g := by
  refine definableFn_of_definable hf fun z ↦ ?_
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨hA, hEq⟩ ↦ ⟨hA, (hfg _ hA).trans hEq⟩,
    fun ⟨hA, hEq⟩ ↦ ⟨hA, (hfg _ hA).symm.trans hEq⟩⟩

theorem DefinableFn.definable_graph_coords {α : Type*} {m : ℕ} {A : Set (Fin m → M)}
    {f : (Fin m → M) → M} (hf : DefinableFn L A f) (x : Fin m → α) (y : α) :
    (Set.univ : Set M).Definable L { v : α → M | v ∘ x ∈ A ∧ f (v ∘ x) = v y } := by
  let g : Fin (m + 1) → α := Fin.snoc x y
  have h := hf.preimage_comp g
  convert h using 1
  ext v
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have h1 : Fin.init (v ∘ g) = v ∘ x := by
    funext i; simp [g, Fin.init]
  have h2 : (v ∘ g) (Fin.last m) = v y := by
    simp [g]
  rw [h1, h2]

theorem DefinableFn.definable_preimage_snoc {m : ℕ} {A : Set (Fin m → M)} {f : (Fin m → M) → M}
    (hf : DefinableFn L A f) {B : Set (Fin (m + 1) → M)}
    (hB : (Set.univ : Set M).Definable L B) :
    (Set.univ : Set M).Definable L { x : Fin m → M | x ∈ A ∧ Fin.snoc x (f x) ∈ B } := by
  have hg := hf.definable_graph_coords (α := Fin m ⊕ Unit) Sum.inl (Sum.inr ())
  have hB' := hB.preimage_comp (finSnocEquiv m)
  have h := definable_exists (hg.inter hB')
  convert h using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  have hcomp : ∀ u : Unit → M, Sum.elim x u ∘ Sum.inl = x := fun u ↦ by funext i; rfl
  have hsnoc : ∀ u : Unit → M, Sum.elim x u ∘ finSnocEquiv m = Fin.snoc x (u ()) := fun u ↦
    (snoc_eq_comp_finSnocEquiv x (u ())).symm
  simp only [hcomp, Sum.elim_inr, hsnoc]
  exact ⟨fun ⟨hA, hBx⟩ ↦ ⟨fun _ ↦ f x, ⟨hA, rfl⟩, hBx⟩,
    fun ⟨u, ⟨hA, hu⟩, hBu⟩ ↦ ⟨hA, hu ▸ hBu⟩⟩

end GeneralMultivariateDefinability

section MultivariateDefinability

variable {L : Language.{u, v}} [L.IsOrdered]
variable {M : Type w} [L.Structure M] [LinearOrder M] [L.OrderedStructure M]

theorem DefinableFn.definable_lt_last {m : ℕ} {A : Set (Fin m → M)} {f : (Fin m → M) → M}
    (hf : DefinableFn L A f) :
    (Set.univ : Set M).Definable L
      { z : Fin (m + 1) → M | Fin.init z ∈ A ∧ f (Fin.init z) < z (Fin.last m) } := by
  have hg := hf.definable_graph_coords (α := Fin (m + 1) ⊕ Unit)
    (fun i ↦ Sum.inl i.castSucc) (Sum.inr ())
  have hlt := definable_lt L (M := M) (α := Fin (m + 1) ⊕ Unit) (Sum.inr ()) (Sum.inl (Fin.last m))
  have h := definable_exists (hg.inter hlt)
  convert h using 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
  have hcomp : ∀ u : Unit → M, Sum.elim z u ∘ (fun i : Fin m ↦ Sum.inl i.castSucc) = Fin.init z := by
    intro u; funext i; rfl
  simp only [hcomp]
  exact ⟨fun ⟨hA, hlt⟩ ↦ ⟨fun _ ↦ f (Fin.init z), ⟨hA, rfl⟩, hlt⟩,
    fun ⟨u, ⟨hA, hu⟩, hlt⟩ ↦ ⟨hA, hu.symm ▸ hlt⟩⟩

theorem DefinableFn.definable_last_lt {m : ℕ} {A : Set (Fin m → M)} {f : (Fin m → M) → M}
    (hf : DefinableFn L A f) :
    (Set.univ : Set M).Definable L
      { z : Fin (m + 1) → M | Fin.init z ∈ A ∧ z (Fin.last m) < f (Fin.init z) } := by
  have hg := hf.definable_graph_coords (α := Fin (m + 1) ⊕ Unit)
    (fun i ↦ Sum.inl i.castSucc) (Sum.inr ())
  have hlt := definable_lt L (M := M) (α := Fin (m + 1) ⊕ Unit) (Sum.inl (Fin.last m)) (Sum.inr ())
  have h := definable_exists (hg.inter hlt)
  convert h using 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
  have hcomp : ∀ u : Unit → M, Sum.elim z u ∘ (fun i : Fin m ↦ Sum.inl i.castSucc) = Fin.init z := by
    intro u; funext i; rfl
  simp only [hcomp]
  exact ⟨fun ⟨hA, hlt⟩ ↦ ⟨fun _ ↦ f (Fin.init z), ⟨hA, rfl⟩, hlt⟩,
    fun ⟨u, ⟨hA, hu⟩, hlt⟩ ↦ ⟨hA, hu.symm ▸ hlt⟩⟩

theorem definableFn_const (L : Language.{u, v}) [L.IsOrdered] [L.Structure M] [L.OrderedStructure M]
    {m : ℕ} {A : Set (Fin m → M)} (hA : (Set.univ : Set M).Definable L A) (c : M) :
    DefinableFn L A (fun _ ↦ c) := by
  have h1 := definable_preimage_init hA
  have h2 := definable_eq_const L (M := M) (α := Fin (m + 1)) (Fin.last m) c
  refine definableFn_of_definable (h1.inter h2) fun z ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, eq_comm]

/-- Definability of a fiberwise frontier: if `A ⊆ M^{m+1}` is definable in an endpoint-free dense
linear order, then `{ z | z_m ∈ frontier { y | (init z, y) ∈ A } }` is definable. -/
theorem definable_mem_frontier_fiber [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M]
    [TopologicalSpace M] [OrderTopology M] {m : ℕ} {A : Set (Fin (m + 1) → M)}
    (hA : (Set.univ : Set M).Definable L A) :
    (Set.univ : Set M).Definable L
      { z : Fin (m + 1) → M | z (Fin.last m) ∈ frontier { y : M | Fin.snoc (Fin.init z) y ∈ A } } := by
  let α1 := Fin (m + 1) ⊕ Fin 2 -- (z, p, q)
  let α2 := α1 ⊕ Unit           -- (z, p, q, u)
  have hpq : (Set.univ : Set M).Definable L
      { v : α1 → M | v (Sum.inr 0) < v (Sum.inl (Fin.last m)) ∧
        v (Sum.inl (Fin.last m)) < v (Sum.inr 1) } :=
    (definable_lt L (M := M) (Sum.inr 0) (Sum.inl (Fin.last m))).inter
      (definable_lt L (M := M) (Sum.inl (Fin.last m)) (Sum.inr 1))
  have hu_in : (Set.univ : Set M).Definable L
      { v : α2 → M | v (Sum.inl (Sum.inr 0)) < v (Sum.inr ()) ∧
        v (Sum.inr ()) < v (Sum.inl (Sum.inr 1)) } :=
    (definable_lt L (M := M) (Sum.inl (Sum.inr 0)) (Sum.inr ())).inter
      (definable_lt L (M := M) (Sum.inr ()) (Sum.inl (Sum.inr 1)))
  let gA : Fin (m + 1) → α2 := Fin.snoc (fun i ↦ Sum.inl (Sum.inl i.castSucc)) (Sum.inr ())
  have hu_A : (Set.univ : Set M).Definable L { v : α2 → M | v ∘ gA ∈ A } :=
    hA.preimage_comp gA
  have hExIn := definable_exists (hu_in.inter hu_A)
  have hExOut := definable_exists (hu_in.inter hu_A.compl)
  have hAll := definable_forall (definable_imp hpq (hExIn.inter hExOut))
  convert hAll using 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
  have hgA : ∀ (pq : Fin 2 → M) (u : Unit → M),
      Sum.elim (Sum.elim z pq) u ∘ gA = Fin.snoc (Fin.init z) (u ()) := by
    intro pq u; funext i; refine Fin.lastCases ?_ ?_ i <;> simp [gA, Fin.init]
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff_nhds, mem_closure_iff_nhds]
  constructor
  · rintro ⟨hcl, hclc⟩ pq ⟨hp, hq⟩
    simp only [Sum.elim_inl, Sum.elim_inr] at hp hq
    obtain ⟨u, hu, huA⟩ := hcl (Ioo (pq 0) (pq 1)) (Ioo_mem_nhds hp hq)
    obtain ⟨v, hv, hvA⟩ := hclc (Ioo (pq 0) (pq 1)) (Ioo_mem_nhds hp hq)
    refine ⟨⟨fun _ ↦ u, ?_, ?_⟩, ⟨fun _ ↦ v, ?_, ?_⟩⟩
    · exact hu
    · show Sum.elim (Sum.elim z pq) (fun _ ↦ u) ∘ gA ∈ A; rw [hgA]; exact huA
    · exact hv
    · show Sum.elim (Sum.elim z pq) (fun _ ↦ v) ∘ gA ∉ A; rw [hgA]; exact hvA
  · intro hall
    constructor
    · intro U hU
      obtain ⟨p, q, hpq', hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
      obtain ⟨⟨u, hu, huA⟩, _⟩ := hall ![p, q] hpq'
      have hu' : u () ∈ Ioo p q := hu
      have huA' : Sum.elim (Sum.elim z ![p, q]) u ∘ gA ∈ A := huA
      rw [hgA] at huA'
      exact ⟨u (), hsub hu', huA'⟩
    · intro U hU
      obtain ⟨p, q, hpq', hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
      obtain ⟨_, ⟨v, hv, hvA⟩⟩ := hall ![p, q] hpq'
      have hv' : v () ∈ Ioo p q := hv
      have hvA' : Sum.elim (Sum.elim z ![p, q]) v ∘ gA ∉ A := hvA
      rw [hgA] at hvA'
      exact ⟨v (), hsub hv', hvA'⟩

/-- Given a definable `F ⊆ M^{m+1}` and `r : ℕ`, the set `S_r = { x | { y | (x, y) ∈ F }.Finite ∧ ncard = r }`
is definable, and the `r` ordered fiber-enumeration functions `g_0 < ... < g_{r-1}` are definable
on `S_r`. -/
theorem definable_fiber_card_eq_and_nth [Nonempty M] {m : ℕ} {F : Set (Fin (m + 1) → M)}
    (hF : (Set.univ : Set M).Definable L F) (r : ℕ) :
    let S : Set (Fin m → M) :=
      { x | { y : M | Fin.snoc x y ∈ F }.Finite ∧ { y : M | Fin.snoc x y ∈ F }.ncard = r }
    (Set.univ : Set M).Definable L S ∧
      ∃ g : Fin r → (Fin m → M) → M,
        (∀ k : Fin r, DefinableFn L S (g k)) ∧
        (∀ x ∈ S, StrictMono (fun k : Fin r ↦ g k x)) ∧
        (∀ x ∈ S, ∀ y : M, Fin.snoc x y ∈ F ↔ ∃ k : Fin r, g k x = y) := by
  classical
  intro S
  -- First show `T_r := { (x, y : Fin r → M) | StrictMono y ∧ ∀ t, (x, t) ∈ F ↔ ∃ k, y k = t }` is definable.
  have hEnum_def : (Set.univ : Set M).Definable L
      { v : (Fin m ⊕ Fin r) → M |
        (∀ i j : Fin r, i < j → v (Sum.inr i) < v (Sum.inr j)) ∧
        (∀ k : Fin r, Fin.snoc (v ∘ Sum.inl) (v (Sum.inr k)) ∈ F) ∧
        (∀ t : M, Fin.snoc (v ∘ Sum.inl) t ∈ F → ∃ k : Fin r, v (Sum.inr k) = t) } := by
    -- 1. Strict monotonicity: finite intersection over `i < j`.
    have h1 : (Set.univ : Set M).Definable L
        { v : (Fin m ⊕ Fin r) → M | ∀ i j : Fin r, i < j → v (Sum.inr i) < v (Sum.inr j) } := by
      let P : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 < p.2
      have hfin : (Set.univ : Set M).Definable L
          (⋂ p ∈ P, { v : (Fin m ⊕ Fin r) → M | v (Sum.inr p.1) < v (Sum.inr p.2) }) := by
        induction P using Finset.induction_on with
        | empty => simp
        | @insert p s _ ih =>
          simp only [Finset.set_biInter_insert]
          exact (definable_lt L (M := M) (Sum.inr p.1) (Sum.inr p.2)).inter ih
      convert hfin using 1
      ext v
      simp only [P, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, Prod.forall]
    -- 2. Every `y k` is in `F_x`.
    have h2 : (Set.univ : Set M).Definable L
        { v : (Fin m ⊕ Fin r) → M | ∀ k : Fin r, Fin.snoc (v ∘ Sum.inl) (v (Sum.inr k)) ∈ F } := by
      have hfin : (Set.univ : Set M).Definable L
          (⋂ k ∈ (Finset.univ : Finset (Fin r)),
            { v : (Fin m ⊕ Fin r) → M | Fin.snoc (v ∘ Sum.inl) (v (Sum.inr k)) ∈ F }) := by
        have hstep : ∀ s : Finset (Fin r), (Set.univ : Set M).Definable L
            (⋂ k ∈ s, { v : (Fin m ⊕ Fin r) → M | Fin.snoc (v ∘ Sum.inl) (v (Sum.inr k)) ∈ F }) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert k t _ ih =>
            simp only [Finset.set_biInter_insert]
            have hk : (Set.univ : Set M).Definable L
                { v : (Fin m ⊕ Fin r) → M | Fin.snoc (v ∘ Sum.inl) (v (Sum.inr k)) ∈ F } := by
              have h := hF.preimage_comp (Fin.snoc (Sum.inl : Fin m → Fin m ⊕ Fin r) (Sum.inr k))
              convert h using 1
              ext v
              simp only [Set.mem_preimage, Set.mem_ofPred_eq]
              have heq : v ∘ Fin.snoc Sum.inl (Sum.inr k) = Fin.snoc (v ∘ Sum.inl) (v (Sum.inr k)) := by
                funext i; refine Fin.lastCases ?_ ?_ i <;> simp
              rw [heq]
            exact hk.inter ih
        exact hstep Finset.univ
      convert hfin using 1
      ext v
      simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_ofPred_eq]
    -- 3. Every `t ∈ F_x` equals some `y k`.
    have h3 : (Set.univ : Set M).Definable L
        { v : (Fin m ⊕ Fin r) → M |
          ∀ t : M, Fin.snoc (v ∘ Sum.inl) t ∈ F → ∃ k : Fin r, v (Sum.inr k) = t } := by
      have htF : (Set.univ : Set M).Definable L
          { w : ((Fin m ⊕ Fin r) ⊕ Unit) → M |
            Fin.snoc (w ∘ Sum.inl ∘ Sum.inl) (w (Sum.inr ())) ∈ F } := by
        let g : Fin (m + 1) → (Fin m ⊕ Fin r) ⊕ Unit :=
          Fin.snoc (fun i : Fin m ↦ Sum.inl (Sum.inl i)) (Sum.inr ())
        have h := hF.preimage_comp g
        convert h using 1
        ext w
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        have heq : w ∘ g = Fin.snoc (w ∘ Sum.inl ∘ Sum.inl) (w (Sum.inr ())) := by
          funext i; refine Fin.lastCases ?_ ?_ i <;> simp [g]
        rw [heq]
      have htEq : (Set.univ : Set M).Definable L
          { w : ((Fin m ⊕ Fin r) ⊕ Unit) → M | ∃ k : Fin r, w (Sum.inl (Sum.inr k)) = w (Sum.inr ()) } := by
        have hstep : ∀ s : Finset (Fin r), (Set.univ : Set M).Definable L
            (⋃ k ∈ s, { w : ((Fin m ⊕ Fin r) ⊕ Unit) → M | w (Sum.inl (Sum.inr k)) = w (Sum.inr ()) }) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert k t _ ih =>
            simp only [Finset.set_biUnion_insert]
            exact (definable_eq L (Sum.inl (Sum.inr k)) (Sum.inr ())).union ih
        convert hstep Finset.univ using 1
        ext w
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq]
      have hall := definable_forall (definable_imp htF htEq)
      convert hall using 1
      ext v
      simp only [Set.mem_ofPred_eq]
      have hcomp : ∀ u : Unit → M, Sum.elim v u ∘ Sum.inl ∘ Sum.inl = v ∘ Sum.inl :=
        fun u ↦ by funext i; rfl
      simp only [hcomp, Sum.elim_inl, Sum.elim_inr]
      exact ⟨fun h u ↦ h (u ()), fun h t ↦ h (fun _ ↦ t)⟩
    convert (h1.inter h2).inter h3 using 1
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  -- Equivalence: `x ∈ S ↔ ∃ y : Fin r → M, (x, y) ∈ Enum`.
  have hS_iff : ∀ x : Fin m → M, x ∈ S ↔
      ∃ y : Fin r → M,
        (∀ i j : Fin r, i < j → y i < y j) ∧
        (∀ k : Fin r, Fin.snoc x (y k) ∈ F) ∧
        (∀ t : M, Fin.snoc x t ∈ F → ∃ k : Fin r, y k = t) := by
    intro x
    constructor
    · rintro ⟨hfin, hcard⟩
      let E : Finset M := hfin.toFinset
      have hEcard : E.card = r := by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard
      let emb : Fin r ↪o M := E.orderEmbOfFin hEcard
      refine ⟨emb, fun i j hij ↦ emb.strictMono hij, fun k ↦
        hfin.mem_toFinset.mp (E.orderEmbOfFin_mem hEcard k), fun t ht ↦ ?_⟩
      have htR : t ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact hfin.mem_toFinset.mpr ht
      exact htR
    · rintro ⟨y, hmono, hmem, hsurj⟩
      have heq : { t : M | Fin.snoc x t ∈ F } = Set.range y := by
        ext t; exact ⟨hsurj t, fun ⟨k, hk⟩ ↦ hk ▸ hmem k⟩
      show { y : M | Fin.snoc x y ∈ F }.Finite ∧ { y : M | Fin.snoc x y ∈ F }.ncard = r
      rw [heq]
      refine ⟨Set.finite_range y, ?_⟩
      have hinj : Function.Injective y := StrictMono.injective hmono
      rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
  have hS_def : (Set.univ : Set M).Definable L S := by
    have h := definable_exists hEnum_def
    convert h using 1
    ext x
    rw [hS_iff x]
    simp only [Set.mem_ofPred_eq]
    have hcomp : ∀ u : Fin r → M, Sum.elim x u ∘ Sum.inl = x := fun u ↦ by funext i; rfl
    simp only [hcomp, Sum.elim_inr]
  -- Uniqueness of the strictly increasing enumeration `y`.
  have hUniq : ∀ x (y₁ y₂ : Fin r → M),
      ((∀ i j : Fin r, i < j → y₁ i < y₁ j) ∧ (∀ k, Fin.snoc x (y₁ k) ∈ F) ∧
        (∀ t, Fin.snoc x t ∈ F → ∃ k, y₁ k = t)) →
      ((∀ i j : Fin r, i < j → y₂ i < y₂ j) ∧ (∀ k, Fin.snoc x (y₂ k) ∈ F) ∧
        (∀ t, Fin.snoc x t ∈ F → ∃ k, y₂ k = t)) →
      y₁ = y₂ := by
    intro x y₁ y₂ ⟨hm1, hmem1, hs1⟩ ⟨hm2, hmem2, hs2⟩
    have h1 : Set.range y₁ = Set.range y₂ := by
      ext t; constructor
      · rintro ⟨k, rfl⟩; exact hs2 _ (hmem1 k)
      · rintro ⟨k, rfl⟩; exact hs1 _ (hmem2 k)
    have hsm1 : StrictMono y₁ := hm1
    have hsm2 : StrictMono y₂ := hm2
    funext k
    obtain ⟨n, hn⟩ := k
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have h1_le : y₁ ⟨n, hn⟩ ≤ y₂ ⟨n, hn⟩ := by
        obtain ⟨j, hj⟩ := hs1 (y₂ ⟨n, hn⟩) (hmem2 ⟨n, hn⟩)
        by_contra hlt
        push Not at hlt
        have hjn : j.1 < n := by
          have : y₁ j < y₁ ⟨n, hn⟩ := hj.symm ▸ hlt
          exact hsm1.lt_iff_lt.mp this
        have hEq := ih j.1 hjn j.2
        have : y₂ j < y₂ ⟨n, hn⟩ := hsm2 (Fin.mk_lt_mk.mpr hjn)
        exact ne_of_lt this (hEq.symm.trans hj)
      have h2_le : y₂ ⟨n, hn⟩ ≤ y₁ ⟨n, hn⟩ := by
        obtain ⟨j, hj⟩ := hs2 (y₁ ⟨n, hn⟩) (hmem1 ⟨n, hn⟩)
        by_contra hlt
        push Not at hlt
        have hjn : j.1 < n := by
          have : y₂ j < y₂ ⟨n, hn⟩ := hj.symm ▸ hlt
          exact hsm2.lt_iff_lt.mp this
        have hEq := ih j.1 hjn j.2
        have : y₁ j < y₁ ⟨n, hn⟩ := hsm1 (Fin.mk_lt_mk.mpr hjn)
        exact ne_of_lt this (hEq.trans hj)
      exact le_antisymm h1_le h2_le
  -- Define `g k x` by choosing the unique enumeration on `x ∈ S`.
  let enumFn : (Fin m → M) → Fin r → M := fun x ↦
    if hx : x ∈ S then ((hS_iff x).mp hx).choose else fun _ ↦ Classical.arbitrary M
  have hEnum_spec : ∀ x ∈ S,
      (∀ i j : Fin r, i < j → enumFn x i < enumFn x j) ∧
      (∀ k : Fin r, Fin.snoc x (enumFn x k) ∈ F) ∧
      (∀ t : M, Fin.snoc x t ∈ F → ∃ k : Fin r, enumFn x k = t) := fun x hx ↦ by
    simp only [enumFn, hx, ↓reduceDIte]
    exact ((hS_iff x).mp hx).choose_spec
  refine ⟨hS_def, fun k x ↦ enumFn x k, fun k ↦ ?_, fun x hx ↦ (hEnum_spec x hx).1,
    fun x hx y ↦ ⟨(hEnum_spec x hx).2.2 y, fun ⟨k, hk⟩ ↦ hk ▸ (hEnum_spec x hx).2.1 k⟩⟩
  -- Prove `DefinableFn L S (fun x ↦ enumFn x k)`.
  have hE2 := hEnum_def.preimage_comp
    (Sum.map (Fin.castSucc : Fin m → Fin (m + 1)) id : Fin m ⊕ Fin r → Fin (m + 1) ⊕ Fin r)
  have hEqK := definable_eq L (M := M) (α := Fin (m + 1) ⊕ Fin r) (Sum.inr k) (Sum.inl (Fin.last m))
  have hDef := definable_exists (hE2.inter hEqK)
  refine definableFn_of_definable hDef fun z ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  have hcomp1 : ∀ u : Fin r → M,
      (Sum.elim z u ∘ Sum.map (Fin.castSucc : Fin m → Fin (m + 1)) id) ∘ Sum.inl = Fin.init z :=
    fun u ↦ by funext i; rfl
  have hcomp2 : ∀ (u : Fin r → M) (j : Fin r),
      (Sum.elim z u ∘ Sum.map (Fin.castSucc : Fin m → Fin (m + 1)) id) (Sum.inr j) = u j :=
    fun u j ↦ rfl
  simp only [hcomp1, hcomp2, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨hS, hEq⟩
    exact ⟨enumFn (Fin.init z), hEnum_spec _ hS, hEq⟩
  · rintro ⟨u, hu, hEq⟩
    have hS : Fin.init z ∈ S := (hS_iff (Fin.init z)).mpr ⟨u, hu⟩
    have huEq : enumFn (Fin.init z) = u := hUniq _ _ _ (hEnum_spec _ hS) hu
    exact ⟨hS, (congrFun huEq k).trans hEq⟩

/-- First-order definability of `ContinuousWithinAt f A z` for a definable function `f` on a
definable domain `A ⊆ M^n` in the product order topology. -/
theorem definable_continuousWithinAt [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M]
    [TopologicalSpace M] [OrderTopology M] {n : ℕ} {A : Set (Fin n → M)} {f : (Fin n → M) → M}
    (hf : DefinableFn L A f) :
    (Set.univ : Set M).Definable L { z : Fin n → M | z ∈ A ∧ ContinuousWithinAt f A z } := by
  let α0 := Fin n                     -- z
  let α1 := α0 ⊕ Fin 2                -- (z, p, q)
  let α2 := α1 ⊕ (Fin n ⊕ Fin n)      -- (z, p, q, a, b)
  let α3 := α2 ⊕ Fin n                -- (z, p, q, a, b, w)
  have hDom : (Set.univ : Set M).Definable L A := by
    have h := definable_exists (definable_snoc_graph hf)
    convert h using 1
    ext z
    simp only [Set.mem_ofPred_eq]
    have hcomp : ∀ u : Unit → M, Sum.elim z u ∘ Sum.inl = z := fun u ↦ by funext i; rfl
    simp only [hcomp, Sum.elim_inr]
    exact ⟨fun hz ↦ ⟨fun _ ↦ f z, hz, rfl⟩, fun ⟨_, hz, _⟩ ↦ hz⟩
  -- Helper: `∀ i : Fin n, v (a i) < v (x i) ∧ v (x i) < v (b i)` is definable.
  have hBox : ∀ {β : Type} (a x b : Fin n → β),
      (Set.univ : Set M).Definable L { v : β → M | ∀ i : Fin n, v (a i) < v (x i) ∧ v (x i) < v (b i) } := by
    intro β a x b
    have hstep : ∀ s : Finset (Fin n), (Set.univ : Set M).Definable L
        (⋂ i ∈ s, { v : β → M | v (a i) < v (x i) ∧ v (x i) < v (b i) }) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i t _ ih =>
        simp only [Finset.set_biInter_insert]
        exact ((definable_lt L (M := M) (a i) (x i)).inter
          (definable_lt L (M := M) (x i) (b i))).inter ih
    convert hstep Finset.univ using 1
    ext v
    simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_ofPred_eq]
  -- `w ∈ A ∧ a < w < b`
  have hw_hyp : (Set.univ : Set M).Definable L
      { v : α3 → M | (∀ i : Fin n, v (Sum.inl (Sum.inr (Sum.inl i))) < v (Sum.inr i) ∧
        v (Sum.inr i) < v (Sum.inl (Sum.inr (Sum.inr i)))) ∧ v ∘ Sum.inr ∈ A } :=
    (hBox (fun i ↦ Sum.inl (Sum.inr (Sum.inl i))) Sum.inr
      (fun i ↦ Sum.inl (Sum.inr (Sum.inr i)))).inter (hDom.preimage_comp Sum.inr)
  -- `p < f w < q`
  have hfw_pq : (Set.univ : Set M).Definable L
      { v : α3 → M | v ∘ Sum.inr ∈ A ∧
        v (Sum.inl (Sum.inl (Sum.inr 0))) < f (v ∘ Sum.inr) ∧
        f (v ∘ Sum.inr) < v (Sum.inl (Sum.inl (Sum.inr 1))) } := by
    have hg := hf.definable_graph_coords (α := α3 ⊕ Unit) (fun i ↦ Sum.inl (Sum.inr i)) (Sum.inr ())
    have h1 := definable_lt L (M := M) (α := α3 ⊕ Unit)
      (Sum.inl (Sum.inl (Sum.inl (Sum.inr 0)))) (Sum.inr ())
    have h2 := definable_lt L (M := M) (α := α3 ⊕ Unit)
      (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl (Sum.inr 1))))
    have h := definable_exists (hg.inter (h1.inter h2))
    convert h using 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
    have hcomp : ∀ u : Unit → M, Sum.elim v u ∘ (fun i : Fin n ↦ Sum.inl (Sum.inr i)) = v ∘ Sum.inr :=
      fun u ↦ by funext i; rfl
    simp only [hcomp]
    exact ⟨fun ⟨hA, hp, hq⟩ ↦ ⟨fun _ ↦ f (v ∘ Sum.inr), ⟨hA, rfl⟩, hp, hq⟩,
      fun ⟨u, ⟨hA, hu⟩, hp, hq⟩ ↦ ⟨hA, hu.symm ▸ hp, hu.symm ▸ hq⟩⟩
  have hAll_w := definable_forall (definable_imp hw_hyp hfw_pq)
  have hab_z := hBox (β := α2) (fun i ↦ Sum.inr (Sum.inl i))
    (fun i ↦ Sum.inl (Sum.inl i)) (fun i ↦ Sum.inr (Sum.inr i))
  have hEx_ab := definable_exists (hab_z.inter hAll_w)
  -- `p < f z < q`
  have hfz_pq : (Set.univ : Set M).Definable L
      { v : α1 → M | v ∘ Sum.inl ∈ A ∧
        v (Sum.inr 0) < f (v ∘ Sum.inl) ∧ f (v ∘ Sum.inl) < v (Sum.inr 1) } := by
    have hg := hf.definable_graph_coords (α := α1 ⊕ Unit) (fun i ↦ Sum.inl (Sum.inl i)) (Sum.inr ())
    have h1 := definable_lt L (M := M) (α := α1 ⊕ Unit) (Sum.inl (Sum.inr 0)) (Sum.inr ())
    have h2 := definable_lt L (M := M) (α := α1 ⊕ Unit) (Sum.inr ()) (Sum.inl (Sum.inr 1))
    have h := definable_exists (hg.inter (h1.inter h2))
    convert h using 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
    have hcomp : ∀ u : Unit → M, Sum.elim v u ∘ (fun i : Fin n ↦ Sum.inl (Sum.inl i)) = v ∘ Sum.inl :=
      fun u ↦ by funext i; rfl
    simp only [hcomp]
    exact ⟨fun ⟨hA, hp, hq⟩ ↦ ⟨fun _ ↦ f (v ∘ Sum.inl), ⟨hA, rfl⟩, hp, hq⟩,
      fun ⟨u, ⟨hA, hu⟩, hp, hq⟩ ↦ ⟨hA, hu.symm ▸ hp, hu.symm ▸ hq⟩⟩
  have hAll_pq := definable_forall (definable_imp hfz_pq hEx_ab)
  convert hDom.inter hAll_pq using 1
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  have hcomp1 : ∀ pq : Fin 2 → M, Sum.elim z pq ∘ Sum.inl = z := fun pq ↦ by funext i; rfl
  constructor
  · rintro ⟨hzA, hcont⟩
    refine ⟨hzA, fun pq ⟨_, hp, hq⟩ ↦ ?_⟩
    simp only [hcomp1, Sum.elim_inr] at hp hq
    have hpre := hcont (Ioo_mem_nhds hp hq)
    rw [Filter.mem_map, mem_nhdsWithin] at hpre
    obtain ⟨U, hUo, hzU, hUsub⟩ := hpre
    have hzInt : z ∈ interior U := by rwa [hUo.interior_eq]
    obtain ⟨a, b, hab, hbox⟩ := (mem_interior_iff_ordered_box U z).mp hzInt
    refine ⟨Sum.elim a b, hab, fun w ⟨hwbox, hwA⟩ ↦ ?_⟩
    have hw_comp : Sum.elim (Sum.elim (Sum.elim z pq) (Sum.elim a b)) w ∘ Sum.inr = w := by
      funext i; rfl
    have hwbox' : ∀ i : Fin n, a i < w i ∧ w i < b i := hwbox
    have hwA' : w ∈ A := by rwa [hw_comp] at hwA
    have hfw := hUsub ⟨hbox w hwbox', hwA'⟩
    show Sum.elim (Sum.elim (Sum.elim z pq) (Sum.elim a b)) w ∘ Sum.inr ∈ A ∧
      pq 0 < f (Sum.elim (Sum.elim (Sum.elim z pq) (Sum.elim a b)) w ∘ Sum.inr) ∧
      f (Sum.elim (Sum.elim (Sum.elim z pq) (Sum.elim a b)) w ∘ Sum.inr) < pq 1
    rw [hw_comp]
    exact ⟨hwA', hfw.1, hfw.2⟩
  · rintro ⟨hzA, hfo⟩
    refine ⟨hzA, ?_⟩
    rw [ContinuousWithinAt, tendsto_order]
    constructor
    · intro p hp
      obtain ⟨q, hq⟩ := exists_gt (f z)
      obtain ⟨ab, hab, hall⟩ := hfo ![p, q] (by simpa only [hcomp1, Sum.elim_inl, Sum.elim_inr] using ⟨hzA, hp, hq⟩)
      have hab' : ∀ i : Fin n, ab (Sum.inl i) < z i ∧ z i < ab (Sum.inr i) := hab
      let boxSet : Set (Fin n → M) := Set.univ.pi fun i ↦ Ioo (ab (Sum.inl i)) (ab (Sum.inr i))
      have hbox_open : IsOpen boxSet :=
        isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_Ioo
      have hz_box : z ∈ boxSet := fun i _ ↦ hab' i
      refine Filter.mem_of_superset
        (mem_nhdsWithin.2 ⟨boxSet, hbox_open, hz_box, Subset.rfl⟩) ?_
      rintro w ⟨hwbox, hwA⟩
      have hw_res := hall w ⟨fun i ↦ hwbox i trivial, hwA⟩
      have hw_comp : Sum.elim (Sum.elim (Sum.elim z ![p, q]) ab) w ∘ Sum.inr = w := by
        funext i; rfl
      have hres : p < f w ∧ f w < q := by
        have h1 : Sum.elim (Sum.elim (Sum.elim z ![p, q]) ab) w ∘ Sum.inr ∈ A ∧
            p < f (Sum.elim (Sum.elim (Sum.elim z ![p, q]) ab) w ∘ Sum.inr) ∧
            f (Sum.elim (Sum.elim (Sum.elim z ![p, q]) ab) w ∘ Sum.inr) < q := hw_res
        rw [hw_comp] at h1
        exact h1.2
      exact hres.1
    · intro q hq
      obtain ⟨p, hp⟩ := exists_lt (f z)
      obtain ⟨ab, hab, hall⟩ := hfo ![p, q] (by simpa only [hcomp1, Sum.elim_inl, Sum.elim_inr] using ⟨hzA, hp, hq⟩)
      have hab' : ∀ i : Fin n, ab (Sum.inl i) < z i ∧ z i < ab (Sum.inr i) := hab
      let boxSet : Set (Fin n → M) := Set.univ.pi fun i ↦ Ioo (ab (Sum.inl i)) (ab (Sum.inr i))
      have hbox_open : IsOpen boxSet :=
        isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_Ioo
      have hz_box : z ∈ boxSet := fun i _ ↦ hab' i
      refine Filter.mem_of_superset
        (mem_nhdsWithin.2 ⟨boxSet, hbox_open, hz_box, Subset.rfl⟩) ?_
      rintro w ⟨hwbox, hwA⟩
      have hw_res := hall w ⟨fun i ↦ hwbox i trivial, hwA⟩
      have hw_comp : Sum.elim (Sum.elim (Sum.elim z ![p, q]) ab) w ∘ Sum.inr = w := by
        funext i; rfl
      have hres : p < f w ∧ f w < q := by
        have h1 : Sum.elim (Sum.elim (Sum.elim z ![p, q]) ab) w ∘ Sum.inr ∈ A ∧
            p < f (Sum.elim (Sum.elim (Sum.elim z ![p, q]) ab) w ∘ Sum.inr) ∧
            f (Sum.elim (Sum.elim (Sum.elim z ![p, q]) ab) w ∘ Sum.inr) < q := hw_res
        rw [hw_comp] at h1
        exact h1.2
      exact hres.2

end MultivariateDefinability

/-! ### Cells and cell decompositions -/

section Cells

/-- Raw cell data in `Fin n → M`, defined inductively on `n` (van den Dries, Ch. 3 §2.3).
Validity (definability, continuity, and `lo < hi`) is separated into `RawCell.IsValid`. -/
inductive RawCell (M : Type w) : ℕ → Type w
  | zero : RawCell M 0
  | graph {m : ℕ} (base : RawCell M m) (f : (Fin m → M) → M) : RawCell M (m + 1)
  | band {m : ℕ} (base : RawCell M m) (lo hi : Option ((Fin m → M) → M)) : RawCell M (m + 1)

namespace RawCell

/-- The base cell of a cell in `M^{m+1}`. -/
def base {M : Type w} {m : ℕ} : RawCell M (m + 1) → RawCell M m
  | graph b _ => b
  | band b _ _ => b

/-- The dimension of a cell (number of `band` steps). -/
def dim {M : Type w} : {n : ℕ} → RawCell M n → ℕ
  | 0, zero => 0
  | _ + 1, graph b _ => b.dim
  | _ + 1, band b _ _ => b.dim + 1

theorem dim_le {M : Type w} : ∀ {n : ℕ} (c : RawCell M n), c.dim ≤ n
  | 0, zero => le_rfl
  | _ + 1, graph b _ => (dim_le b).trans (Nat.le_succ _)
  | _ + 1, band b _ _ => Nat.succ_le_succ (dim_le b)

/-- The underlying subset of `Fin n → M` cut out by a `RawCell`. -/
def carrier {M : Type w} [LinearOrder M] : {n : ℕ} → RawCell M n → Set (Fin n → M)
  | 0, zero => Set.univ
  | m + 1, graph b f => { z | Fin.init z ∈ b.carrier ∧ z (Fin.last m) = f (Fin.init z) }
  | m + 1, band b lo hi =>
      { z | Fin.init z ∈ b.carrier ∧
        (∀ g, lo = some g → g (Fin.init z) < z (Fin.last m)) ∧
        (∀ h, hi = some h → z (Fin.last m) < h (Fin.init z)) }

/-- Validity of a `RawCell` in `(M, L)`: all bounding/graph functions are definable and continuous
on the base cell, and `lo < hi` pointwise on the base cell whenever both bounds are present. -/
def IsValid (L : Language.{u, v}) {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] : {n : ℕ} → RawCell M n → Prop
  | 0, zero => True
  | _ + 1, graph b f => b.IsValid L ∧ DefinableFn L b.carrier f ∧ ContinuousOn f b.carrier
  | _ + 1, band b lo hi =>
      b.IsValid L ∧
      (∀ g, lo = some g → DefinableFn L b.carrier g ∧ ContinuousOn g b.carrier) ∧
      (∀ h, hi = some h → DefinableFn L b.carrier h ∧ ContinuousOn h b.carrier) ∧
      (∀ g h, lo = some g → hi = some h → ∀ x ∈ b.carrier, g x < h x)

theorem IsValid.base {L : Language.{u, v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] {m : ℕ} {c : RawCell M (m + 1)} (hc : c.IsValid L) :
    c.base.IsValid L := by
  cases c with
  | graph _ _ => exact hc.1
  | band _ _ _ => exact hc.1

theorem mem_base_of_mem {M : Type w} [LinearOrder M] {m : ℕ} {c : RawCell M (m + 1)}
    {z : Fin (m + 1) → M} (hz : z ∈ c.carrier) : Fin.init z ∈ c.base.carrier := by
  cases c with
  | graph _ _ => exact hz.1
  | band _ _ _ => exact hz.1

/-- Every valid cell in an endpoint-free dense linear order is nonempty. -/
theorem nonempty {L : Language.{u, v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] [TopologicalSpace M] :
    ∀ {n : ℕ} {c : RawCell M n}, c.IsValid L → c.carrier.Nonempty
  | 0, zero, _ => ⟨Fin.elim0, trivial⟩
  | _ + 1, graph b f, hc => by
    obtain ⟨x, hx⟩ := nonempty hc.1
    exact ⟨Fin.snoc x (f x), by simp [carrier, hx]⟩
  | _ + 1, band b lo hi, hc => by
    obtain ⟨x, hx⟩ := nonempty hc.1
    cases lo with
    | none =>
      cases hi with
      | none =>
        obtain ⟨y⟩ := ‹Nonempty M›
        exact ⟨Fin.snoc x y, by simp [carrier, hx]⟩
      | some h =>
        obtain ⟨y, hy⟩ := exists_lt (h x)
        exact ⟨Fin.snoc x y, by simp [carrier, hx, hy]⟩
    | some g =>
      cases hi with
      | none =>
        obtain ⟨y, hy⟩ := exists_gt (g x)
        exact ⟨Fin.snoc x y, by simp [carrier, hx, hy]⟩
      | some h =>
        obtain ⟨y, hy1, hy2⟩ := exists_between (hc.2.2.2 g h rfl rfl x hx)
        exact ⟨Fin.snoc x y, by simp [carrier, hx, hy1, hy2]⟩

/-- Every valid cell has a nonempty fiber over every point of its base cell. -/
theorem exists_snoc_mem {L : Language.{u, v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] [TopologicalSpace M]
    {m : ℕ} {c : RawCell M (m + 1)} (hc : c.IsValid L) {x : Fin m → M} (hx : x ∈ c.base.carrier) :
    ∃ y : M, Fin.snoc x y ∈ c.carrier := by
  cases c with
  | graph b f => exact ⟨f x, by simpa [carrier, base] using hx⟩
  | band b lo hi =>
    rcases hc with ⟨_, _, _, hlt⟩
    cases lo with
    | none =>
      cases hi with
      | none =>
        obtain ⟨y⟩ := ‹Nonempty M›
        exact ⟨y, by simpa [carrier, base] using hx⟩
      | some h =>
        obtain ⟨y, hy⟩ := exists_lt (h x)
        exact ⟨y, by simpa [carrier, base, hy] using hx⟩
    | some g =>
      cases hi with
      | none =>
        obtain ⟨y, hy⟩ := exists_gt (g x)
        exact ⟨y, by simpa [carrier, base, hy] using hx⟩
      | some h =>
        obtain ⟨y, hy1, hy2⟩ := exists_between (hlt g h rfl rfl x hx)
        exact ⟨y, by simpa [carrier, base, hy1, hy2] using hx⟩

/-- Every valid band cell has an infinite fiber over every point of its base cell. -/
theorem infinite_fiber_band {L : Language.{u, v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] [TopologicalSpace M]
    {m : ℕ} {b : RawCell M m} {lo hi : Option ((Fin m → M) → M)}
    (hc : (RawCell.band b lo hi).IsValid L) {x : Fin m → M} (hx : x ∈ b.carrier) :
    { y : M | Fin.snoc x y ∈ (RawCell.band b lo hi).carrier }.Infinite := by
  rcases hc with ⟨_, _, _, hlt⟩
  cases lo with
  | none =>
    cases hi with
    | none =>
      obtain ⟨y⟩ := ‹Nonempty M›
      obtain ⟨z, hyz⟩ := exists_gt y
      exact (ioo_infinite hyz).mono fun t _ ↦ by simp [carrier, hx]
    | some h =>
      obtain ⟨z, hzh⟩ := exists_lt (h x)
      obtain ⟨y, hyz⟩ := exists_lt z
      exact (ioo_infinite hyz).mono fun t ht ↦ by simp [carrier, hx, ht.2.trans hzh]
  | some g =>
    cases hi with
    | none =>
      obtain ⟨y, hgy⟩ := exists_gt (g x)
      obtain ⟨z, hyz⟩ := exists_gt y
      exact (ioo_infinite hyz).mono fun t ht ↦ by simp [carrier, hx, hgy.trans ht.1]
    | some h =>
      exact (ioo_infinite (hlt g h rfl rfl x hx)).mono fun t ht ↦ by
        simp [carrier, hx, ht.1, ht.2]

/-- Every valid cell is parametrically definable. -/
theorem definable {L : Language.{u, v}} [L.IsOrdered] {M : Type w} [L.Structure M] [LinearOrder M]
    [L.OrderedStructure M] [TopologicalSpace M] :
    ∀ {n : ℕ} {c : RawCell M n}, c.IsValid L → (Set.univ : Set M).Definable L c.carrier
  | 0, zero, _ => Set.definable_univ
  | _ + 1, graph b f, hc => by
    have hf : (Set.univ : Set M).Definable L
        { z : Fin (_ + 1) → M | Fin.init z ∈ b.carrier ∧ f (Fin.init z) = z (Fin.last _) } := hc.2.1
    convert hf using 1
    ext z
    simp [carrier, eq_comm]
  | _ + 1, band b lo hi, hc => by
    rcases hc with ⟨hb, hlo, hhi, _⟩
    have hb_def : (Set.univ : Set M).Definable L { z : Fin (_ + 1) → M | Fin.init z ∈ b.carrier } :=
      definable_preimage_init (definable hb)
    have hlo_def : (Set.univ : Set M).Definable L
        { z : Fin (_ + 1) → M | Fin.init z ∈ b.carrier ∧
          ∀ g, lo = some g → g (Fin.init z) < z (Fin.last _) } := by
      cases lo with
      | none =>
        convert hb_def using 1; ext z; simp
      | some g =>
        convert (hlo g rfl).1.definable_lt_last using 1; ext z; simp
    have hhi_def : (Set.univ : Set M).Definable L
        { z : Fin (_ + 1) → M | Fin.init z ∈ b.carrier ∧
          ∀ h, hi = some h → z (Fin.last _) < h (Fin.init z) } := by
      cases hi with
      | none =>
        convert hb_def using 1; ext z; simp
      | some h =>
        convert (hhi h rfl).1.definable_last_lt using 1; ext z; simp
    convert hlo_def.inter hhi_def using 1
    ext z
    simp only [carrier, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto

/-- A valid cell of full dimension `c.dim = n` is open in `Fin n → M`. -/
theorem isOpen_of_dim_eq {L : Language.{u, v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [DenselyOrdered M] [TopologicalSpace M] [OrderTopology M] :
    ∀ {n : ℕ} {c : RawCell M n}, c.IsValid L → c.dim = n → IsOpen c.carrier
  | 0, zero, _, _ => isOpen_univ
  | m + 1, graph b _, _, hdim => by
    have hle := b.dim_le
    simp only [dim] at hdim
    omega
  | m + 1, band b lo hi, hc, hdim => by
    rcases hc with ⟨hb, hlo, hhi, _⟩
    simp only [dim, Nat.add_right_cancel_iff] at hdim
    have hb_open : IsOpen b.carrier := isOpen_of_dim_eq hb hdim
    have hinit : Continuous (Fin.init : (Fin (m + 1) → M) → (Fin m → M)) :=
      continuous_pi fun i ↦ continuous_apply i.castSucc
    have hlast : Continuous (fun z : Fin (m + 1) → M ↦ z (Fin.last m)) :=
      continuous_apply (Fin.last m)
    have h1 : IsOpen { z : Fin (m + 1) → M | Fin.init z ∈ b.carrier } :=
      hb_open.preimage hinit
    have hlo_open : IsOpen { z : Fin (m + 1) → M | Fin.init z ∈ b.carrier ∧
        ∀ g, lo = some g → g (Fin.init z) < z (Fin.last m) } := by
      cases lo with
      | none => convert h1 using 1; ext z; simp
      | some g =>
        rw [isOpen_iff_mem_nhds]
        rintro z ⟨hzb, hgz⟩
        obtain ⟨mid, hm1, hm2⟩ := exists_between (hgz g rfl)
        have hg_cont : ContinuousAt (fun w : Fin (m + 1) → M ↦ g (Fin.init w)) z :=
          ((hlo g rfl).2.continuousAt (hb_open.mem_nhds hzb)).comp hinit.continuousAt
        have hlt_nhds : ∀ᶠ w in nhds z, g (Fin.init w) < w (Fin.last m) :=
          Filter.mem_of_superset
            (Filter.inter_mem (hg_cont (Iio_mem_nhds hm1)) (hlast.continuousAt (Ioi_mem_nhds hm2)))
            fun w ⟨h1, h2⟩ ↦ lt_trans h1 h2
        exact Filter.mem_of_superset (Filter.inter_mem (h1.mem_nhds hzb) hlt_nhds) fun w ⟨hwb, hgw⟩ ↦
          ⟨hwb, fun g' hg' ↦ by cases hg'; exact hgw⟩
    have hhi_open : IsOpen { z : Fin (m + 1) → M | Fin.init z ∈ b.carrier ∧
        ∀ h, hi = some h → z (Fin.last m) < h (Fin.init z) } := by
      cases hi with
      | none => convert h1 using 1; ext z; simp
      | some h =>
        rw [isOpen_iff_mem_nhds]
        rintro z ⟨hzb, hzh⟩
        obtain ⟨mid, hm1, hm2⟩ := exists_between (hzh h rfl)
        have hh_cont : ContinuousAt (fun w : Fin (m + 1) → M ↦ h (Fin.init w)) z :=
          ((hhi h rfl).2.continuousAt (hb_open.mem_nhds hzb)).comp hinit.continuousAt
        have hlt_nhds : ∀ᶠ w in nhds z, w (Fin.last m) < h (Fin.init w) :=
          Filter.mem_of_superset
            (Filter.inter_mem (hlast.continuousAt (Iio_mem_nhds hm1)) (hh_cont (Ioi_mem_nhds hm2)))
            fun w ⟨h1, h2⟩ ↦ lt_trans h1 h2
        exact Filter.mem_of_superset (Filter.inter_mem (h1.mem_nhds hzb) hlt_nhds) fun w ⟨hwb, hwh⟩ ↦
          ⟨hwb, fun h' hh' ↦ by cases hh'; exact hwh⟩
    convert hlo_open.inter hhi_open using 1
    ext z
    simp only [carrier, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto

/-- **Dimension monotonicity for cell inclusion:** if `d.carrier ⊆ c.carrier`, then `d.dim ≤ c.dim`. -/
theorem dim_le_of_subset {L : Language.{u, v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] [TopologicalSpace M] :
    ∀ {n : ℕ} {d c : RawCell M n}, d.IsValid L → c.IsValid L →
      d.carrier ⊆ c.carrier → d.dim ≤ c.dim
  | 0, zero, zero, _, _, _ => le_rfl
  | m + 1, d, c, hd, hc, hsub => by
    have hbase_sub : d.base.carrier ⊆ c.base.carrier := by
      intro x hx
      obtain ⟨y, hy⟩ := exists_snoc_mem hd hx
      have hmem := mem_base_of_mem (hsub hy)
      rwa [Fin.init_snoc] at hmem
    have hbase_dim : d.base.dim ≤ c.base.dim := dim_le_of_subset hd.base hc.base hbase_sub
    cases d with
    | graph bd fd =>
      cases c with
      | graph bc fc => exact hbase_dim
      | band bc loc hic => exact hbase_dim.trans (Nat.le_succ _)
    | band bd lod hid =>
      cases c with
      | band bc loc hic => exact Nat.succ_le_succ hbase_dim
      | graph bc fc =>
        exfalso
        obtain ⟨x, hx⟩ := nonempty hd.base
        have hinf := infinite_fiber_band hd hx
        have hsub_sing : { y : M | Fin.snoc x y ∈ (band bd lod hid).carrier } ⊆ {fc x} := by
          intro y hy
          have hmem := hsub hy
          simp only [carrier, Fin.init_snoc, Fin.snoc_last, Set.mem_ofPred_eq] at hmem
          exact hmem.2
        exact hinf ((finite_singleton (fc x)).subset hsub_sing)

/-- **Finite cell covering bound:** if a valid cell `d` is covered by a finite family of valid
cells `{ c i | i ∈ s }`, then at least one `c i` has `d.dim ≤ (c i).dim`. -/
theorem subset_finite_union_exists_dim_ge {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]
    [TopologicalSpace M] :
    ∀ {n : ℕ} {d : RawCell M n} {ι : Type*} {s : Finset ι} {C : ι → RawCell M n},
      d.IsValid L → (∀ i ∈ s, (C i).IsValid L) →
      d.carrier ⊆ ⋃ i ∈ s, (C i).carrier → ∃ i ∈ s, d.dim ≤ (C i).dim
  | 0, zero, _, s, C, _, _, hcov => by
    have h0 := hcov (mem_univ (Fin.elim0 : Fin 0 → M))
    rcases mem_iUnion₂.mp h0 with ⟨i, hi, _⟩
    exact ⟨i, hi, Nat.zero_le _⟩
  | m + 1, d, ι, s, C, hd, hC, hcov => by
    classical
    cases d with
    | graph bd fd =>
      have hbase_cov : bd.carrier ⊆ ⋃ i ∈ s, (C i).base.carrier := by
        intro x hx
        have hx' : Fin.snoc x (fd x) ∈ (graph bd fd).carrier := by simp [carrier, hx]
        rcases mem_iUnion₂.mp (hcov hx') with ⟨i, hi, hmem⟩
        have hbi := mem_base_of_mem hmem
        rw [Fin.init_snoc] at hbi
        exact mem_iUnion₂.mpr ⟨i, hi, hbi⟩
      obtain ⟨i, hi, hdim⟩ :=
        subset_finite_union_exists_dim_ge hd.base (fun i hi ↦ (hC i hi).base) hbase_cov
      refine ⟨i, hi, hdim.trans ?_⟩
      cases C i <;> simp [dim, base]
    | band bd lod hid =>
      let isBand : RawCell M (m + 1) → Prop
        | graph _ _ => False
        | band _ _ _ => True
      let sBand : Finset ι := s.filter fun i ↦ isBand (C i)
      have hbase_cov : bd.carrier ⊆ ⋃ i ∈ sBand, (C i).base.carrier := by
        intro x hx
        have hinf := infinite_fiber_band hd hx
        -- The union of all graph fibers over `x` is finite.
        have hgraph_fin : (⋃ i ∈ s.filter (fun i ↦ ¬ isBand (C i)),
            { y : M | Fin.snoc x y ∈ (C i).carrier }).Finite := by
          refine (s.filter _).finite_toSet.biUnion fun i hi ↦ ?_
          have hnot : ¬ isBand (C i) := (Finset.mem_filter.mp hi).2
          cases hCi : C i with
          | band _ _ _ => exact (hnot (hCi ▸ trivial)).elim
          | graph bi fi =>
            refine (finite_singleton (fi x)).subset fun y hy ↦ ?_
            simp only [carrier, Fin.init_snoc, Fin.snoc_last, Set.mem_ofPred_eq] at hy
            exact hy.2
        have hne : ({ y : M | Fin.snoc x y ∈ (band bd lod hid).carrier } \
            ⋃ i ∈ s.filter (fun i ↦ ¬ isBand (C i)),
              { y : M | Fin.snoc x y ∈ (C i).carrier }).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
          exact hinf (hgraph_fin.subset hemp)
        obtain ⟨y, hy_in, hy_not⟩ := hne
        rcases mem_iUnion₂.mp (hcov hy_in) with ⟨i, hi, hy_Ci⟩
        have hib : isBand (C i) := by
          by_contra hnot
          exact hy_not (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hnot⟩, hy_Ci⟩)
        have hbi := mem_base_of_mem hy_Ci
        rw [Fin.init_snoc] at hbi
        exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hib⟩, hbi⟩
      obtain ⟨i, hi, hdim⟩ := subset_finite_union_exists_dim_ge hd.base
        (fun i hi ↦ (hC i (Finset.mem_filter.mp hi).1).base) hbase_cov
      rcases Finset.mem_filter.mp hi with ⟨his, hib⟩
      refine ⟨i, his, ?_⟩
      cases hCi : C i with
      | graph _ _ => exact (hCi ▸ hib).elim
      | band bi loi hii =>
        simp only [dim, base, hCi] at hdim ⊢
        exact Nat.succ_le_succ hdim

/-- **Relative openness of equal-dimension subcells:** if `d` and `c` are valid cells with
`d.carrier ⊆ c.carrier` and `d.dim = c.dim`, then `d.carrier` is relatively open in `c.carrier`
(i.e. `∃ U, IsOpen U ∧ d.carrier = U ∩ c.carrier`). -/
theorem isOpen_in_of_subset_of_dim_eq {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]
    [TopologicalSpace M] [OrderTopology M] :
    ∀ {n : ℕ} {d c : RawCell M n}, d.IsValid L → c.IsValid L →
      d.carrier ⊆ c.carrier → d.dim = c.dim →
      ∃ U : Set (Fin n → M), IsOpen U ∧ d.carrier = U ∩ c.carrier
  | 0, zero, zero, _, _, _, _ => ⟨Set.univ, isOpen_univ, by simp [carrier]⟩
  | m + 1, d, c, hd, hc, hsub, hdim => by
    have hbase_sub : d.base.carrier ⊆ c.base.carrier := by
      intro x hx
      obtain ⟨y, hy⟩ := exists_snoc_mem hd hx
      have hmem := mem_base_of_mem (hsub hy)
      rwa [Fin.init_snoc] at hmem
    have hbase_dim_le : d.base.dim ≤ c.base.dim := dim_le_of_subset hd.base hc.base hbase_sub
    have hinit : Continuous (Fin.init : (Fin (m + 1) → M) → (Fin m → M)) :=
      continuous_pi fun i ↦ continuous_apply i.castSucc
    have hlast : Continuous (fun z : Fin (m + 1) → M ↦ z (Fin.last m)) :=
      continuous_apply (Fin.last m)
    cases d with
    | graph bd fd =>
      cases c with
      | band bc loc hic =>
        simp only [dim, base] at hdim hbase_dim_le
        omega
      | graph bc fc =>
        simp only [dim, base] at hdim hbase_sub
        obtain ⟨U0, hU0, hEq0⟩ := isOpen_in_of_subset_of_dim_eq hd.1 hc.1 hbase_sub hdim
        refine ⟨Fin.init ⁻¹' U0, hU0.preimage hinit, ?_⟩
        ext z
        simp only [carrier, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hzb, hzf⟩
          have h1 : Fin.init z ∈ U0 ∩ bc.carrier := hEq0 ▸ hzb
          have h2 : z ∈ (graph bc fc).carrier := hsub ⟨hzb, hzf⟩
          exact ⟨h1.1, h1.2, h2.2⟩
        · rintro ⟨hzU, hzc, hzf⟩
          have hzb : Fin.init z ∈ bd.carrier := hEq0.symm ▸ ⟨hzU, hzc⟩
          have hsnoc : Fin.snoc (Fin.init z) (fd (Fin.init z)) ∈ (graph bc fc).carrier :=
            hsub (by simp [carrier, hzb])
          simp only [carrier, Fin.init_snoc, Fin.snoc_last, Set.mem_ofPred_eq] at hsnoc
          exact ⟨hzb, hzf.trans hsnoc.2.symm⟩
    | band bd lod hid =>
      cases c with
      | graph bc fc =>
        exfalso
        obtain ⟨x, hx⟩ := nonempty hd.1
        have hinf := infinite_fiber_band hd hx
        have hsub_sing : { y : M | Fin.snoc x y ∈ (band bd lod hid).carrier } ⊆ {fc x} := by
          intro y hy
          have hmem := hsub hy
          simp only [carrier, Fin.init_snoc, Fin.snoc_last, Set.mem_ofPred_eq] at hmem
          exact hmem.2
        exact hinf ((finite_singleton (fc x)).subset hsub_sing)
      | band bc loc hic =>
        simp only [dim, base, Nat.add_right_cancel_iff] at hdim hbase_sub
        obtain ⟨U0, hU0, hEq0⟩ := isOpen_in_of_subset_of_dim_eq hd.1 hc.1 hbase_sub hdim
        -- In `(band bc loc hic).carrier`, membership in `(band bd lod hid).carrier` is open!
        let Ccar : Set (Fin (m + 1) → M) := (band bc loc hic).carrier
        have hSubOpen : IsOpen ((Subtype.val : Ccar → (Fin (m + 1) → M)) ⁻¹'
            (band bd lod hid).carrier) := by
          rw [isOpen_iff_mem_nhds]
          rintro ⟨z, hzc⟩ hzd
          have hzb : Fin.init z ∈ bd.carrier := hzd.1
          have hzU0 : Fin.init z ∈ U0 := (hEq0 ▸ hzb).1
          have hV0_open : IsOpen { w : Ccar | Fin.init w.1 ∈ U0 } :=
            hU0.preimage (hinit.comp continuous_subtype_val)
          have hlo_ev : ∀ᶠ w : Ccar in nhds ⟨z, hzc⟩,
              ∀ g, lod = some g → g (Fin.init w.1) < w.1 (Fin.last m) := by
            cases lod with
            | none => exact Filter.Eventually.of_forall fun _ _ h ↦ by cases h
            | some g =>
              obtain ⟨mid, hm1, hm2⟩ := exists_between (hzd.2.1 g rfl)
              have hg_cont : ContinuousAt (fun w : Ccar ↦ g (Fin.init w.1)) ⟨z, hzc⟩ := by
                have hmap : Tendsto (fun w : Ccar ↦ Fin.init w.1) (nhds ⟨z, hzc⟩)
                    (nhdsWithin (Fin.init z) bd.carrier) := by
                  rw [tendsto_nhdsWithin_iff]
                  refine ⟨(hinit.comp continuous_subtype_val).continuousAt, ?_⟩
                  exact Filter.mem_of_superset (hV0_open.mem_nhds hzU0) fun w hw ↦
                    hEq0.symm ▸ ⟨hw, w.2.1⟩
                exact Filter.Tendsto.comp ((hd.2.1 g rfl).2 (Fin.init z) hzb) hmap
              have hlt : ∀ᶠ w : Ccar in nhds ⟨z, hzc⟩, g (Fin.init w.1) < w.1 (Fin.last m) :=
                Filter.mem_of_superset
                  (Filter.inter_mem (hg_cont (Iio_mem_nhds hm1))
                    ((hlast.comp continuous_subtype_val).continuousAt (Ioi_mem_nhds hm2)))
                  fun w ⟨h1, h2⟩ ↦ lt_trans h1 h2
              exact Filter.mem_of_superset hlt fun w hw g' hg' ↦ by cases hg'; exact hw
          have hhi_ev : ∀ᶠ w : Ccar in nhds ⟨z, hzc⟩,
              ∀ h, hid = some h → w.1 (Fin.last m) < h (Fin.init w.1) := by
            cases hid with
            | none => exact Filter.Eventually.of_forall fun _ _ h ↦ by cases h
            | some h =>
              obtain ⟨mid, hm1, hm2⟩ := exists_between (hzd.2.2 h rfl)
              have hh_cont : ContinuousAt (fun w : Ccar ↦ h (Fin.init w.1)) ⟨z, hzc⟩ := by
                have hmap : Tendsto (fun w : Ccar ↦ Fin.init w.1) (nhds ⟨z, hzc⟩)
                    (nhdsWithin (Fin.init z) bd.carrier) := by
                  rw [tendsto_nhdsWithin_iff]
                  refine ⟨(hinit.comp continuous_subtype_val).continuousAt, ?_⟩
                  exact Filter.mem_of_superset (hV0_open.mem_nhds hzU0) fun w hw ↦
                    hEq0.symm ▸ ⟨hw, w.2.1⟩
                exact Filter.Tendsto.comp ((hd.2.2.1 h rfl).2 (Fin.init z) hzb) hmap
              have hlt : ∀ᶠ w : Ccar in nhds ⟨z, hzc⟩, w.1 (Fin.last m) < h (Fin.init w.1) :=
                Filter.mem_of_superset
                  (Filter.inter_mem
                    ((hlast.comp continuous_subtype_val).continuousAt (Iio_mem_nhds hm1))
                    (hh_cont (Ioi_mem_nhds hm2)))
                  fun w ⟨h1, h2⟩ ↦ lt_trans h1 h2
              exact Filter.mem_of_superset hlt fun w hw h' hh' ↦ by cases hh'; exact hw
          exact Filter.mem_of_superset
            (Filter.inter_mem (hV0_open.mem_nhds hzU0) (Filter.inter_mem hlo_ev hhi_ev))
            fun w ⟨hwU, hwlo, hwhi⟩ ↦ ⟨hEq0.symm ▸ ⟨hwU, w.2.1⟩, hwlo, hwhi⟩
        rw [isOpen_induced_iff] at hSubOpen
        obtain ⟨U, hUo, hUEq⟩ := hSubOpen
        refine ⟨U, hUo, ?_⟩
        ext z
        constructor
        · intro hzd
          have hzc : z ∈ Ccar := hsub hzd
          have hmem : (⟨z, hzc⟩ : Ccar) ∈ Subtype.val ⁻¹' U := by
            rw [hUEq]; exact hzd
          exact ⟨hmem, hzc⟩
        · rintro ⟨hzU, hzc⟩
          have hmem : (⟨z, hzc⟩ : Ccar) ∈ Subtype.val ⁻¹' (band bd lod hid).carrier := by
            rw [← hUEq]; exact hzU
          exact hmem

/-- **Shrinking a cell into an open neighborhood:** if `c` is a valid cell in `M^n`, `U ⊆ M^n`
is open, and `x₀ ∈ U ∩ c.carrier`, then there is a valid cell `d` with `d.carrier ⊆ U ∩ c.carrier`,
`x₀ ∈ d.carrier`, and `d.dim = c.dim`. -/
theorem exists_cell_subset_open_inter {L : Language.{u, v}} [L.IsOrdered] {M : Type w}
    [L.Structure M] [LinearOrder M] [L.OrderedStructure M] [DenselyOrdered M] [NoMinOrder M]
    [NoMaxOrder M] [Nonempty M] [TopologicalSpace M] [OrderTopology M] :
    ∀ {n : ℕ} {c : RawCell M n}, c.IsValid L →
      ∀ {U : Set (Fin n → M)}, IsOpen U → ∀ {x₀ : Fin n → M}, x₀ ∈ U → x₀ ∈ c.carrier →
      ∃ d : RawCell M n, d.IsValid L ∧ d.carrier ⊆ U ∩ c.carrier ∧ x₀ ∈ d.carrier ∧ d.dim = c.dim
  | 0, zero, _, U, _, x₀, hxU, _ => by
    refine ⟨zero, trivial, fun z _ ↦ ⟨?_, trivial⟩, trivial, rfl⟩
    have hEq : z = x₀ := Subsingleton.elim z x₀
    exact hEq ▸ hxU
  | m + 1, c, hc, U, hUo, x₀, hxU, hxc => by
    -- Extract a product open box `V0 × Ioo p q ⊆ U` around `x₀`.
    have hxInt : x₀ ∈ interior U := by rwa [hUo.interior_eq]
    obtain ⟨a, b, hab, hbox⟩ := (mem_interior_iff_ordered_box U x₀).mp hxInt
    let V0 : Set (Fin m → M) := Set.univ.pi fun i ↦ Ioo (a i.castSucc) (b i.castSucc)
    have hV0_open : IsOpen V0 := isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_Ioo
    have hx0_V0 : Fin.init x₀ ∈ V0 := fun i _ ↦ hab i.castSucc
    let p := a (Fin.last m)
    let q := b (Fin.last m)
    have hpq_x0 : x₀ (Fin.last m) ∈ Ioo p q := hab (Fin.last m)
    have hbox_sub : ∀ w : Fin (m + 1) → M, Fin.init w ∈ V0 → w (Fin.last m) ∈ Ioo p q → w ∈ U := by
      intro w hw0 hwl
      refine hbox w fun i ↦ ?_
      refine Fin.lastCases ?_ ?_ i
      · exact hwl
      · intro j; exact hw0 j trivial
    cases c with
    | graph bc fc =>
      rcases hc with ⟨hbc, hfc_def, hfc_cont⟩
      have hfx0 : fc (Fin.init x₀) ∈ Ioo p q := hxc.2 ▸ hpq_x0
      have hpre := hfc_cont (Fin.init x₀) hxc.1 (Ioo_mem_nhds hfx0.1 hfx0.2)
      rw [Filter.mem_map, mem_nhdsWithin] at hpre
      obtain ⟨W, hWo, hxW, hWsub⟩ := hpre
      obtain ⟨d0, hd0_val, hd0_sub, hx0_d0, hd0_dim⟩ :=
        exists_cell_subset_open_inter hbc (hV0_open.inter hWo) ⟨hx0_V0, hxW⟩ hxc.1
      have hd0_bc : d0.carrier ⊆ bc.carrier := fun x hx ↦ (hd0_sub hx).2
      refine ⟨graph d0 fc, ⟨hd0_val, hfc_def.restrict (definable hd0_val) hd0_bc,
        hfc_cont.mono hd0_bc⟩, fun w hw ↦ ?_, ⟨hx0_d0, hxc.2⟩, hd0_dim⟩
      have hw_d0 := hd0_sub hw.1
      have hfw : fc (Fin.init w) ∈ Ioo p q := hWsub ⟨hw_d0.1.2, hw_d0.2⟩
      exact ⟨hbox_sub w hw_d0.1.1 (hw.2.symm ▸ hfw), ⟨hw_d0.2, hw.2⟩⟩
    | band bc loc hic =>
      rcases hc with ⟨hbc, hlo, hhi, _⟩
      -- Pick `p' < x₀ (last m) < q'` strictly inside `Ioo p q` AND strictly inside `(loc (init x₀), hic (init x₀))`.
      have hp'_ex : ∃ p' : M, p < p' ∧ p' < x₀ (Fin.last m) ∧
          (∀ g, loc = some g → g (Fin.init x₀) < p') := by
        cases loc with
        | none =>
          obtain ⟨p', hp1, hp2⟩ := exists_between hpq_x0.1
          exact ⟨p', hp1, hp2, fun _ h ↦ by cases h⟩
        | some g =>
          obtain ⟨p', hp1, hp2⟩ := exists_between (max_lt hpq_x0.1 (hxc.2.1 g rfl))
          exact ⟨p', lt_of_le_of_lt (le_max_left _ _) hp1, hp2, fun g' hg' ↦ by
            cases hg'; exact lt_of_le_of_lt (le_max_right _ _) hp1⟩
      have hq'_ex : ∃ q' : M, x₀ (Fin.last m) < q' ∧ q' < q ∧
          (∀ h, hic = some h → q' < h (Fin.init x₀)) := by
        cases hic with
        | none =>
          obtain ⟨q', hq1, hq2⟩ := exists_between hpq_x0.2
          exact ⟨q', hq1, hq2, fun _ h ↦ by cases h⟩
        | some h =>
          obtain ⟨q', hq1, hq2⟩ := exists_between (lt_min hpq_x0.2 (hxc.2.2 h rfl))
          exact ⟨q', hq1, lt_of_lt_of_le hq2 (min_le_left _ _), fun h' hh' ↦ by
            cases hh'; exact lt_of_lt_of_le hq2 (min_le_right _ _)⟩
      obtain ⟨p', hpp', hp'x, hp'g⟩ := hp'_ex
      obtain ⟨q', hxq', hq'q, hq'h⟩ := hq'_ex
      have hWlo_ex : ∃ Wlo : Set (Fin m → M), IsOpen Wlo ∧ Fin.init x₀ ∈ Wlo ∧
          ∀ x ∈ Wlo ∩ bc.carrier, ∀ g, loc = some g → g x < p' := by
        cases loc with
        | none => exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ h ↦ by cases h⟩
        | some g =>
          have hpre := (hlo g rfl).2 (Fin.init x₀) hxc.1 (Iio_mem_nhds (hp'g g rfl))
          rw [Filter.mem_map, mem_nhdsWithin] at hpre
          obtain ⟨W, hWo, hxW, hWsub⟩ := hpre
          exact ⟨W, hWo, hxW, fun x hx g' hg' ↦ by cases hg'; exact hWsub hx⟩
      have hWhi_ex : ∃ Whi : Set (Fin m → M), IsOpen Whi ∧ Fin.init x₀ ∈ Whi ∧
          ∀ x ∈ Whi ∩ bc.carrier, ∀ h, hic = some h → q' < h x := by
        cases hic with
        | none => exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ h ↦ by cases h⟩
        | some h =>
          have hpre := (hhi h rfl).2 (Fin.init x₀) hxc.1 (Ioi_mem_nhds (hq'h h rfl))
          rw [Filter.mem_map, mem_nhdsWithin] at hpre
          obtain ⟨W, hWo, hxW, hWsub⟩ := hpre
          exact ⟨W, hWo, hxW, fun x hx h' hh' ↦ by cases hh'; exact hWsub hx⟩
      obtain ⟨Wlo, hWlo_o, hxWlo, hWlo_sub⟩ := hWlo_ex
      obtain ⟨Whi, hWhi_o, hxWhi, hWhi_sub⟩ := hWhi_ex
      obtain ⟨d0, hd0_val, hd0_sub, hx0_d0, hd0_dim⟩ :=
        exists_cell_subset_open_inter hbc ((hV0_open.inter hWlo_o).inter hWhi_o)
          ⟨⟨hx0_V0, hxWlo⟩, hxWhi⟩ hxc.1
      have hd0_def := definable hd0_val
      refine ⟨band d0 (some fun _ ↦ p') (some fun _ ↦ q'),
        ⟨hd0_val,
         fun g hg ↦ by cases hg; exact ⟨definableFn_const L hd0_def p', continuousOn_const⟩,
         fun h hh ↦ by cases hh; exact ⟨definableFn_const L hd0_def q', continuousOn_const⟩,
         fun g h hg hh _ _ ↦ by cases hg; cases hh; exact hp'x.trans hxq'⟩,
        fun w hw ↦ ?_,
        ⟨hx0_d0, fun g hg ↦ by cases hg; exact hp'x, fun h hh ↦ by cases hh; exact hxq'⟩,
        by simp [dim, hd0_dim]⟩
      have hw0 := hd0_sub hw.1
      have hwl_p' : p' < w (Fin.last m) := hw.2.1 _ rfl
      have hwl_q' : w (Fin.last m) < q' := hw.2.2 _ rfl
      refine ⟨hbox_sub w hw0.1.1.1 ⟨hpp'.trans hwl_p', hwl_q'.trans hq'q⟩,
        hw0.2,
        fun g hg ↦ (hWlo_sub (Fin.init w) ⟨hw0.1.1.2, hw0.2⟩ g hg).trans hwl_p',
        fun h hh ↦ hwl_q'.trans (hWhi_sub (Fin.init w) ⟨hw0.1.2, hw0.2⟩ h hh)⟩

/-- **Nowhere-denseness of non-open cells:** every valid cell `c` in `M^n` with `c.dim < n`
satisfies `interior (closure c.carrier) = ∅`. -/
theorem interior_closure_eq_empty_of_dim_lt {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]
    [TopologicalSpace M] [OrderTopology M] :
    ∀ {n : ℕ} {c : RawCell M n}, c.IsValid L → c.dim < n → interior (closure c.carrier) = ∅
  | 0, zero, _, hlt => (Nat.not_lt_zero _ hlt).elim
  | m + 1, c, hc, hlt => by
    rw [eq_empty_iff_forall_notMem]
    intro x₀ hx₀
    obtain ⟨a, b, hab, hbox⟩ := (mem_interior_iff_ordered_box (closure c.carrier) x₀).mp hx₀
    let V0 : Set (Fin m → M) := Set.univ.pi fun i ↦ Ioo (a i.castSucc) (b i.castSucc)
    have hV0_open : IsOpen V0 := isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_Ioo
    have hx0_V0 : Fin.init x₀ ∈ V0 := fun i _ ↦ hab i.castSucc
    have hinit_cont : Continuous (Fin.init : (Fin (m + 1) → M) → (Fin m → M)) :=
      continuous_pi fun i ↦ continuous_apply i.castSucc
    -- Every `x ∈ V0` lies in `closure c.base.carrier`.
    have hV0_cl : V0 ⊆ closure c.base.carrier := by
      intro x hx
      have hsnoc_cl : Fin.snoc (α := fun _ ↦ M) x (x₀ (Fin.last m)) ∈ closure c.carrier := by
        refine hbox _ fun i ↦ ?_
        refine Fin.lastCases ?_ ?_ i
        · simpa using hab (Fin.last m)
        · intro j; simpa using hx j trivial
      have h1 : Fin.init (Fin.snoc (α := fun _ ↦ M) x (x₀ (Fin.last m))) ∈ Fin.init '' closure c.carrier :=
        ⟨_, hsnoc_cl, rfl⟩
      rw [Fin.init_snoc] at h1
      exact (image_closure_subset_closure_image hinit_cont h1 |>
        closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact mem_base_of_mem hw))
    cases c with
    | band bc loc hic =>
      simp only [dim, base] at hlt hV0_cl
      have hbc_lt : bc.dim < m := by omega
      have hInt_emp := interior_closure_eq_empty_of_dim_lt hc.1 hbc_lt
      have hmem : Fin.init x₀ ∈ interior (closure bc.carrier) :=
        mem_interior.mpr ⟨V0, hV0_cl, hV0_open, hx0_V0⟩
      rw [hInt_emp] at hmem
      exact hmem
    | graph bc fc =>
      by_cases hbc_lt : bc.dim < m
      · have hInt_emp := interior_closure_eq_empty_of_dim_lt hc.1 hbc_lt
        have hmem : Fin.init x₀ ∈ interior (closure bc.carrier) :=
          mem_interior.mpr ⟨V0, hV0_cl, hV0_open, hx0_V0⟩
        rw [hInt_emp] at hmem
        exact hmem
      · have hbc_eq : bc.dim = m := le_antisymm bc.dim_le (not_lt.mp hbc_lt)
        have hbc_open : IsOpen bc.carrier := isOpen_of_dim_eq hc.1 hbc_eq
        -- Since `Fin.init x₀ ∈ V0 ⊆ closure bc.carrier` and `V0` is open, `V0 ∩ bc.carrier` is nonempty!
        obtain ⟨x₁, hx₁_V0, hx₁_bc⟩ :=
          mem_closure_iff.mp (hV0_cl hx0_V0) V0 hV0_open hx0_V0
        let p := a (Fin.last m)
        let q := b (Fin.last m)
        have hpq : p < q := (hab (Fin.last m)).1.trans (hab (Fin.last m)).2
        -- Pick a point `y₁ ∈ Ioo p q` distinct from `fc x₁`, and separate `fc x₁` from an open subinterval.
        obtain ⟨y₁, hp1, h1q⟩ := exists_between hpq
        have hsep : ∃ (p' q' : M) (W : Set (Fin m → M)), p' < q' ∧ Ioo p' q' ⊆ Ioo p q ∧
            IsOpen W ∧ x₁ ∈ W ∧ W ⊆ V0 ∩ bc.carrier ∧ ∀ x ∈ W, fc x ∉ Ioo p' q' := by
          rcases lt_trichotomy (fc x₁) y₁ with hlt' | heq' | hgt'
          · obtain ⟨m', hm1, hm2⟩ := exists_between (max_lt hp1 hlt')
            have hpm' : p < m' := lt_of_le_of_lt (le_max_left _ _) hm1
            have hfm' : fc x₁ < m' := lt_of_le_of_lt (le_max_right _ _) hm1
            have hcont := hc.2.2.continuousAt (hbc_open.mem_nhds hx₁_bc)
            have hnhds := hcont (Iio_mem_nhds hfm')
            rw [Filter.mem_map, mem_nhds_iff] at hnhds
            obtain ⟨W0, hW0_sub, hW0_o, hxW0⟩ := hnhds
            refine ⟨m', q, W0 ∩ (V0 ∩ bc.carrier), hm2.trans h1q,
              fun t ht ↦ ⟨hpm'.trans ht.1, ht.2⟩,
              hW0_o.inter (hV0_open.inter hbc_open), ⟨hxW0, hx₁_V0, hx₁_bc⟩,
              inter_subset_right, fun x hx hmem ↦ not_lt_of_gt (hW0_sub hx.1) hmem.1⟩
          · obtain ⟨y₂, hy12, hy2q⟩ := exists_between h1q
            obtain ⟨m', hm1, hm2⟩ := exists_between hy12
            have hcont := hc.2.2.continuousAt (hbc_open.mem_nhds hx₁_bc)
            have hnhds := hcont (Iio_mem_nhds (heq'.symm ▸ hm1))
            rw [Filter.mem_map, mem_nhds_iff] at hnhds
            obtain ⟨W0, hW0_sub, hW0_o, hxW0⟩ := hnhds
            refine ⟨m', q, W0 ∩ (V0 ∩ bc.carrier), hm2.trans hy2q,
              fun t ht ↦ ⟨(hp1.trans hm1).trans ht.1, ht.2⟩,
              hW0_o.inter (hV0_open.inter hbc_open), ⟨hxW0, hx₁_V0, hx₁_bc⟩,
              inter_subset_right, fun x hx hmem ↦ not_lt_of_gt (hW0_sub hx.1) hmem.1⟩
          · obtain ⟨m', hm1, hm2⟩ := exists_between (lt_min h1q hgt')
            have hm'q : m' < q := lt_of_lt_of_le hm2 (min_le_left _ _)
            have hm'f : m' < fc x₁ := lt_of_lt_of_le hm2 (min_le_right _ _)
            have hcont := hc.2.2.continuousAt (hbc_open.mem_nhds hx₁_bc)
            have hnhds := hcont (Ioi_mem_nhds hm'f)
            rw [Filter.mem_map, mem_nhds_iff] at hnhds
            obtain ⟨W0, hW0_sub, hW0_o, hxW0⟩ := hnhds
            refine ⟨p, m', W0 ∩ (V0 ∩ bc.carrier), hp1.trans hm1,
              fun t ht ↦ ⟨ht.1, ht.2.trans hm'q⟩,
              hW0_o.inter (hV0_open.inter hbc_open), ⟨hxW0, hx₁_V0, hx₁_bc⟩,
              inter_subset_right, fun x hx hmem ↦ not_lt_of_gt (hW0_sub hx.1) hmem.2⟩
        obtain ⟨p', q', W, hp'q', hsub_pq, hWo, hx₁_W, hW_sub, hdisj⟩ := hsep
        obtain ⟨y₀, hy₀⟩ := exists_between hp'q'
        let O : Set (Fin (m + 1) → M) := (Fin.init ⁻¹' W) ∩ ((fun z ↦ z (Fin.last m)) ⁻¹' Ioo p' q')
        have hO_open : IsOpen O :=
          (hWo.preimage hinit_cont).inter (isOpen_Ioo.preimage (continuous_apply (Fin.last m)))
        have hz₀_O : Fin.snoc x₁ y₀ ∈ O := by simp [O, hx₁_W, hy₀]
        have hz₀_cl : Fin.snoc x₁ y₀ ∈ closure (graph bc fc).carrier := by
          refine hbox _ fun i ↦ ?_
          refine Fin.lastCases ?_ ?_ i
          · simpa using hsub_pq hy₀
          · intro j; simpa using (hW_sub hx₁_W).1 j trivial
        obtain ⟨z, hzO, hzc⟩ := mem_closure_iff.mp hz₀_cl O hO_open hz₀_O
        exact hdisj (Fin.init z) hzO.1 (hzc.2 ▸ hzO.2)

end RawCell

/-- A cell decomposition of `Fin n → M`: a finite partition of `Set.univ` into valid cells. -/
structure CellDecomp (L : Language.{u, v}) [L.IsOrdered] (M : Type w)
    [L.Structure M] [LinearOrder M] [TopologicalSpace M] (n : ℕ) where
  cells : Finset (RawCell M n)
  valid : ∀ c ∈ cells, c.IsValid L
  disjoint : ∀ c₁ ∈ cells, ∀ c₂ ∈ cells, c₁ ≠ c₂ → Disjoint c₁.carrier c₂.carrier
  cover : ∀ x : Fin n → M, ∃ c ∈ cells, x ∈ c.carrier

/-- A cell decomposition `𝒟` is compatible with `A : Set (Fin n → M)` if every cell of `𝒟` is
either contained in `A` or disjoint from `A`. -/
def CellDecomp.CompatibleWith {L : Language.{u, v}} [L.IsOrdered] {M : Type w}
    [L.Structure M] [LinearOrder M] [TopologicalSpace M] {n : ℕ}
    (𝒟 : CellDecomp L M n) (A : Set (Fin n → M)) : Prop :=
  ∀ c ∈ 𝒟.cells, c.carrier ⊆ A ∨ Disjoint c.carrier A

end Cells

end HigherToposTheory.OMinimal

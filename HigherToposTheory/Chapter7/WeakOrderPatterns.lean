module
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.UnitInterval
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.SetTheory.Cardinal.Finite

/-! Finite weak-order types of tuples with the topology of genuinely open
comparisons, not the clopen Stone topology. Closure is computed in the
original product before passing to its order-pattern quotient. -/
@[expose] public section
open Set Topology
namespace HigherToposTheory.WeakOrderPatterns
variable {I : Type*}

def strictSet (x : I → ℝ) : Set (I × I) := {ij | x ij.1 < x ij.2}
def chamber (x : I → ℝ) : Set (I → ℝ) := {y | strictSet y = strictSet x}

theorem subset_iff_le {x y : I → ℝ} : strictSet x ⊆ strictSet y ↔
    ∀ i j, y i ≤ y j → x i ≤ x j := by
  constructor
  · intro h i j hy
    by_contra! hx
    exact (not_lt.mpr hy) (h (show (j,i) ∈ strictSet x from hx))
  · intro h ij hx
    exact lt_of_not_ge fun hn ↦ (not_le.mpr hx) (h ij.2 ij.1 hn)

private def blend (x y : I → ℝ) (t : ℝ) (i : I) := (1-t) * x i + t * y i

private theorem blend_pattern (x y : I → ℝ) (h : strictSet x ⊆ strictSet y)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : strictSet (blend x y t) = strictSet y := by
  have hw := subset_iff_le.mp h
  ext ⟨i,j⟩
  change (1-t) * x i + t * y i < (1-t) * x j + t * y j ↔ y i < y j
  constructor
  · intro hc
    by_contra! hn
    exact (not_le_of_gt hc) (add_le_add (mul_le_mul_of_nonneg_left (hw j i hn) (sub_nonneg.mpr ht'))
      (mul_le_mul_of_nonneg_left hn ht.le))
  · intro hy
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hw i j hy.le) (sub_nonneg.mpr ht'))
      (mul_lt_mul_of_pos_left hy ht)

/-- True even for infinite index sets with the product topology. No ad hoc
straightening or uniform neighborhoods of all coordinates are required. -/
theorem mem_closure_chamber (x y : I → ℝ) :
    x ∈ closure (chamber y) ↔ strictSet x ⊆ strictSet y := by
  constructor
  · intro hx ij hij
    have ho : IsOpen {z : I → ℝ | z ij.1 < z ij.2} := isOpen_lt (continuous_apply _) (continuous_apply _)
    obtain ⟨z,hz,hc⟩ := mem_closure_iff.mp hx _ ho hij
    exact (show strictSet z = strictSet y from hc) ▸ (show ij ∈ strictSet z from hz)
  · intro h
    have h0 : (0 : ℝ) ∈ closure (Ioc 0 1) := by rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1)]; norm_num
    have hc : Continuous (blend x y) := by
      apply continuous_pi; intro i
      exact ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
    have hm : MapsTo (blend x y) (Ioc 0 1) (chamber y) := fun t ht ↦ blend_pattern x y h t ht.1 ht.2
    have hz : blend x y 0 = x := by funext i; simp [blend]
    simpa only [hz] using map_mem_closure hc h0 hm

theorem closure_chamber (y : I → ℝ) : closure (chamber y) = {x | strictSet x ⊆ strictSet y} :=
  Set.ext fun x ↦ mem_closure_chamber x y


@[ext] structure Pattern (I : Type*) where
  rel : Set (I × I)
  realized : ∃ x : I → ℝ, strictSet x = rel

def pattern (x : I → ℝ) : Pattern I := ⟨strictSet x,x,rfl⟩

instance : PartialOrder (Pattern I) := PartialOrder.lift Pattern.rel (fun _ _ e ↦ Pattern.ext e)

theorem le_iff (p q : Pattern I) : p ≤ q ↔ p.rel ⊆ q.rel := Iff.rfl

theorem pattern_surjective : Function.Surjective (pattern (I:=I)) := by
  rintro ⟨r,x,rfl⟩
  exact ⟨x,rfl⟩

instance [Finite I] : Finite (Pattern I) := Finite.of_injective Pattern.rel (fun _ _ e ↦ Pattern.ext e)

instance : TopologicalSpace (Pattern I) where
  IsOpen := IsUpperSet
  isOpen_univ := by intro _ _ _ _; trivial
  isOpen_inter U V hu hv := fun _ _ h ⟨a,b⟩ ↦ ⟨hu h a,hv h b⟩
  isOpen_sUnion S hs := by rintro _ _ h ⟨U,hU,hu⟩; exact ⟨U,hU,hs U hU h hu⟩

theorem mem_closure_pattern (p q : Pattern I) : p ∈ closure ({q} : Set (Pattern I)) ↔ p ≤ q := by
  constructor
  · intro hp
    have ho : IsOpen (Ici p) := fun _ _ hab hx ↦ le_trans hx hab
    obtain ⟨r,hr,hq⟩ := mem_closure_iff.mp hp (Ici p) ho Set.self_mem_Ici
    exact mem_singleton_iff.mp hq ▸ hr
  · intro h
    exact mem_closure_iff.mpr fun U hU hp ↦ ⟨q,(show IsUpperSet U from hU) h hp,rfl⟩

theorem preimage_upper_cone (p : Pattern I) :
    pattern ⁻¹' Ici p = ⋂ ij ∈ p.rel, {x : I → ℝ | x ij.1 < x ij.2} := by
  ext x
  exact (le_iff _ _).trans (by simp [Set.subset_def,strictSet,pattern])

theorem continuous_pattern [Finite I] : Continuous (pattern (I:=I)) := by
  apply continuous_def.mpr
  intro U hU
  have he : U = ⋃ p ∈ U, Ici p := by
    ext q
    simp only [mem_iUnion,mem_Ici,exists_prop]
    exact ⟨fun h ↦ ⟨q,h,le_rfl⟩,fun ⟨p,hp,hpq⟩ ↦ (show IsUpperSet U from hU) hpq hp⟩
  rw [he,preimage_iUnion]
  apply isOpen_iUnion; intro p
  rw [preimage_iUnion]
  apply isOpen_iUnion; intro _
  rw [preimage_upper_cone]
  apply isOpen_iInter_of_finite; intro ij
  apply isOpen_iInter_of_finite; intro _
  exact isOpen_lt (continuous_apply _) (continuous_apply _)

theorem isOpenMap_pattern : IsOpenMap (pattern (I:=I)) := by
  intro U ho p q hpq
  rintro ⟨x,hx,rfl⟩
  obtain ⟨y,rfl⟩ := pattern_surjective q
  have hc := (mem_closure_chamber x y).mpr hpq
  obtain ⟨z,hz,hs⟩ := mem_closure_iff.mp hc U ho hx
  exact ⟨z,hz,Pattern.ext hs⟩

theorem quotient_pattern [Finite I] : IsQuotientMap (pattern (I:=I)) :=
  isOpenMap_pattern.isQuotientMap continuous_pattern pattern_surjective


private theorem transport_eq {x y : I → ℝ} (h : strictSet x ⊆ strictSet y)
    {i j : I} (e : y i = y j) : x i = x j :=
  le_antisymm (subset_iff_le.mp h i j e.le) (subset_iff_le.mp h j i e.ge)

private noncomputable def collapse (x y : I → ℝ) (b : Set.range y) : Set.range x :=
  rangeFactorization x b.property.choose
private theorem collapse_eval {x y : I → ℝ} (h : strictSet x ⊆ strictSet y) (i : I) :
    collapse x y (rangeFactorization y i) = rangeFactorization x i := by
  apply Subtype.ext
  exact transport_eq h (rangeFactorization y i).property.choose_spec

private theorem collapse_surj {x y : I → ℝ} (h : strictSet x ⊆ strictSet y) :
    Function.Surjective (collapse x y) := by
  rintro ⟨_,i,rfl⟩
  exact ⟨_,collapse_eval h i⟩

/-- A strict refinement splits at least one equality block: the surjection
from its values onto the limiting values must identify two distinct values. -/
theorem countValues_strict [Finite I] {x y : I → ℝ} (h : strictSet x ⊂ strictSet y) :
    Nat.card (Set.range x) < Nat.card (Set.range y) := by
  by_contra! hn
  have hi := ((collapse_surj h.le).bijective_of_nat_card_le hn).injective
  apply h.not_ge
  intro ⟨i,j⟩ hij
  have hij' : y i < y j := hij
  have hxi : x i ≤ x j := subset_iff_le.mp h.le i j hij'.le
  apply lt_of_le_of_ne hxi
  intro he
  have eq : collapse x y (rangeFactorization y i) = collapse x y (rangeFactorization y j) := by
    rw [collapse_eval h.le,collapse_eval h.le]; exact Subtype.ext he
  exact hij'.ne (congrArg Subtype.val (hi eq))

noncomputable def blocks (p : Pattern I) : ℕ := Nat.card (Set.range p.realized.choose)

theorem blocks_eq [Finite I] (p : Pattern I) (y : I → ℝ) (hy : strictSet y = p.rel) :
    blocks p = Nat.card (Set.range y) := by
  have h : strictSet p.realized.choose = strictSet y := p.realized.choose_spec.trans hy.symm
  exact le_antisymm (Nat.card_le_card_of_surjective _ (collapse_surj h.le))
    (Nat.card_le_card_of_surjective _ (collapse_surj h.ge))

theorem strictMono_blocks [Finite I] : StrictMono (blocks (I:=I)) := by
  intro p q hpq
  have hp := p.realized.choose_spec
  have hq := q.realized.choose_spec
  apply countValues_strict
  rw [hp,hq]
  exact hpq

theorem blocks_le [Finite I] (p : Pattern I) : blocks p ≤ Nat.card I :=
  Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective

theorem blocks_pos [Nonempty I] [Finite I] (p : Pattern I) : 0 < blocks p := by
  change 0 < Nat.card (Set.range _)
  exact Nat.card_pos


/-- Number of vertices in a strict specialization chain in nonzero arity.
Thus its number of strict steps is at most arity minus one. -/
theorem strict_chain_length_le [Finite I] [Nonempty I] {m : ℕ}
    (f : Fin m → Pattern I) (hf : StrictMono f) : m ≤ Nat.card I := by
  let g : Fin m → Fin (Nat.card I) := fun i ↦ ⟨blocks (f i) - 1, by
    have hp := blocks_pos (f i); have hle := blocks_le (f i); omega⟩
  have hg : Function.Injective g := by
    intro i j h
    have e := congrArg Fin.val h
    change blocks (f i) - 1 = blocks (f j) - 1 at e
    have hp := blocks_pos (f i)
    have hq := blocks_pos (f j)
    apply (strictMono_blocks.comp hf).injective
    change blocks (f i) = blocks (f j)
    omega
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective g hg

def cap {n : ℕ} (k i : Fin n) : ℝ := (min i.val k.val : ℕ)

private theorem cap_le {n : ℕ} {k l : Fin n} (h : k ≤ l) : pattern (cap k) ≤ pattern (cap l) := by
  intro ⟨i,j⟩ hij
  change ((min i.val k.val : ℕ) : ℝ) < (min j.val k.val : ℕ) at hij
  change ((min i.val l.val : ℕ) : ℝ) < (min j.val l.val : ℕ)
  have hh : min i.val k.val < min j.val k.val := by exact_mod_cast hij
  have hkl : k.val ≤ l.val := h
  exact_mod_cast (show min i.val l.val < min j.val l.val by omega)

/-- An actual chain attaining the bound. At step k, the coordinates
0,...,k-1 have been separated and k,...,n-1 still form one equality block. -/
theorem cap_strictMono (n : ℕ) : StrictMono (fun k : Fin n ↦ pattern (cap k)) := by
  intro k l h
  apply lt_of_le_not_ge (cap_le h.le)
  intro rev
  have h' : k.val < l.val := h
  have good : (k,l) ∈ strictSet (cap l) := by
    change ((min k.val l.val : ℕ) : ℝ) < (min l.val l.val : ℕ)
    exact_mod_cast (show min k.val l.val < min l.val l.val by omega)
  have bad := (show strictSet (cap l) ⊆ strictSet (cap k) from rev) good
  change ((min k.val k.val : ℕ) : ℝ) < (min l.val k.val : ℕ) at bad
  have fail : min k.val k.val < min l.val k.val := by exact_mod_cast bad
  omega

/-- The zero-variable case has one empty tuple and one comparison pattern,
not a nonempty chain bounded by zero vertices. -/
instance [IsEmpty I] : Subsingleton (Pattern I) := by
  constructor
  rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
  exact Pattern.ext (congrArg strictSet (Subsingleton.elim x y))


/-- A precise maximum (counted in vertices): for n+1 coordinates
the longest strict chain contains n+1 points and therefore n strict steps. -/
theorem greatest_chain_length (n : ℕ) :
    IsGreatest {m : ℕ | ∃ f : Fin m → Pattern (Fin (n+1)), StrictMono f} (n+1) := by
  refine ⟨⟨_,cap_strictMono _⟩,?_⟩
  rintro m ⟨f,hf⟩
  simpa only [Nat.card_fin] using strict_chain_length_le f hf


/-- Every irreducible closed subset has a unique generic order pattern.
This uses the genuine topological notion, not just a poset-chain proxy. -/
theorem existsUnique_genericPattern [Finite I] (K : Set (Pattern I))
    (hK : IsIrreducible K) (hcl : IsClosed K) :
    ∃! p : Pattern I, closure ({p} : Set (Pattern I)) = K := by
  classical
  let cover : Finset (Set (Pattern I)) :=
    (Set.toFinite K).toFinset.image fun p ↦ closure ({p} : Set (Pattern I))
  have hclosed : ∀ z ∈ cover, IsClosed z := by
    intro z hz
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
    exact isClosed_closure
  have hcover : K ⊆ ⋃₀ (↑cover : Set (Set (Pattern I))) := by
    intro x hx
    refine ⟨closure ({x} : Set (Pattern I)), Finset.mem_image.mpr ⟨x,?_,rfl⟩,subset_closure rfl⟩
    simpa using hx
  obtain ⟨z,hz,hKz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hK) cover hclosed hcover
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
  have hp' : p ∈ K := by simpa using hp
  have he := Set.Subset.antisymm (closure_minimal (singleton_subset_iff.mpr hp') hcl) hKz
  refine ⟨p,he,?_⟩
  intro q hq
  apply le_antisymm
  · apply (mem_closure_pattern _ _).mp
    rw [he,← hq]; exact subset_closure rfl
  · apply (mem_closure_pattern _ _).mp
    rw [hq,← he]; exact subset_closure rfl

/-- Equivalently this is Mathlib's IrreducibleCloseds under its canonical
order isomorphism to this subtype (IrreducibleCloseds.orderIsoSubtype). -/
noncomputable def genericPatternOrderIso [Finite I] : Pattern I ≃o
    {K : Set (Pattern I) // IsIrreducible K ∧ IsClosed K} := by
  let f (p : Pattern I) : {K : Set (Pattern I) // IsIrreducible K ∧ IsClosed K} :=
    ⟨closure ({p} : Set (Pattern I)), isIrreducible_singleton.closure, isClosed_closure⟩
  have hle (p q : Pattern I) : f p ≤ f q ↔ p ≤ q := by
    constructor
    · intro hp
      exact (mem_closure_pattern _ _).mp (hp (subset_closure (rfl : p ∈ ({p} : Set _))))
    · intro hp
      exact closure_minimal (singleton_subset_iff.mpr ((mem_closure_pattern _ _).mpr hp)) isClosed_closure
  have hi : Function.Injective f := fun p q e ↦ le_antisymm ((hle p q).mp e.le) ((hle q p).mp e.ge)
  have hs : Function.Surjective f := by
    rintro ⟨K,hirr,hcl⟩
    obtain ⟨p,hp,_⟩ := existsUnique_genericPattern K hirr hcl
    exact ⟨p,Subtype.ext hp⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,fun {p q} ↦ hle p q⟩

/-- Sharp maximal chain length in actual irreducible closed subsets.
It counts vertices; the corresponding number of strict inclusions is n. -/
theorem greatest_irreducibleClosed_chain_length (n : ℕ) :
    IsGreatest {m : ℕ | ∃ f : Fin m →
      {K : Set (Pattern (Fin (n+1))) // IsIrreducible K ∧ IsClosed K}, StrictMono f} (n+1) := by
  let e := genericPatternOrderIso (I := Fin (n+1))
  refine ⟨⟨_, e.strictMono.comp (cap_strictMono _)⟩,?_⟩
  rintro m ⟨f,hf⟩
  exact (greatest_chain_length n).2 ⟨_,e.symm.strictMono.comp hf⟩

end HigherToposTheory.WeakOrderPatterns

module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonIntervalWords
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonIntervalWords
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrow

/-!
# Reading old faces of the twisted cylinder

An old word can select either or both endpoints of each of a chain of intervals.
We sort the intervals it uses, without repetitions. In any presentation, first
restrict to the used positions, then collapse duplicate intervals. Naturality
of the given section identifies the two evaluations, even for degenerate words.
-/
public section
open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories AugmentedSimplexCategory
open scoped Simplicial
universe u
namespace HigherToposTheory.WeakExponentialLimit.IntervalShell
open HornShell
noncomputable section
variable {n : ℕ} {m d e : SimplexCategory} {C : SSet.{u}}

private abbrev Key (n : ℕ) := Fin (n+1) ×ₗ Fin (n+1)
private def key (v : Vertex n) : Key n := toLex (lo v, (hi v).rev)
private def keys (x : Span n d) : Idx d → Key n := fun i ↦ toLex (L x i, (R x i).rev)
private abbrev terminal (x : Span n d) := encode x (SimplexCategory.const d ⦋1⦌ 1)

private theorem terminal_block (x : Span n d) (i : Idx d) (b : Bool) :
    terminal x (block d i b) = if b then oldR (L x i) (R x i) else oldL (L x i) (R x i) := by
  unfold terminal
  rw [enc]; rfl

private theorem terminal_key (x : Span n d) (i : Idx d) (b : Bool) :
    key (terminal x (block d i b)) = keys x i := by
  rw [terminal_block]; cases b <;> simp [key, keys, lo, hi, oldL, oldR, tag, first, last]

private theorem pair_le {a b c d : Fin (n+1)} (h : a ≤ c) (k : d ≤ b) :
    toLex (a,b.rev) ≤ toLex (c,d.rev) :=
  Prod.Lex.le_iff.mpr (h.lt_or_eq.imp_right fun e ↦ ⟨e, Fin.rev_le_rev.mpr k⟩)

private theorem keys_mono (x : Span n d) : Monotone (keys x) := fun _ _ h ↦
  pair_le (nested x h).1 (nested x h).2

private theorem keys_pre (x : Span n d) (f : e ⟶ d) (i : Idx e) :
    keys (twistedArrowOrdinal.map f ≫ x) i = keys x (f.toOrderHom i) := by
  have h (b) := congrArg x.toOrderHom (block_map f i b)
  exact congrArg₂ (fun a b : Fin (n+1) ↦ toLex (a,b.rev)) (h false) (h true)

private theorem keys_ext {x y : Span n d} (h : ∀ i, keys x i = keys y i) : x = y := by
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun j ↦ ?_
  obtain ⟨i,b,rfl⟩ := cover j
  cases b
  · exact congrArg (fun v ↦ (ofLex v).1) (h i)
  · exact Fin.rev_injective (congrArg (fun v ↦ (ofLex v).2) (h i))

private theorem sorted {V : Type} [LinearOrder V] [Finite V] (s : Set V) (h : s.Nonempty) :
    ∃ (e : SimplexCategory) (f : Idx e ↪o V), Set.range f = s := by
  classical
  let := Fintype.ofFinite V
  let t := s.toFinset
  have ht : (t : Set V) = s := Set.coe_toFinset _
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr
    (show (t : Set V).Nonempty by rw [ht]; exact h))
  exact ⟨⦋n⦌, t.orderEmbOfFin hn, (t.range_orderEmbOfFin hn).trans ht⟩

private theorem sortedSpan (w : Word (Vertex n) m) (h : Set.range w ∈ total n)
    (o : ∀ i, Old (w i)) : ∃ (d : SimplexCategory) (x : Span n d),
    StrictMono (keys x) ∧ Set.range (keys x) = Set.range (key ∘ w) := by
  obtain ⟨d,f,hf⟩ := sorted (Set.range (key ∘ w)) (Set.range_nonempty _)
  have get (i : Idx d) : ∃ j, key (w j) = f i := by
    change f i ∈ Set.range (key ∘ w)
    rw [← hf]; exact Set.mem_range_self i
  let a (i : Idx d) := (ofLex (f i)).1
  let b (i : Idx d) := (ofLex (f i)).2.rev
  have le (i : Idx d) : a i ≤ b i := by
    obtain ⟨j,hj⟩ := get i
    simpa [a,b,← hj,key] using h.1 _ (Set.mem_range_self j)
  have mono {i j : Idx d} (ij : i ≤ j) : a i ≤ a j ∧ b j ≤ b i := by
    obtain ⟨k,hk⟩ := get i
    obtain ⟨l,hl⟩ := get j
    rcases (h.2 _ (Set.mem_range_self k) _ (Set.mem_range_self l)).1 (o k) (o l) with p | p
    · simpa [a,b,← hk,← hl,key] using p
    · have e : j ≤ i := f.le_iff_le.mp (by rw [← hk,← hl]; exact pair_le p.1 p.2)
      rw [le_antisymm ij e]; exact ⟨le_rfl, le_rfl⟩
  let g (p : Idx d × Bool) := if p.2 then b p.1 else a p.1
  let x : Span n d := SimplexCategory.Hom.mk ⟨fun i ↦ g ((blocks d).symm i), by
    intro i j
    obtain ⟨⟨i,r⟩,rfl⟩ := (blocks d).surjective i
    obtain ⟨⟨j,s⟩,rfl⟩ := (blocks d).surjective j
    simp only [Equiv.symm_apply_apply]
    intro u
    have k := orderBlock.mp (show block d i r ≤ block d j s from u)
    cases r <;> cases s
    · exact (mono k).1
    · change a i ≤ b j
      rcases le_total i j with l | l
      · exact (mono l).1.trans (le j)
      · exact (le i).trans (mono l).2
    · exact False.elim k
    · exact (mono k).2⟩
  have eq : keys x = f := by
    funext i
    have e (b) : x.toOrderHom (block d i b) = g (i,b) :=
      congrArg g ((blocks d).symm_apply_apply (i,b))
    change toLex (x.toOrderHom (block d i false), (x.toOrderHom (block d i true)).rev) = _
    rw [e,e]; simp [g,a,b]
  exact ⟨d,x,eq.symm ▸ f.strictMono,eq.symm ▸ hf⟩

private theorem terminal_inj (x : Span n d) (h : StrictMono (keys x)) :
    Function.Injective (terminal x) := by
  intro i j
  obtain ⟨i,b,rfl⟩ := cover i
  obtain ⟨j,c,rfl⟩ := cover j
  intro e
  have k := congrArg key e
  rw [terminal_key,terminal_key] at k
  obtain rfl := h.injective k
  have t := congrArg tag e
  rw [terminal_block, terminal_block] at t
  cases b <;> cases c <;> first | rfl | simp [tag,oldL,oldR] at t

private theorem terminal_range (w : Word (Vertex n) m) (o : ∀ i, Old (w i))
    (x : Span n d) (h : Set.range (keys x) = Set.range (key ∘ w)) :
    Set.range w ⊆ Set.range (terminal x) := by
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,hj⟩ : key (w i) ∈ Set.range (keys x) := by rw [h]; exact Set.mem_range_self i
  have l : L x j = lo (w i) := congrArg (fun z ↦ (ofLex z).1) hj
  have r : R x j = hi (w i) := Fin.rev_injective (congrArg (fun z ↦ (ofLex z).2) hj)
  rcases o i with u | u
  · refine ⟨block d j false, ?_⟩
    rw [terminal_block,l,r]; simp [oldL,lo,hi,u]
    exact congrArg (fun t ↦ toLex (t, toLex (first (w i), last (w i)))) u.symm
  · refine ⟨block d j true, ?_⟩
    rw [terminal_block,l,r]; simp [oldR,lo,hi,u]
    exact congrArg (fun t ↦ toLex (t, toLex (first (w i), last (w i)))) u.symm

private theorem factor {V : Type} [LinearOrder V] (f : Idx d → V) (hf : StrictMono f)
    (g : Idx m → V) (hg : Monotone g) (h : Set.range g ⊆ Set.range f) :
    ∃ j : m ⟶ d, ∀ i, f (j.toOrderHom i) = g i := by
  have e (i) := (h (Set.mem_range_self i)).choose_spec
  exact ⟨SimplexCategory.Hom.mk ⟨fun i ↦ (h (Set.mem_range_self i)).choose,
    fun i j w ↦ hf.le_iff_le.mp (by rw [e,e]; exact hg w)⟩, e⟩

private theorem sortedPresentation (w : Word (Vertex n) m) (h : Set.range w ∈ total n)
    (o : ∀ i, Old (w i)) : ∃ (d : SimplexCategory) (x : Span n d)
    (j : m ⟶ twistedArrowOrdinal.obj d), StrictMono (keys x) ∧
    Set.range (keys x) = Set.range (key ∘ w) ∧ pre (terminal x) j = w := by
  obtain ⟨d,x,hx,hk⟩ := sortedSpan w h o
  obtain ⟨j,hj⟩ := factor (terminal x) ((terminal x).monotone.strictMono_of_injective
    (terminal_inj x hx)) w w.monotone (terminal_range w o x hk)
  exact ⟨d,x,j,hx,hk,DFunLike.ext _ _ hj⟩

private theorem terminal_pre (x : Span n d) (f : e ⟶ d) :
    terminal (twistedArrowOrdinal.map f ≫ x) = pre (terminal x) (twistedArrowOrdinal.map f) :=
  enc_pre x (SimplexCategory.const d ⦋1⦌ 1) f

private theorem terminal_map (f : e ⟶ d) (hf : StrictMono f.toOrderHom) :
    StrictMono (twistedArrowOrdinal.map f).toOrderHom := by
  apply (twistedArrowOrdinal.map f).toOrderHom.monotone.strictMono_of_injective
  intro i j
  obtain ⟨i,b,rfl⟩ := cover i
  obtain ⟨j,c,rfl⟩ := cover j
  rw [block_map,block_map]
  intro h
  have k := (blocks d).injective (show blocks d (f.toOrderHom i,b) = blocks d (f.toOrderHom j,c) from h)
  obtain rfl := hf.injective (congrArg Prod.fst k)
  exact congrArg _ (show b = c from congrArg Prod.snd k)

private theorem refinePresentation (x : Span n d) (j : m ⟶ twistedArrowOrdinal.obj d)
    (y : Span n e) (hy : StrictMono (keys y))
    (h : Set.range (key ∘ pre (terminal x) j) ⊆ Set.range (keys y)) :
    ∃ (r : SimplexCategory) (f : r ⟶ d) (g : r ⟶ e) (k : m ⟶ twistedArrowOrdinal.obj r),
      twistedArrowOrdinal.map f ≫ x = twistedArrowOrdinal.map g ≫ y ∧
      k ≫ twistedArrowOrdinal.map f = j := by
  let s := keys x ⁻¹' Set.range (keys y)
  have used (i : Idx m) : ∃ a b, j.toOrderHom i = block d a b ∧ a ∈ s := by
    obtain ⟨a,b,e⟩ := cover (j.toOrderHom i)
    refine ⟨a,b,e,?_⟩
    change keys x a ∈ Set.range (keys y)
    apply h
    exact ⟨i, show key (terminal x (j.toOrderHom i)) = _ by rw [e,terminal_key]⟩
  obtain ⟨a,_,_,ha⟩ := used 0
  obtain ⟨r,p,hp⟩ := sorted s ⟨a,ha⟩
  let f : r ⟶ d := SimplexCategory.Hom.mk p.toOrderHom
  obtain ⟨g,hg⟩ := factor (keys y) hy (keys x ∘ p) ((keys_mono x).comp p.monotone) (by
    rintro _ ⟨i,rfl⟩
    exact show p i ∈ s by rw [← hp]; exact Set.mem_range_self i)
  obtain ⟨k,hk⟩ := factor _ (terminal_map f p.strictMono) _ j.toOrderHom.monotone (by
    rintro _ ⟨i,rfl⟩
    obtain ⟨a,b,w,u⟩ := used i
    rw [← hp] at u
    obtain ⟨l,rfl⟩ := u
    exact ⟨block r l b, (block_map f l b).trans w.symm⟩)
  refine ⟨r,f,g,k,keys_ext fun i ↦ ?_,SimplexCategory.Hom.ext _ _ (DFunLike.ext _ _ hk)⟩
  rw [keys_pre,keys_pre]; exact (hg i).symm

private abbrev eval (a : twistedArrow Δ[n] ⟶ twistedArrow C) (x : Span n d)
    (j : m ⟶ twistedArrowOrdinal.obj d) := C.map j.op (a.app (op d) (stdSimplex.objEquiv.symm x))

private theorem eval_pre (a : twistedArrow Δ[n] ⟶ twistedArrow C) (x : Span n d)
    (f : e ⟶ d) (k : m ⟶ twistedArrowOrdinal.obj e) :
    eval a x (k ≫ twistedArrowOrdinal.map f) = eval a (twistedArrowOrdinal.map f ≫ x) k := by
  unfold eval
  rw [op_comp, C.map_comp, ConcreteCategory.comp_apply]
  exact congrArg (C.map k.op) (a.naturality_apply f.op (stdSimplex.objEquiv.symm x)).symm

private theorem eval_sorted (a : twistedArrow Δ[n] ⟶ twistedArrow C)
    (x : Span n d) (j : m ⟶ twistedArrowOrdinal.obj d) (y : Span n e)
    (k : m ⟶ twistedArrowOrdinal.obj e) (hy : StrictMono (keys y))
    (h : Set.range (keys y) = Set.range (key ∘ pre (terminal x) j))
    (w : pre (terminal y) k = pre (terminal x) j) : eval a x j = eval a y k := by
  obtain ⟨r,f,g,l,e₁,e₂⟩ := refinePresentation x j y hy h.ge
  have eq : l ≫ twistedArrowOrdinal.map g = k := by
    apply SimplexCategory.Hom.ext
    refine DFunLike.ext _ _ fun i ↦ terminal_inj y hy ?_
    have p := congrArg (fun z ↦ pre z l) (terminal_pre y g).symm
    rw [← e₁,terminal_pre] at p
    rw [← e₂] at w
    exact DFunLike.congr_fun (p.trans w.symm) i
  rw [← e₂,← eq,eval_pre,eval_pre,e₁]

/-- Evaluations agree for any two presentations of the same old face. -/
theorem oldFace_eq (a : twistedArrow Δ[n] ⟶ twistedArrow C)
    (x : Span n d) (j : m ⟶ twistedArrowOrdinal.obj d) (y : Span n e)
    (k : m ⟶ twistedArrowOrdinal.obj e)
    (w : pre (encode x (SimplexCategory.const d ⦋1⦌ 1)) j =
      pre (encode y (SimplexCategory.const e ⦋1⦌ 1)) k) :
    C.map j.op (a.app (op d) (stdSimplex.objEquiv.symm x)) =
      C.map k.op (a.app (op e) (stdSimplex.objEquiv.symm y)) := by
  change pre (terminal x) j = pre (terminal y) k at w
  have o (i) : Old (pre (terminal x) j i) := by
    change Old (terminal x (j.toOrderHom i))
    obtain ⟨l,b,h⟩ := cover (j.toOrderHom i)
    rw [h,terminal_block]; cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨r,z,l,hz,hk,hw⟩ := sortedPresentation _
    (closed_total (Set.range_comp_subset_range j.toOrderHom (terminal x)) (valid x (SimplexCategory.const d ⦋1⦌ 1))) o
  exact (eval_sorted a x j z l hz hk hw).trans
    (eval_sorted a y k z l hz (by rw [← w]; exact hk) (hw.trans w)).symm

end
end HigherToposTheory.WeakExponentialLimit.IntervalShell

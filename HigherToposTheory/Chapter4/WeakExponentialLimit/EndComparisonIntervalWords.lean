module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonIntervalShell
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrow
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonDescent

/-! # Reading a common filler on the actual twisted cylinder -/
public section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories AugmentedSimplexCategory
open scoped Simplicial
universe u
namespace HigherToposTheory.WeakExponentialLimit.IntervalShell
open HornShell
noncomputable section
variable {n : ℕ} {d e : SimplexCategory} {C : SSet.{u}}
private abbrev Idx (d : SimplexCategory) := Fin (d.len + 1)
private def block (d : SimplexCategory) (i : Idx d) (b : Bool) : Idx (twistedArrowOrdinal.obj d) :=
  if b then r i.rev else l i

private theorem block_map {d e : SimplexCategory} (p : d ⟶ e) (i : Idx d) (b : Bool) :
    (twistedArrowOrdinal.map p).toOrderHom (block d i b) = block e (p.toOrderHom i) b := by
  cases b
  · exact mapL p i
  · simp only [block, ite_true, mapR, SimplexCategory.rev_map_apply, Fin.rev_rev]
    rfl

private def blocks (d : SimplexCategory) : Idx d × Bool ≃ Idx (twistedArrowOrdinal.obj d) :=
  Equiv.ofBijective (fun z ↦ block d z.1 z.2) (by
    constructor
    · rintro ⟨i, b⟩ ⟨j, c⟩ h
      have e := congrArg Fin.val h
      cases b <;> cases c <;> simp only [block, Bool.false_eq_true, ite_false, ite_true,
        AugmentedSimplexCategory.inl'_eval, AugmentedSimplexCategory.inr'_eval] at e
      · exact Prod.ext (Fin.ext e) rfl
      · change i.val = d.len + 1 + j.rev.val at e; omega
      · change d.len + 1 + i.rev.val = j.val at e; omega
      · change d.len + 1 + i.rev.val = d.len + 1 + j.rev.val at e
        exact Prod.ext (Fin.rev_injective (Fin.ext (Nat.add_left_cancel e))) rfl
    · intro j
      by_cases h : j.val < d.len + 1
      · exact ⟨(⟨j.val, h⟩, false), Fin.ext (congrArg Fin.val
          (AugmentedSimplexCategory.inl'_eval d d ⟨j.val, h⟩))⟩
      · have hj := j.isLt
        change j.val < d.len + d.len + 1 + 1 at hj
        let i : Idx d := ⟨j.val - (d.len + 1), by omega⟩
        refine ⟨(i.rev, true), Fin.ext ?_⟩
        simp only [block, ite_true, Fin.rev_rev, AugmentedSimplexCategory.inr'_eval]
        change d.len + 1 + i.val = j.val
        dsimp [i]; omega)

private theorem leBlock (i j : Idx d) : l i ≤ r j := by
  rw [inl'_eval,inr'_eval]
  change i.val ≤ d.len + 1 + j.val; omega

private theorem orderBlock {i j : Idx d} {b c : Bool} :
    block d i b ≤ block d j c ↔ match b,c with
      | false,false => i ≤ j
      | false,true => True
      | true,false => False
      | true,true => j ≤ i := by
  cases b <;> cases c <;> simp only [block, Bool.false_eq_true, ite_false, ite_true,
    inl'_eval, inr'_eval]
  · rfl
  · change i.val ≤ d.len + 1 + j.rev.val ↔ True; exact iff_true_intro (by omega)
  · change d.len + 1 + i.rev.val ≤ j.val ↔ False; exact iff_false_intro (by omega)
  · exact Nat.add_le_add_iff_left.trans Fin.rev_le_rev

private def node (x y : Fin (n+1)) (t : Fin 2) (b : Bool) : Vertex n :=
  if b then (if t = 0 then freshR y else oldR x y)
  else (if t = 0 then freshL x else oldL x y)

private theorem node_mono {x y z w : Fin (n+1)} {t u : Fin 2}
    (lx : x ≤ z) (ry : w ≤ y) (h : t ≤ u) :
    node x y t false ≤ node z w u false ∧ node z w u true ≤ node x y t true := by
  have step {a b c d : Fin (n+1)} (ab : a ≤ b) (cd : c ≤ d) :
      toLex (a,c) ≤ toLex (b,d) := Prod.Lex.le_iff.mpr (ab.lt_or_eq.imp_right (fun e ↦ ⟨e,cd⟩))
  fin_cases t <;> fin_cases u
  · exact ⟨Prod.Lex.right _ (step lx lx), Prod.Lex.right _ (step ry ry)⟩
  · exact ⟨Prod.Lex.left _ _ (by decide : (0 : Fin 4) < 1),
      Prod.Lex.left _ _ (by decide : (2 : Fin 4) < 3)⟩
  · exact (False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h))
  · exact ⟨Prod.Lex.right _ (step lx (Fin.rev_le_rev.mpr ry)),
      Prod.Lex.right _ (step ry (Fin.rev_le_rev.mpr lx))⟩

private theorem node_fits {x y z w : Fin (n+1)} {t u : Fin 2}
    (lx : x ≤ z) (ry : w ≤ y) (zw : z ≤ w) (h : t ≤ u) (b c : Bool) :
    Fits (node x y t b) (node z w u c) ∧ Fits (node z w u c) (node x y t b) := by
  fin_cases t <;> fin_cases u <;> try exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h)
  all_goals cases b <;> cases c <;>
    simp [Fits, Old, node, tag, lo, hi, last, first, freshL, freshR, oldL, oldR] <;> omega

abbrev Span (n : ℕ) (d : SimplexCategory) := twistedArrowOrdinal.obj d ⟶ ⦋n⦌
private abbrev L (x : Span n d) (i : Idx d) := x.toOrderHom (l i)
private abbrev R (x : Span n d) (i : Idx d) := x.toOrderHom (r i.rev)

private theorem nested (x : Span n d) {i j : Idx d} (h : i ≤ j) :
    L x i ≤ L x j ∧ R x j ≤ R x i :=
  ⟨x.toOrderHom.monotone ((l (d := d)).monotone h),
    x.toOrderHom.monotone ((r (d := d)).monotone (Fin.rev_le_rev.mpr h))⟩

def encode (x : Span n d) (t : d ⟶ ⦋1⦌) : Word (Vertex n) (twistedArrowOrdinal.obj d) :=
  let f (p : Idx d × Bool) := node (L x p.1) (R x p.1) (t.toOrderHom p.1) p.2
  ⟨fun j ↦ f ((blocks d).symm j), by
    intro i j
    obtain ⟨⟨a,b⟩,rfl⟩ := (blocks d).surjective i
    obtain ⟨⟨c,e⟩,rfl⟩ := (blocks d).surjective j
    simp only [Equiv.symm_apply_apply]
    intro h
    have k := orderBlock.mp (show block d a b ≤ block d c e from h)
    cases b <;> cases e
    · exact (node_mono (nested x k).1 (nested x k).2 (t.toOrderHom.monotone k)).1
    · apply Prod.Lex.le_iff.mpr
      left
      simp only [f,node,Bool.false_eq_true,ite_false,ite_true]
      split_ifs <;> simp only [freshL, freshR, oldL, oldR, ofLex_toLex] <;> decide
    · exact False.elim k
    · exact (node_mono (nested x k).1 (nested x k).2 (t.toOrderHom.monotone k)).2⟩

private theorem enc (x : Span n d) (t : d ⟶ ⦋1⦌) (i : Idx d) (b : Bool) :
    encode x t (block d i b) = node (L x i) (R x i) (t.toOrderHom i) b := by
  change encode x t (blocks d (i,b)) = _
  let f (p : Idx d × Bool) := node (L x p.1) (R x p.1) (t.toOrderHom p.1) p.2
  exact congrArg f ((blocks d).symm_apply_apply (i,b))

private theorem cover (j : Idx (twistedArrowOrdinal.obj d)) : ∃ i b, j = block d i b :=
  let ⟨⟨i,b⟩,h⟩ := (blocks d).surjective j; ⟨i,b,h.symm⟩

private theorem valid (x : Span n d) (t : d ⟶ ⦋1⦌) : Set.range (encode x t) ∈ total n := by
  have le (i : Idx d) : L x i ≤ R x i := x.toOrderHom.monotone (leBlock ..)
  constructor
  · rintro _ ⟨j,rfl⟩
    obtain ⟨i,b,rfl⟩ := cover j
    rw [enc]
    cases b <;> by_cases k : t.toOrderHom i = 0 <;> simp [node,k,lo,hi,tag,first,last,oldL,oldR,freshL,freshR,le]
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    obtain ⟨a,b,rfl⟩ := cover i
    obtain ⟨c,e,rfl⟩ := cover j
    rw [enc,enc]
    rcases le_total a c with h|h
    · exact (node_fits (nested x h).1 (nested x h).2 (le c) (t.toOrderHom.monotone h) b e).1
    · exact (node_fits (nested x h).1 (nested x h).2 (le a) (t.toOrderHom.monotone h) e b).2

private theorem enc_pre (x : Span n d) (t : d ⟶ ⦋1⦌) (f : e ⟶ d) :
    encode (twistedArrowOrdinal.map f ≫ x) (f ≫ t) = pre (encode x t) (twistedArrowOrdinal.map f) := by
  refine DFunLike.ext _ _ fun j ↦ ?_
  obtain ⟨i,b,rfl⟩ := cover j
  rw [enc]
  change _ = encode x t ((twistedArrowOrdinal.map f).toOrderHom (block e i b))
  rw [block_map,enc]
  have h (b) := congrArg x.toOrderHom (block_map f i b)
  exact congrArg₂ (fun a b ↦ node a b (t.toOrderHom (f.toOrderHom i)) _) (h false) (h true)

private def read (B : Data C (total n)) : twistedArrow Δ[n] ⊗ Δ[1] ⟶ twistedArrow C where
  app _ := ↾fun z ↦ B.val _ (valid (stdSimplex.objEquiv z.1) (stdSimplex.objEquiv z.2))
  naturality := by
    rintro ⟨d⟩ ⟨e⟩ f
    apply ConcreteCategory.hom_ext
    rintro ⟨x,t⟩
    let y := stdSimplex.objEquiv x
    let u := stdSimplex.objEquiv t
    change B.val _ (valid (twistedArrowOrdinal.map f.unop ≫ y) (f.unop ≫ u)) =
      C.map (twistedArrowOrdinal.map f.unop).op (B.val _ (valid y u))
    have hv := valid (twistedArrowOrdinal.map f.unop ≫ y) (f.unop ≫ u)
    generalize_proofs
    simpa only [enc_pre] using (B.nat _ (twistedArrowOrdinal.map f.unop) (valid y u)
      (enc_pre y u f.unop ▸ hv)).symm

private theorem initial (x : Span n d) (j : Idx (twistedArrowOrdinal.obj d)) :
    encode x (SimplexCategory.const d ⦋1⦌ 0) j =
      (if (twistedCut d).toOrderHom j = 0 then freshL (x.toOrderHom j) else freshR (x.toOrderHom j)) := by
  obtain ⟨i,b,rfl⟩ := cover j
  rw [enc]
  cases b
  · have e := congrArg (fun g : d ⟶ ⦋1⦌ ↦ g.toOrderHom i) (cutLeft d)
    rw [ite_eq_left (show (twistedCut d).toOrderHom (block d i false) = 0 from e)]; rfl
  · have e := congrArg (fun g : d ⟶ ⦋1⦌ ↦ g.toOrderHom i.rev) (cutRight d)
    rw [show (twistedCut d).toOrderHom (block d i true) = 1 from e, ite_eq_right (by decide)]; rfl

private theorem normalized (B : Data C (total n)) : CutNormalized (ι₀ ≫ read B) := by
  apply cutCompatible_iff_cutNormalized.mp
  intro m d e x y j k h
  let X := stdSimplex.objEquiv x
  let Y := stdSimplex.objEquiv y
  let t (d : SimplexCategory) := SimplexCategory.const d ⦋1⦌ 0
  have e₁ : j ≫ X = k ≫ Y := congrArg stdSimplex.objEquiv (congrArg Prod.fst h)
  have e₂ : j ≫ twistedCut d = k ≫ twistedCut e :=
    stdSimplex.objEquiv.symm.injective (congrArg Prod.snd h)
  have eq : pre (encode X (t d)) j = pre (encode Y (t e)) k := by
    refine DFunLike.ext _ _ fun i ↦ ?_
    change encode X (t d) (j.toOrderHom i) = encode Y (t e) (k.toOrderHom i)
    have a := congrArg (fun g : m ⟶ ⦋n⦌ ↦ g.toOrderHom i) e₁
    have b := congrArg (fun g : m ⟶ ⦋1⦌ ↦ g.toOrderHom i) e₂
    change X.toOrderHom (j.toOrderHom i) = Y.toOrderHom (k.toOrderHom i) at a
    change (twistedCut d).toOrderHom (j.toOrderHom i) = (twistedCut e).toOrderHom (k.toOrderHom i) at b
    rw [initial,initial,a,b]
  have hj := closed_total (Set.range_comp_subset_range j.toOrderHom _) (valid X (t d))
  have hk := closed_total (Set.range_comp_subset_range k.toOrderHom _) (valid Y (t e))
  refine (B.nat _ j (valid X (t d)) hj).trans (Eq.trans ?_ (B.nat _ k (valid Y (t e)) hk).symm)
  simp only [eq]

/-- These are the faces read at the terminal end, on the boundary and
on the two pure blocks, respectively. -/
@[expose] def FixedFace (x : Span n d) (t : d ⟶ ⦋1⦌) (j : e ⟶ twistedArrowOrdinal.obj d) : Prop :=
  t = SimplexCategory.const d ⦋1⦌ 1 ∨ (∃ i, i ∉ Set.range x.toOrderHom) ∨
  (∀ i, (twistedCut d).toOrderHom (j.toOrderHom i) = 0) ∨
  (∀ i, (twistedCut d).toOrderHom (j.toOrderHom i) = 1)

variable (a : twistedArrow Δ[n] ⟶ twistedArrow C)

/-- The prescribed part consists of the original section, the two pure
blocks, and words missing a diagram index. Only evaluations on those words
are required, not any paths or choices of fillers. -/
@[expose] def Preserves (A : Data C (prescribed n)) : Prop :=
  ∀ {d m : SimplexCategory} (x : Span n d) (t : d ⟶ ⦋1⦌) (j : m ⟶ twistedArrowOrdinal.obj d),
    FixedFace x t j →
    ∃ h, A.val (pre (encode x t) j) h = C.map j.op (a.app (op d) (stdSimplex.objEquiv.symm x))

/-- Read the simultaneous inner-horn extension as a relative homotopy. -/
theorem normalizesRel [C.Quasicategory] (A : Data C (prescribed n)) (h : Preserves a A) :
    ∃ G : twistedArrow Δ[n] ⊗ Δ[1] ⟶ twistedArrow C, IsCutNormalization a G ∧
      Functor.whiskerLeft twistedArrowOrdinal.op (boundary n).ι ▷ Δ[1] ≫ G =
        fst _ _ ≫ Functor.whiskerLeft twistedArrowOrdinal.op (boundary n).ι ≫ a := by
  obtain ⟨B,ab⟩ := extend A
  have eq {d m} (x : Span n d) (t : d ⟶ ⦋1⦌) (j : m ⟶ twistedArrowOrdinal.obj d)
      (w : FixedFace x t j) :
      C.map j.op (B.val _ (valid x t)) = C.map j.op (a.app (op d) (stdSimplex.objEquiv.symm x)) := by
    obtain ⟨p,q⟩ := h x t j w
    exact (B.nat _ _ _ p.1).trans ((ab _ p p.1).symm.trans q)
  have same {d} (x : Span n d) (t : d ⟶ ⦋1⦌)
      (w : t = SimplexCategory.const d ⦋1⦌ 1 ∨ ∃ i, i ∉ Set.range x.toOrderHom) :
      B.val _ (valid x t) = a.app (op d) (stdSimplex.objEquiv.symm x) := by
    have hw := eq x t (𝟙 _) (w.imp_right Or.inl)
    rw [op_id,C.map_id] at hw; exact hw
  refine ⟨read B, ⟨?_, ?_, normalized B⟩, ?_⟩
  · apply SSet.hom_ext
    rintro ⟨d⟩
    apply ConcreteCategory.hom_ext
    intro x
    exact same (stdSimplex.objEquiv x) _ (.inl rfl)
  · apply Limits.prod.hom_ext
    · rw [Category.assoc, twistedArrowProjection_fst, Category.assoc, Category.assoc,
        twistedArrowProjection_fst]
      apply SSet.hom_ext
      rintro ⟨d⟩
      apply ConcreteCategory.hom_ext
      rintro ⟨x,t⟩
      exact eq (stdSimplex.objEquiv x) (stdSimplex.objEquiv t) (inl' d d)
        (.inr (.inr (.inl (fun i ↦ congrArg (fun g : d ⟶ ⦋1⦌ ↦ g.toOrderHom i) (cutLeft d)))))
    · rw [Category.assoc, twistedArrowProjection_snd, Category.assoc, Category.assoc,
        twistedArrowProjection_snd]
      apply SSet.hom_ext
      rintro ⟨d⟩
      apply ConcreteCategory.hom_ext
      rintro ⟨x,t⟩
      apply opObjEquiv.injective
      exact eq (stdSimplex.objEquiv x) (stdSimplex.objEquiv t) (inr' d d)
        (.inr (.inr (.inr (fun i ↦ congrArg (fun g : d ⟶ ⦋1⦌ ↦ g.toOrderHom i) (cutRight d)))))
  · apply SSet.hom_ext
    rintro ⟨d⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨x,hx⟩,t⟩
    exact same (stdSimplex.objEquiv x) (stdSimplex.objEquiv t)
      (.inr ((mem_boundary_iff_notMem_range x).mp hx))

end
end HigherToposTheory.WeakExponentialLimit.IntervalShell

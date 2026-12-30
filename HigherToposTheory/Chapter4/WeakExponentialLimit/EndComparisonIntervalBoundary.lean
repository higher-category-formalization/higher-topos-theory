module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonOldIntervals
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonOldIntervals
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonIntervalWords
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrow
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonDescent

/-!
# Prescribed words on the relative twisted cylinder

On the boundary we forget the other endpoint of each interval and read the
cut cylinder. On an old face the sorted presentation uses only indices present
in the word, so boundary normalization identifies these two prescriptions.
Pure words are read directly from the source and target diagrams.
-/
public section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories AugmentedSimplexCategory
open scoped Simplicial
universe u
namespace HigherToposTheory.WeakExponentialLimit.IntervalShell
open HornShell
noncomputable section
variable {n : ℕ} {m d e : SimplexCategory} {C : SSet.{u}}
local notation "tw" => Functor.whiskerLeft twistedArrowOrdinal.op

private abbrev Valid (w : Word (Vertex n) m) := Set.range w ∈ total n
private def Missing (w : Word (Vertex n) m) := ∃ i, ∀ j, lo (w j) ≠ i ∧ hi (w j) ≠ i
private def side (v : Vertex n) : Fin 2 := if tag v ≤ 1 then 0 else 1

private theorem label_mono {u v : Vertex n} (h : u ≤ v) (hu : lo u ≤ hi u)
    (hv : lo v ≤ hi v) (k : Fits u v) : first u ≤ first v := by
  rcases Prod.Lex.le_iff.mp h with lt|⟨_,l⟩
  · change tag u < tag v at lt
    have p := k.1
    have q := k.2.1
    have r := k.2.2.1
    have s := k.2.2.2
    unfold Old at p q r
    unfold lo hi at *
    split_ifs at * <;> omega
  · rcases Prod.Lex.le_iff.mp l with lt | ⟨e,_⟩
    · exact lt.le
    · exact e.le

private def label (w : Word (Vertex n) m) (h : Valid w) : m ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ first (w i), fun i j p ↦ label_mono (w.monotone p)
    (h.1 _ (Set.mem_range_self i)) (h.1 _ (Set.mem_range_self j))
    (h.2 _ (Set.mem_range_self i) _ (Set.mem_range_self j))⟩

private def color (w : Word (Vertex n) m) : m ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ side (w i), by
    intro i j h
    have k : tag (w i) ≤ tag (w j) := (Prod.Lex.le_iff.mp (w.monotone h)).elim
      (fun l ↦ le_of_lt l) (fun l ↦ le_of_eq l.1)
    simp only [side]; split_ifs <;> first | decide | omega⟩

private theorem enc_label (x : Span n d) (t : d ⟶ ⦋1⦌) (j : m ⟶ twistedArrowOrdinal.obj d)
    (h : Valid (pre (encode x t) j)) : label _ h = j ≫ x := by
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun i ↦ ?_
  change first (encode x t (j.toOrderHom i)) = x.toOrderHom (j.toOrderHom i)
  obtain ⟨k,b,e⟩ := cover (j.toOrderHom i)
  rw [e,enc]; cases b <;> simp only [node, Bool.false_eq_true, ite_false, ite_true] <;> split_ifs <;> rfl

private theorem enc_color (x : Span n d) (t : d ⟶ ⦋1⦌) (j : m ⟶ twistedArrowOrdinal.obj d) :
    color (pre (encode x t) j) = j ≫ twistedCut d := by
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun i ↦ ?_
  change side (encode x t (j.toOrderHom i)) = (twistedCut d).toOrderHom (j.toOrderHom i)
  obtain ⟨k,b,e⟩ := cover (j.toOrderHom i)
  rw [e,enc]; cases b
  · have u : (twistedCut d).toOrderHom (block d k false) = 0 :=
      congrArg (fun g : d ⟶ ⦋1⦌ ↦ g.toOrderHom k) (cutLeft d)
    rw [u]; simp only [node, Bool.false_eq_true, ite_false]; split_ifs <;> rfl
  · have u : (twistedCut d).toOrderHom (block d k true) = 1 :=
      congrArg (fun g : d ⟶ ⦋1⦌ ↦ g.toOrderHom k.rev) (cutRight d)
    rw [u]; simp only [node, ite_true]; split_ifs <;> rfl

private theorem enc_missing (x : Span n d) (t : d ⟶ ⦋1⦌) (j : m ⟶ twistedArrowOrdinal.obj d)
    (h : ∃ i, i ∉ Set.range x.toOrderHom) : Missing (pre (encode x t) j) := by
  obtain ⟨i,h⟩ := h
  refine ⟨i,fun k ↦ ?_⟩
  obtain ⟨a,b,e⟩ := cover (j.toOrderHom k)
  have l : L x a ≠ i := fun eq ↦ h ⟨_,eq⟩
  have r : R x a ≠ i := fun eq ↦ h ⟨_,eq⟩
  change lo (encode x t (j.toOrderHom k)) ≠ i ∧ hi (encode x t (j.toOrderHom k)) ≠ i
  rw [e,enc]
  cases b <;> by_cases u : t.toOrderHom a = 0 <;>
    simp [node,u,lo,hi,first,last,tag,freshL,freshR,oldL,oldR,l,r]

private theorem sorted_missing {w : Word (Vertex n) m} (h : Missing w) (x : Span n d)
    (hk : Set.range (keys x) = Set.range (key ∘ w)) : ∃ i, i ∉ Set.range x.toOrderHom := by
  obtain ⟨i,h⟩ := h
  refine ⟨i,?_⟩
  rintro ⟨j,hj⟩
  obtain ⟨a,b,rfl⟩ := cover j
  obtain ⟨l,e⟩ : keys x a ∈ Set.range (key ∘ w) := by rw [← hk]; exact Set.mem_range_self a
  cases b
  · exact (h l).1 ((congrArg (fun z ↦ (ofLex z).1) e).trans hj)
  · exact (h l).2 ((Fin.rev_injective (congrArg (fun z ↦ (ofLex z).2) e)).trans hj)

private def face (p : m ⟶ ⦋n⦌) (h : ∃ i, i ∉ Set.range p.toOrderHom) :
    (boundary.{u} n).toSSet.obj (op m) :=
  ⟨stdSimplex.objEquiv.symm p,(mem_boundary_iff_notMem_range _).mpr h⟩

private def faceWord (w : Word (Vertex n) m) (h : Valid w) (k : Missing w) :
    (boundary.{u} n).toSSet.obj (op m) := face (label w h) (by
  obtain ⟨i,hh⟩ := k
  refine ⟨i,?_⟩
  rintro ⟨j,hj⟩
  change first (w j) = i at hj
  specialize hh j
  unfold lo hi at hh
  split_ifs at hh <;> omega)

variable {a : twistedArrow Δ[n] ⟶ twistedArrow C}
    (b : CutCompatible (tw (boundary n).ι ≫ a))

private abbrev boundaryVal (w : Word (Vertex n) m) (h : Valid w) (k : Missing w) :=
  b.cylinder.app (op m) (faceWord w h k, stdSimplex.objEquiv.symm (color w))

private theorem boundary_eval (x : Span n d) (t : d ⟶ ⦋1⦌) (j : m ⟶ twistedArrowOrdinal.obj d)
    (hx : ∃ i, i ∉ Set.range x.toOrderHom) (h : Valid (pre (encode x t) j)) :
    boundaryVal b _ h (enc_missing x t j hx) = eval a x j := by
  refine Eq.trans ?_ (b.cylinder_app (face x hx) j)
  apply congrArg (b.cylinder.app (op m))
  refine Prod.ext (Subtype.ext ?_) (congrArg stdSimplex.objEquiv.symm (enc_color x t j))
  exact congrArg stdSimplex.objEquiv.symm (enc_label x t j h)

private def leg (d : SimplexCategory) (i : Fin 2) : d ⟶ twistedArrowOrdinal.obj d :=
  if i = 0 then inl' d d else inr' d d

private theorem factor_leg (j : m ⟶ twistedArrowOrdinal.obj d) (i : Fin 2)
    (h : j ≫ twistedCut d = SimplexCategory.const m ⦋1⦌ i) :
    ∃ r : m ⟶ d, r ≫ leg d i = j := by
  have hs : StrictMono (leg d i).toOrderHom := by
    intro u v huv
    fin_cases i
    · change l u < l v
      rw [inl'_eval,inl'_eval]; exact huv
    · change r u < r v
      rw [inr'_eval,inr'_eval]; exact Nat.add_lt_add_left huv _
  obtain ⟨r,hr⟩ := factor _ hs _ j.toOrderHom.monotone (by
    rintro _ ⟨u,rfl⟩
    obtain ⟨a,c,e⟩ := cover (j.toOrderHom u)
    have t : (twistedCut d).toOrderHom (j.toOrderHom u) = i :=
      congrArg (fun g : m ⟶ ⦋1⦌ ↦ g.toOrderHom u) h
    rw [e] at t ⊢
    cases c
    · have eq : (twistedCut d).toOrderHom (block d a false) = 0 :=
        congrArg (fun g : d ⟶ ⦋1⦌ ↦ g.toOrderHom a) (cutLeft d)
      rw [← t,eq]; exact ⟨a,rfl⟩
    · have eq : (twistedCut d).toOrderHom (block d a true) = 1 :=
        congrArg (fun g : d ⟶ ⦋1⦌ ↦ g.toOrderHom a.rev) (cutRight d)
      rw [← t,eq]; exact ⟨a.rev,rfl⟩)
  exact ⟨r, SimplexCategory.Hom.ext _ _ (DFunLike.ext _ _ hr)⟩

variable {Z E : Δ[n] ⟶ C}
  (hz : a ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z)
  (he : a ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E)

private def diagram (Z E : Δ[n] ⟶ C) (i : Fin 2) := if i = 0 then Z else E
private abbrev pureVal (Z E : Δ[n] ⟶ C) (w : Word (Vertex n) m) (h : Valid w) (i : Fin 2) :=
  (diagram Z E i).app (op m) (stdSimplex.objEquiv.symm (label w h))

include hz he in
private theorem pure_eval (x : Span n d) (t : d ⟶ ⦋1⦌) (j : m ⟶ twistedArrowOrdinal.obj d)
    (h : Valid (pre (encode x t) j)) (i : Fin 2)
    (u : j ≫ twistedCut d = SimplexCategory.const m ⦋1⦌ i) :
    pureVal Z E _ h i = eval a x j := by
  obtain ⟨r,rfl⟩ := factor_leg j i u
  unfold pureVal eval
  rw [enc_label, op_comp, C.map_comp, ConcreteCategory.comp_apply, Category.assoc]
  have e : C.map (leg d i).op (a.app (op d) (stdSimplex.objEquiv.symm x)) =
      (diagram Z E i).app (op d) (stdSimplex.objEquiv.symm (leg d i ≫ x)) := by
    fin_cases i
    · exact congrArg (fun g : twistedArrow Δ[n] ⟶ C ↦ g.app (op d) (stdSimplex.objEquiv.symm x)) hz
    · exact congrArg (fun g : twistedArrow Δ[n] ⟶ C.op ↦ opObjEquiv
        (g.app (op d) (stdSimplex.objEquiv.symm x))) he
  rw [e, ← NatTrans.naturality_apply]; rfl

include hz he in
private theorem boundary_pure (w : Word (Vertex n) m) (h : Valid w) (k : Missing w)
    (i : Fin 2) (c : color w = SimplexCategory.const m ⦋1⦌ i) :
    boundaryVal b w h k = pureVal Z E w h i := by
  unfold boundaryVal
  rw [c]
  fin_cases i
  · have bz : ι₀ ≫ b.cylinder = (boundary n).ι ≫ Z := by
      apply b.source
      rw [Category.assoc, hz, ← Category.assoc, ← Category.assoc]
      congr 1
    exact congrArg (fun g ↦ g.app (op m) (faceWord w h k)) bz
  · have be : ι₁ ≫ b.cylinder = (boundary n).ι ≫ E := by
      apply b.target
      rw [Category.assoc, he, opFunctor.map_comp, ← Category.assoc, ← Category.assoc]
      congr 1
    exact congrArg (fun g ↦ g.app (op m) (faceWord w h k)) be

private def Realizes (Z E : Δ[n] ⟶ C) (w : Word (Vertex n) m) (h : Valid w)
    (v : C.obj (op m)) : Prop :=
  (∃ (d : SimplexCategory) (x : Span n d) (j : m ⟶ twistedArrowOrdinal.obj d),
    w = pre (terminal x) j ∧ v = eval a x j) ∨
  (∃ k : Missing w, v = boundaryVal b w h k) ∨
  (∃ i, color w = SimplexCategory.const m ⦋1⦌ i ∧ v = pureVal Z E w h i)

private theorem old_word (x : Span n d) (j : m ⟶ twistedArrowOrdinal.obj d) :
    ∀ i, Old (pre (terminal x) j i) := by
  intro i
  change Old (terminal x (j.toOrderHom i))
  obtain ⟨l,c,h⟩ := cover (j.toOrderHom i)
  rw [h,terminal_block]; cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem old_boundary (x : Span n d) (j : m ⟶ twistedArrowOrdinal.obj d)
    (h : Valid (pre (terminal x) j)) (k : Missing (pre (terminal x) j)) :
    boundaryVal b _ h k = eval a x j := by
  obtain ⟨e,y,l,_,hk,eq⟩ := sortedPresentation _ h (old_word x j)
  have hm := sorted_missing k y hk
  refine Eq.trans ?_ (oldFace_eq a y l x j eq)
  have hv : Valid (pre (terminal y) l) := by rw [eq]; exact h
  have w := boundary_eval b y (SimplexCategory.const e ⦋1⦌ 1) l hm hv
  change boundaryVal b (pre (terminal y) l) _ _ = _ at w
  simpa only [eq] using w

include hz he in
private theorem realizes_old (x : Span n d) (j : m ⟶ twistedArrowOrdinal.obj d)
    {h : Valid (pre (terminal x) j)} {v : C.obj (op m)}
    (r : Realizes b Z E _ h v) : v = eval a x j := by
  rcases r with ⟨_,y,l,u,rfl⟩ | ⟨k,rfl⟩ | ⟨i,c,rfl⟩
  · exact oldFace_eq a y l x j u.symm
  · exact old_boundary b x j h k
  · exact pure_eval hz he x (SimplexCategory.const d ⦋1⦌ 1) j h i
      ((enc_color x _ j).symm.trans c)

include hz he in
private theorem realizes_unique {w : Word (Vertex n) m} {h : Valid w} {v u : C.obj (op m)}
    (r : Realizes b Z E w h v) (s : Realizes b Z E w h u) : v = u := by
  rcases r with ⟨_,x,j,rfl,rfl⟩ | r
  · exact (realizes_old b hz he x j s).symm
  rcases s with ⟨_,x,j,rfl,rfl⟩ | s
  · exact realizes_old b hz he x j (Or.inr r)
  rcases r with ⟨k,rfl⟩ | ⟨i,c,rfl⟩ <;> rcases s with ⟨l,rfl⟩ | ⟨j,e,rfl⟩
  · rfl
  · exact boundary_pure b hz he _ h k j e
  · exact (boundary_pure b hz he _ h l i c).symm
  · have eq : i = j := congrArg (fun g : m ⟶ ⦋1⦌ ↦ g.toOrderHom 0) (c.symm.trans e)
    rw [eq]

private theorem realizes_pre {w : Word (Vertex n) m} {h : Valid w} {v : C.obj (op m)}
    (r : Realizes b Z E w h v) (f : d ⟶ m) (k : Valid (pre w f)) :
    Realizes b Z E _ k (C.map f.op v) := by
  rcases r with ⟨_,x,j,rfl,rfl⟩ | ⟨⟨i,l⟩,rfl⟩ | ⟨i,c,rfl⟩
  · left
    refine ⟨_,x,f ≫ j,rfl,?_⟩
    unfold eval; rw [op_comp,C.map_comp]; rfl
  · refine Or.inr (Or.inl ⟨⟨i,fun t ↦ l (f.toOrderHom t)⟩,?_⟩)
    let z : ((boundary n).toSSet ⊗ (Δ[1] : SSet.{u})).obj (op m) :=
      (faceWord w h ⟨i,l⟩, stdSimplex.objEquiv.symm (color w))
    unfold boundaryVal
    generalize b.cylinder = q
    exact (q.naturality_apply f.op z).symm
  · refine Or.inr (Or.inr ⟨i,?_,?_⟩)
    · change f ≫ color w = _
      rw [c]; rfl
    · unfold pureVal; rw [← NatTrans.naturality_apply]; rfl

private theorem realizes_exists (Z E : Δ[n] ⟶ C) (w : Word (Vertex n) m)
    (h : Set.range w ∈ prescribed n) : ∃ v, Realizes b Z E w h.1 v := by
  by_cases k : Missing w
  · exact ⟨_,.inr (.inl ⟨k,rfl⟩)⟩
  by_cases o : ∀ i, Old (w i)
  · obtain ⟨d,x,j,_,_,e⟩ := sortedPresentation w h.1 o
    exact ⟨_, .inl ⟨d,x,j,e.symm,rfl⟩⟩
  by_cases p : ∃ i, color w = SimplexCategory.const m ⦋1⦌ i
  · obtain ⟨i,e⟩ := p
    exact ⟨_,.inr (.inr ⟨i,e,rfl⟩)⟩
  exfalso
  apply h.2
  refine ⟨?_,?_,?_,?_⟩
  · by_contra u
    apply p
    refine ⟨1,SimplexCategory.Hom.ext _ _ (DFunLike.ext _ _ fun i ↦ ?_)⟩
    exact ite_eq_right (fun hi ↦ u ⟨_, Set.mem_range_self i,hi⟩)
  · by_contra u
    apply p
    refine ⟨0,SimplexCategory.Hom.ext _ _ (DFunLike.ext _ _ fun i ↦ ?_)⟩
    have t : ¬ 2 ≤ tag (w i) := fun hi ↦ u ⟨_, Set.mem_range_self i,hi⟩
    exact ite_eq_left (by omega)
  · push Not at o
    obtain ⟨i,hi⟩ := o
    refine ⟨_, Set.mem_range_self i,?_⟩
    omega
  · intro i
    by_contra u
    exact k ⟨i,fun j ↦ ⟨fun e ↦ u ⟨_,Set.mem_range_self j,.inl e⟩,
      fun e ↦ u ⟨_,Set.mem_range_self j,.inr e⟩⟩⟩

private theorem prescribed_old (x : Span n d) (j : m ⟶ twistedArrowOrdinal.obj d) :
    ¬ Mixed (Set.range (pre (terminal x) j)) := by
  rintro ⟨_,_,⟨_,⟨i,rfl⟩,u⟩,_⟩
  have e := old_word x j i
  unfold Old at e; omega

private theorem prescribed_missing {w : Word (Vertex n) m} (k : Missing w) :
    ¬ Mixed (Set.range w) := by
  obtain ⟨i,hi⟩ := k
  intro p
  obtain ⟨_,⟨j,rfl⟩,u⟩ := p.2.2.2 i
  exact u.elim (hi j).1 (hi j).2

private theorem prescribed_pure {w : Word (Vertex n) m} (i : Fin 2)
    (h : color w = SimplexCategory.const m ⦋1⦌ i) : ¬ Mixed (Set.range w) := by
  rintro ⟨⟨_,⟨j,rfl⟩,u⟩,⟨_,⟨l,rfl⟩,v⟩,_⟩
  have e (a) : side (w a) = i := congrArg (fun g : m ⟶ ⦋1⦌ ↦ g.toOrderHom a) h
  have f := (e j).trans (e l).symm
  unfold side at f
  rw [ite_eq_left u,ite_eq_right (show ¬tag (w l) ≤ 1 by omega)] at f
  exact (by decide : (0 : Fin 2) ≠ 1) f

/-- The given twisted section, the normalized boundary cylinder and the two
pure diagrams determine matching data on the entire prescribed subcomplex. -/
theorem exists_preserves {Z E : Δ[n] ⟶ C} (a : twistedArrow Δ[n] ⟶ twistedArrow C)
    (hz : a ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z)
    (he : a ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E)
    (hn : CutNormalized (tw (boundary n).ι ≫ a)) :
    ∃ A : Data C (prescribed n), Preserves a A := by
  let b := cutCompatible_iff_cutNormalized.mpr hn
  let A : Data C (prescribed n) := {
    val := fun w h ↦ (realizes_exists b Z E w h).choose
    nat := fun w f h k ↦ realizes_unique b hz he
      (realizes_pre b (realizes_exists b Z E w h).choose_spec f k.1)
      (realizes_exists b Z E _ k).choose_spec }
  refine ⟨A,?_⟩
  intro d m x t j p
  have h : Valid (pre (encode x t) j) := closed_total
    (Set.range_comp_subset_range j.toOrderHom (encode x t)) (valid x t)
  have finish (u : ¬ Mixed (Set.range (pre (encode x t) j)))
      (r : Realizes b Z E _ h (eval a x j)) :
      ∃ k, A.val (pre (encode x t) j) k = eval a x j :=
    ⟨⟨h,u⟩, realizes_unique b hz he (realizes_exists b Z E _ ⟨h,u⟩).choose_spec r⟩
  have pure (i : Fin 2) (c : ∀ l, (twistedCut d).toOrderHom (j.toOrderHom l) = i) :
      ∃ k, A.val (pre (encode x t) j) k = eval a x j := by
    have eq : j ≫ twistedCut d = SimplexCategory.const m ⦋1⦌ i :=
      SimplexCategory.Hom.ext _ _ (DFunLike.ext _ _ c)
    have e := (enc_color x t j).trans eq
    exact finish (prescribed_pure i e) (.inr (.inr ⟨i,e,(pure_eval hz he x t j h i eq).symm⟩))
  rcases p with rfl | k | c | c
  · exact finish (prescribed_old x j) (.inl ⟨_,x,j,rfl,rfl⟩)
  · exact finish (prescribed_missing (enc_missing x t j k))
      (.inr (.inl ⟨_,(boundary_eval b x t j k h).symm⟩))
  · exact pure 0 c
  · exact pure 1 c

/-- Stationary-boundary normalization for a simplex of arbitrary dimension.
The entire boundary and both diagrams are fixed, not just their vertices. -/
theorem normalizesRel_boundary [C.Quasicategory] {Z E : Δ[n] ⟶ C}
    (a : twistedArrow Δ[n] ⟶ twistedArrow C)
    (hz : a ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z)
    (he : a ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E)
    (hn : CutNormalized (tw (boundary n).ι ≫ a)) :
    ∃ G : twistedArrow Δ[n] ⊗ Δ[1] ⟶ twistedArrow C, IsCutNormalization a G ∧
      tw (boundary n).ι ▷ Δ[1] ≫ G = fst _ _ ≫ tw (boundary n).ι ≫ a := by
  obtain ⟨A,h⟩ := exists_preserves a hz he hn
  exact normalizesRel a A h

end
end HigherToposTheory.WeakExponentialLimit.IntervalShell

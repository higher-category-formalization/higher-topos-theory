module

public import HigherToposTheory.Chapter7.InductiveDimensionComparison
import Mathlib.Topology.ShrinkingLemma

/-!
# Bounding small inductive dimension by covering dimension

For [HTT Remark 7.2.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=756),
finite-order covers yield simultaneous separators. Applying countably many of them to
basis neighborhoods bounds the inductive dimension of each relative frontier.
-/

public section

open Set TopologicalSpace

universe u v

namespace HigherToposTheory.CoveringDimensionComparison
open HigherToposTheory
variable {X : Type u} [TopologicalSpace X]
private noncomputable def support {ι : Type v} [Fintype ι] (F : ι → Set X) (x : X) : Finset ι := by
  classical exact Finset.univ.filter (fun i => x ∈ F i)
omit [TopologicalSpace X] in
private theorem mem_support {ι : Type v} [Fintype ι] {F : ι → Set X} {x i} :
    i ∈ support F x ↔ x ∈ F i := by classical simp [support]

/-- When m opposite pairs remain to be separated, remove all points of top
multiplicity m. Their support I is unique, so different I-strata are disjoint
closed sets. The closed supports carry signs for the last pending pair. -/
private theorem finite_support_split [NormalSpace X] {ι : Type v} [Fintype ι]
    (F : ι → Set X) (fc : ∀ i, IsClosed (F i)) (cover : ∀ x, ∃ i, x ∈ F i)
    (m : ℕ) (Y : Set X) (yc : IsClosed Y) (order : ∀ x ∈ Y, (support F x).card ≤ m)
    (A B : Fin m → Set X) (ca : ∀ i, IsClosed (A i)) (cb : ∀ i, IsClosed (B i))
    (dis : ∀ i, Disjoint (A i) (B i)) (sign : ∀ i j, Disjoint (F i) (A j) ∨ Disjoint (F i) (B j)) :
    ∃ L R : Fin m → Set X, (∀ j, IsClosed (L j) ∧ IsClosed (R j) ∧ Disjoint (L j) (R j) ∧
      A j ⊆ interior (L j) ∧ B j ⊆ interior (R j)) ∧ Y ⊆ ⋃ j, (interior (L j) ∪ interior (R j)) := by
  classical
  induction m generalizing Y with
  | zero =>
    refine ⟨Fin.elim0,Fin.elim0,(fun i => Fin.elim0 i),?_⟩
    intro x hx
    obtain ⟨i,hi⟩ := cover x
    have pos := Finset.card_pos.mpr (show (support F x).Nonempty from ⟨i,mem_support.mpr hi⟩)
    exact (Nat.not_lt_of_ge (order x hx) pos).elim
  | succ m ih =>
    let j := Fin.last m
    let S (I : Finset ι) := Y ∩ ⋂ i ∈ I, F i
    have cS (I : Finset ι) : IsClosed (S I) :=
      yc.inter (isClosed_biInter (fun i _ => fc i))
    have unique {x : X} {I : Finset ι} (card : I.card = m+1) (hx : x ∈ S I) : I = support F x := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        exact mem_support.mpr (mem_iInter₂.mp hx.2 i hi)
      · rw [card]; exact order x hx.1
    let P := ⋃ I : {I : Finset ι // I.card = m+1 ∧ ¬ Disjoint (S I) (A j)}, S I.val
    let Q := ⋃ I : {I : Finset ι // I.card = m+1 ∧ Disjoint (S I) (A j)}, S I.val
    have cp : IsClosed P := isClosed_iUnion_of_finite (fun i => cS i.val)
    have cq : IsClosed Q := isClosed_iUnion_of_finite (fun i => cS i.val)
    have dp : Disjoint (A j ∪ P) (B j ∪ Q) := by
      apply Set.disjoint_left.mpr
      rintro x (ha|hp) (hb|hq)
      · exact Set.disjoint_left.mp (dis j) ha hb
      · obtain ⟨I,hi⟩ := mem_iUnion.mp hq
        exact Set.disjoint_left.mp I.property.2 hi ha
      · obtain ⟨I,hi⟩ := mem_iUnion.mp hp
        obtain ⟨i,hiI⟩ := Finset.card_pos.mp (show 0 < I.val.card by rw [I.property.1]; omega)
        rcases sign i j with hd|hd
        · apply I.property.2
          exact Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp hd (mem_iInter₂.mp hx.2 i hiI) hy)
        · exact Set.disjoint_left.mp hd (mem_iInter₂.mp hi.2 i hiI) hb
      · obtain ⟨I,hi⟩ := mem_iUnion.mp hp
        obtain ⟨J,hj⟩ := mem_iUnion.mp hq
        have eq := (unique I.property.1 hi).trans (unique J.property.1 hj).symm
        exact I.property.2 (eq ▸ J.property.2)
    obtain ⟨L,R,cl,cr,dlr,al,br⟩ := InductiveDimensionComparison.exists_disjoint_closed_neighborhoods ((ca j).union cp) ((cb j).union cq) dp
    let Z := Y \ (interior L ∪ interior R)
    have cz : IsClosed Z := yc.sdiff (isOpen_interior.union isOpen_interior)
    have lower (x) (hx : x ∈ Z) : (support F x).card ≤ m := by
      have le := order x hx.1
      by_contra! gt
      let I := support F x
      have ci : I.card = m+1 := by dsimp [I]; omega
      have hs : x ∈ S I := ⟨hx.1, mem_iInter₂.mpr (fun i hi => mem_support.mp hi)⟩
      by_cases h : Disjoint (S I) (A j)
      · exact hx.2 (Or.inr (br (Or.inr (mem_iUnion.mpr ⟨⟨I,ci,h⟩,hs⟩))))
      · exact hx.2 (Or.inl (al (Or.inr (mem_iUnion.mpr ⟨⟨I,ci,h⟩,hs⟩))))
    obtain ⟨a,b,pab,cab⟩ := ih Z cz lower (fun i => A i.castSucc) (fun i => B i.castSucc)
      (fun i => ca i.castSucc) (fun i => cb i.castSucc) (fun i => dis i.castSucc) (fun i t => sign i t.castSucc)
    refine ⟨Fin.lastCases L a,Fin.lastCases R b,?_,?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [j] using (show IsClosed L ∧ IsClosed R ∧ Disjoint L R ∧ A j ⊆ interior L ∧ B j ⊆ interior R
          from ⟨cl,cr,dlr,fun _ hx => al (Or.inl hx),fun _ hx => br (Or.inl hx)⟩)
      · simpa using pab i
    · intro x hx
      by_cases hy : x ∈ interior L ∪ interior R
      · exact mem_iUnion.mpr ⟨j,by simpa [j] using hy⟩
      · obtain ⟨i,hi⟩ := mem_iUnion.mp (cab (show x ∈ Z from ⟨hx,hy⟩))
        exact mem_iUnion.mpr ⟨i.castSucc,by simpa using hi⟩

/-- Finite open covers of order at most n+1 separate n+1 opposite pairs. -/
theorem finite_walls [NormalSpace X] {n : ℕ} (h : HasFiniteCoveringDimLE X n)
    (A B : Fin (n+1) → Set X) (ca : ∀ i, IsClosed (A i)) (cb : ∀ i, IsClosed (B i))
    (dis : ∀ i, Disjoint (A i) (B i)) :
    ∃ L R : Fin (n+1) → Set X, (∀ j, IsClosed (L j) ∧ IsClosed (R j) ∧ Disjoint (L j) (R j) ∧
      A j ⊆ interior (L j) ∧ B j ⊆ interior (R j)) ∧
      ∀ x, ∃ j, x ∈ interior (L j) ∪ interior (R j) := by
  classical
  let S := Fin (n+1) → Bool
  let U (p : S) : Set X := ⋂ j, if p j = true then (B j)ᶜ else (A j)ᶜ
  have op (p : S) : IsOpen (U p) := by
    apply isOpen_iInter_of_finite
    intro j; split <;> first | exact (cb j).isOpen_compl | exact (ca j).isOpen_compl
  have cv : ⋃ p, U p = univ := by
    apply eq_univ_of_forall
    intro x
    refine mem_iUnion.mpr ⟨fun j => decide (x ∈ A j), mem_iInter.mpr (fun j => ?_)⟩
    by_cases ha : x ∈ A j
    · simpa [ha] using (Set.disjoint_left.mp (dis j) ha)
    · simp [ha]
  obtain ⟨V,vo,vc,vu,ord⟩ := hasFiniteCoveringDimLE_iff_fintype.mp h S U op cv
  obtain ⟨F,fcov,fcl,fv⟩ := exists_iUnion_eq_closed_subset vo (fun _ => Set.toFinite _) vc
  have hit (x : X) : ∃ i, x ∈ F i := mem_iUnion.mp (fcov.ge (mem_univ x))
  have card (x : X) : (support F x).card ≤ n+1 := by
    by_contra! gt
    let e := (Fintype.equivFin ↥(support F x)).symm
    have le : n+2 ≤ Fintype.card ↥(support F x) := by rw [Fintype.card_coe]; omega
    let f (i : Fin (n+2)) : S := (e (i.castLE le)).val
    apply (hasCoverOrderLE_iff_forall_notMem.mp ord) x f
      ((Subtype.val_injective.comp e.injective).comp (Fin.castLE_injective le))
    intro i
    exact fv _ (mem_support.mp (e (i.castLE le)).property)
  have sign (p : S) (j) : Disjoint (F p) (A j) ∨ Disjoint (F p) (B j) := by
    by_cases b : p j = true
    · right; exact Set.disjoint_left.mpr (fun x hx => by
        simpa [b] using (mem_iInter.mp (vu p (fv p hx)) j))
    · left; exact Set.disjoint_left.mpr (fun x hx => by
        simpa [b] using (mem_iInter.mp (vu p (fv p hx)) j))
  obtain ⟨L,R,good,all⟩ := finite_support_split F fcl hit (n+1) univ isClosed_univ
    (fun x _ => card x) A B ca cb dis sign
  exact ⟨L,R,good,fun x => mem_iUnion.mp (all (mem_univ x))⟩

private structure CS (X : Type u) [TopologicalSpace X] where
  L : ℕ → Set X
  R : ℕ → Set X
  left : ∀ i, IsClosed (L i)
  right : ∀ i, IsClosed (R i)
  disj : ∀ i, Disjoint (L i) (R i)

private theorem tuple_step [NormalSpace X] {n : ℕ} (h : HasFiniteCoveringDimLE X n)
    (s : CS X) (f : Fin (n+1) ↪ ℕ) :
    ∃ t : CS X, (∀ i, s.L i ⊆ interior (t.L i) ∧ s.R i ⊆ interior (t.R i)) ∧
      ∀ x, ∃ j, x ∈ interior (t.L (f j)) ∪ interior (t.R (f j)) := by
  classical
  obtain ⟨L,R,good,cov⟩ := finite_walls h (s.L ∘ f) (s.R ∘ f)
    (fun j => s.left (f j)) (fun j => s.right (f j)) (fun j => s.disj (f j))
  choose a b prop using fun i => InductiveDimensionComparison.exists_disjoint_closed_neighborhoods (s.left i) (s.right i) (s.disj i)
  let p (i : ℕ) : Prop := ∃ j, f j = i
  let l (i : ℕ) := if hi : p i then L hi.choose else a i
  let r (i : ℕ) := if hi : p i then R hi.choose else b i
  have g (i : ℕ) : IsClosed (l i) ∧ IsClosed (r i) ∧ Disjoint (l i) (r i) ∧
      s.L i ⊆ interior (l i) ∧ s.R i ⊆ interior (r i) := by
    by_cases hi : p i
    · simpa [l,r,hi,Function.comp_def,hi.choose_spec] using good hi.choose
    · simpa [l,r,hi] using prop i
  refine ⟨⟨l,r,fun i => (g i).1,fun i => (g i).2.1,fun i => (g i).2.2.1⟩,
    fun i => (g i).2.2.2,?_⟩
  intro x
  obtain ⟨j,hj⟩ := cov x
  have hj' : p (f j) := ⟨j,rfl⟩
  have eq : hj'.choose = j := f.injective hj'.choose_spec
  exact ⟨j,by simpa [l,r,hj',eq] using hj⟩

/-- A countable family of pairs can simultaneously be separated so no n+1
distinct resulting boundaries have a common point. Only normality is used. -/
theorem countable_walls [NormalSpace X] {n : ℕ} (h : HasFiniteCoveringDimLE X n)
    (A B : ℕ → Set X) (ca : ∀ i, IsClosed (A i)) (cb : ∀ i, IsClosed (B i))
    (d : ∀ i, Disjoint (A i) (B i)) :
    ∃ U : ℕ → Set X, (∀ i, IsOpen (U i) ∧ A i ⊆ U i ∧ Disjoint (U i) (B i)) ∧
      ∀ (φ : Fin (n+1) ↪ ℕ) (x : X), ¬ ∀ j, x ∈ frontier (U (φ j)) := by
  classical
  let F := Fin (n+1) ↪ ℕ
  let : Nonempty F := ⟨⟨Fin.val,Fin.val_injective⟩⟩
  let : Countable F := Function.Injective.countable
    (show Function.Injective (fun (f : F) => (f : Fin (n+1) → ℕ)) from
      fun f g e => Function.Embedding.ext (congrFun e))
  obtain ⟨seq,all⟩ := exists_surjective_nat F
  let s0 : CS X := ⟨A,B,ca,cb,d⟩
  let next (k : ℕ) (s : CS X) := (tuple_step h s (seq k)).choose
  let st : ℕ → CS X := Nat.rec s0 next
  have adv (k : ℕ) := (tuple_step h (st k) (seq k)).choose_spec
  let U (i : ℕ) := ⋃ k, interior ((st k).L i)
  let V (i : ℕ) := ⋃ k, interior ((st k).R i)
  have ml (i : ℕ) : Monotone (fun k => (st k).L i) := monotone_nat_of_le_succ
    (fun k => ((adv k).1 i).1.trans interior_subset)
  have mr (i : ℕ) : Monotone (fun k => (st k).R i) := monotone_nat_of_le_succ
    (fun k => ((adv k).1 i).2.trans interior_subset)
  have uv i : Disjoint (U i) (V i) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    obtain ⟨m,hm⟩ := mem_iUnion.mp hy
    exact Set.disjoint_left.mp ((st (max k m)).disj i)
      (ml i (le_max_left k m) (interior_subset hk)) (mr i (le_max_right k m) (interior_subset hm))
  have ou (i) : IsOpen (U i) := isOpen_iUnion (fun _ => isOpen_interior)
  have ov (i) : IsOpen (V i) := isOpen_iUnion (fun _ => isOpen_interior)
  refine ⟨U,fun i => ⟨ou i,fun _ hx => mem_iUnion.mpr ⟨1,((adv 0).1 i).1 hx⟩,
    Set.disjoint_left.mpr (fun _ hu hb => Set.disjoint_left.mp (uv i) hu
      (mem_iUnion.mpr ⟨1,((adv 0).1 i).2 hb⟩))⟩,?_⟩
  intro φ x bad
  obtain ⟨k,hk⟩ := all φ
  obtain ⟨j,hit⟩ := (adv k).2 x
  have bad' : x ∈ frontier (U (seq k j)) := hk ▸ bad j
  rcases hit with hl|hr
  · exact ((ou _).frontier_eq ▸ bad' : x ∈ closure (U (seq k j)) \ U (seq k j)).2
      (mem_iUnion.mpr ⟨k+1,hl⟩)
  · exact Set.disjoint_left.mp ((uv _).frontier_left (ov _)) bad' (mem_iUnion.mpr ⟨k+1,hr⟩)

/-- A basis whose n+1 distinct frontiers have no common point gives ind ≤ n.
The induction drops the chosen basis index on its own frontier. -/
theorem small_of_basis {n : ℕ} {ι : Type v} (W : ι → Set X) (ow : ∀ i, IsOpen (W i))
    (basis : ∀ (x : X) (O : Set X), IsOpen O → x ∈ O → ∃ i, x ∈ W i ∧ W i ⊆ O)
    (sep : ∀ (f : Fin (n+1) ↪ ι) (x : X), ¬ ∀ j, x ∈ frontier (W (f j))) :
    HasSmallInductiveDimLE X n := by
  classical
  induction n generalizing X ι with
  | zero =>
    intro x O oo hx
    obtain ⟨i,hi,sub⟩ := basis x O oo hx
    refine ⟨W i,ow i,hi,sub,eq_empty_of_forall_notMem (fun y hy => ?_)⟩
    let φ : Fin 1 ↪ ι := ⟨fun _ => i,fun a b _ => Subsingleton.elim a b⟩
    exact sep φ y (fun _ => hy)
  | succ n ih =>
    intro x O oo hx
    obtain ⟨i,hi,sub⟩ := basis x O oo hx
    refine ⟨W i,ow i,hi,sub,?_⟩
    let Y := frontier (W i)
    let J := {j : ι // j ≠ i}
    let V (j : J) := (Subtype.val : Y → X) ⁻¹' W j.val
    apply ih V (fun j => (ow j.val).preimage continuous_subtype_val)
    · intro y T ot ht
      obtain ⟨G,og,rfl⟩ := isOpen_induced_iff.mp ot
      obtain ⟨j,hj,jg⟩ := basis y.val G og ht
      have ji : j ≠ i := by
        rintro rfl
        exact (((ow j).frontier_eq ▸ y.property) : y.val ∈ closure (W j) \ W j).2 hj
      exact ⟨⟨j,ji⟩,hj,preimage_mono jg⟩
    · intro f y bad
      let g (j : Fin (n+1)) := (f j).val
      let φ : Fin (n+1+1) ↪ ι := ⟨Fin.cons i g,Fin.cons_injective_iff.mpr
        ⟨fun ⟨j,hj⟩ => (f j).property hj,Subtype.val_injective.comp f.injective⟩⟩
      apply sep φ y.val
      apply Fin.cases
      · simp [φ]
      · intro j
        have mem := continuous_subtype_val.frontier_preimage_subset (W (f j).val) (bad j)
        simpa [φ,g] using mem

/-- A finite covering-dimension bound gives the same small inductive bound
for any second-countable T3 space. No local compactness is needed. -/
theorem small_of_cover [T3Space X] [SecondCountableTopology X] {n : ℕ}
    (h : HasFiniteCoveringDimLE X n) : HasSmallInductiveDimLE X n := by
  classical
  obtain ⟨b,hcnt,_,hb⟩ := TopologicalSpace.exists_countable_basis X
  let J := {p : b × b // closure p.1.val ⊆ p.2.val}
  have pairs (x : X) (O : Set X) (oo : IsOpen O) (hx : x ∈ O) :
      ∃ p : J, x ∈ p.val.1.val ∧ p.val.2.val ⊆ O := by
    obtain ⟨v,bv,xv,vo⟩ := hb.exists_subset_of_mem_open hx oo
    obtain ⟨F,fn,cf,fv⟩ := exists_mem_nhds_isClosed_subset ((hb.isOpen bv).mem_nhds xv)
    obtain ⟨w,bw,xw,wf⟩ := hb.exists_subset_of_mem_open (mem_interior_iff_mem_nhds.mpr fn) isOpen_interior
    exact ⟨⟨(⟨w,bw⟩,⟨v,bv⟩),(closure_minimal (wf.trans interior_subset) cf).trans fv⟩,xw,vo⟩
  cases isEmpty_or_nonempty X with
  | inl _ =>
    cases n <;> exact fun x => isEmptyElim x
  | inr ne =>
    let : Countable b := hcnt.to_subtype
    let : Nonempty J := ⟨(pairs ne.some univ isOpen_univ trivial).choose⟩
    obtain ⟨e,onto⟩ := exists_surjective_nat J
    let A (i : ℕ) := closure (e i).val.1.val
    let B (i : ℕ) := (e i).val.2.valᶜ
    have d (i : ℕ) : Disjoint (A i) (B i) :=
      Set.disjoint_left.mpr (fun _ ha hb' => hb' ((e i).property ha))
    obtain ⟨U,good,gen⟩ := countable_walls h A B (fun _ => isClosed_closure)
      (fun i => (hb.isOpen (e i).val.2.property).isClosed_compl) d
    apply small_of_basis U (fun i => (good i).1) _ gen
    intro x O oo hx
    obtain ⟨p,xp,po⟩ := pairs x O oo hx
    obtain ⟨i,ei⟩ := onto p
    refine ⟨i,(good i).2.1 (subset_closure (ei ▸ xp)),?_⟩
    intro y hy
    apply po
    rw [← ei]
    by_contra hn
    exact Set.disjoint_left.mp (good i).2.2 hy hn

/-- The numeric inequality uses the Book's actual WithBot-ENat definitions:
the empty case gives bottom and absence of finite bounds causes no exception. -/
theorem smallInductiveDim_le_coveringDim [T3Space X] [SecondCountableTopology X] :
    smallInductiveDim X ≤ coveringDim X := by
  apply le_sInf
  rintro d (⟨rfl,he⟩|⟨n,rfl,hn⟩)
  · simp [smallInductiveDim,he]
  · by_cases he : IsEmpty X
    · simp [smallInductiveDim,he]
    · rw [smallInductiveDim,ite_eq_right he,WithBot.coe_le_coe]
      exact sInf_le ⟨n,rfl,small_of_cover hn.toFinite⟩

theorem smallInductiveDim_le_coveringDim_separable_metrizable [MetrizableSpace X] [SeparableSpace X] :
    smallInductiveDim X ≤ coveringDim X := by
  let : UniformSpace X := TopologicalSpace.pseudoMetrizableSpaceUniformity X
  have : (uniformity X).IsCountablyGenerated := pseudoMetrizableSpaceUniformity_countably_generated X
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  exact smallInductiveDim_le_coveringDim

end HigherToposTheory.CoveringDimensionComparison

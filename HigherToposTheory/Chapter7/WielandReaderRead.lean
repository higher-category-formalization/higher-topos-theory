module

public import HigherToposTheory.Chapter7.WielandReaderInput
public import HigherToposTheory.Chapter7.WielandReaderIdentical
public import HigherToposTheory.Chapter7.WielandReaderIndex
import HigherToposTheory.Chapter7.WielandToggleCuts

/-!
# Evaluating the weighted prescription on a simplex

The outer swap exchanges the two inner cuts. For a functional concentrated in
degree `n`, the surviving inner cuts of indices `s` and `t` have input degrees
`2*n - s` and `2*n - t`. Selecting those degrees gives the nested cup evaluations
in the full row.
-/

public section

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis ShuffleWeight ShuffleWeight.Sum
open SimplicialEilenbergMacLane SimplicialSteenrod
noncomputable section

variable {p q n b : ℕ} {m : SimplexCategory}

/-- Reduce the full row to ordered cuts with all three orientation bits zero. -/
theorem OnCuts.read_fullRow {B : Nested complex} (hB : OnCuts B)
    (h : p+q+b+2 = 3*n) (c : FourFace.Co n m) (β : ⦋n+b+2⦌ ⟶ m)
    (u : Reader (K.obj m))
    (hzero : ∀ k s t (a : k+(s+t) = p+q), s ≤ p → t ≤ p → p ≤ s+t →
      twice (twice u) (p+q+(n+b+2)) (fourCut k s t a 0 0 0 β) =
        orderedFlat h c β s t) :
    pairLeaf β (twice (twice u) (p+q+(n+b+2))).hom (prescribed B (p+q) p) =
      FourFace.fullRow h c β := by
  apply prescribed_fullRow B
  apply hB.row_input β _ (identical_output u _ _) (identical_output u _ _)
  intro k s t a hs ht hp
  unfold orientedFlat
  split_ifs with hz
  · rw [hz]
    exact hzero k s t a hs ht hp
  · have ho := (ClassifyingSteenrod.zmod2_eq_zero_or_one ((s+t-p : ℕ) : ZMod 2)).resolve_left hz
    rw [ho, ← identical_output u Exchange.b, four_b, show (1+1 : ZMod 2) = 0 by decide]
    exact hzero k t s _ ht hs (by omega)

/-- A supported bidegree selects one cut, even if it lies outside the summation range. -/
private theorem selectCuts {N k P Q : ℕ} (β : ⦋N⦌ ⟶ m)
    (F : ∀ i j : ℕ, i+j=N+k → (⦋i⦌ ⟶ m) → (⦋j⦌ ⟶ m) → ZMod 2)
    (a : P+Q=N+k)
    (hf : ∀ i j e l r, i ≠ P ∨ j ≠ Q → F i j e l r = 0) :
    allCuts k β F = cut a β (F P Q a) := by
  have hz (i j : ℕ) (e : i+j=N+k) (he : i ≠ P ∨ j ≠ Q) :
      cut e β (F i j e) = 0 := by
    unfold cut
    refine Finset.sum_eq_zero fun I _ => ?_
    split
    · exact hf i j e _ _ he
    · rfl
  have hb (he : N < P ∨ N < Q) : cut a β (F P Q a) = 0 := by
    unfold cut
    refine Finset.sum_eq_zero fun I _ => ?_
    split_ifs with z
    · have e := card_oddFaceSet_of_card_evenFaceSet a z.1 z.2
      have l := Finset.card_le_univ (evenFaceSet I)
      have r := Finset.card_le_univ (oddFaceSet I)
      rw [Fintype.card_fin] at l r
      omega
    · rfl
  unfold allCuts
  rw [Finset.sum_eq_single P]
  · rw [Finset.sum_eq_single Q]
    · exact dite_eq_left a
    · intro j _ hj
      split
      · exact hz _ _ _ (.inr hj)
      · rfl
    · intro hq
      rw [dite_eq_left a]
      exact hb (.inr (by rw [Finset.mem_range] at hq; omega))
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    split
    · exact hz _ _ _ (.inl hi)
    · rfl
  · intro hp
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with e
    · have : j = Q := by omega
      subst j
      exact hb (.inl (by rw [Finset.mem_range] at hp; omega))
    · rfl

/-- Only bidegrees bounded by the simplex dimension contribute to the sum. -/
private theorem vanishCuts {N k : ℕ} (β : ⦋N⦌ ⟶ m)
    (F : ∀ i j : ℕ, i+j=N+k → (⦋i⦌ ⟶ m) → (⦋j⦌ ⟶ m) → ZMod 2)
    (hf : ∀ i j e l r, i ≤ N → j ≤ N → F i j e l r = 0) :
    allCuts k β F = 0 := by
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  split
  · refine Finset.sum_eq_zero fun I _ => ?_
    split
    · exact hf _ _ _ _ _ (by omega) (by omega)
    · rfl
  · rfl

variable (u : (K.obj m).X n ⟶ Exchange.R)

/-- Read the functional on the normalized generator of a simplex. -/
private def evalLeaf : FourFace.Co n m := fun l => u (leaf l)

/-- Evaluate two copies of the functional on the unswapped inner cut. -/
private def readInner {N : ℕ} (s : ℕ) (β : ⦋N⦌ ⟶ m) : ZMod 2 :=
  twice (inDegree (X := K.obj m) u) (N+s) (innerCut s 0 β)

/-- Expand the inner tensor evaluation into products of its two leaf values. -/
private theorem readInner_eq {N : ℕ} (s : ℕ) (β : ⦋N⦌ ⟶ m) :
    readInner u s β = allCuts s β (fun i j _ l r =>
      (inDegree (X := K.obj m) u i (leaf l) : ZMod 2) * inDegree (X := K.obj m) u j (leaf r)) := by
  unfold readInner innerCut
  simp only [ite_true]
  have e := allCuts_map s β (𝟙 m)
    (fun i j h l r => joinCut (X := K.obj m) (p := i) (q := j) h (leaf l) (leaf r))
    (fun i j _ l r =>
      (inDegree (X := K.obj m) u i (leaf l) : ZMod 2) * inDegree (X := K.obj m) u j (leaf r))
    (twice (inDegree (X := K.obj m) u) (N+s)).hom.toAddMonoidHom (by
      intro i j h l r
      rw [Category.comp_id, Category.comp_id]
      exact twice_join _ _ _ _)
  rw [Category.comp_id] at e
  exact e

/-- A leaf outside degree `n` contributes zero. -/
private theorem wrongDegree {i : ℕ} (l : ⦋i⦌ ⟶ m) (hi : i ≠ n) :
    (inDegree (X := K.obj m) u i (leaf l) : ZMod 2) = 0 := by
  rw [inDegree, dite_eq_right hi]
  rfl

/-- Both leaves must have degree `n`, and the cut index cannot exceed it. -/
private theorem readInner_zero {N : ℕ} (s : ℕ) (β : ⦋N⦌ ⟶ m)
    (h : N+s ≠ n+n ∨ n < s) : readInner u s β = 0 := by
  rw [readInner_eq]
  apply vanishCuts
  intro i j e l r hi hj
  by_cases a : i = n
  · rw [wrongDegree u r (by omega), mul_zero]
  · rw [wrongDegree u l a, zero_mul]

/-- In the supported degree the inner evaluation is the cup product of index `s`. -/
private theorem readInner_cup {N : ℕ} (s : ℕ) (β : ⦋N⦌ ⟶ m) (h : n+n = N+s) :
    readInner u s β = cupKFun h (evalLeaf u) (evalLeaf u) β := by
  rw [readInner_eq, selectCuts β _ h]
  · simp only [inDegree_self]
    rfl
  · intro i j e l r a
    rcases a with a | a
    · rw [wrongDegree u l a, zero_mul]
    · rw [wrongDegree u r a, mul_zero]

/-- Select the outer bidegree and evaluate the two inner cup products in order. -/
private theorem readOrdered (h : p+q+b+2 = 3*n) (β : ⦋n+b+2⦌ ⟶ m)
    (k s t : ℕ) (a : k+(s+t) = p+q) :
    twice (twice (inDegree (X := K.obj m) u)) (p+q+(n+b+2)) (fourCut k s t a 0 0 0 β) =
      orderedFlat h (evalLeaf u) β s t := by
  let v := twice (inDegree (X := K.obj m) u)
  trans allCuts k β (fun _ _ _ l r => readInner u s l * readInner u t r)
  · unfold fourCut
    simp only [ite_true]
    have e := allCuts_map k β (𝟙 m)
      (fun i j _ l r => joinCut (X := K.obj m ⊗ K.obj m) (p := i+s) (q := j+t)
        (d := p+q+(n+b+2)) (by omega) (innerCut s 0 l) (innerCut t 0 r))
      (fun _ _ _ l r => readInner u s l * readInner u t r)
      (twice v (p+q+(n+b+2))).hom.toAddMonoidHom (by
        intro i j e l r
        rw [Category.comp_id, Category.comp_id]
        exact twice_join v _ _ _)
    rw [Category.comp_id] at e
    exact e
  unfold orderedFlat
  split_ifs with ha
  · have d : n+(n-s)+(n+(n-t)) = n+b+2+k := by omega
    have hs : n+n = n+(n-s)+s := by omega
    have ht : n+n = n+(n-t)+t := by omega
    rw [selectCuts β _ d]
    · have e : p+q-(s+t) = k := by omega
      subst k
      rw [FourFace.readFlat _ hs ht]
      simp only [readInner_cup u s _ hs, readInner_cup u t _ ht]
      rfl
    · intro i j e l r z
      rcases z with z | z
      · rw [readInner_zero u s l (by omega), zero_mul]
      · rw [readInner_zero u t r (by omega), mul_zero]
  · apply vanishCuts
    intro i j e l r _ _
    by_cases hs : n < s
    · rw [readInner_zero u s l (.inr hs), zero_mul]
    · rw [readInner_zero u t r (by omega), mul_zero]

/-- Evaluate the prescription directly on a normalized degree-n functional. -/
theorem OnCuts.fullRow {B : Nested complex} (hB : OnCuts B)
    (h : p+q+b+2 = 3*n) (β : ⦋n+b+2⦌ ⟶ m) :
    pairLeaf β (twice (twice (inDegree (X := K.obj m) u)) (p+q+(n+b+2))).hom
      (prescribed B (p+q) p) =
    FourFace.fullRow h (fun l => u (leaf l)) β :=
  hB.read_fullRow h (evalLeaf u) β _ fun k s t a _ _ _ => readOrdered u h β k s t a

end

end HigherToposTheory.WielandTower.FourOp.Specialize

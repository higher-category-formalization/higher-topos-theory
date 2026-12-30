module

public import HigherToposTheory.Foundations.SimplicialHomotopyGroups
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The homotopy addition theorem for Kan complexes

Let `X` be a Kan complex with a vertex `x`, let `m ≥ 2` and let `a₀, …, a_{m+1}` be
pointed `m`-simplices of `(X, x)`. The **homotopy addition theorem** says that the
`a_i` are the faces of an `(m+1)`-simplex of `X` if and only if
`∑ (-1)^i [a_i] = 0` in the abelian group `π_m(X, x)`
(`SimplicialHomotopyGroup.homotopyAddition`, its converse
`SimplicialHomotopyGroup.exists_of_homotopyAddition`, and the combined
`SimplicialHomotopyGroup.homotopyAddition_iff`; cf. J. P. May, *Simplicial objects in
algebraic topology*, and Goerss–Jardine, *Simplicial homotopy theory*, §I.7). The low
dimensional cases `m = 1, 2` without the converse are `homotopyAddition_two` and
`homotopyAddition_three` in `HigherToposTheory.Foundations.SimplicialHomotopyGroups`.

## Proof

All arguments are horn fillings in `X`. If `E` is a symmetric table of `m`-simplices
indexed by pairs of faces of `Δ[m+2]`, and all but one of the `(m+1)`-simplices
`j ↦ (E j (j.succAbove t))_t` are realized by `(m+1)`-simplices of `X`, then so is the
remaining one (`SimplicialHomotopyGroup.Realizes.of_table`, filling `Λ[m+2, k₀]`).

In the namespace `SimplicialHomotopyGroup.HomotopyAddition`, a `Window b bg a` is an `(m+1)`-simplex whose faces `d_b, …, d_{b+3}` are `a 0, …, a 3` and
whose other faces are those of the family `bg`. Filling horns of tables supported on five
consecutive faces (`Window.fill`) we show:

* at every index `b`, the product given by `MulStruct` at index `b` agrees with the group
  law of `π_m(X, x)` (`mk_mul_mk_of_mulStruct_at`), by descending induction on `b`
  from the last index (where it is the definition) using the comparison between two
  consecutive indices;
* the face `d_b` of an `(m+1)`-simplex can be pushed into the face `d_{b+1}`
  (`Window.push`): `(…, s₀, s₁, …)` is realized iff `(…, *, t, …)` is, where
  `[t] · [s₀] = [s₁]`.

Pushing successively the faces `d_0, …, d_{m-2}` reduces a family to one whose only
nonconstant faces are the last three, i.e. to a `MulStruct` at the last index, which
computes the product of `π_m(X, x)`. The alternating sum of classes is unchanged by each
push.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial SSet

namespace HigherToposTheory

namespace SimplicialHomotopyGroup

variable {X : SSet.{u}} {x : X _⦋0⦌}

lemma val_succAbove_eq {N : ℕ} (a : Fin (N + 1)) (b : Fin N) :
    (a.succAbove b).val = if b.val < a.val then b.val else b.val + 1 := by
  unfold Fin.succAbove
  split_ifs with h₁ h₂ h₂ <;> simp_all [Fin.lt_def]

lemma val_succAbove_cases {N : ℕ} (a : Fin (N + 1)) (b : Fin N) :
    ((a.succAbove b).val = b.val ∧ b.val < a.val) ∨
      ((a.succAbove b).val = b.val + 1 ∧ a.val ≤ b.val) := by
  rw [val_succAbove_eq]
  split_ifs <;> omega

/-- Close a goal whose hypotheses are contradictory index arithmetic. -/
local macro "idx_contra" : tactic => `(tactic| (exfalso; simp at * <;> omega))

/-- A family `f` of `N`-simplices is realized if it is the family of faces of an
`(N+1)`-simplex. -/
def Realizes {N : ℕ} (f : Fin (N + 2) → (Δ[N] ⟶ X)) : Prop :=
  ∃ σ : Δ[N + 1] ⟶ X, ∀ t, stdSimplex.δ t ≫ σ = f t

lemma Realizes.congr {N : ℕ} {f g : Fin (N + 2) → (Δ[N] ⟶ X)} (h : Realizes f)
    (e : ∀ t, f t = g t) : Realizes g := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, fun t ↦ (hσ t).trans (e t)⟩

lemma Realizes.iff {N : ℕ} {f g : Fin (N + 2) → (Δ[N] ⟶ X)} (e : ∀ t, f t = g t) :
    Realizes f ↔ Realizes g :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr (fun t ↦ (e t).symm)⟩

/-- **Horn filling for symmetric tables.** Let `E` be a symmetric table of `N`-simplices
indexed by pairs of faces of `Δ[N+2]`. If for every `j ≠ k₀` the family
`t ↦ E j (j.succAbove t)` is realized, so is the family for `k₀`. -/
lemma Realizes.of_table [KanComplex X] {N : ℕ}
    (E : Fin (N + 3) → Fin (N + 3) → (Δ[N] ⟶ X))
    (hE : ∀ j k, E j k = E k j) (k₀ : Fin (N + 3))
    (h : ∀ j, j ≠ k₀ → Realizes (fun t ↦ E j (j.succAbove t))) :
    Realizes (fun t ↦ E k₀ (k₀.succAbove t)) := by
  choose F hF using h
  have hα : horn.IsCompatible (n := N + 1) (i := k₀) (fun j hj ↦ F j hj) := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    rw [hF, hF]
    dsimp only
    rw [Fin.succAbove_pred_of_lt _ _ hjk, Fin.succAbove_castPred_of_lt _ _ hjk]
    exact hE j k
  refine ⟨stdSimplex.δ k₀ ≫ hα.liftOfKanComplex, fun t ↦ ?_⟩
  by_cases ht : t.castSucc < k₀
  · have e : stdSimplex.δ t ≫ stdSimplex.δ k₀ =
        stdSimplex.δ (k₀.pred (Fin.ne_zero_of_lt ht)) ≫ stdSimplex.δ t.castSucc := by
      conv_lhs => rw [← Fin.succ_pred k₀ (Fin.ne_zero_of_lt ht)]
      exact stdSimplex.δ_comp_δ (by rw [Fin.le_def]; rw [Fin.lt_def] at ht; simp at ht ⊢; omega)
    rw [← Category.assoc, e, Category.assoc, hα.δ_liftOfKanComplex _ (Fin.ne_of_lt ht), hF]
    dsimp only
    rw [Fin.succAbove_pred_of_lt _ _ ht, Fin.succAbove_of_castSucc_lt _ _ ht]
    exact hE _ _
  · rw [not_lt] at ht
    have hl : k₀ ≠ Fin.last _ := by
      intro e
      rw [e, Fin.le_def] at ht
      simp at ht
      omega
    have e : stdSimplex.δ t ≫ stdSimplex.δ k₀ =
        stdSimplex.δ (k₀.castPred hl) ≫ stdSimplex.δ t.succ := by
      conv_lhs => rw [← Fin.castSucc_castPred k₀ hl]
      exact (stdSimplex.δ_comp_δ (by rw [Fin.le_def] at ht ⊢; simpa using ht)).symm
    have hlt : k₀ < t.succ := by
      rw [Fin.le_def] at ht
      rw [Fin.lt_def]
      simp at ht ⊢
      omega
    rw [← Category.assoc, e, Category.assoc, hα.δ_liftOfKanComplex _ (Fin.ne_of_gt hlt), hF]
    dsimp only
    rw [Fin.succAbove_castPred_of_lt _ _ hlt, Fin.succAbove_of_le_castSucc _ _ ht]
    exact hE _ _

namespace HomotopyAddition

open PtSimplex

variable {n : ℕ}

/-- A degenerate `(n+3)`-simplex `s_i p`: its faces `d_i` and `d_{i+1}` are `p`, the others
are at the basepoint. -/
lemma realizes_degenerate (p : X.PtSimplex (n + 2) x) (i : Fin (n + 3))
    (f : Fin (n + 4) → (Δ[n + 2] ⟶ X))
    (hf : ∀ t, f t = if t.val = i.val ∨ t.val = i.val + 1 then p.map else const x) :
    Realizes f := by
  refine ⟨(RelStruct.refl p i).map, fun t ↦ ?_⟩
  rw [hf]
  rcases (show t.val < i.val ∨ t.val = i.val ∨ t.val = i.val + 1 ∨ i.val + 1 < t.val by omega)
    with h | h | h | h
  · rw [ite_eq_right (by omega), (RelStruct.refl p i).δ_map_of_lt t (by rw [Fin.lt_def]; simpa using h)]
  · rw [ite_eq_left (by omega)]
    obtain rfl : t = i.castSucc := Fin.ext (by simpa using h)
    exact (RelStruct.refl p i).δ_castSucc_map
  · rw [ite_eq_left (by omega)]
    obtain rfl : t = i.succ := Fin.ext (by simpa using h)
    exact (RelStruct.refl p i).δ_succ_map
  · rw [ite_eq_right (by omega), (RelStruct.refl p i).δ_map_of_gt t (by rw [Fin.lt_def]; simpa using h)]

/-- The constant family of pointed simplices. -/
abbrev cst : Fin (n + 4) → X.PtSimplex (n + 2) x := fun _ ↦ .const

namespace Window

/-- The faces of a window at offset `b`: `a 0, …, a 3` at `d_b, …, d_{b+3}`, and the faces of
the background family `bg` elsewhere. -/
def face (b : ℕ) (bg : Fin (n + 4) → X.PtSimplex (n + 2) x)
    (a : Fin 4 → X.PtSimplex (n + 2) x) (t : Fin (n + 4)) : Δ[n + 2] ⟶ X :=
  if h : b ≤ t.val ∧ t.val < b + 4 then (a ⟨t.val - b, by omega⟩).map else (bg t).map

variable {b : ℕ} {bg : Fin (n + 4) → X.PtSimplex (n + 2) x} {a : Fin 4 → X.PtSimplex (n + 2) x}

lemma face_of_eq (t : Fin (n + 4)) (c : Fin 4) (h : t.val = b + c.val) :
    face b bg a t = (a c).map := by
  rw [face, dite_eq_left (by omega)]
  congr 2
  ext
  simp only
  omega

lemma face_of_not_mem (t : Fin (n + 4)) (h : ¬ (b ≤ t.val ∧ t.val < b + 4)) :
    face b bg a t = (bg t).map := by
  rw [face, dite_eq_right h]

end Window

/-- A window at offset `b`: an `(n+3)`-simplex whose faces `d_b, …, d_{b+3}` are
`a 0, …, a 3` and whose other faces are those of the background family `bg`. -/
def Window (b : ℕ) (bg : Fin (n + 4) → X.PtSimplex (n + 2) x)
    (a : Fin 4 → X.PtSimplex (n + 2) x) : Prop :=
  Realizes (Window.face b bg a)

namespace Window

/-- The symmetric `5 × 5` table of faces of a candidate `(n+4)`-simplex, read from
its upper triangle. -/
def sym (T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x) (k l : Fin 5) : X.PtSimplex (n + 2) x :=
  if k ≤ l then T k l else T l k

lemma sym_comm (T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x) (k l : Fin 5) :
    sym T k l = sym T l k := by
  unfold sym
  split_ifs with h₁ h₂ h₂
  · rw [le_antisymm h₁ h₂]
  · rfl
  · rfl
  · exact absurd (le_of_lt (not_le.1 h₁)) h₂

/-- The faces of the `k`-th face of a candidate `(n+4)`-simplex with table `T`. -/
def row (T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x) (k : Fin 5) :
    Fin 4 → X.PtSimplex (n + 2) x :=
  fun t ↦ sym T k (k.succAbove t)

/-- The background of the face `k` in `fill`: the two faces `A` and `A + 1` carry `bg`, the
others the constant family. -/
def bgOf (A : Fin 4) (bg : Fin (n + 4) → X.PtSimplex (n + 2) x) (k : Fin 5) :
    Fin (n + 4) → X.PtSimplex (n + 2) x :=
  if k.val = A.val ∨ k.val = A.val + 1 then bg else cst

/-- The index of a face of `Δ[n+4]` outside the window `[b, b + 4]`, as a face of the
faces `b + A` and `b + A + 1`. -/
def outIdx (hb : b ≤ n) (j : Fin (n + 5)) : Fin (n + 4) :=
  ⟨if j.val < b then j.val else j.val - 1, by split_ifs <;> omega⟩

/-- The full table of faces of faces of the `(n+4)`-simplex used in `fill`. -/
def table (hb : b ≤ n) (T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x) (A : Fin 4)
    (bg : Fin (n + 4) → X.PtSimplex (n + 2) x) (j k : Fin (n + 5)) : Δ[n + 2] ⟶ X :=
  if hj : b ≤ j.val ∧ j.val < b + 5 then
    if hk : b ≤ k.val ∧ k.val < b + 5 then
      (sym T ⟨j.val - b, by omega⟩ ⟨k.val - b, by omega⟩).map
    else if j.val = b + A.val ∨ j.val = b + A.val + 1 then (bg (outIdx hb k)).map else const x
  else
    if hk : b ≤ k.val ∧ k.val < b + 5 then
      (if k.val = b + A.val ∨ k.val = b + A.val + 1 then (bg (outIdx hb j)).map else const x)
    else const x

lemma table_symm (hb : b ≤ n) (T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x) (A : Fin 4)
    (bg : Fin (n + 4) → X.PtSimplex (n + 2) x) (j k : Fin (n + 5)) :
    table hb T A bg j k = table hb T A bg k j := by
  unfold table
  split_ifs <;> first | rfl | rw [sym_comm]

lemma table_row_in (hb : b ≤ n) (T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x) (A : Fin 4)
    (bg : Fin (n + 4) → X.PtSimplex (n + 2) x) (k : Fin 5) (t : Fin (n + 4)) :
    table hb T A bg ⟨b + k.val, by omega⟩ ((⟨b + k.val, by omega⟩ : Fin (n + 5)).succAbove t) =
      face b (bgOf A bg k) (row T k) t := by
  have hs := val_succAbove_eq (⟨b + k.val, by omega⟩ : Fin (n + 5)) t
  by_cases ht : b ≤ t.val ∧ t.val < b + 4
  · rw [face_of_eq t ⟨t.val - b, by omega⟩ (by simp; omega)]
    unfold table
    split_ifs at hs ⊢ with h₁ h₂ <;> try idx_contra
    all_goals
      simp only [row]
      congr 2
      · ext
        simp
      · ext
        simp only at *
        rw [hs, val_succAbove_eq k]
        simp only
        split_ifs <;> omega
  · rw [face_of_not_mem t ht]
    unfold table bgOf
    split_ifs at hs ⊢ with h₁ h₂ h₃ h₄ <;> try idx_contra
    all_goals first
      | rfl
      | (congr 2; ext; simp only [outIdx] at *; split_ifs <;> omega)

lemma table_realizes_out (hb : b ≤ n) (T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x) (A : Fin 4)
    (bg : Fin (n + 4) → X.PtSimplex (n + 2) x) (j : Fin (n + 5))
    (hj : ¬ (b ≤ j.val ∧ j.val < b + 5)) :
    Realizes (fun t ↦ table hb T A bg j (j.succAbove t)) := by
  by_cases hjb : j.val < b
  · refine realizes_degenerate (bg (outIdx hb j)) ⟨b + A.val - 1, by omega⟩ _ (fun t ↦ ?_)
    rcases val_succAbove_cases j t with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
    · unfold table
      split_ifs <;> first | rfl | idx_contra
  · refine realizes_degenerate (bg (outIdx hb j)) ⟨b + A.val, by omega⟩ _ (fun t ↦ ?_)
    rcases val_succAbove_cases j t with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
    · unfold table
      split_ifs <;> first | rfl | idx_contra

/-- **Filling a window.** Let `T` be a symmetric table of faces of faces of a candidate
`(n+4)`-simplex whose faces `d_b, …, d_{b+4}` are windows at offset `b` with table rows
`row T k`; the faces `b + A` and `b + A + 1` carry the background `bg`, the other ones the
constant background. If all these windows but the `k₀`-th exist, so does the `k₀`-th. -/
theorem fill [KanComplex X] (hb : b ≤ n) (T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x)
    (A : Fin 4) (bg : Fin (n + 4) → X.PtSimplex (n + 2) x) (k₀ : Fin 5)
    (W : ∀ k, k ≠ k₀ → Window b (bgOf A bg k) (row T k)) :
    Window b (bgOf A bg k₀) (row T k₀) := by
  have key := Realizes.of_table (table hb T A bg) (table_symm hb T A bg)
    ⟨b + k₀.val, by omega⟩ (fun j hj ↦ ?_)
  · exact key.congr (table_row_in hb T A bg k₀)
  · by_cases h : b ≤ j.val ∧ j.val < b + 5
    · obtain ⟨j, hj'⟩ := j
      simp only at h
      obtain ⟨k, rfl⟩ : ∃ k : Fin 5, j = b + k.val := ⟨⟨j - b, by omega⟩, by simp; omega⟩
      exact Realizes.congr (W k (by rintro rfl; exact hj rfl))
        (fun t ↦ (table_row_in hb T A bg k t).symm)
    · exact table_realizes_out hb T A bg j h

/-- Transport a window along equalities of the background and of the faces. -/
lemma congr {bg bg' : Fin (n + 4) → X.PtSimplex (n + 2) x} {a a' : Fin 4 → X.PtSimplex (n + 2) x}
    (w : Window b bg a) (h : bg = bg') (h' : a = a') : Window b bg' a' := by
  subst h h'
  exact w

lemma bgOf_cst (A : Fin 4) (k : Fin 5) : bgOf A (cst (X := X) (x := x) (n := n)) k = cst := by
  unfold bgOf
  split_ifs <;> rfl

/-- `fill` for windows with constant background. -/
theorem fill_cst [KanComplex X] (hb : b ≤ n) (T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x)
    (k₀ : Fin 5) (W : ∀ k, k ≠ k₀ → Window b cst (row T k)) :
    Window b cst (row T k₀) :=
  (fill hb T 0 cst k₀ (fun k hk ↦ (W k hk).congr (bgOf_cst 0 k).symm rfl)).congr
    (bgOf_cst 0 k₀) rfl

end Window

/-- A family of faces is realized exactly when it is a `MulStruct` at index `i`. -/
lemma realizes_iff_mulStruct (f g fg : X.PtSimplex (n + 2) x) (i : Fin (n + 2))
    (F : Fin (n + 4) → (Δ[n + 2] ⟶ X))
    (hF : ∀ t, F t = if t.val = i.val then g.map else if t.val = i.val + 1 then fg.map else
      if t.val = i.val + 2 then f.map else const x) :
    Realizes F ↔ Nonempty (MulStruct f g fg i) := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨{
      map := σ
      δ_castSucc_castSucc_map := by rw [hσ, hF]; simp
      δ_succ_castSucc_map := by rw [hσ, hF]; simp
      δ_succ_succ_map := by rw [hσ, hF]; simp; omega
      δ_map_of_lt j hj := by
        rw [Fin.lt_def] at hj
        simp only [Fin.val_castSucc] at hj
        rw [hσ, hF, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      δ_map_of_gt j hj := by
        rw [Fin.lt_def] at hj
        simp only [Fin.val_succ] at hj
        rw [hσ, hF, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] }⟩
  · rintro ⟨h⟩
    refine ⟨h.map, fun t ↦ ?_⟩
    rw [hF]
    rcases (show t.val < i.val ∨ t.val = i.val ∨ t.val = i.val + 1 ∨ t.val = i.val + 2 ∨
      i.val + 2 < t.val by omega) with e | e | e | e | e
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact h.δ_map_of_lt t (by rw [Fin.lt_def]; simpa using e)
    · rw [ite_eq_left e]
      obtain rfl : t = i.castSucc.castSucc := Fin.ext (by simpa using e)
      exact h.δ_castSucc_castSucc_map
    · rw [ite_eq_right (by omega), ite_eq_left e]
      obtain rfl : t = i.castSucc.succ := Fin.ext (by simpa using e)
      exact h.δ_succ_castSucc_map
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left e]
      obtain rfl : t = i.succ.succ := Fin.ext (by simpa using e)
      exact h.δ_succ_succ_map
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact h.δ_map_of_gt t (by rw [Fin.lt_def]; simpa using e)

namespace Window

variable {b : ℕ}

lemma iff_mulStruct₀ (hb : b ≤ n) (f g fg : X.PtSimplex (n + 2) x) :
    Window b cst ![g, fg, f, .const] ↔ Nonempty (MulStruct f g fg ⟨b, by omega⟩) := by
  refine realizes_iff_mulStruct f g fg _ _ (fun t ↦ ?_)
  rcases (show t.val < b ∨ t.val = b ∨ t.val = b + 1 ∨ t.val = b + 2 ∨ t.val = b + 3 ∨
    b + 4 ≤ t.val by omega) with e | e | e | e | e | e
  · rw [face_of_not_mem t (by omega)]
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  · rw [face_of_eq t 0 (by simpa using e)]
    simp [e]
  · rw [face_of_eq t 1 (by simpa using e)]
    simp [e]
  · rw [face_of_eq t 2 (by simpa using e)]
    simp [e]
  · rw [face_of_eq t 3 (by simpa using e)]
    simp [e]
  · rw [face_of_not_mem t (by omega)]
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl

lemma iff_mulStruct₁ (hb : b ≤ n) (f g fg : X.PtSimplex (n + 2) x) :
    Window b cst ![.const, g, fg, f] ↔ Nonempty (MulStruct f g fg ⟨b + 1, by omega⟩) := by
  refine realizes_iff_mulStruct f g fg _ _ (fun t ↦ ?_)
  rcases (show t.val < b ∨ t.val = b ∨ t.val = b + 1 ∨ t.val = b + 2 ∨ t.val = b + 3 ∨
    b + 4 ≤ t.val by omega) with e | e | e | e | e | e
  · rw [face_of_not_mem t (by omega)]
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  · rw [face_of_eq t 0 (by simpa using e)]
    simp only [e]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  · rw [face_of_eq t 1 (by simpa using e)]
    simp [e]
  · rw [face_of_eq t 2 (by simpa using e)]
    simp [e]
  · rw [face_of_eq t 3 (by simpa using e)]
    simp [e]
  · rw [face_of_not_mem t (by omega)]
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl

/-- The degenerate window `(a, a, *, *)`. -/
lemma s₀ (hb : b ≤ n) (a : X.PtSimplex (n + 2) x) : Window b cst ![a, a, .const, .const] :=
  (iff_mulStruct₀ hb _ _ _).2 ⟨MulStruct.oneMul a _⟩

/-- The degenerate window `(*, a, a, *)`. -/
lemma s₁ (hb : b ≤ n) (a : X.PtSimplex (n + 2) x) : Window b cst ![.const, a, a, .const] :=
  (iff_mulStruct₀ hb _ _ _).2 ⟨MulStruct.mulOne a _⟩

/-- The degenerate window `(*, *, a, a)`. -/
lemma s₂ (hb : b ≤ n) (a : X.PtSimplex (n + 2) x) : Window b cst ![.const, .const, a, a] :=
  (iff_mulStruct₁ hb _ _ _).2 ⟨MulStruct.mulOne a _⟩

/-- The faces of a window agree with those of a family `F` that is `a` on the window and
`bg` outside of it. -/
lemma face_eq_of (hb : b ≤ n) (bg : Fin (n + 4) → X.PtSimplex (n + 2) x)
    (a : Fin 4 → X.PtSimplex (n + 2) x) (F : Fin (n + 4) → X.PtSimplex (n + 2) x)
    (hin : ∀ c : Fin 4, F ⟨b + c.val, by omega⟩ = a c)
    (hout : ∀ s : Fin (n + 4), ¬ (b ≤ s.val ∧ s.val < b + 4) → F s = bg s) (s : Fin (n + 4)) :
    face b bg a s = (F s).map := by
  by_cases h : b ≤ s.val ∧ s.val < b + 4
  · rw [face_of_eq s ⟨s.val - b, by omega⟩ (by simp; omega), ← hin]
    congr 2
    ext
    simp only
    omega
  · rw [face_of_not_mem s h, hout s h]

end Window

/-- Copy a window, checking that the face table is the expected one. -/
local macro "wcopy " w:term : tactic =>
  `(tactic| exact ($w).congr (by simp [Window.bgOf]) (by funext t; fin_cases t <;> rfl))

section Comparison

variable [KanComplex X] {b : ℕ}

/-- A window `(a, a, j, j)` exists for all `a` and `j`. -/
lemma window_aajj (hb : b ≤ n) (a j : X.PtSimplex (n + 2) x) : Window b cst ![a, a, j, j] := by
  let T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x :=
    ![![.const, a, a, .const, .const], ![.const, .const, a, .const, .const],
      ![.const, .const, .const, j, j], ![.const, .const, .const, .const, j],
      ![.const, .const, .const, .const, .const]]
  refine (Window.fill_cst hb T 2 (fun k hk ↦ ?_)).congr rfl (by funext t; fin_cases t <;> rfl)
  fin_cases k
  · wcopy Window.s₀ hb a
  · wcopy Window.s₀ hb a
  · exact absurd rfl hk
  · wcopy Window.s₂ hb j
  · wcopy Window.s₂ hb j

/-- A window `(c, *, *, c)` exists for all `c`. -/
lemma window_c11c (hb : b ≤ n) (c : X.PtSimplex (n + 2) x) :
    Window b cst ![c, .const, .const, c] := by
  let T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x :=
    ![![.const, .const, c, c, .const], ![.const, .const, .const, c, c],
      ![.const, .const, .const, .const, c], ![.const, .const, .const, .const, .const],
      ![.const, .const, .const, .const, .const]]
  refine (Window.fill_cst hb T 2 (fun k hk ↦ ?_)).congr rfl (by funext t; fin_cases t <;> rfl)
  fin_cases k
  · wcopy Window.s₁ hb c
  · wcopy Window.s₂ hb c
  · exact absurd rfl hk
  · wcopy Window.s₀ hb c
  · wcopy Window.s₁ hb c

/-- If `c` and `c'` are the products of `j` and `d` at the consecutive indices `b` and `b + 1`,
then `c` and `c'` are homotopic at the index `b + 1`. -/
lemma nonempty_mulStruct_const_of_consecutive (hb : b ≤ n) {j d c c' : X.PtSimplex (n + 2) x}
    (h₀ : MulStruct j d c ⟨b, by omega⟩) (h₁ : MulStruct j d c' ⟨b + 1, by omega⟩) :
    Nonempty (MulStruct .const c c' ⟨b + 1, by omega⟩) := by
  let T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x :=
    ![![.const, .const, d, c', j], ![.const, .const, c, c', .const],
      ![.const, .const, .const, j, .const], ![.const, .const, .const, .const, j],
      ![.const, .const, .const, .const, .const]]
  refine (Window.iff_mulStruct₁ hb _ _ _).1
    ((Window.fill_cst hb T 1 (fun k hk ↦ ?_)).congr rfl (by funext t; fin_cases t <;> rfl))
  fin_cases k
  · wcopy (Window.iff_mulStruct₁ hb _ _ _).2 ⟨h₁⟩
  · exact absurd rfl hk
  · wcopy (Window.iff_mulStruct₀ hb _ _ _).2 ⟨h₀⟩
  · wcopy window_aajj hb c' j
  · wcopy window_c11c hb j

/-- **Products at every index.** For a Kan complex, a `MulStruct f g fg i` at any index `i`
computes the product: `[f] · [g] = [fg]` in `π_{n+2}(X, x)`. -/
theorem mk_mul_mk_of_mulStruct_at {f g fg : X.PtSimplex (n + 2) x} {i : Fin (n + 2)}
    (h : MulStruct f g fg i) : mk f * mk g = mk fg := by
  suffices H : ∀ k, ∀ i : Fin (n + 2), i.val + k = n + 1 → ∀ f g fg : X.PtSimplex (n + 2) x,
      MulStruct f g fg i → mk f * mk g = mk fg from
    H (n + 1 - i.val) i (by omega) f g fg h
  intro k
  induction k with
  | zero =>
    intro i hi f g fg h
    obtain rfl : i = Fin.last (n + 1) := Fin.ext (by simp; omega)
    exact mk_mul_mk_of_mulStruct h
  | succ k ih =>
    intro i hi j d c h
    obtain ⟨i, hi'⟩ := i
    simp only at hi
    obtain ⟨c', ⟨h'⟩⟩ := MulStruct.nonempty j d (⟨i + 1, by omega⟩ : Fin (n + 2))
    have e₁ := ih _ (by simp only; omega) _ _ _ h'
    obtain ⟨e⟩ := nonempty_mulStruct_const_of_consecutive (b := i) (by omega) h h'
    have e₂ := ih _ (by simp only; omega) _ _ _ e
    rw [← one_def, one_mul] at e₂
    rw [e₁, e₂]

end Comparison

section Push

variable [KanComplex X] {b : ℕ}

/-- Horn filling: for any `g` and `fg` there is an `f` with `MulStruct f g fg i`. -/
lemma exists_mulStruct_left {m : ℕ} (g fg : X.PtSimplex (m + 1) x) (i : Fin (m + 1)) :
    ∃ f : X.PtSimplex (m + 1) x, Nonempty (MulStruct f g fg i) := by
  let α (j : Fin (m + 3)) (_ : j ≠ i.succ.succ) : Δ[m + 1] ⟶ X :=
    if j = i.castSucc.castSucc then g.map else if j = i.castSucc.succ then fg.map else const x
  have δ_α (j) (hj) (k : Fin (m + 2)) : stdSimplex.δ k ≫ α j hj = const x := by
    dsimp [α]; split_ifs <;> simp
  have hα : horn.IsCompatible α := fun _ _ _ _ _ ↦ by simp [δ_α]
  refine ⟨.mk (stdSimplex.δ i.succ.succ ≫ hα.liftOfKanComplex) ?_,
    ⟨{map := hα.liftOfKanComplex
      δ_succ_castSucc_map := ?_
      δ_castSucc_castSucc_map := ?_
      δ_map_of_lt _ _ := ?_
      δ_map_of_gt _ _ := ?_ }⟩⟩
  · ext j : 1
    simp only [boundary.ι_ι_assoc, Subcomplex.ofSimplex_ι, comp_const]
    by_cases! hj : j ≤ i.succ
    · rw [stdSimplex.δ_comp_δ_assoc (by grind),
        hα.δ_liftOfKanComplex .., δ_α _ (by grind)]
    · obtain ⟨i, rfl⟩ := i.eq_castSucc_of_ne_last (by grind)
      rw [← dsimp% stdSimplex.δ_comp_δ_assoc (i := i.succ.succ) (j := j) (by grind),
          hα.δ_liftOfKanComplex .., δ_α _ (by grind)]
  all_goals grind [RelativeMorphism.const_map, horn.IsCompatible.δ_liftOfKanComplex]

/-- **Pushing a face.** If `[t] · [s₀] = [s₁]` (witnessed at the index `b`), then the faces
`(s₀, s₁)` at `d_b, d_{b+1}` of a window can be replaced by `(*, t)`. -/
lemma Window.push (hb : b ≤ n) (bg : Fin (n + 4) → X.PtSimplex (n + 2) x)
    {s₀ s₁ s₂ s₃ t : X.PtSimplex (n + 2) x} (h : MulStruct t s₀ s₁ ⟨b, by omega⟩) :
    Window b bg ![s₀, s₁, s₂, s₃] ↔ Window b bg ![.const, t, s₂, s₃] := by
  let T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x :=
    ![![.const, s₀, s₀, .const, .const], ![.const, .const, s₁, t, .const],
      ![.const, .const, .const, s₂, s₃], ![.const, .const, .const, .const, s₃],
      ![.const, .const, .const, .const, .const]]
  have W : ∀ k : Fin 5, k ≠ 2 → k ≠ 3 → Window b (Window.bgOf 2 bg k) (Window.row T k) := by
    intro k h₂ h₃
    fin_cases k
    · wcopy Window.s₀ hb s₀
    · wcopy (Window.iff_mulStruct₀ hb _ _ _).2 ⟨h⟩
    · exact absurd rfl h₂
    · exact absurd rfl h₃
    · wcopy Window.s₂ hb s₃
  constructor
  · intro w
    refine (Window.fill hb T 2 bg 3 (fun k hk ↦ ?_)).congr (by simp [Window.bgOf])
      (by funext t; fin_cases t <;> rfl)
    by_cases h₂ : k = 2
    · subst h₂
      wcopy w
    · exact W k h₂ hk
  · intro w
    refine (Window.fill hb T 2 bg 2 (fun k hk ↦ ?_)).congr (by simp [Window.bgOf])
      (by funext t; fin_cases t <;> rfl)
    by_cases h₃ : k = 3
    · subst h₃
      wcopy w
    · exact W k hk h₃

end Push

section Main

variable [KanComplex X]

/-- The alternating product `∏ᵢ [a i] ^ (-1)^i` of the classes of a family of pointed
`(n+2)`-simplices, in the abelian group `π_{n+2}(X, x)`. -/
noncomputable def altProd (a : Fin (n + 4) → X.PtSimplex (n + 2) x) :
    SimplicialHomotopyGroup X (n + 2) x :=
  ∏ i, mk (a i) ^ ((-1 : ℤ) ^ i.val)

lemma prod_eq_prod_of_two {M : Type*} [CommMonoid M] {N : ℕ} (f g : Fin N → M) (p q : Fin N)
    (hpq : p ≠ q) (h : ∀ i, i ≠ p → i ≠ q → f i = g i) (h' : f p * f q = g p * g q) :
    ∏ i, f i = ∏ i, g i := by
  have hq : q ∈ Finset.univ.erase p := Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ p), ← Finset.mul_prod_erase _ f hq,
    ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ p), ← Finset.mul_prod_erase _ g hq,
    ← mul_assoc, ← mul_assoc, h']
  congr 1
  refine Finset.prod_congr rfl (fun i hi ↦ ?_)
  simp only [Finset.mem_erase] at hi
  exact h i hi.2.1 hi.1

/-- The base case: only the last three faces are nonconstant. -/
lemma realizes_iff_of_last (a : Fin (n + 4) → X.PtSimplex (n + 2) x)
    (ha : ∀ i : Fin (n + 4), i.val < n + 1 → a i = .const) :
    Realizes (fun t ↦ (a t).map) ↔ altProd a = 1 := by
  rw [realizes_iff_mulStruct (a (Fin.last (n + 3))) (a (Fin.last (n + 1)).castSucc.castSucc)
    (a (Fin.last (n + 2)).castSucc) (Fin.last (n + 1)) _ (fun t ↦ ?_), ← mk_mul_mk_eq_iff]
  · unfold altProd
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
      Finset.prod_eq_one (fun i _ ↦ by rw [ha _ (by simp; omega), ← one_def, one_zpow]), one_mul]
    simp only [Fin.val_last, Fin.val_castSucc]
    set G₁ := mk (a (Fin.last (n + 1)).castSucc.castSucc)
    set G₂ := mk (a (Fin.last (n + 2)).castSucc)
    set G₃ := mk (a (Fin.last (n + 3)))
    have e₂ : (-1 : ℤ) ^ (n + 2) = (-1) ^ (n + 1) * (-1) := pow_succ _ _
    have e₃ : (-1 : ℤ) ^ (n + 3) = (-1) ^ (n + 1) * (-1) * (-1) := by rw [← pow_succ, ← pow_succ]
    rw [e₂, e₃]
    rcases neg_one_pow_eq_or ℤ (n + 1) with hs | hs <;> rw [hs] <;> norm_num
    · rw [mul_right_comm, mul_inv_eq_one, mul_comm]
    · rw [show G₁⁻¹ * G₂ * G₃⁻¹ = G₂ * (G₃ * G₁)⁻¹ by rw [mul_inv_rev]; ac_rfl, mul_inv_eq_one,
        eq_comm]
  · rcases (show t.val < n + 1 ∨ t.val = n + 1 ∨ t.val = n + 2 ∨ t.val = n + 3 by omega)
      with e | e | e | e
    · rw [ha t e]
      simp only [Fin.val_last]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl
    · obtain rfl : t = (Fin.last (n + 1)).castSucc.castSucc := Fin.ext (by simpa using e)
      simp
    · obtain rfl : t = (Fin.last (n + 2)).castSucc := Fin.ext (by simpa using e)
      simp
    · obtain rfl : t = Fin.last (n + 3) := Fin.ext (by simpa using e)
      simp

/-- The inductive step: push the face `d_b` into `d_{b+1}`. -/
lemma realizes_iff_step (b : ℕ) (hb : b ≤ n)
    (ih : ∀ a : Fin (n + 4) → X.PtSimplex (n + 2) x,
      (∀ i : Fin (n + 4), i.val < b + 1 → a i = .const) →
        (Realizes (fun t ↦ (a t).map) ↔ altProd a = 1))
    (a : Fin (n + 4) → X.PtSimplex (n + 2) x) (ha : ∀ i : Fin (n + 4), i.val < b → a i = .const) :
    Realizes (fun t ↦ (a t).map) ↔ altProd a = 1 := by
  let p : Fin (n + 4) := ⟨b, by omega⟩
  let q : Fin (n + 4) := ⟨b + 1, by omega⟩
  obtain ⟨t, ⟨h⟩⟩ := exists_mulStruct_left (a p) (a q) (⟨b, by omega⟩ : Fin (n + 2))
  let a' : Fin (n + 4) → X.PtSimplex (n + 2) x :=
    fun i ↦ if i.val = b then .const else if i.val = b + 1 then t else a i
  have h₁ : Realizes (fun t ↦ (a t).map) ↔
      Window b a ![a p, a q, a ⟨b + 2, by omega⟩, a ⟨b + 3, by omega⟩] :=
    Realizes.iff (fun s ↦ (Window.face_eq_of hb a _ a
      (fun c ↦ by fin_cases c <;> rfl) (fun _ _ ↦ rfl) s).symm)
  have h₂ : Realizes (fun t ↦ (a' t).map) ↔
      Window b a ![.const, t, a ⟨b + 2, by omega⟩, a ⟨b + 3, by omega⟩] :=
    Realizes.iff (fun s ↦ (Window.face_eq_of hb a _ a'
      (fun c ↦ by fin_cases c <;> simp [a'])
      (fun s hs ↦ by simp only [a']; rw [ite_eq_right (by omega), ite_eq_right (by omega)]) s).symm)
  have hprod : altProd a' = altProd a := by
    unfold altProd
    refine prod_eq_prod_of_two (fun i ↦ mk (a' i) ^ ((-1 : ℤ) ^ i.val))
      (fun i ↦ mk (a i) ^ ((-1 : ℤ) ^ i.val)) p q (by simp [p, q, Fin.ext_iff])
      (fun i hp hq ↦ ?_) ?_
    · simp only [a']
      rw [ite_eq_right (fun e ↦ hp (Fin.ext e)), ite_eq_right (fun e ↦ hq (Fin.ext e))]
    · have e : mk t * mk (a p) = mk (a q) := mk_mul_mk_of_mulStruct_at h
      simp only [a']
      rw [ite_eq_left (by rfl), ite_eq_right (by simp [q]), ite_eq_left (by rfl), ← e, ← one_def,
        one_zpow, one_mul]
      simp only [p, q]
      rw [pow_succ, mul_neg_one, zpow_neg, zpow_neg, mul_zpow, mul_inv_rev, mul_inv_cancel_left]
  rw [h₁, Window.push hb a h, ← h₂, ih a' (fun i hi ↦ ?_), hprod]
  simp only [a']
  split_ifs with h₁ h₂
  · rfl
  · omega
  · exact ha i (by omega)

/-- **The homotopy addition theorem and its converse**, for `m = n + 2 ≥ 2`: pointed
`m`-simplices `a 0, …, a (m+1)` of a Kan complex are the faces of an `(m+1)`-simplex if and
only if `∏ᵢ [a i] ^ (-1)^i = 1` in `π_m(X, x)`. -/
theorem realizes_iff (a : Fin (n + 4) → X.PtSimplex (n + 2) x) :
    Realizes (fun t ↦ (a t).map) ↔ altProd a = 1 := by
  have key : ∀ k, k ≤ n + 1 → ∀ a : Fin (n + 4) → X.PtSimplex (n + 2) x,
      (∀ i : Fin (n + 4), i.val < n + 1 - k → a i = .const) →
        (Realizes (fun t ↦ (a t).map) ↔ altProd a = 1) := by
    intro k
    induction k with
    | zero => exact fun _ a ha ↦ realizes_iff_of_last a (fun i hi ↦ ha i (by omega))
    | succ k ih =>
      exact fun hk a ha ↦ realizes_iff_step (n - k) (by omega)
        (fun a' ha' ↦ ih (by omega) a' (fun i hi ↦ ha' i (by omega))) a
        (fun i hi ↦ ha i (by omega))
  exact key (n + 1) le_rfl a (fun i hi ↦ by omega)

end Main

end HomotopyAddition

open HomotopyAddition in
/-- **Homotopy addition theorem.** Let `X` be a Kan complex, `m = n + 2 ≥ 2`, and let `σ` be
an `(m+1)`-simplex of `X` all of whose faces `d_i σ = a i` are pointed `m`-simplices. Then
`∑ᵢ (-1)^i [a i] = 0` in the abelian group `π_m(X, x)` (written multiplicatively). -/
theorem homotopyAddition [KanComplex X] {n : ℕ} (σ : Δ[n + 3] ⟶ X)
    (a : Fin (n + 4) → X.PtSimplex (n + 2) x) (h : ∀ i, stdSimplex.δ i ≫ σ = (a i).map) :
    ∏ i, mk (a i) ^ ((-1 : ℤ) ^ (i : ℕ)) = 1 :=
  (realizes_iff a).1 ⟨σ, h⟩

open HomotopyAddition in
/-- **Converse of the homotopy addition theorem.** Let `X` be a Kan complex, `m = n + 2 ≥ 2`,
and let `a 0, …, a (m+1)` be pointed `m`-simplices with `∑ᵢ (-1)^i [a i] = 0` in `π_m(X, x)`.
Then there is an `(m+1)`-simplex `σ` with `d_i σ = a i` for all `i`; that is, the sphere
`∂Δ[m+1] → X` with faces `a i` extends to `Δ[m+1]`. -/
theorem exists_of_homotopyAddition [KanComplex X] {n : ℕ}
    (a : Fin (n + 4) → X.PtSimplex (n + 2) x)
    (h : ∏ i, mk (a i) ^ ((-1 : ℤ) ^ (i : ℕ)) = 1) :
    ∃ σ : Δ[n + 3] ⟶ X, ∀ i, stdSimplex.δ i ≫ σ = (a i).map :=
  (realizes_iff a).2 h

/-- The homotopy addition theorem and its converse, as one equivalence. -/
theorem homotopyAddition_iff [KanComplex X] {n : ℕ} (a : Fin (n + 4) → X.PtSimplex (n + 2) x) :
    (∃ σ : Δ[n + 3] ⟶ X, ∀ i, stdSimplex.δ i ≫ σ = (a i).map) ↔
      ∏ i, mk (a i) ^ ((-1 : ℤ) ^ (i : ℕ)) = 1 :=
  HomotopyAddition.realizes_iff a

end SimplicialHomotopyGroup

end HigherToposTheory

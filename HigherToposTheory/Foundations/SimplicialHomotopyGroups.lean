module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct
public import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Simplicial homotopy groups of Kan complexes

For a simplicial set `X`, `n : ℕ` and a vertex `x`, an element of `X.PtSimplex n x`
is an `n`-simplex `Δ[n] ⟶ X` sending the boundary `∂Δ[n]` to `x`. Two such simplices
`p` and `q` are combinatorially homotopic relative to the boundary if they are the
last two faces `d_n`, `d_{n+1}` of an `(n+1)`-simplex all of whose other faces are
at `x` (`SSet.PtSimplex.RelStruct p q (Fin.last n)`). The simplicial homotopy set
`SimplicialHomotopyGroup X n x` is the quotient by this relation
(J. P. May, *Simplicial objects in algebraic topology*, Definition 3.1 and §4;
Goerss–Jardine, *Simplicial homotopy theory*, §I.7; Kerodon, Tag 00W1).

For a Kan complex and `n ≥ 1` this relation is already an equivalence relation, and the
product is defined by filling the horn `Λ[n + 2, n + 1]` whose faces `d_n` and `d_{n+2}` are
the two factors (`SSet.PtSimplex.MulStruct` at the last index); the result is a group
(`SimplicialHomotopyGroup.instGroup`). A pointed map of simplicial sets induces a group
homomorphism (`SimplicialHomotopyGroup.mapMonoidHom`), functorially.

The combinatorial horn-filling lemmas (`MulStruct.assoc`, `MulStruct.nonempty`,
`MulStruct.exists_left_inverse`, ...) are those of Mathlib's
`Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct`, which is reused unchanged.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial SSet

namespace HigherToposTheory

/-- The simplicial homotopy set `π_n(X, x)`: pointed `n`-simplices `(Δ[n], ∂Δ[n]) → (X, x)`
modulo the combinatorial homotopy relation relative to the boundary, given by an
`(n+1)`-simplex whose last two faces are the two simplices and whose other faces are at `x`. -/
def SimplicialHomotopyGroup (X : SSet.{u}) (n : ℕ) (x : X _⦋0⦌) : Type u :=
  Quot (fun p q : X.PtSimplex n x ↦ Nonempty (p.RelStruct q (Fin.last n)))

namespace SimplicialHomotopyGroup

variable {X : SSet.{u}} {n : ℕ} {x : X _⦋0⦌}

/-- Arithmetic on the indices of window faces. -/
local macro "window_omega" : tactic =>
  `(tactic| first
    | omega
    | (dsimp only at *; omega)
    | (simp only [Fin.val_castSucc] at *; omega)
    | (simp only [Fin.val_succ] at *; omega)
    | simp only [Fin.val_castSucc] at *
    | simp only [Fin.val_succ] at *)

/-- The homotopy class of a pointed simplex. -/
def mk (p : X.PtSimplex n x) : SimplicialHomotopyGroup X n x := Quot.mk _ p

lemma mk_surjective : Function.Surjective (mk : X.PtSimplex n x → SimplicialHomotopyGroup X n x) :=
  Quot.mk_surjective

@[elab_as_elim]
lemma induction_on {motive : SimplicialHomotopyGroup X n x → Prop}
    (g : SimplicialHomotopyGroup X n x) (h : ∀ p, motive (mk p)) : motive g :=
  Quot.ind h g

lemma mk_eq_mk_of_relStruct {p q : X.PtSimplex n x} (h : p.RelStruct q (Fin.last n)) :
    mk p = mk q :=
  Quot.sound ⟨h⟩

/-- The class of the constant simplex. -/
instance : One (SimplicialHomotopyGroup X n x) := ⟨mk .const⟩

lemma one_def : (1 : SimplicialHomotopyGroup X n x) = mk .const := rfl

/-! ### Commutativity in degrees `≥ 2`

For `n + 2`-dimensional pointed simplices we compare the two products given by
`MulStruct` at the indices `n` and `n + 1`. A `Window a` is an `(n+3)`-simplex whose faces
`d_n, …, d_{n+3}` are the pointed simplices `a 0, …, a 3` and whose other faces are at the
basepoint. Filling a horn `Λ[n + 4, n + k₀]` whose faces outside `d_n, …, d_{n+4}` are at
the basepoint produces a new window from four given ones (`Window.exists_fill`). Four such
fillings show that the two products agree and that each is the opposite of the other,
hence both are commutative (cf. May, *Simplicial objects*, Proposition 4.4). -/

namespace Window

open PtSimplex

variable (n) in
/-- The prescribed face `d_t` of a window with faces `a 0, …, a 3` at `d_n, …, d_{n+3}`. -/
def face (a : Fin 4 → X.PtSimplex (n + 2) x) (t : Fin (n + 4)) : Δ[n + 2] ⟶ X :=
  if h : n ≤ t.val then (a ⟨t.val - n, by omega⟩).map else const x

lemma face_of_eq (a : Fin 4 → X.PtSimplex (n + 2) x) (t : Fin (n + 4)) (c : Fin 4)
    (h : t.val = n + c.val) : face n a t = (a c).map := by
  simp only [face, show n ≤ t.val by omega, ↓reduceDIte]
  congr 2
  ext
  simp only
  omega

lemma face_of_lt (a : Fin 4 → X.PtSimplex (n + 2) x) (t : Fin (n + 4)) (h : t.val < n) :
    face n a t = const x := by
  simp only [face, show ¬ n ≤ t.val by omega, ↓reduceDIte]

end Window


/-- An `(n+3)`-simplex whose faces `d_n, …, d_{n+3}` are `a 0, …, a 3` and whose other
faces are at the basepoint. -/
structure Window (a : Fin 4 → X.PtSimplex (n + 2) x) where
  /-- The `(n+3)`-simplex. -/
  map : Δ[n + 3] ⟶ X
  δ_eq (t : Fin (n + 4)) : stdSimplex.δ t ≫ map = Window.face n a t

namespace Window

open PtSimplex

/-- A `MulStruct` at index `n` is a window `(g, fg, f, *)`. -/
def ofMulStruct₀ {f g fg : X.PtSimplex (n + 2) x}
    (h : MulStruct f g fg (Fin.last n).castSucc) :
    Window ![g, fg, f, .const] where
  map := h.map
  δ_eq t := by
    by_cases ht : n ≤ t.val
    · rcases (show t.val = n ∨ t.val = n + 1 ∨ t.val = n + 2 ∨ t.val = n + 3 by omega) with
        e | e | e | e
      · rw [face_of_eq _ _ 0 (by simpa using e)]
        obtain rfl : t = (Fin.last n).castSucc.castSucc.castSucc := Fin.ext (by simpa using e)
        simp
      · rw [face_of_eq _ _ 1 (by simpa using e)]
        obtain rfl : t = (Fin.last n).castSucc.castSucc.succ := Fin.ext (by simpa using e)
        simp
      · rw [face_of_eq _ _ 2 (by simpa using e)]
        obtain rfl : t = (Fin.last n).castSucc.succ.succ := Fin.ext (by simpa using e)
        simp
      · rw [face_of_eq _ _ 3 (by simpa using e)]
        rw [h.δ_map_of_gt t (by rw [Fin.lt_def]; simp; omega)]
        rfl
    · rw [face_of_lt _ _ (by omega), h.δ_map_of_lt t (by rw [Fin.lt_def]; simp; omega)]

/-- A `MulStruct` at index `n + 1` is a window `(*, g, fg, f)`. -/
def ofMulStruct₁ {f g fg : X.PtSimplex (n + 2) x}
    (h : MulStruct f g fg (Fin.last (n + 1))) :
    Window ![.const, g, fg, f] where
  map := h.map
  δ_eq t := by
    by_cases ht : n ≤ t.val
    · rcases (show t.val = n ∨ t.val = n + 1 ∨ t.val = n + 2 ∨ t.val = n + 3 by omega) with
        e | e | e | e
      · rw [face_of_eq _ _ 0 (by simpa using e)]
        rw [h.δ_map_of_lt t (by rw [Fin.lt_def]; simp; omega)]
        rfl
      · rw [face_of_eq _ _ 1 (by simpa using e)]
        obtain rfl : t = (Fin.last (n + 1)).castSucc.castSucc := Fin.ext (by simpa using e)
        simp
      · rw [face_of_eq _ _ 2 (by simpa using e)]
        obtain rfl : t = (Fin.last (n + 1)).castSucc.succ := Fin.ext (by simpa using e)
        simp
      · rw [face_of_eq _ _ 3 (by simpa using e)]
        obtain rfl : t = (Fin.last (n + 1)).succ.succ := Fin.ext (by simpa using e)
        rw [h.δ_succ_succ_map]
        rfl
    · rw [face_of_lt _ _ (by omega), h.δ_map_of_lt t (by rw [Fin.lt_def]; simp; omega)]

/-- A window `(g, fg, f, *)` is a `MulStruct` at index `n`. -/
def toMulStruct₀ {f g fg : X.PtSimplex (n + 2) x} (w : Window ![g, fg, f, .const]) :
    MulStruct f g fg (Fin.last n).castSucc where
  map := w.map
  δ_castSucc_castSucc_map := by rw [w.δ_eq, face_of_eq _ _ 0 (by simp)]; rfl
  δ_succ_castSucc_map := by rw [w.δ_eq, face_of_eq _ _ 1 (by simp)]; rfl
  δ_succ_succ_map := by rw [w.δ_eq, face_of_eq _ _ 2 (by simp)]; rfl
  δ_map_of_lt j hj := by
    rw [Fin.lt_def] at hj
    rw [w.δ_eq, face_of_lt _ _ (by simpa using hj)]
  δ_map_of_gt j hj := by
    rw [Fin.lt_def] at hj
    rw [w.δ_eq, face_of_eq _ _ 3 (by simp at hj ⊢; omega)]
    rfl

/-- A window `(*, g, fg, f)` is a `MulStruct` at index `n + 1`. -/
def toMulStruct₁ {f g fg : X.PtSimplex (n + 2) x} (w : Window ![.const, g, fg, f]) :
    MulStruct f g fg (Fin.last (n + 1)) where
  map := w.map
  δ_castSucc_castSucc_map := by rw [w.δ_eq, face_of_eq _ _ 1 (by simp)]; rfl
  δ_succ_castSucc_map := by rw [w.δ_eq, face_of_eq _ _ 2 (by simp)]; rfl
  δ_succ_succ_map := by rw [w.δ_eq, face_of_eq _ _ 3 (by simp)]; rfl
  δ_map_of_lt j hj := by
    rw [Fin.lt_def] at hj
    by_cases hj' : j.val < n
    · rw [w.δ_eq, face_of_lt _ _ hj']
    · rw [w.δ_eq, face_of_eq _ _ 0 (by simp at hj ⊢; omega)]
      rfl
  δ_map_of_gt j hj := by
    rw [Fin.lt_def] at hj
    simp at hj
    omega

/-- Transport a window along an equality of face families. -/
def copy {a b : Fin 4 → X.PtSimplex (n + 2) x} (w : Window a) (h : a = b) : Window b :=
  h ▸ w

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

lemma val_succAbove (a : Fin 5) (b : Fin 4) :
    (a.succAbove b).val = if b.val < a.val then b.val else b.val + 1 := by
  unfold Fin.succAbove
  split_ifs with h₁ h₂ h₂ <;> simp_all [Fin.lt_def]

lemma row_eq_row (T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x) (a b : Fin 5) (c d : Fin 4)
    (h₁ : (a.succAbove c).val = b.val) (h₂ : (b.succAbove d).val = a.val) :
    row T a c = row T b d := by
  simp only [row, Fin.ext h₁, Fin.ext h₂]
  exact sym_comm T a b

/-- Auxiliary form of `exists_fill` with chosen windows. -/
lemma exists_fill_aux [KanComplex X] (T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x) (k₀ : Fin 5)
    (W : ∀ k, k ≠ k₀ → Window (row T k)) : Nonempty (Window (row T k₀)) := by
  let α : ∀ (j : Fin (n + 5)) (_ : j ≠ Fin.natAdd n k₀), Δ[n + 3] ⟶ X := fun j hj ↦
    if h : n ≤ j.val then
      (W ⟨j.val - n, by have := j.isLt; omega⟩ (by
        intro e
        apply hj
        ext
        rw [Fin.ext_iff] at e
        simp only [Fin.val_natAdd] at e ⊢
        omega)).map
    else const x
  have hα : horn.IsCompatible α := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    rw [Fin.lt_def] at hjk
    simp only [α]
    split_ifs with h₁ h₂ h₂
    · rw [(W _ _).δ_eq, (W _ _).δ_eq,
        face_of_eq _ _ ⟨k.val - 1 - n, by have := k.isLt; omega⟩ (by simp; omega),
        face_of_eq _ _ ⟨j.val - n, by have := j.isLt; omega⟩ (by simp; omega)]
      congr 1
      apply row_eq_row
      · rw [val_succAbove]; split_ifs <;> window_omega
      · rw [val_succAbove]; split_ifs <;> window_omega
    · omega
    · rw [comp_const, (W _ _).δ_eq, face_of_lt _ _ (by simp; omega)]
    · simp
  refine ⟨{ map := stdSimplex.δ (Fin.natAdd n k₀) ≫ hα.liftOfKanComplex, δ_eq := fun t ↦ ?_ }⟩
  by_cases ht : t.val < n + k₀.val
  · have e : stdSimplex.δ t ≫ stdSimplex.δ (Fin.natAdd n k₀) =
        stdSimplex.δ (⟨n + k₀.val - 1, by omega⟩ : Fin (n + 4)) ≫
          stdSimplex.δ t.castSucc := by
      have : Fin.natAdd n k₀ = (⟨n + k₀.val - 1, by omega⟩ : Fin (n + 4)).succ :=
        Fin.ext (by simp; omega)
      rw [this]
      exact stdSimplex.δ_comp_δ (Fin.le_def.2 (by simp; omega))
    rw [← Category.assoc, e, Category.assoc,
      hα.δ_liftOfKanComplex _ (by rw [ne_eq, Fin.ext_iff]; simp; omega)]
    simp only [α]
    split_ifs with h
    · simp only [Fin.val_castSucc] at h
      rw [(W _ _).δ_eq, face_of_eq _ _ ⟨k₀.val - 1, by omega⟩ (by simp; omega),
        face_of_eq _ _ ⟨t.val - n, by omega⟩ (by simp; omega)]
      congr 1
      apply row_eq_row
      · rw [val_succAbove]; split_ifs <;> window_omega
      · rw [val_succAbove]; split_ifs <;> window_omega
    · simp only [Fin.val_castSucc] at h
      rw [comp_const, face_of_lt _ _ (by omega)]
  · have hk : k₀.val < 4 := by omega
    have e : stdSimplex.δ t ≫ stdSimplex.δ (Fin.natAdd n k₀) =
        stdSimplex.δ (⟨n + k₀.val, by omega⟩ : Fin (n + 4)) ≫ stdSimplex.δ t.succ := by
      have : Fin.natAdd n k₀ = (⟨n + k₀.val, by omega⟩ : Fin (n + 4)).castSucc :=
        Fin.ext (by simp)
      rw [this]
      exact (stdSimplex.δ_comp_δ (Fin.le_def.2 (by simp; omega))).symm
    rw [← Category.assoc, e, Category.assoc,
      hα.δ_liftOfKanComplex _ (by rw [ne_eq, Fin.ext_iff]; simp; omega)]
    simp only [α]
    rw [dite_eq_left_of_eq_true (by simp; omega), (W _ _).δ_eq,
      face_of_eq _ _ ⟨k₀.val, hk⟩ (by simp),
      face_of_eq _ _ ⟨t.val - n, by omega⟩ (by simp; omega)]
    congr 1
    apply row_eq_row
    · rw [val_succAbove]; split_ifs <;> window_omega
    · rw [val_succAbove]; split_ifs <;> window_omega

/-- Filling the horn `Λ[n + 4, n + k₀]`: if the faces `k ≠ k₀` of a candidate `(n+4)`-simplex
with face table `T` are windows, so is the face `k₀`. -/
lemma exists_fill [KanComplex X] (T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x) (k₀ : Fin 5)
    (W : ∀ k, k ≠ k₀ → Nonempty (Window (row T k))) : Nonempty (Window (row T k₀)) :=
  exists_fill_aux T k₀ (fun k hk ↦ (W k hk).some)

end Window

section Positive

open PtSimplex

lemma nonempty_relStruct_last_iff (p q : X.PtSimplex (n + 1) x) :
    Nonempty (p.RelStruct q (Fin.last (n + 1))) ↔
      Nonempty (MulStruct q .const p (Fin.last n)) := by
  rw [← Fin.succ_last]
  exact ⟨fun ⟨h⟩ ↦ ⟨relStructSuccEquivMulStruct h⟩,
    fun ⟨h⟩ ↦ ⟨relStructSuccEquivMulStruct.symm h⟩⟩

variable [KanComplex X]

/-- For a Kan complex, the classes of two pointed `(n+1)`-simplices agree exactly when
they are related by one `MulStruct` with the constant simplex (`q · 1 = p`). -/
lemma mk_eq_mk_iff (p q : X.PtSimplex (n + 1) x) :
    mk p = mk q ↔ Nonempty (MulStruct q .const p (Fin.last n)) := by
  have key : ∀ a b : X.PtSimplex (n + 1) x,
      Relation.EqvGen (fun p q : X.PtSimplex (n + 1) x ↦
        Nonempty (p.RelStruct q (Fin.last (n + 1)))) a b →
        Nonempty (MulStruct b .const a (Fin.last n)) := by
    intro a b hab
    induction hab with
    | rel a b h => exact (nonempty_relStruct_last_iff a b).1 h
    | refl a => exact ⟨MulStruct.mulOne a _⟩
    | symm a b _ ih => exact ⟨ih.some.mulOneEqSymm⟩
    | trans a b c _ _ ih₁ ih₂ => exact ⟨ih₂.some.mulOneEqTrans ih₁.some⟩
  constructor
  · intro h
    exact key p q (Quot.eqvGen_exact h)
  · intro h
    exact Quot.sound ((nonempty_relStruct_last_iff p q).2 h)

lemma mk_eq_mk_iff' (p q : X.PtSimplex (n + 1) x) :
    mk p = mk q ↔ Nonempty (MulStruct p .const q (Fin.last n)) := by
  rw [mk_eq_mk_iff]
  exact ⟨fun ⟨h⟩ ↦ ⟨h.mulOneEqSymm⟩, fun ⟨h⟩ ↦ ⟨h.mulOneEqSymm⟩⟩

lemma mk_eq_one_iff (p : X.PtSimplex (n + 1) x) :
    mk p = 1 ↔ Nonempty (MulStruct p .const .const (Fin.last n)) :=
  mk_eq_mk_iff' p .const

namespace MulStructAux

variable {p p' q q' r r' : X.PtSimplex (n + 1) x} {i : Fin (n + 1)}

/-- Replace the right factor of a `MulStruct` by a homotopic simplex. -/
noncomputable def changeRight (h : MulStruct p q r i) (e : MulStruct q .const q' i) :
    MulStruct p q' r i :=
  MulStruct.assoc' h e (MulStruct.mulOne r i)

/-- Replace the left factor of a `MulStruct` by a homotopic simplex. -/
noncomputable def changeLeft (h : MulStruct p q r i) (e : MulStruct p' .const p i) :
    MulStruct p' q r i :=
  MulStruct.assoc' e (MulStruct.oneMul q i) h

/-- Two products of the same factors are homotopic. -/
noncomputable def unique (h : MulStruct p q r i) (h' : MulStruct p q r' i) :
    MulStruct r .const r' i :=
  MulStruct.assoc h (MulStruct.mulOne q i) h'

end MulStructAux

/-- A chosen product simplex for the multiplication at index `i`. -/
noncomputable def mulSimplex (p q : X.PtSimplex (n + 1) x) (i : Fin (n + 1)) :
    X.PtSimplex (n + 1) x :=
  (MulStruct.nonempty p q i).choose

/-- The chosen product structure. -/
noncomputable def mulStruct (p q : X.PtSimplex (n + 1) x) (i : Fin (n + 1)) :
    MulStruct p q (mulSimplex p q i) i :=
  (MulStruct.nonempty p q i).choose_spec.some

/-- The product on `π_{n+1}(X, x)`, computed by the `MulStruct` at the last index. -/
noncomputable instance : Mul (SimplicialHomotopyGroup X (n + 1) x) where
  mul g₁ g₂ := by
    refine Quot.lift₂ (fun p q ↦ mk (mulSimplex p q (Fin.last n))) ?_ ?_ g₁ g₂
    · rintro p q q' hq
      obtain ⟨e⟩ := (nonempty_relStruct_last_iff q q').1 hq
      rw [mk_eq_mk_iff]
      exact ⟨MulStructAux.unique (mulStruct p q' _)
        (MulStructAux.changeRight (mulStruct p q _) e.mulOneEqSymm)⟩
    · rintro p p' q hp
      obtain ⟨e⟩ := (nonempty_relStruct_last_iff p p').1 hp
      rw [mk_eq_mk_iff]
      exact ⟨MulStructAux.unique (mulStruct p' q _)
        (MulStructAux.changeLeft (mulStruct p q _) e)⟩

lemma mk_mul_mk (p q : X.PtSimplex (n + 1) x) :
    mk p * mk q = mk (mulSimplex p q (Fin.last n)) := rfl

/-- A `MulStruct` at the last index computes the product in `π_{n+1}(X, x)`. -/
lemma mk_mul_mk_of_mulStruct {p q r : X.PtSimplex (n + 1) x}
    (h : MulStruct p q r (Fin.last n)) : mk p * mk q = mk r := by
  rw [mk_mul_mk, mk_eq_mk_iff]
  exact ⟨MulStructAux.unique h (mulStruct p q _)⟩

lemma mk_mul_mk_eq_iff {p q r : X.PtSimplex (n + 1) x} :
    mk p * mk q = mk r ↔ Nonempty (MulStruct p q r (Fin.last n)) := by
  refine ⟨fun h ↦ ?_, fun ⟨h⟩ ↦ mk_mul_mk_of_mulStruct h⟩
  rw [mk_mul_mk, mk_eq_mk_iff'] at h
  obtain ⟨e⟩ := h
  -- `mulSimplex p q · 1 = r`, so `r` is also a product of `p` and `q`.
  exact ⟨MulStruct.assoc' (mulStruct p q _) (MulStruct.mulOne q _) e⟩

lemma exists_inv (g : SimplicialHomotopyGroup X (n + 1) x) : ∃ g', g' * g = 1 := by
  induction g using induction_on with | h p => ?_
  obtain ⟨q, ⟨h⟩⟩ := MulStruct.exists_left_inverse p (Fin.last n)
  exact ⟨mk q, mk_mul_mk_of_mulStruct h⟩

/-- The inverse in `π_{n+1}(X, x)`. -/
noncomputable instance : Inv (SimplicialHomotopyGroup X (n + 1) x) where
  inv g := (exists_inv g).choose

/-- `π_{n+1}(X, x)` is a group for a Kan complex `X`. -/
noncomputable instance instGroup : Group (SimplicialHomotopyGroup X (n + 1) x) :=
  Group.ofLeftAxioms
    (fun a b c ↦ by
      induction a using induction_on with | h p₁ => ?_
      induction b using induction_on with | h p₂ => ?_
      induction c using induction_on with | h p₃ => ?_
      rw [mk_mul_mk p₁ p₂, mk_mul_mk p₂ p₃]
      exact mk_mul_mk_of_mulStruct
        (MulStruct.assoc (mulStruct p₁ p₂ _) (mulStruct p₂ p₃ _)
          (mulStruct p₁ (mulSimplex p₂ p₃ _) _)))
    (fun a ↦ by
      induction a using induction_on with | h p => ?_
      exact mk_mul_mk_of_mulStruct (MulStruct.oneMul p _))
    (fun a ↦ (exists_inv a).choose_spec)




section Commutative

open PtSimplex Window

/-- The degenerate window `(a, a, *, *)`. -/
noncomputable def windowS₀ (a : X.PtSimplex (n + 2) x) : Window ![a, a, .const, .const] :=
  ofMulStruct₀ (MulStruct.oneMul a _)

/-- The degenerate window `(*, a, a, *)`. -/
noncomputable def windowS₁ (a : X.PtSimplex (n + 2) x) : Window ![.const, a, a, .const] :=
  ofMulStruct₀ (MulStruct.mulOne a _)

/-- The degenerate window `(*, *, a, a)`. -/
noncomputable def windowS₂ (a : X.PtSimplex (n + 2) x) : Window ![.const, .const, a, a] :=
  ofMulStruct₁ (MulStruct.mulOne a _)

/-- A window `(a, a, j, j)` exists for all `a` and `j`. -/
lemma nonempty_window_aajj (a j : X.PtSimplex (n + 2) x) :
    Nonempty (Window ![a, a, j, j]) := by
  let T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x :=
    ![![.const, a, a, .const, .const], ![.const, .const, a, .const, .const],
      ![.const, .const, .const, j, j], ![.const, .const, .const, .const, j],
      ![.const, .const, .const, .const, .const]]
  obtain ⟨w⟩ := exists_fill T 2 (fun k hk ↦ by
    fin_cases k
    · exact ⟨(windowS₀ a).copy (by funext t; fin_cases t <;> rfl)⟩
    · exact ⟨(windowS₀ a).copy (by funext t; fin_cases t <;> rfl)⟩
    · exact absurd rfl hk
    · exact ⟨(windowS₂ j).copy (by funext t; fin_cases t <;> rfl)⟩
    · exact ⟨(windowS₂ j).copy (by funext t; fin_cases t <;> rfl)⟩)
  exact ⟨w.copy (by funext t; fin_cases t <;> rfl)⟩

/-- A window `(b, *, *, b)` exists for all `b`. -/
lemma nonempty_window_b11b (b : X.PtSimplex (n + 2) x) :
    Nonempty (Window ![b, .const, .const, b]) := by
  let T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x :=
    ![![.const, .const, b, b, .const], ![.const, .const, .const, b, b],
      ![.const, .const, .const, .const, b], ![.const, .const, .const, .const, .const],
      ![.const, .const, .const, .const, .const]]
  obtain ⟨w⟩ := exists_fill T 2 (fun k hk ↦ by
    fin_cases k
    · exact ⟨(windowS₁ b).copy (by funext t; fin_cases t <;> rfl)⟩
    · exact ⟨(windowS₂ b).copy (by funext t; fin_cases t <;> rfl)⟩
    · exact absurd rfl hk
    · exact ⟨(windowS₀ b).copy (by funext t; fin_cases t <;> rfl)⟩
    · exact ⟨(windowS₁ b).copy (by funext t; fin_cases t <;> rfl)⟩)
  exact ⟨w.copy (by funext t; fin_cases t <;> rfl)⟩

/-- A product at index `n + 1` of `u` and `v` is a product at index `n` of `v` and `u`. -/
lemma nonempty_mulStruct_swap {u v w : X.PtSimplex (n + 2) x}
    (h : MulStruct u v w (Fin.last (n + 1))) :
    Nonempty (MulStruct v u w (Fin.last n).castSucc) := by
  let T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x :=
    ![![.const, .const, .const, u, u], ![.const, .const, v, w, u],
      ![.const, .const, .const, v, .const], ![.const, .const, .const, .const, .const],
      ![.const, .const, .const, .const, .const]]
  obtain ⟨w'⟩ := exists_fill T 3 (fun k hk ↦ by
    fin_cases k
    · exact ⟨(windowS₂ u).copy (by funext t; fin_cases t <;> rfl)⟩
    · exact ⟨(ofMulStruct₁ h).copy (by funext t; fin_cases t <;> rfl)⟩
    · exact ⟨(windowS₁ v).copy (by funext t; fin_cases t <;> rfl)⟩
    · exact absurd rfl hk
    · exact ⟨(windowS₀ u).copy (by funext t; fin_cases t <;> rfl)⟩)
  exact ⟨(w'.copy (by funext t; fin_cases t <;> rfl)).toMulStruct₀⟩

/-- The products at the indices `n` and `n + 1` agree up to homotopy. -/
lemma mk_eq_mk_of_mulStruct₀_of_mulStruct₁ {j b c c' : X.PtSimplex (n + 2) x}
    (h₀ : MulStruct j b c (Fin.last n).castSucc) (h₁ : MulStruct j b c' (Fin.last (n + 1))) :
    mk c = mk c' := by
  obtain ⟨q⟩ := nonempty_window_aajj c' j
  obtain ⟨r⟩ := nonempty_window_b11b j
  let T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x :=
    ![![.const, .const, b, c', j], ![.const, .const, c, c', .const],
      ![.const, .const, .const, j, .const], ![.const, .const, .const, .const, j],
      ![.const, .const, .const, .const, .const]]
  obtain ⟨w⟩ := exists_fill T 1 (fun k hk ↦ by
    fin_cases k
    · exact ⟨(ofMulStruct₁ h₁).copy (by funext t; fin_cases t <;> rfl)⟩
    · exact absurd rfl hk
    · exact ⟨(ofMulStruct₀ h₀).copy (by funext t; fin_cases t <;> rfl)⟩
    · exact ⟨q.copy (by funext t; fin_cases t <;> rfl)⟩
    · exact ⟨r.copy (by funext t; fin_cases t <;> rfl)⟩)
  have := mk_mul_mk_of_mulStruct (w.copy (by funext t; fin_cases t <;> rfl) :
    Window ![.const, c, c', .const]).toMulStruct₁
  rwa [← one_def, one_mul] at this

lemma mul_comm' (a b : SimplicialHomotopyGroup X (n + 2) x) : a * b = b * a := by
  induction a using induction_on with | h u => ?_
  induction b using induction_on with | h v => ?_
  obtain ⟨h⟩ := nonempty_mulStruct_swap (mulStruct u v (Fin.last (n + 1)))
  rw [mk_mul_mk, mk_mul_mk]
  exact mk_eq_mk_of_mulStruct₀_of_mulStruct₁ h (mulStruct v u _)

/-- `π_{n+2}(X, x)` is abelian for a Kan complex `X`. -/
noncomputable instance instCommGroup : CommGroup (SimplicialHomotopyGroup X (n + 2) x) where
  mul_comm := mul_comm'

/-- The homotopy addition relation for a window: if an `(n+3)`-simplex has faces
`a₀, a₁, a₂, a₃` at `d_n, …, d_{n+3}` and all other faces at the basepoint, then
`[a₀] - [a₁] + [a₂] - [a₃] = 0` in the abelian group `π_{n+2}(X, x)`. -/
lemma mk_mul_mk_eq_of_window {a₀ a₁ a₂ a₃ : X.PtSimplex (n + 2) x}
    (σ : Window ![a₀, a₁, a₂, a₃]) : mk a₀ * mk a₂ = mk a₁ * mk a₃ := by
  let f := mulSimplex a₃ a₁ (Fin.last (n + 1))
  let T : Fin 5 → Fin 5 → X.PtSimplex (n + 2) x :=
    ![![.const, .const, a₀, a₀, .const], ![.const, .const, a₁, f, a₃],
      ![.const, .const, .const, a₂, a₃], ![.const, .const, .const, .const, .const],
      ![.const, .const, .const, .const, .const]]
  obtain ⟨w⟩ := exists_fill T 3 (fun k hk ↦ by
    fin_cases k
    · exact ⟨(windowS₁ a₀).copy (by funext t; fin_cases t <;> rfl)⟩
    · exact ⟨(ofMulStruct₁ (mulStruct a₃ a₁ _)).copy (by funext t; fin_cases t <;> rfl)⟩
    · exact ⟨σ.copy (by funext t; fin_cases t <;> rfl)⟩
    · exact absurd rfl hk
    · exact ⟨(windowS₁ a₃).copy (by funext t; fin_cases t <;> rfl)⟩)
  have h₀ := (w.copy (by funext t; fin_cases t <;> rfl) :
    Window ![a₀, f, a₂, .const]).toMulStruct₀
  rw [mul_comm (mk a₀), mul_comm (mk a₁), mk_mul_mk a₂ a₀, mk_mul_mk a₃ a₁,
    ← mk_eq_mk_of_mulStruct₀_of_mulStruct₁ h₀ (mulStruct a₂ a₀ _)]

end Commutative

/-- **Homotopy addition theorem in dimension 3.** If all faces of a `3`-simplex `σ` of a
Kan complex are pointed `2`-simplices `a₀, a₁, a₂, a₃` at `x`, then
`[a₀] - [a₁] + [a₂] - [a₃] = 0` in `π₂(X, x)`. -/
theorem homotopyAddition_three (σ : Δ[3] ⟶ X) (a : Fin 4 → X.PtSimplex 2 x)
    (h : ∀ i, stdSimplex.δ i ≫ σ = (a i).map) :
    mk (a 0) * mk (a 2) = mk (a 1) * mk (a 3) := by
  have ha : a = ![a 0, a 1, a 2, a 3] := by funext i; fin_cases i <;> rfl
  refine mk_mul_mk_eq_of_window (n := 0) ⟨σ, fun t ↦ ?_⟩
  rw [h, Window.face_of_eq _ _ t (by simp), ← ha]


/-- **Homotopy addition theorem in dimension 2.** If all faces of a `2`-simplex `σ` are
pointed `1`-simplices `a₀, a₁, a₂` at `x` (so `σ` is a triangle of loops), then
`[a₁] = [a₂] · [a₀]` in `π₁(X, x)`. -/
theorem homotopyAddition_two (σ : Δ[2] ⟶ X) (a : Fin 3 → X.PtSimplex 1 x)
    (h : ∀ i, stdSimplex.δ i ≫ σ = (a i).map) :
    mk (a 2) * mk (a 0) = mk (a 1) :=
  mk_mul_mk_of_mulStruct
    { map := σ
      δ_castSucc_castSucc_map := h 0
      δ_succ_castSucc_map := h 1
      δ_succ_succ_map := h 2
      δ_map_of_lt j hj := by simp at hj
      δ_map_of_gt j hj := by
        rw [Fin.lt_def] at hj
        have := j.isLt
        simp at hj
        omega }

end Positive

section Functoriality

variable {Y Z : SSet.{u}}

/-- The image of a pointed simplex under a pointed map. -/
def _root_.SSet.PtSimplex.pushforward' (p : X.PtSimplex n x) (f : X ⟶ Y) (y : Y _⦋0⦌)
    (h : f.app _ x = y) : Y.PtSimplex n y :=
  p.comp (.ofSimplex₀ f x y h) (comp_const _ _)

@[simp]
lemma _root_.SSet.PtSimplex.pushforward'_map (p : X.PtSimplex n x) (f : X ⟶ Y) (y : Y _⦋0⦌)
    (h : f.app _ x = y) : (p.pushforward' f y h).map = p.map ≫ f := rfl

variable (f : X ⟶ Y) (y : Y _⦋0⦌) (h : f.app _ x = y)

lemma const_pushforward' :
    PtSimplex.pushforward' (RelativeMorphism.const : X.PtSimplex n x) f y h =
      (RelativeMorphism.const : Y.PtSimplex n y) := by
  ext : 1
  subst h
  simp

/-- The image of a homotopy under a pointed map. -/
@[simps]
def _root_.SSet.PtSimplex.RelStruct.pushforward' {p q : X.PtSimplex n x} {i : Fin (n + 1)}
    (r : p.RelStruct q i) : (p.pushforward' f y h).RelStruct (q.pushforward' f y h) i where
  map := r.map ≫ f
  δ_castSucc_map := by simp
  δ_succ_map := by simp
  δ_map_of_lt j hj := by simp [r.δ_map_of_lt_assoc j hj, ← h]
  δ_map_of_gt j hj := by simp [r.δ_map_of_gt_assoc j hj, ← h]

/-- The image of a `MulStruct` under a pointed map. -/
@[simps]
def _root_.SSet.PtSimplex.MulStruct.pushforward' {p q r : X.PtSimplex n x} {i : Fin n}
    (s : PtSimplex.MulStruct p q r i) :
    PtSimplex.MulStruct (p.pushforward' f y h) (q.pushforward' f y h)
      (r.pushforward' f y h) i where
  map := s.map ≫ f
  δ_castSucc_castSucc_map := by simp
  δ_succ_castSucc_map := by simp
  δ_succ_succ_map := by simp
  δ_map_of_lt j hj := by simp [s.δ_map_of_lt_assoc j hj, ← h]
  δ_map_of_gt j hj := by simp [s.δ_map_of_gt_assoc j hj, ← h]

/-- The map `π_n(X, x) → π_n(Y, y)` induced by a pointed map. -/
def map : SimplicialHomotopyGroup X n x → SimplicialHomotopyGroup Y n y :=
  Quot.lift (fun p ↦ mk (p.pushforward' f y h)) (fun _ _ ⟨r⟩ ↦
    mk_eq_mk_of_relStruct (r.pushforward' f y h))

@[simp]
lemma map_mk (p : X.PtSimplex n x) : map f y h (mk p) = mk (p.pushforward' f y h) := rfl

@[simp]
lemma map_one : map f y h (1 : SimplicialHomotopyGroup X n x) = 1 := by
  rw [one_def, map_mk, const_pushforward', one_def]

@[simp]
lemma map_id (g : SimplicialHomotopyGroup X n x) : map (𝟙 X) x rfl g = g := by
  induction g using induction_on with | h p => ?_
  rw [map_mk]
  congr 1

lemma map_comp (g : Y ⟶ Z) (z : Z _⦋0⦌) (h' : g.app _ y = z)
    (a : SimplicialHomotopyGroup X n x) :
    map (f ≫ g) z (by simp [h, h']) a = map g z h' (map f y h a) := by
  induction a using induction_on with | h p => ?_
  simp only [map_mk]
  congr 1

lemma map_mul [KanComplex X] [KanComplex Y] (a b : SimplicialHomotopyGroup X (n + 1) x) :
    map f y h (a * b) = map f y h a * map f y h b := by
  induction a using induction_on with | h p => ?_
  induction b using induction_on with | h q => ?_
  rw [mk_mul_mk, map_mk, map_mk, map_mk]
  exact (mk_mul_mk_of_mulStruct ((mulStruct p q _).pushforward' f y h)).symm

/-- The group homomorphism `π_{n+1}(X, x) →* π_{n+1}(Y, y)` induced by a pointed map
of Kan complexes. -/
noncomputable def mapMonoidHom [KanComplex X] [KanComplex Y] :
    SimplicialHomotopyGroup X (n + 1) x →* SimplicialHomotopyGroup Y (n + 1) y where
  toFun := map f y h
  map_one' := map_one f y h
  map_mul' a b := map_mul f y h a b

@[simp]
lemma mapMonoidHom_apply [KanComplex X] [KanComplex Y] (a : SimplicialHomotopyGroup X (n + 1) x) :
    mapMonoidHom f y h a = map f y h a := rfl

end Functoriality

end SimplicialHomotopyGroup

end HigherToposTheory

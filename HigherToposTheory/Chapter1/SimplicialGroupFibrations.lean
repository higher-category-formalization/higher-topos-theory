module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Simplicial groups are Kan complexes

Let `X` be a simplicial set with a group structure on each set `Xₙ`, written additively, such that
all structure maps are homomorphisms. Then `X` is a Kan complex (Moore), and a degreewise
surjective homomorphism of such simplicial sets is a Kan fibration. The groups need not be
commutative.

* `SSet.kanComplex_of_map_add`: simplicial groups are Kan complexes.
* `SSet.fibration_of_surjective_of_map_add`: degreewise surjective homomorphisms are Kan fibrations.

## Proof

Given faces `x j` for `j ≠ i`, start with any simplex `w` and correct one face after the other: the
simplex `w + s_a (-(d_m w) + x_m)` with `a = m` or `a = m - 1` has the `m`-th face `x m`. By the
simplicial identities and the compatibility of the family, the correction does not change the faces
`j < a` and `j > a + 1` which are already right. We correct the faces `m < i` in increasing order
with `a = m`, and then the faces `m > i` in decreasing order with `a = m - 1`.
-/

public section

universe u

open CategoryTheory HomotopicalAlgebra Simplicial Opposite

namespace SSet

variable {X Y : SSet.{u}} [∀ n, AddGroup (X.obj n)] [∀ n, AddGroup (Y.obj n)]

private theorem map_neg_add (hX : ∀ {m n} (f : m ⟶ n) (a b : X.obj m),
    X.map f (a + b) = X.map f a + X.map f b) {m n} (f : m ⟶ n) (a b : X.obj m) :
    X.map f (-a + b) = -X.map f a + X.map f b :=
  (AddMonoidHom.mk' (X.map f) (hX f)).map_add (-a) b |>.trans
    (congrArg (· + _) ((AddMonoidHom.mk' (X.map f) (hX f)).map_neg a))

private theorem map_zero (hX : ∀ {m n} (f : m ⟶ n) (a b : X.obj m),
    X.map f (a + b) = X.map f a + X.map f b) {m n} (f : m ⟶ n) : X.map f 0 = 0 :=
  (AddMonoidHom.mk' (X.map f) (hX f)).map_zero

private theorem app_neg_add (p : X ⟶ Y)
    (hp : ∀ n (a b : X.obj n), p.app n (a + b) = p.app n a + p.app n b) (n) (a b : X.obj n) :
    p.app n (-a + b) = -p.app n a + p.app n b :=
  (AddMonoidHom.mk' (p.app n) (hp n)).map_add (-a) b |>.trans
    (congrArg (· + _) ((AddMonoidHom.mk' (p.app n) (hp n)).map_neg a))

/-- The correction of a simplex `w` at the face `m`. -/
private def correct {n : ℕ} (w : X _⦋n + 1⦌) (m : Fin (n + 2)) (a : Fin (n + 1)) (y : X _⦋n⦌) :
    X _⦋n + 1⦌ :=
  w + X.σ a (-(X.δ m w) + y)

section

variable (hX : ∀ {m n} (f : m ⟶ n) (a b : X.obj m), X.map f (a + b) = X.map f a + X.map f b)

include hX

private theorem δ_correct {n : ℕ} (w : X _⦋n + 1⦌) (m : Fin (n + 2)) (a : Fin (n + 1)) (y : X _⦋n⦌)
    (ha : m = a.castSucc ∨ m = a.succ) : X.δ m (correct w m a y) = y := by
  have h (z : X _⦋n⦌) : X.δ m (X.σ a z) = z := by
    rcases ha with rfl | rfl
    · exact ConcreteCategory.congr_hom (X.δ_comp_σ_self (i := a)) z
    · exact ConcreteCategory.congr_hom (X.δ_comp_σ_succ (i := a)) z
  rw [correct]
  exact (hX _ _ _).trans ((congrArg (_ + ·) (h _)).trans (add_neg_cancel_left _ _))

private theorem δ_correct_of_ne {n : ℕ} (w : X _⦋n + 2⦌) (m : Fin (n + 3)) (a : Fin (n + 2))
    (y : X _⦋n + 1⦌) (ha : m = a.castSucc ∨ m = a.succ) (j : Fin (n + 3))
    (hj : j < a.castSucc ∧ (∀ (h₁ : j ≠ Fin.last _) (h₂ : m ≠ 0),
        X.δ (m.pred h₂) (X.δ j w) = X.δ (j.castPred h₁) y) ∨
      a.succ < j ∧ ∀ (h₁ : m ≠ Fin.last _) (h₂ : j ≠ 0),
        X.δ (m.castPred h₁) (X.δ j w) = X.δ (j.pred h₂) y) :
    X.δ j (correct w m a y) = X.δ j w := by
  rw [correct]
  refine (hX _ _ _).trans ((congrArg (_ + ·) ?_).trans (add_zero _))
  rcases hj with ⟨hja, hj⟩ | ⟨hja, hj⟩
  · obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hja)
    obtain ⟨a, rfl⟩ := a.eq_succ_of_ne_zero (Fin.ne_zero_of_lt (Fin.castSucc_lt_castSucc_iff.1 hja))
    have hjm : j.castSucc < m := by rcases ha with rfl | rfl <;> grind
    refine (ConcreteCategory.congr_hom (X.δ_comp_σ_of_le (i := j) (j := a) (by grind)) _).trans ?_
    refine (congrArg (X.σ a) ?_).trans (map_zero hX _)
    refine (map_neg_add hX _ _ _).trans ?_
    have := hj (Fin.ne_last_of_lt hja) (Fin.ne_zero_of_lt hjm)
    rw [Fin.castPred_castSucc] at this
    refine (congrArg (-· + _)
      ((ConcreteCategory.congr_hom (X.δ_comp_δ' hjm) w).trans this)).trans ?_
    exact neg_add_cancel _
  · obtain ⟨j, rfl⟩ := j.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hja)
    obtain ⟨a, rfl⟩ := a.eq_castSucc_of_ne_last (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.1 hja))
    have hjm : m < j.succ := by rcases ha with rfl | rfl <;> grind
    refine (ConcreteCategory.congr_hom (X.δ_comp_σ_of_gt (i := j) (j := a) (by grind)) _).trans ?_
    refine (congrArg (X.σ a) ?_).trans (map_zero hX _)
    refine (map_neg_add hX _ _ _).trans ?_
    have := hj (Fin.ne_last_of_lt hjm) (Fin.succ_ne_zero _)
    obtain ⟨m, rfl⟩ := m.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjm)
    rw [Fin.castPred_castSucc] at this
    refine (congrArg (-· + _)
      ((ConcreteCategory.congr_hom (X.δ_comp_δ' hjm) w).symm.trans this)).trans ?_
    exact neg_add_cancel _

/-- Horn filling by successive corrections. A property which is stable under corrections can be
carried along. -/
private theorem exists_simplex_of_faces {n : ℕ} {i : Fin (n + 2)}
    {f : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ X} (hf : horn.IsCompatible f)
    (P : X _⦋n + 1⦌ → Prop) (hP : ∀ w m a hm, P w → P (correct w m a (yonedaEquiv (f m hm))))
    (w : X _⦋n + 1⦌) (hw : P w) : ∃ w, P w ∧ ∀ j hj, X.δ j w = yonedaEquiv (f j hj) := by
  obtain _ | n := n
  · obtain ⟨m, hm, h⟩ : ∃ m : Fin 2, m ≠ i ∧ ∀ j, j ≠ i → j = m := by
      clear hP hf f
      revert i
      decide
    refine ⟨_, hP w m 0 hm hw, fun j hj ↦ ?_⟩
    obtain rfl := h j hj
    exact δ_correct hX _ _ _ _ (by fin_cases j <;> simp)
  -- The compatibility of the faces.
  have key (j k : Fin (n + 3)) (hj hk) (hjk : j < k) (h₁ : j ≠ Fin.last _) (h₂ : k ≠ 0) :
      X.δ (k.pred h₂) (yonedaEquiv (f j hj)) = X.δ (j.castPred h₁) (yonedaEquiv (f k hk)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg _ (hf j k hj hk hjk)
  have step (w) (m a) (ha : m = Fin.castSucc a ∨ m = Fin.succ a) (hm) (j hj)
      (hja : j < a.castSucc ∨ a.succ < j) (hw : X.δ j w = yonedaEquiv (f j hj)) :
      X.δ j (correct w m a (yonedaEquiv (f m hm))) = yonedaEquiv (f j hj) := by
    refine (δ_correct_of_ne hX w m a _ ha j ?_).trans hw
    rw [hw]
    refine hja.imp (fun h ↦ ⟨h, fun h₁ h₂ ↦ key j m _ _ ?_ _ _⟩)
      fun h ↦ ⟨h, fun h₁ h₂ ↦ (key m j _ _ ?_ _ _).symm⟩
    · rcases ha with rfl | rfl <;> grind
    · rcases ha with rfl | rfl <;> grind
  have phase₁ (t : ℕ) (ht : t ≤ i.val) :
      ∃ w, P w ∧ ∀ j hj, j.val < t → X.δ j w = yonedaEquiv (f j hj) := by
    induction t with
    | zero => exact ⟨w, hw, fun _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ t ih =>
      obtain ⟨w, hw, h⟩ := ih (by lia)
      let a : Fin (n + 2) := ⟨t, by lia⟩
      have hm : a.castSucc ≠ i := Fin.ne_of_val_ne (Nat.ne_of_lt ht)
      refine ⟨_, hP w a.castSucc a hm hw, fun j hj hjt ↦ ?_⟩
      rcases eq_or_ne j a.castSucc with rfl | hja
      · exact δ_correct hX _ _ _ _ (.inl rfl)
      · have hjt : j.val < t := lt_of_le_of_ne (Nat.lt_succ_iff.1 hjt) fun h ↦ hja (Fin.ext h)
        exact step w _ a (.inl rfl) hm j hj (.inl hjt) (h j hj hjt)
  have phase₂ (t : ℕ) :
      ∃ w, P w ∧ ∀ j hj, j < i ∨ n + 3 ≤ j.val + t → X.δ j w = yonedaEquiv (f j hj) := by
    induction t with
    | zero =>
      obtain ⟨w, hw, h⟩ := phase₁ i le_rfl
      exact ⟨w, hw, fun j hj hjt ↦ h j hj (by lia)⟩
    | succ t ih =>
      obtain ⟨w, hw, h⟩ := ih
      by_cases ht : i.val + t + 1 < n + 3
      · let a : Fin (n + 2) := ⟨n + 1 - t, by lia⟩
        have hai : i ≤ a.castSucc := Fin.le_iff_val_le_val.2 (by simp [a]; lia)
        have hm : a.succ ≠ i := by grind
        refine ⟨_, hP w a.succ a hm hw, fun j hj hjt ↦ ?_⟩
        rcases eq_or_ne j a.succ with rfl | hja
        · exact δ_correct hX _ _ _ _ (.inr rfl)
        have hja' : j.val ≠ n + 1 - t + 1 := fun h ↦ hja (Fin.ext h)
        rcases hjt with hjt | hjt
        · exact step w _ a (.inr rfl) hm j hj (.inl (hjt.trans_le hai)) (h j hj (.inl hjt))
        · refine step w _ a (.inr rfl) hm j hj (.inr (Fin.lt_def.2 ?_)) (h j hj (.inr ?_))
          · simp only [Fin.val_succ, a]
            lia
          · lia
      · refine ⟨w, hw, fun j hj hjt ↦ h j hj ?_⟩
        have : j.val ≠ i.val := fun h ↦ hj (Fin.ext h)
        lia
  obtain ⟨w, hw, h⟩ := phase₂ (n + 3)
  exact ⟨w, hw, fun j hj ↦ h j hj (.inr (by lia))⟩

/-- **Simplicial groups are Kan complexes.** Let `X` be a simplicial set with group structures on
the sets `Xₙ`, written additively, such that the structure maps are homomorphisms. Then `X` is a Kan
complex. -/
theorem kanComplex_of_map_add : X.KanComplex := by
  refine KanComplex.iff.2 fun n i f hf ↦ ?_
  obtain ⟨w, -, h⟩ := exists_simplex_of_faces hX hf (fun _ ↦ True) (fun _ _ _ _ _ ↦ trivial) 0
    trivial
  refine ⟨yonedaEquiv.symm w, fun j hj ↦ yonedaEquiv.injective ?_⟩
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, h j hj]

private theorem exists_horn_lift (hY : ∀ {m n} (f : m ⟶ n) (a b : Y.obj m),
      Y.map f (a + b) = Y.map f a + Y.map f b) (p : X ⟶ Y)
    (hp : ∀ n (a b : X.obj n), p.app n (a + b) = p.app n a + p.app n b)
    (hs : ∀ n, Function.Surjective (p.app n)) {n : ℕ} (i : Fin (n + 2))
    (t : (Λ[n + 1, i] : SSet.{u}) ⟶ X) (b : Δ[n + 1] ⟶ Y) (w : t ≫ p = Λ[n + 1, i].ι ≫ b) :
    ∃ l : Δ[n + 1] ⟶ X, Λ[n + 1, i].ι ≫ l = t ∧ l ≫ p = b := by
  obtain ⟨w₀, hw₀⟩ := hs _ (yonedaEquiv b)
  have hP (w' m a) (hm : m ≠ i) (hw : p.app _ w' = yonedaEquiv b) :
      p.app _ (correct w' m a (yonedaEquiv (horn.ι i m hm ≫ t))) = yonedaEquiv b := by
    rw [correct, hp, hw]
    refine (congrArg (_ + ·) ?_).trans (add_zero _)
    refine (ConcreteCategory.congr_hom (p.naturality _) _).trans ?_
    refine Eq.trans (congrArg (Y.map _) ((app_neg_add p hp _ _ _).trans ?_)) (map_zero hY _)
    have h₁ : p.app _ (X.δ m w') = Y.δ m (yonedaEquiv b) := by
      rw [← hw]
      exact ConcreteCategory.congr_hom (p.naturality _) w'
    have h₂ : p.app _ (yonedaEquiv (horn.ι i m hm ≫ t)) = Y.δ m (yonedaEquiv b) := by
      rw [← yonedaEquiv_comp, Category.assoc, w, ← Category.assoc, horn.ι_ι,
        stdSimplex.yonedaEquiv_δ_comp]
    rw [h₁, h₂]
    exact neg_add_cancel _
  obtain ⟨w', hw', h⟩ := exists_simplex_of_faces hX (horn.IsCompatible.of_hom t)
    (fun w' ↦ p.app _ w' = yonedaEquiv b) hP w₀ hw₀
  refine ⟨yonedaEquiv.symm w', horn.hom_ext' fun j hj ↦ ?_, ?_⟩
  · rw [← Category.assoc, horn.ι_ι]
    apply yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, h j hj]
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hw']

open modelCategoryQuillen in
/-- **Surjective homomorphisms of simplicial groups are Kan fibrations.** The structure maps of `Y`
are homomorphisms too, because `p` is surjective. -/
theorem fibration_of_surjective_of_map_add (p : X ⟶ Y)
    (hp : ∀ n (a b : X.obj n), p.app n (a + b) = p.app n a + p.app n b)
    (hs : ∀ n, Function.Surjective (p.app n)) : Fibration p := by
  have hY {m n} (f : m ⟶ n) (a b : Y.obj m) : Y.map f (a + b) = Y.map f a + Y.map f b := by
    obtain ⟨a, rfl⟩ := hs m a
    obtain ⟨b, rfl⟩ := hs m b
    rw [← hp, ← p.naturality_apply, ← p.naturality_apply, ← p.naturality_apply, hX, hp]
  rw [fibration_iff]
  intro A B k hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t b} sq ↦ ?_⟩
  obtain ⟨l, h₁, h₂⟩ := exists_horn_lift hX hY p hp hs i t b sq.w
  exact ⟨⟨{ l := l, fac_left := h₁, fac_right := h₂ }⟩⟩

end

end SSet

module

public import HigherToposTheory.Chapter7.SimplicialSteenrodSquares
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Normalized mod-two cocycles on the nerve of the group of order two

Adapted from windshower’s [Wieland handoff](https://github.com/windshower/higher-topos-theory/tree/29051becda9a93a5f753cb6021046f37f846d779/verification/WielandHandoff/exploratory),
`ClassifyingSteenrodAction.lean`, through `barCocycle2_class_ne_zero`.

Every normalized cocycle is determined by its value on the simplex whose consecutive
edges are all nonidentity. A prism calculation shows that this value is invariant under
simplicial homotopy. Thus evaluation gives an additive equivalence with `ZMod 2` in
every degree, including zero, sending the bar generator to one.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.SimplicialEilenbergMacLane
open HigherToposTheory.SimplicialSteenrod
open scoped Simplicial

namespace HigherToposTheory.ClassifyingSteenrod

noncomputable section

private lemma delta_val {n : ℕ} (j : Fin (n + 2)) (x : Fin (n + 1)) :
    ((SimplexCategory.δ j).toOrderHom x).1 = if x.1 < j.1 then x.1 else x.1 + 1 := by
  change (j.succAbove x).1 = _
  by_cases h : x.1 < j.1
  · rw [ite_eq_left h, Fin.succAbove_of_castSucc_lt j x h]; rfl
  · rw [ite_eq_right h, Fin.succAbove_of_le_castSucc j x (not_lt.1 h)]; rfl

private lemma sigma_val {n : ℕ} (j : Fin (n + 1)) (x : Fin (n + 2)) :
    ((SimplexCategory.σ j).toOrderHom x).1 = if x.1 ≤ j.1 then x.1 else x.1 - 1 := by
  change (j.predAbove x).1 = _
  by_cases h : x.1 ≤ j.1
  · rw [ite_eq_left h, Fin.predAbove_of_le_castSucc j x h]; rfl
  · rw [ite_eq_right h, Fin.predAbove_of_castSucc_lt j x (not_le.1 h)]; rfl

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma sset_map_comp {X : SSet.{0}} {a b c : SimplexCategoryᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) (x : X.obj a) :
    X.map g (X.map f x) = X.map (f ≫ g) x := by
  rw [X.map_comp]; rfl

private lemma sset_map_id {X : SSet.{0}} {a : SimplexCategoryᵒᵖ} (x : X.obj a) :
    X.map (𝟙 a) x = x := by
  rw [X.map_id]; rfl

private lemma zmod2_eq_iff_add_eq_zero (a b : ZMod 2) : a = b ↔ a + b = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

/-! ### Section 1: `B2`, `altSimplex`, `barCocycle2`, and Exact Rigidity on `B2` -/

/-- The classifying simplicial set `B(ℤ/2)` of `ℤ/2`, matching the Book's `B 2`. -/
abbrev B2 : SSet.{0} := nerve (SingleObj (Multiplicative (ZMod 2)))

/-- The canonical basepoint vertex of `B2`. -/
abbrev b2 : B2 _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star (Multiplicative (ZMod 2)))

/-- Scalar multiplication of a mod-2 cocycle by `a : ZMod 2`. -/
def smulCocycle {X : SSet.{0}} {n : ℕ} (a : ZMod 2) (c : X ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    X ⟶ (cocycles (ZMod 2) n : SSet.{0}) :=
  if a = 1 then c else zeroCocycle X n

lemma smulCocycle_app_val {X : SSet.{0}} {n : ℕ} (a : ZMod 2)
    (c : X ⟶ (cocycles (ZMod 2) n : SSet.{0})) {k : SimplexCategory}
    (x : X.obj (op k)) (α : ⦋n⦌ ⟶ k) :
    ((smulCocycle a c).app (op k) x).1.1 α = a * (c.app (op k) x).1.1 α := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · have h01 : (0 : ZMod 2) ≠ 1 := by decide
    simp only [smulCocycle, ite_eq_right h01, zero_mul]; rfl
  · simp only [smulCocycle, ↓reduceIte, one_mul]

lemma smulCocycle_zero {X : SSet.{0}} {n : ℕ} (c : X ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    smulCocycle 0 c = zeroCocycle X n := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  simp [smulCocycle, h01]

lemma smulCocycle_one {X : SSet.{0}} {n : ℕ} (c : X ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    smulCocycle 1 c = c := by
  simp [smulCocycle]

lemma comp_smulCocycle {X Y : SSet.{0}} {n : ℕ} (f : X ⟶ Y) (a : ZMod 2)
    (c : Y ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    f ≫ smulCocycle a c = smulCocycle a (f ≫ c) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · rw [smulCocycle_zero, smulCocycle_zero]
    refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext; rfl
  · rw [smulCocycle_one, smulCocycle_one]

lemma smulCocycle_comp_steenrodSq {X : SSet.{0}} {n : ℕ} (a : ZMod 2) (i : ℕ)
    (c : X ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    smulCocycle a c ≫ steenrodSq i n = smulCocycle a (c ≫ steenrodSq i n) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · rw [smulCocycle_zero, smulCocycle_zero]
    refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    obtain ⟨k⟩ := k
    apply Subtype.ext; apply Subtype.ext; funext β
    change steenrodSqFun i n 0 β = 0
    unfold steenrodSqFun
    split_ifs with h
    · unfold cupKFun
      refine Finset.sum_eq_zero fun I _ ↦ ?_
      split_ifs <;> simp
    · rfl
  · rw [smulCocycle_one, smulCocycle_one]

/-- The `i`-th consecutive edge label in `ZMod 2` of an `m`-simplex of `B2`. -/
def edgeLabel {m : ℕ} (x : B2 _⦋m⦌) (i : Fin m) : ZMod 2 :=
  Multiplicative.toAdd (x.map (homOfLE (Fin.castSucc_le_succ i)))

lemma singleObj_comp_toAdd {u v w : SingleObj (Multiplicative (ZMod 2))} (g : u ⟶ v) (h : v ⟶ w) :
    Multiplicative.toAdd (g ≫ h) = Multiplicative.toAdd g + Multiplicative.toAdd h := by
  cases u; cases v; cases w
  let g' : Multiplicative (ZMod 2) := g
  let h' : Multiplicative (ZMod 2) := h
  change Multiplicative.toAdd (h' * g') = Multiplicative.toAdd g' + Multiplicative.toAdd h'
  rw [toAdd_mul, add_comm]

lemma singleObj_id_toAdd {u : SingleObj (Multiplicative (ZMod 2))} :
    Multiplicative.toAdd (𝟙 u) = (0 : ZMod 2) := by
  cases u; rfl

lemma b2_map_eq_sum_edgeLabel {m : ℕ} (x : B2 _⦋m⦌) {a b : Fin (m + 1)} (hab : a ≤ b) :
    Multiplicative.toAdd (x.map (homOfLE hab)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ a.1 ≤ i.1 ∧ i.1 < b.1), edgeLabel x i := by
  obtain ⟨d, hd⟩ : ∃ d, b.1 = a.1 + d := ⟨b.1 - a.1, by omega⟩
  induction d generalizing b with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    subst heq
    have hEmpty : Finset.univ.filter (fun i : Fin m ↦ a.1 ≤ i.1 ∧ i.1 < a.1) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [hEmpty, Finset.sum_empty]
    have h1 : homOfLE hab = 𝟙 a := rfl
    rw [h1, x.map_id]; exact singleObj_id_toAdd
  | succ d ih =>
    let b' : Fin (m + 1) := ⟨a.1 + d, by omega⟩
    have hab' : a ≤ b' := by change a.1 ≤ a.1 + d; omega
    have hb'b : b' ≤ b := by change a.1 + d ≤ b.1; omega
    have hcomp : homOfLE hab = homOfLE hab' ≫ homOfLE hb'b := rfl
    rw [hcomp, x.map_comp]
    have hCompAdd := singleObj_comp_toAdd (x.map (homOfLE hab')) (x.map (homOfLE hb'b))
    erw [hCompAdd, ih hab' rfl]
    let lastIdx : Fin m := ⟨a.1 + d, by omega⟩
    have hEdge : Multiplicative.toAdd (x.map (homOfLE hb'b)) = edgeLabel x lastIdx := by
      have h2 : lastIdx.succ = b := Fin.ext (by dsimp [lastIdx]; omega)
      exact (show ∀ (c : Fin (m + 1)) (h : b' ≤ c), lastIdx.succ = c →
          Multiplicative.toAdd (x.map (homOfLE h)) = edgeLabel x lastIdx from by
        rintro _ _ rfl
        rfl) b hb'b h2
    rw [hEdge]
    have hSplit :
        Finset.univ.filter (fun i : Fin m ↦ a.1 ≤ i.1 ∧ i.1 < b.1) =
        insert lastIdx (Finset.univ.filter (fun i : Fin m ↦ a.1 ≤ i.1 ∧ i.1 < b'.1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, lastIdx, b']
      omega
    have hNotMem : lastIdx ∉ Finset.univ.filter (fun i : Fin m ↦ a.1 ≤ i.1 ∧ i.1 < b'.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lastIdx, b']; omega
    rw [hSplit, Finset.sum_insert hNotMem, add_comm]

lemma b2_ext {m : ℕ} {x y : B2 _⦋m⦌} (h : ∀ i : Fin m, edgeLabel x i = edgeLabel y i) :
    x = y := by
  refine CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _) (fun a b f ↦ ?_)
  have hab : a ≤ b := leOfHom f
  have hf : f = homOfLE hab := Subsingleton.elim _ _
  subst hf
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  apply Multiplicative.toAdd.injective
  rw [b2_map_eq_sum_edgeLabel x hab, b2_map_eq_sum_edgeLabel y hab]
  exact Finset.sum_congr rfl fun i _ ↦ h i

lemma b2_map_map_toAdd {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) (x : B2 _⦋m⦌)
    {a b : Fin (n + 1)} (hab : a ≤ b) :
    Multiplicative.toAdd ((B2.map α.op x).map (homOfLE hab)) =
      Multiplicative.toAdd (x.map (homOfLE (α.toOrderHom.monotone hab))) := rfl

lemma b2_map_edgeLabel {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) (x : B2 _⦋m⦌) (i : Fin n) :
    edgeLabel (B2.map α.op x) i =
      Multiplicative.toAdd (x.map (homOfLE (α.toOrderHom.monotone (Fin.castSucc_le_succ i)))) := rfl

/-- The unique nondegenerate `n`-simplex of `B2`: all consecutive edges carry `1 ∈ ℤ/2`. -/
def altSimplex (n : ℕ) : B2 _⦋n⦌ where
  obj _ := SingleObj.star (Multiplicative (ZMod 2))
  map {a b} _ := Multiplicative.ofAdd (((b.1 - a.1 : ℕ) : ZMod 2))
  map_id a := by rw [SingleObj.id_as_one]; simp
  map_comp {a b c} f g := by
    have hab : a.1 ≤ b.1 := leOfHom f
    have hbc : b.1 ≤ c.1 := leOfHom g
    change Multiplicative.ofAdd (((c.1 - a.1 : ℕ) : ZMod 2)) =
      Multiplicative.ofAdd (((c.1 - b.1 : ℕ) : ZMod 2)) *
        Multiplicative.ofAdd (((b.1 - a.1 : ℕ) : ZMod 2))
    rw [← ofAdd_add, ← Nat.cast_add, show c.1 - b.1 + (b.1 - a.1) = c.1 - a.1 by omega]

lemma altSimplex_map_toAdd (n : ℕ) {a b : Fin (n + 1)} (hab : a ≤ b) :
    Multiplicative.toAdd ((altSimplex n).map (homOfLE hab)) = ((b.1 - a.1 : ℕ) : ZMod 2) := rfl

lemma altSimplex_edgeLabel (n : ℕ) (i : Fin n) : edgeLabel (altSimplex n) i = 1 := by
  change (((i.succ.1 - i.castSucc.1 : ℕ) : ZMod 2)) = 1
  simp

lemma eq_altSimplex_of_edgeLabel_eq_one {n : ℕ} (y : B2 _⦋n⦌)
    (h : ∀ i : Fin n, edgeLabel y i = 1) : y = altSimplex n :=
  b2_ext fun i ↦ (h i).trans (altSimplex_edgeLabel n i).symm

/-- Any `n`-simplex of `B2` with a zero edge at `i : Fin n` is degenerate along `σ i`. -/
lemma b2_degenerate_of_edgeLabel_zero {n : ℕ} (y : B2 _⦋n + 1⦌) (i : Fin (n + 1))
    (hi : edgeLabel y i = 0) :
    B2.map (SimplexCategory.σ i).op (B2.map (SimplexCategory.δ i.succ).op y) = y := by
  refine b2_ext fun j ↦ ?_
  rw [sset_map_comp, ← op_comp, b2_map_edgeLabel]
  let g : ⦋n + 1⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.σ i ≫ SimplexCategory.δ i.succ
  have hg : ∀ v : Fin (n + 2),
      g.toOrderHom v = if v.1 = i.1 + 1 then i.castSucc else v := by
    intro v
    apply Fin.ext
    change ((SimplexCategory.δ i.succ).toOrderHom ((SimplexCategory.σ i).toOrderHom v)).1 = _
    rw [delta_val, sigma_val]
    split_ifs <;> first | rfl | (dsimp only [Fin.val_castSucc, Fin.val_succ] at *; omega)
  by_cases hj : j = i
  · subst hj
    have h0 : g.toOrderHom j.castSucc = j.castSucc := by
      rw [hg]; rw [ite_eq_right (by dsimp only [Fin.val_castSucc]; omega)]
    have h1 : g.toOrderHom j.succ = j.castSucc := by
      rw [hg]; rw [ite_eq_left (by dsimp only [Fin.val_succ])]
    have hId : ∀ {u v : Fin (n + 2)} (huv : u ≤ v), u = v →
        Multiplicative.toAdd (y.map (homOfLE huv)) = 0 := by
      intro u v huv heq; subst heq
      have : homOfLE huv = 𝟙 u := rfl
      rw [this, y.map_id]; exact singleObj_id_toAdd
    change Multiplicative.toAdd (y.map (homOfLE (g.toOrderHom.monotone (Fin.castSucc_le_succ j)))) =
      edgeLabel y j
    rw [hId _ (h0.trans h1.symm), hi]
  · by_cases hj' : j.1 = i.1 + 1
    · have h0 : g.toOrderHom j.castSucc = i.castSucc := by
        rw [hg]; rw [ite_eq_left (by dsimp only [Fin.val_castSucc]; exact hj')]
      have h1 : g.toOrderHom j.succ = j.succ := by
        rw [hg]; rw [ite_eq_right (by dsimp only [Fin.val_succ]; omega)]
      change Multiplicative.toAdd (y.map (homOfLE (g.toOrderHom.monotone (Fin.castSucc_le_succ j)))) =
        edgeLabel y j
      rw [b2_map_eq_sum_edgeLabel y]
      have hSet :
          Finset.univ.filter (fun k : Fin (n + 1) ↦
            (g.toOrderHom j.castSucc).1 ≤ k.1 ∧ k.1 < (g.toOrderHom j.succ).1) = {i, j} := by
        rw [h0, h1]
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        change i.1 ≤ k.1 ∧ k.1 < j.1 + 1 ↔ k.1 = i.1 ∨ k.1 = j.1
        omega
      rw [hSet, Finset.sum_pair (Ne.symm hj), hi, zero_add]
    · have h0 : g.toOrderHom j.castSucc = j.castSucc := by
        rw [hg]; rw [ite_eq_right (by dsimp only [Fin.val_castSucc]; exact hj')]
      have h1 : g.toOrderHom j.succ = j.succ := by
        rw [hg]; rw [ite_eq_right (by dsimp only [Fin.val_succ]; intro h; exact hj (Fin.ext (by omega)))]
      change Multiplicative.toAdd (y.map (homOfLE (g.toOrderHom.monotone (Fin.castSucc_le_succ j)))) =
        edgeLabel y j
      rw [b2_map_eq_sum_edgeLabel y]
      have hSet :
          Finset.univ.filter (fun k : Fin (n + 1) ↦
            (g.toOrderHom j.castSucc).1 ≤ k.1 ∧ k.1 < (g.toOrderHom j.succ).1) = {j} := by
        rw [h0, h1]
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        change j.1 ≤ k.1 ∧ k.1 < j.1 + 1 ↔ k.1 = j.1
        omega
      rw [hSet, Finset.sum_singleton]

/-- Product of all consecutive edge labels of an `n`-simplex of `B2` (equals `1` iff it is
`altSimplex n`). -/
def barEval {n : ℕ} (y : B2 _⦋n⦌) : ZMod 2 :=
  ∏ i : Fin n, edgeLabel y i

lemma barEval_altSimplex (n : ℕ) : barEval (altSimplex n) = 1 := by
  unfold barEval
  simp [altSimplex_edgeLabel]

lemma barEval_eq_zero_of_edgeLabel_zero {n : ℕ} (y : B2 _⦋n⦌) {i : Fin n}
    (hi : edgeLabel y i = 0) : barEval y = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) hi

lemma barEval_eq_one_iff {n : ℕ} (y : B2 _⦋n⦌) : barEval y = 1 ↔ y = altSimplex n := by
  constructor
  · intro h
    refine eq_altSimplex_of_edgeLabel_eq_one y fun i ↦ ?_
    rcases zmod2_eq_zero_or_one (edgeLabel y i) with h0 | h1
    · rw [barEval_eq_zero_of_edgeLabel_zero y h0] at h
      exact absurd h (by decide)
    · exact h1
  · rintro rfl; exact barEval_altSimplex n

lemma barEval_face_δ {n : ℕ} (y : B2 _⦋n + 1⦌) (j : Fin (n + 2)) :
    barEval (B2.map (SimplexCategory.δ j).op y) =
      if h0 : j.1 = 0 then
        ∏ i ∈ Finset.univ.erase (0 : Fin (n + 1)), edgeLabel y i
      else if hl : j.1 = n + 1 then
        ∏ i ∈ Finset.univ.erase (Fin.last n), edgeLabel y i
      else
        (∏ i ∈ Finset.univ.erase ⟨j.1, by omega⟩, edgeLabel y i) +
        (∏ i ∈ Finset.univ.erase ⟨j.1 - 1, by omega⟩, edgeLabel y i) := by
  unfold barEval
  by_cases h0 : j.1 = 0
  · rw [dite_eq_left h0]
    have hj : j = 0 := Fin.ext h0
    subst hj
    refine Finset.prod_bij (fun i _ ↦ i.succ)
      (fun i _ ↦ Finset.mem_erase.2 ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
      (fun k hk ↦ by
        have hk0 : k ≠ 0 := (Finset.mem_erase.1 hk).1
        exact ⟨k.pred hk0, Finset.mem_univ _, Fin.succ_pred k hk0⟩)
      (fun i _ ↦ by
        rw [b2_map_edgeLabel]
        have h1 : (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i.castSucc = i.succ.castSucc :=
          Fin.ext (by simp [SimplexCategory.δ, Fin.succAbove])
        have h2 : (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i.succ = i.succ.succ :=
          Fin.ext (by simp [SimplexCategory.δ, Fin.succAbove])
        rw [b2_map_eq_sum_edgeLabel y]
        have hSet :
            Finset.univ.filter (fun k : Fin (n + 1) ↦
              ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i.castSucc).1 ≤ k.1 ∧
              k.1 < ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i.succ).1) = {i.succ} := by
          rw [h1, h2]
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          change i.1 + 1 ≤ k.1 ∧ k.1 < i.1 + 2 ↔ k.1 = i.1 + 1
          omega
        rw [hSet, Finset.sum_singleton])
  · rw [dite_eq_right h0]
    by_cases hl : j.1 = n + 1
    · rw [dite_eq_left hl]
      have hj : j = Fin.last (n + 1) := Fin.ext hl
      subst hj
      refine Finset.prod_bij (fun i _ ↦ i.castSucc)
        (fun i _ ↦ Finset.mem_erase.2 ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
        (fun k hk ↦ by
          have hkl : k ≠ Fin.last n := (Finset.mem_erase.1 hk).1
          exact ⟨k.castPred hkl, Finset.mem_univ _, Fin.castSucc_castPred k hkl⟩)
        (fun i _ ↦ by
          rw [b2_map_edgeLabel]
          have h1 : (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom i.castSucc =
              i.castSucc.castSucc :=
            Fin.ext (by simp [SimplexCategory.δ, Fin.succAbove, Fin.lt_last_iff_ne_last])
          have h2 : (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom i.succ =
              i.castSucc.succ :=
            Fin.ext (by simp [SimplexCategory.δ, Fin.succAbove, Fin.lt_last_iff_ne_last])
          rw [b2_map_eq_sum_edgeLabel y]
          have hSet :
              Finset.univ.filter (fun k : Fin (n + 1) ↦
                ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom i.castSucc).1 ≤ k.1 ∧
                k.1 < ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom i.succ).1) =
              {i.castSucc} := by
            rw [h1, h2]
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
            change i.1 ≤ k.1 ∧ k.1 < i.1 + 1 ↔ k.1 = i.1
            omega
          rw [hSet, Finset.sum_singleton])
    · rw [dite_eq_right hl]
      let p : Fin n := ⟨j.1 - 1, by omega⟩
      let e₁ : Fin (n + 1) := ⟨j.1 - 1, by omega⟩
      let e₂ : Fin (n + 1) := ⟨j.1, by omega⟩
      have he12 : e₁ ≠ e₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [e₁, e₂] at this; omega
      have hpVal : edgeLabel (B2.map (SimplexCategory.δ j).op y) p =
          edgeLabel y e₁ + edgeLabel y e₂ := by
        rw [b2_map_edgeLabel, b2_map_eq_sum_edgeLabel y]
        have h1 : ((SimplexCategory.δ j).toOrderHom p.castSucc).1 = j.1 - 1 := by
          rw [delta_val]; dsimp [p]; rw [ite_eq_left (by omega)]
        have h2 : ((SimplexCategory.δ j).toOrderHom p.succ).1 = j.1 + 1 := by
          rw [delta_val]; dsimp [p]; rw [ite_eq_right (by omega)]; omega
        have hSet :
            Finset.univ.filter (fun k : Fin (n + 1) ↦
              ((SimplexCategory.δ j).toOrderHom p.castSucc).1 ≤ k.1 ∧
              k.1 < ((SimplexCategory.δ j).toOrderHom p.succ).1) = {e₁, e₂} := by
          rw [h1, h2]
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, e₁, e₂]
          omega
        rw [hSet, Finset.sum_pair he12]
      have hRest :
          ∏ i ∈ Finset.univ.erase p, edgeLabel (B2.map (SimplexCategory.δ j).op y) i =
          ∏ k ∈ (Finset.univ.erase e₁).erase e₂, edgeLabel y k := by
        have hp_val : p.1 = j.1 - 1 := rfl
        have he1_val : e₁.1 = j.1 - 1 := rfl
        have he2_val : e₂.1 = j.1 := rfl
        refine Finset.prod_bij
          (fun i _ ↦ if i.1 < p.1 then i.castSucc else i.succ)
          (fun i hi ↦ by
            have hne : i ≠ p := (Finset.mem_erase.1 hi).1
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            split_ifs with hlt
            · constructor <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)
            · have : i.1 ≠ j.1 - 1 := fun h ↦ hne (Fin.ext h)
              constructor <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega))
          (fun i₁ hi₁ i₂ hi₂ hEq ↦ by
            have h1 := (Finset.mem_erase.1 hi₁).1
            have h2 := (Finset.mem_erase.1 hi₂).1
            have hv := congrArg Fin.val hEq
            split_ifs at hv with hlt1 hlt2 hlt2
            · exact Fin.ext hv
            · exfalso; dsimp at hv; omega
            · exfalso; dsimp at hv; omega
            · exact Fin.ext (by dsimp at hv; omega))
          (fun k hk ↦ by
            have hk2 : k ≠ e₂ := (Finset.mem_erase.1 hk).1
            have hk1 : k ≠ e₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
            by_cases hlt : k.1 < p.1
            · refine ⟨⟨k.1, by omega⟩, Finset.mem_erase.2 ⟨fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩, ?_⟩
              simp [hlt]
            · have hkgt : j.1 < k.1 := by
                have hne1 : k.1 ≠ j.1 - 1 := fun h ↦ hk1 (Fin.ext h)
                have hne2 : k.1 ≠ j.1 := fun h ↦ hk2 (Fin.ext h)
                omega
              refine ⟨⟨k.1 - 1, by omega⟩, Finset.mem_erase.2 ⟨fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩, ?_⟩
              have hnot : ¬ (k.1 - 1 < p.1) := by omega
              simp only [hnot, ↓reduceIte]
              exact Fin.ext (by dsimp; omega))
          (fun i hi ↦ by
            have hne : i ≠ p := (Finset.mem_erase.1 hi).1
            rw [b2_map_edgeLabel, b2_map_eq_sum_edgeLabel y]
            by_cases hlt : i.1 < p.1
            · rw [ite_eq_left hlt]
              have h1 : ((SimplexCategory.δ j).toOrderHom i.castSucc).1 = i.1 := by
                rw [delta_val]; dsimp; rw [ite_eq_left (by omega)]
              have h2 : ((SimplexCategory.δ j).toOrderHom i.succ).1 = i.1 + 1 := by
                rw [delta_val]; dsimp; rw [ite_eq_left (by omega)]
              have hSet :
                  Finset.univ.filter (fun k : Fin (n + 1) ↦
                    ((SimplexCategory.δ j).toOrderHom i.castSucc).1 ≤ k.1 ∧
                    k.1 < ((SimplexCategory.δ j).toOrderHom i.succ).1) = {i.castSucc} := by
                rw [h1, h2]; ext k
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  Fin.ext_iff]
                change i.1 ≤ k.1 ∧ k.1 < i.1 + 1 ↔ k.1 = i.1; omega
              rw [hSet, Finset.sum_singleton]
            · rw [ite_eq_right hlt]
              have hgt : j.1 - 1 < i.1 := by
                have : i.1 ≠ j.1 - 1 := fun h ↦ hne (Fin.ext h)
                omega
              have h1 : ((SimplexCategory.δ j).toOrderHom i.castSucc).1 = i.1 + 1 := by
                rw [delta_val]; dsimp; rw [ite_eq_right (by omega)]
              have h2 : ((SimplexCategory.δ j).toOrderHom i.succ).1 = i.1 + 2 := by
                rw [delta_val]; dsimp; rw [ite_eq_right (by omega)]
              have hSet :
                  Finset.univ.filter (fun k : Fin (n + 1) ↦
                    ((SimplexCategory.δ j).toOrderHom i.castSucc).1 ≤ k.1 ∧
                    k.1 < ((SimplexCategory.δ j).toOrderHom i.succ).1) = {i.succ} := by
                rw [h1, h2]; ext k
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  Fin.ext_iff]
                change i.1 + 1 ≤ k.1 ∧ k.1 < i.1 + 2 ↔ k.1 = i.1 + 1; omega
              rw [hSet, Finset.sum_singleton])
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), hpVal, hRest, add_mul]
      have hA : edgeLabel y e₁ * ∏ k ∈ (Finset.univ.erase e₁).erase e₂, edgeLabel y k =
          ∏ k ∈ Finset.univ.erase e₂, edgeLabel y k := by
        rw [Finset.erase_right_comm]
        exact Finset.mul_prod_erase (Finset.univ.erase e₂) (edgeLabel y)
          (Finset.mem_erase.2 ⟨he12, Finset.mem_univ _⟩)
      have hB : edgeLabel y e₂ * ∏ k ∈ (Finset.univ.erase e₁).erase e₂, edgeLabel y k =
          ∏ k ∈ Finset.univ.erase e₁, edgeLabel y k :=
        Finset.mul_prod_erase (Finset.univ.erase e₁) (edgeLabel y)
          (Finset.mem_erase.2 ⟨he12.symm, Finset.mem_univ _⟩)
      rw [hA, hB]

/-- The canonical mod-2 `n`-cocycle `τ_n : B2 ⟶ K(ℤ/2, n)`, evaluating to `1` on `altSimplex n`
and `0` on all degenerate `n`-simplices. -/
def barCocycle2 (n : ℕ) : B2 ⟶ (cocycles (ZMod 2) n : SSet.{0}) where
  app k := TypeCat.ofHom fun x ↦
    ⟨⟨fun α ↦ barEval (B2.map α.op x), by
      intro α hα
      have hNotInj : ¬ Function.Injective α.toOrderHom := fun hInj ↦
        hα (SimplexCategory.mono_iff_injective.2 hInj)
      have hAdj : ∃ i : Fin n, α.toOrderHom i.castSucc = α.toOrderHom i.succ := by
        by_contra hNo; push Not at hNo
        apply hNotInj
        intro a b hab
        by_contra hne
        have ha : a.1 < n + 1 := a.2
        have hb : b.1 < n + 1 := b.2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · let i : Fin n := ⟨a.1, by change a.1 < b.1 at hlt; omega⟩
          have h1 := α.toOrderHom.monotone (show a ≤ i.succ from by change a.1 ≤ a.1 + 1; omega)
          have h2 := α.toOrderHom.monotone (show i.succ ≤ b from by change a.1 + 1 ≤ b.1; change a.1 < b.1 at hlt; omega)
          exact hNo i (le_antisymm h1 (hab ▸ h2))
        · let i : Fin n := ⟨b.1, by change b.1 < a.1 at hgt; omega⟩
          have h1 := α.toOrderHom.monotone (show b ≤ i.succ from by change b.1 ≤ b.1 + 1; omega)
          have h2 := α.toOrderHom.monotone (show i.succ ≤ a from by change b.1 + 1 ≤ a.1; change b.1 < a.1 at hgt; omega)
          exact hNo i (le_antisymm h1 (hab.symm ▸ h2))
      obtain ⟨i, hi⟩ := hAdj
      refine barEval_eq_zero_of_edgeLabel_zero (B2.map α.op x) (i := i) ?_
      rw [b2_map_edgeLabel]
      have hId : ∀ {u v : Fin (k.unop.len + 1)} (huv : u ≤ v), u = v →
          Multiplicative.toAdd (x.map (homOfLE huv)) = 0 := by
        intro u v huv heq; subst heq
        have : homOfLE huv = 𝟙 u := rfl
        rw [this, x.map_id]; exact singleObj_id_toAdd
      exact hId _ hi⟩, by
      funext β
      rw [cobdry_zmod2_apply]
      let y : B2 _⦋n + 1⦌ := B2.map β.op x
      have hStep : ∀ j : Fin (n + 2),
          barEval (B2.map (SimplexCategory.δ j ≫ β).op x) =
            barEval (B2.map (SimplexCategory.δ j).op y) := fun j ↦ by
        rw [op_comp, ← sset_map_comp]
      simp_rw [hStep, barEval_face_δ y]
      -- Telescoping sum in `ZMod 2`: every `P_k := ∏_{i ≠ k} edgeLabel y i` appears twice!
      let P : Fin (n + 1) → ZMod 2 := fun k ↦ ∏ i ∈ Finset.univ.erase k, edgeLabel y i
      have hSum :
          (∑ j : Fin (n + 2),
            if h0 : j.1 = 0 then P 0
            else if hl : j.1 = n + 1 then P (Fin.last n)
            else P ⟨j.1, by omega⟩ + P ⟨j.1 - 1, by omega⟩) =
          (∑ k : Fin (n + 1), P k) + (∑ k : Fin (n + 1), P k) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, ↓reduceDIte]
        have hTail :
            (∑ j : Fin (n + 1),
              if h0 : j.succ.1 = 0 then P 0
              else if hl : j.succ.1 = n + 1 then P (Fin.last n)
              else P ⟨j.succ.1, by omega⟩ + P ⟨j.succ.1 - 1, by omega⟩) =
            P (Fin.last n) + ∑ j : Fin n, (P j.succ + P j.castSucc) := by
          rw [Fin.sum_univ_castSucc]
          have hLast : (if h0 : (Fin.last (n + 1)).1 = 0 then P 0
            else if hl : (Fin.last (n + 1)).1 = n + 1 then P (Fin.last n)
            else P ⟨(Fin.last (n + 1)).1, by omega⟩ + P ⟨(Fin.last (n + 1)).1 - 1, by omega⟩) =
            P (Fin.last n) := by
            simp
          have hInit :
              (∑ j : Fin n,
                if h0 : j.castSucc.succ.1 = 0 then P 0
                else if hl : j.castSucc.succ.1 = n + 1 then P (Fin.last n)
                else P ⟨j.castSucc.succ.1, by omega⟩ + P ⟨j.castSucc.succ.1 - 1, by omega⟩) =
              ∑ j : Fin n, (P j.succ + P j.castSucc) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hne0 : j.castSucc.succ.1 ≠ 0 := by change j.1 + 1 ≠ 0; omega
            have hnel : j.castSucc.succ.1 ≠ n + 1 := by change j.1 + 1 ≠ n + 1; omega
            rw [dite_eq_right hne0, dite_eq_right hnel]
            rfl
          change (∑ j : Fin n, _) + (if h0 : (Fin.last (n + 1)).1 = 0 then P 0
            else if hl : (Fin.last (n + 1)).1 = n + 1 then P (Fin.last n)
            else P ⟨(Fin.last (n + 1)).1, by omega⟩ + P ⟨(Fin.last (n + 1)).1 - 1, by omega⟩) = _
          rw [hInit, hLast, add_comm]
        rw [hTail, Finset.sum_add_distrib]
        have h1 : P 0 + ∑ j : Fin n, P j.succ = ∑ k : Fin (n + 1), P k :=
          (Fin.sum_univ_succ P).symm
        have h2 : (∑ j : Fin n, P j.castSucc) + P (Fin.last n) = ∑ k : Fin (n + 1), P k :=
          (Fin.sum_univ_castSucc P).symm
        calc P 0 + (P (Fin.last n) + (∑ j : Fin n, P j.succ + ∑ j : Fin n, P j.castSucc))
            = (P 0 + ∑ j : Fin n, P j.succ) + ((∑ j : Fin n, P j.castSucc) + P (Fin.last n)) := by ac_rfl
          _ = (∑ k : Fin (n + 1), P k) + (∑ k : Fin (n + 1), P k) := by rw [h1, h2]
      change (∑ j : Fin (n + 2),
        if h0 : j.1 = 0 then P 0
        else if hl : j.1 = n + 1 then P (Fin.last n)
        else P ⟨j.1, by omega⟩ + P ⟨j.1 - 1, by omega⟩) = 0
      rw [hSum, zmod2_add_self]⟩
  naturality _ _ f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    apply Subtype.ext; apply Subtype.ext; funext α
    change barEval (B2.map α.op (B2.map f x)) = barEval (B2.map (α ≫ f.unop).op x)
    rw [op_comp, ← sset_map_comp]; rfl

lemma barCocycle2_app_val (n : ℕ) {k : SimplexCategory} (x : B2.obj (op k)) (α : ⦋n⦌ ⟶ k) :
    ((barCocycle2 n).app (op k) x).1.1 α = barEval (B2.map α.op x) := rfl

/-- Evaluate an `n`-cocycle on `B2` on the unique nondegenerate `n`-simplex `altSimplex n`. -/
def evalAlt {n : ℕ} (c : B2 ⟶ (cocycles (ZMod 2) n : SSet.{0})) : ZMod 2 :=
  (c.app (op ⦋n⦌) (altSimplex n)).1.1 (𝟙 ⦋n⦌)

lemma evalAlt_barCocycle2 (n : ℕ) : evalAlt (barCocycle2 n) = 1 := by
  unfold evalAlt
  rw [barCocycle2_app_val, op_id, sset_map_id, barEval_altSimplex]

lemma evalAlt_zeroCocycle (n : ℕ) : evalAlt (zeroCocycle B2 n) = 0 := rfl

lemma evalAlt_addCocycles {n : ℕ} (c₁ c₂ : B2 ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    evalAlt (addCocycles c₁ c₂) = evalAlt c₁ + evalAlt c₂ := rfl

lemma evalAlt_smulCocycle {n : ℕ} (a : ZMod 2) (c : B2 ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    evalAlt (smulCocycle a c) = a * evalAlt c :=
  smulCocycle_app_val a c (altSimplex n) (𝟙 ⦋n⦌)

/-- **Strict Cocycle Rigidity on `B2`:** Every normalized `n`-cocycle `c : B2 ⟶ K(ℤ/2, n)` equals
`smulCocycle (evalAlt c) (barCocycle2 n)` **strictly on the nose**. -/
theorem cocycle_eq_smul_barCocycle2 {n : ℕ} (c : B2 ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    c = smulCocycle (evalAlt c) (barCocycle2 n) := by
  refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  obtain ⟨k⟩ := k
  apply Subtype.ext; apply Subtype.ext; funext α
  rw [smulCocycle_app_val, barCocycle2_app_val]
  have hnat := congrArg (fun z ↦ z.1.1 (𝟙 ⦋n⦌))
    (ConcreteCategory.congr_hom (c.naturality α.op) x)
  simp only [ConcreteCategory.comp_apply] at hnat
  have hL : (c.app (op k) x).1.1 α = (c.app (op ⦋n⦌) (B2.map α.op x)).1.1 (𝟙 ⦋n⦌) := by
    have h1 : ((cocycles (ZMod 2) n : SSet.{0}).map α.op (c.app (op k) x)).1.1 (𝟙 ⦋n⦌) =
        (c.app (op k) x).1.1 α := by
      change (c.app (op k) x).1.1 (𝟙 ⦋n⦌ ≫ α) = _; rw [Category.id_comp]
    exact h1.symm.trans hnat.symm
  rw [hL]
  set y : B2 _⦋n⦌ := B2.map α.op x
  by_cases hAll : ∀ i : Fin n, edgeLabel y i = 1
  · have hy : y = altSimplex n := eq_altSimplex_of_edgeLabel_eq_one y hAll
    rw [hy, barEval_altSimplex, mul_one]; rfl
  · push Not at hAll
    obtain ⟨i, hi⟩ := hAll
    have hi0 : edgeLabel y i = 0 := by
      rcases zmod2_eq_zero_or_one (edgeLabel y i) with h0 | h1
      · exact h0
      · exact absurd h1 hi
    rw [barEval_eq_zero_of_edgeLabel_zero y hi0, mul_zero]
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      have hdeg := b2_degenerate_of_edgeLabel_zero y i hi0
      change (c.app (op ⦋m + 1⦌) y).1.1 (𝟙 ⦋m + 1⦌) = 0
      rw [← hdeg]
      have hnat2 := congrArg (fun z ↦ z.1.1 (𝟙 ⦋m + 1⦌))
        (ConcreteCategory.congr_hom (c.naturality (SimplexCategory.σ i).op)
          (B2.map (SimplexCategory.δ i.succ).op y))
      simp only [ConcreteCategory.comp_apply] at hnat2
      rw [hnat2]
      change (c.app (op ⦋m⦌) _).1.1 (𝟙 ⦋m + 1⦌ ≫ SimplexCategory.σ i) = 0
      rw [Category.id_comp]
      exact (c.app (op ⦋m⦌) _).1.2 (SimplexCategory.σ i) fun hm ↦ by
        have := SimplexCategory.len_le_of_mono (SimplexCategory.σ i)
        change m + 1 ≤ m at this; omega

/-- Strict cup-0 ring structure on `B2`: `τ_p ⌣₀ τ_q = τ_{p + q}` strictly on the nose. -/
theorem barCocycle2_cup0 (p q : ℕ) :
    cupKCocycles (barCocycle2 p) (barCocycle2 q) = barCocycle2 (p + q) := by
  have heval : evalAlt (cupKCocycles (barCocycle2 p) (barCocycle2 q)) = 1 := by
    unfold evalAlt cupKCocycles
    change cupKFun (p := p) (q := q) (k := 0) (N := p + q) rfl _ _ (𝟙 ⦋p + q⦌) = 1
    rw [cupKFun_zero_eq_awCup, Category.comp_id, Category.comp_id,
      barCocycle2_app_val, barCocycle2_app_val]
    have hF : B2.map (frontFace p q).op (altSimplex (p + q)) = altSimplex p := by
      refine eq_altSimplex_of_edgeLabel_eq_one _ fun i ↦ ?_
      rw [b2_map_edgeLabel, altSimplex_map_toAdd]
      change (((i.1 + 1) - i.1 : ℕ) : ZMod 2) = 1; simp
    have hB : B2.map (backFace p q).op (altSimplex (p + q)) = altSimplex q := by
      refine eq_altSimplex_of_edgeLabel_eq_one _ fun i ↦ ?_
      rw [b2_map_edgeLabel, altSimplex_map_toAdd]
      change (((p + (i.1 + 1)) - (p + i.1) : ℕ) : ZMod 2) = 1
      rw [show p + (i.1 + 1) - (p + i.1) = 1 by omega]; simp
    rw [hF, hB, barEval_altSimplex, barEval_altSimplex, mul_one]
  rw [cocycle_eq_smul_barCocycle2 (cupKCocycles (barCocycle2 p) (barCocycle2 q)), heval,
    smulCocycle_one]

/-- The step morphism `⦋n + 1⦌ ⟶ ⦋1⦌` sending `v ≤ k` to `0` and `v > k` to `1`. -/
private def stepHom (n : ℕ) (k : Fin (n + 1)) : ⦋n + 1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun v ↦ if v.1 ≤ k.1 then 0 else 1, fun a b hab ↦ by
    change a.1 ≤ b.1 at hab
    dsimp only
    split_ifs with h1 h2 h3
    · exact le_rfl
    · exact Fin.zero_le _
    · exfalso; omega
    · exact le_rfl⟩

/-- **Homotopy Invariance of `evalAlt`:** Any `SSet.Homotopy` between two `n`-cocycles on `B2`
preserves `evalAlt`. -/
theorem evalAlt_eq_of_homotopy {n : ℕ} {c₁ c₂ : B2 ⟶ (cocycles (ZMod 2) n : SSet.{0})}
    (H : SSet.Homotopy c₁ c₂) : evalAlt c₁ = evalAlt c₂ := by
  let h : B2 ⊗ (Δ[1] : SSet.{0}) ⟶ (cocycles (ZMod 2) n : SSet.{0}) := H.h
  let T : Fin (n + 1) → (B2 ⊗ (Δ[1] : SSet.{0})).obj (op ⦋n + 1⦌) :=
    fun k ↦ (B2.map (SimplexCategory.σ k).op (altSimplex n),
      stdSimplex.objEquiv.symm (stepHom n k))
  -- For each `k`, `cobdry (h (T k)) (𝟙) = 0`.
  have hCoc : ∀ k : Fin (n + 1),
      ∑ j : Fin (n + 2),
        (h.app (op ⦋n⦌) ((B2 ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ j).op (T k))).1.1
          (𝟙 ⦋n⦌) = 0 := by
    intro k
    have h0 := congrFun (h.app (op ⦋n + 1⦌) (T k)).2 (𝟙 ⦋n + 1⦌)
    rw [cobdry_zmod2_apply] at h0
    convert h0 using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnat := congrArg (fun z ↦ z.1.1 (𝟙 ⦋n⦌))
      (ConcreteCategory.congr_hom (h.naturality (SimplexCategory.δ j).op) (T k))
    simp only [ConcreteCategory.comp_apply] at hnat
    rw [hnat]
    change (h.app (op ⦋n + 1⦌) (T k)).1.1 (𝟙 ⦋n⦌ ≫ SimplexCategory.δ j) =
      (h.app (op ⦋n + 1⦌) (T k)).1.1 (SimplexCategory.δ j ≫ 𝟙 ⦋n + 1⦌)
    rw [Category.id_comp, Category.comp_id]
  -- Evaluate faces `δ j (T k)`.
  let F : Fin (n + 1) → Fin (n + 2) → ZMod 2 := fun k j ↦
    (h.app (op ⦋n⦌) ((B2 ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ j).op (T k))).1.1 (𝟙 ⦋n⦌)
  -- Interior faces `1 ≤ j ≤ n` with `j ≠ k` and `j ≠ k + 1` vanish by degeneracy!
  have hInteriorZero : ∀ (k : Fin (n + 1)) (j : Fin (n + 2)),
      1 ≤ j.1 → j.1 ≤ n → j.1 ≠ k.1 → j.1 ≠ k.1 + 1 → F k j = 0 := by
    intro k j hj1 hjn hne1 hne2
    cases n with
    | zero => omega
    | succ m =>
      let idx : Fin (m + 1) := ⟨j.1 - 1, by omega⟩
      let face : (B2 ⊗ (Δ[1] : SSet.{0})).obj (op ⦋m + 1⦌) :=
        (B2 ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ j).op (T k)
      have hdeg1 : edgeLabel face.1 idx = 0 := by
        change edgeLabel (B2.map (SimplexCategory.δ j).op
          (B2.map (SimplexCategory.σ k).op (altSimplex (m + 1)))) idx = 0
        rw [sset_map_comp, ← op_comp, b2_map_edgeLabel, altSimplex_map_toAdd]
        have hlo : ((SimplexCategory.δ j ≫ SimplexCategory.σ k).toOrderHom idx.castSucc).1 =
            if j.1 - 1 ≤ k.1 then j.1 - 1 else j.1 - 2 := by
          have hd : ((SimplexCategory.δ j).toOrderHom idx.castSucc).1 = j.1 - 1 := by
            rw [delta_val]; dsimp [idx]; rw [ite_eq_left (by omega)]
          change ((SimplexCategory.σ k).toOrderHom ((SimplexCategory.δ j).toOrderHom idx.castSucc)).1 = _
          rw [sigma_val, hd]
          split_ifs <;> omega
        have hhi : ((SimplexCategory.δ j ≫ SimplexCategory.σ k).toOrderHom idx.succ).1 =
            if j.1 - 1 ≤ k.1 then j.1 + 1 else j.1 := by
          have hd : ((SimplexCategory.δ j).toOrderHom idx.succ).1 = j.1 + 1 := by
            rw [delta_val]; dsimp [idx]; rw [ite_eq_right (by omega)]; omega
          change ((SimplexCategory.σ k).toOrderHom ((SimplexCategory.δ j).toOrderHom idx.succ)).1 = _
          rw [sigma_val, hd]
          split_ifs <;> omega
        change ((((SimplexCategory.δ j ≫ SimplexCategory.σ k).toOrderHom idx.succ).1 -
          ((SimplexCategory.δ j ≫ SimplexCategory.σ k).toOrderHom idx.castSucc).1 : ℕ) : ZMod 2) = 0
        rw [hlo, hhi]
        split_ifs with hle
        · rw [show j.1 + 1 - (j.1 - 1) = 2 by omega]; decide
        · rw [show j.1 - (j.1 - 2) = 2 by omega]; decide
      have hdeg2 : (SimplexCategory.δ j ≫ stepHom (m + 1) k).toOrderHom idx.castSucc =
          (SimplexCategory.δ j ≫ stepHom (m + 1) k).toOrderHom idx.succ := by
        have h1 : ((SimplexCategory.δ j).toOrderHom idx.castSucc).1 = j.1 - 1 := by
          rw [delta_val]; dsimp [idx]; rw [ite_eq_left (by omega)]
        have h2 : ((SimplexCategory.δ j).toOrderHom idx.succ).1 = j.1 + 1 := by
          rw [delta_val]; dsimp [idx]; rw [ite_eq_right (by omega)]; omega
        change (if ((SimplexCategory.δ j).toOrderHom idx.castSucc).1 ≤ k.1 then 0 else 1) =
          (if ((SimplexCategory.δ j).toOrderHom idx.succ).1 ≤ k.1 then 0 else 1)
        rw [h1, h2]
        by_cases hlt : j.1 + 1 ≤ k.1
        · rw [ite_eq_left (by omega), ite_eq_left hlt]
        · rw [ite_eq_right (by omega), ite_eq_right hlt]
      have hFaceEq : (B2 ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.σ idx).op
          ((B2 ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ idx.succ).op face) = face := by
        refine Prod.ext (b2_degenerate_of_edgeLabel_zero face.1 idx hdeg1) ?_
        apply stdSimplex.objEquiv.injective
        ext v
        change (((SimplexCategory.σ idx ≫ SimplexCategory.δ idx.succ) ≫
          (SimplexCategory.δ j ≫ stepHom (m + 1) k)).toOrderHom v).1 =
          ((SimplexCategory.δ j ≫ stepHom (m + 1) k).toOrderHom v).1
        let g : ⦋m + 1⦌ ⟶ ⦋m + 1⦌ := SimplexCategory.σ idx ≫ SimplexCategory.δ idx.succ
        have hg : g.toOrderHom v = if v.1 = idx.1 + 1 then idx.castSucc else v := by
          apply Fin.ext
          change ((SimplexCategory.δ idx.succ).toOrderHom ((SimplexCategory.σ idx).toOrderHom v)).1 = _
          rw [delta_val, sigma_val]
          split_ifs <;> first | rfl | (dsimp only [Fin.val_castSucc, Fin.val_succ] at *; omega)
        change ((SimplexCategory.δ j ≫ stepHom (m + 1) k).toOrderHom (g.toOrderHom v)).1 = _
        rw [hg]
        split_ifs with hv
        · have hv' : v = idx.succ := Fin.ext hv
          rw [hv', hdeg2]
        · rfl
      change (h.app (op ⦋m + 1⦌) face).1.1 (𝟙 ⦋m + 1⦌) = 0
      rw [← hFaceEq]
      have hnat := congrArg (fun z ↦ z.1.1 (𝟙 ⦋m + 1⦌))
        (ConcreteCategory.congr_hom (h.naturality (SimplexCategory.σ idx).op)
          ((B2 ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ idx.succ).op face))
      simp only [ConcreteCategory.comp_apply] at hnat
      rw [hnat]
      change (h.app (op ⦋m⦌) _).1.1 (𝟙 ⦋m + 1⦌ ≫ SimplexCategory.σ idx) = 0
      rw [Category.id_comp]
      exact (h.app (op ⦋m⦌) _).1.2 (SimplexCategory.σ idx) fun hm ↦ by
        have := SimplexCategory.len_le_of_mono (SimplexCategory.σ idx)
        change m + 1 ≤ m at this; omega
  -- Boundary cancellations: `F (k + 1) 0 = F k (n + 1)` and `F k (k + 1) = F (k + 1) (k + 1)`.
  have hMatchMid : ∀ k : Fin n, F k.castSucc k.castSucc.succ = F k.succ k.succ.castSucc := by
    intro k
    refine congrArg (fun u ↦ (h.app (op ⦋n⦌) u).1.1 (𝟙 ⦋n⦌)) (Prod.ext ?_ ?_)
    · change B2.map (SimplexCategory.δ k.castSucc.succ).op
          (B2.map (SimplexCategory.σ k.castSucc).op (altSimplex n)) =
        B2.map (SimplexCategory.δ k.succ.castSucc).op
          (B2.map (SimplexCategory.σ k.succ).op (altSimplex n))
      rw [sset_map_comp, sset_map_comp, ← op_comp, ← op_comp,
        SimplexCategory.δ_comp_σ_succ, SimplexCategory.δ_comp_σ_self]
    · apply stdSimplex.objEquiv.injective
      ext v
      change (if ((SimplexCategory.δ k.castSucc.succ).toOrderHom v).1 ≤ k.1 then (0 : Fin 2) else 1).1 =
        (if ((SimplexCategory.δ k.succ.castSucc).toOrderHom v).1 ≤ k.1 + 1 then (0 : Fin 2) else 1).1
      rw [delta_val, delta_val]
      change (if (if v.1 < k.1 + 1 then v.1 else v.1 + 1) ≤ k.1 then (0 : Fin 2) else 1).1 =
        (if (if v.1 < k.1 + 1 then v.1 else v.1 + 1) ≤ k.1 + 1 then (0 : Fin 2) else 1).1
      split_ifs <;> first | rfl | omega
  have hMatchEnd : ∀ k : Fin n, F k.succ 0 = F k.castSucc (Fin.last (n + 1)) := by
    intro k
    cases n with
    | zero => exact Fin.elim0 k
    | succ m =>
      refine congrArg (fun u ↦ (h.app (op ⦋m + 1⦌) u).1.1 (𝟙 ⦋m + 1⦌)) (Prod.ext ?_ ?_)
      · change B2.map (SimplexCategory.δ 0).op
            (B2.map (SimplexCategory.σ k.succ).op (altSimplex (m + 1))) =
          B2.map (SimplexCategory.δ (Fin.last (m + 2))).op
            (B2.map (SimplexCategory.σ k.castSucc).op (altSimplex (m + 1)))
        rw [sset_map_comp, sset_map_comp, ← op_comp, ← op_comp]
        refine b2_ext fun i ↦ ?_
        rw [b2_map_edgeLabel, b2_map_edgeLabel, altSimplex_map_toAdd, altSimplex_map_toAdd]
        have hL : ∀ v : Fin (m + 2),
            ((SimplexCategory.δ 0 ≫ SimplexCategory.σ k.succ).toOrderHom v).1 =
              if v.1 ≤ k.1 then v.1 + 1 else v.1 := by
          intro v
          have hdv : ((SimplexCategory.δ (0 : Fin (m + 3))).toOrderHom v).1 = v.1 + 1 := by
            simp [delta_val]
          change ((SimplexCategory.σ k.succ).toOrderHom ((SimplexCategory.δ 0).toOrderHom v)).1 = _
          rw [sigma_val, hdv]; dsimp only [Fin.val_succ]
          by_cases hle : v.1 ≤ k.1
          · rw [ite_eq_left (by omega), ite_eq_left hle]
          · rw [ite_eq_right (by omega), ite_eq_right hle]; omega
        have hR : ∀ v : Fin (m + 2),
            ((SimplexCategory.δ (Fin.last (m + 2)) ≫ SimplexCategory.σ k.castSucc).toOrderHom v).1 =
              if v.1 ≤ k.1 then v.1 else v.1 - 1 := by
          intro v
          have hdv : ((SimplexCategory.δ (Fin.last (m + 2))).toOrderHom v).1 = v.1 := by
            rw [delta_val]; dsimp; rw [ite_eq_left v.2]
          change ((SimplexCategory.σ k.castSucc).toOrderHom
            ((SimplexCategory.δ (Fin.last (m + 2))).toOrderHom v)).1 = _
          rw [sigma_val, hdv, Fin.val_castSucc]
        change ((((SimplexCategory.δ 0 ≫ SimplexCategory.σ k.succ).toOrderHom i.succ).1 -
          ((SimplexCategory.δ 0 ≫ SimplexCategory.σ k.succ).toOrderHom i.castSucc).1 : ℕ) : ZMod 2) =
          ((((SimplexCategory.δ (Fin.last (m + 2)) ≫ SimplexCategory.σ k.castSucc).toOrderHom i.succ).1 -
            ((SimplexCategory.δ (Fin.last (m + 2)) ≫ SimplexCategory.σ k.castSucc).toOrderHom i.castSucc).1 : ℕ) : ZMod 2)
        rw [hL, hL, hR, hR]
        change ((((if i.1 + 1 ≤ k.1 then i.1 + 2 else i.1 + 1) -
          (if i.1 ≤ k.1 then i.1 + 1 else i.1) : ℕ) : ZMod 2)) =
          ((((if i.1 + 1 ≤ k.1 then i.1 + 1 else i.1) -
            (if i.1 ≤ k.1 then i.1 else i.1 - 1) : ℕ) : ZMod 2))
        split_ifs <;> congr 1 <;> omega
      · apply stdSimplex.objEquiv.injective
        ext v
        change (if ((SimplexCategory.δ (0 : Fin (m + 3))).toOrderHom v).1 ≤ k.1 + 1 then (0 : Fin 2) else 1).1 =
          (if ((SimplexCategory.δ (Fin.last (m + 2))).toOrderHom v).1 ≤ k.1 then (0 : Fin 2) else 1).1
        rw [delta_val, delta_val]
        change (if (if v.1 < 0 then v.1 else v.1 + 1) ≤ k.1 + 1 then (0 : Fin 2) else 1).1 =
          (if (if v.1 < m + 2 then v.1 else v.1 + 1) ≤ k.1 then (0 : Fin 2) else 1).1
        split_ifs <;> first | rfl | omega
  have hF00 : F 0 0 = evalAlt c₂ := by
    have heq : (B2 ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ 0).op (T 0) =
        (SSet.ι₁ (X := B2)).app (op ⦋n⦌) (altSimplex n) := by
      refine Prod.ext ?_ ?_
      · change B2.map (SimplexCategory.δ 0).op (B2.map (SimplexCategory.σ 0).op (altSimplex n)) =
          altSimplex n
        have h0c : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
        rw [sset_map_comp, ← op_comp, h0c, SimplexCategory.δ_comp_σ_self, op_id, sset_map_id]
      · apply stdSimplex.objEquiv.injective
        ext v
        have hdv : ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom v).1 = v.1 + 1 := by
          simp [delta_val]
        change (if ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom v).1 ≤ 0 then (0 : Fin 2) else 1).1 = (1 : Fin 2).1
        rw [hdv, ite_eq_right (by omega)]
    dsimp only [F]; rw [heq]
    have hcomp := congrArg (fun z ↦ z.1.1 (𝟙 ⦋n⦌))
      (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ (op ⦋n⦌)) (altSimplex n))
    exact hcomp
  have hFll : F (Fin.last n) (Fin.last (n + 1)) = evalAlt c₁ := by
    have heq : (B2 ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (Fin.last (n + 1))).op
        (T (Fin.last n)) = (SSet.ι₀ (X := B2)).app (op ⦋n⦌) (altSimplex n) := by
      refine Prod.ext ?_ ?_
      · change B2.map (SimplexCategory.δ (Fin.last (n + 1))).op
          (B2.map (SimplexCategory.σ (Fin.last n)).op (altSimplex n)) = altSimplex n
        rw [sset_map_comp, ← op_comp]
        have h1 : Fin.last (n + 1) = (Fin.last n).succ := Fin.ext rfl
        rw [h1, SimplexCategory.δ_comp_σ_succ, op_id, sset_map_id]
      · apply stdSimplex.objEquiv.injective
        ext v
        have hdv : ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom v).1 = v.1 := by
          rw [delta_val]; dsimp; rw [ite_eq_left v.2]
        change (if ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom v).1 ≤ n then (0 : Fin 2) else 1).1 = (0 : Fin 2).1
        rw [hdv]
        have hle : v.1 ≤ n := Nat.le_of_lt_succ v.2
        rw [ite_eq_left hle]
    dsimp only [F]; rw [heq]
    have hcomp := congrArg (fun z ↦ z.1.1 (𝟙 ⦋n⦌))
      (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ (op ⦋n⦌)) (altSimplex n))
    exact hcomp
  -- Sum `hCoc k` over all `k : Fin (n + 1)`.
  have hTot : ∑ k : Fin (n + 1), ∑ j : Fin (n + 2), F k j = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hCoc k
  -- Simplify each inner sum to only `{0, last, k.castSucc, k.succ}`.
  have hRow : ∀ k : Fin (n + 1),
      ∑ j : Fin (n + 2), F k j =
        (if k.1 = 0 then 0 else F k 0) +
        (if k.1 = n then 0 else F k (Fin.last (n + 1))) +
        F k k.castSucc + F k k.succ := by
    intro k
    have hSub :
        ∑ j : Fin (n + 2), F k j =
        ∑ j ∈ ({0, Fin.last (n + 1), k.castSucc, k.succ} : Finset (Fin (n + 2))), F k j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hNot ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hNot
      exact hInteriorZero k j (by have := hNot.1; change j.1 ≠ 0 at this; omega)
        (by have := hNot.2.1; change j.1 ≠ n + 1 at this; have := j.2; omega)
        hNot.2.2.1 hNot.2.2.2
    rw [hSub]
    by_cases hk0 : k.1 = 0
    · have hk : k = 0 := Fin.ext hk0; subst hk
      by_cases hn0 : n = 0
      · subst hn0
        have hSet : ({0, Fin.last 1, (0 : Fin 1).castSucc, (0 : Fin 1).succ} : Finset (Fin 2)) =
            {0, 1} := by decide
        rw [hSet, Finset.sum_pair (by decide)]
        simp
      · have hSet : ({0, Fin.last (n + 1), (0 : Fin (n + 1)).castSucc, (0 : Fin (n + 1)).succ} :
            Finset (Fin (n + 2))) = {0, (0 : Fin (n + 1)).succ, Fin.last (n + 1)} := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          change _ ↔ x.1 = 0 ∨ x.1 = 1 ∨ x.1 = n + 1
          change (x.1 = 0 ∨ x.1 = n + 1 ∨ x.1 = 0 ∨ x.1 = 1) ↔ _
          omega
        have h0Not : (0 : Fin (n + 2)) ∉ ({(0 : Fin (n + 1)).succ, Fin.last (n + 1)} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          change ¬ (0 = 1 ∨ 0 = n + 1); omega
        have h1Ne : (0 : Fin (n + 1)).succ ≠ Fin.last (n + 1) := by
          intro h; have := congrArg Fin.val h; change 1 = n + 1 at this; omega
        rw [hSet, Finset.sum_insert h0Not, Finset.sum_pair h1Ne]
        have h0n : (0 : Fin (n + 1)).1 ≠ n := by change 0 ≠ n; omega
        rw [ite_eq_left (Fin.val_zero _), zero_add, ite_eq_right h0n]
        have : (0 : Fin (n + 1)).castSucc = 0 := rfl
        rw [this]; ac_rfl
    · by_cases hkn : k.1 = n
      · have hk : k = Fin.last n := Fin.ext hkn; subst hk
        have hSet : ({0, Fin.last (n + 1), (Fin.last n).castSucc, (Fin.last n).succ} :
            Finset (Fin (n + 2))) = {0, (Fin.last n).castSucc, Fin.last (n + 1)} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          change (x.1 = 0 ∨ x.1 = n + 1 ∨ x.1 = n ∨ x.1 = n + 1) ↔ x.1 = 0 ∨ x.1 = n ∨ x.1 = n + 1
          omega
        have h0Not : (0 : Fin (n + 2)) ∉ ({(Fin.last n).castSucc, Fin.last (n + 1)} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          change ¬ (0 = n ∨ 0 = n + 1); omega
        have hNe : (Fin.last n).castSucc ≠ Fin.last (n + 1) := by
          intro h; have := congrArg Fin.val h; change n = n + 1 at this; omega
        rw [hSet, Finset.sum_insert h0Not, Finset.sum_pair hNe]
        simp only [Fin.val_last, ↓reduceIte, add_zero]
        rw [ite_eq_right (by simpa using hk0)]
        have : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
        rw [this]; ac_rfl
      · have h1 : (0 : Fin (n + 2)) ∉ ({Fin.last (n + 1), k.castSucc, k.succ} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          change ¬ (0 = n + 1 ∨ 0 = k.1 ∨ 0 = k.1 + 1); omega
        have h2 : Fin.last (n + 1) ∉ ({k.castSucc, k.succ} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          change ¬ (n + 1 = k.1 ∨ n + 1 = k.1 + 1); omega
        have h3 : k.castSucc ≠ k.succ := ne_of_lt Fin.castSucc_lt_succ
        rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair h3,
          ite_eq_right hk0, ite_eq_right hkn]; ac_rfl
  simp_rw [hRow, Finset.sum_add_distrib] at hTot
  -- Compute the four sums!
  have hS1 : (∑ k : Fin (n + 1), if k.1 = 0 then 0 else F k 0) =
      ∑ k : Fin n, F k.succ 0 := by
    rw [Fin.sum_univ_succ]; simp
  have hS2 : (∑ k : Fin (n + 1), if k.1 = n then 0 else F k (Fin.last (n + 1))) =
      ∑ k : Fin n, F k.castSucc (Fin.last (n + 1)) := by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_last, ↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ ite_eq_right (ne_of_lt k.2)
  have hS12 : (∑ k : Fin (n + 1), if k.1 = 0 then 0 else F k 0) +
      (∑ k : Fin (n + 1), if k.1 = n then 0 else F k (Fin.last (n + 1))) = 0 := by
    rw [hS1, hS2, Finset.sum_congr rfl fun k _ ↦ hMatchEnd k, zmod2_add_self]
  have hS3 : (∑ k : Fin (n + 1), F k k.castSucc) =
      F 0 0 + ∑ k : Fin n, F k.succ k.succ.castSucc := Fin.sum_univ_succ _
  have hS4 : (∑ k : Fin (n + 1), F k k.succ) =
      (∑ k : Fin n, F k.castSucc k.castSucc.succ) + F (Fin.last n) (Fin.last (n + 1)) := by
    rw [Fin.sum_univ_castSucc]
    have : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
    rw [this]
  rw [hS12, zero_add, hS3, hS4, Finset.sum_congr rfl fun k _ ↦ hMatchMid k] at hTot
  have hTot' : F 0 0 + F (Fin.last n) (Fin.last (n + 1)) +
      ((∑ k : Fin n, F k.succ k.succ.castSucc) + (∑ k : Fin n, F k.succ k.succ.castSucc)) = 0 := by
    rw [← hTot]; ac_rfl
  rw [zmod2_add_self, add_zero, hF00, hFll] at hTot'
  exact ((zmod2_eq_iff_add_eq_zero _ _).2 (by rw [add_comm]; exact hTot'))

/-- Exact additive isomorphism `H^n(B(ℤ/2); ℤ/2) ≃+ ℤ/2` for all `n : ℕ`. -/
def mod2CohomologyB2Equiv (n : ℕ) : Mod2Cohomology B2 n ≃+ ZMod 2 where
  toFun := Quotient.lift evalAlt fun _ _ ⟨H⟩ ↦ evalAlt_eq_of_homotopy H
  invFun a := Quotient.mk _ (smulCocycle a (barCocycle2 n))
  left_inv x := by
    refine Quotient.inductionOn x fun c ↦ ?_
    change Quotient.mk _ (smulCocycle (evalAlt c) (barCocycle2 n)) = Quotient.mk _ c
    rw [← cocycle_eq_smul_barCocycle2 c]
  right_inv a := by
    change evalAlt (smulCocycle a (barCocycle2 n)) = a
    rw [evalAlt_smulCocycle, evalAlt_barCocycle2, mul_one]
  map_add' x y := by
    refine Quotient.inductionOn₂ x y fun c₁ c₂ ↦ ?_
    exact evalAlt_addCocycles c₁ c₂

lemma mod2CohomologyB2Equiv_mk (n : ℕ) (c : B2 ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    mod2CohomologyB2Equiv n (Quotient.mk _ c) = evalAlt c := rfl

lemma mod2CohomologyB2Equiv_barCocycle2 (n : ℕ) :
    mod2CohomologyB2Equiv n (Quotient.mk _ (barCocycle2 n)) = 1 :=
  evalAlt_barCocycle2 n

lemma barCocycle2_class_ne_zero (n : ℕ) :
    (Quotient.mk _ (barCocycle2 n) : Mod2Cohomology B2 n) ≠ (0 : Mod2Cohomology B2 n) := by
  intro h
  have h1 := congrArg (mod2CohomologyB2Equiv n) h
  rw [mod2CohomologyB2Equiv_barCocycle2, map_zero] at h1
  exact one_ne_zero h1

end

end HigherToposTheory.ClassifyingSteenrod

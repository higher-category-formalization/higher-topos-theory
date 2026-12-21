module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
public import HigherToposTheory.Chapter3.MarkedPrismFiltration

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory AugmentedSimplexCategory Limits Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (twistedArrowOrdinal)
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

set_option backward.isDefEq.respectTransparency false

private abbrev J (n : ℕ) := (Δ[n] : SSet.{u})
private abbrev B (n : ℕ) := (boundary.{u} n).toSSet

private def leftIndex {d : ℕ} (i : Fin (d + 1)) : Fin (d + d + 2) :=
  ⟨d - i.val, by omega⟩

private def rightIndex {d : ℕ} (i : Fin (d + 1)) : Fin (d + d + 2) :=
  ⟨d + 1 + i.val, by omega⟩

private theorem index_cases {d : ℕ} (i : Fin (d + d + 2)) :
    (∃ j : Fin (d + 1), leftIndex j = i) ∨ (∃ j : Fin (d + 1), rightIndex j = i) := by
  by_cases hi : i.val ≤ d
  · exact Or.inl ⟨⟨d - i.val, by omega⟩, Fin.ext (by dsimp [leftIndex]; omega)⟩
  · exact Or.inr ⟨⟨i.val - (d + 1), by omega⟩, Fin.ext (by dsimp [rightIndex]; omega)⟩

def twistedOrdinalCoordinates {n d : ℕ} (x : (T (J.{u} n)) _⦋d⦌) :
    Fin (d + d + 2) →o Fin (n + 1) :=
  (stdSimplex.objEquiv (SSet.opObjEquiv x)).toOrderHom

/-- A vertex of an actual twisted simplex is the interval between the
corresponding entries of its two ordinal blocks. -/
def twistedIntervalAt {n d : ℕ} (x : (T (J.{u} n)) _⦋d⦌) (i : Fin (d + 1)) :
    Fin (n + 1) × Fin (n + 1) :=
  (twistedOrdinalCoordinates x (leftIndex i), twistedOrdinalCoordinates x (rightIndex i))

theorem twistedIntervalAt_valid {n d : ℕ} (x : (T (J.{u} n)) _⦋d⦌) (i : Fin (d + 1)) :
    (twistedIntervalAt x i).1 ≤ (twistedIntervalAt x i).2 := by
  apply (twistedOrdinalCoordinates x).monotone
  change d - i.val ≤ d + 1 + i.val
  omega

theorem twistedIntervalAt_nested {n d : ℕ} (x : (T (J.{u} n)) _⦋d⦌) {i j : Fin (d + 1)}
    (h : i ≤ j) : (twistedIntervalAt x j).1 ≤ (twistedIntervalAt x i).1 ∧
      (twistedIntervalAt x i).2 ≤ (twistedIntervalAt x j).2 := by
  exact ⟨(twistedOrdinalCoordinates x).monotone (Nat.sub_le_sub_left h d),
    (twistedOrdinalCoordinates x).monotone (Nat.add_le_add_left h (d + 1))⟩

theorem twistedIntervalAt_ext {n d : ℕ} {x y : (T (J.{u} n)) _⦋d⦌}
    (h : ∀ i, twistedIntervalAt x i = twistedIntervalAt y i) : x = y := by
  apply SSet.opObjEquiv.injective
  apply stdSimplex.ext
  intro k
  rcases index_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact congrArg Prod.fst (h i)
  · exact congrArg Prod.snd (h i)

theorem twistedIntervalAt_tgt {n d : ℕ} (x : (T (J.{u} n)) _⦋d⦌) (i : Fin (d + 1)) :
    (twistedIntervalAt x i).2 = ((tgt (J n)).app _ x) i := by
  change twistedOrdinalCoordinates x (rightIndex i) =
    (stdSimplex.objEquiv (SSet.opObjEquiv x)).toOrderHom ((inr' ⦋d⦌ ⦋d⦌).toOrderHom i)
  have h : (inr' ⦋d⦌ ⦋d⦌).toOrderHom i = rightIndex i := by
    rw [inr'_eval]
    rfl
  rw [h]
  rfl

private def rowCoordinates (n : ℕ) : Fin (n + n + 2) →o Fin (n + 1) where
  toFun i := ⟨i.val - (n + 1), by omega⟩
  monotone' _ _ h := Nat.sub_le_sub_right h (n + 1)

/-- The whole row of intervals with left endpoint zero, with its actual
target projection to the original standard simplex. -/
def rightTwistedRow (n : ℕ) : J.{u} n ⟶ T (J n) :=
  SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm (stdSimplex.objMk (rowCoordinates n)))

theorem rightTwistedRow_tgt (n : ℕ) :
    rightTwistedRow.{u} n ≫ tgt (J n) = 𝟙 (J n) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  apply stdSimplex.ext
  intro i
  rw [← twistedIntervalAt_tgt]
  simp only [rightTwistedRow, Equiv.apply_symm_apply]
  apply Fin.ext
  change n + 1 + i.val - (n + 1) = i.val
  omega

/-- The original initial vertex of the simplex. -/
def rightSimplexZero (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ J n :=
  SSet.const (stdSimplex.obj₀Equiv.symm 0)

theorem rightTwistedRow_src (n : ℕ) :
    rightTwistedRow.{u} n ≫ src (J n) = stdSimplex.isTerminalObj₀.from (J n) ≫
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (rightSimplexZero n) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  simp only [rightTwistedRow, Equiv.apply_symm_apply]
  apply SSet.opObjEquiv.injective
  apply stdSimplex.ext
  intro i
  apply Fin.ext
  change ((inl' ⦋n⦌ ⦋n⦌).toOrderHom i).val - (n + 1) = 0
  rw [inl'_eval]
  change i.val - (n + 1) = 0
  omega

instance (n : ℕ) : Mono (rightTwistedRow.{u} n) :=
  mono_of_mono_fac (rightTwistedRow_tgt n)

private theorem leftIndex_inl {d : ℕ} (i : Fin (d+1)) :
    (inl' ⦋d⦌ ⦋d⦌).toOrderHom i.rev = leftIndex i := by
  apply Fin.ext
  rw [inl'_eval]
  change d + 1 - (i.val + 1) = d - i.val
  omega

theorem twistedIntervalAt_src {n d : ℕ} (x : (T (J.{u} n)) _⦋d⦌) (i : Fin (d + 1)) :
    (twistedIntervalAt x i).1 = (SSet.opObjEquiv ((src (J n)).app _ x)) i.rev := by
  change twistedOrdinalCoordinates x (leftIndex i) =
    (stdSimplex.objEquiv (SSet.opObjEquiv x)).toOrderHom ((inl' ⦋d⦌ ⦋d⦌).toOrderHom i.rev)
  rw [leftIndex_inl]
  rfl

private theorem twistedMap_leftIndex {d e : ℕ} (f : ⦋d⦌ ⟶ ⦋e⦌) (i : Fin (d+1)) :
    (twistedArrowOrdinal.map (SimplexCategory.rev.map f)).toOrderHom (leftIndex i) =
      leftIndex (f.toOrderHom i) := by
  have h := inl_comp_tensorHom (x₁ := .of ⦋d⦌) (x₂ := .of ⦋d⦌)
    (y₁ := .of ⦋e⦌) (y₂ := .of ⦋e⦌) (SimplexCategory.rev.map f)
    (SimplexCategory.rev.map (SimplexCategory.rev.map f))
  have hh := congrArg (fun a ↦ SimplexCategory.Hom.toOrderHom a i.rev) h
  change (twistedArrowOrdinal.map (SimplexCategory.rev.map f)).toOrderHom
      ((inl' ⦋d⦌ ⦋d⦌).toOrderHom i.rev) =
    (inl' ⦋e⦌ ⦋e⦌).toOrderHom ((SimplexCategory.rev.map f).toOrderHom i.rev) at hh
  rw [SimplexCategory.rev_map_apply, Fin.rev_rev, leftIndex_inl, leftIndex_inl] at hh
  exact hh

theorem twistedIntervalAt_map {n d e : ℕ} (f : ⦋d⦌ ⟶ ⦋e⦌)
    (x : (T (J.{u} n)) _⦋e⦌) (i : Fin (d + 1)) :
    twistedIntervalAt ((T (J n)).map f.op x) i = twistedIntervalAt x (f.toOrderHom i) := by
  apply Prod.ext
  · change twistedOrdinalCoordinates x ((twistedArrowOrdinal.map
      (SimplexCategory.rev.map f)).toOrderHom (leftIndex i)) = _
    rw [twistedMap_leftIndex]
    rfl
  · rw [twistedIntervalAt_tgt, twistedIntervalAt_tgt]
    have h := ConcreteCategory.congr_hom ((tgt (J.{u} n)).naturality f.op) x
    change (tgt (J n)).app _ ((T (J n)).map f.op x) =
      (J n).map f.op ((tgt (J n)).app _ x) at h
    rw [h]
    rfl

private theorem row_at_left {n d : ℕ} (x : (J.{u} n) _⦋d⦌) (i : Fin (d + 1)) :
    (twistedIntervalAt ((rightTwistedRow n).app _ x) i).1 = 0 := by
  let f := stdSimplex.objEquiv x
  change (twistedIntervalAt ((rightTwistedRow n).app _ (stdSimplex.objEquiv.symm f)) i).1 = 0
  rw [rightTwistedRow, SSet.yonedaEquiv_symm_app_objEquiv_symm, twistedIntervalAt_map]
  apply Fin.ext
  change n - (f.toOrderHom i).val - (n + 1) = 0
  omega

/-- The domain of the higher attachments. The terminal composite is
available on this subcomplex using the prescribed left boundary. -/
def rightTwistedShell (n : ℕ) : (T (J.{u} n)).Subcomplex :=
  (boundary n).preimage (tgt (J n))

def rightTwistedShellTarget (n : ℕ) : (rightTwistedShell.{u} n).toSSet ⟶ B n where
  app d := ↾fun x ↦ ⟨(tgt (J n)).app d x.val, x.property⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((tgt (J n)).naturality f) x.val

@[reassoc (attr := simp)] theorem rightTwistedShellTarget_ι (n : ℕ) :
    rightTwistedShellTarget.{u} n ≫ (boundary n).ι = (rightTwistedShell n).ι ≫ tgt (J n) := rfl

def rightTwistedBoundaryToShell (n : ℕ) : T (B.{u} n) ⟶ (rightTwistedShell n).toSSet :=
  (rightTwistedShell n).lift (Tmap (boundary n).ι) (by
    rintro d _ ⟨x, rfl⟩
    change ((Tmap (boundary n).ι ≫ tgt (J n)).app d x) ∈ (boundary n).obj d
    rw [tgt_naturality]
    exact ((tgt (B n)).app d x).property)

@[reassoc (attr := simp)] theorem rightTwistedBoundaryToShell_ι (n : ℕ) :
    rightTwistedBoundaryToShell.{u} n ≫ (rightTwistedShell n).ι = Tmap (boundary n).ι :=
  Subcomplex.lift_ι _ _

@[reassoc] theorem rightTwistedBoundaryToShell_target (n : ℕ) :
    rightTwistedBoundaryToShell.{u} n ≫ rightTwistedShellTarget n = tgt (B n) := by
  apply (cancel_mono (boundary n).ι).1
  rw [Category.assoc, rightTwistedShellTarget_ι, ← Category.assoc,
    rightTwistedBoundaryToShell_ι, tgt_naturality]

theorem rightTwistedShell_preimage_row (n : ℕ) :
    (rightTwistedShell.{u} n).preimage (rightTwistedRow n) = boundary n := by
  rw [rightTwistedShell, ← Subcomplex.preimage_comp, rightTwistedRow_tgt, Subcomplex.preimage_id]

theorem rightTwistedShell_sup_row (n : ℕ) :
    rightTwistedShell.{u} n ⊔ Subcomplex.range (rightTwistedRow n) = ⊤ := by
  apply top_unique
  rintro ⟨⟨d⟩⟩ x _
  let y := (tgt (J n)).app (op ⦋d⦌) x
  by_cases hy : y ∈ (boundary n).obj (op ⦋d⦌)
  · exact Or.inl hy
  · apply Or.inr
    refine ⟨y, twistedIntervalAt_ext (fun i ↦ Prod.ext ?_ ?_)⟩
    · rw [row_at_left]
      have h0 : ∃ j, y j = 0 := by
        by_contra! h
        exact hy ((mem_boundary_iff_notMem_range _).2 ⟨0, fun ⟨j, hj⟩ ↦ h j hj⟩)
      obtain ⟨j, hj⟩ := h0
      have hj' : (twistedIntervalAt x j).2 = 0 := (twistedIntervalAt_tgt x j).trans hj
      rcases le_total i j with hij | hji
      · have h := (twistedIntervalAt_nested x hij).2
        rw [hj'] at h
        exact (Fin.le_zero_iff.mp ((twistedIntervalAt_valid x i).trans h)).symm
      · have h := (twistedIntervalAt_nested x hji).1
        exact (Fin.le_zero_iff.mp (h.trans ((twistedIntervalAt_valid x j).trans_eq hj'))).symm
    · rw [twistedIntervalAt_tgt, twistedIntervalAt_tgt]
      have h := ConcreteCategory.congr_hom (congr_app (rightTwistedRow_tgt n) _) y
      exact congrArg (fun z : (J n) _⦋d⦌ ↦ z i) h

def rightTwistedRowBoundary (n : ℕ) : B.{u} n ⟶ (rightTwistedShell n).toSSet :=
  (rightTwistedShell n).lift ((boundary n).ι ≫ rightTwistedRow n) (by
    rw [Subcomplex.range_comp, show Subcomplex.range (boundary n).ι = boundary n from Subfunctor.range_ι _,
      Subcomplex.image_le_iff,
      rightTwistedShell_preimage_row])

@[reassoc (attr := simp)] theorem rightTwistedRowBoundary_ι (n : ℕ) :
    rightTwistedRowBoundary.{u} n ≫ (rightTwistedShell n).ι =
      (boundary n).ι ≫ rightTwistedRow n :=
  Subcomplex.lift_ι _ _

@[reassoc] theorem rightTwistedRowBoundary_target (n : ℕ) :
    rightTwistedRowBoundary.{u} n ≫ rightTwistedShellTarget n = 𝟙 (B n) := by
  apply (cancel_mono (boundary n).ι).1
  rw [Category.assoc, rightTwistedShellTarget_ι, ← Category.assoc,
    rightTwistedRowBoundary_ι, Category.assoc, rightTwistedRow_tgt, Category.comp_id, Category.id_comp]

/-- The higher row glues to the off-row shell along the full boundary. -/
theorem rightTwistedRow_isPushout (n : ℕ) :
    IsPushout (boundary.{u} n).ι (rightTwistedRowBoundary n)
      (rightTwistedRow n) (rightTwistedShell n).ι := by
  let Z := rightTwistedShell.{u} n ⊔ Subcomplex.range (rightTwistedRow n)
  let h₁ : Subcomplex.range ((boundary n).ι ≫ rightTwistedRow n) ≤ rightTwistedShell n := by
    rw [Subcomplex.range_comp, show Subcomplex.range (boundary n).ι = boundary n from Subfunctor.range_ι _,
      Subcomplex.image_le_iff,
      rightTwistedShell_preimage_row]
  let h := isPushout_attachSimplex (rightTwistedRow n) (show
    rightTwistedShell n ⊔ Subcomplex.range (rightTwistedRow n) = Z from rfl)
    (rightTwistedShell_preimage_row n) h₁ le_sup_right le_sup_left
  let : IsIso Z.ι := by
    change IsIso ((rightTwistedShell n ⊔ Subcomplex.range (rightTwistedRow n))).ι
    rw [rightTwistedShell_sup_row]
    infer_instance
  refine h.of_iso' (.refl _) (.refl _) (.refl _) (asIso Z.ι).symm
    (by simp) (by simp [rightTwistedRowBoundary]) ?_ ?_
  · apply (cancel_mono Z.ι).1
    simp
  · apply (cancel_mono Z.ι).1
    simp

end HigherToposTheory.AdjointFunctorCategories

namespace HigherToposTheory.AdjointFunctorCategories

/-- Realize a nested sequence as the actual doubled simplex. -/
theorem exists_twistedIntervalAt {n d : ℕ} (a : Fin (d + 1) → Fin (n + 1) × Fin (n + 1))
    (hv : ∀ i, (a i).1 ≤ (a i).2)
    (hm : ∀ i j, i ≤ j → (a j).1 ≤ (a i).1 ∧ (a i).2 ≤ (a j).2) :
    ∃ x : (T (Δ[n] : SSet.{u})) _⦋d⦌, ∀ i, twistedIntervalAt x i = a i := by
  let p (i : Fin (d + d + 2)) (hi : i.val ≤ d) : Fin (d + 1) := ⟨d - i.val, by omega⟩
  let q (i : Fin (d + d + 2)) (hi : d < i.val) : Fin (d + 1) := ⟨i.val - (d + 1), by omega⟩
  let f (i : Fin (d + d + 2)) : Fin (n + 1) :=
    if hi : i.val ≤ d then (a (p i hi)).1 else (a (q i (by omega))).2
  have hf : Monotone f := by
    intro i j hij
    dsimp only [f]
    split_ifs with hi hj hj
    · exact (hm _ _ (by change d - j.val ≤ d - i.val; omega)).1
    · exact ((hm 0 (p i hi) (Fin.zero_le _)).1.trans (hv 0)).trans
        (hm 0 (q j (by omega)) (Fin.zero_le _)).2
    · exact (hi ((show i.val ≤ j.val from hij).trans hj)).elim
    · exact (hm _ _ (by change i.val - (d + 1) ≤ j.val - (d + 1); omega)).2
  refine ⟨SSet.opObjEquiv.symm (stdSimplex.objMk ⟨f, hf⟩), fun i ↦ Prod.ext ?_ ?_⟩
  · change f ⟨d - i.val, by omega⟩ = _
    have h : d - i.val ≤ d := Nat.sub_le _ _
    dsimp only [f]
    rw [dite_eq_left h]
    congr 2
    exact Fin.ext (by dsimp [p]; omega)
  · change f ⟨d + 1 + i.val, by omega⟩ = _
    have h : ¬ d + 1 + i.val ≤ d := by omega
    dsimp only [f]
    rw [dite_eq_right h]
    congr 2
    exact Fin.ext (by dsimp [q]; omega)

end HigherToposTheory.AdjointFunctorCategories

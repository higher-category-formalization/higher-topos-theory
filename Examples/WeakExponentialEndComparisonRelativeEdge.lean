module

import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonRelativeEdge
import all Examples.WeakExponentialEndComparisonDescent

/-!
A relative test in the simplicial set of matrices. Both diagrams move, the
section is outside the strict image, and we prescribe paths changing the
vertical edge at **each** vertex. The two paths are specified before lifting.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.WeakExponentialLimit LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

/-! Matrices are determined by their restrictions to pairs of vertices.
An entry not specified on a horn can be filled with zero. -/

private def entry {n : ℕ} (A : (Δ[n] : SSet.{0}).Subcomplex)
    (f : A.toSSet ⟶ matrixSet) (i j : Fin (n+1)) (v : Fin 3) : Prop :=
  ∃ (d : SimplexCategory) (x : A.toSSet.obj (op d)) (a b : Fin (d.len+1)),
    stdSimplex.asOrderHom x.val a = i ∧ stdSimplex.asOrderHom x.val b = j ∧
      f.app (op d) x a b = v

private theorem entry_unique {n : ℕ} {A : (Δ[n] : SSet.{0}).Subcomplex}
    {f : A.toSSet ⟶ matrixSet} {i j : Fin (n+1)} {v w : Fin 3}
    (h : entry A f i j v) (k : entry A f i j w) : v = w := by
  obtain ⟨d, x, a, b, ha, hb, rfl⟩ := h
  obtain ⟨e, y, c, l, hc, hl, rfl⟩ := k
  subst i j
  let r := SimplexCategory.mkOfLe (min a b) (max a b) (min_le_max ..)
  let s := SimplexCategory.mkOfLe (min c l) (max c l) (min_le_max ..)
  -- Compare the sorted pairs on the common edge of the subcomplex.
  have eq : A.toSSet.map r.op x = A.toSSet.map s.op y := by
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    refine DFunLike.ext _ _ fun t ↦ ?_
    fin_cases t
    · change stdSimplex.asOrderHom x.val (min a b) = stdSimplex.asOrderHom y.val (min c l)
      rw [OrderHom.monotone _ |>.map_min, OrderHom.monotone _ |>.map_min, hc, hl]
    · change stdSimplex.asOrderHom x.val (max a b) = stdSimplex.asOrderHom y.val (max c l)
      rw [OrderHom.monotone _ |>.map_max, OrderHom.monotone _ |>.map_max, hc, hl]
  have he := congrArg (f.app (op ⦋1⦌)) eq
  rw [f.naturality_apply, f.naturality_apply] at he
  by_cases h : stdSimplex.asOrderHom x.val a = stdSimplex.asOrderHom x.val b
  · -- On a collapsed edge all four entries coincide.
    let r' := SimplexCategory.const ⦋1⦌ d a
    have ex : A.toSSet.map r.op x = A.toSSet.map r'.op x := by
      apply Subtype.ext
      apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      refine DFunLike.ext _ _ fun t ↦ ?_
      fin_cases t
      · change stdSimplex.asOrderHom x.val (min a b) = stdSimplex.asOrderHom x.val a
        rw [OrderHom.monotone _ |>.map_min, h, min_self]
      · change stdSimplex.asOrderHom x.val (max a b) = stdSimplex.asOrderHom x.val a
        rw [OrderHom.monotone _ |>.map_max, h, max_self]
    have hh := congrArg (f.app (op ⦋1⦌)) ex
    rw [f.naturality_apply, f.naturality_apply] at hh
    rw [hh] at he
    have H (i j : Fin 2) : f.app (op d) x a a = f.app (op e) y (s.toOrderHom i) (s.toOrderHom j) :=
      congrArg (fun z : matrixSet _⦋1⦌ ↦ z i j) he
    have G (i j : Fin 2) : f.app (op d) x (r.toOrderHom i) (r.toOrderHom j) = f.app (op d) x a a :=
      congrArg (fun z : matrixSet _⦋1⦌ ↦ z i j) hh
    have aux {m : ℕ} (a b : Fin (m+1)) : ∃ i j, (SimplexCategory.mkOfLe (min a b) (max a b)
        (min_le_max ..)).toOrderHom i = a ∧ (SimplexCategory.mkOfLe (min a b) (max a b)
        (min_le_max ..)).toOrderHom j = b := by
      rcases le_total a b with hab | hab
      · exact ⟨0, 1, min_eq_left hab, max_eq_right hab⟩
      · exact ⟨1, 0, max_eq_left hab, min_eq_right hab⟩
    obtain ⟨i, j, hi, hj⟩ := aux a b
    obtain ⟨k, m, hk, hm⟩ := aux c l
    have g := (G i j).trans (H k m)
    unfold r s at g
    rwa [hi, hj, hk, hm] at g
  · have H (i j : Fin 2) : f.app (op d) x (r.toOrderHom i) (r.toOrderHom j) =
        f.app (op e) y (s.toOrderHom i) (s.toOrderHom j) :=
      congrArg (fun z : matrixSet _⦋1⦌ ↦ z i j) he
    rcases lt_or_gt_of_ne h with hab | hab
    · have ab := (stdSimplex.asOrderHom x.val).monotone.reflect_lt hab
      rw [← hc, ← hl] at hab
      have cl := (stdSimplex.asOrderHom y.val).monotone.reflect_lt hab
      have hh : f.app (op d) x (min a b) (max a b) = f.app (op e) y (min c l) (max c l) := H 0 1
      rwa [min_eq_left ab.le, max_eq_right ab.le, min_eq_left cl.le, max_eq_right cl.le] at hh
    · have ab := (stdSimplex.asOrderHom x.val).monotone.reflect_lt hab
      rw [← hc, ← hl] at hab
      have cl := (stdSimplex.asOrderHom y.val).monotone.reflect_lt hab
      have hh : f.app (op d) x (max a b) (min a b) = f.app (op e) y (max c l) (min c l) := H 1 0
      rwa [max_eq_left ab.le, min_eq_right ab.le, max_eq_left cl.le, min_eq_right cl.le] at hh

private theorem matrixQuasi : matrixSet.Quasicategory := by
  classical
  constructor
  intro n i f _ _
  let M (a b : Fin (n+3)) : Fin 3 :=
    if h : ∃ v, entry _ f a b v then h.choose else 0
  refine ⟨SSet.yonedaEquiv.symm M, ?_⟩
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro x
  funext a b
  change f.app (op d) x a b = M (stdSimplex.asOrderHom x.val a) (stdSimplex.asOrderHom x.val b)
  have h : entry _ f (stdSimplex.asOrderHom x.val a) (stdSimplex.asOrderHom x.val b)
      (f.app (op d) x a b) := ⟨d, x, a, b, rfl, rfl, rfl⟩
  unfold M
  rw [dite_eq_left (Exists.intro _ h)]
  exact entry_unique h (Exists.choose_spec (Exists.intro _ h))

local notation "tw" => Functor.whiskerLeft twistedArrowOrdinal.op

private abbrev B := twistedArrow (∂Δ[1] : SSet.{0})
private abbrev T := twistedArrow matrixSet

/-- The top of each path is the prescribed `12`-edge of the corresponding
original tetrahedron. Its `03`-edge differs at the off-diagonal entry. -/
private def path (i : Fin 2) : (Δ[1] : SSet.{0}) ⟶ T :=
  SSet.yonedaEquiv.symm (fun a b ↦ if i = 1 then
    if a = 1 ∧ b = 2 then 1 else ![0, 0, 1, 1] a
    else if a = 0 ∧ b = 3 then 2 else ![1, 1, 2, 2] a)

private def label {d : SimplexCategoryᵒᵖ} (x : B.obj d) : Fin 2 :=
  (stdSimplex.asOrderHom x.val 0).rev

private theorem label_tip {d : SimplexCategoryᵒᵖ} (i : Fin 2) (y : (Δ[0] : SSet.{0}).obj d) :
    label ((tipVertex i).app d y) = i := by
  have h : stdSimplex.asOrderHom ((tipVertex i).app d y).val 0 ≠ i := by apply Fin.succAbove_ne
  exact (by decide : ∀ a b : Fin 2, a ≠ b → a.rev = b) _ _ h

private def prescribed : B ⊗ Δ[1] ⟶ T where
  app d := ↾fun p ↦ (path (label p.1)).app d p.2
  naturality := by
    intro d e f
    apply ConcreteCategory.hom_ext
    rintro ⟨x, t⟩
    change (path (label (B.map f x))).app e ((Δ[1] : SSet.{0}).map f t) =
      T.map f ((path (label x)).app d t)
    obtain ⟨i, y, rfl⟩ := boundaryVertexCover x
    rw [← NatTrans.naturality_apply, label_tip, label_tip, NatTrans.naturality_apply]

private theorem prescribed_tip (i : Fin 2) : tipVertex i ▷ Δ[1] ≫ prescribed = snd _ _ ≫ path i := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨y, t⟩
  change (path (label ((tipVertex i).app d y))).app d t = (path i).app d t
  rw [label_tip]

private theorem pathsMove (i : Fin 2) : stdSimplex.δ 1 ≫ path i ≠ stdSimplex.δ 0 ≫ path i := by
  intro h
  have e := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ T ↦ SSet.yonedaEquiv f 0 1) h
  fin_cases i
  · exact (by decide : (2 : Fin 3) ≠ 1) e
  · exact (by decide : (0 : Fin 3) ≠ 1) e

private abbrev original := tw (boundary 1).ι ≫ matSection

private theorem path_top (i : Fin 2) : stdSimplex.δ 0 ≫ path i = tipVertex i ≫ original := by
  unfold original
  rw [← Category.assoc]
  fin_cases i
  · change _ = (tipVertex 0 ≫ _) ≫ _
    rw [tipVertex_zero, Category.assoc, matSection, IsPushout.inr_desc]
    apply SSet.yonedaEquiv.injective
    funext a b
    fin_cases a <;> fin_cases b <;> rfl
  · change _ = (tipVertex 1 ≫ _) ≫ _
    rw [tipVertex_one, Category.assoc, matSection, IsPushout.inl_desc]
    apply SSet.yonedaEquiv.injective
    funext a b
    fin_cases a <;> fin_cases b <;> rfl

private theorem path_base (i : Fin 2) : path i ≫ twistedArrowProjection matrixSet =
    stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ path i ≫ twistedArrowProjection matrixSet := by
  apply Limits.prod.hom_ext
  · simp only [Category.assoc, twistedArrowProjection_fst]
    apply SSet.yonedaEquiv.injective
    funext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> rfl
  · simp only [Category.assoc, twistedArrowProjection_snd]
    apply SSet.yonedaEquiv.injective
    apply opObjEquiv.injective
    funext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> rfl

private theorem boundary_normal (a : B ⟶ T) : CutNormalized a := by
  intro m d x j k r hr hk
  obtain ⟨i, y, rfl⟩ := boundaryVertexCover (d := op d) x
  let z : (twistedArrow (Δ[0] : SSet.{0})).obj (op d) :=
    stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  have h : (tipVertex i).app (op d) y = (tw (boundary.ι i)).app (op d) z := by
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    refine DFunLike.ext _ _ fun t ↦ ?_
    apply congrArg (Fin.succAbove i)
    exact Subsingleton.elim (α := Fin 1) _ _
  rw [h]
  have e := cutNormalized_stdSimplex_zero (tw (boundary.ι i) ≫ a) z j k r hr hk
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, ConcreteCategory.comp_apply] at e ⊢
  erw [← (boundary.ι i).naturality_apply, ← (boundary.ι i).naturality_apply]
  exact e

private theorem prescribedValid : IsCutNormalization original prescribed := by
  refine ⟨?_, tipVertex_ext fun i ↦ ?_, boundary_normal _⟩
  · have h (i : Fin 2) : tipVertex i ≫ ι₁ ≫ prescribed = tipVertex i ≫ original := by
      rw [← Category.assoc, topNat, Category.assoc, prescribed_tip, ← Category.assoc,
        ι₁_snd, ← stdSimplex.δ_zero_eq_const, path_top]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨i, y, rfl⟩ := boundaryVertexCover x
    exact congrArg (fun a ↦ a.app d y) (h i)
  · rw [← Category.assoc, prescribed_tip, Category.assoc, path_base, whiskerRight_fst_assoc,
      ← Category.assoc (tipVertex i), ← path_top, Category.assoc (stdSimplex.δ 0),
      ← Category.assoc (snd _ _),
      stdSimplex.isTerminalObj₀.hom_ext (snd _ _ ≫ stdSimplex.σ 0) (fst _ _)]

private theorem movingRelativeExtension :
    ∃ H : twistedArrow (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ T,
      IsCutNormalization matSection H ∧ ι₀ ≫ H ≠ matSection ∧
      tw (boundary 1).ι ▷ Δ[1] ≫ H = prescribed ∧
      ∀ i : Fin 2, (tipVertex i ≫ tw (boundary 1).ι) ▷ Δ[1] ≫ H = snd _ _ ≫ path i ∧
        stdSimplex.δ 1 ≫ path i ≠ stdSimplex.δ 0 ≫ path i := by
  let : matrixSet.Quasicategory := matrixQuasi
  obtain ⟨H, hH, he⟩ := extendsCutNormalizations_stdSimplex_one matSource matTarget _ prescribedValid
  refine ⟨H, hH, ?_, he, fun i ↦ ⟨?_, pathsMove i⟩⟩
  · intro e
    have h := hH.2.2
    rw [e] at h
    exact matNotCompatible (cutCompatible_iff_cutNormalized.mpr h)
  · rw [comp_whiskerRight, Category.assoc, he, prescribed_tip]

private theorem movingRelativeWitness :
    ∃ t : (Δ[0] : SSet.{0}) ⟶ RightTransformations rowZ rowE,
      t ≫ rightTransformationsToEnd _ _ ≠ matPoint ∧
      Nonempty (SSet.Homotopy (t ≫ rightTransformationsToEnd _ _) matPoint) := by
  obtain ⟨_, h, _⟩ := movingRelativeExtension
  obtain ⟨t, ht⟩ := exists_comparisonHomotopy_of_isCutNormalization matSource matTarget h
  exact ⟨t, matMissed t, ht⟩

private theorem movingHigherReduction
    (h : ∀ (n : ℕ) (F G : Δ[n+2] ⟶ matrixSet)
      (a : twistedArrow Δ[n+2] ⟶ twistedArrow matrixSet),
      a ≫ twistedArrowSource matrixSet = twistedArrowSource _ ≫ F →
      a ≫ twistedArrowTarget matrixSet = twistedArrowTarget _ ≫ opFunctor.map G →
      ExtendsCutNormalizations (boundary (n+2)).ι a) :
    ∃ t : (Δ[0] : SSet.{0}) ⟶ RightTransformations rowZ rowE,
      Nonempty (SSet.Homotopy (t ≫ rightTransformationsToEnd _ _) matPoint) := by
  let : matrixSet.Quasicategory := matrixQuasi
  exact rightTransformationsToEnd_surjective_of_higherCutExtension h matPoint

end

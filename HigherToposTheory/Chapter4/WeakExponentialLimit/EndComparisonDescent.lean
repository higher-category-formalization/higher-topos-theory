module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonMap
public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrowSquare
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrowSquare

/-!
# Descent of twisted sections to transformations

A point of the literal end specifies a simplex of `C` for every twisted
simplex of `K`. In order to come from a transformation, restricting these
simplices must give the same answer whenever both the indexing simplex and
the cut between its two blocks agree. This condition is also sufficient:
every simplex of `K × Δ[1]` occurs as such a restriction. No fibrancy or
size change is needed for this strict image calculation.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open AugmentedSimplexCategory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {K C : SSet.{u}}

/-- The two-block cut, viewed as a simplex of the interval. -/
@[expose] def twistedCut (d : SimplexCategory) : twistedArrowOrdinal.obj d ⟶ ⦋1⦌ :=
  twistedArrowOrdinal.map (SimplexCategory.const d ⦋0⦌ 0)

private theorem cutLeft (d : SimplexCategory) :
    inl' d d ≫ twistedCut d = SimplexCategory.const d ⦋1⦌ 0 := by
  have h := inl_comp_tensorHom (x₁ := .of d) (x₂ := .of d) (y₁ := .of ⦋0⦌) (y₂ := .of ⦋0⦌)
    (SimplexCategory.const d ⦋0⦌ 0) (SimplexCategory.rev.map (SimplexCategory.const d ⦋0⦌ 0))
  exact h

private theorem cutRight (d : SimplexCategory) :
    inr' d d ≫ twistedCut d = SimplexCategory.const d ⦋1⦌ 1 := by
  have h := inr_comp_tensorHom (x₁ := .of d) (x₂ := .of d) (y₁ := .of ⦋0⦌) (y₂ := .of ⦋0⦌)
    (SimplexCategory.const d ⦋0⦌ 0) (SimplexCategory.rev.map (SimplexCategory.const d ⦋0⦌ 0))
  exact h

private theorem ordinalRetract {m : SimplexCategory} (j : m ⟶ twistedArrowOrdinal.obj m)
    (ha : StrictMono j.toOrderHom) : ∃ r, j ≫ r = 𝟙 m := by
  let a := j.toOrderHom
  let s (b : Fin ((twistedArrowOrdinal.obj m).len + 1)) :=
    Finset.univ.filter (fun i ↦ a i ≤ b)
  let r : twistedArrowOrdinal.obj m ⟶ m := SimplexCategory.Hom.mk
    ⟨fun b ↦ (s b).sup id, by
      intro b c h
      apply Finset.sup_le
      intro i hi
      exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.trans h⟩)⟩
  refine ⟨r, ?_⟩
  · apply SimplexCategory.Hom.ext
    refine DFunLike.ext _ _ fun i ↦ ?_
    change (s (a i)).sup id = i
    exact le_antisymm (Finset.sup_le fun k hk ↦ ha.le_iff_le.mp (Finset.mem_filter.mp hk).2)
      (Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩))

private theorem cutLift {m : SimplexCategory} (f : m ⟶ ⦋1⦌) :
    ∃ (j : m ⟶ twistedArrowOrdinal.obj m) (r : twistedArrowOrdinal.obj m ⟶ m),
      j ≫ r = 𝟙 m ∧ j ≫ twistedCut m = f := by
  let a (i : Fin (m.len + 1)) := if f.toOrderHom i = 0 then
    (inl' m m).toOrderHom i else (inr' m m).toOrderHom i
  have ha : StrictMono a := by
    intro i k h
    have hf := f.toOrderHom.monotone h.le
    dsimp only [a]
    rw [inl'_eval, inl'_eval, inr'_eval, inr'_eval]
    split_ifs with hi hk hk
    · exact h
    · change i.val < m.len + 1 + k.val
      omega
    · exact (hi (le_bot_iff.mp (hf.trans hk.le))).elim
    · exact Nat.add_lt_add_left h _
  let j : m ⟶ twistedArrowOrdinal.obj m := SimplexCategory.Hom.mk ⟨a, ha.monotone⟩
  obtain ⟨r, hr⟩ := ordinalRetract j ha
  refine ⟨j, r, hr, ?_⟩
  · apply SimplexCategory.Hom.ext
    refine DFunLike.ext _ _ fun i ↦ ?_
    change (twistedCut m).toOrderHom (a i) = f.toOrderHom i
    dsimp only [a]
    split_ifs with h
    · exact (congrArg (fun g : m ⟶ ⦋1⦌ ↦ g.toOrderHom i) (cutLeft m)).trans h.symm
    · refine (congrArg (fun g : m ⟶ ⦋1⦌ ↦ g.toOrderHom i) (cutRight m)).trans ?_
      change (1 : Fin 2) = f.toOrderHom i
      generalize f.toOrderHom i = k at *
      fin_cases k <;> simp_all

/-- Restrict a twisted indexing simplex and remember the induced cut. -/
@[expose] def cutPiece {m d : SimplexCategory} (x : K.obj (op (twistedArrowOrdinal.obj d)))
    (j : m ⟶ twistedArrowOrdinal.obj d) : (K ⊗ (Δ[1] : SSet.{u})).obj (op m) :=
  (K.map j.op x, stdSimplex.objEquiv.symm (j ≫ twistedCut d))

/-- Every simplex in the cylinder is a piece of a twisted indexing simplex,
including the pieces lying entirely in one block. -/
theorem exists_cutPiece {m : SimplexCategory} (z : (K ⊗ (Δ[1] : SSet.{u})).obj (op m)) :
    ∃ (x : K.obj (op (twistedArrowOrdinal.obj m))) (j : m ⟶ twistedArrowOrdinal.obj m),
      cutPiece x j = z := by
  obtain ⟨j, r, hj, hf⟩ := cutLift (stdSimplex.objEquiv z.2)
  refine ⟨K.map r.op z.1, j, Prod.ext ?_ ?_⟩
  · change K.map j.op (K.map r.op z.1) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hj, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  · change stdSimplex.objEquiv.symm (j ≫ twistedCut m) = _
    rw [hf, Equiv.symm_apply_apply]

/-- Compatibility on overlaps of cut pieces. This tests only equalities
between restrictions of the given simplices of `C`. -/
@[expose] def CutCompatible (s : twistedArrow K ⟶ twistedArrow C) : Prop :=
  ∀ ⦃m d e : SimplexCategory⦄ (x : K.obj (op (twistedArrowOrdinal.obj d)))
    (y : K.obj (op (twistedArrowOrdinal.obj e))) (j : m ⟶ twistedArrowOrdinal.obj d)
    (k : m ⟶ twistedArrowOrdinal.obj e), cutPiece x j = cutPiece y k →
      C.map j.op (s.app (op d) x) = C.map k.op (s.app (op e) y)

variable {s : twistedArrow K ⟶ twistedArrow C}

private def readPiece (s : twistedArrow K ⟶ twistedArrow C) {m : SimplexCategory}
    (z : (K ⊗ (Δ[1] : SSet.{u})).obj (op m)) : C.obj (op m) :=
  C.map (exists_cutPiece z).choose_spec.choose.op
    (s.app (op m) (exists_cutPiece z).choose)

private theorem readPiece_eq (h : CutCompatible s) {m d : SimplexCategory}
    (x : K.obj (op (twistedArrowOrdinal.obj d))) (j : m ⟶ twistedArrowOrdinal.obj d) :
    readPiece s (cutPiece x j) = C.map j.op (s.app (op d) x) :=
  h _ _ _ _ (exists_cutPiece (cutPiece x j)).choose_spec.choose_spec

/-- The transformation cylinder assembled from compatible pieces. -/
def CutCompatible.cylinder (h : CutCompatible s) : K ⊗ (Δ[1] : SSet.{u}) ⟶ C where
  app _ := ↾fun z ↦ readPiece s z
  naturality := by
    rintro ⟨m⟩ ⟨n⟩ f
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨x, j, rfl⟩ := exists_cutPiece z
    have he : (K ⊗ (Δ[1] : SSet.{u})).map f (cutPiece x j) = cutPiece x (f.unop ≫ j) := by
      apply Prod.ext
      · change K.map f (K.map j.op x) = K.map (f.unop ≫ j).op x
        rw [op_comp, K.map_comp]
        rfl
      · rfl
    change readPiece s ((K ⊗ (Δ[1] : SSet.{u})).map f (cutPiece x j)) =
      C.map f (readPiece s (cutPiece x j))
    rw [he]
    rw [readPiece_eq h, readPiece_eq h, op_comp, Functor.map_comp]
    rfl

/-- Reading the cylinder on any cut, not just the chosen presentation. -/
theorem CutCompatible.cylinder_app (h : CutCompatible s) {m d : SimplexCategory}
    (x : K.obj (op (twistedArrowOrdinal.obj d))) (j : m ⟶ twistedArrowOrdinal.obj d) :
    h.cylinder.app (op m) (cutPiece x j) = C.map j.op (s.app (op d) x) :=
  readPiece_eq h x j

private theorem leftPiece {m : SimplexCategory} (x : K.obj (op (twistedArrowOrdinal.obj m))) :
    cutPiece x (inl' m m) = ι₀.app (op m) (K.map (inl' m m).op x) := by
  unfold cutPiece
  rw [cutLeft]
  rfl

private theorem rightPiece {m : SimplexCategory} (x : K.obj (op (twistedArrowOrdinal.obj m))) :
    cutPiece x (inr' m m) = ι₁.app (op m) (K.map (inr' m m).op x) := by
  unfold cutPiece
  rw [cutRight]
  rfl

variable {Z E : K ⟶ C}

/-- The bottom of the assembled cylinder is the original diagram. -/
theorem CutCompatible.source (h : CutCompatible s)
    (hz : s ≫ twistedArrowSource C = twistedArrowSource K ≫ Z) : ι₀ ≫ h.cylinder = Z := by
  apply SSet.hom_ext
  rintro ⟨m⟩
  apply ConcreteCategory.hom_ext
  intro a
  obtain ⟨r, hr⟩ := ordinalRetract (inl' m m) (by
    intro i j hij
    rw [inl'_eval, inl'_eval]
    exact hij)
  let x := K.map r.op a
  have e : K.map (inl' m m).op x = a := by
    unfold x
    rw [← ConcreteCategory.comp_apply, ← K.map_comp, ← op_comp, hr, op_id, K.map_id]
    rfl
  have hx := h.cylinder_app x (inl' m m)
  rw [leftPiece] at hx
  rw [← e]
  exact hx.trans (congrArg (fun g : twistedArrow K ⟶ C ↦ g.app (op m) x) hz)

/-- The top of the assembled cylinder is the original target diagram. -/
theorem CutCompatible.target (h : CutCompatible s)
    (he : s ≫ twistedArrowTarget C = twistedArrowTarget K ≫ opFunctor.map E) :
    ι₁ ≫ h.cylinder = E := by
  apply SSet.hom_ext
  rintro ⟨m⟩
  apply ConcreteCategory.hom_ext
  intro a
  obtain ⟨r, hr⟩ := ordinalRetract (inr' m m) (by
    intro i j hij
    rw [inr'_eval, inr'_eval]
    exact Nat.add_lt_add_left hij _)
  let x := K.map r.op a
  have e : K.map (inr' m m).op x = a := by
    unfold x
    rw [← ConcreteCategory.comp_apply, ← K.map_comp, ← op_comp, hr, op_id, K.map_id]
    rfl
  have hx := h.cylinder_app x (inr' m m)
  rw [rightPiece] at hx
  rw [← e]
  exact hx.trans (congrArg (fun g : twistedArrow K ⟶ C.op ↦ opObjEquiv (g.app (op m) x)) he)

/-- Evaluate the cylinder on both blocks of each twisted simplex. -/
def twistedCylinder (q : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) : twistedArrow K ⟶ twistedArrow C where
  app d := ↾fun x ↦ q.app (twistedArrowOrdinal.op.obj d)
    (x, stdSimplex.objEquiv.symm (twistedCut d.unop))
  naturality := by
    rintro ⟨m⟩ ⟨n⟩ f
    apply ConcreteCategory.hom_ext
    intro x
    have h := q.naturality_apply (twistedArrowOrdinal.op.map f)
      (show (K ⊗ (Δ[1] : SSet.{u})).obj (op (twistedArrowOrdinal.obj m)) from
        (x, stdSimplex.objEquiv.symm (twistedCut m)))
    have e : twistedArrowOrdinal.map f.unop ≫ twistedCut m = twistedCut n := by
      rw [twistedCut, ← twistedArrowOrdinal.map_comp]
      rfl
    change q.app _ ((twistedArrow K).map f x,
      stdSimplex.objEquiv.symm (twistedArrowOrdinal.map f.unop ≫ twistedCut m)) = _ at h
    rw [e] at h
    exact h

private theorem twistedCylinder_piece (q : K ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    {m d : SimplexCategory} (x : K.obj (op (twistedArrowOrdinal.obj d)))
    (j : m ⟶ twistedArrowOrdinal.obj d) :
    C.map j.op ((twistedCylinder q).app (op d) x) = q.app (op m) (cutPiece x j) :=
  by
    have h := q.naturality_apply j.op
      (show (K ⊗ (Δ[1] : SSet.{u})).obj (op (twistedArrowOrdinal.obj d)) from
        (x, stdSimplex.objEquiv.symm (twistedCut d)))
    exact h.symm

/-- Twisted evaluation lies over the actual source of the cylinder. -/
theorem twistedCylinder_source (q : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) :
    twistedCylinder q ≫ twistedArrowSource C = twistedArrowSource K ≫ ι₀ ≫ q := by
  apply SSet.hom_ext
  rintro ⟨m⟩
  apply ConcreteCategory.hom_ext
  intro x
  have h := twistedCylinder_piece q (d := m) x (inl' m m)
  rw [leftPiece] at h
  exact h

/-- Twisted evaluation lies over the opposite of the target. -/
theorem twistedCylinder_target (q : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) :
    twistedCylinder q ≫ twistedArrowTarget C = twistedArrowTarget K ≫ opFunctor.map (ι₁ ≫ q) := by
  apply SSet.hom_ext
  rintro ⟨m⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply opObjEquiv.injective
  have h := twistedCylinder_piece q (d := m) x (inr' m m)
  rw [rightPiece] at h
  exact h

/-- Restrictions of a cylinder agree on overlaps. -/
theorem cutCompatible_twistedCylinder (q : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) :
    CutCompatible (twistedCylinder q) := by
  intro m d e x y j k h
  rw [twistedCylinder_piece, twistedCylinder_piece, h]

/-- Reading after evaluation is strictly the identity, for any index. -/
theorem cylinder_twistedCylinder (q : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) :
    (cutCompatible_twistedCylinder q).cylinder = q := by
  apply SSet.hom_ext
  rintro ⟨m⟩
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨x, j, rfl⟩ := exists_cutPiece z
  rw [CutCompatible.cylinder_app, twistedCylinder_piece]

/-- Evaluation recovers the original twisted section on the nose. -/
theorem CutCompatible.twistedCylinder_cylinder (h : CutCompatible s) :
    twistedCylinder h.cylinder = s := by
  apply SSet.hom_ext
  rintro ⟨m⟩
  apply ConcreteCategory.hom_ext
  intro x
  have e := h.cylinder_app (d := m) x (𝟙 _)
  rw [op_id, C.map_id, cutPiece, op_id, K.map_id, Category.id_comp] at e
  exact e

/-- Identify the cylinder calculation with the canonical comparison, on all
simplices of the twisted index. -/
theorem rightTransformationsToEnd_cylinder_family
    (t : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E) :
    (sectionSpaceHomEquiv (twistedArrowProjection C) _ Δ[0]
      (t ≫ rightTransformationsToEnd Z E)).val =
      fst _ _ ≫ twistedCylinder (uncurry (SSet.yonedaEquiv.symm
        (rightMappingSpaceVertexEquiv _ _ (SSet.yonedaEquiv t)).edge)) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  rw [rightTransformationsToEnd_point_app, uncurry_eq]
  let b := (rightMappingSpaceVertexEquiv _ _ (SSet.yonedaEquiv t)).edge
  have h := SSet.yonedaEquiv_symm_app b (stdSimplex.objEquiv.symm (twistedCut d.unop))
  rw [Equiv.apply_symm_apply] at h
  exact congrArg (fun a ↦ ((ihom.ev K).app C).app (twistedArrowOrdinal.op.obj d) (z.1, a)) h.symm

private theorem cylinder_of_image
    (hz : s ≫ twistedArrowSource C = twistedArrowSource K ≫ Z)
    (he : s ≫ twistedArrowTarget C = twistedArrowTarget K ≫ opFunctor.map E)
    (t : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E)
    (ht : t ≫ rightTransformationsToEnd Z E = mappingEndPoint s hz he) :
    s = twistedCylinder (uncurry (SSet.yonedaEquiv.symm
      (rightMappingSpaceVertexEquiv _ _ (SSet.yonedaEquiv t)).edge)) := by
  have e := rightTransformationsToEnd_cylinder_family t
  rw [ht, mappingEndPoint, Equiv.apply_symm_apply] at e
  let B := twistedArrow K
  simpa only [B, lift_fst_assoc, Category.id_comp] using
    congrArg (lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫ ·) e

/-- The canonical comparison is injective on points, not merely for the
walking arrow. This does not assert injectivity on components. -/
theorem rightTransformationsToEnd_injective_points (Z E : K ⟶ C) :
    Function.Injective (fun t : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E ↦
      t ≫ rightTransformationsToEnd Z E) := by
  intro t u h
  obtain ⟨a, hz, he, ha⟩ := pointLift (u ≫ rightTransformationsToEnd Z E)
  have e := (cylinder_of_image hz he t (h.trans ha.symm)).symm.trans
    (cylinder_of_image hz he u ha.symm)
  apply SSet.yonedaEquiv.injective
  apply (rightMappingSpaceVertexEquiv _ _).injective
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  apply SSet.hom_ext
  rintro ⟨m⟩
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨x, j, rfl⟩ := exists_cutPiece z
  rw [← twistedCylinder_piece, ← twistedCylinder_piece, e]

/-- Exact strict image criterion, with unique preimage, for arbitrary diagrams. -/
theorem existsUnique_comparisonPreimage_iff_cutCompatible
    (hz : s ≫ twistedArrowSource C = twistedArrowSource K ≫ Z)
    (he : s ≫ twistedArrowTarget C = twistedArrowTarget K ≫ opFunctor.map E) :
    (∃! t : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E,
      t ≫ rightTransformationsToEnd Z E = mappingEndPoint s hz he) ↔ CutCompatible s := by
  constructor
  · rintro ⟨t, ht, _⟩
    rw [cylinder_of_image hz he t ht]
    exact cutCompatible_twistedCylinder _
  · intro h
    obtain ⟨t, ht⟩ := exists_transformation h.cylinder (h.source hz) (h.target he)
    have eq : t ≫ rightTransformationsToEnd Z E = mappingEndPoint s hz he := by
      apply (sectionSpaceHomEquiv (twistedArrowProjection C) _ Δ[0]).injective
      apply Subtype.ext
      rw [rightTransformationsToEnd_cylinder_family, ht, Equiv.symm_apply_apply,
        uncurry_curry, h.twistedCylinder_cylinder, mappingEndPoint, Equiv.apply_symm_apply]
    exact ⟨t, eq, fun _ e ↦ rightTransformationsToEnd_injective_points Z E (e.trans eq.symm)⟩

/-- A one-simplex-at-a-time test: after restricting a single twisted
simplex by `j`, pad it back to two equal blocks using `r`. Reading that
padded simplex along `k` must give the same simplex in the target. -/
@[expose] def CutNormalized (s : twistedArrow K ⟶ twistedArrow C) : Prop :=
  ∀ ⦃m d : SimplexCategory⦄ (x : K.obj (op (twistedArrowOrdinal.obj d)))
    (j : m ⟶ twistedArrowOrdinal.obj d) (k : m ⟶ twistedArrowOrdinal.obj m)
    (r : twistedArrowOrdinal.obj m ⟶ m), k ≫ r = 𝟙 m →
      k ≫ twistedCut m = j ≫ twistedCut d →
        C.map j.op (s.app (op d) x) =
          C.map k.op (s.app (op m) (K.map r.op (K.map j.op x)))

/-- Local normalization implies agreement even between unrelated twisted
simplices. In the converse direction, padding does not change a cut piece. -/
theorem cutCompatible_iff_cutNormalized : CutCompatible s ↔ CutNormalized s := by
  constructor
  · intro h m d x j k r hr hk
    apply h
    unfold cutPiece
    rw [hk, ← ConcreteCategory.comp_apply, ← K.map_comp, ← op_comp, hr, op_id, K.map_id]
    rfl
  · intro h m d e x y j l he
    have h₁ : K.map j.op x = K.map l.op y := congrArg Prod.fst he
    have h₂ : j ≫ twistedCut d = l ≫ twistedCut e :=
      stdSimplex.objEquiv.symm.injective (congrArg Prod.snd he)
    obtain ⟨k, r, hr, hk⟩ := cutLift (j ≫ twistedCut d)
    rw [h x j k r hr hk, h y l k r hr (hk.trans h₂), h₁]

/-- Point-surjectivity up to homotopy is exactly normalization in the
literal end. The right side asks only for equations on simplices of a
homotopic section, without supplying a transformation or a classifier. -/
theorem exists_comparisonHomotopy_iff_cutNormalized
    (p : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    (∃ t : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E,
      Nonempty (SSet.Homotopy (t ≫ rightTransformationsToEnd Z E) p)) ↔
    ∃ (a : twistedArrow K ⟶ twistedArrow C)
      (hz : a ≫ twistedArrowSource C = twistedArrowSource K ≫ Z)
      (he : a ≫ twistedArrowTarget C = twistedArrowTarget K ≫ opFunctor.map E),
      CutNormalized a ∧ Nonempty (SSet.Homotopy (mappingEndPoint a hz he) p) := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨a, hz, he, ha⟩ := pointLift (t ≫ rightTransformationsToEnd Z E)
    refine ⟨a, hz, he, cutCompatible_iff_cutNormalized.mp ?_, ha.symm ▸ ht⟩
    rw [cylinder_of_image hz he t ha.symm]
    exact cutCompatible_twistedCylinder _
  · rintro ⟨a, hz, he, ha, h⟩
    obtain ⟨t, ht, _⟩ := (existsUnique_comparisonPreimage_iff_cutCompatible hz he).2
      (cutCompatible_iff_cutNormalized.mpr ha)
    exact ⟨t, ht.symm ▸ h⟩

end
end HigherToposTheory.WeakExponentialLimit

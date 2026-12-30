module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonBoundaryTransport
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrow
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonDescent

/-!
# A finite normalization test on the triangle

The twisted triangle is covered by four two-simplices. Their untwisted
labels are `000|012`, `001|112`, `011|122`, `012|222`. Within each one
we ask only that the five-simplex in the target repeat the corresponding
vertices by degeneracies within each block. On consecutive overlaps the
common mixed labels are all represented by the shared twisted edge. This
makes the four degeneracy tests sufficient for global cut compatibility.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit
noncomputable section
variable {C : SSet.{u}}

@[expose] def triangleWord : Fin 4 → Fin 6 → Fin 3 :=
  ![![0,0,0,0,1,2], ![0,0,1,1,1,2], ![0,1,1,1,2,2], ![0,1,2,2,2,2]]

@[expose] def triangleChamber (k : Fin 4) : twistedArrowOrdinal.obj ⦋2⦌ ⟶ ⦋2⦌ :=
  SimplexCategory.Hom.mk ⟨triangleWord k, (by decide :
    ∀ k : Fin 4, ∀ ⦃i j : Fin 6⦄, i ≤ j → triangleWord k i ≤ triangleWord k j) k⟩

abbrev triangleCell (k : Fin 4) : (twistedArrow (Δ[2] : SSet.{u})) _⦋2⦌ :=
  stdSimplex.objEquiv.symm (triangleChamber k)

@[expose] def triangleCollapse : Fin 4 → Fin 6 → Fin 6 :=
  ![![0,0,0,3,4,5], ![0,0,2,3,3,5], ![0,1,1,3,4,4], ![0,1,2,3,3,3]]

@[expose] def triangleRepeatMap (k : Fin 4) : ⦋5⦌ ⟶ ⦋5⦌ :=
  SimplexCategory.Hom.mk ⟨triangleCollapse k, (by decide :
    ∀ k : Fin 4, ∀ ⦃i j : Fin 6⦄, i ≤ j → triangleCollapse k i ≤ triangleCollapse k j) k⟩

/-- Four equations on five-simplices, identifying repetitions *within*
each block, not across the cut. -/
@[expose] def TriangleRepeats (a : twistedArrow Δ[2] ⟶ twistedArrow C) : Prop :=
  ∀ k : Fin 4, C.map (triangleRepeatMap k).op (a.app _ (triangleCell k)) = a.app _ (triangleCell k)

private theorem chamber_cover {d : SimplexCategory} (x : twistedArrowOrdinal.obj d ⟶ ⦋2⦌) :
    ∃ (k : Fin 4) (p : d ⟶ ⦋2⦌), x = twistedArrowOrdinal.map p ≫ triangleChamber k := by
  let L (i : Fin (d.len+1)) : Fin 3 := x.toOrderHom (l i)
  let R (i : Fin (d.len+1)) : Fin 3 := x.toOrderHom (r i.rev)
  have ml : Monotone L := fun _ _ h ↦ x.toOrderHom.monotone ((l (d := d)).monotone h)
  have mr : Antitone R := fun _ _ h ↦ x.toOrderHom.monotone ((r (d := d)).monotone
    (Fin.rev_le_rev.mpr h))
  have lr (i j) : L i ≤ R j := by
    apply x.toOrderHom.monotone
    change (l i).val ≤ (r j.rev).val
    rw [AugmentedSimplexCategory.inl'_eval, AugmentedSimplexCategory.inr'_eval]
    change i.val ≤ d.len + 1 + j.rev.val
    omega
  let rank (i : Fin (d.len+1)) : Fin 3 := ⟨(L i).val + (2 - (R i).val), by
    have := lr i i; omega⟩
  let p : d ⟶ ⦋2⦌ := SimplexCategory.Hom.mk ⟨rank, by
    intro i j h
    have := ml h
    have := mr h
    change (L i).val + (2 - (R i).val) ≤ (L j).val + (2 - (R j).val); omega⟩
  have cover : ∃ k, ∀ i, L i = triangleWord k (l (rank i)) ∧ R i = triangleWord k (r (rank i).rev) := by
    let fits (k : Fin 4) (a b : Fin 3) (h : a ≤ b) : Prop :=
      let v : Fin 3 := ⟨a.val + (2 - b.val), by omega⟩
      a = triangleWord k (l v) ∧ b = triangleWord k (r v.rev)
    by_cases h : ∀ i, L i = 0
    · exact ⟨0, fun i ↦ (by unfold fits; decide :
        ∀ a b, ∀ h : a ≤ b, a = 0 → fits 0 a b h) _ _ (lr i i) (h i)⟩
    push Not at h
    obtain ⟨s, hs⟩ := h
    by_cases h : ∀ i, R i = 2
    · exact ⟨3, fun i ↦ (by unfold fits; decide :
        ∀ a b, ∀ h : a ≤ b, b = 2 → fits 3 a b h) _ _ (lr i i) (h i)⟩
    push Not at h
    obtain ⟨t, ht⟩ := h
    have u (i) : L i ≤ 1 := by have := lr i t; omega
    have v (i) : 1 ≤ R i := by have := lr s i; omega
    by_cases e : ∃ i, L i = 0 ∧ R i = 1
    · obtain ⟨j, hj, hj'⟩ := e
      refine ⟨1, fun i ↦ (by unfold fits; decide :
        ∀ a b, ∀ h : a ≤ b, a ≤ 1 → 1 ≤ b → (a = 0 ∨ b = 1) → fits 1 a b h)
          _ _ (lr i i) (u i) (v i) ?_⟩
      rcases le_total i j with e | e
      · left; have := ml e; omega
      · right; have := mr e; have := v i; omega
    exact ⟨2, fun i ↦ (by unfold fits; decide :
      ∀ a b, ∀ h : a ≤ b, a ≤ 1 → 1 ≤ b → ¬(a = 0 ∧ b = 1) → fits 2 a b h)
        _ _ (lr i i) (u i) (v i) (fun w ↦ e ⟨i,w⟩)⟩
  obtain ⟨k, h⟩ := cover
  refine ⟨k, p, ?_⟩
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun j ↦ ?_
  change x.toOrderHom j = (triangleChamber k).toOrderHom ((twistedArrowOrdinal.map p).toOrderHom j)
  by_cases hj : j.val < d.len + 1
  · let i : Fin (d.len+1) := ⟨j.val, hj⟩
    have hi : l i = j := Fin.ext (congrArg Fin.val (AugmentedSimplexCategory.inl'_eval d d i))
    rw [← hi, mapL]
    exact (h i).1
  · have hj' := j.isLt
    change j.val < d.len + d.len + 1 + 1 at hj'
    let i : Fin (d.len + 1) := ⟨j.val - (d.len + 1), by omega⟩
    have hi : r i = j := by
      apply Fin.ext
      rw [AugmentedSimplexCategory.inr'_eval]
      change d.len + 1 + i.val = j.val
      dsimp [i]; omega
    rw [← hi, mapR, SimplexCategory.rev_map_apply]
    have e := (h i.rev).2
    unfold R at e
    rw [Fin.rev_rev] at e
    exact e

private def lab (k : Fin 4) (i : Fin 6) : Fin 3 × Fin 2 :=
  (triangleWord k i, if i.val < 3 then 0 else 1)

private def shared (k : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ (if k = 1 then 1 else 2)
private def project (k : Fin 3) : ⦋5⦌ ⟶ ⦋3⦌ :=
  if k = 1 then SimplexCategory.σ 0 ≫ SimplexCategory.σ 2
  else twistedArrowOrdinal.map (SimplexCategory.σ (1 : Fin 2))

private theorem share_chamber (k : Fin 3) :
    twistedArrowOrdinal.map (shared k) ≫ triangleChamber k.castSucc =
      twistedArrowOrdinal.map (shared k) ≫ triangleChamber k.succ := by
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun i ↦ ?_
  fin_cases k <;> fin_cases i <;> rfl

private def shrink (k : Fin 3) : ⦋5⦌ ⟶ ⦋5⦌ :=
  project k ≫ twistedArrowOrdinal.map (shared k)

private theorem project_lab (k : Fin 3) (m : Fin 4) (h : k.castSucc < m) (i j : Fin 6)
    (he : lab k.castSucc i = lab m j) :
    lab k.castSucc ((shrink k).toOrderHom i) = lab k.castSucc i ∧
    lab k.succ ((shrink k).toOrderHom i) = lab m j := by
  revert he i j h m k
  decide

private abbrev valCell (a : twistedArrow Δ[2] ⟶ twistedArrow C) (k : Fin 4) : C _⦋5⦌ :=
  a.app (op ⦋2⦌) (triangleCell k)

private theorem share_value (a : twistedArrow Δ[2] ⟶ twistedArrow C) (k : Fin 3) :
    C.map (shrink k).op (valCell a k.castSucc) = C.map (shrink k).op (valCell a k.succ) := by
  have h : (twistedArrow (Δ[2] : SSet.{u})).map (shared k).op (triangleCell k.castSucc) =
      (twistedArrow (Δ[2] : SSet.{u})).map (shared k).op (triangleCell k.succ) :=
    congrArg stdSimplex.objEquiv.symm (share_chamber k)
  have e := congrArg (a.app (op ⦋1⦌)) h
  rw [a.naturality_apply, a.naturality_apply] at e
  rw [shrink, op_comp, C.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  exact congrArg (C.map (project k).op) e

private theorem same_cell {a : twistedArrow Δ[2] ⟶ twistedArrow C} (h : TriangleRepeats a)
    {d : SimplexCategory} (k : Fin 4) (p q : d ⟶ ⦋5⦌)
    (he : ∀ i, lab k (p.toOrderHom i) = lab k (q.toOrderHom i)) :
    C.map p.op (valCell a k) = C.map q.op (valCell a k) := by
  have hh : p ≫ triangleRepeatMap k = q ≫ triangleRepeatMap k := by
    apply SimplexCategory.Hom.ext
    refine DFunLike.ext _ _ fun i ↦ ?_
    exact (by decide : ∀ k i j, lab k i = lab k j → triangleCollapse k i = triangleCollapse k j) _ _ _ (he i)
  have e : C.map (triangleRepeatMap k).op (valCell a k) = valCell a k := h k
  rw [← e, ← ConcreteCategory.comp_apply, ← C.map_comp, ← op_comp, hh, op_comp,
    C.map_comp, ConcreteCategory.comp_apply]

private theorem compare_cell {a : twistedArrow Δ[2] ⟶ twistedArrow C} (h : TriangleRepeats a)
    {d : SimplexCategory} (k m : Fin 4) (hk : k ≤ m) (p q : d ⟶ ⦋5⦌)
    (he : ∀ i, lab k (p.toOrderHom i) = lab m (q.toOrderHom i)) :
    C.map p.op (valCell a k) = C.map q.op (valCell a m) := by
  rcases hk.eq_or_lt with rfl | lt
  · exact same_cell h k p q he
  let l : Fin 3 := ⟨k.val, by omega⟩
  have hl (i) := project_lab l m lt _ _ (he i)
  refine (same_cell h k p (p ≫ shrink l) (fun i ↦ (hl i).1.symm)).trans ?_
  refine Eq.trans ?_ (compare_cell h l.succ m (by change k.val + 1 ≤ m.val; omega) (p ≫ shrink l) q
    (fun i ↦ (hl i).2))
  rw [op_comp, C.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  exact congrArg (C.map p.op) (share_value a l)
termination_by 3 - k.val
decreasing_by change 3 - (k.val + 1) < 3 - k.val; omega

private theorem label_cell {m d : SimplexCategory}
    (x : (Δ[2] : SSet.{u}).obj (op (twistedArrowOrdinal.obj d)))
    (j : m ⟶ twistedArrowOrdinal.obj d) (k : Fin 4) (p : d ⟶ ⦋2⦌)
    (hx : stdSimplex.objEquiv x = twistedArrowOrdinal.map p ≫ triangleChamber k) (i : Fin (m.len+1)) :
    lab k ((j ≫ twistedArrowOrdinal.map p).toOrderHom i) =
      (stdSimplex.asOrderHom (cutPiece x j).1 i, stdSimplex.asOrderHom (cutPiece x j).2 i) := by
  apply Prod.ext
  · exact congrArg (fun a ↦ (a : twistedArrowOrdinal.obj d ⟶ ⦋2⦌).toOrderHom (j.toOrderHom i)) hx.symm
  · have e : twistedArrowOrdinal.map p ≫ twistedCut ⦋2⦌ = twistedCut d := by
      rw [twistedCut, ← twistedArrowOrdinal.map_comp]; rfl
    have l : ∀ a : Fin 6, (lab k a).2 = (twistedCut ⦋2⦌).toOrderHom a := by
      intro a; fin_cases a <;> rfl
    exact (l _).trans (congrArg (fun a ↦ a.toOrderHom (j.toOrderHom i)) e)

private theorem read_cell (a : twistedArrow Δ[2] ⟶ twistedArrow C) {m d : SimplexCategory}
    (x : (Δ[2] : SSet.{u}).obj (op (twistedArrowOrdinal.obj d)))
    (j : m ⟶ twistedArrowOrdinal.obj d) (k : Fin 4) (p : d ⟶ ⦋2⦌)
    (hx : stdSimplex.objEquiv x = twistedArrowOrdinal.map p ≫ triangleChamber k) :
    C.map j.op (a.app (op d) x) = C.map (j ≫ twistedArrowOrdinal.map p).op (valCell a k) := by
  have e : x = (twistedArrow (Δ[2] : SSet.{u})).map p.op (triangleCell k) :=
    stdSimplex.objEquiv.injective hx
  rw [e, a.naturality_apply, op_comp, C.map_comp, ConcreteCategory.comp_apply]
  rfl

/-- The exact normalized-image test, without any assumption on the target. -/
theorem triangleRepeats_iff_cutNormalized (a : twistedArrow Δ[2] ⟶ twistedArrow C) :
    TriangleRepeats a ↔ CutNormalized a := by
  rw [← cutCompatible_iff_cutNormalized]
  constructor
  · intro h m d e x y j t he
    obtain ⟨k, p, hp⟩ := chamber_cover (stdSimplex.objEquiv x)
    obtain ⟨l, q, hq⟩ := chamber_cover (stdSimplex.objEquiv y)
    have w (i) : lab k ((j ≫ twistedArrowOrdinal.map p).toOrderHom i) =
        lab l ((t ≫ twistedArrowOrdinal.map q).toOrderHom i) := by
      rw [label_cell x j k p hp, label_cell y t l q hq, he]
    rw [read_cell a x j k p hp, read_cell a y t l q hq]
    rcases le_total k l with hk | hk
    · exact compare_cell h k l hk _ _ w
    · exact (compare_cell h l k hk (t ≫ twistedArrowOrdinal.map q) (j ≫ twistedArrowOrdinal.map p) (fun i ↦ (w i).symm)).symm
  · intro h k
    have e : cutPiece (K := Δ[2]) (d := ⦋2⦌) (triangleCell.{u} k) (triangleRepeatMap k) =
        cutPiece (K := Δ[2]) (d := ⦋2⦌) (triangleCell k) (𝟙 _) := by
      apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> apply SimplexCategory.Hom.ext <;>
        refine DFunLike.ext _ _ fun i ↦ ?_ <;> fin_cases k <;> fin_cases i <;> rfl
    have w := h (d := ⦋2⦌) (e := ⦋2⦌) (triangleCell k) (triangleCell k) (triangleRepeatMap k) (𝟙 _) e
    erw [op_id, C.map_id] at w
    exact w

local notation "tw" => Functor.whiskerLeft twistedArrowOrdinal.op

/-- A stationary triangle lift with just four degeneracy requirements on
its initial face. In particular, no comparison preimage is part of the data. -/
@[expose] def RepeatsRel (a : twistedArrow Δ[2] ⟶ twistedArrow C) : Prop :=
  ∃ H : twistedArrow Δ[2] ⊗ Δ[1] ⟶ twistedArrow C,
    ι₁ ≫ H = a ∧ H ≫ twistedArrowProjection C = fst _ _ ≫ a ≫ twistedArrowProjection C ∧
    TriangleRepeats (ι₀ ≫ H) ∧
    tw (boundary 2).ι ▷ Δ[1] ≫ H = fst _ _ ≫ tw (boundary 2).ι ≫ a

theorem repeatsRel_iff_normalizesRel (a : twistedArrow Δ[2] ⟶ twistedArrow C) :
    RepeatsRel a ↔ NormalizesRel (boundary 2).ι a := by
  simp only [RepeatsRel, NormalizesRel, IsCutNormalization, triangleRepeats_iff_cutNormalized,
    and_assoc]

/-- For arbitrary quasicategory targets this suffices to extend the *original*
prescribed homotopy, even when all three sides move. -/
theorem extendsCutNormalizations_triangle_of_repeatsRel [C.Quasicategory]
    (Z E : Δ[2] ⟶ C)
    (h : ∀ a : twistedArrow Δ[2] ⟶ twistedArrow C,
      a ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z →
      a ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E →
      CutNormalized (tw (boundary 2).ι ≫ a) → RepeatsRel a)
    (a : twistedArrow Δ[2] ⟶ twistedArrow C)
    (hz : a ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z)
    (he : a ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E) :
    ExtendsCutNormalizations (boundary 2).ι a :=
  (extendsCutNormalizations_iff_normalizesRel _ (rightFibrations_twistedArrowProjection C) Z E).mpr
    (fun b p q r ↦ (repeatsRel_iff_normalizesRel b).mp (h b p q r)) a hz he

end
end HigherToposTheory.WeakExponentialLimit

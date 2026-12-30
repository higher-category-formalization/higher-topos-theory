module

import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonEdgeCoskeleton
import all Examples.WeakExponentialEndComparisonRelativeEdge
import all Examples.WeakExponentialEndComparisonDescent
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrow
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonDescent

/-! The matrix target and its twisted arrows both admit edge presentations.
On the triangle a mixed entry on the interior edge `02 → 11` forces a
nonstationary normalization, even with the entire boundary fixed. -/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.WeakExponentialLimit LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev Idx (d : SimplexCategory) := Fin (d.len + 1)

private theorem presentedMatrices {Y : SSet.{0}} {V : Type}
    (a : ∀ d : SimplexCategory, Y.obj (op d) ≃ (Idx d → Idx d → V))
    (ha : ∀ {d e : SimplexCategory} (p : d ⟶ e) (x : Y.obj (op e)) (i j : Idx d),
      a d (Y.map p.op x) i j = a e x (p.toOrderHom i) (p.toOrderHom j)) :
    PresentedByEdges Y := by
  intro X b hb
  let t {d : SimplexCategory} (x : X.obj (op d)) (i j : Idx d) :=
    if h : i ≤ j then a _ (b (X.map (SimplexCategory.mkOfLe i j h).op x)) 0 1
    else a _ (b (X.map (SimplexCategory.mkOfLe j i (le_of_not_ge h)).op x)) 1 0
  have eval {d : SimplexCategory} (x : X.obj (op d)) (p : ⦋1⦌ ⟶ d) (i j : Fin 2) :
      t x (p.toOrderHom i) (p.toOrderHom j) = a _ (b (X.map p.op x)) i j := by
    have e (r : ⦋1⦌ ⟶ ⦋1⦌) (k l : Fin 2) :
        a _ (b (X.map (r ≫ p).op x)) k l = a _ (b (X.map p.op x)) (r.toOrderHom k) (r.toOrderHom l) := by
      rw [op_comp, X.map_comp, ConcreteCategory.comp_apply, hb, ha]
    unfold t
    split_ifs with h
    · by_cases hij : i ≤ j
      · let r := SimplexCategory.mkOfLe i j hij
        have w : SimplexCategory.mkOfLe _ _ h = r ≫ p := by
          apply SimplexCategory.Hom.ext
          refine DFunLike.ext _ _ fun k ↦ ?_
          fin_cases k <;> rfl
        rw [w]; exact e r 0 1
      · have eq := le_antisymm h (p.toOrderHom.monotone (le_of_not_ge hij))
        have w (k : Fin 2) (hk : p.toOrderHom i = p.toOrderHom k) :
            SimplexCategory.mkOfLe _ _ h = SimplexCategory.const _ _ k ≫ p := by
          apply SimplexCategory.Hom.ext
          refine DFunLike.ext _ _ fun l ↦ ?_
          fin_cases l
          · exact hk
          · exact eq.symm.trans hk
        have co : p = SimplexCategory.const _ _ i ≫ p := by
          apply SimplexCategory.Hom.ext
          refine DFunLike.ext _ _ fun l ↦ ?_
          rcases (by decide : ∀ i j l : Fin 2, ¬ i ≤ j → l = i ∨ l = j) i j l hij with rfl | rfl
          · rfl
          · exact eq.symm
        have ee := e (SimplexCategory.const _ _ i) i j
        rw [← co] at ee
        rw [w i rfl, e]
        exact ee.symm
    · have hij : j ≤ i := le_of_not_ge (fun h' ↦ h (p.toOrderHom.monotone h'))
      let r := SimplexCategory.mkOfLe j i hij
      have w : SimplexCategory.mkOfLe _ _ (le_of_not_ge h) = r ≫ p := by
        apply SimplexCategory.Hom.ext
        refine DFunLike.ext _ _ fun k ↦ ?_
        fin_cases k <;> rfl
      rw [w]; exact e r 1 0
  have read {d : SimplexCategory} (x : X.obj (op d)) (p : ⦋1⦌ ⟶ d) :
      Y.map p.op ((a d).symm (t x)) = b (X.map p.op x) := by
    apply (a _).injective
    funext i j
    rw [ha, Equiv.apply_symm_apply, eval]
  have ext {d : SimplexCategory} {x y : Y.obj (op d)}
      (h : ∀ p : ⦋1⦌ ⟶ d, Y.map p.op x = Y.map p.op y) : x = y := by
    apply (a _).injective
    funext i j
    have e (p : ⦋1⦌ ⟶ d) (k l : Fin 2) := congrArg (fun z ↦ a _ z k l) (h p)
    simp only [ha] at e
    rcases le_total i j with h | h
    · exact e (SimplexCategory.mkOfLe _ _ h) 0 1
    · exact e (SimplexCategory.mkOfLe _ _ h) 1 0
  let f : X ⟶ Y := {
    app := fun d ↦ ↾fun x ↦ (a d.unop).symm (t x)
    naturality := by
      rintro ⟨d⟩ ⟨e⟩ p
      apply ConcreteCategory.hom_ext
      intro x
      apply ext
      intro r
      change Y.map r.op ((a e).symm (t (X.map p x))) = Y.map r.op (Y.map p ((a d).symm (t x)))
      rw [read, ← ConcreteCategory.comp_apply, ← X.map_comp, ← ConcreteCategory.comp_apply,
        ← Y.map_comp]
      exact (read x (r ≫ p.unop)).symm }
  refine ⟨f, fun x ↦ ?_, fun g hg ↦ ?_⟩
  · change (a _).symm (t x) = _
    simpa only [op_id, X.map_id, Y.map_id, ConcreteCategory.id_apply] using read x (𝟙 _)
  · apply SSet.hom_ext
    rintro ⟨d⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply ext
    intro p
    rw [← g.naturality_apply, hg]
    exact (read x p).symm

private theorem matrixEdges : PresentedByEdges matrixSet :=
  presentedMatrices (V := Fin 3) (fun _ ↦ Equiv.refl _) (fun _ _ _ _ ↦ rfl)

private def block (d : SimplexCategory) (i : Idx d) (b : Bool) : Idx (twistedArrowOrdinal.obj d) :=
  if b then r i.rev else l i

private theorem block_map {d e : SimplexCategory} (p : d ⟶ e) (i : Idx d) (b : Bool) :
    (twistedArrowOrdinal.map p).toOrderHom (block d i b) = block e (p.toOrderHom i) b := by
  cases b
  · exact mapL p i
  · simp only [block, ite_true, mapR, SimplexCategory.rev_map_apply, Fin.rev_rev]
    rfl

private def blocks (d : SimplexCategory) : Idx d × Bool ≃ Idx (twistedArrowOrdinal.obj d) :=
  Equiv.ofBijective (fun z ↦ block d z.1 z.2) (by
    constructor
    · rintro ⟨i, b⟩ ⟨j, c⟩ h
      have e := congrArg Fin.val h
      cases b <;> cases c <;> simp only [block, Bool.false_eq_true, ite_false, ite_true,
        AugmentedSimplexCategory.inl'_eval, AugmentedSimplexCategory.inr'_eval] at e
      · exact Prod.ext (Fin.ext e) rfl
      · change i.val = d.len + 1 + j.rev.val at e; omega
      · change d.len + 1 + i.rev.val = j.val at e; omega
      · change d.len + 1 + i.rev.val = d.len + 1 + j.rev.val at e
        exact Prod.ext (Fin.rev_injective (Fin.ext (Nat.add_left_cancel e))) rfl
    · intro j
      by_cases h : j.val < d.len + 1
      · exact ⟨(⟨j.val, h⟩, false), Fin.ext (congrArg Fin.val
          (AugmentedSimplexCategory.inl'_eval d d ⟨j.val, h⟩))⟩
      · have hj := j.isLt
        change j.val < d.len + d.len + 1 + 1 at hj
        let i : Idx d := ⟨j.val - (d.len + 1), by omega⟩
        refine ⟨(i.rev, true), Fin.ext ?_⟩
        simp only [block, ite_true, Fin.rev_rev, AugmentedSimplexCategory.inr'_eval]
        change d.len + 1 + i.val = j.val
        dsimp [i]; omega)

private def twistedEntries (d : SimplexCategory) : (twistedArrow matrixSet).obj (op d) ≃
    (Idx d → Idx d → Bool → Bool → Fin 3) where
  toFun x i j b c := x (block d i b) (block d j c)
  invFun y i j := y ((blocks d).symm i).1 ((blocks d).symm j).1
    ((blocks d).symm i).2 ((blocks d).symm j).2
  left_inv x := by
    funext i j
    exact congrArg₂ x ((blocks d).apply_symm_apply i) ((blocks d).apply_symm_apply j)
  right_inv y := by
    funext i j b c
    dsimp
    rw [show block d i b = blocks d (i,b) from rfl, show block d j c = blocks d (j,c) from rfl,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem twistedMatrixEdges : PresentedByEdges (twistedArrow matrixSet) := by
  apply presentedMatrices twistedEntries
  intro d e p x i j
  funext b c
  exact congrArg₂ x (block_map p i b) (block_map p j c)

local notation "tw" => Functor.whiskerLeft twistedArrowOrdinal.op
private abbrev tri := (Δ[2] : SSet.{0})
private abbrev arr := twistedArrow tri
private abbrev matrices := twistedArrow matrixSet
private abbrev bd := tw (boundary.{0} 2).ι

private def row : tri ⟶ matrixSet := SSet.yonedaEquiv.symm (fun i _ ↦ i)
private abbrev base := twistedCylinder (fst tri (Δ[1] : SSet.{0}) ≫ row)

private def isInteriorEdge (x : arr _⦋1⦌) : Prop :=
  stdSimplex.asOrderHom x 0 = 0 ∧ stdSimplex.asOrderHom x 1 = 1 ∧ stdSimplex.asOrderHom x 3 = 2

open Classical in
private def alter (x : arr _⦋1⦌) : matrices _⦋1⦌ := fun i j ↦
  if i = 0 ∧ j = 2 ∧ isInteriorEdge x then 2 else base.app (op ⦋1⦌) x i j

private theorem altered : ∃ a : arr ⟶ matrices, ∀ x, a.app (op ⦋1⦌) x = alter x := by
  apply ExistsUnique.exists (twistedMatrixEdges arr alter _)
  intro r x
  rcases endoOne r with rfl | ⟨k, rfl⟩
  · rw [op_id, arr.map_id, matrices.map_id]; rfl
  let p := SimplexCategory.const ⦋1⦌ ⦋1⦌ k
  have h : ¬ isInteriorEdge (arr.map p.op x) := by
    intro w
    have eq : stdSimplex.asOrderHom (arr.map p.op x) 0 = stdSimplex.asOrderHom (arr.map p.op x) 1 := by
      unfold p
      fin_cases k <;> rfl
    exact (by decide : (0 : Fin 3) ≠ 1) (w.1.symm.trans (eq.trans w.2.1))
  have e : alter (arr.map p.op x) = base.app _ (arr.map p.op x) := by
    funext i j
    simp only [alter, h, and_false, ite_false]
  rw [e, base.naturality_apply]
  funext i j
  let f := (twistedArrowOrdinal.map p).toOrderHom
  have hh : ¬ (f i = 0 ∧ f j = 2) := by
    unfold f p
    fin_cases k <;> revert i j <;> decide
  change _ = alter x (f i) (f j)
  unfold alter
  rw [ite_eq_right (fun z ↦ hh ⟨z.1, z.2.1⟩)]
  rfl

private def triSection : arr ⟶ matrices := altered.choose

private theorem triSection_boundary : bd ≫ triSection = bd ≫ base := by
  apply twistedMatrixEdges.ext
  intro x
  have h : ¬ isInteriorEdge (bd.app (op ⦋1⦌) x) := by
    intro hi
    obtain ⟨i, h⟩ := (mem_boundary_iff_notMem_range x.val).mp x.property
    apply h
    fin_cases i
    · exact ⟨0, hi.1⟩
    · exact ⟨1, hi.2.1⟩
    · exact ⟨3, hi.2.2⟩
  change triSection.app _ (bd.app _ x) = base.app _ (bd.app _ x)
  rw [triSection, altered.choose_spec]
  funext i j
  simp only [alter, h, and_false, ite_false]

private theorem triSection_source : triSection ≫ twistedArrowSource matrixSet =
    twistedArrowSource tri ≫ row := by
  have w : base ≫ twistedArrowSource matrixSet = twistedArrowSource tri ≫ row := by
    rw [twistedCylinder_source, ι₀_fst_assoc]
  rw [← w]
  apply matrixEdges.ext
  intro x
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [triSection, altered.choose_spec]
  funext i j
  change alter x (l i) (l j) = _
  have h : l j ≠ 2 := by fin_cases j <;> decide
  simp only [alter, h, false_and, and_false, ite_false]
  rfl

private theorem triSection_target : triSection ≫ twistedArrowTarget matrixSet =
    twistedArrowTarget tri ≫ opFunctor.map row := by
  have w : base ≫ twistedArrowTarget matrixSet = twistedArrowTarget tri ≫ opFunctor.map row := by
    rw [twistedCylinder_target, ι₁_fst_assoc]
  rw [← w]
  apply opEdgeExt matrixEdges
  intro x
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [triSection, altered.choose_spec]
  apply opObjEquiv.injective
  funext i j
  change alter x (r i) (r j) = _
  have h : r i ≠ 0 := by fin_cases i <;> decide
  simp only [alter, h, false_and, ite_false]
  rfl

private theorem triangleMissed : ¬ CutCompatible triSection := by
  let x : arr _⦋1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.σ 1)
  let y : arr _⦋1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.σ 1 ≫
    SimplexCategory.σ 1 ≫ SimplexCategory.δ 2)
  let j : ⦋1⦌ ⟶ twistedArrowOrdinal.obj ⦋1⦌ := SimplexCategory.δ 1 ≫ SimplexCategory.δ 3
  intro h
  unfold CutCompatible at h
  have e := h (d := ⦋1⦌) (e := ⦋1⦌) x y j j (by
    apply Prod.ext
    · apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      refine DFunLike.ext _ _ fun i ↦ ?_
      fin_cases i <;> rfl
    · rfl)
  rw [triSection, altered.choose_spec, altered.choose_spec] at e
  have he : alter x 0 2 = alter y 0 2 := congrArg (fun t : matrixSet _⦋1⦌ ↦ t 0 1) e
  have hx : isInteriorEdge x := ⟨rfl, rfl, rfl⟩
  have hy : ¬ isInteriorEdge y := fun hy ↦ (by decide : (1 : Fin 3) ≠ 2) hy.2.2
  simp only [alter, hx, hy, and_self, and_false, ite_false, ite_true] at he
  exact (by decide : (2 : Fin 3) ≠ 0) he

private theorem movingTriangle :
    ∃ H : arr ⊗ Δ[1] ⟶ matrices, IsCutNormalization triSection H ∧
      ι₀ ≫ H ≠ triSection ∧ bd ▷ Δ[1] ≫ H = fst _ _ ≫ bd ≫ triSection := by
  have hn : CutNormalized (bd ≫ triSection) := by
    rw [triSection_boundary]
    exact (cutCompatible_iff_cutNormalized.mp (cutCompatible_twistedCylinder _)).restrict _
  obtain ⟨H, h, w⟩ := normalizesRel_of_presentedByEdges matrixEdges twistedMatrixEdges _
    (bijective_boundary_edges 0) triSection triSection_source triSection_target hn
  refine ⟨H, h, ?_, w⟩
  intro e
  have n := h.2.2
  rw [e] at n
  exact triangleMissed (cutCompatible_iff_cutNormalized.mpr n)

private theorem triangleWitness :
    ∃ t : (Δ[0] : SSet.{0}) ⟶ RightTransformations row row,
      Nonempty (SSet.Homotopy (t ≫ rightTransformationsToEnd row row)
        (mappingEndPoint triSection triSection_source triSection_target)) := by
  let : matrixSet.Quasicategory := matrixQuasi
  exact rightTransformationsToEnd_surjective_of_presentedByEdges matrixEdges twistedMatrixEdges _

/-! Change the mixed entries on the boundary as well, prescribing a
specific nonconstant path before applying transport. -/

private def second : tri ⊗ Δ[1] ⟶ matrixSet where
  app _ := ↾fun x i j ↦ if stdSimplex.asOrderHom x.2 i ≠ stdSimplex.asOrderHom x.2 j then 2
    else stdSimplex.asOrderHom x.1 i
  naturality _ _ _ := rfl

private def mix {d : SimplexCategoryᵒᵖ} (x : (arr ⊗ (Δ[1] : SSet.{0})).obj d)
    (i j : Idx d.unop) (b c : Bool) : Fin 3 :=
  if b ≠ c ∧ stdSimplex.asOrderHom x.2 i = 0 then 2
  else twistedEntries d.unop (base.app d x.1) i j b c

private def slide : arr ⊗ Δ[1] ⟶ matrices where
  app d := ↾fun x ↦ (twistedEntries d.unop).symm (mix x)
  naturality := by
    rintro ⟨m⟩ ⟨n⟩ p
    apply ConcreteCategory.hom_ext
    intro x
    apply (twistedEntries n).injective
    funext i j b c
    have nat (y : matrices.obj (op m)) :
        twistedEntries n (matrices.map p y) i j b c =
          twistedEntries m y (p.unop.toOrderHom i) (p.unop.toOrderHom j) b c :=
      congrArg₂ y (block_map p.unop i b) (block_map p.unop j c)
    simp only [ConcreteCategory.comp_apply, nat]
    change twistedEntries n ((twistedEntries n).symm (mix ((arr ⊗ Δ[1]).map p x))) i j b c =
      twistedEntries m ((twistedEntries m).symm (mix x)) _ _ b c
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change (if b ≠ c ∧ stdSimplex.asOrderHom x.2 (p.unop.toOrderHom i) = 0 then 2 else
      twistedEntries n (base.app _ (arr.map p x.1)) i j b c) = _
    rw [base.naturality_apply, nat]
    rfl

private theorem slideEntries (x : (arr ⊗ (Δ[1] : SSet.{0})) _⦋1⦌)
    (i j : Fin 2) (b c : Bool) :
    (slide.app _ x) (block ⦋1⦌ i b) (block ⦋1⦌ j c) =
      if b ≠ c ∧ stdSimplex.asOrderHom x.2 i = 0 then 2
      else base.app _ x.1 (block ⦋1⦌ i b) (block ⦋1⦌ j c) :=
  congrArg (fun t ↦ t i j b c) ((twistedEntries ⦋1⦌).apply_symm_apply (mix x))

private theorem slideValid : IsCutNormalization base slide := by
  refine ⟨?_, ?_, ?_⟩
  · apply twistedMatrixEdges.ext
    intro x
    apply (twistedEntries ⦋1⦌).injective
    funext i j b c
    exact (slideEntries (ι₁.app _ x) i j b c).trans
      (ite_eq_right (fun h ↦ (by decide : (1 : Fin 2) ≠ 0) h.2))
  · apply Limits.prod.hom_ext
    · simp only [Category.assoc, twistedArrowProjection_fst]
      apply matrixEdges.ext
      intro x
      funext i j
      exact (slideEntries x i j false false).trans (ite_eq_right fun h ↦ h.1 rfl)
    · simp only [Category.assoc, twistedArrowProjection_snd]
      apply opEdgeExt matrixEdges
      intro x
      apply opObjEquiv.injective
      funext i j
      have h := (slideEntries x i.rev j.rev true true).trans (ite_eq_right fun h ↦ h.1 rfl)
      simp only [block, ite_true, Fin.rev_rev] at h
      exact h
  · have e : ι₀ ≫ slide = twistedCylinder second := by
      apply twistedMatrixEdges.ext
      intro x
      apply (twistedEntries ⦋1⦌).injective
      funext i j b c
      refine (slideEntries (ι₀.app _ x) i j b c).trans ?_
      cases b <;> cases c <;> fin_cases i <;> fin_cases j <;> rfl
    rw [e]
    exact cutCompatible_iff_cutNormalized.mp (cutCompatible_twistedCylinder _)

private abbrev prescribedTriangle := bd ▷ Δ[1] ≫ slide

private theorem prescribedTriangleValid :
    IsCutNormalization (bd ≫ triSection) prescribedTriangle := by
  rw [triSection_boundary]
  exact slideValid.restrict _

private theorem everySideMoves (i : Fin 3) :
    tw (boundary.ι i) ≫ ι₀ ≫ prescribedTriangle ≠ tw (boundary.ι i) ≫ ι₁ ≫ prescribedTriangle := by
  intro h
  let x := SSet.yonedaEquiv walkingArrowTwLeft.{0}
  let y := bd.app _ ((tw (boundary.ι i)).app _ x)
  have w : slide.app _ (ι₀.app _ y) (block ⦋1⦌ 0 false) (block ⦋1⦌ 1 true) =
      slide.app _ (ι₁.app _ y) (block ⦋1⦌ 0 false) (block ⦋1⦌ 1 true) :=
    congrArg (fun f ↦ (f.app _ x) 0 2) h
  rw [slideEntries, slideEntries, ite_eq_left (by exact ⟨by decide, rfl⟩),
    ite_eq_right (fun h ↦ (by decide : (1 : Fin 2) ≠ 0) h.2)] at w
  unfold y at w
  fin_cases i
  · exact (by decide : (2 : Fin 3) ≠ 1) w
  · exact (by decide : (2 : Fin 3) ≠ 0) w
  · exact (by decide : (2 : Fin 3) ≠ 0) w

private theorem movingBoundaryTriangle :
    ∃ H : arr ⊗ Δ[1] ⟶ matrices, IsCutNormalization triSection H ∧
      bd ▷ Δ[1] ≫ H = prescribedTriangle ∧
      ∀ i : Fin 3, tw (boundary.ι i) ≫ ι₀ ≫ prescribedTriangle ≠
        tw (boundary.ι i) ≫ ι₁ ≫ prescribedTriangle := by
  let : matrixSet.Quasicategory := matrixQuasi
  obtain ⟨H, h, w⟩ := extendsCutNormalizations_of_presentedByEdges matrixEdges twistedMatrixEdges 0
    triSection triSection_source triSection_target prescribedTriangle prescribedTriangleValid
  exact ⟨H, h, w, everySideMoves⟩

end

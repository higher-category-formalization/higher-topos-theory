import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.StronglySaturatedClasses
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
# Witnesses and clause-independence examples for HTT Definition 5.5.4.5

In concrete ∞-categories admitting all small colimits (nerves of finite complete lattices and
`Δ[1]`):

1. **Positive witness (equivalences in `nerve Bool`)**: the equivalences form the smallest strongly
   saturated class (`IsStronglySaturatedClass`) and strictly omit the moving arrow `false → true`.
2. **Positive witness (`S`-equivalences in `Δ[1]`)**: the `{step}`-local equivalences form a
   strongly saturated class containing the moving non-equivalence `step = 𝟙 Δ[1]`.
3. **Clause (2) independence (`∅` in `nerve Bool`)**: the empty class satisfies Clause (1)
   (pushout stability) and Clause (3) (two-out-of-three), yet fails Clause (2) (small-colimit
   stability) and therefore fails strong saturation.
4. **Clause (1) independence (non-empty moving class in `nerve SquarePoset.{0}`)**: the class of
   identities together with the single moving edge `(0, 0) → (1, 0)` satisfies Clause (3)
   (two-out-of-three), yet fails Clause (1) (pushout stability) along the canonical pushout square
   `squareIsoNerve.hom : Δ[1] ⊗ Δ[1] ⟶ nerve SquarePoset.{0}`.
5. **Clause (3) independence (pushout- and colimit-stable class in `nerve (Fin 3)`)**: the class
   `{f | source f = target f ∨ target f = 2}` satisfies BOTH Clause (1) (pushout stability) and
   Clause (2) (small-colimit stability), yet fails Clause (3) (two-out-of-three) on the
   non-degenerate 2-simplex `0 → 1 → 2`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.StronglySaturatedClasses
open HigherToposTheory.LocalEquivalences LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.StronglySaturatedClasses

noncomputable section

private abbrev I₀ := (Δ[1] : SSet.{0})

private theorem admitsSmallColimits_nerve_completeLattice {U : Type} [CompleteLattice U] :
    PresheafAmbient.AdmitsSmallColimits.{0, 0} (nerve U) :=
  fun {_} _ d ↦ (hasSmallColimits_nerve_iff (U := U)).2 (fun s ↦ ⟨sSup s, isLUB_sSup s⟩) _ d

private def nerveEdgeSrc {U : Type} [PartialOrder U] (f : I₀ ⟶ nerve U) : U :=
  nerveEquiv (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))

private def nerveEdgeTgt {U : Type} [PartialOrder U] (f : I₀ ⟶ nerve U) : U :=
  nerveEquiv (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))

private theorem nerveEdgeSrc_le_tgt {U : Type} [PartialOrder U] (f : I₀ ⟶ nerve U) :
    nerveEdgeSrc f ≤ nerveEdgeTgt f := by
  let a := SSet.yonedaEquiv f
  have h0 : nerveEdgeSrc f = a.obj 0 := by
    dsimp only [nerveEdgeSrc, a]
    have h := congrArg (fun g : (Δ[0] : SSet.{0}) ⟶ nerve U ↦ nerveEquiv (SSet.yonedaEquiv g))
      (show stdSimplex.δ (1 : Fin 2) ≫ f =
          SSet.const (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) by
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp])
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at h
    exact h.symm
  have h1 : nerveEdgeTgt f = a.obj 1 := by
    dsimp only [nerveEdgeTgt, a]
    have h := congrArg (fun g : (Δ[0] : SSet.{0}) ⟶ nerve U ↦ nerveEquiv (SSet.yonedaEquiv g))
      (show stdSimplex.δ (0 : Fin 2) ≫ f =
          SSet.const (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) by
        rw [stdSimplex.δ_zero_eq_const, SSet.const_comp])
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at h
    exact h.symm
  rw [h0, h1]
  exact leOfHom (a.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

private theorem nerveEdgeSrc_squareTopEdge {U : Type} [PartialOrder U]
    (σ : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ nerve U) :
    nerveEdgeSrc (squareTopEdge σ) = squareCorner σ 0 0 := rfl

private theorem nerveEdgeTgt_squareTopEdge {U : Type} [PartialOrder U]
    (σ : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ nerve U) :
    nerveEdgeTgt (squareTopEdge σ) = squareCorner σ 1 0 := rfl

private theorem nerveEdgeSrc_squareBottomEdge {U : Type} [PartialOrder U]
    (σ : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ nerve U) :
    nerveEdgeSrc (squareBottomEdge σ) = squareCorner σ 0 1 := rfl

private theorem nerveEdgeTgt_squareBottomEdge {U : Type} [PartialOrder U]
    (σ : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ nerve U) :
    nerveEdgeTgt (squareBottomEdge σ) = squareCorner σ 1 1 := rfl

private theorem nerveEdgeSrc_delta {U : Type} [PartialOrder U]
    (τ : (Δ[2] : SSet.{0}) ⟶ nerve U) :
    nerveEdgeSrc (stdSimplex.δ (2 : Fin 3) ≫ τ) =
      nerveEdgeSrc (stdSimplex.δ (1 : Fin 3) ≫ τ) ∧
    nerveEdgeTgt (stdSimplex.δ (2 : Fin 3) ≫ τ) =
      nerveEdgeSrc (stdSimplex.δ (0 : Fin 3) ≫ τ) ∧
    nerveEdgeTgt (stdSimplex.δ (0 : Fin 3) ≫ τ) =
      nerveEdgeTgt (stdSimplex.δ (1 : Fin 3) ≫ τ) :=
  ⟨rfl, rfl, rfl⟩

/-! ### 1. Positive witness: equivalences in `nerve Bool` -/

private def boolStep : (false : Bool) ⟶ true := homOfLE (by decide)

private theorem boolStep_not_equivalence : ¬ IsEquivalenceEdge (nerveEdge boolStep) := by
  intro h
  have hl := hasLiftingProperty_of_isOrthogonal_nerve
    (isOrthogonal_of_isEquivalenceEdge_left (g := nerveEdge boolStep) h)
  have sq : CommSq (𝟙 false) boolStep boolStep (𝟙 true) := ⟨Subsingleton.elim _ _⟩
  obtain ⟨⟨l⟩⟩ := hl.sq_hasLift sq
  exact absurd (leOfHom l.l) (by decide)

/-- In `nerve Bool` (which admits small colimits), the equivalences form the smallest strongly
saturated class and strictly omit the moving arrow `false → true`. -/
theorem equivalences_nerveBool_stronglySaturated :
    IsStronglySaturatedClass.{0, 0} ({f | IsEquivalenceEdge f} : Set (I₀ ⟶ nerve Bool)) ∧
      IsLeast {S | IsStronglySaturatedClass.{0, 0} (C := nerve Bool) S}
        {f | IsEquivalenceEdge f} ∧
      nerveEdge boolStep ∉ ({f | IsEquivalenceEdge f} : Set (I₀ ⟶ nerve Bool)) := by
  have hLeast :=
    isLeast_isStronglySaturatedClass_equivalences (C := nerve Bool)
      admitsSmallColimits_nerve_completeLattice
  exact ⟨hLeast.1, hLeast, boolStep_not_equivalence⟩

/-! ### 2. Positive witness: `{step}`-equivalences in `Δ[1]` -/

private abbrev C₁ := (Δ[1] : SSet.{1})
private local instance : C₁.Quasicategory := quasicategory_stdSimplex 1
private abbrev deltaStep : (Δ[1] : SSet.{1}) ⟶ C₁ := 𝟙 C₁

private theorem admitsSmallColimits_deltaOne :
    PresheafAmbient.AdmitsSmallColimits.{0, 1} C₁ := by
  intro K _ p
  let e := stdSimplex.isoNerve.{1} 1
  have hc := (hasSmallColimits_nerve_iff (U := ULift.{1} (Fin 2))).2 (fun s ↦ by
    by_cases hs : ULift.up (1 : Fin 2) ∈ s
    · exact ⟨ULift.up 1, fun _ _ ↦ Fin.le_last _, fun _ h ↦ h hs⟩
    · refine ⟨ULift.up 0, fun x hx ↦ ?_, fun _ _ ↦ Fin.zero_le _⟩
      obtain ⟨i⟩ := x
      fin_cases i
      · exact le_rfl
      · exact (hs hx).elim)
  obtain ⟨q, hq, hColim⟩ := hc K (p ≫ e.hom)
  refine ⟨q ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) q).2 hColim⟩
  change simplicialJoinInl K Δ[0] ≫ q ≫ e.inv = p
  rw [← Category.assoc, hq, Category.assoc, e.hom_inv_id, Category.comp_id]

private theorem deltaStep_not_equivalence : ¬ IsEquivalenceEdge deltaStep := by
  intro h
  let a := SSet.Edge.mk' (SSet.yonedaEquiv deltaStep)
  obtain ⟨i⟩ := (isIso_homMk_iff_nonempty_invStruct a).1 h
  have hs : C₁.δ 1 (SSet.yonedaEquiv deltaStep) = stdSimplex.obj₀Equiv.symm 0 := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, Category.comp_id,
      SSet.yonedaEquiv_const]
  have ht : C₁.δ 0 (SSet.yonedaEquiv deltaStep) = stdSimplex.obj₀Equiv.symm 1 := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, Category.comp_id,
      SSet.yonedaEquiv_const]
  have h₀ : i.inv.edge.down.toOrderHom 0 = (1 : Fin 2) :=
    (congrArg stdSimplex.obj₀Equiv (i.inv.src_eq.trans ht)).trans (Equiv.apply_symm_apply _ _)
  have h₁ : i.inv.edge.down.toOrderHom 1 = (0 : Fin 2) :=
    (congrArg stdSimplex.obj₀Equiv (i.inv.tgt_eq.trans hs)).trans (Equiv.apply_symm_apply _ _)
  have hOrder := i.inv.edge.down.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  rw [h₀, h₁] at hOrder
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hOrder

/-- In `Δ[1]` (which admits small colimits), the `{step}`-equivalences form a strongly saturated
class containing the non-equivalence `step = 𝟙 Δ[1]`. -/
theorem localEquivalences_deltaOne_stronglySaturated :
    IsStronglySaturatedClass.{1, 0} {f | IsLocalEquivalence {deltaStep} f} ∧
      deltaStep ∈ {f | IsLocalEquivalence {deltaStep} f} ∧
      ¬ IsEquivalenceEdge deltaStep :=
  ⟨isStronglySaturatedClass_isLocalEquivalence admitsSmallColimits_deltaOne {deltaStep},
    fun _ hz ↦ hz deltaStep rfl, deltaStep_not_equivalence⟩

/-! ### 3. Clause (2) independence: `∅` in `nerve Bool` -/

/-- In `nerve Bool`, the empty class satisfies Clause (1) (pushout stability) and Clause (3)
(two-out-of-three), yet fails Clause (2) (small-colimit stability) and strong saturation. -/
theorem emptyClass_pushout_and_twoOfThree_not_colimitStable :
    IsStableUnderPushouts (∅ : Set (I₀ ⟶ nerve Bool)) ∧
      HasTwoOfThree (∅ : Set (I₀ ⟶ nerve Bool)) ∧
      ¬ IsStableUnderSmallColimits.{0, 0}
        (arrowObjectProperty (∅ : Set (I₀ ⟶ nerve Bool))) ∧
      ¬ IsStronglySaturatedClass.{0, 0} (∅ : Set (I₀ ⟶ nerve Bool)) := by
  have hPush : IsStableUnderPushouts (∅ : Set (I₀ ⟶ nerve Bool)) := fun _ _ h ↦ h.elim
  have hTwo : HasTwoOfThree (∅ : Set (I₀ ⟶ nerve Bool)) :=
    fun _ ↦ ⟨fun h _ ↦ h.elim, fun h _ ↦ h.elim, fun h _ ↦ h.elim⟩
  have hNotSS : ¬ IsStronglySaturatedClass.{0, 0} (∅ : Set (I₀ ⟶ nerve Bool)) := by
    intro h
    exact h.mem_of_isEquivalenceEdge admitsSmallColimits_nerve_completeLattice
      (isEquivalenceEdge_const (nerveEquiv.symm false))
  have hNotCol : ¬ IsStableUnderSmallColimits.{0, 0}
      (arrowObjectProperty (∅ : Set (I₀ ⟶ nerve Bool))) :=
    fun hCol ↦ hNotSS ⟨hPush, hCol, hTwo⟩
  exact ⟨hPush, hTwo, hNotCol, hNotSS⟩

/-! ### 4. Clause (1) independence: moving class in `nerve SquarePoset.{0}` -/

private def topOnlyClass : Set (I₀ ⟶ nerve SquarePoset.{0}) :=
  {f | nerveEdgeSrc f = nerveEdgeTgt f ∨
    (nerveEdgeSrc f = ⟨(0, 0)⟩ ∧ nerveEdgeTgt f = ⟨(1, 0)⟩)}

/-- In `nerve SquarePoset.{0}` (a finite complete lattice), the class consisting of all identities
together with the single moving edge `(0, 0) → (1, 0)` satisfies Clause (3) (two-out-of-three),
yet fails Clause (1) (pushout stability) on the canonical pushout square and therefore fails
strong saturation. -/
theorem topOnlyClass_twoOfThree_not_pushoutStable :
    HasTwoOfThree topOnlyClass ∧
      ¬ IsStableUnderPushouts topOnlyClass ∧
      ¬ IsStronglySaturatedClass.{0, 0} topOnlyClass := by
  have hTwo : HasTwoOfThree topOnlyClass := by
    intro τ
    obtain ⟨h01, h12, h02⟩ := nerveEdgeSrc_delta τ
    have hle01 := nerveEdgeSrc_le_tgt (stdSimplex.δ (2 : Fin 3) ≫ τ)
    have hle12 := nerveEdgeSrc_le_tgt (stdSimplex.δ (0 : Fin 3) ≫ τ)
    set a : SquarePoset.{0} := nerveEdgeSrc (stdSimplex.δ (2 : Fin 3) ≫ τ)
    set b : SquarePoset.{0} := nerveEdgeTgt (stdSimplex.δ (2 : Fin 3) ≫ τ)
    set c : SquarePoset.{0} := nerveEdgeTgt (stdSimplex.δ (0 : Fin 3) ≫ τ)
    have ha : nerveEdgeSrc (stdSimplex.δ (1 : Fin 3) ≫ τ) = a := h01.symm
    have hb : nerveEdgeSrc (stdSimplex.δ (0 : Fin 3) ≫ τ) = b := h12.symm
    have hc : nerveEdgeTgt (stdSimplex.δ (1 : Fin 3) ≫ τ) = c := h02.symm
    have hMem2 : stdSimplex.δ (2 : Fin 3) ≫ τ ∈ topOnlyClass ↔
        a = b ∨ (a = ⟨(0, 0)⟩ ∧ b = ⟨(1, 0)⟩) := Iff.rfl
    have hMem0 : stdSimplex.δ (0 : Fin 3) ≫ τ ∈ topOnlyClass ↔
        b = c ∨ (b = ⟨(0, 0)⟩ ∧ c = ⟨(1, 0)⟩) := by
      change nerveEdgeSrc (stdSimplex.δ (0 : Fin 3) ≫ τ) =
          nerveEdgeTgt (stdSimplex.δ (0 : Fin 3) ≫ τ) ∨ _ ↔ _
      rw [hb]
    have hMem1 : stdSimplex.δ (1 : Fin 3) ≫ τ ∈ topOnlyClass ↔
        a = c ∨ (a = ⟨(0, 0)⟩ ∧ c = ⟨(1, 0)⟩) := by
      change nerveEdgeSrc (stdSimplex.δ (1 : Fin 3) ≫ τ) =
          nerveEdgeTgt (stdSimplex.δ (1 : Fin 3) ≫ τ) ∨ _ ↔ _
      rw [ha, hc]
    rw [hMem2, hMem0, hMem1]
    rw [hb] at hle12
    rcases a with ⟨⟨a1, a2⟩⟩; rcases b with ⟨⟨b1, b2⟩⟩; rcases c with ⟨⟨c1, c2⟩⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      fin_cases c1 <;> fin_cases c2 <;> simp_all
  have hNotPush : ¬ IsStableUnderPushouts topOnlyClass := by
    intro hPush
    let σ : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ nerve SquarePoset.{0} := squareIsoNerve.{0}.hom
    have hCorner (i j : Fin 2) : squareCorner σ i j = ⟨(i, j)⟩ := rfl
    have hIsPush : IsPushoutSquare σ := by
      rw [isPushoutSquare_nerve_iff, hCorner, hCorner, hCorner]
      refine ⟨?_, ?_⟩
      · rintro x (rfl | rfl)
        · exact ULift.up_le.2 (by decide : ((1 : Fin 2), (0 : Fin 2)) ≤ (1, 1))
        · exact ULift.up_le.2 (by decide : ((0 : Fin 2), (1 : Fin 2)) ≤ (1, 1))
      · rintro ⟨⟨u, v⟩⟩ hu
        have h1 : ((1 : Fin 2), (0 : Fin 2)) ≤ (u, v) := ULift.up_le.1 (hu (Or.inl rfl))
        have h2 : ((0 : Fin 2), (1 : Fin 2)) ≤ (u, v) := ULift.up_le.1 (hu (Or.inr rfl))
        exact ULift.up_le.2 ⟨h1.1, h2.2⟩
    have hTop : squareTopEdge σ ∈ topOnlyClass :=
      Or.inr ⟨(nerveEdgeSrc_squareTopEdge σ).trans (hCorner 0 0),
        (nerveEdgeTgt_squareTopEdge σ).trans (hCorner 1 0)⟩
    have hBot := hPush σ hIsPush hTop
    rcases hBot with heq | ⟨hs, _⟩
    · rw [nerveEdgeSrc_squareBottomEdge, nerveEdgeTgt_squareBottomEdge,
        hCorner 0 1, hCorner 1 1] at heq
      exact absurd (congrArg ULift.down heq) (by decide)
    · rw [nerveEdgeSrc_squareBottomEdge, hCorner 0 1] at hs
      exact absurd (congrArg ULift.down hs) (by decide)
  exact ⟨hTwo, hNotPush, fun h ↦ hNotPush h.stableUnderPushouts⟩

/-! ### 5. Clause (3) independence: pushout- and colimit-stable class in `nerve (Fin 3)` -/

private def targetTwoOrId : Set (I₀ ⟶ nerve (Fin 3)) :=
  {f | nerveEdgeSrc f = nerveEdgeTgt f ∨ nerveEdgeTgt f = 2}

private theorem evalAtVertex_arrow_src {U : Type} [PartialOrder U]
    (x : ((ihom I₀).obj (nerve U)) _⦋0⦌) :
    nerveEquiv ((evalAtVertex (stdSimplex.obj₀Equiv.symm 0) (nerve U)).app (op ⦋0⦌) x) =
      nerveEdgeSrc (edgeOfArrowVertex x) := by
  have hx : ∃ f, arrowVertex f = x := ⟨edgeOfArrowVertex x, arrowVertex_edgeOfArrowVertex x⟩
  obtain ⟨f, rfl⟩ := hx
  rw [edgeOfArrowVertex_arrowVertex]
  rfl

private theorem evalAtVertex_arrow_tgt {U : Type} [PartialOrder U]
    (x : ((ihom I₀).obj (nerve U)) _⦋0⦌) :
    nerveEquiv ((evalAtVertex (stdSimplex.obj₀Equiv.symm 1) (nerve U)).app (op ⦋0⦌) x) =
      nerveEdgeTgt (edgeOfArrowVertex x) := by
  have hx : ∃ f, arrowVertex f = x := ⟨edgeOfArrowVertex x, arrowVertex_edgeOfArrowVertex x⟩
  obtain ⟨f, rfl⟩ := hx
  rw [edgeOfArrowVertex_arrowVertex]
  rfl

private theorem rightConeVertex_eq_inr_zero (K : SSet.{0}) :
    (HigherToposTheory.simplicialJoinInr K (Δ[0] : SSet.{0})).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) =
      simplicialRightConeVertex K := by
  have h0 : (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{0}) _⦋0⦌) =
      stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
    apply stdSimplex.objEquiv.injective
    ext i
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  rw [h0]
  rfl

/-- In `nerve (Fin 3)` (a complete lattice), the class `{f | source f = target f ∨ target f = 2}`
satisfies BOTH Clause (1) (pushout stability) and Clause (2) (small-colimit stability), yet fails
Clause (3) (two-out-of-three) on the 2-simplex `0 → 1 → 2` and therefore fails strong saturation. -/
theorem targetTwoOrId_pushout_and_colimitStable_not_twoOfThree :
    IsStableUnderPushouts targetTwoOrId ∧
      IsStableUnderSmallColimits.{0, 0} (arrowObjectProperty targetTwoOrId) ∧
      ¬ HasTwoOfThree targetTwoOrId ∧
      ¬ IsStronglySaturatedClass.{0, 0} targetTwoOrId := by
  have hPush : IsStableUnderPushouts targetTwoOrId := by
    intro σ hσ hTop
    have hLub := (isPushoutSquare_nerve_iff σ).1 hσ
    have h00_01 : squareCorner σ 0 0 ≤ squareCorner σ 0 1 :=
      nerveEdgeSrc_le_tgt (squareLeftEdge σ)
    have h10_11 : squareCorner σ 1 0 ≤ squareCorner σ 1 1 := hLub.1 (Or.inl rfl)
    have h01_11 : squareCorner σ 0 1 ≤ squareCorner σ 1 1 := hLub.1 (Or.inr rfl)
    rw [targetTwoOrId, Set.mem_ofPred_eq, nerveEdgeSrc_squareBottomEdge,
      nerveEdgeTgt_squareBottomEdge]
    rw [targetTwoOrId, Set.mem_ofPred_eq, nerveEdgeSrc_squareTopEdge,
      nerveEdgeTgt_squareTopEdge] at hTop
    rcases hTop with hEq | hTwo
    · left
      apply le_antisymm h01_11
      exact hLub.2 (by
        rintro x (rfl | rfl)
        · exact hEq ▸ h00_01
        · exact le_rfl)
    · right
      rw [hTwo] at h10_11
      exact le_antisymm (Fin.le_last _) h10_11
  have hCol : IsStableUnderSmallColimits.{0, 0} (arrowObjectProperty targetTwoOrId) := by
    rw [isStableUnderSmallColimits_arrowObjectProperty_iff]
    intro K q hK hq hBase
    let : FunctorToTypes.Small.{0} K := hK
    have hEval : ∀ i : I₀ _⦋0⦌, IsColimitDiagram (q ≫ evalAtVertex i (nerve (Fin 3))) :=
      (isColimitDiagram_functorSimplicialSet_iff (S := I₀) (D := nerve (Fin 3)) q
        (fun i ↦ admitsSmallColimits_nerve_completeLattice _)).1 hq
    have hLub0 := (isColimitDiagram_nerve_iff
      (q ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) (nerve (Fin 3)))).1
      (hEval (stdSimplex.obj₀Equiv.symm 0))
    have hLub1 := (isColimitDiagram_nerve_iff
      (q ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) (nerve (Fin 3)))).1
      (hEval (stdSimplex.obj₀Equiv.symm 1))
    have hApex0 :
        rightConeApex (q ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) (nerve (Fin 3))) =
          nerveEdgeSrc (edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
      dsimp only [rightConeApex]
      change nerveEquiv ((evalAtVertex (stdSimplex.obj₀Equiv.symm 0) (nerve (Fin 3))).app (op ⦋0⦌)
        (q.app (op ⦋0⦌) ((HigherToposTheory.simplicialJoinInr K Δ[0]).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)))) = _
      rw [rightConeVertex_eq_inr_zero]
      exact evalAtVertex_arrow_src _
    have hApex1 :
        rightConeApex (q ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) (nerve (Fin 3))) =
          nerveEdgeTgt (edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
      dsimp only [rightConeApex]
      change nerveEquiv ((evalAtVertex (stdSimplex.obj₀Equiv.symm 1) (nerve (Fin 3))).app (op ⦋0⦌)
        (q.app (op ⦋0⦌) ((HigherToposTheory.simplicialJoinInr K Δ[0]).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)))) = _
      rw [rightConeVertex_eq_inr_zero]
      exact evalAtVertex_arrow_tgt _
    rw [hApex0] at hLub0
    rw [hApex1] at hLub1
    have hEval0 (x : K _⦋0⦌) :
        posetNerveEval (HigherToposTheory.simplicialJoinInl K Δ[0] ≫
            q ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) (nerve (Fin 3))) x =
          nerveEdgeSrc (edgeOfArrowVertex
            ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x)) :=
      evalAtVertex_arrow_src ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x)
    have hEval1 (x : K _⦋0⦌) :
        posetNerveEval (HigherToposTheory.simplicialJoinInl K Δ[0] ≫
            q ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) (nerve (Fin 3))) x =
          nerveEdgeTgt (edgeOfArrowVertex
            ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x)) :=
      evalAtVertex_arrow_tgt ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x)
    by_cases hEx : ∃ x : K _⦋0⦌,
        nerveEdgeTgt (edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x)) = 2
    · obtain ⟨x, hx⟩ := hEx
      right
      have hle : (2 : Fin 3) ≤
          nerveEdgeTgt (edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
        rw [← hx]
        exact hLub1.1 ⟨x, hEval1 x⟩
      exact le_antisymm (Fin.le_last _) hle
    · left
      have hSameSet :
          Set.range (posetNerveEval (HigherToposTheory.simplicialJoinInl K Δ[0] ≫
            q ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) (nerve (Fin 3)))) =
          Set.range (posetNerveEval (HigherToposTheory.simplicialJoinInl K Δ[0] ≫
            q ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) (nerve (Fin 3)))) := by
        ext u
        constructor
        · rintro ⟨x, rfl⟩
          refine ⟨x, ?_⟩
          rw [hEval0 x, hEval1 x]
          rcases hBase x with hEq | hTwo
          · exact hEq.symm
          · exact (hEx ⟨x, hTwo⟩).elim
        · rintro ⟨x, rfl⟩
          refine ⟨x, ?_⟩
          rw [hEval0 x, hEval1 x]
          rcases hBase x with hEq | hTwo
          · exact hEq
          · exact (hEx ⟨x, hTwo⟩).elim
      have hLub0' :
          IsLUB (Set.range (posetNerveEval (HigherToposTheory.simplicialJoinInl K Δ[0] ≫
            q ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) (nerve (Fin 3)))))
            (nerveEdgeSrc (edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K)))) :=
        hLub0
      have hLub1' :
          IsLUB (Set.range (posetNerveEval (HigherToposTheory.simplicialJoinInl K Δ[0] ≫
            q ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) (nerve (Fin 3)))))
            (nerveEdgeTgt (edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K)))) :=
        hLub1
      rw [hSameSet] at hLub0'
      exact hLub0'.unique hLub1'
  have hNotTwo : ¬ HasTwoOfThree targetTwoOrId := by
    intro hTwo
    let downF : ULift.{0} (Fin 3) ⥤ Fin 3 :=
      { obj := ULift.down
        map := fun f ↦ homOfLE (ULift.up_le.1 (leOfHom f)) }
    let τ : (Δ[2] : SSet.{0}) ⟶ nerve (Fin 3) :=
      (stdSimplex.isoNerve.{0} 2).hom ≫ nerveMap downF
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ τ ∈ targetTwoOrId := Or.inr rfl
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ τ ∈ targetTwoOrId := Or.inr rfl
    have h2 := (hTwo τ).2.2 h0 h1
    rcases h2 with hEq | hVal
    · exact absurd hEq (by decide)
    · exact absurd hVal (by decide)
  exact ⟨hPush, hCol, hNotTwo, fun h ↦ hNotTwo h.twoOfThree⟩

end

end HigherToposTheory.Examples.StronglySaturatedClasses

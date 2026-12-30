module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrow
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrow
public import LeanFormalizations.Quasicategories.SimplicialSquareGluing

/-!
# Reading a square from a walking-arrow end section

The two tetrahedra of a section have rows `Z₀ Z₀ E₀ E₁` and `Z₀ Z₁ E₁ E₁`.
They share their long edge. Deleting the repeated inner vertices gives a square.
Repeating the outer vertices instead gives the two tetrahedra of the evaluation
of that square. Degeneracies of the original tetrahedra give a homotopy over
the actual base, fixing the shared edge throughout.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet AugmentedSimplexCategory
open LeanFormalizations.Quasicategories SimplicialSquareGluing
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {C : SSet.{u}}

/-- In degree `n`, a twisted simplex is a simplex on two consecutive blocks. -/
def untwistSimplex {n : ℕ} : ((Δ[n] : SSet.{u}) ⟶ twistedArrow C) ≃
    (stdSimplex.obj (twistedArrowOrdinal.obj ⦋n⦌) ⟶ C) :=
  SSet.yonedaEquiv.trans (@SSet.yonedaEquiv C (twistedArrowOrdinal.obj ⦋n⦌)).symm

private theorem untwist_pre {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : (Δ[n] : SSet.{u}) ⟶ twistedArrow C) :
    untwistSimplex (stdSimplex.map f ≫ s) =
      stdSimplex.map (twistedArrowOrdinal.map f) ≫ untwistSimplex s := by
  apply SSet.yonedaEquiv.injective
  unfold untwistSimplex
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality]
  rfl

private theorem untwist_source {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ twistedArrow C) :
    s ≫ twistedArrowSource C = stdSimplex.map (inl' ⦋n⦌ ⦋n⦌) ≫ untwistSimplex s := by
  apply SSet.yonedaEquiv.injective
  unfold untwistSimplex
  simp only [Equiv.trans_apply, SSet.yonedaEquiv_comp s, ← SSet.yonedaEquiv_naturality,
    Equiv.apply_symm_apply]
  rfl

private theorem untwist_target {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ twistedArrow C) :
    opObjEquiv (SSet.yonedaEquiv (s ≫ twistedArrowTarget C)) =
      SSet.yonedaEquiv (stdSimplex.map (inr' ⦋n⦌ ⦋n⦌) ≫ untwistSimplex s) := by
  unfold untwistSimplex
  simp only [Equiv.trans_apply, SSet.yonedaEquiv_comp s, ← SSet.yonedaEquiv_naturality,
    Equiv.apply_symm_apply]
  rfl

private theorem untwist_target_one (s : (Δ[1] : SSet.{u}) ⟶ twistedArrow C)
    (f : (Δ[1] : SSet.{u}) ⟶ C)
    (h : s ≫ twistedArrowTarget C = (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map f) :
    stdSimplex.map (inr' ⦋1⦌ ⦋1⦌) ≫ untwistSimplex s = f := by
  apply SSet.yonedaEquiv.injective
  rw [← untwist_target, h, SSet.yonedaEquiv_comp]
  change f.app _ (opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv)) = _
  have he : opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso.{u} ⦋1⦌).inv) =
      SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := by
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    refine DFunLike.ext _ _ fun i ↦ ?_
    fin_cases i <;> rfl
  rw [he, ← SSet.yonedaEquiv_comp, Category.id_comp]


private theorem walkingArrowDiagonal (s : twistedArrow (Δ[1] : SSet.{u}) ⟶ twistedArrow C) :
    stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ untwistSimplex (walkingArrowTwRight ≫ s) =
      stdSimplex.δ 1 ≫ stdSimplex.δ 1 ≫ untwistSimplex (walkingArrowTwLeft ≫ s) := by
  have h := congrArg (fun a ↦ untwistSimplex (a ≫ s)) isPushout_walkingArrowTw.w.symm
  have e (i : Fin 4) (hi : i = 1 ∨ i = 2) :
      (stdSimplex.δ 1 ≫ stdSimplex.δ i : (Δ[1] : SSet.{u}) ⟶ Δ[3]) =
        stdSimplex.map (twistedArrowOrdinal.map (SimplexCategory.δ (1 : Fin 2))) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    refine DFunLike.ext _ _ fun j ↦ ?_
    rcases hi with rfl | rfl <;> fin_cases j <;> rfl
  rw [← Category.assoc, ← Category.assoc, e 2 (.inr rfl), e 1 (.inl rfl),
    ← untwist_pre, ← untwist_pre]
  simp only [Category.assoc] at h
  exact h

/-- The square cut out by the two inner faces of the section. -/
def walkingArrowSquare (s : twistedArrow (Δ[1] : SSet.{u}) ⟶ twistedArrow C) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
  glue (stdSimplex.δ 2 ≫ untwistSimplex (walkingArrowTwRight ≫ s))
    (stdSimplex.δ 1 ≫ untwistSimplex (walkingArrowTwLeft ≫ s)) (walkingArrowDiagonal s)

local macro "check_ordinal" : tactic => `(tactic| (
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl))

private theorem bottomTriangle : (ι₀ : (Δ[1] : SSet.{u}) ⟶ _) = stdSimplex.δ 2 ≫ triangle10 := by
  apply CartesianMonoidalCategory.hom_ext <;> check_ordinal

private theorem topTriangle : (ι₁ : (Δ[1] : SSet.{u}) ⟶ _) = stdSimplex.δ 0 ≫ triangle01 := by
  apply CartesianMonoidalCategory.hom_ext <;> check_ordinal

/-- The bottom of the square is the specified source diagram. -/
theorem walkingArrowSquare_source (s : twistedArrow (Δ[1] : SSet.{u}) ⟶ twistedArrow C)
    {Z : (Δ[1] : SSet.{u}) ⟶ C} (hs : s ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z) :
    ι₀ ≫ walkingArrowSquare s = Z := by
  have h := untwist_source (walkingArrowTwRight ≫ s)
  rw [Category.assoc, hs, walkingArrowTwRight_source_assoc] at h
  rw [bottomTriangle, walkingArrowSquare, Category.assoc, triangle10_glue, ← Category.assoc]
  exact Eq.trans (congrArg (· ≫ untwistSimplex (walkingArrowTwRight ≫ s))
    (show stdSimplex.δ 2 ≫ stdSimplex.δ 2 = stdSimplex.map (inl' ⦋1⦌ ⦋1⦌) by check_ordinal)) h.symm

/-- The top of the square is the specified target diagram. -/
theorem walkingArrowSquare_target (s : twistedArrow (Δ[1] : SSet.{u}) ⟶ twistedArrow C)
    {E : (Δ[1] : SSet.{u}) ⟶ C}
    (hs : s ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E) :
    ι₁ ≫ walkingArrowSquare s = E := by
  have h := untwist_target_one (walkingArrowTwLeft ≫ s) E (by
    rw [Category.assoc, hs, walkingArrowTwLeft_target_assoc])
  rw [topTriangle, walkingArrowSquare, Category.assoc, triangle01_glue, ← Category.assoc]
  exact Eq.trans (congrArg (· ≫ untwistSimplex (walkingArrowTwLeft ≫ s))
    (show stdSimplex.δ 0 ≫ stdSimplex.δ 1 = stdSimplex.map (inr' ⦋1⦌ ⦋1⦌) by check_ordinal)) h

/-! ### A triangle in the twisted arrows, relative to the common source -/

private theorem untwist_face {n : ℕ} (i : Fin (n+2))
    (s : (Δ[n+1] : SSet.{u}) ⟶ twistedArrow C) :
    untwistSimplex (stdSimplex.δ i ≫ s) =
      stdSimplex.map (twistedArrowOrdinal.map (SimplexCategory.δ i)) ≫ untwistSimplex s :=
  untwist_pre _ s

private theorem squareOfTriangle {X Y : SSet.{u}} (p : X ⟶ Y) (s : (Δ[1] : SSet.{u}) ⟶ X)
    (t : (Δ[2] : SSet.{u}) ⟶ X) (ht : stdSimplex.δ 1 ≫ t = s)
    (hp : t ≫ p = stdSimplex.σ 1 ≫ s ≫ p) :
    ∃ H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      stdSimplex.δ 0 ▷ Δ[1] ≫ H = snd _ _ ≫ stdSimplex.δ 0 ≫ t ∧
      ι₀ ≫ H = stdSimplex.δ 2 ≫ t ∧ ι₁ ≫ H = s ∧
      stdSimplex.δ 1 ▷ Δ[1] ≫ H = fst _ _ ≫ stdSimplex.δ 1 ≫ s ∧ H ≫ p = fst _ _ ≫ s ≫ p := by
  have d : stdSimplex.δ 1 ≫ t = stdSimplex.δ 1 ≫ stdSimplex.σ 0 ≫ s := by
    rw [ht, ← Category.assoc, show (stdSimplex.δ 1 ≫ stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ _) =
        𝟙 _ by check_ordinal, Category.id_comp]
  refine ⟨glue t _ d, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (stdSimplex.δ 0 ▷ Δ[1] : (Δ[0] : SSet.{u}) ⊗ _ ⟶ _) =
        snd _ _ ≫ stdSimplex.δ 0 ≫ triangle10 := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [whiskerRight_fst, Category.assoc, Category.assoc, triangle10, lift_fst,
          show (stdSimplex.δ 0 ≫ stdSimplex.σ 1 : (Δ[1] : SSet.{u}) ⟶ _) =
            stdSimplex.σ 0 ≫ stdSimplex.δ 0 by check_ordinal, ← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (snd _ _ ≫ stdSimplex.σ 0) (fst _ _)]
      · rw [whiskerRight_snd, Category.assoc, Category.assoc, triangle10, lift_snd,
          show (stdSimplex.δ 0 ≫ stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ _) = 𝟙 _ by check_ordinal,
          Category.comp_id]
    rw [e, Category.assoc, Category.assoc, triangle10_glue]
  · rw [bottomTriangle, Category.assoc, triangle10_glue]
  · rw [topTriangle, Category.assoc, triangle01_glue, ← Category.assoc,
      show (stdSimplex.δ 0 ≫ stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ _) = 𝟙 _ by check_ordinal,
      Category.id_comp]
  · have e : (stdSimplex.δ 1 ▷ Δ[1] : (Δ[0] : SSet.{u}) ⊗ _ ⟶ _) =
        snd _ _ ≫ stdSimplex.δ 2 ≫ triangle01 := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [whiskerRight_fst, Category.assoc, Category.assoc, triangle01, lift_fst,
          show (stdSimplex.δ 2 ≫ stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ _) =
            stdSimplex.σ 0 ≫ stdSimplex.δ 1 by check_ordinal, ← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (snd _ _ ≫ stdSimplex.σ 0) (fst _ _)]
      · rw [whiskerRight_snd, Category.assoc, Category.assoc, triangle01, lift_snd,
          show (stdSimplex.δ 2 ≫ stdSimplex.σ 1 : (Δ[1] : SSet.{u}) ⟶ _) = 𝟙 _ by check_ordinal,
          Category.comp_id]
    rw [e, Category.assoc, Category.assoc, triangle01_glue, ← Category.assoc (stdSimplex.δ 2),
      show (stdSimplex.δ 2 ≫ stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ _) =
        stdSimplex.σ 0 ≫ stdSimplex.δ 1 by check_ordinal, Category.assoc,
      ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (snd _ _ ≫ stdSimplex.σ 0) (fst _ _)]
  · apply SimplicialSquareGluing.isPushout.hom_ext
    · rw [← Category.assoc, triangle10_glue, hp, ← Category.assoc triangle10, triangle10, lift_fst]
    · rw [← Category.assoc, triangle01_glue, Category.assoc, ← Category.assoc triangle01,
        triangle01, lift_fst]

private theorem projection_ext {n : ℕ} (s t : (Δ[n] : SSet.{u}) ⟶ twistedArrow C)
    (h₁ : stdSimplex.map (inl' ⦋n⦌ ⦋n⦌) ≫ untwistSimplex s =
      stdSimplex.map (inl' ⦋n⦌ ⦋n⦌) ≫ untwistSimplex t)
    (h₂ : stdSimplex.map (inr' ⦋n⦌ ⦋n⦌) ≫ untwistSimplex s =
      stdSimplex.map (inr' ⦋n⦌ ⦋n⦌) ≫ untwistSimplex t) :
    s ≫ twistedArrowProjection C = t ≫ twistedArrowProjection C := by
  apply prod.hom_ext
  · rw [Category.assoc, Category.assoc, twistedArrowProjection_fst, untwist_source,
      untwist_source t, h₁]
  · rw [Category.assoc, Category.assoc, twistedArrowProjection_snd]
    apply SSet.yonedaEquiv.injective
    apply opObjEquiv.injective
    rw [untwist_target, untwist_target t, h₂]

private abbrev aLeft : (Δ[5] : SSet.{u}) ⟶ Δ[3] := stdSimplex.σ 0 ≫ stdSimplex.σ 2
private abbrev aRight : (Δ[5] : SSet.{u}) ⟶ Δ[3] := stdSimplex.σ 1 ≫ stdSimplex.σ 3
private abbrev aBase : (Δ[5] : SSet.{u}) ⟶ Δ[3] :=
  stdSimplex.map (twistedArrowOrdinal.map (SimplexCategory.σ (1 : Fin 2)))

private theorem normalizeEdge (s : (Δ[1] : SSet.{u}) ⟶ twistedArrow C)
    (a : (Δ[5] : SSet.{u}) ⟶ Δ[3]) (b : (Δ[3] : SSet.{u}) ⟶ Δ[3])
    (h₁ : stdSimplex.map (twistedArrowOrdinal.map (SimplexCategory.δ (1 : Fin 3))) ≫ a = 𝟙 _)
    (h₂ : stdSimplex.map (twistedArrowOrdinal.map (SimplexCategory.δ (2 : Fin 3))) ≫ a = b)
    (hl : stdSimplex.map (inl' ⦋2⦌ ⦋2⦌) ≫ a ≫ untwistSimplex s =
      stdSimplex.map (inl' ⦋2⦌ ⦋2⦌) ≫ aBase ≫ untwistSimplex s)
    (hr : stdSimplex.map (inr' ⦋2⦌ ⦋2⦌) ≫ a ≫ untwistSimplex s =
      stdSimplex.map (inr' ⦋2⦌ ⦋2⦌) ≫ aBase ≫ untwistSimplex s) :
    ∃ H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ twistedArrow C,
      untwistSimplex (ι₀ ≫ H) = b ≫ untwistSimplex s ∧ ι₁ ≫ H = s ∧
      stdSimplex.δ 1 ▷ Δ[1] ≫ H = fst _ _ ≫ stdSimplex.δ 1 ≫ s ∧
      H ≫ twistedArrowProjection C = fst _ _ ≫ s ≫ twistedArrowProjection C := by
  let t : (Δ[2] : SSet.{u}) ⟶ twistedArrow C := untwistSimplex.symm (a ≫ untwistSimplex s)
  have ht : untwistSimplex t = a ≫ untwistSimplex s := Equiv.apply_symm_apply _ _
  have hd : stdSimplex.δ 1 ≫ t = s := by
    apply untwistSimplex.injective
    rw [untwist_face, ht, ← Category.assoc, h₁, Category.id_comp]
  have hp : t ≫ twistedArrowProjection C = stdSimplex.σ 1 ≫ s ≫ twistedArrowProjection C := by
    rw [← Category.assoc]
    have he : untwistSimplex (stdSimplex.σ 1 ≫ s) = aBase ≫ untwistSimplex s :=
      untwist_pre (SimplexCategory.σ (1 : Fin 2)) s
    apply projection_ext <;> rw [ht, he]
    · exact hl
    · exact hr
  obtain ⟨H, _, hH, h⟩ := squareOfTriangle _ s t hd hp
  refine ⟨H, ?_, h⟩
  rw [hH, untwist_face, ht, ← Category.assoc, h₂]

/-! ### Twisted evaluation at the identity edge -/

private def walkingArrowVertex : (twistedArrow (Δ[1] : SSet.{u})) _⦋0⦌ :=
  @SSet.yonedaEquiv (Δ[1] : SSet.{u}) ⦋1⦌ (𝟙 _)

private def evaluationPair : twistedArrow (Δ[1] : SSet.{u}) ⟶
    twistedArrow ((Δ[1] : SSet.{u}) ⊗ Δ[1]) where
  app d := ↾fun z ↦ (z, (SSet.const (X := twistedArrow (Δ[1] : SSet.{u}))
    (Y := twistedArrow (Δ[1] : SSet.{u})) walkingArrowVertex).app d z)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro z
    exact Prod.ext rfl ((SSet.const (X := twistedArrow (Δ[1] : SSet.{u}))
      (Y := twistedArrow (Δ[1] : SSet.{u})) walkingArrowVertex).naturality_apply f z)

private def twistPost {X : SSet.{u}} (f : X ⟶ C) : twistedArrow X ⟶ twistedArrow C where
  app d := f.app (twistedArrowOrdinal.op.obj d)
  naturality {_ _} g := f.naturality (twistedArrowOrdinal.op.map g)

/-- Evaluate a square on twisted indexing simplices paired with the constant
vertex `id : Δ[1] ⟶ Δ[1]` of `Tw(Δ[1])`. -/
def walkingArrowEvaluation (q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    twistedArrow (Δ[1] : SSet.{u}) ⟶ twistedArrow C := evaluationPair ≫ twistPost q

private theorem evaluationLeg (q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (i : (Δ[1] : SSet.{u}) ⟶ twistedArrow (Δ[1] : SSet.{u})) :
    untwistSimplex (i ≫ walkingArrowEvaluation q) = untwistSimplex (i ≫ evaluationPair) ≫ q := by
  apply SSet.yonedaEquiv.injective
  unfold walkingArrowEvaluation untwistSimplex
  rw [← Category.assoc, SSet.yonedaEquiv_comp _ q]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  rfl

private theorem evaluationLeft (s : twistedArrow (Δ[1] : SSet.{u}) ⟶ twistedArrow C) :
    untwistSimplex (walkingArrowTwLeft ≫ walkingArrowEvaluation (walkingArrowSquare s)) =
      (stdSimplex.σ 0 ≫ stdSimplex.δ 1) ≫ untwistSimplex (walkingArrowTwLeft ≫ s) := by
  have e : untwistSimplex (walkingArrowTwLeft.{u} ≫ evaluationPair) =
      stdSimplex.σ 0 ≫ triangle01 := by
    apply CartesianMonoidalCategory.hom_ext <;> check_ordinal
  rw [evaluationLeg, e, Category.assoc, walkingArrowSquare, triangle01_glue, Category.assoc]

private theorem evaluationRight (s : twistedArrow (Δ[1] : SSet.{u}) ⟶ twistedArrow C) :
    untwistSimplex (walkingArrowTwRight ≫ walkingArrowEvaluation (walkingArrowSquare s)) =
      (stdSimplex.σ 2 ≫ stdSimplex.δ 2) ≫ untwistSimplex (walkingArrowTwRight ≫ s) := by
  have e : untwistSimplex (walkingArrowTwRight.{u} ≫ evaluationPair) =
      stdSimplex.σ 2 ≫ triangle10 := by
    apply CartesianMonoidalCategory.hom_ext <;> check_ordinal
  rw [evaluationLeg, e, Category.assoc, walkingArrowSquare, triangle10_glue, Category.assoc]

/-- Extracting the square after evaluation recovers it strictly. -/
theorem walkingArrowSquare_evaluation (q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    walkingArrowSquare (walkingArrowEvaluation q) = q := by
  apply SimplicialSquareGluing.isPushout.hom_ext
  · rw [walkingArrowSquare, triangle10_glue, evaluationLeg, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> check_ordinal
  · rw [walkingArrowSquare, triangle01_glue, evaluationLeg, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> check_ordinal

private theorem constantBlock (f g : (Δ[2] : SSet.{u}) ⟶ Δ[1]) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    f ≫ stdSimplex.σ 0 ≫ x = g ≫ stdSimplex.σ 0 ≫ x := by
  rw [← Category.assoc, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
    (f ≫ stdSimplex.σ 0) (g ≫ stdSimplex.σ 0)]

private theorem leftBlock (s : twistedArrow (Δ[1] : SSet.{u}) ⟶ twistedArrow C)
    {Z : (Δ[1] : SSet.{u}) ⟶ C} (hs : s ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z) :
    stdSimplex.map (inl' ⦋2⦌ ⦋2⦌) ≫ aLeft ≫ untwistSimplex (walkingArrowTwLeft ≫ s) =
    stdSimplex.map (inl' ⦋2⦌ ⦋2⦌) ≫ aBase ≫ untwistSimplex (walkingArrowTwLeft ≫ s) := by
  have h := untwist_source (walkingArrowTwLeft ≫ s)
  rw [Category.assoc, hs, walkingArrowTwLeft_source_assoc] at h
  have e₀ : stdSimplex.map (inl' ⦋2⦌ ⦋2⦌) ≫ aLeft.{u} =
      stdSimplex.σ 0 ≫ stdSimplex.map (inl' ⦋1⦌ ⦋1⦌) := by check_ordinal
  have e₁ : stdSimplex.map (inl' ⦋2⦌ ⦋2⦌) ≫ aBase.{u} =
      stdSimplex.σ 1 ≫ stdSimplex.map (inl' ⦋1⦌ ⦋1⦌) := by check_ordinal
  rw [← Category.assoc _ aBase, ← Category.assoc, e₀, e₁, Category.assoc, Category.assoc,
    ← h]
  exact constantBlock _ _ _

private theorem rightConstant (s : twistedArrow (Δ[1] : SSet.{u}) ⟶ twistedArrow C)
    {E : (Δ[1] : SSet.{u}) ⟶ C}
    (hs : s ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E) :
    stdSimplex.map (inr' ⦋1⦌ ⦋1⦌) ≫ untwistSimplex (walkingArrowTwRight ≫ s) =
      stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ E := by
  exact untwist_target_one (walkingArrowTwRight ≫ s) (stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ E) (by
    have e : (stdSimplex.σ 0 ≫ (stdSimplex.opIso ⦋0⦌).inv : (Δ[1] : SSet.{u}) ⟶ _) =
        (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.σ 0) := by
      apply SSet.yonedaEquiv.injective
      apply opObjEquiv.injective
      apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      refine DFunLike.ext _ _ fun i ↦ ?_
      fin_cases i <;> rfl
    rw [Category.assoc, hs, walkingArrowTwRight_target_assoc, Functor.map_comp,
      Functor.map_comp, ← Category.assoc, e, Category.assoc])

private theorem rightBlock (s : twistedArrow (Δ[1] : SSet.{u}) ⟶ twistedArrow C)
    {E : (Δ[1] : SSet.{u}) ⟶ C}
    (hs : s ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E) :
    stdSimplex.map (inr' ⦋2⦌ ⦋2⦌) ≫ aRight ≫ untwistSimplex (walkingArrowTwRight ≫ s) =
    stdSimplex.map (inr' ⦋2⦌ ⦋2⦌) ≫ aBase ≫ untwistSimplex (walkingArrowTwRight ≫ s) := by
  have h := rightConstant s hs
  have e₀ : stdSimplex.map (inr' ⦋2⦌ ⦋2⦌) ≫ aRight.{u} =
      stdSimplex.σ 1 ≫ stdSimplex.map (inr' ⦋1⦌ ⦋1⦌) := by check_ordinal
  have e₁ : stdSimplex.map (inr' ⦋2⦌ ⦋2⦌) ≫ aBase.{u} =
      stdSimplex.σ 0 ≫ stdSimplex.map (inr' ⦋1⦌ ⦋1⦌) := by check_ordinal
  rw [← Category.assoc _ aBase, ← Category.assoc, e₀, e₁, Category.assoc, Category.assoc, h]
  exact constantBlock _ _ _

private theorem bottomNat {X Y : SSet.{u}} (i : X ⟶ Y) : i ≫ ι₀ = ι₀ ≫ i ▷ Δ[1] := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, ι₀_fst, whiskerRight_fst, ← Category.assoc,
      ι₀_fst, Category.id_comp, Category.comp_id]
  · rw [Category.assoc, Category.assoc, ι₀_snd, whiskerRight_snd, ι₀_snd, SSet.comp_const]

private theorem topNat {X Y : SSet.{u}} (i : X ⟶ Y) : i ≫ ι₁ = ι₁ ≫ i ▷ Δ[1] := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, ι₁_fst, whiskerRight_fst, ← Category.assoc,
      ι₁_fst, Category.id_comp, Category.comp_id]
  · rw [Category.assoc, Category.assoc, ι₁_snd, whiskerRight_snd, ι₁_snd, SSet.comp_const]

/-- Normalization is a homotopy over the **original** twisted-arrow base, from
square evaluation back to the given lift. The two homotopies glue because each
is constant on the common long edge. No fibrancy is needed. -/
theorem walkingArrowNormalization (s : twistedArrow (Δ[1] : SSet.{u}) ⟶ twistedArrow C)
    {Z E : (Δ[1] : SSet.{u}) ⟶ C}
    (hZ : s ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z)
    (hE : s ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E) :
    ∃ H : twistedArrow (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ twistedArrow C,
      ι₀ ≫ H = walkingArrowEvaluation (walkingArrowSquare s) ∧ ι₁ ≫ H = s ∧
      H ≫ twistedArrowProjection C = fst _ _ ≫
        prod.lift (twistedArrowSource _ ≫ Z) (twistedArrowTarget _ ≫ opFunctor.map E) := by
  obtain ⟨L, l₀, l₁, lc, lp⟩ := normalizeEdge (walkingArrowTwLeft ≫ s) aLeft
    (stdSimplex.σ 0 ≫ stdSimplex.δ 1) (by check_ordinal) (by check_ordinal) (leftBlock s hZ) (by
      rw [← Category.assoc _ aBase, ← Category.assoc]
      congr 1
      check_ordinal)
  obtain ⟨R, r₀, r₁, rc, rp⟩ := normalizeEdge (walkingArrowTwRight ≫ s) aRight
    (stdSimplex.σ 2 ≫ stdSimplex.δ 2) (by check_ordinal) (by check_ordinal) (by
      rw [← Category.assoc _ aBase, ← Category.assoc]
      congr 1
      check_ordinal) (rightBlock s hE)
  have P : IsPushout (stdSimplex.δ 1 ▷ Δ[1]) (stdSimplex.δ 1 ▷ Δ[1])
      (walkingArrowTwLeft.{u} ▷ Δ[1]) (walkingArrowTwRight ▷ Δ[1]) :=
    (tensorRight Δ[1]).map_isPushout isPushout_walkingArrowTw
  have w : stdSimplex.δ 1 ▷ Δ[1] ≫ L = stdSimplex.δ 1 ▷ Δ[1] ≫ R := by
    rw [lc, rc, ← Category.assoc (stdSimplex.δ 1), isPushout_walkingArrowTw.w, Category.assoc]
  refine ⟨P.desc L R w, ?_, ?_, ?_⟩
  · apply isPushout_walkingArrowTw.hom_ext
    · rw [← Category.assoc, bottomNat, Category.assoc, P.inl_desc]
      exact untwistSimplex.injective (l₀.trans (evaluationLeft s).symm)
    · rw [← Category.assoc, bottomNat, Category.assoc, P.inr_desc]
      exact untwistSimplex.injective (r₀.trans (evaluationRight s).symm)
  · apply isPushout_walkingArrowTw.hom_ext
    · rw [← Category.assoc, topNat, Category.assoc, P.inl_desc, l₁]
    · rw [← Category.assoc, topNat, Category.assoc, P.inr_desc, r₁]
  · have h : prod.lift (twistedArrowSource _ ≫ Z) (twistedArrowTarget _ ≫ opFunctor.map E) =
        s ≫ twistedArrowProjection C := by
      apply prod.hom_ext
      · rw [prod.lift_fst, Category.assoc, twistedArrowProjection_fst, hZ]
      · rw [prod.lift_snd, Category.assoc, twistedArrowProjection_snd, hE]
    rw [h]
    apply P.hom_ext
    · rw [P.inl_desc_assoc, lp, whiskerRight_fst_assoc, Category.assoc]
    · rw [P.inr_desc_assoc, rp, whiskerRight_fst_assoc, Category.assoc]

/-! ### Points of the literal end -/

private theorem pointLift {B : SSet.{u}} {F : B ⟶ C} {G : B ⟶ C.op}
    (x : (Δ[0] : SSet.{u}) ⟶ MappingEnd F G) :
    ∃ (s : B ⟶ twistedArrow C) (hf : s ≫ twistedArrowSource C = F)
      (hg : s ≫ twistedArrowTarget C = G), mappingEndPoint s hf hg = x := by
  let j := lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B)
  let t := sectionSpaceHomEquiv (twistedArrowProjection C) (prod.lift F G) Δ[0] x
  have h : (j ≫ t.val) ≫ twistedArrowProjection C = prod.lift F G := by
    rw [Category.assoc, t.property, ← Category.assoc, lift_fst, Category.id_comp]
  refine ⟨j ≫ t.val, ?_, ?_, ?_⟩
  · rw [← twistedArrowProjection_fst, ← Category.assoc, h, prod.lift_fst]
  · rw [← twistedArrowProjection_snd, ← Category.assoc, h, prod.lift_snd]
  · have e : fst B Δ[0] ≫ j = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.id_comp, Category.comp_id]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    apply sectionSpace_hom_ext
    rw [mappingEndPoint, Equiv.apply_symm_apply]
    exact (Category.assoc _ j t.val).symm.trans (by rw [e, Category.id_comp])

private theorem bottomWhisker (B : SSet.{u}) : B ◁ stdSimplex.δ (1 : Fin 2) = fst B _ ≫ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, Category.assoc, ι₀_fst, Category.comp_id]
    · rw [whiskerLeft_snd, Category.assoc, ι₀_snd, stdSimplex.δ_one_eq_const,
        SSet.comp_const, SSet.comp_const]

private theorem topWhisker (B : SSet.{u}) : B ◁ stdSimplex.δ (0 : Fin 2) = fst B _ ≫ ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, Category.assoc, ι₁_fst, Category.comp_id]
    · rw [whiskerLeft_snd, Category.assoc, ι₁_snd, stdSimplex.δ_zero_eq_const,
        SSet.comp_const, SSet.comp_const]

private theorem cylinderPoint {B : SSet.{u}} {F : B ⟶ C} {G : B ⟶ C.op}
    {s t : B ⟶ twistedArrow C} (hs : s ≫ twistedArrowSource C = F)
    (ks : s ≫ twistedArrowTarget C = G) (ht : t ≫ twistedArrowSource C = F)
    (kt : t ≫ twistedArrowTarget C = G) (H : B ⊗ (Δ[1] : SSet.{u}) ⟶ twistedArrow C)
    (h₀ : ι₀ ≫ H = s) (h₁ : ι₁ ≫ H = t)
    (hp : H ≫ twistedArrowProjection C = fst _ _ ≫ prod.lift F G) :
    Nonempty (SSet.Homotopy (mappingEndPoint s hs ks) (mappingEndPoint t ht kt)) := by
  let p := twistedArrowProjection C
  let g := prod.lift F G
  let k := (sectionSpaceHomEquiv p g Δ[1]).symm ⟨H, hp⟩
  have edge (i : Fin 2) : (sectionSpaceHomEquiv p g Δ[0] (stdSimplex.δ i ≫ k)).val =
      B ◁ stdSimplex.δ i ≫ H := by
    change MonoidalClosed.uncurry ((stdSimplex.δ i ≫ k) ≫ pullback.fst _ _) = _
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left]
    congr 1
    exact congrArg Subtype.val ((sectionSpaceHomEquiv p g Δ[1]).apply_symm_apply ⟨H, hp⟩)
  refine ⟨{ h := snd _ _ ≫ k, h₀ := ?_, h₁ := ?_, rel :=
    ((Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u}))).isInitialObj (tensorRight Δ[1])).hom_ext _ _ }⟩
  · change ι₀ ≫ snd _ _ ≫ k = mappingEndPoint s hs ks
    rw [ι₀_snd_assoc, ← stdSimplex.δ_one_eq_const]
    apply sectionSpace_hom_ext
    rw [edge, bottomWhisker, Category.assoc, h₀, mappingEndPoint, Equiv.apply_symm_apply]
  · change ι₁ ≫ snd _ _ ≫ k = mappingEndPoint t ht kt
    rw [ι₁_snd_assoc, ← stdSimplex.δ_zero_eq_const]
    apply sectionSpace_hom_ext
    rw [edge, topWhisker, Category.assoc, h₁, mappingEndPoint, Equiv.apply_symm_apply]

/-- Every point of the walking-arrow end is homotopic in that very end to
an evaluation of a square with the prescribed boundaries. -/
theorem exists_walkingArrowSquare {Z E : (Δ[1] : SSet.{u}) ⟶ C}
    (x : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    ∃ q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, ι₀ ≫ q = Z ∧ ι₁ ≫ q = E ∧
      ∃ (hz : walkingArrowEvaluation q ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z)
        (he : walkingArrowEvaluation q ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E),
        Nonempty (SSet.Homotopy (mappingEndPoint _ hz he) x) := by
  obtain ⟨s, hZ, hE, rfl⟩ := pointLift x
  obtain ⟨H, h₀, h₁, hp⟩ := walkingArrowNormalization s hZ hE
  have hb := congrArg (ι₀ ≫ ·) hp
  rw [← Category.assoc, h₀, ← Category.assoc, ι₀_fst, Category.id_comp] at hb
  refine ⟨walkingArrowSquare s, walkingArrowSquare_source s hZ, walkingArrowSquare_target s hE,
    ?_, ?_, cylinderPoint _ _ hZ hE H h₀ h₁ hp⟩
  · rw [← twistedArrowProjection_fst, ← Category.assoc, hb, prod.lift_fst]
  · rw [← twistedArrowProjection_snd, ← Category.assoc, hb, prod.lift_snd]
/-! ### Comparison on vertices of the right mapping space -/

open MonoidalClosed Opposite

private theorem uncurryVertex {K : SSet.{u}} (f : K ⟶ C) :
    uncurry (SSet.yonedaEquiv.symm (diagramVertex f)) = fst _ Δ[0] ≫ f := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h, Category.id_comp] using uncurry_functionSpaceDiagramPoint f Δ[0]

private theorem exists_transformation {K : SSet.{u}} {Z E : K ⟶ C}
    (q : K ⊗ Δ[1] ⟶ C) (hZ : ι₀ ≫ q = Z) (hE : ι₁ ≫ q = E) :
    ∃ t : (Δ[0] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.rightMappingSpace
      (diagramVertex Z) (diagramVertex E),
      (rightMappingSpaceVertexEquiv _ _ (SSet.yonedaEquiv t)).edge = SSet.yonedaEquiv (curry q) := by
  have h₀ : stdSimplex.δ 1 ≫ curry q = SSet.yonedaEquiv.symm (diagramVertex Z) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, bottomWhisker, Category.assoc, hZ, uncurryVertex]
  have h₁ : stdSimplex.δ 0 ≫ curry q = SSet.yonedaEquiv.symm (diagramVertex E) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, topWhisker, Category.assoc, hE, uncurryVertex]
  let e : ((ihom K).obj C).Edge (diagramVertex Z) (diagramVertex E) :=
    Edge.mk (SSet.yonedaEquiv (curry q)) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply]) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply])
  refine ⟨SSet.yonedaEquiv.symm ((rightMappingSpaceVertexEquiv _ _).symm e), ?_⟩
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

private theorem evaluationApp (q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (d : SimplexCategoryᵒᵖ) (z : (twistedArrow (Δ[1] : SSet.{u})).obj d) (a : (Δ[0] : SSet.{u}).obj d) :
    (walkingArrowEvaluation q).app d z =
      ((ihom.ev Δ[1]).app C).app (twistedArrowOrdinal.op.obj d)
        (z, (SSet.const (Y := twistedArrow ((ihom Δ[1]).obj C))
          (show ((ihom Δ[1]).obj C) _⦋1⦌ from SSet.yonedaEquiv (curry q))).app d a) := by
  have h := congrArg (fun f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C ↦
    (walkingArrowEvaluation f).app d z) (uncurry_curry q).symm
  rw [uncurry_eq] at h
  refine h.trans ?_
  have e := (curry q).naturality_apply
    (twistedArrowOrdinal.map (SimplexCategory.const d.unop ⦋0⦌ 0)).op
    (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  exact congrArg (fun b ↦ ((ihom.ev Δ[1]).app C).app (twistedArrowOrdinal.op.obj d) (z, b)) e

/-- Every end point has a right transformation whose evaluation family is
homotopic to it. The equality specifies that family in **all** degrees, not just
at the vertices of the twisted-arrow index. -/
theorem exists_walkingArrowTransformation {Z E : (Δ[1] : SSet.{u}) ⟶ C}
    (x : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    ∃ (t : (Δ[0] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.rightMappingSpace
        (diagramVertex Z) (diagramVertex E)) (y : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E),
      (∀ d z, (sectionSpaceHomEquiv (twistedArrowProjection C) _ Δ[0] y).val.app d z =
        ((ihom.ev Δ[1]).app C).app (twistedArrowOrdinal.op.obj d)
          (z.1, (SSet.const (Y := twistedArrow ((ihom Δ[1]).obj C))
            (rightMappingSpaceVertexEquiv _ _ (SSet.yonedaEquiv t)).edge).app d z.2)) ∧
      Nonempty (SSet.Homotopy y x) := by
  obtain ⟨q, hZ, hE, hz, he, h⟩ := exists_walkingArrowSquare x
  obtain ⟨t, ht⟩ := exists_transformation q hZ hE
  refine ⟨t, mappingEndPoint _ hz he, ?_, h⟩
  intro d z
  rw [mappingEndPoint, Equiv.apply_symm_apply, ht]
  exact evaluationApp q d z.1 z.2

end
end HigherToposTheory.WeakExponentialLimit

module

public import HigherToposTheory.Chapter5.LiteralColimitPreservingPresentability
public import HigherToposTheory.Chapter6.ZeroTopoiLocales
public import HigherToposTheory.Chapter6.ZeroToposClassification
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Witnesses and negative controls for `LiteralColimitPreservingPresentability` (HTT 5.5.3.8 & 5.5.3.9)

All witnesses invoke the exported declarations of
`HigherToposTheory.LiteralColimitPreservingPresentability` on concrete Book quasicategories
(`printedPresheaves Δ[1]`, `spaces.{0}`, and `B := nerve (ULift.{1, 0} Bool)`):

1. **Satisfiability & literal `Ind_κ` presentability of `B = nerve (ULift.{1, 0} Bool)` and
   `spaces.{0}`**:
   - `isIndPresentable_boolNerve`: `IsIndAccessible.{0} B ∧ AdmitsSmallColimits.{0, 1} B`,
     together with `isIndKappaAccessible_boolNerve : IsIndKappaAccessible.{0} B Cardinal.aleph0`.
   - `accessibleLocalization_boolNerve`: concrete instantiation of
     `exists_accessibleLocalization_printedPresheaves_of_isIndPresentable` on `B`.
2. **Non-trivial positive witnesses beyond `A = Δ[0]`**:
   - `isIndPresentable_funL_presheavesDelta1_spaces` and
     `isIndPresentable_funL_presheavesDelta1_bool`: unconditional literal `Ind_κ` presentability of
     `Fun^L(printedPresheaves Δ[1], spaces.{0})` and `Fun^L(printedPresheaves Δ[1], B)`.
   - `isIndPresentable_funLL_presheavesDelta1_bool`: unconditional literal `Ind_κ` presentability
     of `Fun^L(P(Δ[1]), B)`, `Fun^L(P(Δ[1]), Fun^L(P(Δ[1]), B))`, and
     `Fun^{L,L}(P(Δ[1]) × P(Δ[1]), B)`.
   - `isIndPresentable_funL_spaces_bool`: unconditional literal `Ind_κ` presentability of
     `Fun^L(spaces.{0}, B)`.
   - `compactGeneratorReduction_bool_spaces`: unconditional compact-generator equivalence
     `Fun^L(B, spaces.{0}) ≃ Fun^{ω-rex}(ulift(S), spaces.{0})` via
     `exists_kappaClosed_smallModel_and_funLEquivalence`.
   - `categoricalEquivalences_colimitDiagramRestriction_binary_bool`: concrete non-empty diagram
     shape `K = nerve (Discrete (ULift.{1, 0} Bool))` instantiation of
     `categoricalEquivalences_colimitDiagramRestriction` into `B`.
   - `andBifunctor_factors_via_literal5539`: non-constant bifunctor `andBifunctor : B ⊗ B ⟶ B`
     satisfying `PreservesSmallColimitsSeparately` and factoring through `funL B B` as a
     colimit-preserving functor via `factors_and_preservesSmallColimits_iff_of_isIndPresentable`
     (with `andBifunctor (false, false) ≠ andBifunctor (true, true)`).
3. **Negative controls**:
   - `constTrue_not_mem_colimitPreservingFunctors`: `constTrue : B ⟶ B` fails to preserve the
     empty colimit, hence lies outside `colimitPreservingFunctors.{0, 1} B B` (and outside
     `funL.{0, 1} B B`, matching `colimitPreservingFunctors_eq_funL`).
   - `fst_not_factors_via_literal5539`: `fst B B : B ⊗ B ⟶ B` preserves colimits in the first
     variable yet fails at `true` in the second variable, so by
     `factors_and_preservesSmallColimits_iff_of_isIndPresentable` its currying `curry (fst B B)`
     does not factor through `funL B B` as a small-colimit-preserving functor.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.LiteralColimitPreservingPresentability
open HigherToposTheory.ColimitPreservingFunctorPresentability
open HigherToposTheory.ColimitPreservingBifunctors
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open scoped Simplicial

namespace HigherToposTheory.Examples.LiteralColimitPreservingPresentability

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The lifted two-element Boolean lattice `ULift.{1, 0} Bool`. -/
abbrev BPoset : Type 1 := ULift.{1, 0} Bool

/-- The presentable quasicategory `B := nerve (ULift.{1, 0} Bool)` in `SSet.{1}`. -/
abbrev B : SSet.{1} := nerve BPoset

/-- The `false` vertex of `B`. -/
def vFalse : B _⦋0⦌ := nerveEquiv.symm (ULift.up false)

/-- The `true` vertex of `B`. -/
def vTrue : B _⦋0⦌ := nerveEquiv.symm (ULift.up true)

private theorem vFalse_ne_vTrue : vFalse ≠ vTrue := by
  intro h
  have h' := congrArg (fun x ↦ (nerveEquiv x).down) h
  simp only [vFalse, vTrue, Equiv.apply_symm_apply] at h'
  exact Bool.false_ne_true h'

private theorem boolVertex_cases (x : B _⦋0⦌) : x = vFalse ∨ x = vTrue := by
  rcases h : (nerveEquiv x).down with _ | _
  · left
    apply nerveEquiv.injective
    apply ULift.ext
    simpa [vFalse] using h
  · right
    apply nerveEquiv.injective
    apply ULift.ext
    simpa [vTrue] using h

private def nerveOfMonotone {P Q : Type 1} [PartialOrder P] [PartialOrder Q]
    (f : P → Q) (hf : Monotone f) : nerve P ⟶ nerve Q :=
  nerveMap hf.functor

private theorem preservesSmallColimits_nerveOfMonotone
    (f : BPoset → BPoset) (hf : Monotone f)
    (hSup : ∀ s : Set BPoset, f (sSup s) = sSup (f '' s)) :
    PreservesSmallColimits.{0, 1} (nerveOfMonotone f hf) := by
  intro K _ q hq
  have hLUB : IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ q)))
      (posetNerveEval (simplicialRightConePoint.app K ≫ q) (stdSimplex.obj₀Equiv.symm 0)) :=
    (isColimitDiagram_nerve_iff q).1 hq
  refine (isColimitDiagram_nerve_iff (q ≫ nerveOfMonotone f hf)).2 ?_
  have hApex : posetNerveEval (simplicialRightConePoint.app K ≫ q) (stdSimplex.obj₀Equiv.symm 0) =
      sSup (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ q))) :=
    hLUB.sSup_eq.symm
  have hRange : Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ q ≫ nerveOfMonotone f hf)) =
      f '' Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ q)) := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨posetNerveEval (simplicialRightConeDiagram.app K ≫ q) k, ⟨k, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, rfl⟩
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ q ≫ nerveOfMonotone f hf)))
    (f (posetNerveEval (simplicialRightConePoint.app K ≫ q) (stdSimplex.obj₀Equiv.symm 0)))
  rw [hRange, hApex, hSup]
  exact isLUB_sSup _

/-! ### 1. Satisfiability: literal `Ind_κ` presentability of `B` and `spaces.{0}` -/

/-- `B = nerve (ULift.{1, 0} Bool)` is literally `ℵ₀`-accessible (`IsIndKappaAccessible`). -/
theorem isIndKappaAccessible_boolNerve :
    IsIndKappaAccessible.{0} B Cardinal.aleph0.{0} := by
  have hCard : HasCardinalLT Bool Cardinal.aleph0.{0} := by
    unfold HasCardinalLT
    simp
  exact isIndKappaAccessible_iff.2
    (isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0 hCard
      (SSet.categoricalEquivalences.id_mem _))

/-- `B = nerve (ULift.{1, 0} Bool)` is presentable in the literal `Ind_κ` sense
(`IsIndAccessible ∧ AdmitsSmallColimits`). -/
theorem isIndPresentable_boolNerve :
    IsIndAccessible.{0} B ∧ AdmitsSmallColimits.{0, 1} B :=
  (isIndAccessible_and_admitsSmallColimits_nerve_iff_isLUB Bool).2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩

/-- `B` is realized as an accessible localization of `printedPresheaves A` for a small
quasicategory `A : SSet.{0}`. -/
theorem accessibleLocalization_boolNerve :
    ∃ (A : SSet.{0}) (_ : A.Quasicategory) (κ : Cardinal.{0})
      (L : printedPresheaves A ⟶ B) (G : B ⟶ printedPresheaves A),
      IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧
        IsSmallKappaContinuous.{1, 0, 0} (L ≫ G) κ :=
  exists_accessibleLocalization_printedPresheaves_of_isIndPresentable isIndPresentable_boolNerve

/-! ### 2. Unconditional literal presentability beyond `A = Δ[0]` -/

/-- Unconditional literal `Ind_κ` presentability of `Fun^L(P(Δ[1]), S)` (non-point presheaf
domain `Δ[1]`, moving target `spaces.{0}`). -/
theorem isIndPresentable_funL_presheavesDelta1_spaces :
    IsIndAccessible.{0}
        (colimitPreservingFunctors.{0, 1} (printedPresheaves (Δ[1] : SSet.{0})) spaces.{0} :
          SSet.{1}) ∧
      AdmitsSmallColimits.{0, 1}
        (colimitPreservingFunctors.{0, 1} (printedPresheaves (Δ[1] : SSet.{0})) spaces.{0} :
          SSet.{1}) :=
  isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors_printedPresheaves
    (Δ[1] : SSet.{0}) isIndAccessible_and_admitsSmallColimits_spaces

/-- Unconditional literal `Ind_κ` presentability of `Fun^L(P(Δ[1]), B)`. -/
theorem isIndPresentable_funL_presheavesDelta1_bool :
    IsIndAccessible.{0}
        (colimitPreservingFunctors.{0, 1} (printedPresheaves (Δ[1] : SSet.{0})) B : SSet.{1}) ∧
      AdmitsSmallColimits.{0, 1}
        (colimitPreservingFunctors.{0, 1} (printedPresheaves (Δ[1] : SSet.{0})) B : SSet.{1}) :=
  isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors_printedPresheaves
    (Δ[1] : SSet.{0}) isIndPresentable_boolNerve

/-- Unconditional literal `Ind_κ` presentability of the full HTT Remark 5.5.3.9 internal-hom
triple `Fun^L(P(Δ[1]), B)`, `Fun^L(P(Δ[1]), Fun^L(P(Δ[1]), B))`, and
`Fun^{L,L}(P(Δ[1]) × P(Δ[1]), B)`. -/
theorem isIndPresentable_funLL_presheavesDelta1_bool :
    (IsIndAccessible.{0} (funL.{0, 1} (printedPresheaves (Δ[1] : SSet.{0})) B : SSet.{1}) ∧
        AdmitsSmallColimits.{0, 1}
          (funL.{0, 1} (printedPresheaves (Δ[1] : SSet.{0})) B : SSet.{1})) ∧
      (IsIndAccessible.{0} (funL.{0, 1} (printedPresheaves (Δ[1] : SSet.{0}))
          (funL.{0, 1} (printedPresheaves (Δ[1] : SSet.{0})) B : SSet.{1}) : SSet.{1}) ∧
        AdmitsSmallColimits.{0, 1} (funL.{0, 1} (printedPresheaves (Δ[1] : SSet.{0}))
          (funL.{0, 1} (printedPresheaves (Δ[1] : SSet.{0})) B : SSet.{1}) : SSet.{1})) ∧
      (IsIndAccessible.{0} (funLL.{0, 1} (printedPresheaves (Δ[1] : SSet.{0}))
          (printedPresheaves (Δ[1] : SSet.{0})) B : SSet.{1}) ∧
        AdmitsSmallColimits.{0, 1} (funLL.{0, 1} (printedPresheaves (Δ[1] : SSet.{0}))
          (printedPresheaves (Δ[1] : SSet.{0})) B : SSet.{1})) :=
  isIndAccessible_and_admitsSmallColimits_funLL_printedPresheaves
    (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0}) isIndPresentable_boolNerve

/-- Unconditional literal `Ind_κ` presentability of `Fun^L(spaces.{0}, B)`. -/
theorem isIndPresentable_funL_spaces_bool :
    IsIndAccessible.{0} (colimitPreservingFunctors.{0, 1} spaces.{0} B : SSet.{1}) ∧
      AdmitsSmallColimits.{0, 1} (colimitPreservingFunctors.{0, 1} spaces.{0} B : SSet.{1}) :=
  isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors_spaces isIndPresentable_boolNerve

/-- Unconditional compact-generator reduction of `Fun^L(B, spaces.{0})` to `ω`-colimit-preserving
functors out of a small `ℵ₀`-closed model `S` of `B`. -/
theorem compactGeneratorReduction_bool_spaces :
    ∃ (S : SSet.{0}) (_ : S.Quasicategory) (_ : IsKappaClosed S Cardinal.aleph0.{0})
      (e : (colimitPreservingFunctors.{0, 1} B spaces.{0} : SSet.{1}) ⟶
        (functorsPreservingColimits (fun K ↦ LeanFormalizations.Quasicategories.IsKappaSmall K
          Cardinal.aleph0.{0}) ((SSet.uliftFunctor.{1, 0}).obj S) spaces.{0} : SSet.{1})),
      SSet.categoricalEquivalences e :=
  exists_kappaClosed_smallModel_and_funLEquivalence
    ⟨isIndKappaAccessible_boolNerve, isIndPresentable_boolNerve.2⟩
    isIndAccessible_and_admitsSmallColimits_spaces.2

/-- Non-empty diagram shape witness for `categoricalEquivalences_colimitDiagramRestriction`:
binary coproduct diagrams in `B` restrict equivalently to pairs of objects of `B`. -/
theorem categoricalEquivalences_colimitDiagramRestriction_binary_bool :
    SSet.categoricalEquivalences
      (colimitDiagramRestriction (nerve (Discrete (ULift.{1, 0} Bool))) B) :=
  categoricalEquivalences_colimitDiagramRestriction fun d ↦
    @isIndPresentable_boolNerve.2 (nerve (Discrete (ULift.{1, 0} Bool)))
      (fun _ ↦ small_of_injective (f := fun x : ComposableArrows (Discrete (ULift.{1, 0} Bool)) _ ↦
        (x.obj 0).as.down) fun x y h ↦
        ComposableArrows.ext (fun i ↦ by
          have hx := Discrete.eq_of_hom (x.map (homOfLE (Fin.zero_le i)))
          have hy := Discrete.eq_of_hom (y.map (homOfLE (Fin.zero_le i)))
          exact Discrete.ext (ULift.ext (by rw [← congrArg ULift.down hx, ← congrArg ULift.down hy]; exact h)))
          (fun _ _ ↦ Subsingleton.elim _ _)) d

/-! ### 3. Non-constant positive witness & negative controls for HTT Remark 5.5.3.9 -/

/-- The non-constant conjunction bifunctor `andBifunctor : B ⊗ B ⟶ B`, `(x, y) ↦ x && y`. -/
def andBifunctor : B ⊗ B ⟶ B where
  app _ := TypeCat.ofHom fun xy ↦
    { obj := fun i ↦ ULift.up ((xy.1.obj i).down && (xy.2.obj i).down)
      map := fun {i j} h ↦ homOfLE (by
        have h1 : xy.1.obj i ≤ xy.1.obj j := leOfHom (xy.1.map h)
        have h2 : xy.2.obj i ≤ xy.2.obj j := leOfHom (xy.2.map h)
        have h1' : (xy.1.obj i).down ≤ (xy.1.obj j).down := h1
        have h2' : (xy.2.obj i).down ≤ (xy.2.obj j).down := h2
        change ((xy.1.obj i).down && (xy.2.obj i).down) ≤
          ((xy.1.obj j).down && (xy.2.obj j).down)
        cases h1a : (xy.1.obj i).down <;> cases h2a : (xy.2.obj i).down <;>
          cases h1b : (xy.1.obj j).down <;> cases h2b : (xy.2.obj j).down <;> simp_all)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- `andBifunctor` is non-constant: `(false, false) ↦ false ≠ true = (true, true)`. -/
theorem andBifunctor_nonconstant :
    andBifunctor.app (op ⦋0⦌) (vFalse, vFalse) ≠ andBifunctor.app (op ⦋0⦌) (vTrue, vTrue) := by
  intro h
  have h' := congrArg (fun x ↦ (nerveEquiv x).down) h
  change false = true at h'
  exact Bool.false_ne_true h'

private theorem constFalse_preservesSmallColimits :
    PreservesSmallColimits.{0, 1} (SSet.const vFalse : B ⟶ B) := by
  have hEq : (SSet.const vFalse : B ⟶ B) =
      nerveOfMonotone (fun _ : BPoset ↦ ULift.up false) (fun _ _ _ ↦ le_refl _) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
  rw [hEq]
  intro K _ q hq
  exact preservesSmallColimits_nerveOfMonotone _ _ (fun s ↦ by
    apply le_antisymm
    · exact bot_le
    · refine sSup_le ?_
      rintro _ ⟨_, _, rfl⟩
      exact le_refl _) q hq

/-- `andBifunctor` preserves `0`-small colimits separately in each variable, hence its currying
factors through `funL B B` as a small-colimit-preserving functor via
`factors_and_preservesSmallColimits_iff_of_isIndPresentable`. -/
theorem andBifunctor_factors_via_literal5539 :
    ∃ F₀ : B ⟶ (funL.{0, 1} B B : SSet.{1}),
      F₀ ≫ (funL.{0, 1} B B).ι = curry andBifunctor ∧ PreservesSmallColimits.{0, 1} F₀ := by
  rw [factors_and_preservesSmallColimits_iff_of_isIndPresentable
    isIndPresentable_boolNerve isIndPresentable_boolNerve isIndPresentable_boolNerve,
    uncurry_curry]
  refine ⟨fun c' ↦ ?_, fun c ↦ ?_⟩
  · rcases boolVertex_cases c' with rfl | rfl
    · have hSlice : sliceLeft andBifunctor vFalse = SSet.const vFalse := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        apply ULift.ext
        change ((x.obj i).down && false) = false
        simp
      rw [hSlice]
      intro K _ q hq
      exact constFalse_preservesSmallColimits q hq
    · have hSlice : sliceLeft andBifunctor vTrue = 𝟙 B := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        apply ULift.ext
        change ((x.obj i).down && true) = (x.obj i).down
        simp
      rw [hSlice]
      intro K _ q hq
      exact preservesSmallColimits_of_categoricalEquivalences
        (SSet.categoricalEquivalences.id_mem B) q hq
  · rcases boolVertex_cases c with rfl | rfl
    · have hSlice : sliceRight andBifunctor vFalse = SSet.const vFalse := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        apply ULift.ext
        change (false && (x.obj i).down) = false
        simp
      rw [hSlice]
      intro K _ q hq
      exact constFalse_preservesSmallColimits q hq
    · have hSlice : sliceRight andBifunctor vTrue = 𝟙 B := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        apply ULift.ext
        change (true && (x.obj i).down) = (x.obj i).down
        simp
      rw [hSlice]
      intro K _ q hq
      exact preservesSmallColimits_of_categoricalEquivalences
        (SSet.categoricalEquivalences.id_mem B) q hq

/-- Negative control 1: `constTrue : B ⟶ B` fails to preserve the empty colimit, hence does not
belong to `colimitPreservingFunctors.{0, 1} B B` (nor to `funL.{0, 1} B B`). -/
theorem constTrue_not_mem_colimitPreservingFunctors :
    functionSpaceVertexEquiv B B (SSet.const vTrue) ∉
      (colimitPreservingFunctors.{0, 1} B B).obj (op ⦋0⦌) := by
  rw [mem_colimitPreservingFunctors_zero, Equiv.symm_apply_apply]
  intro hPres
  let K : SSet.{1} := nerve (Discrete PEmpty.{2})
  have hKSmall : FunctorToTypes.Small.{0} K := fun d ↦
    small_of_injective (β := PEmpty.{1}) (f := fun x : K.obj d ↦ PEmpty.elim (x.obj 0).as)
      (fun x ↦ PEmpty.elim (x.obj 0).as)
  let p : K ⟶ B :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ PEmpty.elim (x.obj 0).as
      naturality := fun _ _ _ ↦ by ext x; exact PEmpty.elim (x.obj 0).as }
  let pt : (Δ[0] : SSet.{1}) ⟶ B := SSet.const vFalse
  let q : simplicialRightCone K ⟶ B :=
    (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) BPoset).symm
      ⟨(p, pt), fun y _ ↦ PEmpty.elim (y.obj 0).as⟩
  have hq : IsColimitDiagram q := by
    refine (isColimitDiagram_nerve_iff q).2 ?_
    change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ q)))
      (posetNerveEval (simplicialRightConePoint.app K ≫ q) (stdSimplex.obj₀Equiv.symm 0))
    have hRange : Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ q)) = ∅ := by
      ext a
      simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro y
      exact PEmpty.elim (y.obj 0).as
    have hPt : simplicialRightConePoint.app K ≫ q = pt :=
      nervePosetJoinHomEquiv_symm_inr _
    rw [hRange, hPt]
    exact isLUB_empty_iff.2 fun _ ↦ bot_le
  have hColimTrue : IsColimitDiagram (q ≫ SSet.const vTrue) := @hPres K hKSmall q hq
  have hLUBTrue : IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫
      q ≫ SSet.const vTrue)))
      (posetNerveEval (simplicialRightConePoint.app K ≫ q ≫ SSet.const vTrue)
        (stdSimplex.obj₀Equiv.symm 0)) :=
    (isColimitDiagram_nerve_iff (q ≫ SSet.const vTrue)).1 hColimTrue
  have hRangeTrue : Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ q ≫ SSet.const vTrue)) = ∅ := by
    ext a
    simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
    intro y
    exact PEmpty.elim (y.obj 0).as
  rw [hRangeTrue] at hLUBTrue
  have hLe : ULift.up.{1, 0} true ≤ ULift.up.{1, 0} false :=
    (isLUB_empty_iff.1 hLUBTrue) (ULift.up.{1, 0} false)
  have hLe' : true ≤ false := hLe
  exact absurd hLe' (by decide)

/-- Negative control 2: `fst B B : B ⊗ B ⟶ B` preserves colimits in the first variable yet fails
in the second variable at `vTrue`, so by `factors_and_preservesSmallColimits_iff_of_isIndPresentable`
`curry (fst B B)` does not factor through `funL B B` as a small-colimit-preserving functor. -/
theorem fst_not_factors_via_literal5539 :
    ¬ ∃ F₀ : B ⟶ (funL.{0, 1} B B : SSet.{1}),
      F₀ ≫ (funL.{0, 1} B B).ι = curry (fst B B) ∧ PreservesSmallColimits.{0, 1} F₀ := by
  rw [factors_and_preservesSmallColimits_iff_of_isIndPresentable
    isIndPresentable_boolNerve isIndPresentable_boolNerve isIndPresentable_boolNerve,
    uncurry_curry]
  intro hSep
  have hRight : PreservesSmallColimits.{0, 1} (SSet.const vTrue : B ⟶ B) := by
    have hEq : sliceRight (fst B B) vTrue = SSet.const vTrue := by
      unfold sliceRight
      simp
    intro K _ q hq
    rw [← hEq]
    exact hSep.2 vTrue q hq
  exact constTrue_not_mem_colimitPreservingFunctors
    ((mem_colimitPreservingFunctors_zero _).2 (by
      intro K _ q hq
      rw [Equiv.symm_apply_apply]
      exact hRight q hq))

end

end HigherToposTheory.Examples.LiteralColimitPreservingPresentability

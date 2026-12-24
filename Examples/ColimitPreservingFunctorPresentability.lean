module

import HigherToposTheory.Chapter5.ColimitPreservingFunctorPresentability
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter5.LocallySmallQuasicategories
import Mathlib.Order.CompleteLattice.Basic

/-!
# Witnesses and negative controls for HTT Proposition 5.5.3.8 (`Fun^L(C, D)`)

1. **Unconditional presheaf-over-a-point / spaces witnesses**:
   - For `D = spaces.{0}`, evaluation at the representable point gives a categorical equivalence
     `Fun^L(P(Δ[0]), S) ≃ S` (`categoricalEquivalences_evalAtRepresentablePoint_spaces`), and
     `Fun^L(P(Δ[0]), S)` admits all `0`-small colimits.
   - For `D = nerve (ULift.{1} Bool)` (presentable), `Fun^L(P(Δ[0]), nerve (ULift.{1} Bool))` is
     unconditionally presentable (`isPresentable_funL_presheavesPoint_bool`).
2. **Non-trivial small colimit of colimit-preserving functors staying in `Fun^L(C, D)`**:
   - Let `C = nerve (ULift.{1} (Fin 2 → Bool))` and `D = nerve (ULift.{1} Bool)` (both presentable).
   - The coordinate projections `proj0, proj1 : C ⟶ D` preserve all `0`-small colimits, hence lie
     in `Fun^L(C, D)`.
   - Their pointwise binary coproduct `proj0 ⊔ proj1 : C ⟶ D` (`x ↦ x 0 || x 1`) is realized as the
     apex of a concrete colimit cone `q : (nerve (Discrete (ULift.{1} Bool)))▷ ⟶ Fun(C, D)`, stays
     in `Fun^L(C, D)` by `preservesSmallColimits_colimitConeApex`, and is genuinely distinct from
     both summands `proj0` and `proj1`.
   - `Fun^L(C, D)` is unconditionally locally `0`-small and admits all `0`-small colimits.
3. **Negative / boundary witnesses outside `Fun^L(C, D)`**:
   - `constTrue : nerve (ULift.{1} Bool) ⟶ nerve (ULift.{1} Bool)` (`x ↦ true`) fails to preserve
     the empty colimit (`nerve (Discrete PEmpty.{2})`), hence lies outside `Fun^L`.
   - `meetProj : nerve (ULift.{1} (Fin 2 → Bool)) ⟶ nerve (ULift.{1} Bool)` (`x ↦ x 0 && x 1`) is
     monotone and preserves both `⊥` and `⊤`, yet fails to preserve the binary coproduct
     `(true, false) ∨ (false, true) = (true, true)`, hence lies outside `Fun^L(C, D)`.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.ColimitPreservingFunctorPresentability
open scoped Simplicial

namespace HigherToposTheory.Examples.ColimitPreservingFunctorPresentability

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Reusable helpers for nerves of small complete lattices in `SSet.{1}` -/

private theorem admitsSmallColimits_nerve_completeLattice (P : Type 1) [CompleteLattice P] :
    PresheafAmbient.AdmitsSmallColimits.{0, 1} (nerve P) := by
  intro K _ p
  let s : P := sSup (Set.range (posetNerveEval p))
  let pt : (Δ[0] : SSet.{1}) ⟶ nerve P := SSet.const (nerveEquiv.symm s)
  have hLe : ∀ y z, posetNerveEval p y ≤ posetNerveEval pt z := fun y _ ↦ by
    change posetNerveEval p y ≤ s
    exact le_sSup (Set.mem_range_self y)
  let c : simplicialRightCone K ⟶ nerve P :=
    (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) P).symm ⟨(p, pt), hLe⟩
  have hBase : simplicialRightConeDiagram.app K ≫ c = p :=
    nervePosetJoinHomEquiv_symm_inl _
  have hPoint : simplicialRightConePoint.app K ≫ c = pt :=
    nervePosetJoinHomEquiv_symm_inr _
  refine ⟨c, hBase, (isColimitDiagram_nerve_iff c).2 ?_⟩
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c)))
    (posetNerveEval (simplicialRightConePoint.app K ≫ c) (stdSimplex.obj₀Equiv.symm 0))
  rw [hBase, hPoint]
  exact isLUB_sSup _

private theorem isPresentable_nerve_finiteCompleteLattice (P : Type 0) [CompleteLattice P]
    [Finite P] :
    IsPresentableQuasicategory.{0, 1} (nerve (ULift.{1} P)) := by
  have hSmall : IsEssentiallySmallQuasicategory.{0, 1} (nerve (ULift.{1} P)) :=
    ⟨nerve (ULift.{1} P), small_nerve_liftedPoset P, inferInstance, 𝟙 _,
      SSet.categoricalEquivalences.id_mem _⟩
  have hLoc : IsLocallySmallQuasicategory.{0, 1} (nerve (ULift.{1} P)) :=
    fun x y ↦ essentiallySmall_rightMappingSpace hSmall x y
  have hCard : HasCardinalLT P Cardinal.aleph0.{0} := by
    unfold HasCardinalLT
    simp
  have hAcc : IsKappaAccessibleQuasicategory.{1, 0, 0} (nerve (ULift.{1} P)) Cardinal.aleph0.{0} :=
    isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0 hCard
      (SSet.categoricalEquivalences.id_mem _)
  exact ⟨⟨hLoc, ⟨Cardinal.aleph0.{0}, hAcc⟩⟩,
    admitsSmallColimits_nerve_completeLattice (ULift.{1} P)⟩

private def nerveOfMonotone {P Q : Type 1} [PartialOrder P] [PartialOrder Q]
    (f : P → Q) (hf : Monotone f) : nerve P ⟶ nerve Q :=
  nerveMap hf.functor

private theorem posetNerveEval_comp_nerveOfMonotone {K : SSet.{1}} {P Q : Type 1}
    [PartialOrder P] [PartialOrder Q] (g : K ⟶ nerve P) (f : P → Q) (hf : Monotone f)
    (k : K _⦋0⦌) :
    posetNerveEval (g ≫ nerveOfMonotone f hf) k = f (posetNerveEval g k) :=
  rfl

private theorem nerveEquiv_nerveOfMonotone {P Q : Type 1} [PartialOrder P] [PartialOrder Q]
    (f : P → Q) (hf : Monotone f) (x : P) :
    nerveEquiv ((nerveOfMonotone f hf).app (op ⦋0⦌) (nerveEquiv.symm x)) = f x :=
  rfl

private theorem preservesSmallColimits_nerveOfMonotone {P Q : Type 1}
    [CompleteLattice P] [CompleteLattice Q] (f : P → Q) (hf : Monotone f)
    (hSup : ∀ s : Set P, f (sSup s) = sSup (f '' s)) :
    PresheafAmbient.PreservesSmallColimits.{0, 1} (nerveOfMonotone f hf) := by
  intro K _ q hq
  rw [isColimitDiagram_nerve_iff] at hq ⊢
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ q)))
    (posetNerveEval (simplicialRightConePoint.app K ≫ q) (stdSimplex.obj₀Equiv.symm 0)) at hq
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ (q ≫ nerveOfMonotone f hf))))
    (posetNerveEval (simplicialRightConePoint.app K ≫ (q ≫ nerveOfMonotone f hf)) (stdSimplex.obj₀Equiv.symm 0))
  have hEq : posetNerveEval (simplicialRightConePoint.app K ≫ q) (stdSimplex.obj₀Equiv.symm 0) =
      sSup (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ q))) :=
    hq.unique (isLUB_sSup _)
  have hApex : posetNerveEval (simplicialRightConePoint.app K ≫ (q ≫ nerveOfMonotone f hf))
      (stdSimplex.obj₀Equiv.symm 0) =
      f (posetNerveEval (simplicialRightConePoint.app K ≫ q) (stdSimplex.obj₀Equiv.symm 0)) := by
    rw [← Category.assoc]
    rfl
  have hRange : Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ (q ≫ nerveOfMonotone f hf))) =
      f '' Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ q)) := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨posetNerveEval (simplicialRightConeDiagram.app K ≫ q) k, ⟨k, rfl⟩, ?_⟩
      rw [← Category.assoc]
      rfl
    · rintro ⟨x, ⟨k, rfl⟩, rfl⟩
      refine ⟨k, ?_⟩
      rw [← Category.assoc]
      rfl
  rw [hApex, hEq, hRange, hSup]
  exact isLUB_sSup _

/-! ### Part 1: Unconditional `Fun^L(P(Δ[0]), D) ≃ D` witnesses -/

/-- `spaces.{0}` admits all `0`-small colimits. -/
theorem admitsSmallColimits_spaces :
    PresheafAmbient.AdmitsSmallColimits.{0, 1} spaces.{0} :=
  fun {_} _ d ↦ exists_colimitDiagram_spaces d

/-- **Positive witness 1a (`D = S`).** Evaluation at the representable point induces a categorical
equivalence `Fun^L(P(Δ[0]), S) ≃ S`. -/
theorem categoricalEquivalences_evalAtRepresentablePoint_spaces :
    SSet.categoricalEquivalences (evalAtRepresentablePoint.{0, 0} spaces.{0}) :=
  categoricalEquivalences_evalAtRepresentablePoint admitsSmallColimits_spaces

/-- **Positive witness 1b (`D = S`).** `Fun^L(P(Δ[0]), S)` admits all `0`-small colimits. -/
theorem admitsSmallColimits_funL_presheavesPoint_spaces :
    PresheafAmbient.AdmitsSmallColimits.{0, 1}
      (colimitPreservingFunctors.{0, 1}
        (PresheafAmbient.presheaves.{0, 0} (Δ[0] : SSet.{0})) spaces.{0} : SSet.{1}) :=
  admitsSmallColimits_colimitPreservingFunctors _ admitsSmallColimits_spaces

/-- **Positive witness 1c (unconditional presentability).** For the presentable ∞-category
`D = nerve (ULift.{1} Bool)`, `Fun^L(P(Δ[0]), D)` is unconditionally presentable. -/
theorem isPresentable_funL_presheavesPoint_bool :
    IsPresentableQuasicategory.{0, 1}
      (colimitPreservingFunctors.{0, 1}
        (PresheafAmbient.presheaves.{0, 0} (Δ[0] : SSet.{0}))
        (nerve (ULift.{1} Bool)) : SSet.{1}) :=
  isPresentableQuasicategory_colimitPreservingFunctors_presheavesPoint
    (isPresentable_nerve_finiteCompleteLattice Bool)

/-! ### Part 2: Non-trivial binary coproduct in `Fun^L(C, D)` staying colimit-preserving -/

private abbrev Bool2 : Type 1 := ULift.{1} (Fin 2 → Bool)
private abbrev Bool1 : Type 1 := ULift.{1} Bool
private abbrev C2 : SSet.{1} := nerve Bool2
private abbrev D1 : SSet.{1} := nerve Bool1

private def proj0 : C2 ⟶ D1 :=
  nerveOfMonotone (fun x : Bool2 ↦ ULift.up (x.down 0))
    (fun _ _ h ↦ h 0)

private def proj1 : C2 ⟶ D1 :=
  nerveOfMonotone (fun x : Bool2 ↦ ULift.up (x.down 1))
    (fun _ _ h ↦ h 1)

private theorem preservesSmallColimits_proj0 :
    PresheafAmbient.PreservesSmallColimits.{0, 1} proj0 := by
  refine preservesSmallColimits_nerveOfMonotone _ _ fun s ↦ ?_
  apply le_antisymm
  · by_cases h : (sSup s).down 0 = true
    · have hex : ∃ a ∈ s, a.down 0 = true := by
        by_contra hnone
        push Not at hnone
        have hle : sSup s ≤ ULift.up (fun i : Fin 2 ↦ if i = 0 then false else true) := by
          refine sSup_le fun a ha i ↦ ?_
          by_cases hi : i = 0
          · subst hi
            have hf : a.down 0 = false := Bool.eq_false_iff.2 (hnone a ha)
            simp [hf]
          · simp [hi]
        have h0 : (sSup s).down 0 ≤ false := hle 0
        rw [h] at h0
        exact Bool.noConfusion (le_antisymm h0 (Bool.false_le _))
      obtain ⟨a, ha, ha0⟩ := hex
      have hmem : ULift.up true ∈ (fun x : Bool2 ↦ ULift.up (x.down 0)) '' s :=
        ⟨a, ha, congrArg ULift.up ha0⟩
      change (sSup s).down 0 ≤ (sSup ((fun x : Bool2 ↦ ULift.up (x.down 0)) '' s)).down
      rw [h]
      exact le_sSup hmem
    · have hfalse : (sSup s).down 0 = false := Bool.eq_false_iff.2 h
      change (sSup s).down 0 ≤ _
      rw [hfalse]
      exact Bool.false_le _
  · refine sSup_le ?_
    rintro _ ⟨a, ha, rfl⟩
    exact (le_sSup ha) 0

private theorem preservesSmallColimits_proj1 :
    PresheafAmbient.PreservesSmallColimits.{0, 1} proj1 := by
  refine preservesSmallColimits_nerveOfMonotone _ _ fun s ↦ ?_
  apply le_antisymm
  · by_cases h : (sSup s).down 1 = true
    · have hex : ∃ a ∈ s, a.down 1 = true := by
        by_contra hnone
        push Not at hnone
        have hle : sSup s ≤ ULift.up (fun i : Fin 2 ↦ if i = 1 then false else true) := by
          refine sSup_le fun a ha i ↦ ?_
          by_cases hi : i = 1
          · subst hi
            have hf : a.down 1 = false := Bool.eq_false_iff.2 (hnone a ha)
            simp [hf]
          · simp [hi]
        have h1 : (sSup s).down 1 ≤ false := hle 1
        rw [h] at h1
        exact Bool.noConfusion (le_antisymm h1 (Bool.false_le _))
      obtain ⟨a, ha, ha1⟩ := hex
      have hmem : ULift.up true ∈ (fun x : Bool2 ↦ ULift.up (x.down 1)) '' s :=
        ⟨a, ha, congrArg ULift.up ha1⟩
      change (sSup s).down 1 ≤ (sSup ((fun x : Bool2 ↦ ULift.up (x.down 1)) '' s)).down
      rw [h]
      exact le_sSup hmem
    · have hfalse : (sSup s).down 1 = false := Bool.eq_false_iff.2 h
      change (sSup s).down 1 ≤ _
      rw [hfalse]
      exact Bool.false_le _
  · refine sSup_le ?_
    rintro _ ⟨a, ha, rfl⟩
    exact (le_sSup ha) 1

private abbrev PairShape : SSet.{1} := nerve (Discrete (ULift.{1} Bool))

private theorem small_pairShape : FunctorToTypes.Small.{0} PairShape := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{0} (ComposableArrows (Discrete (ULift.{1} Bool)) n)
    apply small_of_injective (f := fun (x : ComposableArrows (Discrete (ULift.{1} Bool)) n)
      (i : Fin (n + 1)) ↦ (x.obj i).as.down)
    intro x y h
    exact ComposableArrows.ext
      (fun i ↦ Discrete.ext (ULift.ext (congrFun h i)))
      (fun _ _ ↦ Subsingleton.elim _ _)

private def binaryDiagramUncurry : C2 ⊗ PairShape ⟶ D1 where
  app d := TypeCat.ofHom fun p ↦
    if (p.2.obj 0).as.down then proj1.app d p.1 else proj0.app d p.1
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro p
    have hEq : (PairShape.map f p.2).obj 0 = p.2.obj 0 := by
      have hHom : p.2.obj 0 ⟶ p.2.obj (f.unop.toOrderHom 0) :=
        p.2.map (homOfLE (Fin.zero_le _))
      exact (Discrete.ext (Discrete.eq_of_hom hHom)).symm
    change (if ((PairShape.map f p.2).obj 0).as.down then
        proj1.app e (C2.map f p.1)
      else proj0.app e (C2.map f p.1)) =
      D1.map f (if (p.2.obj 0).as.down then proj1.app d p.1 else proj0.app d p.1)
    rw [hEq]
    cases (p.2.obj 0).as.down
    · exact (ConcreteCategory.congr_hom (proj0.naturality f) p.1).symm
    · exact (ConcreteCategory.congr_hom (proj1.naturality f) p.1).symm

private def binaryDiagram : PairShape ⟶ (ihom C2).obj D1 :=
  curry binaryDiagramUncurry

private theorem binaryDiagram_eval_vertex (b : Bool) :
    (functionSpaceVertexEquiv C2 D1).symm
        (binaryDiagram.app (op ⦋0⦌) (nerveEquiv.symm (Discrete.mk (ULift.up b)))) =
      if b then proj1 else proj0 := by
  let v : PairShape _⦋0⦌ := nerveEquiv.symm (Discrete.mk (ULift.up b))
  have h1 : (functionSpaceVertexEquiv C2 D1).symm (binaryDiagram.app (op ⦋0⦌) v) =
      CartesianMonoidalCategory.lift (𝟙 C2) (SSet.const v) ≫ binaryDiagramUncurry := by
    have hv : SSet.yonedaEquiv.symm (binaryDiagram.app (op ⦋0⦌) v) = SSet.const v ≫ binaryDiagram := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    have hSymm : ∀ (k : C2 ⟶ D1),
        uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv C2 D1 k)) =
          CartesianMonoidalCategory.fst C2 (Δ[0] : SSet.{1}) ≫ k := by
      intro k
      let e0 := CartesianMonoidalCategory.isTerminalTensorUnit.{1}.uniqueUpToIso
        stdSimplex.isTerminalObj₀.{1}
      have hdef : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv C2 D1 k) = e0.inv ≫ curry' k := by
        change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (e0.inv ≫ curry' k ≫ 𝟙 _)) = _
        rw [Equiv.symm_apply_apply, Category.comp_id]
      rw [hdef, uncurry_natural_left, curry', uncurry_curry]
      change C2 ◁ e0.inv ≫ CartesianMonoidalCategory.fst C2 (𝟙_ SSet.{1}) ≫ k = _
      rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    have hU := hSymm ((functionSpaceVertexEquiv C2 D1).symm (binaryDiagram.app (op ⦋0⦌) v))
    rw [Equiv.apply_symm_apply, hv, binaryDiagram, uncurry_natural_left, uncurry_curry] at hU
    have hPost := congrArg (CartesianMonoidalCategory.lift (𝟙 C2) (stdSimplex.isTerminalObj₀.from C2) ≫ ·) hU
    have hL : CartesianMonoidalCategory.lift (𝟙 C2) (stdSimplex.isTerminalObj₀.from C2) ≫
        CartesianMonoidalCategory.fst C2 (Δ[0] : SSet.{1}) ≫
          (functionSpaceVertexEquiv C2 D1).symm (binaryDiagram.app (op ⦋0⦌) v) =
        (functionSpaceVertexEquiv C2 D1).symm (binaryDiagram.app (op ⦋0⦌) v) := by
      rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
    have hR : CartesianMonoidalCategory.lift (𝟙 C2) (stdSimplex.isTerminalObj₀.from C2) ≫
        (C2 ◁ SSet.const v) ≫ binaryDiagramUncurry =
        CartesianMonoidalCategory.lift (𝟙 C2) (SSet.const v) ≫ binaryDiagramUncurry := by
      rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, SSet.comp_const]
    exact hL.symm.trans (hPost.trans hR)
  rw [h1]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  have hApp : (CartesianMonoidalCategory.lift (𝟙 C2) (SSet.const v) ≫ binaryDiagramUncurry).app d x =
      if (((SSet.const v).app d x).obj 0).as.down then proj1.app d x else proj0.app d x := rfl
  rw [hApp]
  have hv0 : (((SSet.const v).app d x).obj 0).as.down = b := rfl
  rw [hv0]
  cases b <;> rfl

/-- **Positive witness 2a.** `Fun^L(C2, D1)` is unconditionally locally `0`-small and admits all
`0`-small colimits. -/
theorem isLocallySmall_and_admitsSmallColimits_funL_bool2_bool :
    IsLocallySmallQuasicategory.{0, 1} (colimitPreservingFunctors.{0, 1} C2 D1 : SSet.{1}) ∧
      PresheafAmbient.AdmitsSmallColimits.{0, 1} (colimitPreservingFunctors.{0, 1} C2 D1 : SSet.{1}) :=
  ⟨isLocallySmallQuasicategory_colimitPreservingFunctors
      (isPresentable_nerve_finiteCompleteLattice (Fin 2 → Bool)).1
      (isPresentable_nerve_finiteCompleteLattice Bool).1.1,
    admitsSmallColimits_colimitPreservingFunctors C2
      (admitsSmallColimits_nerve_completeLattice Bool1)⟩

/-- **Positive witness 2b (concrete non-trivial colimit in `Fun^L(C2, D1)`).**
The binary coproduct of `proj0, proj1 ∈ Fun^L(C2, D1)` exists in `Fun(C2, D1)`, its apex
`F = proj0 ⊔ proj1` lies in `Fun^L(C2, D1)` (via `preservesSmallColimits_colimitConeApex`),
computes `(x 0 || x 1)` on every vertex `x : Bool2`, and is genuinely distinct from both
summands `proj0` and `proj1`. -/
theorem exists_binaryCoproduct_in_funL_distinct :
    ∃ (q : simplicialRightCone PairShape ⟶ (ihom C2).obj D1),
      simplicialRightConeDiagram.app PairShape ≫ q = binaryDiagram ∧
      IsColimitDiagram q ∧
      colimitConeApex q ∈ (colimitPreservingFunctors.{0, 1} C2 D1).obj (op ⦋0⦌) ∧
      (∀ x : Bool2,
        nerveEquiv (((functionSpaceVertexEquiv C2 D1).symm (colimitConeApex q)).app (op ⦋0⦌)
          (nerveEquiv.symm x)) = ULift.up (x.down 0 || x.down 1)) ∧
      colimitConeApex q ≠ functionSpaceVertexEquiv C2 D1 proj0 ∧
      colimitConeApex q ≠ functionSpaceVertexEquiv C2 D1 proj1 := by
  let : FunctorToTypes.Small.{0} PairShape := small_pairShape
  have hD1 : PresheafAmbient.AdmitsSmallColimits.{0, 1} D1 :=
    admitsSmallColimits_nerve_completeLattice Bool1
  obtain ⟨q, hbase, hcolim⟩ := admitsSmallColimits_functorCategory C2 hD1 binaryDiagram
  have hBaseMem : ∀ k : PairShape _⦋0⦌, PresheafAmbient.PreservesSmallColimits.{0, 1}
      ((functionSpaceVertexEquiv C2 D1).symm
        ((simplicialRightConeDiagram.app PairShape ≫ q).app (op ⦋0⦌) k)) := by
    intro k
    rw [hbase]
    have hk : k = nerveEquiv.symm (Discrete.mk (ULift.up (nerveEquiv k).as.down)) := by
      apply nerveEquiv.injective
      rw [Equiv.apply_symm_apply]
    have hEval := binaryDiagram_eval_vertex (nerveEquiv k).as.down
    rw [← hk] at hEval
    intro L _ c hc
    have hComp : c ≫ (functionSpaceVertexEquiv C2 D1).symm (binaryDiagram.app (op ⦋0⦌) k) =
        c ≫ (if (nerveEquiv k).as.down then proj1 else proj0) := congrArg (c ≫ ·) hEval
    exact (congrArg (fun d : simplicialRightCone L ⟶ D1 ↦ IsColimitDiagram d) hComp).mpr (by
      cases (nerveEquiv k).as.down
      · exact preservesSmallColimits_proj0 c hc
      · exact preservesSmallColimits_proj1 c hc)
  have hApexPres : PresheafAmbient.PreservesSmallColimits.{0, 1}
      ((functionSpaceVertexEquiv C2 D1).symm (colimitConeApex q)) :=
    preservesSmallColimits_colimitConeApex hD1 q hcolim hBaseMem
  have hApexMem : colimitConeApex q ∈ (colimitPreservingFunctors.{0, 1} C2 D1).obj (op ⦋0⦌) :=
    (mem_colimitPreservingFunctors_zero _).2 hApexPres
  have hVal : ∀ x : Bool2,
      nerveEquiv (((functionSpaceVertexEquiv C2 D1).symm (colimitConeApex q)).app (op ⦋0⦌)
        (nerveEquiv.symm x)) = ULift.up (x.down 0 || x.down 1) := by
    intro x
    have hEvalColim : IsColimitDiagram (q ≫ evalAtVertex (nerveEquiv.symm x) D1) :=
      (isColimitDiagram_functorCategory_iff hD1 q).1 hcolim (nerveEquiv.symm x)
    rw [isColimitDiagram_nerve_iff] at hEvalColim
    change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app PairShape ≫
        q ≫ evalAtVertex (nerveEquiv.symm x) D1)))
      (posetNerveEval (simplicialRightConePoint.app PairShape ≫
        q ≫ evalAtVertex (nerveEquiv.symm x) D1) (stdSimplex.obj₀Equiv.symm 0)) at hEvalColim
    have hEvalK (k : PairShape _⦋0⦌) :
        posetNerveEval (simplicialRightConeDiagram.app PairShape ≫
            q ≫ evalAtVertex (nerveEquiv.symm x) D1) k =
          if (k.obj 0).as.down then ULift.up (x.down 1) else ULift.up (x.down 0) := by
      rw [← Category.assoc, hbase]
      have hk' : (binaryDiagram ≫ evalAtVertex (nerveEquiv.symm x) D1).app (op ⦋0⦌) k =
          binaryDiagramUncurry.app (op ⦋0⦌) (nerveEquiv.symm x, k) := by
        rw [comp_evalAtVertex, binaryDiagram, uncurry_curry]
        rfl
      change nerveEquiv ((binaryDiagram ≫ evalAtVertex (nerveEquiv.symm x) D1).app (op ⦋0⦌) k) = _
      rw [hk']
      change nerveEquiv (if (k.obj 0).as.down then proj1.app (op ⦋0⦌) (nerveEquiv.symm x)
        else proj0.app (op ⦋0⦌) (nerveEquiv.symm x)) = _
      cases (k.obj 0).as.down
      · exact nerveEquiv_nerveOfMonotone _ _ x
      · exact nerveEquiv_nerveOfMonotone _ _ x
    have hLUB : IsLUB
        (Set.range (posetNerveEval (simplicialRightConeDiagram.app PairShape ≫
          q ≫ evalAtVertex (nerveEquiv.symm x) D1)))
        (ULift.up (x.down 0 || x.down 1)) := by
      constructor
      · rintro _ ⟨k, rfl⟩
        rw [hEvalK k]
        cases (k.obj 0).as.down
        · change x.down 0 ≤ (x.down 0 || x.down 1)
          cases x.down 0 <;> cases x.down 1 <;> decide
        · change x.down 1 ≤ (x.down 0 || x.down 1)
          cases x.down 0 <;> cases x.down 1 <;> decide
      · intro u hu
        have h0 : ULift.up (x.down 0) ≤ u := by
          have hmem := hu ⟨nerveEquiv.symm (Discrete.mk (ULift.up false)), rfl⟩
          rw [hEvalK] at hmem
          exact hmem
        have h1 : ULift.up (x.down 1) ≤ u := by
          have hmem := hu ⟨nerveEquiv.symm (Discrete.mk (ULift.up true)), rfl⟩
          rw [hEvalK] at hmem
          exact hmem
        change (x.down 0 || x.down 1) ≤ u.down
        have h0' : x.down 0 ≤ u.down := h0
        have h1' : x.down 1 ≤ u.down := h1
        cases hx0 : x.down 0 <;> cases hx1 : x.down 1 <;> cases hu' : u.down <;> simp_all
    have hUniq := hEvalColim.unique hLUB
    have hApexEval : posetNerveEval
        (simplicialRightConePoint.app PairShape ≫ q ≫ evalAtVertex (nerveEquiv.symm x) D1)
        (stdSimplex.obj₀Equiv.symm 0) =
        nerveEquiv (((functionSpaceVertexEquiv C2 D1).symm (colimitConeApex q)).app (op ⦋0⦌)
          (nerveEquiv.symm x)) := by
      have hPt : simplicialRightConePoint.app PairShape ≫ q ≫ evalAtVertex (nerveEquiv.symm x) D1 =
          SSet.const (colimitConeApex q) ≫ evalAtVertex (nerveEquiv.symm x) D1 := by
        rw [← Category.assoc]
        congr 1
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        rfl
      rw [hPt]
      have hEv : ((SSet.const (X := (Δ[0] : SSet.{1})) (colimitConeApex q)) ≫
            evalAtVertex (nerveEquiv.symm x) D1).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
          ((functionSpaceVertexEquiv C2 D1).symm (colimitConeApex q)).app (op ⦋0⦌)
            (nerveEquiv.symm x) := by
        rw [comp_evalAtVertex]
        have hSymm : uncurry (SSet.const (colimitConeApex q)) =
            CartesianMonoidalCategory.fst C2 (Δ[0] : SSet.{1}) ≫
              (functionSpaceVertexEquiv C2 D1).symm (colimitConeApex q) := by
          let e0 := CartesianMonoidalCategory.isTerminalTensorUnit.{1}.uniqueUpToIso
            stdSimplex.isTerminalObj₀.{1}
          have hconst : (SSet.const (colimitConeApex q) : (Δ[0] : SSet.{1}) ⟶ (ihom C2).obj D1) =
              SSet.yonedaEquiv.symm (colimitConeApex q) := (SSet.yonedaEquiv_symm_zero _).symm
          have hdef : SSet.yonedaEquiv.symm (colimitConeApex q) =
              e0.inv ≫ curry' ((functionSpaceVertexEquiv C2 D1).symm (colimitConeApex q)) := by
            have h := (functionSpaceVertexEquiv C2 D1).apply_symm_apply (colimitConeApex q)
            conv_lhs => rw [← h]
            change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (e0.inv ≫ curry' _ ≫ 𝟙 _)) = _
            rw [Equiv.symm_apply_apply, Category.comp_id]
          rw [hconst, hdef, uncurry_natural_left, curry', uncurry_curry]
          change C2 ◁ e0.inv ≫ CartesianMonoidalCategory.fst C2 (𝟙_ SSet.{1}) ≫ _ = _
          rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]
        rw [hSymm, ← Category.assoc, CartesianMonoidalCategory.lift_fst]
        rfl
      exact congrArg nerveEquiv hEv
    rwa [hApexEval] at hUniq
  refine ⟨q, hbase, hcolim, hApexMem, hVal, ?_, ?_⟩
  · intro hEq
    have h := hVal (ULift.up fun i : Fin 2 ↦ if i = 0 then false else true)
    rw [hEq, Equiv.symm_apply_apply] at h
    have hProj : nerveEquiv (proj0.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up fun i : Fin 2 ↦ if i = 0 then false else true))) =
        ULift.up false := nerveEquiv_nerveOfMonotone _ _ _
    rw [hProj] at h
    exact Bool.noConfusion (congrArg ULift.down h)
  · intro hEq
    have h := hVal (ULift.up fun i : Fin 2 ↦ if i = 0 then true else false)
    rw [hEq, Equiv.symm_apply_apply] at h
    have hProj : nerveEquiv (proj1.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up fun i : Fin 2 ↦ if i = 0 then true else false))) =
        ULift.up false := nerveEquiv_nerveOfMonotone _ _ _
    rw [hProj] at h
    exact Bool.noConfusion (congrArg ULift.down h)

/-! ### Part 3: Negative / boundary witnesses outside `Fun^L` -/

private def constTrue : D1 ⟶ D1 :=
  nerveOfMonotone (fun _ : Bool1 ↦ ULift.up true) (fun _ _ _ ↦ le_refl _)

private abbrev EmptyShape : SSet.{1} := nerve (Discrete PEmpty.{2})

private theorem isEmpty_emptyShape (d : SimplexCategoryᵒᵖ) : IsEmpty (EmptyShape.obj d) :=
  ⟨fun x ↦ PEmpty.elim (x.obj 0).as⟩

private theorem small_emptyShape : FunctorToTypes.Small.{0} EmptyShape :=
  fun d ↦
    let : IsEmpty (EmptyShape.obj d) := isEmpty_emptyShape d
    inferInstance

/-- **Negative witness 1 (empty colimit failure).** The constant functor `constTrue : D1 ⟶ D1`
fails to preserve the empty colimit (`EmptyShape`), hence does NOT lie in `Fun^L(D1, D1)`. -/
theorem not_mem_funL_constTrue :
    functionSpaceVertexEquiv D1 D1 constTrue ∉
      (colimitPreservingFunctors.{0, 1} D1 D1).obj (op ⦋0⦌) := by
  rw [mem_colimitPreservingFunctors_zero, Equiv.symm_apply_apply]
  intro hPres
  let : FunctorToTypes.Small.{0} EmptyShape := small_emptyShape
  let p : EmptyShape ⟶ D1 :=
    { app := fun d ↦ TypeCat.ofHom fun x ↦ False.elim ((isEmpty_emptyShape d).false x)
      naturality := fun _ _ _ ↦ by
        ext x; exact False.elim ((isEmpty_emptyShape _).false x) }
  let ptFalse : (Δ[0] : SSet.{1}) ⟶ D1 := SSet.const (nerveEquiv.symm (ULift.up false))
  let c : simplicialRightCone EmptyShape ⟶ D1 :=
    (nervePosetJoinHomEquiv EmptyShape (Δ[0] : SSet.{1}) Bool1).symm
      ⟨(p, ptFalse), fun y _ ↦ False.elim ((isEmpty_emptyShape (op ⦋0⦌)).false y)⟩
  have hBase : simplicialRightConeDiagram.app EmptyShape ≫ c = p := nervePosetJoinHomEquiv_symm_inl _
  have hPoint : simplicialRightConePoint.app EmptyShape ≫ c = ptFalse := nervePosetJoinHomEquiv_symm_inr _
  have hcColim : IsColimitDiagram c := by
    rw [isColimitDiagram_nerve_iff]
    change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app EmptyShape ≫ c)))
      (posetNerveEval (simplicialRightConePoint.app EmptyShape ≫ c) (stdSimplex.obj₀Equiv.symm 0))
    rw [hBase, hPoint]
    refine ⟨fun x hx ↦ ?_, fun b _ ↦ Bool.false_le _⟩
    rcases hx with ⟨y, _⟩
    exact False.elim ((isEmpty_emptyShape (op ⦋0⦌)).false y)
  have hPostColim : IsColimitDiagram (c ≫ constTrue) := hPres c hcColim
  rw [isColimitDiagram_nerve_iff] at hPostColim
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app EmptyShape ≫ c ≫ constTrue)))
    (posetNerveEval (simplicialRightConePoint.app EmptyShape ≫ c ≫ constTrue)
      (stdSimplex.obj₀Equiv.symm 0)) at hPostColim
  have hApexTrue : posetNerveEval (simplicialRightConePoint.app EmptyShape ≫ c ≫ constTrue)
      (stdSimplex.obj₀Equiv.symm 0) = ULift.up true := by
    rw [← Category.assoc, hPoint]
    exact Equiv.apply_symm_apply _ _
  rw [hApexTrue] at hPostColim
  have hLe : ULift.up true ≤ (ULift.up false : Bool1) :=
    hPostColim.2 fun x hx ↦ by
      rcases hx with ⟨y, _⟩
      exact False.elim ((isEmpty_emptyShape (op ⦋0⦌)).false y)
  exact Bool.noConfusion (le_antisymm hLe (Bool.false_le _))

private def meetProj : C2 ⟶ D1 :=
  nerveOfMonotone (fun x : Bool2 ↦ ULift.up (x.down 0 && x.down 1))
    (fun a b h ↦ by
      have h0 := h 0
      have h1 := h 1
      change (a.down 0 && a.down 1) ≤ (b.down 0 && b.down 1)
      cases ha0 : a.down 0 <;> cases ha1 : a.down 1 <;>
        cases hb0 : b.down 0 <;> cases hb1 : b.down 1 <;> simp_all)

/-- **Negative witness 2 (binary coproduct failure despite preserving `⊥` and `⊤`).**
`meetProj : C2 ⟶ D1` (`x ↦ x 0 && x 1`) is monotone and preserves `⊥` and `⊤`, yet fails to
preserve the binary coproduct `(true, false) ∨ (false, true) = (true, true)`, so it lies outside
`Fun^L(C2, D1)`. -/
theorem not_mem_funL_meetProj :
    functionSpaceVertexEquiv C2 D1 meetProj ∉
      (colimitPreservingFunctors.{0, 1} C2 D1).obj (op ⦋0⦌) := by
  rw [mem_colimitPreservingFunctors_zero, Equiv.symm_apply_apply]
  intro hPres
  let : FunctorToTypes.Small.{0} PairShape := small_pairShape
  let aVec : Bool2 := ULift.up (fun i : Fin 2 ↦ if i = 0 then true else false)
  let bVec : Bool2 := ULift.up (fun i : Fin 2 ↦ if i = 0 then false else true)
  let topVec : Bool2 := ULift.up (fun _ : Fin 2 ↦ true)
  let pFun : Discrete (ULift.{1} Bool) ⥤ Bool2 :=
    Discrete.functor fun b ↦ if b.down then bVec else aVec
  let p : PairShape ⟶ C2 := nerveMap pFun
  let ptTop : (Δ[0] : SSet.{1}) ⟶ C2 := SSet.const (nerveEquiv.symm topVec)
  let c : simplicialRightCone PairShape ⟶ C2 :=
    (nervePosetJoinHomEquiv PairShape (Δ[0] : SSet.{1}) Bool2).symm
      ⟨(p, ptTop), fun y _ i ↦ by
        change (posetNerveEval p y).down i ≤ true
        exact Bool.le_true _⟩
  have hBase : simplicialRightConeDiagram.app PairShape ≫ c = p := nervePosetJoinHomEquiv_symm_inl _
  have hPoint : simplicialRightConePoint.app PairShape ≫ c = ptTop := nervePosetJoinHomEquiv_symm_inr _
  have hcColim : IsColimitDiagram c := by
    rw [isColimitDiagram_nerve_iff]
    change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app PairShape ≫ c)))
      (posetNerveEval (simplicialRightConePoint.app PairShape ≫ c) (stdSimplex.obj₀Equiv.symm 0))
    rw [hBase, hPoint]
    refine ⟨fun x hx ↦ ?_, fun u hu i ↦ ?_⟩
    · rcases hx with ⟨y, rfl⟩
      intro i
      change (posetNerveEval p y).down i ≤ true
      exact Bool.le_true _
    · have ha : aVec ≤ u := hu ⟨nerveEquiv.symm (Discrete.mk (ULift.up false)), rfl⟩
      have hb : bVec ≤ u := hu ⟨nerveEquiv.symm (Discrete.mk (ULift.up true)), rfl⟩
      fin_cases i
      · exact ha 0
      · exact hb 1
  have hPostColim : IsColimitDiagram (c ≫ meetProj) := hPres c hcColim
  rw [isColimitDiagram_nerve_iff] at hPostColim
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app PairShape ≫ c ≫ meetProj)))
    (posetNerveEval (simplicialRightConePoint.app PairShape ≫ c ≫ meetProj)
      (stdSimplex.obj₀Equiv.symm 0)) at hPostColim
  have hApexTrue : posetNerveEval (simplicialRightConePoint.app PairShape ≫ c ≫ meetProj)
      (stdSimplex.obj₀Equiv.symm 0) = ULift.up true := by
    rw [← Category.assoc, hPoint]
    exact nerveEquiv_nerveOfMonotone _ _ topVec
  rw [hApexTrue] at hPostColim
  have hLe : ULift.up true ≤ (ULift.up false : Bool1) :=
    hPostColim.2 fun x hx ↦ by
      rcases hx with ⟨y, rfl⟩
      rw [← Category.assoc, hBase]
      change ((posetNerveEval p y).down 0 && (posetNerveEval p y).down 1) ≤ false
      have hp : posetNerveEval p y = if (nerveEquiv y).as.down then bVec else aVec := rfl
      rw [hp]
      cases (nerveEquiv y).as.down <;> decide
  exact Bool.noConfusion (le_antisymm hLe (Bool.false_le _))

end

end HigherToposTheory.Examples.ColimitPreservingFunctorPresentability

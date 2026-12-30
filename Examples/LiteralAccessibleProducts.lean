module

import HigherToposTheory.Chapter5.LiteralAccessibleProducts
import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Examples and negative controls for literal `Ind_κ` products and accessible subcategories (HTT 5.4.7.2 & 5.4.7.8)

Positive witnesses, satisfiability witnesses, and negative controls exercising
`HigherToposTheory/Chapter5/LiteralAccessibleProducts.lean`:

1. **Empty product (`PEmpty`)**: `∏_{a : PEmpty} spaces.{0}` is literally `IsIndAccessible.{0}`,
   and every functor from `spaces.{0}` into it is literally
   `AccessibleFunctorsDefinition.IsAccessibleFunctor.{0}` (`isIndAccessible_pi_and_functor_iff`).
2. **Fixed-`κ` binary product**: `∏_{b : Bool} spaces.{0}` is literally
   `IsIndKappaAccessible.{0} _ Cardinal.aleph0.{0}` (`isIndKappaAccessible_pi`).
3. **Countably infinite product of growing finite chains & non-constant accessible functor**:
   `∏_{n : ℕ} nerve (ULift (Fin (n + 1)))` is literally `IsIndAccessible.{0}`
   (`isIndAccessible_pi`), each projection `Pi.π _ n` is literally accessible
   (`isIndAccessibleFunctor_piProjection`), and the non-constant functor
   `boolToChains : nerve (ULift Bool) ⟶ ∏_{n : ℕ} nerve (ULift (Fin (n + 1)))` sending
   `false ↦ (0, 0, …)` and `true ↦ (0, 1, 2, …)` has distinct vertex images and is literally
   `AccessibleFunctorsDefinition.IsAccessibleFunctor.{0}` (`isIndAccessibleFunctor_pi_iff`).
4. **Satisfiability witness for HTT Definition 5.4.7.8 (proper non-empty accessible subcategory)**:
   inside `C = nerve (ULift (Fin 3))`, the proper full subcategory `initialPair` spanned by
   `{0, 1}` (with `0, 1 ∈ initialPair` and `2 ∉ initialPair`) satisfies both
   `IsIndAccessibleSubcategory.{0} C initialPair` and
   `IsAccessibleFullSubcategory.{0, 1} C initialPair`
   (via `isIndAccessibleSubcategory_iff_isAccessibleFullSubcategory`), together with the
   `top` and `bot` accessible subcategories of `spaces.{0}`.
5. **Negative control 1 (Lemma 5.4.7.2, first clause — non-accessible factor)**:
   the binary product `∏_{b : Bool} binaryWithNoColimit b` of `nerve (ULift PUnit)` and
   `nerve AccessibleFunctorsDefinition.NoColimitPoset.{0}` is NOT `IsIndAccessible.{0}`.
6. **Negative control 2 (Lemma 5.4.7.2, second clause — non-accessible domain on empty product)**:
   for `F : nerve NoColimitPoset.{0} ⟶ ∏_{a : PEmpty} spaces.{0}`, all (vacuously many)
   projection composites are accessible, yet `¬ AccessibleFunctorsDefinition.IsAccessibleFunctor.{0} F`.
7. **Negative control 3 (Definition 5.4.7.8 — non-accessible subcategory)**:
   `¬ IsIndAccessibleSubcategory.{0} (nerve NoColimitPoset.{0}) ⊤`.
8. **Negative control 4 (Definition 5.4.7.8 — accessible subcategory whose inclusion is not
   `ℵ₀`-continuous)**: inside `C = nerve (ULift (WithTop (WithTop ℕ)))`, the full subcategory
   `skipMiddleTop` omitting the intermediate limit `↑(⊤ : WithTop ℕ)` satisfies the full
   Definition 5.4.7.8 predicate `IsIndAccessibleSubcategory.{0} C skipMiddleTop` (its inclusion is
   `Order.succ ℵ₀`-continuous via `isColimitDiagram_comp_of_smallPoset`), yet its inclusion
   `(fullSubcategory C skipMiddleTop).ι` fails `IsSmallKappaContinuous _ Cardinal.aleph0.{0}`
   because it fails to preserve the colimit of the `ℵ₀`-filtered chain `ℕ`.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open scoped Cardinal Simplicial

namespace HigherToposTheory.Examples.LiteralAccessibleProducts

noncomputable section

/-! ### Helper: Literal accessibility of nerves of small posets -/

private theorem isIndAccessible_nerve_poset (P : Type 0) [PartialOrder P] :
    IsIndAccessible.{0} (nerve (ULift.{1, 0} P)) := by
  have : ((SSet.uliftFunctor.{1, 0}).obj (nerve P)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  exact isIndAccessible_iff.2 (((IsAccessibleQuasicategory.ulift_iff.{0, 0} (nerve P)).2
    (isAccessibleQuasicategory_nerve_poset P)).of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (EndpointChain.posetNerveULiftIso P).hom))

private theorem isSmallKappaContinuous_nerveMap_fin {k : ℕ} {P : Type 0} [PartialOrder P]
    {f : ULift.{1, 0} (Fin k) → ULift.{1, 0} P} (hf : Monotone f) :
    IsSmallKappaContinuous.{1, 0, 0} (nerveMap hf.functor) Cardinal.aleph0.{0} := by
  have hCard : HasCardinalLT (ULift.{1, 0} (Fin k)) Cardinal.aleph0.{0} :=
    hasCardinalLT_of_finite _ _ le_rfl
  have hAcc := isKappaAccessibleQuasicategory_of_smallPoset (P := Fin k)
    Cardinal.isRegular_aleph0 (hasCardinalLT_of_finite _ _ le_rfl)
    (SSet.categoricalEquivalences.id_mem _)
  exact ⟨hAcc.1, inferInstance, fun hK c hc ↦
    isColimitDiagram_comp_of_smallPoset hK hCard (SSet.categoricalEquivalences.id_mem _) c hc _⟩

private theorem isSmallKappaContinuous_nerveMap_bool {P : Type 0} [PartialOrder P]
    {f : ULift.{1, 0} Bool → ULift.{1, 0} P} (hf : Monotone f) :
    IsSmallKappaContinuous.{1, 0, 0} (nerveMap hf.functor) Cardinal.aleph0.{0} := by
  have hCard : HasCardinalLT (ULift.{1, 0} Bool) Cardinal.aleph0.{0} :=
    hasCardinalLT_of_finite _ _ le_rfl
  have hAcc := isKappaAccessibleQuasicategory_of_smallPoset (P := Bool)
    Cardinal.isRegular_aleph0 (hasCardinalLT_of_finite _ _ le_rfl)
    (SSet.categoricalEquivalences.id_mem _)
  exact ⟨hAcc.1, inferInstance, fun hK c hc ↦
    isColimitDiagram_comp_of_smallPoset hK hCard (SSet.categoricalEquivalences.id_mem _) c hc _⟩

/-! ### Positive Example 1: Empty product of spaces -/

/-- The empty product of spaces is literally accessible, and every functor from `spaces.{0}` into
it is literally accessible (HTT Lemma 5.4.7.2). -/
example (F : spaces.{0} ⟶ ∏ᶜ (fun _ : PEmpty.{1} ↦ spaces.{0})) :
    IsIndAccessible.{0} (∏ᶜ (fun _ : PEmpty.{1} ↦ spaces.{0})) ∧
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{0} F := by
  have h := isIndAccessible_pi_and_functor_iff (fun _ : PEmpty.{1} ↦ spaces.{0})
    (fun a ↦ PEmpty.elim a)
  exact ⟨h.1, (h.2 isIndAccessible_spaces F).2 fun a ↦ PEmpty.elim a⟩

/-! ### Positive Example 2: Fixed-`κ` binary product of spaces -/

/-- The binary product of `spaces.{0}` with itself is literally `ℵ₀`-accessible
(`IsIndKappaAccessible`). -/
example : IsIndKappaAccessible.{0} (∏ᶜ (fun _ : Bool ↦ spaces.{0})) Cardinal.aleph0.{0} :=
  isIndKappaAccessible_pi (fun _ : Bool ↦ spaces.{0}) Cardinal.isRegular_aleph0
    (hasCardinalLT_of_finite _ _ le_rfl) (fun _ ↦ isIndKappaAccessible_spaces Cardinal.isRegular_aleph0)

/-! ### Positive Example 3: Countable product of growing chains and non-constant functor -/

private abbrev growingChains : ℕ → SSet.{1} :=
  fun n ↦ nerve (ULift.{1, 0} (Fin (n + 1)))

private def endpointFun (n : ℕ) : ULift.{1, 0} Bool → ULift.{1, 0} (Fin (n + 1)) :=
  fun b ↦ ULift.up (if b.down then Fin.last n else 0)

private theorem endpointFun_monotone (n : ℕ) : Monotone (endpointFun n) := by
  intro a b h
  change (if a.down then Fin.last n else 0) ≤ (if b.down then Fin.last n else 0)
  have h' : a.down ≤ b.down := h
  cases ha : a.down <;> cases hb : b.down
  · simp
  · simp
  · rw [ha, hb] at h'; exact absurd h' (by decide)
  · simp

private def boolToChains : nerve (ULift.{1, 0} Bool) ⟶ ∏ᶜ growingChains :=
  Pi.lift fun n ↦ nerveMap (endpointFun_monotone n).functor

/-- Countably infinite product `∏_{n : ℕ} nerve (ULift (Fin (n + 1)))`: literally accessible,
all projections are literally accessible, and the non-constant functor `boolToChains` has
distinct vertex images and is literally accessible (HTT Lemma 5.4.7.2). -/
example :
    IsIndAccessible.{0} (∏ᶜ growingChains) ∧
    (∀ n, AccessibleFunctorsDefinition.IsAccessibleFunctor.{0} (Pi.π growingChains n)) ∧
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{0} boolToChains ∧
    boolToChains.app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up false)) ≠
      boolToChains.app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up true)) := by
  have hAcc : ∀ n, IsIndAccessible.{0} (growingChains n) :=
    fun n ↦ isIndAccessible_nerve_poset (Fin (n + 1))
  have hBool : IsIndAccessible.{0} (nerve (ULift.{1, 0} Bool)) :=
    isIndAccessible_nerve_poset Bool
  refine ⟨isIndAccessible_pi growingChains hAcc,
    fun n ↦ isIndAccessibleFunctor_piProjection growingChains hAcc n, ?_, ?_⟩
  · refine (isIndAccessibleFunctor_pi_iff growingChains hBool boolToChains).2 fun n ↦ ?_
    have hEq : boolToChains ≫ Pi.π growingChains n = nerveMap (endpointFun_monotone n).functor :=
      Pi.lift_comp_π _ n
    rw [hEq]
    exact ⟨AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2 hBool,
      Cardinal.aleph0.{0}, isSmallKappaContinuous_nerveMap_bool (endpointFun_monotone n)⟩
  · intro hEq
    have h1 := congrArg (fun v ↦ (Pi.π growingChains 1).app (op ⦋0⦌) v) hEq
    have hEval (b : Bool) :
        (Pi.π growingChains 1).app (op ⦋0⦌)
          (boolToChains.app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up b))) =
        ComposableArrows.mk₀ (endpointFun 1 (ULift.up b)) := by
      change (boolToChains ≫ Pi.π growingChains 1).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (ULift.up b)) = _
      rw [show boolToChains ≫ Pi.π growingChains 1 =
        nerveMap (endpointFun_monotone 1).functor from Pi.lift_comp_π _ 1]
      rfl
    rw [hEval false, hEval true] at h1
    have h2 : (0 : Fin 2) = Fin.last 1 :=
      congrArg (fun x : ComposableArrows (ULift.{1, 0} (Fin 2)) 0 ↦ (x.obj 0).down) h1
    exact absurd h2 (by decide)

/-! ### Positive / Satisfiability Example 4: Proper non-discrete accessible subcategory (HTT 5.4.7.8) -/

private abbrev labelFin3 : (nerve (ULift.{1, 0} (Fin 3))).HomotopyCategory ⥤ ULift.{1, 0} (Fin 3) :=
  Truncated.HomotopyCategory.descOfTruncation
    (𝟙 ((truncation 2).obj (nerve (ULift.{1, 0} (Fin 3)))))

private def initialPair : ObjectProperty (nerve (ULift.{1, 0} (Fin 3))).HomotopyCategory :=
  fun x ↦ (labelFin3.obj x).down.1 < 2

private def fin2ToFin3 : ULift.{1, 0} (Fin 2) → ULift.{1, 0} (Fin 3) :=
  fun i ↦ ULift.up ⟨i.down.1, Nat.lt_trans i.down.2 (by decide)⟩

private theorem fin2ToFin3_monotone : Monotone fin2ToFin3 := fun _ _ h ↦ h

private theorem fin2ToFin3_range :
    SSet.Subcomplex.range (nerveMap fin2ToFin3_monotone.functor) ≤
      fullSubcategory (nerve (ULift.{1, 0} (Fin 3))) initialPair := by
  apply range_le_fullSubcategory_of_vertices
  intro x
  exact (x.obj 0).down.2

private def fin2IsoInitialPair :
    nerve (ULift.{1, 0} (Fin 2)) ≅
      (fullSubcategory (nerve (ULift.{1, 0} (Fin 3))) initialPair : SSet.{1}) where
  hom := Subcomplex.lift (nerveMap fin2ToFin3_monotone.functor) fin2ToFin3_range
  inv :=
    { app := fun ⟨d⟩ ↦ d.rec fun n ↦ TypeCat.ofHom fun x ↦
        ComposableArrows.mkOfObjOfMapSucc
          (fun i ↦ ULift.up ⟨((x.1.obj i).down).1, x.2 (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)⟩)
          (fun i ↦ homOfLE (leOfHom (x.1.map' i.1 (i.1 + 1) (Nat.le_succ _) i.isLt)))
      naturality := by
        rintro ⟨d₁⟩ ⟨d₂⟩ f
        induction d₁ using SimplexCategory.rec with | _ n₁ =>
        induction d₂ using SimplexCategory.rec with | _ n₂ =>
        apply ConcreteCategory.hom_ext
        intro x
        exact ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton) }
  hom_inv_id := by
    apply SSet.hom_ext
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with | _ n =>
    apply ConcreteCategory.hom_ext
    intro x
    exact ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)
  inv_hom_id := by
    apply SSet.hom_ext
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with | _ n =>
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)

/-- Concrete satisfiability witness for HTT Definition 5.4.7.8: `initialPair` (`{0, 1} ⊂ Fin 3`)
is a proper (`2 ∉ initialPair`), non-empty (`0, 1 ∈ initialPair`) accessible subcategory of
`nerve (ULift (Fin 3))` in both `IsIndAccessibleSubcategory` and `IsAccessibleFullSubcategory`. -/
example :
    let v (i : Fin 3) : (nerve (ULift.{1, 0} (Fin 3))) _⦋0⦌ := ComposableArrows.mk₀ (ULift.up i)
    IsIndAccessibleSubcategory.{0} (nerve (ULift.{1, 0} (Fin 3))) initialPair ∧
    IsAccessibleFullSubcategory.{0, 1} (nerve (ULift.{1, 0} (Fin 3))) initialPair ∧
    v 0 ∈ (fullSubcategory (nerve (ULift.{1, 0} (Fin 3))) initialPair).obj (op ⦋0⦌) ∧
    v 1 ∈ (fullSubcategory (nerve (ULift.{1, 0} (Fin 3))) initialPair).obj (op ⦋0⦌) ∧
    v 2 ∉ (fullSubcategory (nerve (ULift.{1, 0} (Fin 3))) initialPair).obj (op ⦋0⦌) := by
  intro v
  let : (fullSubcategory (nerve (ULift.{1, 0} (Fin 3))) initialPair : SSet.{1}).Quasicategory :=
    fullSubcategory_quasicategory initialPair
  have hFin2Ind : IsIndAccessible.{0} (nerve (ULift.{1, 0} (Fin 2))) :=
    isIndAccessible_nerve_poset (Fin 2)
  have hSubInd : IsIndAccessible.{0}
      (fullSubcategory (nerve (ULift.{1, 0} (Fin 3))) initialPair : SSet.{1}) :=
    isIndAccessible_iff.2 ((isIndAccessible_iff.1 hFin2Ind).of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso fin2IsoInitialPair.hom))
  have hComp : fin2IsoInitialPair.hom ≫ (fullSubcategory _ initialPair).ι =
      nerveMap fin2ToFin3_monotone.functor :=
    Subcomplex.lift_ι (nerveMap fin2ToFin3_monotone.functor) fin2ToFin3_range
  have hContFin2 : IsSmallKappaContinuous.{1, 0, 0}
      (nerveMap fin2ToFin3_monotone.functor) Cardinal.aleph0.{0} :=
    isSmallKappaContinuous_nerveMap_fin fin2ToFin3_monotone
  have hContInv : IsSmallKappaContinuous.{1, 0, 0}
      fin2IsoInitialPair.inv Cardinal.aleph0.{0} :=
    AccessibleFunctorsDefinition.isSmallKappaContinuous_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso fin2IsoInitialPair.inv)
      (hasSmallKappaFilteredColimits_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso fin2IsoInitialPair.hom) hContFin2.domain)
  have hContIncl : IsSmallKappaContinuous.{1, 0, 0}
      (fullSubcategory (nerve (ULift.{1, 0} (Fin 3))) initialPair).ι Cardinal.aleph0.{0} := by
    have hEq : fin2IsoInitialPair.inv ≫ nerveMap fin2ToFin3_monotone.functor =
        (fullSubcategory (nerve (ULift.{1, 0} (Fin 3))) initialPair).ι := by
      rw [← hComp, Iso.inv_hom_id_assoc]
    rw [← hEq]
    exact hContInv.comp hContFin2
  have hSub : IsIndAccessibleSubcategory.{0} (nerve (ULift.{1, 0} (Fin 3))) initialPair :=
    IsIndAccessibleSubcategory.of_isAccessible_and_isSmallKappaContinuous hSubInd hContIncl
  refine ⟨hSub, isIndAccessibleSubcategory_iff_isAccessibleFullSubcategory.1 hSub, ?_, ?_, ?_⟩
  · rw [mem_fullSubcategory_obj_zero]; exact (by decide : (0 : Fin 3).1 < 2)
  · rw [mem_fullSubcategory_obj_zero]; exact (by decide : (1 : Fin 3).1 < 2)
  · rw [mem_fullSubcategory_obj_zero]; exact (by decide : ¬ (2 : Fin 3).1 < 2)

/-- `spaces.{0}` has both `⊤` and `⊥` as literally accessible subcategories. -/
example :
    IsIndAccessibleSubcategory.{0} spaces.{0} ⊤ ∧
      IsIndAccessibleSubcategory.{0} spaces.{0} ⊥ :=
  ⟨IsIndAccessibleSubcategory.top isIndAccessible_spaces, IsIndAccessibleSubcategory.bot⟩

/-! ### Negative Control 1: Non-accessible factor breaks product accessibility (HTT 5.4.7.2) -/

private abbrev binaryWithNoColimit : Bool → SSet.{1} := fun b ↦
  match b with
  | true => nerve (ULift.{1, 0} PUnit.{1})
  | false => nerve AccessibleFunctorsDefinition.NoColimitPoset.{0}

private instance (b : Bool) : (binaryWithNoColimit b).Quasicategory := by
  cases b <;> infer_instance

private def binaryWithNoColimitIso :
    ∏ᶜ binaryWithNoColimit ≅
      ∏ᶜ fun b : ULift.{1, 0} Bool ↦ binaryWithNoColimit b.down where
  hom := Pi.lift fun b ↦ Pi.π binaryWithNoColimit b.down
  inv := Pi.lift fun b ↦
    Pi.π (fun b' : ULift.{1, 0} Bool ↦ binaryWithNoColimit b'.down) (ULift.up b)
  hom_inv_id := by apply Pi.hom_ext; intro b; simp
  inv_hom_id := by apply Pi.hom_ext; rintro ⟨b⟩; simp

/-- Adding a non-accessible factor (`nerve NoColimitPoset.{0}`) breaks literal product
accessibility (`IsIndAccessible`). -/
theorem not_isIndAccessible_binaryWithNoColimit :
    ¬ IsIndAccessible.{0} (∏ᶜ binaryWithNoColimit) := by
  intro hAcc
  let : (∏ᶜ binaryWithNoColimit).Quasicategory := quasicategory_pi_of_smallIndex binaryWithNoColimit
  obtain ⟨_, κ, hCol, -⟩ := isIndAccessible_iff.1 hAcc
  apply AccessibleFunctorsDefinition.not_hasSmallKappaFilteredColimits_nerve_noColimitPoset.{0} κ
  refine ⟨inferInstance, hCol.isRegular, fun {K} _ hK p ↦ ?_⟩
  let lifted : K ⟶ ∏ᶜ binaryWithNoColimit :=
    Pi.lift fun b ↦
      match b with
      | true => SSet.const (ComposableArrows.mk₀ (ULift.up PUnit.unit))
      | false => p
  obtain ⟨c, hcBase, hcCol⟩ := hCol.exists_colimit hK lifted
  refine ⟨c ≫ Pi.π binaryWithNoColimit false, ?_, ?_⟩
  · change simplicialRightConeDiagram.app K ≫ c ≫ Pi.π binaryWithNoColimit false = p
    rw [← Category.assoc, hcBase, Pi.lift_comp_π]
  · let : (∏ᶜ fun b : ULift.{1, 0} Bool ↦ binaryWithNoColimit b.down).Quasicategory :=
      quasicategory_pi_of_factors fun b ↦ inferInstance
    have hcE : IsColimitDiagram (c ≫ binaryWithNoColimitIso.hom) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso binaryWithNoColimitIso.hom) c).2 hcCol
    have hProj := (isColimitDiagram_pi_iff (c ≫ binaryWithNoColimitIso.hom)).1 hcE (ULift.up false)
    have hEq : (c ≫ binaryWithNoColimitIso.hom) ≫
        Pi.π (fun b : ULift.{1, 0} Bool ↦ binaryWithNoColimit b.down) (ULift.up false) =
        c ≫ Pi.π binaryWithNoColimit false := by
      rw [Category.assoc]
      exact congrArg (c ≫ ·) (Pi.lift_comp_π _ (ULift.up false))
    exact hEq ▸ hProj

/-! ### Negative Control 2: Non-accessible domain breaks empty-product converse (HTT 5.4.7.2) -/

/-- Without domain accessibility, the empty-product converse of HTT Lemma 5.4.7.2 fails:
every (vacuously many) component composite of `F : nerve NoColimitPoset.{0} ⟶ ∏_{PEmpty} spaces`
is accessible, yet `F` itself is not accessible. -/
theorem not_isIndAccessibleFunctor_emptyProduct_of_nonAccessibleDomain :
    let F : nerve AccessibleFunctorsDefinition.NoColimitPoset.{0} ⟶
        ∏ᶜ (fun _ : PEmpty.{1} ↦ spaces.{0}) :=
      Pi.lift fun a ↦ PEmpty.elim a
    (∀ a : PEmpty.{1}, AccessibleFunctorsDefinition.IsAccessibleFunctor.{0} (F ≫ Pi.π _ a)) ∧
      ¬ AccessibleFunctorsDefinition.IsAccessibleFunctor.{0} F :=
  ⟨fun a ↦ PEmpty.elim a, fun hF ↦
    AccessibleFunctorsDefinition.not_isAccessible_nerve_noColimitPoset hF.1⟩

/-! ### Negative Control 3: Non-accessible full subcategory fails HTT Definition 5.4.7.8 -/

/-- `nerve NoColimitPoset.{0}` is not an accessible subcategory of itself (`P = ⊤`). -/
theorem not_isIndAccessibleSubcategory_noColimitPoset_top :
    ¬ IsIndAccessibleSubcategory.{0}
      (nerve AccessibleFunctorsDefinition.NoColimitPoset.{0}) ⊤ := by
  intro hSub
  have hTop : fullSubcategory (nerve AccessibleFunctorsDefinition.NoColimitPoset.{0}) ⊤ = ⊤ := by
    ext d x
    simp [mem_fullSubcategory_obj]
  have hIso : IsIso (fullSubcategory (nerve AccessibleFunctorsDefinition.NoColimitPoset.{0}) ⊤).ι := by
    rw [hTop]
    exact inferInstanceAs (IsIso (⊤ : (nerve _).Subcomplex).ι)
  exact AccessibleFunctorsDefinition.not_isAccessible_nerve_noColimitPoset
    (hSub.2.1.of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso
        (fullSubcategory (nerve AccessibleFunctorsDefinition.NoColimitPoset.{0}) ⊤).ι))

/-! ### Negative Control 4: Accessible subcategory whose inclusion is not `ℵ₀`-continuous -/

private abbrev labelDoubleTop :
    (nerve (ULift.{1, 0} (WithTop (WithTop ℕ)))).HomotopyCategory ⥤
      ULift.{1, 0} (WithTop (WithTop ℕ)) :=
  Truncated.HomotopyCategory.descOfTruncation
    (𝟙 ((truncation 2).obj (nerve (ULift.{1, 0} (WithTop (WithTop ℕ))))))

/-- The full subcategory of `WithTop (WithTop ℕ)` omitting the intermediate limit `↑(⊤ : WithTop ℕ)`
(keeping all finite `↑↑n` and the top element `⊤`). -/
private def skipMiddleTop :
    ObjectProperty (nerve (ULift.{1, 0} (WithTop (WithTop ℕ)))).HomotopyCategory :=
  fun x ↦ (labelDoubleTop.obj x).down ≠ ((⊤ : WithTop ℕ) : WithTop (WithTop ℕ))

private def withTopToDoubleTop (x : ULift.{1, 0} (WithTop ℕ)) :
    ULift.{1, 0} (WithTop (WithTop ℕ)) :=
  ULift.up (WithTop.recTopCoe (⊤ : WithTop (WithTop ℕ))
    (fun n ↦ ((n : WithTop ℕ) : WithTop (WithTop ℕ))) x.down)

private theorem withTopToDoubleTop_monotone : Monotone withTopToDoubleTop := by
  rintro ⟨a⟩ ⟨b⟩ h
  have h' : a ≤ b := h
  cases a with
  | top =>
    cases b with
    | top => exact le_rfl
    | coe _ => exact absurd h' (by simp)
  | coe m =>
    cases b with
    | top => exact le_top
    | coe n =>
      exact WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mp h'))

private theorem withTopToDoubleTop_range :
    SSet.Subcomplex.range (nerveMap withTopToDoubleTop_monotone.functor) ≤
      fullSubcategory (nerve (ULift.{1, 0} (WithTop (WithTop ℕ)))) skipMiddleTop := by
  apply range_le_fullSubcategory_of_vertices
  intro x
  change (withTopToDoubleTop (x.obj 0)).down ≠ ((⊤ : WithTop ℕ) : WithTop (WithTop ℕ))
  unfold withTopToDoubleTop
  cases h : (x.obj 0).down with
  | top =>
    change (⊤ : WithTop (WithTop ℕ)) ≠ ((⊤ : WithTop ℕ) : WithTop (WithTop ℕ))
    simp
  | coe k =>
    change ((k : WithTop ℕ) : WithTop (WithTop ℕ)) ≠ ((⊤ : WithTop ℕ) : WithTop (WithTop ℕ))
    exact fun hEq ↦ WithTop.coe_ne_top (WithTop.coe_inj.mp hEq)

private def doubleTopBack (a : WithTop (WithTop ℕ)) : WithTop ℕ :=
  WithTop.recTopCoe (⊤ : WithTop ℕ)
    (fun a' ↦ WithTop.recTopCoe (⊤ : WithTop ℕ) (fun k ↦ (k : WithTop ℕ)) a') a

private theorem doubleTopBack_le {a b : WithTop (WithTop ℕ)} (hle : a ≤ b)
    (ha : a ≠ ((⊤ : WithTop ℕ) : WithTop (WithTop ℕ)))
    (hb : b ≠ ((⊤ : WithTop ℕ) : WithTop (WithTop ℕ))) :
    doubleTopBack a ≤ doubleTopBack b := by
  cases a with
  | top =>
    cases b with
    | top => exact le_rfl
    | coe _ => exact absurd hle (by simp)
  | coe a' =>
    cases a' with
    | top => exact absurd rfl ha
    | coe m =>
      cases b with
      | top => exact le_top
      | coe b' =>
        cases b' with
        | top => exact absurd rfl hb
        | coe k =>
          exact WithTop.coe_le_coe.mpr
            (WithTop.coe_le_coe.mp (WithTop.coe_le_coe.mp hle))

private def withTopIsoSkipMiddleTop :
    nerve (ULift.{1, 0} (WithTop ℕ)) ≅
      (fullSubcategory (nerve (ULift.{1, 0} (WithTop (WithTop ℕ)))) skipMiddleTop : SSet.{1}) where
  hom := Subcomplex.lift (nerveMap withTopToDoubleTop_monotone.functor) withTopToDoubleTop_range
  inv :=
    { app := fun ⟨d⟩ ↦ d.rec fun n ↦ TypeCat.ofHom fun x ↦
        ComposableArrows.mkOfObjOfMapSucc
          (fun i ↦ ULift.up (doubleTopBack (x.1.obj i).down))
          (fun i ↦ homOfLE (by
            have hle : x.1.obj i.castSucc ≤ x.1.obj i.succ :=
              leOfHom (x.1.map' i.1 (i.1 + 1) (Nat.le_succ _) i.isLt)
            exact doubleTopBack_le hle
              (x.2 (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.castSucc))
              (x.2 (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.succ))))
      naturality := by
        rintro ⟨d₁⟩ ⟨d₂⟩ f
        induction d₁ using SimplexCategory.rec with | _ n₁ =>
        induction d₂ using SimplexCategory.rec with | _ n₂ =>
        apply ConcreteCategory.hom_ext
        intro x
        exact ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton) }
  hom_inv_id := by
    apply SSet.hom_ext
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with | _ n =>
    apply ConcreteCategory.hom_ext
    intro x
    apply ComposableArrows.ext (fun i ↦ ?_) (by subsingleton)
    change ULift.up (doubleTopBack (withTopToDoubleTop (x.obj i)).down) = x.obj i
    apply ULift.ext
    cases h : (x.obj i).down with
    | top =>
      dsimp only [withTopToDoubleTop, doubleTopBack]
      rw [h]
      rfl
    | coe k =>
      dsimp only [withTopToDoubleTop, doubleTopBack]
      rw [h]
      rfl
  inv_hom_id := by
    apply SSet.hom_ext
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with | _ n =>
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    apply ComposableArrows.ext (fun i ↦ ?_) (by subsingleton)
    have hNe : (x.1.obj i).down ≠ ((⊤ : WithTop ℕ) : WithTop (WithTop ℕ)) :=
      x.2 (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
    change withTopToDoubleTop (ULift.up (doubleTopBack (x.1.obj i).down)) = x.1.obj i
    apply ULift.ext
    cases h : (x.1.obj i).down with
    | top => rfl
    | coe a' =>
      cases a' with
      | top => exact absurd h hNe
      | coe k => rfl

set_option backward.isDefEq.respectTransparency false in
/-- Inside `C = nerve (ULift (WithTop (WithTop ℕ)))` (accessible), the full subcategory
`skipMiddleTop` (omitting `↑(⊤ : WithTop ℕ)`) satisfies the full Definition 5.4.7.8 predicate
`IsIndAccessibleSubcategory` (its inclusion is `Order.succ ℵ₀`-continuous via
`isColimitDiagram_comp_of_smallPoset`), yet its inclusion is NOT `ℵ₀`-continuous: it sends the
`ℵ₀`-filtered colimit `⊤` of `ℕ` in `skipMiddleTop` to `⊤`, whereas the colimit in `C` is
`↑(⊤ : WithTop ℕ) < ⊤`. -/
theorem skipMiddleTop_accessible_inclusion_not_aleph0_continuous :
    IsIndAccessibleSubcategory.{0}
        (nerve (ULift.{1, 0} (WithTop (WithTop ℕ)))) skipMiddleTop ∧
      ¬ IsSmallKappaContinuous.{1, 0, 0}
        (fullSubcategory (nerve (ULift.{1, 0} (WithTop (WithTop ℕ)))) skipMiddleTop).ι
        Cardinal.aleph0.{0} := by
  let : (fullSubcategory (nerve (ULift.{1, 0} (WithTop (WithTop ℕ)))) skipMiddleTop : SSet.{1}).Quasicategory :=
    fullSubcategory_quasicategory skipMiddleTop
  have hSubInd : IsIndAccessible.{0}
      (fullSubcategory (nerve (ULift.{1, 0} (WithTop (WithTop ℕ)))) skipMiddleTop : SSet.{1}) :=
    isIndAccessible_iff.2
      ((isIndAccessible_iff.1 (isIndAccessible_nerve_poset (WithTop ℕ))).of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso withTopIsoSkipMiddleTop.hom))
  have hSubAcc : IsIndAccessibleSubcategory.{0}
      (nerve (ULift.{1, 0} (WithTop (WithTop ℕ)))) skipMiddleTop := by
    let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
    have hκ : κ.IsRegular := Cardinal.isRegular_succ (le_refl Cardinal.aleph0.{0})
    have hCard0 : HasCardinalLT (WithTop ℕ) κ :=
      (hasCardinalLT_iff_cardinal_mk_lt _ _).2
        (lt_of_le_of_lt Cardinal.mk_le_aleph0 (Order.lt_succ Cardinal.aleph0.{0}))
    have hCard : HasCardinalLT (ULift.{1, 0} (WithTop ℕ)) κ :=
      hCard0.of_injective ULift.down ULift.down_injective
    have hAcc := isKappaAccessibleQuasicategory_of_smallPoset (P := WithTop ℕ) hκ hCard0
      (SSet.categoricalEquivalences.of_isIso withTopIsoSkipMiddleTop.inv)
    have hContκ : IsSmallKappaContinuous.{1, 0, 0}
        (fullSubcategory (nerve (ULift.{1, 0} (WithTop (WithTop ℕ)))) skipMiddleTop).ι κ :=
      ⟨hAcc.1, inferInstance, fun hK c hc ↦
        isColimitDiagram_comp_of_smallPoset hK hCard
          (SSet.categoricalEquivalences.of_isIso withTopIsoSkipMiddleTop.inv) c hc _⟩
    exact IsIndAccessibleSubcategory.of_isAccessible_and_isSmallKappaContinuous hSubInd hContκ
  refine ⟨hSubAcc, fun hCont ↦ ?_⟩
  let natIncl : ULift.{1, 0} ℕ → ULift.{1, 0} (WithTop ℕ) := fun n ↦ ULift.up (n.down : WithTop ℕ)
  have hNatMono : Monotone natIncl := fun _ _ h ↦ WithTop.coe_le_coe.mpr h
  let cNat : Cocone hNatMono.functor :=
    { pt := ULift.up (⊤ : WithTop ℕ)
      ι := { app := fun _ ↦ homOfLE le_top, naturality := fun _ _ _ ↦ Subsingleton.elim _ _ } }
  have hcNatCol : IsColimit cNat :=
    { desc := fun s ↦ homOfLE (by
        change (⊤ : WithTop ℕ) ≤ s.pt.down
        cases hs : s.pt.down with
        | top => exact le_rfl
        | coe m =>
          have hle : hNatMono.functor.obj (ULift.up (m + 1)) ≤ s.pt :=
            leOfHom (s.ι.app (ULift.up (m + 1)))
          change ((m + 1 : ℕ) : WithTop ℕ) ≤ s.pt.down at hle
          rw [hs] at hle
          exact absurd (WithTop.coe_le_coe.mp hle) (Nat.not_succ_le_self m))
      fac := fun _ _ ↦ Subsingleton.elim _ _
      uniq := fun _ _ _ ↦ Subsingleton.elim _ _ }
  have hNatSmall : FunctorToTypes.Small.{0} (nerve (ULift.{1, 0} ℕ)) := small_nerve_liftedPoset ℕ
  have hNatFilt : IsKappaFiltered (nerve (ULift.{1, 0} ℕ)) Cardinal.aleph0.{0} := by
    refine (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun U hU ↦ ?_
    have hFin : U.Finite := (hasCardinalLT_aleph0_iff U).1 hU
    obtain ⟨m, hm⟩ := hFin.bddAbove
    exact ⟨m, hm⟩
  have hcDiag : IsColimitDiagram (nerveCoconeDiagram cNat) :=
    (isColimitDiagram_nerveCoconeDiagram_iff cNat).2 ⟨hcNatCol⟩
  have hcInSub : IsColimitDiagram (nerveCoconeDiagram cNat ≫ withTopIsoSkipMiddleTop.hom) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso withTopIsoSkipMiddleTop.hom) _).2 hcDiag
  have hPres := hCont.preserves_colimit hNatFilt _ hcInSub
  have hComp : withTopIsoSkipMiddleTop.hom ≫ (fullSubcategory _ skipMiddleTop).ι =
      nerveMap withTopToDoubleTop_monotone.functor :=
    Subcomplex.lift_ι (nerveMap withTopToDoubleTop_monotone.functor) withTopToDoubleTop_range
  have hPresMap : IsColimitDiagram
      (nerveCoconeDiagram cNat ≫ nerveMap withTopToDoubleTop_monotone.functor) := by
    rw [← hComp, ← Category.assoc]
    exact hPres
  have hEq : nerveCoconeDiagram cNat ≫ nerveMap withTopToDoubleTop_monotone.functor =
      nerveCoconeDiagram (withTopToDoubleTop_monotone.functor.mapCocone cNat) := by
    let e := OrdinaryRightCone.nerveIso (ULift.{1, 0} ℕ)
    apply (cancel_epi e.hom).1
    have hV (v : (nerve (OrdinaryRightCone (ULift.{1, 0} ℕ))) _⦋0⦌) :
        (e.hom ≫ nerveCoconeDiagram cNat ≫ nerveMap withTopToDoubleTop_monotone.functor).app (op ⦋0⦌) v =
          (e.hom ≫ nerveCoconeDiagram (withTopToDoubleTop_monotone.functor.mapCocone cNat)).app (op ⦋0⦌) v := by
      let x : OrdinaryRightCone (ULift.{1, 0} ℕ) := v.obj 0
      have hv : v = ComposableArrows.mk₀ x :=
        ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun i hi ↦ by change i < 0 at hi; omega)
      rw [hv]
      cases x with
      | left n =>
        have hBase : nerveMap (OrdinaryRightCone.incl (ULift.{1, 0} ℕ)) ≫ e.hom =
            simplicialRightConeDiagram.app (nerve (ULift.{1, 0} ℕ)) :=
          OrdinaryRightCone.nerveIso_hom_base (ULift.{1, 0} ℕ)
        have h1m : nerveMap (OrdinaryRightCone.incl (ULift.{1, 0} ℕ)) ≫
            (e.hom ≫ nerveCoconeDiagram cNat) = nerveMap hNatMono.functor := by
          rw [← Category.assoc, hBase]
          exact nerveCoconeDiagram_inl cNat
        have h2m : nerveMap (OrdinaryRightCone.incl (ULift.{1, 0} ℕ)) ≫
            (e.hom ≫ nerveCoconeDiagram (withTopToDoubleTop_monotone.functor.mapCocone cNat)) =
            nerveMap (hNatMono.functor ⋙ withTopToDoubleTop_monotone.functor) := by
          rw [← Category.assoc, hBase]
          exact nerveCoconeDiagram_inl (withTopToDoubleTop_monotone.functor.mapCocone cNat)
        have h1 := ConcreteCategory.congr_hom (congr_app h1m (op ⦋0⦌)) (ComposableArrows.mk₀ n)
        have h2 := ConcreteCategory.congr_hom (congr_app h2m (op ⦋0⦌)) (ComposableArrows.mk₀ n)
        change (nerveMap withTopToDoubleTop_monotone.functor).app (op ⦋0⦌)
          ((nerveMap (OrdinaryRightCone.incl (ULift.{1, 0} ℕ)) ≫ e.hom ≫
            nerveCoconeDiagram cNat).app (op ⦋0⦌) (ComposableArrows.mk₀ n)) =
          (nerveMap (OrdinaryRightCone.incl (ULift.{1, 0} ℕ)) ≫ e.hom ≫
            nerveCoconeDiagram (withTopToDoubleTop_monotone.functor.mapCocone cNat)).app (op ⦋0⦌)
            (ComposableArrows.mk₀ n)
        rw [h1, h2]
        rfl
      | right u =>
        rcases u with ⟨u⟩
        fin_cases u
        let apexPt : (Δ[0] : SSet.{1}) ⟶ nerve (OrdinaryRightCone (ULift.{1, 0} ℕ)) :=
          SSet.const (ComposableArrows.mk₀ (OrdinaryRightCone.apex (ULift.{1, 0} ℕ)))
        have hPt : apexPt ≫ e.hom = simplicialRightConePoint.app (nerve (ULift.{1, 0} ℕ)) :=
          OrdinaryRightCone.nerveIso_hom_apex (ULift.{1, 0} ℕ)
        have h1m : apexPt ≫ (e.hom ≫ nerveCoconeDiagram cNat) =
            SSet.yonedaEquiv.symm (nerveEquiv.symm cNat.pt) := by
          rw [← Category.assoc, hPt]
          exact nerveCoconeDiagram_inr cNat
        have h2m : apexPt ≫
            (e.hom ≫ nerveCoconeDiagram (withTopToDoubleTop_monotone.functor.mapCocone cNat)) =
            SSet.yonedaEquiv.symm
              (nerveEquiv.symm (withTopToDoubleTop_monotone.functor.mapCocone cNat).pt) := by
          rw [← Category.assoc, hPt]
          exact nerveCoconeDiagram_inr (withTopToDoubleTop_monotone.functor.mapCocone cNat)
        have h1 := ConcreteCategory.congr_hom (congr_app h1m (op ⦋0⦌))
          (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
        have h2 := ConcreteCategory.congr_hom (congr_app h2m (op ⦋0⦌))
          (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
        change (nerveMap withTopToDoubleTop_monotone.functor).app (op ⦋0⦌)
          ((apexPt ≫ e.hom ≫ nerveCoconeDiagram cNat).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
          (apexPt ≫ e.hom ≫
            nerveCoconeDiagram (withTopToDoubleTop_monotone.functor.mapCocone cNat)).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
        rw [h1, h2]
        rfl
    apply SSet.hom_ext
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with | _ n =>
    apply ConcreteCategory.hom_ext
    intro x
    apply ComposableArrows.ext (fun i ↦ ?_) (by subsingleton)
    have hNat1 := ConcreteCategory.congr_hom
      ((e.hom ≫ nerveCoconeDiagram cNat ≫ nerveMap withTopToDoubleTop_monotone.functor).naturality
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op) x
    have hNat2 := ConcreteCategory.congr_hom
      ((e.hom ≫ nerveCoconeDiagram (withTopToDoubleTop_monotone.functor.mapCocone cNat)).naturality
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op) x
    exact congrArg (fun a : ComposableArrows (ULift.{1, 0} (WithTop (WithTop ℕ))) 0 ↦ a.obj 0)
      (hNat1.symm.trans ((hV _).trans hNat2))
  rw [hEq] at hPresMap
  obtain ⟨hColDouble⟩ := (isColimitDiagram_nerveCoconeDiagram_iff _).1 hPresMap
  let cMid : Cocone (hNatMono.functor ⋙ withTopToDoubleTop_monotone.functor) :=
    { pt := ULift.up ((⊤ : WithTop ℕ) : WithTop (WithTop ℕ))
      ι :=
        { app := fun _ ↦ homOfLE (WithTop.coe_le_coe.mpr le_top)
          naturality := fun _ _ _ ↦ Subsingleton.elim _ _ } }
  have hTopLeMid : ULift.up.{1, 0} (⊤ : WithTop (WithTop ℕ)) ≤
      ULift.up.{1, 0} ((⊤ : WithTop ℕ) : WithTop (WithTop ℕ)) :=
    leOfHom (hColDouble.desc cMid)
  have hTopLeMid' : (⊤ : WithTop (WithTop ℕ)) ≤ ((⊤ : WithTop ℕ) : WithTop (WithTop ℕ)) :=
    hTopLeMid
  exact absurd hTopLeMid' (by simp)

end

end HigherToposTheory.Examples.LiteralAccessibleProducts

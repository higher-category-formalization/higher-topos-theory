module

public import HigherToposTheory.Chapter6.UniversalColimitsTheorem
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.RTopPullbacks.PresheafFunctor
import HigherToposTheory.Chapter6.ZeroToposTheorem
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Positive and Negative Presentable Witnesses for HTT Theorem 6.1.3.9

Concrete, non-vacuous presentable ∞-category witnesses exercising the unconditional four-way
equivalence of `HigherToposTheory.Chapter6.UniversalColimitsTheorem`:

1. **Positive witness 1 (`spaces.{u}`)**:
   The ∞-topos of spaces is presentable (both under `IsPresentableQuasicategory` and literally
   under `IsIndAccessible ∧ AdmitsSmallColimits`) and unconditionally satisfies all four printed
   clauses `(1)`–`(4)` of HTT Theorem 6.1.3.9, yielding a `u`-small-colimit-preserving classifier
   `(SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u} ⟶ largePrLOp.{u}` for target evaluation
   `Fun(Δ¹, spaces.{u}) ⟶ spaces.{u}`.
2. **Positive witness 2 (`printedPresheaves (Δ[1] : SSet.{u})`)**:
   The arrow-presheaf ∞-topos on `Δ[1]` is presentable in both senses and satisfies all four
   equivalent clauses `(1)`–`(4)`, in particular admitting a `u`-small-colimit-preserving
   classifier into `largePrLOp.{u}` whose colimit preservation agrees with ambient colimit
   preservation in `ambientOppositeCatInfinity.{u + 1}` via
   `preservesSmallColimits_largePrLOp_iff_comp_ι`.
3. **Negative presentable witness (`DiamondM3.sset.{u}`)**:
   The universe-lifted nerve of the 5-element non-distributive diamond lattice
   `M₃ = {⊥, a, b, c, ⊤}` is a presentable ∞-category in `SSet.{u + 1}` (both under
   `IsPresentableQuasicategory` and literally under `IsIndAccessible ∧ AdmitsSmallColimits`), yet
   fails universal colimits (`(a ⊔ b) ⊓ c = c ≠ ⊥ = (a ⊓ c) ⊔ (b ⊓ c)`), and hence by the
   unconditional four-way `List.TFAE` fails **all four** clauses `(1)`, `(2)`, `(3)` (its target
   evaluation fibration cannot be classified by any `u`-small-limit-preserving functor
   `Xᵒᵖ ⟶ prL.{u}`), and `(4)` (colimit descent fails), as well as `IsInfinityTopos`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalClosed Opposite Order SSet
open HigherToposTheory
open HigherToposTheory.SmallColimitDescent
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.UniversalColimitsTheoremExamples

/-! ### 1. Positive witness 1: `spaces.{u}` -/

/-- `spaces.{u}` is literally `Ind_κ`-accessible and admits `u`-small colimits. -/
theorem spaces_isIndAccessible_and_admitsSmallColimits :
    IsIndAccessible.{u} spaces.{u} ∧ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} spaces.{u} :=
  isPresentableQuasicategory_iff_isIndAccessible.1 isPresentableQuasicategory_spaces.{u}

/-- Unconditional target-evaluation classifier `(ulift spaces.{u}) ⟶ largePrLOp.{u}` preserving
`u`-small colimits in `largePrLOp.{u}`. -/
theorem spaces_exists_largePrLOp_classifier :
    ∃ χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u} ⟶ largePrLOp.{u},
      ClassifiesCartesianFibration (arrowEndpoint spaces.{u} 1) (χ ≫ largePrLOp.{u}.ι) ∧
        PresheafAmbient.PreservesSmallColimits.{u, u + 2} χ :=
  exists_largePrLOp_classifier_of_isInfinityTopos isInfinityTopos_spaces.{u}

/-- `spaces.{u}` unconditionally satisfies all four equivalent clauses `(1)`–`(4)` of HTT
Theorem 6.1.3.9, derived via the literal `IsIndAccessible` four-way `List.TFAE`. -/
theorem spaces_satisfies_all_four_clauses :
    (HasSmallUniversalColimits.{u + 1, u} spaces.{u} ∧ HasCartesianArrowPushouts spaces.{u}) ∧
      (HasSmallUniversalColimits.{u + 1, u} spaces.{u} ∧
        LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
          (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}))) ∧
      (∃ χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u} ⟶ largePrLOp.{u},
        ClassifiesCartesianFibration (arrowEndpoint spaces.{u} 1) (χ ≫ largePrLOp.{u}.ι) ∧
          PresheafAmbient.PreservesSmallColimits.{u, u + 2} χ) ∧
      (∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
        (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}),
        IsColimitDiagram (α ≫ arrowEndpoint spaces.{u} 1) →
        IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
        (IsColimitDiagram (α ≫ arrowEndpoint spaces.{u} 0) ↔ IsCartesianTransformation α)) := by
  obtain ⟨hAcc, hColim⟩ := spaces_isIndAccessible_and_admitsSmallColimits.{u}
  have hTfae := universalColimits_tfae_prL_of_isIndAccessible hAcc hColim
  have h3 := spaces_exists_largePrLOp_classifier.{u}
  exact ⟨(hTfae.out 3 1).1 h3, (hTfae.out 3 2).1 h3, h3, (hTfae.out 3 4).1 h3⟩

/-! ### 2. Positive witness 2: `printedPresheaves (Δ[1] : SSet.{u})` -/

/-- The presheaf ∞-category `Fun(Δ[1]ᵒᵖ, spaces.{u})` on the walking arrow `Δ[1]`. -/
noncomputable abbrev arrowPresheaves : SSet.{u + 1} :=
  printedPresheaves (Δ[1] : SSet.{u})

/-- `arrowPresheaves.{u}` is presentable both as `IsPresentableQuasicategory` and literally via
`IsIndAccessible ∧ AdmitsSmallColimits`. -/
theorem arrowPresheaves_presentable_both_forms :
    IsPresentableQuasicategory.{u, u + 1} arrowPresheaves.{u} ∧
      IsIndAccessible.{u} arrowPresheaves.{u} ∧
      PresheafAmbient.AdmitsSmallColimits.{u, u + 1} arrowPresheaves.{u} := by
  have hP : IsPresentableQuasicategory.{u, u + 1} arrowPresheaves.{u} :=
    isPresentableQuasicategory_printedPresheaves (Δ[1] : SSet.{u})
  exact ⟨hP, isPresentableQuasicategory_iff_isIndAccessible.1 hP⟩

/-- `arrowPresheaves.{u}` unconditionally satisfies all four clauses `(1)`–`(4)` of HTT
Theorem 6.1.3.9, and its `largePrLOp.{u}`-valued classifier preserves `u`-small colimits both
intrinsically in `largePrLOp.{u}` and after composition with `largePrLOp.{u}.ι`. -/
theorem arrowPresheaves_satisfies_all_four_clauses :
    (HasSmallUniversalColimits.{u + 1, u} arrowPresheaves.{u} ∧
        HasCartesianArrowPushouts arrowPresheaves.{u}) ∧
      (HasSmallUniversalColimits.{u + 1, u} arrowPresheaves.{u} ∧
        LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
          (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ arrowPresheaves.{u}))) ∧
      (∃ χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj arrowPresheaves.{u} ⟶ largePrLOp.{u},
        ClassifiesCartesianFibration (arrowEndpoint arrowPresheaves.{u} 1)
            (χ ≫ largePrLOp.{u}.ι) ∧
          PresheafAmbient.PreservesSmallColimits.{u, u + 2} χ ∧
          PresheafAmbient.PreservesSmallColimits.{u, u + 2} (χ ≫ largePrLOp.{u}.ι)) ∧
      (∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
        (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj arrowPresheaves.{u}),
        IsColimitDiagram (α ≫ arrowEndpoint arrowPresheaves.{u} 1) →
        IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
        (IsColimitDiagram (α ≫ arrowEndpoint arrowPresheaves.{u} 0) ↔
          IsCartesianTransformation α)) := by
  have hAll := universalColimits_conditions_of_isInfinityTopos
    (HigherToposTheory.RTopPullbacks.isInfinityTopos_printedPresheaves (Δ[1] : SSet.{u}))
  rcases hAll with ⟨h1, h2, ⟨χ, hClass, hPres⟩, h4⟩
  exact ⟨h1, h2,
    ⟨χ, hClass, hPres, (preservesSmallColimits_largePrLOp_iff_comp_ι χ).1 hPres⟩, h4⟩

/-! ### 3. Negative presentable witness: 5-element diamond lattice `M₃` -/

/-- The 5-element non-distributive diamond poset `M₃ = {⊥, a, b, c, ⊤}` in `Type u`. -/
inductive DiamondM3 : Type u where
  | bot
  | a
  | b
  | c
  | top
  deriving DecidableEq

namespace DiamondM3

/-- Partial order relation on `DiamondM3.{u}` with bottom `bot`, top `top`, and three pairwise
incomparable atoms `a, b, c`. -/
def le (x y : DiamondM3.{u}) : Prop :=
  match x, y with
  | bot, _ => True
  | _, top => True
  | a, a => True
  | b, b => True
  | c, c => True
  | _, _ => False

local instance decidableLe : DecidableRel le.{u} := fun x y ↦ by
  cases x <;> cases y <;> unfold le <;> infer_instance

/-- Binary join on `DiamondM3.{u}`. -/
def supFn (x y : DiamondM3.{u}) : DiamondM3.{u} :=
  match x, y with
  | bot, y => y
  | x, bot => x
  | a, a => a
  | b, b => b
  | c, c => c
  | _, _ => top

/-- Binary meet on `DiamondM3.{u}`. -/
def infFn (x y : DiamondM3.{u}) : DiamondM3.{u} :=
  match x, y with
  | top, y => y
  | x, top => x
  | a, a => a
  | b, b => b
  | c, c => c
  | _, _ => bot

noncomputable section

/-- Arbitrary supremum on `DiamondM3.{u}`. -/
def sSupFn (s : Set DiamondM3.{u}) : DiamondM3.{u} :=
  open scoped Classical in
  if top ∈ s then top
  else if a ∈ s ∧ b ∈ s then top
  else if a ∈ s ∧ c ∈ s then top
  else if b ∈ s ∧ c ∈ s then top
  else if a ∈ s then a
  else if b ∈ s then b
  else if c ∈ s then c
  else bot

/-- Arbitrary infimum on `DiamondM3.{u}`. -/
def sInfFn (s : Set DiamondM3.{u}) : DiamondM3.{u} :=
  open scoped Classical in
  if bot ∈ s then bot
  else if a ∈ s ∧ b ∈ s then bot
  else if a ∈ s ∧ c ∈ s then bot
  else if b ∈ s ∧ c ∈ s then bot
  else if a ∈ s then a
  else if b ∈ s then b
  else if c ∈ s then c
  else top

local instance completeLattice : CompleteLattice DiamondM3.{u} where
  le := le
  le_refl x := by cases x <;> decide
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp [le] at hxy hyz ⊢
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp [le] at hxy hyx ⊢
  sup := supFn
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z hxz hyz := by cases x <;> cases y <;> cases z <;> simp [le, supFn] at hxz hyz ⊢
  inf := infFn
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z hxy hxz := by cases x <;> cases y <;> cases z <;> simp [le, infFn] at hxy hxz ⊢
  top := top
  le_top x := by cases x <;> decide
  bot := bot
  bot_le x := by cases x <;> decide
  sSup := sSupFn
  isLUB_sSup s := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · cases x <;> dsimp only [sSupFn] <;> split_ifs <;> simp_all [le]
    · cases y <;> dsimp only [sSupFn] <;> split_ifs <;>
        first
        | decide
        | (have h1 := hy ‹_›; simp [le] at h1)
        | (rcases ‹_ ∧ _› with ⟨h1, h2⟩; have h1' := hy h1; have h2' := hy h2;
           simp [le] at h1' h2')
  sInf := sInfFn
  isGLB_sInf s := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · cases x <;> dsimp only [sInfFn] <;> split_ifs <;> simp_all [le]
    · cases y <;> dsimp only [sInfFn] <;> split_ifs <;>
        first
        | decide
        | (have h1 := hy ‹_›; simp [le] at h1)
        | (rcases ‹_ ∧ _› with ⟨h1, h2⟩; have h1' := hy h1; have h2' := hy h2;
           simp [le] at h1' h2')

/-- `DiamondM3.{u}` fails the frame distributivity law: `(a ⊔ b) ⊓ c = c ≠ ⊥ = (a ⊓ c) ⊔ (b ⊓ c)`. -/
theorem not_isLocale : ¬ IsLocale DiamondM3.{u} := by
  rw [isLocale_iff_sSup_inf_eq]
  intro hDist
  have h := hDist ({a, b} : Set DiamondM3.{u}) c
  have hLHS : sSup ((· ⊓ c) '' ({a, b} : Set DiamondM3.{u})) = bot := by
    have hImg : (· ⊓ c) '' ({a, b} : Set DiamondM3.{u}) = {bot} := by
      ext x
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, rfl | rfl, rfl⟩ <;> rfl
      · rintro rfl; exact ⟨a, Or.inl rfl, rfl⟩
    rw [hImg, sSup_singleton]
  have hRHS : sSup ({a, b} : Set DiamondM3.{u}) ⊓ c = c := by
    rw [sSup_pair]
    rfl
  rw [hLHS, hRHS] at h
  cases h

/-- The universe-lifted nerve of `DiamondM3.{u}` in `SSet.{u + 1}`. -/
noncomputable abbrev sset : SSet.{u + 1} :=
  (SSet.uliftFunctor.{u + 1, u}).obj (nerve.{u, u} DiamondM3.{u})

local instance quasicategory_sset : sset.{u}.Quasicategory :=
  (quasicategory_ulift_iff (nerve.{u, u} DiamondM3.{u})).2 inferInstance

/-- `DiamondM3.sset.{u}` is a `0`-category. -/
theorem isNCategory_zero_sset : IsNCategory 0 sset.{u} :=
  (isNCategory_zero_nerve (ULift.{u + 1} DiamondM3.{u})).of_iso
    (EndpointChain.posetNerveULiftIso DiamondM3.{u}).symm

/-- `DiamondM3.sset.{u}` is a presentable ∞-category in `SSet.{u + 1}`. -/
theorem isPresentable_sset : IsPresentableQuasicategory.{u, u + 1} sset.{u} :=
  (isPresentableQuasicategory_iff_exists_completeLattice isNCategory_zero_sset.{u}).2
    ⟨DiamondM3.{u}, inferInstance, fun s ↦ ⟨sSup s, isLUB_sSup s⟩, ⟨Iso.refl _⟩⟩

/-- `DiamondM3.sset.{u}` also satisfies literal `Ind_κ`-presentability (`IsIndAccessible` and
`u`-small colimits). -/
theorem isIndAccessible_and_admitsSmallColimits_sset :
    IsIndAccessible.{u} sset.{u} ∧ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} sset.{u} :=
  isPresentableQuasicategory_iff_isIndAccessible.1 isPresentable_sset.{u}

/-- `u`-small colimits in `DiamondM3.sset.{u}` are NOT universal. -/
theorem not_hasSmallUniversalColimits_sset :
    ¬ HasSmallUniversalColimits.{u + 1, u} sset.{u} := by
  intro hUniv
  have hUniv' : HasSmallUniversalColimits.{u + 1, u} (nerve (ULift.{u + 1} DiamondM3.{u})) :=
    HasSmallUniversalColimits.of_iso (EndpointChain.posetNerveULiftIso DiamondM3.{u})
      (hasSmallColimitsOfSize_iff_admitsSmallColimits.2 isPresentable_sset.{u}.2) hUniv
  exact not_isLocale.{u}
    ((hasSmallUniversalColimits_nerve_ulift_iff_isLocale
      (fun s ↦ ⟨sSup s, isLUB_sSup s⟩)).1 hUniv')

/-- **Negative presentable witness for HTT Theorem 6.1.3.9**: `DiamondM3.sset.{u}` is presentable
(in both the `IsPresentableQuasicategory` and literal `IsIndAccessible ∧ AdmitsSmallColimits`
senses), yet by the unconditional four-way `List.TFAE` it fails **all four** conditions `(1)`,
`(2)`, `(3)` (target evaluation `Fun(Δ¹, X) ⟶ X` cannot be classified by any
`u`-small-colimit-preserving functor into `largePrLOp.{u}`), and `(4)` (colimit descent fails),
and hence is not an ∞-topos. -/
theorem presentable_yet_fails_all_four_clauses :
    IsPresentableQuasicategory.{u, u + 1} sset.{u} ∧
      (IsIndAccessible.{u} sset.{u} ∧
        PresheafAmbient.AdmitsSmallColimits.{u, u + 1} sset.{u}) ∧
      ¬ (HasSmallUniversalColimits.{u + 1, u} sset.{u} ∧ HasCartesianArrowPushouts sset.{u}) ∧
      ¬ (HasSmallUniversalColimits.{u + 1, u} sset.{u} ∧
          LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
            (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ sset.{u}))) ∧
      ¬ (∃ χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj sset.{u} ⟶ largePrLOp.{u},
          ClassifiesCartesianFibration (arrowEndpoint sset.{u} 1) (χ ≫ largePrLOp.{u}.ι) ∧
            PresheafAmbient.PreservesSmallColimits.{u, u + 2} χ) ∧
      ¬ (∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
          (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj sset.{u}),
          IsColimitDiagram (α ≫ arrowEndpoint sset.{u} 1) →
          IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
          (IsColimitDiagram (α ≫ arrowEndpoint sset.{u} 0) ↔ IsCartesianTransformation α)) ∧
      ¬ IsInfinityTopos.{u, u + 1} sset.{u} := by
  have hPres := isPresentable_sset.{u}
  have hInd := isIndAccessible_and_admitsSmallColimits_sset.{u}
  have hTfae := universalColimits_tfae_prL hPres
  have hNot1 : ¬ (HasSmallUniversalColimits.{u + 1, u} sset.{u} ∧
      HasCartesianArrowPushouts sset.{u}) :=
    fun h1 ↦ not_hasSmallUniversalColimits_sset.{u} h1.1
  have hNot2 := fun h2 ↦ hNot1 ((hTfae.out 2 1).1 h2)
  have hNot3 := fun h3 ↦ hNot1 ((hTfae.out 3 1).1 h3)
  have hNot4 := fun h4 ↦ hNot1 ((hTfae.out 4 1).1 h4)
  have hNotTopos : ¬ IsInfinityTopos.{u, u + 1} sset.{u} :=
    fun hTop ↦ hNot3 (exists_largePrLOp_classifier_of_isInfinityTopos hTop)
  exact ⟨hPres, hInd, hNot1, hNot2, hNot3, hNot4, hNotTopos⟩

end

end DiamondM3

end HigherToposTheory.UniversalColimitsTheoremExamples

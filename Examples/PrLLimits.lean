module

import HigherToposTheory.Chapter2.NerveCartesianFibrations
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.PresentableFibrations
import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter5.PrLLimits
import HigherToposTheory.Chapter6.CatInfinityStrictLimits
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import Mathlib.Order.CompleteLattice.Basic

/-!
# Moving examples and negative controls for HTT Proposition 5.5.3.13 & Corollary 5.5.3.14 (`Pr^L`)

This file exercises the main results of `HigherToposTheory.Chapter5.PrLLimits` on concrete,
non-constant examples and negative controls:

1. **Unconditional non-constant small products in `Pr^L`:**
   Using three distinct small presheaf ∞-categories `P₀ = P(Δ⁰)`, `P₁ = P(Δ¹)`, and `P₂ = P(Δ²)`,
   we form non-constant binary products `Prod01 = P₀ × P₁` and `Prod02 = P₀ × P₂`, witness that
   both are presentable (`HigherToposTheory.isPresentableQuasicategory_pi_of_small`), verify
   coordinate colimit preservation and universal detection (`preservesSmallColimits_pi_proj`,
   `preservesSmallColimits_into_pi_iff`), and exercise `exists_preserved_smallProduct_prL`,
   `admitsSmallProducts_prL`, and `preservesSmallProducts_prL_ι`.
2. **Unconditional non-constant pullbacks in `Pr^L`:**
   For `p : Prod01 ⟶ P₀` (a categorical fibration & colimit-preserving) and `q : Prod02 ⟶ P₀`
   (colimit-preserving), we verify presentability and colimit preservation/detection on
   `Prod01 ×_{P₀} Prod02` via `HigherToposTheory.isPresentableQuasicategory_of_isPullback_categoricalFibration`
   and exercise `admitsPullbacks_prL` and `preservesPullbacks_prL_ι`.
3. **Unconditional non-constant strict `ℕᵒᵖ`-tower limit in `largeCatInfinity.{0}`:**
   A non-constant `ℕᵒᵖ`-tower `F(0) = P₀`, `F(n + 1) = P₀ × P₁` with transition map
   `p : P₀ × P₁ ⟶ P₀` at step `1 ⟶ 0` and identities above exercises
   `categoricalFibrations_tower_proj_zero` and `isLimitDiagram_largeCatInfinityTowerCone`.
4. **Unconditional HTT Proposition 5.5.3.13 & Corollary 5.5.3.14:**
   We exercise unconditionally:
   - `admitsSmallLimitsOfSize_prL` and `preservesSmallLimitsOfSize_prL_ι`;
   - `isPresentableQuasicategory_cocartesianSections`,
     `isIndAccessible_and_admitsSmallColimits_cocartesianSections`, and
     `isPresentableQuasicategory_sectionSpace` on the genuinely non-constant presentable fibration
     `adjMap : nerve (ULift (Fin 3)) ⟶ nerve (ULift (Fin 2))` (fiber `{0}` over `0` and fiber
     `{1 < 2}` over `1`), stated directly for canonical `HigherToposTheory.cocartesianSections`.
5. **Negative controls:**
   - **Object exclusion:** The empty simplicial set `emptySSet` is a quasicategory that fails
     `IsPresentableQuasicategory.{0, 1}` (no empty colimit).
   - **Morphism exclusion:** The top-element inclusion
     `topInclusion : nerve (ULift.{1} PUnit.{1}) ⟶ nerve (ULift.{1} Bool)` (`() ↦ true`) has both
     source and target presentable, yet fails `PreservesSmallColimits.{0, 1}` because `true ≠ false`
     is not the initial object (empty colimit) of `Bool`.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.PresheafAmbient HigherToposTheory.PrLLimits
open HigherToposTheory.PresentableFibrations
open scoped Simplicial

namespace HigherToposTheory.Examples.PrLLimits

noncomputable section

/-! ### Non-constant presheaf presentable ∞-categories and products -/

private abbrev P0 : SSet.{1} := printedPresheaves (Δ[0] : SSet.{0})
private abbrev P1 : SSet.{1} := printedPresheaves (Δ[1] : SSet.{0})
private abbrev P2 : SSet.{1} := printedPresheaves (Δ[2] : SSet.{0})

private abbrev family01 (i : Fin 2) : SSet.{1} :=
  match i with
  | 0 => P0
  | 1 => P1

private abbrev family02 (i : Fin 2) : SSet.{1} :=
  match i with
  | 0 => P0
  | 1 => P2

private theorem family01_quasicategory (i : Fin 2) : (family01 i).Quasicategory := by
  fin_cases i <;> infer_instance

private theorem family02_quasicategory (i : Fin 2) : (family02 i).Quasicategory := by
  fin_cases i <;> infer_instance

private theorem family01_presentable (i : Fin 2) :
    IsPresentableQuasicategory.{0, 1} (family01 i) := by
  fin_cases i
  · exact isPresentableQuasicategory_printedPresheaves (Δ[0] : SSet.{0})
  · exact isPresentableQuasicategory_printedPresheaves (Δ[1] : SSet.{0})

private theorem family02_presentable (i : Fin 2) :
    IsPresentableQuasicategory.{0, 1} (family02 i) := by
  fin_cases i
  · exact isPresentableQuasicategory_printedPresheaves (Δ[0] : SSet.{0})
  · exact isPresentableQuasicategory_printedPresheaves (Δ[2] : SSet.{0})

private abbrev Prod01 : SSet.{1} := ∏ᶜ (fun j : ULift.{1} (Fin 2) ↦ family01 j.down)
private abbrev Prod02 : SSet.{1} := ∏ᶜ (fun j : ULift.{1} (Fin 2) ↦ family02 j.down)

private theorem pi_proj_zero_categoricalFibration {F : ULift.{1} (Fin 2) → SSet.{1}}
    (hF : ∀ j, (F j).Quasicategory) :
    SSet.categoricalFibrations (Pi.π F (ULift.up 0)) := by
  let : (∏ᶜ F).Quasicategory := quasicategory_pi_of_factors hF
  let : (F (ULift.up 0)).Quasicategory := hF (ULift.up 0)
  let : (F (ULift.up 1)).Quasicategory := hF (ULift.up 1)
  have hpb : IsPullback (Pi.π F (ULift.up 0)) (Pi.π F (ULift.up 1))
      (terminal.from (F (ULift.up 0))) (terminal.from (F (ULift.up 1))) := by
    apply IsPullback.mk' (terminal.hom_ext _ _)
    · intro U a b h₀ h₁
      apply Limits.Pi.hom_ext
      rintro ⟨j⟩
      fin_cases j
      · exact h₀
      · exact h₁
    · intro U a b _
      let g : ∀ j : ULift.{1} (Fin 2), U ⟶ F j := fun ⟨j⟩ ↦
        match j with
        | 0 => a
        | 1 => b
      refine ⟨Pi.lift g, by simp [g], by simp [g]⟩
  exact (categoricalFibrations_iff_quasicategoryIsofibrations _).2
    (quasicategoryIsofibrations.of_isPullback hpb.flip
      (SSet.quasicategoryIsofibrations_terminal_from (F (ULift.up 1))))

/-- **Moving Example 1 (unconditional small products in `Pr^L`):**
The non-constant binary products `P(Δ⁰) × P(Δ¹)` and `P(Δ⁰) × P(Δ²)` are presentable, their
coordinate projections preserve small colimits, a functor into `P(Δ⁰) × P(Δ¹)` preserves small
colimits iff both projections do, and `prL.{0}` admits and preserves all small products. -/
example :
    IsPresentableQuasicategory.{0, 1} Prod01 ∧
    IsPresentableQuasicategory.{0, 1} Prod02 ∧
    PreservesSmallColimits.{0, 1}
      (Pi.π (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 0)) ∧
    PreservesSmallColimits.{0, 1}
      (Pi.π (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 1)) ∧
    (∀ (Z : SSet.{1}) (f : Z ⟶ Prod01),
      PreservesSmallColimits.{0, 1} f ↔
        ∀ j : ULift.{1} (Fin 2),
          PreservesSmallColimits.{0, 1}
            (f ≫ Pi.π (fun k : ULift.{1} (Fin 2) ↦ family01 k.down) j)) ∧
    AdmitsSmallProducts.{0} (prL.{0} : SSet.{2}) ∧
    PreservesSmallProducts.{0} prL.{0}.ι := by
  let : ∀ j : ULift.{1} (Fin 2), (family01 j.down).Quasicategory :=
    fun j ↦ family01_quasicategory j.down
  let : ∀ j : ULift.{1} (Fin 2), (family02 j.down).Quasicategory :=
    fun j ↦ family02_quasicategory j.down
  refine ⟨HigherToposTheory.isPresentableQuasicategory_pi_of_small
      (fun j : ULift.{1} (Fin 2) ↦ family01_presentable j.down),
    HigherToposTheory.isPresentableQuasicategory_pi_of_small
      (fun j : ULift.{1} (Fin 2) ↦ family02_presentable j.down),
    preservesSmallColimits_pi_proj (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 0),
    preservesSmallColimits_pi_proj (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 1),
    fun Z f ↦ preservesSmallColimits_into_pi_iff (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) f,
    admitsSmallProducts_prL.{0},
    preservesSmallProducts_prL_ι.{0}⟩

/-- **Moving Example 1′ (preserved product cone for a non-constant family in `Pr^L`):**
The two-object non-constant family `j ↦ family01 j.down` in `prL.{0}` admits a product cone in
`prL.{0}` preserved by `prL.{0}.ι`. -/
example :
    let X : ULift.{2} (Fin 2) → (prL.{0} : SSet.{2}) _⦋0⦌ := fun j ↦
      ⟨catInfinity.vertexEquiv.symm ⟨family01 j.down, family01_quasicategory j.down⟩, by
        rw [mem_prL_obj_zero_iff, Equiv.apply_symm_apply]
        exact family01_presentable j.down⟩
    ∃ q : simplicialLeftCone (nerve (Discrete (ULift.{2} (Fin 2)))) ⟶ prL.{0},
      simplicialLeftConeDiagram.app (nerve (Discrete (ULift.{2} (Fin 2)))) ≫ q =
        discreteDiagram X ∧
      IsLimitDiagram q ∧ IsLimitDiagram (q ≫ prL.{0}.ι) :=
  exists_preserved_smallProduct_prL (ULift.{2} (Fin 2)) _

/-- **Moving Example 2 (unconditional pullbacks in `Pr^L`):**
For `p : Prod01 ⟶ P₀` (a categorical fibration & colimit-preserving) and `q : Prod02 ⟶ P₀`
(colimit-preserving), the pullback `Prod01 ×_{P₀} Prod02` is presentable, both projections
preserve small colimits, they jointly detect small-colimit-preserving functors, and `prL.{0}`
admits pullbacks preserved by `prL.{0}.ι`. -/
example :
    let p : Prod01 ⟶ P0 := Pi.π (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 0)
    let q : Prod02 ⟶ P0 := Pi.π (fun j : ULift.{1} (Fin 2) ↦ family02 j.down) (ULift.up 0)
    IsPresentableQuasicategory.{0, 1} (pullback p q) ∧
    PreservesSmallColimits.{0, 1} (pullback.fst p q) ∧
    PreservesSmallColimits.{0, 1} (pullback.snd p q) ∧
    (∀ (Z : SSet.{1}) [Z.Quasicategory] (f : Z ⟶ pullback p q),
      PreservesSmallColimits.{0, 1} f ↔
        PreservesSmallColimits.{0, 1} (f ≫ pullback.snd p q) ∧
          PreservesSmallColimits.{0, 1} (f ≫ pullback.fst p q)) ∧
    AdmitsPullbacks (prL.{0} : SSet.{2}) ∧
    PreservesPullbacks prL.{0}.ι := by
  intro p q
  let : ∀ j : ULift.{1} (Fin 2), (family01 j.down).Quasicategory :=
    fun j ↦ family01_quasicategory j.down
  let : ∀ j : ULift.{1} (Fin 2), (family02 j.down).Quasicategory :=
    fun j ↦ family02_quasicategory j.down
  let : Prod01.Quasicategory := quasicategory_pi_of_factors (fun j ↦ family01_quasicategory j.down)
  let : Prod02.Quasicategory := quasicategory_pi_of_factors (fun j ↦ family02_quasicategory j.down)
  have hp : SSet.categoricalFibrations p :=
    pi_proj_zero_categoricalFibration (fun j ↦ family01_quasicategory j.down)
  have hXPres : IsPresentableQuasicategory.{0, 1} Prod01 :=
    HigherToposTheory.isPresentableQuasicategory_pi_of_small (fun j ↦ family01_presentable j.down)
  have hBPres : IsPresentableQuasicategory.{0, 1} Prod02 :=
    HigherToposTheory.isPresentableQuasicategory_pi_of_small (fun j ↦ family02_presentable j.down)
  have hYPres : IsPresentableQuasicategory.{0, 1} P0 :=
    isPresentableQuasicategory_printedPresheaves (Δ[0] : SSet.{0})
  have hpCol : PreservesSmallColimits.{0, 1} p :=
    preservesSmallColimits_pi_proj (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 0)
  have hqCol : PreservesSmallColimits.{0, 1} q :=
    preservesSmallColimits_pi_proj (fun j : ULift.{1} (Fin 2) ↦ family02 j.down) (ULift.up 0)
  have ⟨hSnd, hFst⟩ := preservesSmallColimits_projections_of_isPullback_categoricalFibration
    (IsPullback.of_hasPullback p q) hp hXPres.2 hBPres.2 hpCol hqCol
  exact ⟨isPresentableQuasicategory_of_isPullback_categoricalFibration
      (IsPullback.of_hasPullback p q) hp hXPres hBPres hYPres hpCol hqCol,
    hFst, hSnd,
    fun Z _ f ↦ preservesSmallColimits_iff_of_isPullback_categoricalFibration
      (IsPullback.of_hasPullback p q) hp hXPres.2 hBPres.2 hpCol hqCol f,
    admitsPullbacks_prL.{0},
    preservesPullbacks_prL_ι.{0}⟩

/-! ### Non-constant strict `ℕᵒᵖ`-tower in `largeCatInfinity.{0}` -/

private def nonconstTower : ℕᵒᵖ ⥤ SSet.{1} where
  obj n := match n.unop with
    | 0 => P0
    | _ + 1 => Prod01
  map {a b} f :=
    match a, b, f with
    | ⟨0⟩, ⟨0⟩, _ => 𝟙 P0
    | ⟨_ + 1⟩, ⟨0⟩, _ => Pi.π (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 0)
    | ⟨_ + 1⟩, ⟨_ + 1⟩, _ => 𝟙 Prod01
    | ⟨0⟩, ⟨_ + 1⟩, f => absurd (leOfHom f.unop) (Nat.not_succ_le_zero _)
  map_id a := by rcases a with ⟨n⟩; cases n <;> rfl
  map_comp {a b c} f g := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    cases a with
    | zero =>
      cases b with
      | zero =>
        cases c with
        | zero => simp
        | succ _ => exact absurd (leOfHom g.unop) (Nat.not_succ_le_zero _)
      | succ _ => exact absurd (leOfHom f.unop) (Nat.not_succ_le_zero _)
    | succ _ =>
      cases b with
      | zero =>
        cases c with
        | zero => simp
        | succ _ => exact absurd (leOfHom g.unop) (Nat.not_succ_le_zero _)
      | succ _ =>
        cases c with
        | zero => simp
        | succ _ => simp

private def nonconstTowerCone : Cone nonconstTower where
  pt := Prod01
  π :=
    { app := fun ⟨n⟩ ↦
        match n with
        | 0 => Pi.π (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 0)
        | _ + 1 => 𝟙 Prod01
      naturality := fun ⟨a⟩ ⟨b⟩ f ↦ by
        cases a with
        | zero =>
          cases b with
          | zero => simp [nonconstTower]
          | succ _ => exact absurd (leOfHom f.unop) (Nat.not_succ_le_zero _)
        | succ _ =>
          cases b with
          | zero => simp [nonconstTower]
          | succ _ => simp [nonconstTower] }

private def isLimit_nonconstTowerCone : IsLimit nonconstTowerCone where
  lift s := s.π.app (op 1)
  fac s := fun ⟨n⟩ ↦ by
    cases n with
    | zero =>
      have h := s.w (homOfLE (show 0 ≤ 1 by omega)).op
      simpa [nonconstTower, nonconstTowerCone] using h
    | succ k =>
      cases k with
      | zero => exact Category.comp_id _
      | succ m =>
        have h := s.w (homOfLE (show 1 ≤ m + 2 by omega)).op
        simpa [nonconstTower, nonconstTowerCone] using h.symm
  uniq s m hm :=
    (Category.comp_id m).symm.trans (hm (op 1))

private theorem nonconstTower_quasicategory (n : ℕ) :
    (nonconstTower.obj (op n)).Quasicategory := by
  cases n with
  | zero => exact (inferInstance : P0.Quasicategory)
  | succ _ => exact quasicategory_pi_of_factors (fun j ↦ family01_quasicategory j.down)

private theorem nonconstTower_fib (n : ℕ) :
    SSet.categoricalFibrations (nonconstTower.map (homOfLE (Nat.le_succ n)).op) := by
  cases n with
  | zero => exact pi_proj_zero_categoricalFibration (fun j ↦ family01_quasicategory j.down)
  | succ _ =>
    let : Prod01.Quasicategory := quasicategory_pi_of_factors (fun j ↦ family01_quasicategory j.down)
    change SSet.categoricalFibrations (𝟙 Prod01)
    exact (categoricalFibrations_iff_quasicategoryIsofibrations (𝟙 Prod01)).2
      (quasicategoryIsofibrations.of_isIso (𝟙 Prod01))

/-- **Moving Example 3 (unconditional strict `ℕᵒᵖ`-tower limit in `largeCatInfinity.{0}`):**
The non-constant tower `F(0) = P(Δ⁰)`, `F(n + 1) = P(Δ⁰) × P(Δ¹)` has a categorical-fibration
projection to stage `0` and induces a limit diagram in `largeCatInfinity.{0}`. -/
example :
    SSet.categoricalFibrations (nonconstTowerCone.π.app (op 0)) ∧
    IsLimitDiagram (largeCatInfinityTowerCone nonconstTowerCone
      nonconstTower_quasicategory
      (quasicategory_pi_of_factors (fun j ↦ family01_quasicategory j.down))) :=
  ⟨categoricalFibrations_tower_proj_zero isLimit_nonconstTowerCone nonconstTower_fib,
   isLimitDiagram_largeCatInfinityTowerCone isLimit_nonconstTowerCone
     nonconstTower_quasicategory nonconstTower_fib
     (quasicategory_pi_of_factors (fun j ↦ family01_quasicategory j.down))⟩

/-! ### Non-constant presentable fibration over `nerve (ULift.{1} (Fin 2))` and HTT 5.5.3.13/5.5.3.14 -/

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

private def nervePosetOpIso (P : Type 1) [PartialOrder P] :
    (nerve P).op ≅ nerve Pᵒᵈ :=
  NatIso.ofComponents
    (fun _ ↦ Equiv.toIso
      { toFun := fun x ↦
          { obj := fun i ↦ OrderDual.toDual (x.obj i.rev)
            map := fun h ↦ homOfLE (leOfHom (x.map (homOfLE (Fin.rev_le_rev.2 (leOfHom h)))))
            map_id := fun _ ↦ rfl
            map_comp := fun _ _ ↦ rfl }
        invFun := fun x ↦
          { obj := fun i ↦ OrderDual.ofDual (x.obj i.rev)
            map := fun h ↦ homOfLE (leOfHom (x.map (homOfLE (Fin.rev_le_rev.2 (leOfHom h)))))
            map_id := fun _ ↦ rfl
            map_comp := fun _ _ ↦ rfl }
        left_inv := fun x ↦
          ComposableArrows.ext (fun i ↦ by simp [Fin.rev_rev]) (fun _ _ ↦ Subsingleton.elim _ _)
        right_inv := fun x ↦
          ComposableArrows.ext (fun i ↦ by simp [Fin.rev_rev]) (fun _ _ ↦ Subsingleton.elim _ _) })
    (fun {d e} f ↦ by
      ext x i
      change OrderDual.toDual (x.obj ((f.unop.toOrderHom i.rev.rev).rev)) =
        OrderDual.toDual (x.obj (f.unop.toOrderHom i).rev)
      rw [Fin.rev_rev])

private theorem isCocartesianFibration_nerveMap_poset {P Q : Type 1}
    [PartialOrder P] [PartialOrder Q] (f : P →o Q) [f.dual.monotone.functor.IsFibered] :
    IsCocartesianFibration (nerveMap f.monotone.functor) := by
  change IsCartesianFibration (opFunctor.map (nerveMap f.monotone.functor))
  have hcomm : opFunctor.map (nerveMap f.monotone.functor) ≫ (nervePosetOpIso Q).hom =
      (nervePosetOpIso P).hom ≫ nerveMap f.dual.monotone.functor := by
    apply SSet.hom_ext; intro d; ext x i; rfl
  have hcomp : IsCartesianFibration ((nervePosetOpIso P).hom ≫ nerveMap f.dual.monotone.functor ≫
      (nervePosetOpIso Q).inv) :=
    isCartesianFibration_comp (isCartesianFibration_of_isIso _)
      (isCartesianFibration_comp (isCartesianFibration_nerveMap f.dual.monotone.functor)
        (isCartesianFibration_of_isIso _))
  have heq : (nervePosetOpIso P).hom ≫ nerveMap f.dual.monotone.functor ≫ (nervePosetOpIso Q).inv =
      opFunctor.map (nerveMap f.monotone.functor) := by
    rw [← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rwa [heq] at hcomp

private def strictFiberNervePosetIso {P Q : Type 1} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) (q : Q) :
    strictFiber (nerveMap f.monotone.functor) (nerveEquiv.symm q) ≅ nerve { p : P // f p = q } := by
  let incl : { p : P // f p = q } →o P := ⟨Subtype.val, fun _ _ h ↦ h⟩
  have hpb : IsPullback (nerveMap incl.monotone.functor)
      (stdSimplex.isTerminalObj₀.from (nerve { p : P // f p = q }))
      (nerveMap f.monotone.functor) (SSet.const (nerveEquiv.symm q)) := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by
      apply SSet.hom_ext; intro d; ext x i; exact (x.obj i).property)
      (fun (s : PullbackCone (nerveMap f.monotone.functor) (SSet.const (nerveEquiv.symm q))) ↦
        ({ app := fun d ↦ TypeCat.ofHom fun x ↦
            { obj := fun i ↦ ⟨(s.fst.app d x).obj i, by
                have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition d) x
                exact congrArg (fun z : ComposableArrows Q d.unop.len ↦ z.obj i) h⟩
              map := fun h ↦ homOfLE (leOfHom ((s.fst.app d x).map h))
              map_id := fun _ ↦ rfl
              map_comp := fun _ _ ↦ rfl }
           naturality := fun d e α ↦ by
            ext x i
            exact congrArg (fun z : ComposableArrows P e.unop.len ↦ z.obj i)
              (ConcreteCategory.congr_hom (s.fst.naturality α) x) } :
          s.pt ⟶ nerve { p : P // f p = q }))
      (fun _ ↦ by apply SSet.hom_ext; intro d; ext x i; rfl)
      (fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)
      (fun s m hm₁ _ ↦ by
        apply SSet.hom_ext; intro d; ext x i
        exact congrArg (fun z : ComposableArrows P d.unop.len ↦ z.obj i)
          (ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ d) x)))
  exact hpb.isoPullback.symm

private theorem isStronglyCartesian_of_poset {P Q : Type 1} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) {a b : P} (h : a ≤ b) {R : Q} (hR : R = f a)
    (g : R ⟶ f.monotone.functor.obj b)
    (huniv : ∀ (c : P), f c ≤ f a → c ≤ b → c ≤ a) :
    f.monotone.functor.IsStronglyCartesian g (homOfLE h) := by
  subst hR
  have hg : g = f.monotone.functor.map (homOfLE h) := Subsingleton.elim _ _
  rw [hg]
  refine ⟨fun {c} k φ' _ ↦ ?_⟩
  have hk : k = f.monotone.functor.map (homOfLE (huniv c (leOfHom k) (leOfHom φ'))) :=
    Subsingleton.elim _ _
  refine ⟨homOfLE (huniv c (leOfHom k) (leOfHom φ')),
    ⟨hk ▸ Functor.IsHomLift.map (p := f.monotone.functor) _, Subsingleton.elim _ _⟩,
    fun _ _ ↦ Subsingleton.elim _ _⟩

private def adjProj : ULift.{1} (Fin 3) →o ULift.{1} (Fin 2) where
  toFun x := ULift.up (if x.down = 0 then 0 else 1)
  monotone' := by
    rintro ⟨a⟩ ⟨b⟩ hab
    change (if a = 0 then (0 : Fin 2) else 1) ≤ (if b = 0 then 0 else 1)
    fin_cases a <;> fin_cases b <;> simp_all

private instance : adjProj.monotone.functor.IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun a R g ↦ ?_
  rcases a with ⟨a⟩; rcases R with ⟨r⟩
  have hle' : r ≤ (if a = 0 then (0 : Fin 2) else 1) := ULift.up_le.1 (leOfHom g)
  fin_cases r
  · refine ⟨ULift.up 0, homOfLE (Fin.zero_le a),
      isStronglyCartesian_of_poset adjProj (Fin.zero_le a) rfl g (fun ⟨c⟩ hfc _ ↦ ?_)⟩
    change (if c = 0 then (0 : Fin 2) else 1) ≤ 0 at hfc
    change c ≤ 0
    fin_cases c <;> simp_all
  · have ha : a ≠ 0 := by intro h0; subst h0; exact absurd hle' (by decide)
    have hR : ULift.up (1 : Fin 2) = adjProj (ULift.up a) :=
      ULift.ext (show (1 : Fin 2) = if a = 0 then 0 else 1 by simp [ha])
    exact ⟨ULift.up a, homOfLE le_rfl,
      isStronglyCartesian_of_poset adjProj le_rfl hR g (fun _ _ hcb ↦ hcb)⟩

private instance : adjProj.dual.monotone.functor.IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun a R g ↦ ?_
  rcases a with ⟨a⟩; rcases R with ⟨r⟩
  have hle' : (if a = 0 then (0 : Fin 2) else 1) ≤ r := ULift.up_le.1 (leOfHom g)
  fin_cases r
  · have ha : a = 0 := by
      by_contra hne
      have : (1 : Fin 2) ≤ 0 := by simp [hne] at hle'
      exact absurd this (by decide)
    subst ha
    exact ⟨OrderDual.toDual (ULift.up 0), homOfLE le_rfl,
      isStronglyCartesian_of_poset adjProj.dual le_rfl rfl g (fun _ _ hcb ↦ hcb)⟩
  · by_cases ha : a = 0
    · subst ha
      refine ⟨OrderDual.toDual (ULift.up 1), homOfLE (by decide : (0 : Fin 3) ≤ 1),
        isStronglyCartesian_of_poset adjProj.dual (by decide : (0 : Fin 3) ≤ 1) rfl g
          (fun ⟨c⟩ hfc _ ↦ ?_)⟩
      change (1 : Fin 2) ≤ if c = 0 then 0 else 1 at hfc
      change (1 : Fin 3) ≤ c
      fin_cases c <;> simp_all
    · have hR : OrderDual.toDual (ULift.up (1 : Fin 2)) = adjProj.dual (OrderDual.toDual (ULift.up a)) :=
        congrArg OrderDual.toDual (ULift.ext (show (1 : Fin 2) = if a = 0 then 0 else 1 by simp [ha]))
      exact ⟨OrderDual.toDual (ULift.up a), homOfLE le_rfl,
        isStronglyCartesian_of_poset adjProj.dual le_rfl hR g (fun _ _ hcb ↦ hcb)⟩

private def adjMap : nerve (ULift.{1} (Fin 3)) ⟶ nerve (ULift.{1} (Fin 2)) :=
  nerveMap adjProj.monotone.functor

private def nerveIsoOfOrderIso {P Q : Type 1} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    nerve P ≅ nerve Q where
  hom := nerveMap e.monotone.functor
  inv := nerveMap e.symm.monotone.functor
  hom_inv_id := by apply SSet.hom_ext; intro d; ext x i; exact e.symm_apply_apply (x.obj i)
  inv_hom_id := by apply SSet.hom_ext; intro d; ext x i; exact e.apply_symm_apply (x.obj i)

private theorem quasicategory_of_iso {A B : SSet.{1}} [hB : B.Quasicategory] (e : A ≅ B) :
    A.Quasicategory where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := hB.hornFilling' (σ₀ ≫ e.hom) h0 hn
    refine ⟨σ ≫ e.inv, ?_⟩
    rw [← Category.assoc, ← hσ, Category.assoc, e.hom_inv_id, Category.comp_id]

private theorem isPresentableFibration_adjMap :
    IsPresentableFibration.{0, 1} adjMap := by
  refine ⟨isCartesianFibration_nerveMap adjProj.monotone.functor,
    isCocartesianFibration_nerveMap_poset adjProj, fun s ↦ ?_⟩
  have hsEq : s = nerveEquiv.symm (nerveEquiv s) := (Equiv.symm_apply_apply _ _).symm
  rw [hsEq]
  rcases hq : nerveEquiv s with ⟨k⟩
  have hIso := strictFiberNervePosetIso adjProj (ULift.up k)
  let : (strictFiber adjMap (nerveEquiv.symm (ULift.up k))).Quasicategory :=
    quasicategory_of_iso hIso
  fin_cases k
  · let e : { p : ULift.{1} (Fin 3) // adjProj p = ULift.up 0 } ≃o ULift.{1} PUnit.{1} :=
      { toFun := fun _ ↦ ULift.up PUnit.unit
        invFun := fun _ ↦ ⟨ULift.up 0, rfl⟩
        left_inv := fun ⟨⟨x⟩, hx⟩ ↦ Subtype.ext (ULift.ext (by
          replace hx : (if x = 0 then (0 : Fin 2) else 1) = 0 := congrArg ULift.down hx
          fin_cases x <;> simp_all))
        right_inv := fun ⟨⟨⟩⟩ ↦ rfl
        map_rel_iff' := fun {a b} ↦ by
          rcases a with ⟨⟨a⟩, ha⟩; rcases b with ⟨⟨b⟩, hb⟩
          replace ha : (if a = 0 then (0 : Fin 2) else 1) = 0 := congrArg ULift.down ha
          replace hb : (if b = 0 then (0 : Fin 2) else 1) = 0 := congrArg ULift.down hb
          fin_cases a <;> fin_cases b <;> simp_all }
    exact (isPresentable_nerve_finiteCompleteLattice PUnit.{1}).of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (hIso ≪≫ nerveIsoOfOrderIso e).inv)
  · let e : { p : ULift.{1} (Fin 3) // adjProj p = ULift.up 1 } ≃o ULift.{1} Bool :=
      { toFun := fun ⟨⟨x⟩, _⟩ ↦ ULift.up (decide (x = 2))
        invFun := fun ⟨b⟩ ↦ ⟨ULift.up (if b then 2 else 1), by cases b <;> rfl⟩
        left_inv := fun ⟨⟨x⟩, hx⟩ ↦ Subtype.ext (ULift.ext (by
          replace hx : (if x = 0 then (0 : Fin 2) else 1) = 1 := congrArg ULift.down hx
          fin_cases x <;> simp_all))
        right_inv := fun ⟨b⟩ ↦ by cases b <;> rfl
        map_rel_iff' := fun {a b} ↦ by
          rcases a with ⟨⟨a⟩, ha⟩; rcases b with ⟨⟨b⟩, hb⟩
          replace ha : (if a = 0 then (0 : Fin 2) else 1) = 1 := congrArg ULift.down ha
          replace hb : (if b = 0 then (0 : Fin 2) else 1) = 1 := congrArg ULift.down hb
          fin_cases a <;> fin_cases b <;> simp_all }
    exact (isPresentable_nerve_finiteCompleteLattice Bool).of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (hIso ≪≫ nerveIsoOfOrderIso e).inv)

/-- **Moving Example 4 (unconditional HTT Proposition 5.5.3.13 & Corollary 5.5.3.14):**
Unconditionally:
1. `prL.{0}` admits all small limits and `prL.{0}.ι` preserves them;
2. for the non-constant presentable fibration `adjMap : nerve (ULift (Fin 3)) ⟶ nerve (ULift (Fin 2))`
   over the small base `nerve (ULift (Fin 2))`, both the canonical ∞-category of coCartesian
   sections `HigherToposTheory.cocartesianSections adjMap` and the full section category
   `sectionSpace adjMap (𝟙 _)` are presentable (and simultaneously `Ind_κ`-accessible and
   cocomplete), with pointwise colimit-preservation detection along
   `HigherToposTheory.cocartesianSectionsEvaluation adjMap`. -/
example :
    AdmitsSmallLimitsOfSize.{0, 2} (prL.{0} : SSet.{2}) ∧
    PreservesSmallLimitsOfSize.{0, 2} prL.{0}.ι ∧
    IsPresentableQuasicategory.{0, 1}
      (HigherToposTheory.cocartesianSections adjMap : SSet.{1}) ∧
    (IsIndAccessible.{0} (HigherToposTheory.cocartesianSections adjMap : SSet.{1}) ∧
      PresheafAmbient.AdmitsSmallColimits.{0, 1}
        (HigherToposTheory.cocartesianSections adjMap : SSet.{1})) ∧
    (∀ {Z : SSet.{1}} [Z.Quasicategory],
      IsPresentableQuasicategory.{0, 1} Z →
      ∀ f : Z ⟶ (HigherToposTheory.cocartesianSections adjMap : SSet.{1}),
        PreservesSmallColimits.{0, 1} f ↔
          ∀ s : (nerve (ULift.{1} (Fin 2))) _⦋0⦌,
            PreservesSmallColimits.{0, 1}
              (f ≫ HigherToposTheory.cocartesianSectionsEvaluation adjMap s)) ∧
    IsPresentableQuasicategory.{0, 1} (sectionSpace adjMap (𝟙 (nerve (ULift.{1} (Fin 2))))) := by
  have : FunctorToTypes.Small.{0} (nerve (ULift.{1} (Fin 2))) :=
    small_nerve_liftedPoset (Fin 2)
  have hCoc := isPresentableQuasicategory_cocartesianSections adjMap isPresentableFibration_adjMap
  exact ⟨admitsSmallLimitsOfSize_prL.{0},
    preservesSmallLimitsOfSize_prL_ι.{0},
    hCoc.2.1,
    isIndAccessible_and_admitsSmallColimits_cocartesianSections adjMap isPresentableFibration_adjMap,
    hCoc.2.2,
    (isPresentableQuasicategory_sectionSpace adjMap isPresentableFibration_adjMap).2⟩

/-! ### Negative controls: object exclusion and morphism exclusion -/

private abbrev emptySSet : SSet.{1} := ((⊥ : (Δ[0] : SSet.{1}).Subcomplex) : SSet.{1})

private theorem small_emptySSet : FunctorToTypes.Small.{0} emptySSet := fun _ ↦
  ⟨PEmpty.{1}, ⟨⟨fun x ↦ False.elim x.2, PEmpty.elim,
    fun x ↦ False.elim x.2, fun y ↦ PEmpty.elim y⟩⟩⟩

private instance : emptySSet.Quasicategory where
  hornFilling' n i σ₀ h0 _ :=
    False.elim (σ₀.app (op ⦋0⦌)
      ((horn.ι (n := n + 1) (i := i) (j := 0) (ne_of_lt h0)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))).2

private def topHom : ULift.{1} PUnit.{1} →o ULift.{1} Bool :=
  ⟨fun _ ↦ ULift.up true, fun _ _ _ ↦ le_rfl⟩

private abbrev topInclusion : nerve (ULift.{1} PUnit.{1}) ⟶ nerve (ULift.{1} Bool) :=
  nerveMap topHom.monotone.functor

/-- **Negative Control 1 (object exclusion from `Pr^L`):**
The empty simplicial set `emptySSet` is a quasicategory that admits no empty colimit (no initial
object), hence is NOT presentable. -/
example : ¬ IsPresentableQuasicategory.{0, 1} emptySSet := by
  intro hPres
  have : FunctorToTypes.Small.{0} emptySSet := small_emptySSet
  obtain ⟨c, _, _⟩ := hPres.2 (K := emptySSet) (𝟙 emptySSet)
  exact ((simplicialRightConePoint.app emptySSet ≫ c).app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 0)).2

/-- **Negative Control 2 (morphism exclusion from `Pr^L`):**
Both `nerve (ULift.{1} PUnit)` and `nerve (ULift.{1} Bool)` are presentable quasicategories, yet
`topInclusion : () ↦ true` fails to preserve the empty colimit (`true ≠ false`), so it does NOT
satisfy `PreservesSmallColimits.{0, 1}` (and does not lie in `Pr^L`). -/
example :
    IsPresentableQuasicategory.{0, 1} (nerve (ULift.{1} PUnit.{1})) ∧
    IsPresentableQuasicategory.{0, 1} (nerve (ULift.{1} Bool)) ∧
    ¬ PreservesSmallColimits.{0, 1} topInclusion := by
  refine ⟨isPresentable_nerve_finiteCompleteLattice PUnit.{1},
    isPresentable_nerve_finiteCompleteLattice Bool, fun hCol ↦ ?_⟩
  have : FunctorToTypes.Small.{0} emptySSet := small_emptySSet
  let pEmpty : emptySSet ⟶ nerve (ULift.{1} PUnit.{1}) :=
    SSet.Subcomplex.isInitialBot.to _
  let pt : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1} PUnit.{1}) :=
    SSet.const (nerveEquiv.symm (ULift.up PUnit.unit))
  let c : simplicialRightCone emptySSet ⟶ nerve (ULift.{1} PUnit.{1}) :=
    (nervePosetJoinHomEquiv emptySSet (Δ[0] : SSet.{1}) (ULift.{1} PUnit.{1})).symm
      ⟨(pEmpty, pt), fun y _ ↦ False.elim y.2⟩
  have hColC : IsColimitDiagram c :=
    (isColimitDiagram_nerve_iff c).2
      ⟨fun _ _ ↦ le_of_eq (Subsingleton.elim _ _), fun _ _ ↦ le_of_eq (Subsingleton.elim _ _)⟩
  have hColImg : IsColimitDiagram (c ≫ topInclusion) := hCol c hColC
  have hLub := (isColimitDiagram_nerve_iff (c ≫ topInclusion)).1 hColImg
  have hFalseUb : ULift.up false ∈ upperBounds
      (Set.range (posetNerveEval (simplicialRightConeDiagram.app emptySSet ≫ c ≫ topInclusion))) := by
    rintro _ ⟨y, rfl⟩
    exact False.elim y.2
  have hLe : posetNerveEval (simplicialRightConePoint.app emptySSet ≫ c ≫ topInclusion)
      (stdSimplex.obj₀Equiv.symm 0) ≤ ULift.up false := hLub.2 hFalseUb
  have hPtVal : posetNerveEval (simplicialRightConePoint.app emptySSet ≫ c ≫ topInclusion)
      (stdSimplex.obj₀Equiv.symm 0) = ULift.up true := by
    change posetNerveEval ((simplicialJoinInr emptySSet (Δ[0] : SSet.{1}) ≫ c) ≫ topInclusion)
      (stdSimplex.obj₀Equiv.symm 0) = ULift.up true
    rw [nervePosetJoinHomEquiv_symm_inr]
    rfl
  rw [hPtVal] at hLe
  exact Bool.noConfusion (le_antisymm hLe (by decide : false ≤ true))

end

end HigherToposTheory.Examples.PrLLimits

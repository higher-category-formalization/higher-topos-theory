module

import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.LTopProducts
import HigherToposTheory.Chapter6.ToposHomotopyPullbacks
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Examples and negative controls for small descent in homotopy pullbacks of ∞-topoi

This file exercises the exported theorems of
`HigherToposTheory.Chapter6.ToposHomotopyPullbacks` (toward HTT Proposition 6.3.2.2) on concrete
non-constant witnesses, a satisfiability witness for the general universe-polymorphic interface,
and two sharp negative controls:

1. **Non-constant moving ∞-topos pullback witness (Book objects):**
   Using the three distinct presheaf ∞-topoi `P₀ = P(Δ⁰)`, `P₁ = P(Δ¹)`, and `P₂ = P(Δ²)`, we form
   the non-constant binary products `Prod01 = P₀ × P₁` and `Prod02 = P₀ × P₂` with projections
   `p : Prod01 ⟶ P₀` (a categorical fibration and `LTop`-morphism) and `q : Prod02 ⟶ P₀` (an
   `LTop`-morphism). On the strict homotopy pullback `pullback p q`, we invoke
   `admitsSmallColimits_pullback_topos`, `admitsFiniteLimits_pullback_topos`,
   `isCartesianFibration_arrowEndpoint_pullback_topos`,
   `isCartesianTransformation_iff_of_joyalHomotopyCartesian_topos`,
   `isColimitDiagram_iff_isCartesianTransformation_pullback_topos` (small descent / Giraud (2)),
   `hasSmallUniversalColimits_pullback_topos`, `hasCartesianArrowPushouts_pullback_topos`, and
   `hasDisjointCoproducts_pullback_topos`.
2. **Satisfiability witness for the general universe-polymorphic adapter:**
   Instantiates `isCartesianTransformation_iff_of_joyalHomotopyCartesian` and
   `isColimitDiagram_iff_isCartesianTransformation_of_joyalHomotopyCartesian` directly on the same
   non-constant square at the moving diagram shape `K = Λ[2, 0]` (pushout shape).
3. **Book-level simplicial negative control (dropping `IsInfinityTopos` / descent on `X, B`):**
   On `N = nerve (ULift.{1} Bool)`, the trivial square `𝟙 N` pulled back along `𝟙 N` is a Joyal
   homotopy Cartesian square whose legs are categorical fibrations and `LTop`-morphisms, yet
   `¬ DisjointCoproductPullback.HasDisjointCoproducts N` (via
   `ZeroToposDisjointCoproducts.eq_of_isLeast_of_hasDisjointCoproducts_nerve`), showing that the
   ∞-topos / descent hypotheses on `X` and `B` cannot be dropped.
4. **Ordinary-category negative control (dropping left exactness of one cocontinuous leg):**
   Adapted from `Yonoha`'s verified ordinary iso-comma graph control on Hub
   [#3947](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3947#issuecomment-8030507636):
   for `F(X) = Bool × X` on `Type u`, `F` is a left adjoint (preserving all colimits) that fails
   to preserve the terminal object `PUnit`. In the ordinary iso-comma pullback `Graph F` of `F`
   along `𝟭 (Type u)`, `first F` is an equivalence (preserving all limits and colimits) while
   `second F` preserves colimits yet fails to preserve the terminal object. This is an
   ordinary-category control on `Type u` (not a simplicial ∞-topos assertion), illustrating why
   the left-exactness hypothesis cannot be omitted on either leg.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

/-! ### 1. Non-constant moving ∞-topos pullback witness -/

private theorem adjunction_of_iso {X Y : SSet.{1}} [Y.Quasicategory] (e : X ≅ Y) :
    IsQuasicategoryLeftAdjoint e.hom e.inv := by
  let : InnerFibration e.hom := (isCartesianFibration_of_isIso e.hom).innerFibration
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration e.hom
  exact isQuasicategoryLeftAdjoint_section_trivial
    (trivialKanFibrations.of_isIso e.inv) e.hom e.hom_inv_id

private theorem leftExact_of_iso {X Y : SSet.{1}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) [IsIso f] : IsLeftExact f := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op _ _).2
    (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map f))

private theorem isInfinityTopos_printedPresheaves (C : SSet.{0}) [C.Quasicategory] :
    IsInfinityTopos.{0, 1} (printedPresheaves C) := by
  let P : SSet.{1} := printedPresheaves C
  let e : PresheafAmbient.presheaves.{0, 1} C ≅ P := uliftFunctorSelfIso.{1} P
  refine ⟨C, inferInstance, e.hom, e.inv, adjunction_of_iso e, ?_,
    leftExact_of_iso e.hom, Cardinal.aleph0, ?_⟩
  · exact ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1
  · rw [e.hom_inv_id]
    refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
    · intro K _ _ d
      obtain ⟨c, hc, hCol⟩ := exists_colimitDiagram_functorSpaces (d ≫ e.hom)
      change simplicialRightCone K ⟶ P at c
      change simplicialRightConeDiagram.app K ≫ c = d ≫ e.hom at hc
      refine ⟨c ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c).2 hCol⟩
      rw [← Category.assoc, hc, Category.assoc, e.hom_inv_id, Category.comp_id]
    · intro K _ _ c hc
      exact (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc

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

private theorem family01_topos (i : Fin 2) : IsInfinityTopos.{0, 1} (family01 i) := by
  fin_cases i
  · exact isInfinityTopos_printedPresheaves (Δ[0] : SSet.{0})
  · exact isInfinityTopos_printedPresheaves (Δ[1] : SSet.{0})

private theorem family02_topos (i : Fin 2) : IsInfinityTopos.{0, 1} (family02 i) := by
  fin_cases i
  · exact isInfinityTopos_printedPresheaves (Δ[0] : SSet.{0})
  · exact isInfinityTopos_printedPresheaves (Δ[2] : SSet.{0})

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

/-- **Moving Example 1 (HTT Proposition 6.3.2.2 small-descent adapter & Giraud axioms):**
For the non-constant projections `p : P(Δ⁰) × P(Δ¹) ⟶ P(Δ⁰)` and `q : P(Δ⁰) × P(Δ²) ⟶ P(Δ⁰)`
between distinct presheaf ∞-topoi, the strict homotopy pullback `pullback p q` admits all small
colimits and finite limits, has a Cartesian target-evaluation fibration, detects Cartesian
transformations jointly along its projections, satisfies small colimit descent (Giraud (2)), and
has universal small colimits, Cartesian arrow pushouts, and disjoint coproducts. -/
example :
    let p : Prod01 ⟶ P0 := Pi.π (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 0)
    let q : Prod02 ⟶ P0 := Pi.π (fun j : ULift.{1} (Fin 2) ↦ family02 j.down) (ULift.up 0)
    PresheafAmbient.AdmitsSmallColimits.{0} (pullback p q) ∧
    (∀ (K : SSet.{1}) [SSet.Finite K] (d : K ⟶ pullback p q),
      ∃ c : simplicialLeftCone K ⟶ pullback p q,
        simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram c) ∧
    IsCartesianFibration (arrowEndpoint (pullback p q) 1) ∧
    (∀ (A : SSet.{1}) (α : A ⟶ (ihom (Δ[1] : SSet.{1})).obj (pullback p q)),
      IsCartesianTransformation α ↔
        IsCartesianTransformation (α ≫ (ihom (Δ[1] : SSet.{1})).map (pullback.fst p q)) ∧
        IsCartesianTransformation (α ≫ (ihom (Δ[1] : SSet.{1})).map (pullback.snd p q))) ∧
    (∀ (K : SSet.{1}) [FunctorToTypes.Small.{0} K]
      (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{1})).obj (pullback p q)),
      IsColimitDiagram (α ≫ arrowEndpoint (pullback p q) 1) →
      IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
      (IsColimitDiagram (α ≫ arrowEndpoint (pullback p q) 0) ↔ IsCartesianTransformation α)) ∧
    HasSmallUniversalColimits.{1, 0} (pullback p q) ∧
    HasCartesianArrowPushouts (pullback p q) ∧
    DisjointCoproductPullback.HasDisjointCoproducts (pullback p q) := by
  intro p q
  let : Prod01.Quasicategory :=
    quasicategory_pi_of_factors (fun j ↦ family01_quasicategory j.down)
  let : Prod02.Quasicategory :=
    quasicategory_pi_of_factors (fun j ↦ family02_quasicategory j.down)
  have hp : SSet.categoricalFibrations p :=
    pi_proj_zero_categoricalFibration (fun j ↦ family01_quasicategory j.down)
  let : (pullback p q).Quasicategory := quasicategory_pullback_of_categoricalFibration p q hp
  have hXTop : IsInfinityTopos.{0, 1} Prod01 :=
    isInfinityTopos_pi (X := fun j : ULift.{1} (Fin 2) ↦ family01 j.down)
      (fun j ↦ family01_topos j.down)
  have hBTop : IsInfinityTopos.{0, 1} Prod02 :=
    isInfinityTopos_pi (X := fun j : ULift.{1} (Fin 2) ↦ family02 j.down)
      (fun j ↦ family02_topos j.down)
  have hpL : IsLTopMorphism.{0} p :=
    isLTopMorphism_pi_proj (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 0)
  have hqL : IsLTopMorphism.{0} q :=
    isLTopMorphism_pi_proj (fun j : ULift.{1} (Fin 2) ↦ family02 j.down) (ULift.up 0)
  have sq := isJoyalHomotopyCartesian_pullback_of_categoricalFibration p q hp
  exact ⟨admitsSmallColimits_pullback_topos p q hp hXTop hBTop hpL hqL,
    fun K _ ↦ admitsFiniteLimits_pullback_topos p q hp hXTop hBTop hpL hqL K,
    isCartesianFibration_arrowEndpoint_pullback_topos p q hp hXTop hBTop hpL hqL,
    fun _ α ↦ isCartesianTransformation_iff_of_joyalHomotopyCartesian_topos sq hXTop hBTop hpL hqL α,
    fun K _ α hT hB ↦
      isColimitDiagram_iff_isCartesianTransformation_pullback_topos
        p q hp hXTop hBTop hpL hqL K α hT hB,
    hasSmallUniversalColimits_pullback_topos p q hp hXTop hBTop hpL hqL,
    hasCartesianArrowPushouts_pullback_topos p q hp hXTop hBTop hpL hqL,
    hasDisjointCoproducts_pullback_topos p q hp hXTop hBTop hpL hqL⟩

/-! ### 2. Satisfiability witness for the general universe-polymorphic adapter -/

/-- **Moving Example 2 (General adapter at pushout shape `K = Λ[2, 0]`):**
Directly exercises the general universe-polymorphic theorem
`isColimitDiagram_iff_isCartesianTransformation_of_joyalHomotopyCartesian` on `Prod01 ×_{P0} Prod02`
at the non-discrete pushout shape `Λ[2, 0]`. -/
example :
    let p : Prod01 ⟶ P0 := Pi.π (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 0)
    let q : Prod02 ⟶ P0 := Pi.π (fun j : ULift.{1} (Fin 2) ↦ family02 j.down) (ULift.up 0)
    ∀ (α : simplicialRightCone (Λ[2, 0] : SSet.{1}) ⟶
        (ihom (Δ[1] : SSet.{1})).obj (pullback p q)),
      IsColimitDiagram (α ≫ arrowEndpoint (pullback p q) 1) →
      IsCartesianTransformation (simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{1}) ≫ α) →
      (IsColimitDiagram (α ≫ arrowEndpoint (pullback p q) 0) ↔ IsCartesianTransformation α) := by
  intro p q α hTarget hBase
  let : Prod01.Quasicategory :=
    quasicategory_pi_of_factors (fun j ↦ family01_quasicategory j.down)
  let : Prod02.Quasicategory :=
    quasicategory_pi_of_factors (fun j ↦ family02_quasicategory j.down)
  have hp : SSet.categoricalFibrations p :=
    pi_proj_zero_categoricalFibration (fun j ↦ family01_quasicategory j.down)
  let : (pullback p q).Quasicategory := quasicategory_pullback_of_categoricalFibration p q hp
  have hXTop : IsInfinityTopos.{0, 1} Prod01 :=
    isInfinityTopos_pi (X := fun j : ULift.{1} (Fin 2) ↦ family01 j.down)
      (fun j ↦ family01_topos j.down)
  have hBTop : IsInfinityTopos.{0, 1} Prod02 :=
    isInfinityTopos_pi (X := fun j : ULift.{1} (Fin 2) ↦ family02 j.down)
      (fun j ↦ family02_topos j.down)
  have hpL : IsLTopMorphism.{0} p :=
    isLTopMorphism_pi_proj (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 0)
  have hqL : IsLTopMorphism.{0} q :=
    isLTopMorphism_pi_proj (fun j : ULift.{1} (Fin 2) ↦ family02 j.down) (ULift.up 0)
  let : FunctorToTypes.Small.{0} (Λ[2, 0] : SSet.{1}) := fun _ ↦ inferInstance
  let : FunctorToTypes.Small.{0} (Λ[2, 2] : SSet.{1}) := fun _ ↦ inferInstance
  exact isColimitDiagram_iff_isCartesianTransformation_of_joyalHomotopyCartesian
    (isJoyalHomotopyCartesian_pullback_of_categoricalFibration p q hp)
    (admitsSmallColimitsOfSize_of_isInfinityTopos hXTop (Λ[2, 0] : SSet.{1}))
    (admitsSmallColimitsOfSize_of_isInfinityTopos hBTop (Λ[2, 0] : SSet.{1}))
    (fun c hc ↦ hpL.1 c hc) (fun c hc ↦ hqL.1 c hc)
    (admitsSmallLimitsOfSize_of_isInfinityTopos hXTop (Λ[2, 2] : SSet.{1}))
    (admitsSmallLimitsOfSize_of_isInfinityTopos hBTop (Λ[2, 2] : SSet.{1}))
    (fun c hc ↦ hpL.2 (Λ[2, 2] : SSet.{1}) c hc) (fun c hc ↦ hqL.2 (Λ[2, 2] : SSet.{1}) c hc)
    (fun αX hqX hKX ↦ hXTop.isColimitDiagram_iff_isCartesianTransformation hqX hKX)
    (fun αB hqB hKB ↦ hBTop.isColimitDiagram_iff_isCartesianTransformation hqB hKB)
    α hTarget hBase

/-! ### 3. Book-level simplicial negative control: dropping `IsInfinityTopos` on `X, B` -/

/-- **Negative Control 1 (Book-level simplicial control):**
On the nontrivial poset nerve `N = nerve (ULift.{1} Bool)`, the identity square is Joyal homotopy
Cartesian with both legs `𝟙 N` categorical fibrations and `LTop`-morphisms, yet `N` fails
`DisjointCoproductPullback.HasDisjointCoproducts`. Thus the `IsInfinityTopos` / descent hypotheses
on `X` and `B` in `hasDisjointCoproducts_of_joyalHomotopyCartesian_topos` cannot be dropped. -/
example :
    let N : SSet.{1} := nerve (ULift.{1} Bool)
    IsJoyalHomotopyCartesian (𝟙 N) (𝟙 N) (𝟙 N) (𝟙 N) ∧
    SSet.categoricalFibrations (𝟙 N) ∧
    IsLTopMorphism.{0} (𝟙 N) ∧
    ¬ DisjointCoproductPullback.HasDisjointCoproducts N := by
  intro N
  have hFib : SSet.categoricalFibrations (𝟙 N) :=
    (categoricalFibrations_iff_quasicategoryIsofibrations (𝟙 N)).2
      (quasicategoryIsofibrations.of_isIso (𝟙 N))
  have hCart : IsJoyalHomotopyCartesian (𝟙 N) (𝟙 N) (𝟙 N) (𝟙 N) := by
    refine ⟨⟨rfl⟩, N, N, inferInstance, 𝟙 N, 𝟙 N, 𝟙 N, 𝟙 N,
      Category.id_comp _, Category.id_comp _, hFib,
      SSet.categoricalEquivalences.id_mem N, SSet.categoricalEquivalences.id_mem N, ?_⟩
    have hIso : IsIso (joyalPullbackGap ⟨(rfl : 𝟙 N ≫ 𝟙 N = 𝟙 N ≫ 𝟙 N)⟩ (𝟙 N) (𝟙 N)
        (Category.id_comp _) (Category.id_comp _)) := by
      refine ⟨⟨pullback.fst (𝟙 N) (𝟙 N), ?_, ?_⟩⟩
      · rw [joyalPullbackGap_fst, Category.comp_id]
      · apply pullback.hom_ext
        · rw [Category.assoc, joyalPullbackGap_fst, Category.comp_id, Category.id_comp,
            Category.comp_id]
        · rw [Category.assoc, joyalPullbackGap_snd, Category.comp_id, Category.id_comp]
          simpa only [Category.comp_id] using pullback.condition (f := 𝟙 N) (g := 𝟙 N)
    exact SSet.categoricalEquivalences.of_isIso _
  have hNotDisj : ¬ DisjointCoproductPullback.HasDisjointCoproducts N := by
    intro hDis
    have hLeast : ∀ a : ULift.{1} Bool, ULift.up false ≤ a := by
      rintro ⟨b⟩; cases b <;> exact ULift.up_le.2 (by decide)
    have hEqBool : (ULift.up true : ULift.{1} Bool) = ULift.up false :=
      ZeroToposDisjointCoproducts.eq_of_isLeast_of_hasDisjointCoproducts_nerve
        hLeast hDis (ULift.up true)
    exact Bool.false_ne_true (congrArg ULift.down hEqBool).symm
  exact ⟨hCart, hFib, isLTopMorphism_id N, hNotDisj⟩

/-! ### 4. Ordinary-category negative control (adapted from `Yonoha`, Hub #3947) -/

/-! Ordinary iso-comma pullback negative control adapted from `Yonoha`'s verified script on Hub
[#3947](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3947#issuecomment-8030507636).
This is a 1-categorical control on `Type u` (not an `∞`-topos assertion in `SSet`):
`twoTimes X = Bool × X` preserves all colimits (left adjoint to `powers`) but fails to preserve the
terminal object `PUnit`. In the iso-comma pullback `Graph twoTimes` along `𝟭 (Type u)`,
`first twoTimes` is an equivalence (preserving all limits and colimits) and `second twoTimes`
preserves colimits, yet `second twoTimes` fails to preserve the terminal object, illustrating why
left exactness cannot be omitted on either leg of HTT Proposition 6.3.2.2. -/
namespace OrdinaryIsoCommaControl

universe w

private def twoTimes : Type w ⥤ Type w where
  obj X := Bool × X
  map f := TypeCat.ofHom (fun x ↦ (x.1, f x.2))

private def powers : Type w ⥤ Type w where
  obj Y := Bool → Y
  map f := TypeCat.ofHom (fun g b ↦ f (g b))

private def twoTimesAdj : twoTimes.{w} ⊣ powers.{w} :=
  Adjunction.mkOfHomEquiv {
    homEquiv X Y := {
      toFun := fun f ↦ TypeCat.ofHom (fun x b ↦ f (b, x))
      invFun := fun g ↦ TypeCat.ofHom (fun x ↦ g x.2 x.1)
      left_inv := by intro f; ext x; cases x; rfl
      right_inv := by intro g; ext x; rfl }
    homEquiv_naturality_left_symm := by intros; rfl
    homEquiv_naturality_right := by intros; rfl }

private theorem twoTimesColimits : PreservesColimits twoTimes.{w} :=
  twoTimesAdj.leftAdjoint_preservesColimits

private theorem twoTimesNotTerminal :
    ¬ Nonempty (IsTerminal (twoTimes.{w}.obj (PUnit : Type w))) := by
  rintro ⟨h⟩
  let f : (PUnit : Type w) ⟶ twoTimes.{w}.obj PUnit :=
    TypeCat.ofHom (fun _ ↦ (false, PUnit.unit))
  let g : (PUnit : Type w) ⟶ twoTimes.{w}.obj PUnit :=
    TypeCat.ofHom (fun _ ↦ (true, PUnit.unit))
  have hf : f = g := h.hom_ext f g
  have hh := congrArg (fun k : (PUnit : Type w) ⟶ twoTimes.{w}.obj PUnit ↦ (k PUnit.unit).1) hf
  exact Bool.false_ne_true hh

private def isoGraphProp (F : Type w ⥤ Type w) : ObjectProperty (Comma F (𝟭 (Type w))) :=
  fun X ↦ IsIso X.hom

private abbrev Graph (F : Type w ⥤ Type w) := (isoGraphProp F).FullSubcategory

private def first (F : Type w ⥤ Type w) : Graph F ⥤ Type w :=
  (isoGraphProp F).ι ⋙ Comma.fst F (𝟭 _)

private def second (F : Type w ⥤ Type w) : Graph F ⥤ Type w :=
  (isoGraphProp F).ι ⋙ Comma.snd F (𝟭 _)

private def sectionFunctor (F : Type w ⥤ Type w) : Type w ⥤ Graph F where
  obj X := ⟨⟨X, F.obj X, 𝟙 _⟩, inferInstanceAs (IsIso (𝟙 (F.obj X)))⟩
  map f := ObjectProperty.homMk { left := f, right := F.map f, w := by simp }

private theorem section_first (F : Type w ⥤ Type w) :
    sectionFunctor F ⋙ first F = 𝟭 (Type w) := rfl

private def graphPointIso (F : Type w ⥤ Type w) (X : Graph F) :
    X ≅ (sectionFunctor F).obj ((first F).obj X) := by
  let : IsIso X.obj.hom := X.property
  apply (isoGraphProp F).isoMk
  exact Comma.isoMk (Iso.refl _) (asIso X.obj.hom).symm (by
    change F.map (𝟙 X.obj.left) ≫ 𝟙 _ = X.obj.hom ≫ inv X.obj.hom
    simp)

private def graphUnit (F : Type w ⥤ Type w) :
    𝟭 (Graph F) ≅ first F ⋙ sectionFunctor F :=
  NatIso.ofComponents (graphPointIso F) (by
    intro X Y f
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext
    · change f.hom.left ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.left
      simp
    · let : IsIso X.obj.hom := X.property
      let : IsIso Y.obj.hom := Y.property
      change f.hom.right ≫ inv Y.obj.hom = inv X.obj.hom ≫ F.map f.hom.left
      apply (cancel_mono Y.obj.hom).1
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      have hw : F.map f.hom.left ≫ Y.obj.hom = X.obj.hom ≫ f.hom.right := f.hom.w
      rw [hw]
      simp)

private def graphEquiv (F : Type w ⥤ Type w) : Graph F ≌ Type w :=
  CategoryTheory.Equivalence.mk (first F) (sectionFunctor F) (graphUnit F)
    (eqToIso (section_first F))

private def graphComparison (F : Type w ⥤ Type w) : first F ⋙ F ≅ second F :=
  NatIso.ofComponents (fun X ↦ by
    change F.obj X.obj.left ≅ X.obj.right
    let : IsIso X.obj.hom := X.property
    exact asIso X.obj.hom) (fun f ↦ f.hom.w)

/-- **Negative Control 2 (Ordinary iso-comma graph control, `Yonoha`, Hub #3947):**
With `F(X) = Bool × X`, `first F` preserves limits and colimits, `second F` preserves colimits,
the identity `𝟭 (Graph F)` preserves limits and colimits, yet `second F` fails to preserve the
empty (terminal) limit — whereas for `F = 𝟭 (Type w)` both projections preserve all limits and
colimits. -/
example :
    PreservesColimits twoTimes.{w} ∧
    PreservesLimits (first twoTimes.{w}) ∧
    PreservesColimits (first twoTimes.{w}) ∧
    PreservesColimits (second twoTimes.{w}) ∧
    ¬ PreservesLimit (Functor.empty.{0} (Graph twoTimes.{w})) (second twoTimes.{w}) ∧
    PreservesLimits (second (𝟭 (Type w))) ∧
    PreservesColimits (second (𝟭 (Type w))) := by
  have hFstLim (F : Type w ⥤ Type w) : PreservesLimits (first F) := by
    change PreservesLimits (graphEquiv F).functor; infer_instance
  have hFstCol (F : Type w ⥤ Type w) : PreservesColimits (first F) := by
    change PreservesColimits (graphEquiv F).functor; infer_instance
  have hSndCol : PreservesColimits (second twoTimes.{w}) := by
    let : PreservesColimits (first twoTimes.{w}) := hFstCol twoTimes.{w}
    let : PreservesColimits twoTimes.{w} := twoTimesColimits
    exact preservesColimits_of_natIso (graphComparison twoTimes.{w})
  have hSndNotTerm :
      ¬ PreservesLimit (Functor.empty.{0} (Graph twoTimes.{w})) (second twoTimes.{w}) := by
    intro h
    let : PreservesLimit (Functor.empty.{0} (Graph twoTimes.{w})) (second twoTimes.{w}) := h
    have hTerm : IsTerminal ((sectionFunctor twoTimes.{w}).obj (PUnit : Type w)) := by
      change IsTerminal ((graphEquiv twoTimes.{w}).inverse.obj (PUnit : Type w))
      exact IsTerminal.isTerminalObj (graphEquiv twoTimes.{w}).inverse (PUnit : Type w)
        Types.isTerminalPUnit
    exact twoTimesNotTerminal.{w} ⟨IsTerminal.isTerminalObj (second twoTimes.{w}) _ hTerm⟩
  have hPosLim : PreservesLimits (second (𝟭 (Type w))) := by
    let : PreservesLimits (first (𝟭 (Type w))) := hFstLim (𝟭 (Type w))
    exact preservesLimits_of_natIso (graphComparison (𝟭 (Type w)))
  have hPosCol : PreservesColimits (second (𝟭 (Type w))) := by
    let : PreservesColimits (first (𝟭 (Type w))) := hFstCol (𝟭 (Type w))
    exact preservesColimits_of_natIso (graphComparison (𝟭 (Type w)))
  exact ⟨twoTimesColimits, hFstLim twoTimes.{w}, hFstCol twoTimes.{w},
    hSndCol, hSndNotTerm, hPosLim, hPosCol⟩

end OrdinaryIsoCommaControl

end

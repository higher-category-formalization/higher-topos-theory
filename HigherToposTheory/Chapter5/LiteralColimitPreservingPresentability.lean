module

public import HigherToposTheory.Chapter5.AccessibleSubcategoryIntersections
public import HigherToposTheory.Chapter5.ColimitDiagramRestriction
public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
public import HigherToposTheory.Chapter5.ColimitPreservingFunctorPresentability
public import HigherToposTheory.Chapter5.IndKanExtension
public import HigherToposTheory.Chapter6.LiteralAccessibility

import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AccessibleFunctorCategories
import HigherToposTheory.Chapter5.AccessibleProducts
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import HigherToposTheory.Chapter5.FreeCocompletionCriterion
import HigherToposTheory.Chapter5.IndSmallColimitCocompletion
import HigherToposTheory.Chapter5.KappaClosedIdempotentComplete
import HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter5.OppositeFunctorHomotopies
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.PresheafUniversalProperty
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter5.SiftedColimitProducts
import HigherToposTheory.Chapter6.AccessibleDiagramCategories
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import all HigherToposTheory.Chapter5.ContinuousFunctorLimits
import all HigherToposTheory.Chapter5.FreeCocompletionCriterion
import all HigherToposTheory.Chapter5.IndFinitePosetDiagrams
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter5.PresheafPresentability
import all HigherToposTheory.Chapter5.SiftedColimitProducts
import all HigherToposTheory.Chapter7.FilteredDiagonalBaseChange

/-!
# Literal `Ind_κ` presentability for `Fun^L(C, D)` and colimit-preserving bifunctors

Continuation of [HTT Proposition 5.5.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=486)
(April 9, 2017, printed p. 468) and
[HTT Remark 5.5.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=487)
(April 9, 2017, printed p. 469) in `SSet.{u + 1}` using literal `Ind_κ` accessibility
(`IsIndKappaAccessible`, `IsIndAccessible`, HTT Definitions 5.4.2.1 & 5.5.0.1 via
`HigherToposTheory.Chapter6.LiteralAccessibility`).

## Main results

All declarations are scoped under `HigherToposTheory.LiteralColimitPreservingPresentability`:

1. **Unification and literal `Ind_κ` lifts**:
   - `colimitPreservingFunctors_eq_funL`: strict equality between
     `ColimitPreservingFunctorPresentability.colimitPreservingFunctors` and
     `ColimitPreservingBifunctors.funL`.
   - `isPresentableQuasicategory_colimitPreservingFunctors_iff_isIndAccessible`,
     `isLocallySmallQuasicategory_colimitPreservingFunctors_of_isIndAccessible`,
     `isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors_of_isIndAccessible`:
     literal `IsIndAccessible` formulations of the unconditional colimit and local-smallness parts
     of HTT Proposition 5.5.3.8.
   - `factors_and_preservesSmallColimits_iff_of_isIndPresentable`,
     `funLCurryingIso_of_isIndPresentable`,
     `categoricalEquivalences_funLCurryingIso_of_isIndPresentable`: HTT Remark 5.5.3.9 formulated
     directly with literal `IsIndAccessible ∧ AdmitsSmallColimits`.
2. **Accessible presheaf localization & unconditional `Fun(K, D)` / `Fun^L(P(A), D)` presentability**:
   - `exists_accessibleLocalization_printedPresheaves_of_isKappaClosed` and
     `exists_accessibleLocalization_printedPresheaves_of_isIndPresentable`: every `Ind_κ(B)` for
     small `κ`-closed `B` — and hence every presentable `D : SSet.{u + 1}` — is an accessible
     localization of `printedPresheaves B` (via HTT Corollary 5.2.6.5 and Yoneda restriction).
   - `isIndAccessible_and_admitsSmallColimits_functorQuasicategory_of_small`: for every `u`-small
     simplicial set `K : SSet.{u + 1}` and every presentable `D : SSet.{u + 1}`, `Fun(K, D)` is
     unconditionally presentable in the literal `Ind_κ` sense.
   - `categoricalEquivalences_printedYonedaRestriction_colimitPreservingFunctors`,
     `isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors_printedPresheaves`,
     `isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors_spaces`, and
     `isIndAccessible_and_admitsSmallColimits_funLL_printedPresheaves`: **unconditional** literal
     presentability of `Fun^L(P(A), D)` (and `Fun^L(S, D)`, and internal-hom closure
     `Fun^L(P(A'), Fun^L(P(A), D)) ≅ Fun^{L,L}(P(A) × P(A'), D)`) for arbitrary small simplicial
     sets `A, A' : SSet.{u}` and every presentable `D : SSet.{u + 1}`.
3. **Unconditional compact-generator reduction (discharging HTT 5.3.5.10 & 5.5.1.9)**:
   - `exists_kappaClosed_smallModel_and_funLEquivalence`: for every `κ`-accessible presentable
     `C : SSet.{u + 1}` and every quasicategory `D : SSet.{u + 1}` admitting `u`-small colimits,
     there exist a small `κ`-closed quasicategory `S : SSet.{u}` and a categorical equivalence
     `Fun^L(C, D) ≃ Fun^{κ-rex}(ulift(S), D)`.
4. **General HTT Proposition 5.5.3.8 & Remark 5.5.3.9 assembly modulo only HTT Proposition 5.4.6.6**:
   - `categoricalEquivalences_colimitDiagramRestriction`: for any `K` and target `D` admitting
     colimits of shape `K`, `colimitDiagramRestriction K D : colimitDiagrams K D ⟶ Fun(K, D)` is a
     categorical equivalence.
   - `isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors_of_joyalPullback` and
     `isIndAccessible_and_admitsSmallColimits_funLL_of_joyalPullback`: for arbitrary presentable
     `C, C', D : SSet.{u + 1}`, assuming only `AccessibleJoyalPullbackStatement.{u, u + 1}`
     (HTT Proposition 5.4.6.6), `Fun^L(C, D)`, `Fun^L(C', Fun^L(C, D))`, and
     `Fun^{L,L}(C × C', D)` are presentable in the literal `Ind_κ` sense.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open HigherToposTheory.ColimitPreservingFunctorPresentability
open HigherToposTheory.ColimitPreservingBifunctors
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Simplicial

universe u v

namespace HigherToposTheory.LiteralColimitPreservingPresentability

noncomputable section

/-! ### Section 1: Unification of `Fun^L` and literal `Ind_κ` formulations -/

/-- The full subcategory `Fun^L(C, D)` defined in `ColimitPreservingFunctorPresentability` is
strictly equal to `ColimitPreservingBifunctors.funL`. -/
theorem colimitPreservingFunctors_eq_funL (C D : SSet.{v}) :
    colimitPreservingFunctors.{u, v} C D = funL.{u, v} C D := by
  unfold colimitPreservingFunctors colimitPreservingProperty funL functorsPreservingColimits
  refine congrArg (fullSubcategory _) (funext fun x ↦ propext ?_)
  exact preservesSmallColimits_iff_indexedBy.{u, v} _

/-- For a quasicategory `D : SSet.{u + 1}` admitting `u`-small colimits, `Fun^L(C, D)` is
presentable (in the compact-generation sense) if and only if it is accessible in the literal
`Ind_κ` sense of HTT Definition 5.4.2.1. -/
theorem isPresentableQuasicategory_colimitPreservingFunctors_iff_isIndAccessible
    (C : SSet.{u + 1}) {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : AdmitsSmallColimits.{u, u + 1} D) :
    IsPresentableQuasicategory.{u, u + 1}
        (colimitPreservingFunctors.{u, u + 1} C D : SSet.{u + 1}) ↔
      IsIndAccessible.{u} (colimitPreservingFunctors.{u, u + 1} C D : SSet.{u + 1}) := by
  let : (colimitPreservingFunctors.{u, u + 1} C D : SSet.{u + 1}).Quasicategory :=
    colimitPreservingFunctors_quasicategory C D
  rw [isPresentableQuasicategory_iff_isIndAccessible]
  exact and_iff_left (admitsSmallColimits_colimitPreservingFunctors C hD)

/-- Whenever `C : SSet.{u + 1}` is accessible in the literal `Ind_κ` sense and `D : SSet.{u + 1}`
is locally `u`-small, `Fun^L(C, D)` is unconditionally locally `u`-small. -/
theorem isLocallySmallQuasicategory_colimitPreservingFunctors_of_isIndAccessible
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsIndAccessible.{u} C) (hD : IsLocallySmallQuasicategory.{u, u + 1} D) :
    IsLocallySmallQuasicategory.{u, u + 1}
      (colimitPreservingFunctors.{u, u + 1} C D : SSet.{u + 1}) :=
  isLocallySmallQuasicategory_colimitPreservingFunctors (isIndAccessible_iff.1 hC) hD

/-- Literal `Ind_κ` presentability assembly for `Fun^L(C, D)`: when `D` admits `u`-small colimits,
literal `Ind_κ` accessibility of `Fun^L(C, D)` yields both literal accessibility and small
colimits. -/
theorem isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors_of_isIndAccessible
    (C : SSet.{u + 1}) {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : AdmitsSmallColimits.{u, u + 1} D)
    (hAcc : IsIndAccessible.{u} (colimitPreservingFunctors.{u, u + 1} C D : SSet.{u + 1})) :
    IsIndAccessible.{u} (colimitPreservingFunctors.{u, u + 1} C D : SSet.{u + 1}) ∧
      AdmitsSmallColimits.{u, u + 1} (colimitPreservingFunctors.{u, u + 1} C D : SSet.{u + 1}) :=
  ⟨hAcc, admitsSmallColimits_colimitPreservingFunctors C hD⟩

/-- **HTT Remark 5.5.3.9 (literal `Ind_κ` presentable specialization, functor level).**
For presentable ∞-categories `C`, `C'`, `D : SSet.{u + 1}` in the sense of HTT Definitions 5.4.2.1
and 5.5.0.1, a functor `F : C' ⟶ Fun(C, D)` factors through `Fun^L(C, D)` as a small-colimit-
preserving functor if and only if its uncurried bifunctor `uncurry F : C ⊗ C' ⟶ D` preserves
`u`-small colimits separately in each variable. -/
theorem factors_and_preservesSmallColimits_iff_of_isIndPresentable
    {C C' D : SSet.{u + 1}} [C.Quasicategory] [C'.Quasicategory] [D.Quasicategory]
    (_hC : IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C)
    (_hC' : IsIndAccessible.{u} C' ∧ AdmitsSmallColimits.{u, u + 1} C')
    (hD : IsIndAccessible.{u} D ∧ AdmitsSmallColimits.{u, u + 1} D)
    (F : C' ⟶ (ihom C).obj D) :
    (∃ F₀ : C' ⟶ (funL.{u, u + 1} C D : SSet.{u + 1}),
        F₀ ≫ (funL.{u, u + 1} C D).ι = F ∧ PreservesSmallColimits.{u, u + 1} F₀) ↔
      PreservesSmallColimitsSeparately.{u, u + 1} (uncurry F) :=
  factors_and_preservesSmallColimits_iff.{u, u + 1} hD.2 F

/-- **HTT Remark 5.5.3.9 (literal `Ind_κ` presentable specialization, simplicial isomorphism).**
For presentable ∞-categories `C`, `C'`, `D : SSet.{u + 1}` in the sense of HTT Definitions 5.4.2.1
and 5.5.0.1, currying restricts to a canonical simplicial isomorphism
`Fun^L(C', Fun^L(C, D)) ≅ Fun^{L, L}(C × C', D)`. -/
@[expose]
def funLCurryingIso_of_isIndPresentable
    {C C' D : SSet.{u + 1}} [C.Quasicategory] [C'.Quasicategory] [D.Quasicategory]
    (_hC : IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C)
    (_hC' : IsIndAccessible.{u} C' ∧ AdmitsSmallColimits.{u, u + 1} C')
    (hD : IsIndAccessible.{u} D ∧ AdmitsSmallColimits.{u, u + 1} D) :
    (funL.{u, u + 1} C' (funL.{u, u + 1} C D : SSet.{u + 1}) : SSet.{u + 1}) ≅
      (funLL.{u, u + 1} C C' D : SSet.{u + 1}) :=
  funLCurryingIso.{u, u + 1} hD.2

/-- **HTT Remark 5.5.3.9 (literal `Ind_κ` presentable specialization, categorical equivalence).**
For presentable ∞-categories `C`, `C'`, `D : SSet.{u + 1}` in the sense of HTT Definitions 5.4.2.1
and 5.5.0.1, the currying comparison `Fun^L(C', Fun^L(C, D)) ⟶ Fun^{L, L}(C × C', D)` is a
categorical equivalence. -/
theorem categoricalEquivalences_funLCurryingIso_of_isIndPresentable
    {C C' D : SSet.{u + 1}} [C.Quasicategory] [C'.Quasicategory] [D.Quasicategory]
    (hC : IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C)
    (hC' : IsIndAccessible.{u} C' ∧ AdmitsSmallColimits.{u, u + 1} C')
    (hD : IsIndAccessible.{u} D ∧ AdmitsSmallColimits.{u, u + 1} D) :
    SSet.categoricalEquivalences (funLCurryingIso_of_isIndPresentable.{u} hC hC' hD).hom :=
  categoricalEquivalences_funLCurryingIso_hom.{u, u + 1} hD.2

/-! ### Section 2: Accessible presheaf localization and unconditional `Fun(K, D)` / `Fun^L(P(A), D)` -/

/-- Homotopic functors induce homotopic precomposition maps on functor quasicategories. -/
private theorem areHomotopic_pre {A B D : SSet.{v}} [D.Quasicategory] {f g : A ⟶ B}
    (h : AreHomotopic f g) :
    AreHomotopic ((pre f).app D) ((pre g).app D) := by
  apply areHomotopic_flipFamily_iff.1
  rw [← Category.id_comp ((pre f).app D), ← Category.id_comp ((pre g).app D),
    flipFamily_pre, flipFamily_pre]
  exact h.comp_right (flipFamily (𝟙 ((ihom B).obj D)))

/-- `AreHomotopic` is preserved by `SSet.opFunctor`. -/
private theorem areHomotopic_op_local {A B : SSet.{u + 1}} [B.Quasicategory] {f g : A ⟶ B}
    (h : AreHomotopic f g) :
    AreHomotopic (opFunctor.map f) (opFunctor.map g) := by
  let : B.op.Quasicategory := quasicategory_op
  let : B.op.op.Quasicategory := quasicategory_op
  apply areHomotopic_of_opFunctor_map
  have hNat (k : A ⟶ B) : opFunctor.map (opFunctor.map k) =
      opFunctorCompOpFunctorIso.hom.app A ≫ k ≫ opFunctorCompOpFunctorIso.inv.app B := by
    have hn : opFunctor.map (opFunctor.map k) ≫ opFunctorCompOpFunctorIso.hom.app B =
        opFunctorCompOpFunctorIso.hom.app A ≫ k :=
      opFunctorCompOpFunctorIso.hom.naturality k
    calc
      opFunctor.map (opFunctor.map k)
        = (opFunctor.map (opFunctor.map k) ≫ opFunctorCompOpFunctorIso.hom.app B) ≫
            opFunctorCompOpFunctorIso.inv.app B := by
          rw [Category.assoc, Iso.hom_inv_id_app]
          exact (Category.comp_id _).symm
      _ = opFunctorCompOpFunctorIso.hom.app A ≫ k ≫ opFunctorCompOpFunctorIso.inv.app B := by
          rw [hn, Category.assoc]
  rw [hNat f, hNat g]
  exact (h.comp_right _).comp_left _

/-- Naturality of `presheavesValueLift` with respect to precomposition along `f.op`. -/
private theorem ulift_pre_comp_presheavesValueLift {A B : SSet.{u + 1}} (f : A ⟶ B) :
    (SSet.uliftFunctor.{u + 2, u + 1}).map ((pre (opFunctor.map f)).app spaces.{u}) ≫
        presheavesValueLift A =
      presheavesValueLift B ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map (opFunctor.map f))).app spaces.{u + 1} := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  unfold presheavesValueLift
  have h1 : U.map ((pre (opFunctor.map f)).app spaces.{u}) ≫
        simplicialULiftExpComparison.{u + 1, u + 2} A.op spaces.{u} =
      simplicialULiftExpComparison.{u + 1, u + 2} B.op spaces.{u} ≫
        (pre (U.map (opFunctor.map f))).app (U.obj spaces.{u}) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_pre_app]
    unfold simplicialULiftExpComparison
    rw [uncurry_curry, uncurry_curry, ← Category.assoc, ← Category.assoc]
    have hμ : (U.obj A.op ◁ U.map ((pre (opFunctor.map f)).app spaces.{u})) ≫
          Functor.LaxMonoidal.μ U A.op ((ihom A.op).obj spaces.{u}) =
        Functor.LaxMonoidal.μ U A.op ((ihom B.op).obj spaces.{u}) ≫
          U.map (A.op ◁ (pre (opFunctor.map f)).app spaces.{u}) :=
      Functor.LaxMonoidal.μ_natural_right U _ _
    have hμ' : (U.map (opFunctor.map f) ▷ U.obj ((ihom B.op).obj spaces.{u})) ≫
          Functor.LaxMonoidal.μ U B.op ((ihom B.op).obj spaces.{u}) =
        Functor.LaxMonoidal.μ U A.op ((ihom B.op).obj spaces.{u}) ≫
          U.map (opFunctor.map f ▷ (ihom B.op).obj spaces.{u}) :=
      Functor.LaxMonoidal.μ_natural_left U _ _
    rw [hμ, Category.assoc, ← U.map_comp,
      show A.op ◁ (pre (opFunctor.map f)).app spaces.{u} ≫ (ihom.ev A.op).app spaces.{u} =
        opFunctor.map f ▷ (ihom B.op).obj spaces.{u} ≫ (ihom.ev B.op).app spaces.{u} by
          have := uncurry_pre_app (opFunctor.map f) (𝟙 ((ihom B.op).obj spaces.{u}))
          simp,
      U.map_comp, ← Category.assoc, ← hμ', Category.assoc]
  calc
    U.map ((pre (opFunctor.map f)).app spaces.{u}) ≫ presheavesValueLift A
      = (U.map ((pre (opFunctor.map f)).app spaces.{u}) ≫
          simplicialULiftExpComparison.{u + 1, u + 2} A.op spaces.{u}) ≫
          (ihom (U.obj A.op)).map spacesValueUniverseLift.{u} := by
        unfold presheavesValueLift
        rw [Category.assoc]
    _ = simplicialULiftExpComparison.{u + 1, u + 2} B.op spaces.{u} ≫
          (pre (U.map (opFunctor.map f))).app (U.obj spaces.{u}) ≫
          (ihom (U.obj A.op)).map spacesValueUniverseLift.{u} := by
        rw [h1, Category.assoc]
    _ = presheavesValueLift B ≫
          (pre (U.map (opFunctor.map f))).app spaces.{u + 1} := by
        unfold presheavesValueLift
        rw [Category.assoc,
          ((pre (U.map (opFunctor.map f))).naturality spacesValueUniverseLift.{u}).symm]

private theorem admitsSmallColimits_iff_presheafUniversalProperty (D : SSet.{u + 1}) :
    AdmitsSmallColimits.{u, u + 1} D ↔ PresheafUniversalProperty.AdmitsSmallColimits D :=
  Iff.rfl

private theorem isSmallKappaContinuous_iff_ofSize_local {C D : SSet.{u + 1}} {F : C ⟶ D}
    {κ : Cardinal.{u}} :
    IsSmallKappaContinuous.{u + 1, u, u} F κ ↔ IsKappaContinuousOfSize.{u, u + 1} F κ :=
  ⟨fun h ↦ ⟨h.domain.quasicategory, h.codomain, h.domain.isRegular, h.domain.exists_colimit,
      h.preserves_colimit⟩,
    fun h ↦ ⟨⟨h.sourceQuasicategory, h.isRegular, h.exists_colimit⟩, h.targetQuasicategory,
      h.preserves_colimit⟩⟩

private theorem categoricalEquivalences_of_homotopyInverse_local {X Y : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y} {g : Y ⟶ X}
    (h1 : AreHomotopic (f ≫ g) (𝟙 X)) (h2 : AreHomotopic (g ≫ f) (𝟙 Y)) :
    SSet.categoricalEquivalences f :=
  (SSet.categoricalEquivalences_iff_exists_inverse f).2
    ⟨g, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h1,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every `Ind_κ(B)` for a small `κ`-closed quasicategory `B : SSet.{u}` is an accessible
localization of `printedPresheaves B` (with right adjoint the full inclusion
`(indObjects B κ).ι`). -/
theorem exists_accessibleLocalization_printedPresheaves_of_isKappaClosed
    {B : SSet.{u}} [B.Quasicategory] {κ : Cardinal.{u}} (hB : IsKappaClosed B κ) :
    ∃ R : printedPresheaves B ⟶ (indObjects B κ : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint R (indObjects B κ).ι ∧
      IsSmallKappaContinuous.{u + 1, u, u} (R ≫ (indObjects B κ).ι) κ := by
  have hκ := hB.isRegular
  let X : SSet.{u + 1} := indObjects B κ
  let ι : X ⟶ printedPresheaves B := (indObjects B κ).ι
  let jB := printedYonedaEmbedding B
  let jX := indYonedaEmbedding B κ hκ
  let : X.Quasicategory := inferInstance
  let : (printedPresheaves B).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hXColim : PresheafUniversalProperty.AdmitsSmallColimits X :=
    (admitsSmallColimits_iff_indexedBy.{u, u + 1} X).2
      (admitsColimitsIndexedBy_smallShapes_indObjects hB)
  have hEquiv := PresheafUniversalProperty.categoricalEquivalences_yonedaRestriction B hXColim
  have hEss := ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hEquiv)).2
  let : (PresheafUniversalProperty.colimitPreservingFunctors B X : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj B)).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨R₀, ⟨eIso⟩⟩ :=
    hEss.mem_essImage (HomotopyCategory.mk (functionSpaceVertexEquiv _ X jX))
  obtain ⟨r, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective R₀
  let R : printedPresheaves B ⟶ X := (functionSpaceVertexEquiv (printedPresheaves B) X).symm r.val
  have hRPres : PresheafUniversalProperty.PreservesSmallColimits R :=
    (mem_fullSubcategory_obj_zero _ r.val).1 r.property
  have hRj : AreHomotopic (jB ≫ R) jX := by
    rw [areHomotopic_iff_functionSpaceIsoClass_eq]
    apply Quotient.sound
    have hApp : (PresheafUniversalProperty.yonedaRestriction B X).app (op ⦋0⦌) r =
        functionSpaceVertexEquiv _ X (jB ≫ R) := by
      change ((pre jB).app X).app (op ⦋0⦌) r.val = _
      have h := functionSpaceVertexEquiv_pre jB R
      dsimp only [R] at h ⊢
      rw [Equiv.apply_symm_apply] at h
      exact h
    change Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv _ X (jB ≫ R)) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv _ X jX))
    rw [← hApp]
    exact ⟨eIso⟩
  -- Obtain a right adjoint `G` to `R` via HTT Corollary 5.2.6.5.
  have hXLoc : IsLocallySmallQuasicategory.{u, u + 1} X :=
    IsLocallySmallQuasicategory.of_isFullyFaithful
      (isFullyFaithful_fullSubcategory_ι _) (isLocallySmallQuasicategory_printedPresheaves B)
  let j' := locallySmallYonedaEmbedding X hXLoc
  have hj' := isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding X hXLoc
  let G : X ⟶ printedPresheaves B := j' ≫ (pre (opFunctor.map (jB ≫ R))).app spaces.{u}
  have hAdjG : IsQuasicategoryLeftAdjoint R G :=
    isQuasicategoryLeftAdjoint_presheafColimitFunctor R hRPres j' hj'
  -- Show `AreHomotopic G ι` using `areHomotopic_of_comp_presheavesValueLift`.
  have hGι : AreHomotopic G ι := by
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let L := SSet.uliftFunctor.{u + 1, u}
    let : (U.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
    let : (U.obj (printedPresheaves B)).Quasicategory :=
      (quasicategory_ulift_iff (printedPresheaves B)).2 inferInstance
    let : (printedPresheaves (L.obj B)).Quasicategory := functorSimplicialSet_quasicategory _ _
    let : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
    let : (printedPresheaves (printedPresheaves B)).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    have hPreEq : AreHomotopic G (j' ≫ (pre (opFunctor.map jX)).app spaces.{u}) :=
      (areHomotopic_pre (areHomotopic_op_local hRj)).comp_left j'
    refine hPreEq.trans ?_
    apply areHomotopic_of_uliftFunctor_map
    apply areHomotopic_of_comp_presheavesValueLift (L.obj B)
    rw [U.map_comp, Category.assoc, ulift_pre_comp_presheavesValueLift jX]
    have hStep1 : AreHomotopic
        (U.map j' ≫ presheavesValueLift X ≫ (pre (U.map (opFunctor.map jX))).app spaces.{u + 1})
        (printedYonedaEmbedding X ≫ (pre (U.map (opFunctor.map jX))).app spaces.{u + 1}) := by
      rw [← Category.assoc]
      exact hj'.comp_right _
    have hStep2 : AreHomotopic
        (printedYonedaEmbedding X)
        (U.map ι ≫ printedYonedaEmbedding (printedPresheaves B) ≫
          (pre (U.map (opFunctor.map ι))).app spaces.{u + 1}) :=
      areHomotopic_printedYonedaEmbedding_of_isFullyFaithful
        (isFullyFaithful_fullSubcategory_ι _)
    have hStep3 : AreHomotopic
        (printedYonedaEmbedding X ≫ (pre (U.map (opFunctor.map jX))).app spaces.{u + 1})
        (U.map ι ≫ printedYonedaEmbedding (printedPresheaves B) ≫
          (pre (U.map (opFunctor.map jB))).app spaces.{u + 1}) := by
      have h := hStep2.comp_right ((pre (U.map (opFunctor.map jX))).app spaces.{u + 1})
      have hComp : (U.map ι ≫ printedYonedaEmbedding (printedPresheaves B) ≫
            (pre (U.map (opFunctor.map ι))).app spaces.{u + 1}) ≫
            (pre (U.map (opFunctor.map jX))).app spaces.{u + 1} =
          U.map ι ≫ printedYonedaEmbedding (printedPresheaves B) ≫
            (pre (U.map (opFunctor.map jB))).app spaces.{u + 1} := by
        simp only [Category.assoc]
        refine congrArg (U.map ι ≫ ·)
          (congrArg (printedYonedaEmbedding (printedPresheaves B) ≫ ·) ?_)
        rw [← NatTrans.comp_app, ← pre_map, ← U.map_comp, ← opFunctor.map_comp,
          indYonedaEmbedding_ι]
      rwa [hComp] at h
    have hStep4 : AreHomotopic
        (U.map ι ≫ printedYonedaEmbedding (printedPresheaves B) ≫
          (pre (U.map (opFunctor.map jB))).app spaces.{u + 1})
        (U.map ι ≫ presheavesValueLift (L.obj B)) :=
      (areHomotopic_presheafYonedaRestriction B).comp_left (U.map ι)
    exact hStep1.trans (hStep3.trans hStep4)
  have hAdjι : IsQuasicategoryLeftAdjoint R ι := hAdjG.of_areHomotopic_right hGι
  have hιCont : IsSmallKappaContinuous.{u + 1, u, u} ι κ :=
    isSmallKappaContinuous_indObjects_ι B κ hκ
  have hRCont : IsSmallKappaContinuous.{u + 1, u, u} R κ :=
    ⟨(isKappaAccessibleQuasicategory_printedPresheaves B hκ).1, inferInstance,
      fun _ c hc ↦ hRPres c hc⟩
  exact ⟨R, hAdjι, ⟨hRCont.domain, hιCont.codomain, fun hK c hc ↦
    (congrArg (IsColimitDiagram (K := _)) (Category.assoc c R ι)).mp
      (hιCont.preserves_colimit hK _ (hRCont.preserves_colimit hK c hc))⟩⟩

/-- Shared helper: for any `κ`-accessible presentable `C : SSet.{u + 1}`, build a small `κ`-closed
quasicategory `S : SSet.{u}` and a categorical equivalence `indObjects S κ ⟶ C`. -/
private theorem exists_kappaClosed_indEquivalence
    {C : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{u}}
    (hC : IsIndKappaAccessible.{u} C κ ∧ AdmitsSmallColimits.{u, u + 1} C) :
    ∃ (S : SSet.{u}) (_ : S.Quasicategory) (_ : IsKappaClosed S κ)
      (e : (indObjects S κ : SSet.{u + 1}) ⟶ C),
      SSet.categoricalEquivalences e := by
  have hCκ : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ := isIndKappaAccessible_iff.1 hC.1
  have hκ := hCκ.1.isRegular
  have hCAcc : IsAccessibleQuasicategory.{u, u + 1} C := isIndAccessible_iff.1 ⟨κ, hC.1⟩
  obtain ⟨S, hSq, f, hf⟩ := hCAcc.exists_smallModel_kappaCompactObjects κ
  let : S.Quasicategory := hSq
  let U := SSet.uliftFunctor.{u + 1, u}
  let : (U.obj S).Quasicategory := (quasicategory_ulift_iff S).2 hSq
  let Cκ := kappaCompactObjects.{u + 1, u, u} C κ
  let : (Cκ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hCκClosed : IsKappaClosed (Cκ : SSet.{u + 1}) κ :=
    isKappaClosed_kappaCompactObjects.{u, u + 1} hC.2 hκ
  obtain ⟨fInv, hfInvL, hfInvR⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have hfInvEquiv : categoricalEquivalences fInv :=
    categoricalEquivalences_of_homotopyInverse_local
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hfInvR)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hfInvL)
  have hUSClosed : IsKappaClosed (U.obj S) κ := hCκClosed.of_categoricalEquivalences hfInvEquiv
  have hSClosed : IsKappaClosed S κ := by
    refine ⟨hSq, hκ, fun {K} hK p ↦ ?_⟩
    obtain ⟨c, hcBase, hcCol⟩ := hUSClosed.exists_colimitDiagram
      ((LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff K κ).2 hK) (U.map p)
    let c₀ := IndAmbient.descendCone.{u, u + 1} c
    have hLift := IndAmbient.liftCone_descendCone.{u, u + 1} c
    have hCol₀ : IsColimitDiagram c₀ :=
      (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c₀).1 (hLift.symm ▸ hcCol)
    have hBase₀ : simplicialRightConeDiagram.app K ≫ c₀ = p := by
      apply LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}.map_injective
      rw [← IndAmbient.liftCone_diagram.{u, u + 1} c₀, hLift]
      exact hcBase
    exact ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c₀, hBase₀⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])⟩
  have hCGen : ∀ x : C _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
      (_ : IsKappaFiltered K κ) (d : K ⟶ U.obj S) (c : simplicialRightCone K ⟶ C),
      simplicialRightConeDiagram.app K ≫ c = d ≫ f ≫ Cκ.ι ∧ IsColimitDiagram c ∧
      Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        HomotopyCategory.mk x) := by
    obtain ⟨_, B₀, hB₀q, hB₀s, g₀, hg₀FF, hg₀Comp, hg₀Gen⟩ := hCκ
    intro x
    obtain ⟨K', hK's, hK', d', c', hcd', hcol', ⟨i'⟩⟩ := hg₀Gen x
    let dCκ : K' ⟶ (Cκ : SSet.{u + 1}) :=
      Subcomplex.lift (d' ≫ g₀) (range_le_fullSubcategory_of_vertices _ _ fun k ↦
        hg₀Comp (d'.app (op ⦋0⦌) k))
    have hdCκ : dCκ ≫ Cκ.ι = d' ≫ g₀ := Subcomplex.lift_ι _ _
    have hHom : AreHomotopic ((dCκ ≫ fInv) ≫ f ≫ Cκ.ι) (d' ≫ g₀) := by
      have h1 : AreHomotopic (fInv ≫ f) (𝟙 (Cκ : SSet.{u + 1})) :=
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hfInvR
      have h2 := (h1.comp_left dCκ).comp_right Cκ.ι
      simp only [Category.assoc, Category.comp_id] at h2
      rwa [hdCκ] at h2
    have : Mono (simplicialRightConeDiagram.app K') :=
      LeanFormalizations.Quasicategories.mono_inl _ _
    obtain ⟨c'', hbase'', hhom''⟩ :=
      exists_homotopic_extension_of_base (simplicialRightConeDiagram.app K') c'
        (hcd'.symm ▸ hHom.symm)
    have hcol'' : IsColimitDiagram c'' := (isColimitDiagram_iff_of_areHomotopic hhom'').1 hcol'
    obtain ⟨eApex⟩ := nonempty_iso_of_homotopic_base hcol'' hcol'
      (hbase''.symm ▸ hcd'.symm ▸ hHom)
    exact ⟨K', hK's, hK', dCκ ≫ fInv, c'', hbase'', hcol'', ⟨eApex ≪≫ i'⟩⟩
  let j := indYonedaEmbedding S κ hκ
  obtain ⟨eC, heCCont, hjeC⟩ := (isFreeCocompletion_indYonedaEmbedding S hκ).exists_extension
    ((admitsColimitsIndexedBy_smallFilteredShapes_iff hκ).2 hCκ.1) (g := f ≫ Cκ.ι)
    fun _ _ h ↦ (Set.notMem_empty _ h).elim
  have heCCont' : IsSmallKappaContinuous.{u + 1, u, u} eC κ :=
    (preservesColimitsIndexedBy_smallFilteredShapes_iff
      (hasSmallKappaFilteredColimits_indObjects S hκ) eC).1 heCCont
  have heCEquiv : categoricalEquivalences eC := by
    have hfCκFF : SimplicialMap.IsFullyFaithful (f ≫ Cκ.ι) :=
      ((SimplicialMap.isGeometricEquivalence_iff f).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hf)).1.comp
        (isFullyFaithful_fullSubcategory_ι _)
    have hff : SimplicialMap.IsFullyFaithful eC :=
      isFullyFaithful_of_compact_generation (isSmallFilteredColimitOf_indYonedaEmbedding hκ)
        heCCont' (indYonedaEmbedding_isFullyFaithful S κ hκ)
        (isFullyFaithful_of_areHomotopic hjeC.symm hfCκFF)
        (isKappaCompactObject_indYonedaEmbedding S hκ) fun s ↦ by
          obtain ⟨i⟩ := nonempty_vertex_iso hjeC s
          exact .of_retract (Retract.ofIso i)
            ((mem_kappaCompactObjects_obj_zero _).1 (f.app (op ⦋0⦌) s).property)
    refine (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse eC).2
      ⟨⟨fun y ↦ ?_⟩,
        (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
          eC).1 hff⟩
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    obtain ⟨K, _, hK, d, q, hd, hq, ⟨i⟩⟩ := hCGen y
    obtain ⟨t, ht, htc⟩ := heCCont'.domain.exists_colimit hK (d ≫ j)
    obtain ⟨i'⟩ := nonempty_iso_of_homotopic_base (heCCont'.preserves_colimit hK t htc) hq (by
      have h₁ : simplicialRightConeDiagram.app K ≫ t ≫ eC = d ≫ j ≫ eC :=
        (Category.assoc _ t eC).symm.trans ((congrArg (· ≫ eC) ht).trans (Category.assoc _ _ _))
      exact h₁ ▸ hd ▸ hjeC.comp_left d)
    exact ⟨HomotopyCategory.mk (colimitConeApex t), ⟨i' ≪≫ i⟩⟩
  exact ⟨S, hSq, hSClosed, eC, heCEquiv⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Theorem 5.5.1.1 (1) ⇒ (2) (presentable ∞-categories are accessible localizations of
presheaf ∞-categories).** Every presentable `D : SSet.{u + 1}` in the literal `Ind_κ` sense is an
accessible localization of `printedPresheaves B` for some small quasicategory `B : SSet.{u}`. -/
theorem exists_accessibleLocalization_printedPresheaves_of_isIndPresentable
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsIndAccessible.{u} D ∧ AdmitsSmallColimits.{u, u + 1} D) :
    ∃ (B : SSet.{u}) (_ : B.Quasicategory) (κ : Cardinal.{u})
      (L : printedPresheaves B ⟶ D) (G : D ⟶ printedPresheaves B),
      IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧
        IsSmallKappaContinuous.{u + 1, u, u} (L ≫ G) κ := by
  obtain ⟨κ, hDκ⟩ := hD.1
  obtain ⟨B, hBq, hBClosed, e, heEquiv⟩ := exists_kappaClosed_indEquivalence ⟨hDκ, hD.2⟩
  let : B.Quasicategory := hBq
  obtain ⟨R, hAdjR, hRCont⟩ :=
    exists_accessibleLocalization_printedPresheaves_of_isKappaClosed hBClosed
  obtain ⟨eInv, heInvL, heInvR⟩ := (categoricalEquivalences_iff_exists_inverse e).1 heEquiv
  have heInvEquiv : categoricalEquivalences eInv :=
    categoricalEquivalences_of_homotopyInverse_local
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 heInvR)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 heInvL)
  have hAdjL : IsQuasicategoryLeftAdjoint (R ≫ e) (eInv ≫ (indObjects B κ).ι) := by
    have hAdjE : IsQuasicategoryLeftAdjoint e eInv :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 heInvL)
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 heInvR)
    exact isQuasicategoryLeftAdjoint_comp R e (indObjects B κ).ι eInv hAdjR hAdjE
  have hGFF : SimplicialMap.IsFullyFaithful (eInv ≫ (indObjects B κ).ι) :=
    ((SimplicialMap.isGeometricEquivalence_iff eInv).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ heInvEquiv)).1.comp
      (isFullyFaithful_fullSubcategory_ι _)
  have hCompHom : AreHomotopic ((R ≫ e) ≫ (eInv ≫ (indObjects B κ).ι))
      (R ≫ (indObjects B κ).ι) := by
    have h1 : AreHomotopic (e ≫ eInv) (𝟙 (indObjects B κ : SSet.{u + 1})) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 heInvL
    have h2 := (h1.comp_left R).comp_right (indObjects B κ).ι
    simpa only [Category.assoc, Category.comp_id] using h2
  have hContLG : IsSmallKappaContinuous.{u + 1, u, u} ((R ≫ e) ≫ (eInv ≫ (indObjects B κ).ι)) κ :=
    AccessibleFunctors.isSmallKappaContinuous_of_areHomotopic hCompHom.symm hRCont
  exact ⟨B, hBq, κ, R ≫ e, eInv ≫ (indObjects B κ).ι, hAdjL, hGFF, hContLG⟩

/-- Canonical isomorphism `printedPresheaves (J.op ⊗ C) ≅ Fun(ulift(J), printedPresheaves C)`
for arbitrary small simplicial sets `J, C : SSet.{u}`. -/
private def printedPresheavesProdOpIso (J C : SSet.{u}) :
    printedPresheaves (J.op ⊗ C) ≅
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj J)).obj (printedPresheaves C) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let eOp : (J.op ⊗ C).op ≅ J ⊗ C.op :=
    (prodComparisonIso opFunctor J.op C).symm ≪≫
      ((opEquivalence.unitIso.app J).symm ⊗ᵢ Iso.refl C.op)
  let eU : U.obj (J.op ⊗ C).op ≅ U.obj J ⊗ U.obj C.op :=
    U.mapIso eOp ≪≫ prodComparisonIso U J C.op
  let ePre : printedPresheaves (J.op ⊗ C) ≅ (ihom (U.obj J ⊗ U.obj C.op)).obj spaces.{u} :=
    { hom := (pre eU.inv).app spaces.{u}
      inv := (pre eU.hom).app spaces.{u}
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, eU.hom_inv_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, eU.inv_hom_id, pre_id]; rfl }
  exact ePre ≪≫ FilteredDiagonalBaseChange.expCurryingIso (U.obj J) (U.obj C.op) spaces.{u}

set_option backward.isDefEq.respectTransparency false in
/-- **Presentability of small diagram categories `Fun(K, D)` (HTT Proposition 5.5.3.6).**
For every `u`-small simplicial set `K : SSet.{u + 1}` and every presentable `D : SSet.{u + 1}`
in the literal `Ind_κ` sense, `Fun(K, D)` is presentable in the literal `Ind_κ` sense. -/
theorem isIndAccessible_and_admitsSmallColimits_functorQuasicategory_of_small
    (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsIndAccessible.{u} D ∧ AdmitsSmallColimits.{u, u + 1} D) :
    IsIndAccessible.{u} ((ihom K).obj D) ∧
      AdmitsSmallColimits.{u, u + 1} ((ihom K).obj D) := by
  let : ((ihom K).obj D).Quasicategory := functorSimplicialSet_quasicategory K D
  let U := SSet.uliftFunctor.{u + 1, u}
  let J : SSet.{u} := FunctorToTypes.shrink.{u, u + 1} K
  let eK : U.obj J ≅ K := IndAmbient.shrinkLiftIso.{u, u + 1} K
  obtain ⟨B, hBq, κ, L, G, hAdj, hGFF, hCont⟩ :=
    exists_accessibleLocalization_printedPresheaves_of_isIndPresentable hD
  let : (printedPresheaves B).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves (J.op ⊗ B)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (U.obj J)).obj (printedPresheaves B)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (U.obj J)).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let eP : printedPresheaves (J.op ⊗ B) ≅ (ihom (U.obj J)).obj (printedPresheaves B) :=
    printedPresheavesProdOpIso J B
  let eFun : (ihom (U.obj J)).obj D ≅ (ihom K).obj D :=
    { hom := (pre eK.inv).app D
      inv := (pre eK.hom).app D
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, eK.hom_inv_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, eK.inv_hom_id, pre_id]; rfl }
  let L' : printedPresheaves (J.op ⊗ B) ⟶ (ihom K).obj D :=
    eP.hom ≫ (ihom (U.obj J)).map L ≫ eFun.hom
  let G' : (ihom K).obj D ⟶ printedPresheaves (J.op ⊗ B) :=
    eFun.inv ≫ (ihom (U.obj J)).map G ≫ eP.inv
  have hAdj' : IsQuasicategoryLeftAdjoint L' G' := by
    have h1 := FilteredDiagonalBaseChange.isQuasicategoryLeftAdjoint_ihom_map hAdj (U.obj J)
    have h2 := isQuasicategoryLeftAdjoint_comp eP.hom ((ihom (U.obj J)).map L) eP.inv
      ((ihom (U.obj J)).map G) (isQuasicategoryLeftAdjoint_of_iso eP) h1
    have h3 := isQuasicategoryLeftAdjoint_comp (eP.hom ≫ (ihom (U.obj J)).map L) eFun.hom
      (((ihom (U.obj J)).map G) ≫ eP.inv) eFun.inv h2 (isQuasicategoryLeftAdjoint_of_iso eFun)
    simpa only [L', G', Category.assoc] using h3
  have hG'FF : SimplicialMap.IsFullyFaithful G' := by
    have hFunInv : IsIso eFun.inv := Iso.isIso_inv eFun
    have hPInv : IsIso eP.inv := Iso.isIso_inv eP
    exact (((SimplicialMap.isGeometricEquivalence_iff eFun.inv).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso eFun.inv)).1.comp
      (FilteredDiagonalBaseChange.isFullyFaithful_ihom_map hGFF)).comp
      ((SimplicialMap.isGeometricEquivalence_iff eP.inv).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso eP.inv)).1
  have hCont' : IsSmallKappaContinuous.{u + 1, u, u} (L' ≫ G') κ := by
    have hEq : L' ≫ G' = eP.hom ≫ (ihom (U.obj J)).map (L ≫ G) ≫ eP.inv := by
      dsimp only [L', G']
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc]
    rw [hEq]
    have hMap : IsKappaContinuousOfSize.{u, u + 1} ((ihom (U.obj J)).map (L ≫ G)) κ :=
      FilteredDiagonalBaseChange.isKappaContinuousOfSize_ihom_map
        (isSmallKappaContinuous_iff_ofSize_local.1 hCont)
    exact isSmallKappaContinuous_iff_ofSize_local.2
      (FilteredDiagonalBaseChange.isKappaContinuousOfSize_conj_iso hMap eP)
  have hPresP : IsIndAccessible.{u} (printedPresheaves (J.op ⊗ B)) ∧
      AdmitsSmallColimits.{u, u + 1} (printedPresheaves (J.op ⊗ B)) :=
    ⟨isIndAccessible_printedPresheaves (J.op ⊗ B),
      admitsSmallColimits_printedPresheaves (J.op ⊗ B)⟩
  exact isIndAccessible_and_admitsSmallColimits_of_isLocalization hAdj' hG'FF hPresP
    (Or.inr ⟨κ, hCont'⟩)

/-- Restriction along `printedYonedaEmbedding A` induces a categorical equivalence
`Fun^L(printedPresheaves A, D) ⟶ Fun(ulift(A), D)` for every small simplicial set `A : SSet.{u}`
and every quasicategory `D : SSet.{u + 1}` admitting `u`-small colimits (HTT Theorem 5.1.5.6). -/
theorem categoricalEquivalences_printedYonedaRestriction_colimitPreservingFunctors
    (A : SSet.{u}) {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : AdmitsSmallColimits.{u, u + 1} D) :
    SSet.categoricalEquivalences
      ((colimitPreservingFunctors.{u, u + 1} (printedPresheaves A) D).ι ≫
        (pre (printedYonedaEmbedding A)).app D) := by
  change SSet.categoricalEquivalences (PresheafUniversalProperty.yonedaRestriction A D)
  exact PresheafUniversalProperty.categoricalEquivalences_yonedaRestriction A
    ((admitsSmallColimits_iff_presheafUniversalProperty D).1 hD)

/-- **Unconditional HTT Proposition 5.5.3.8 for arbitrary small presheaf domains `P(A)`.**
For every small simplicial set `A : SSet.{u}` and every presentable `D : SSet.{u + 1}` in the
literal `Ind_κ` sense, `Fun^L(printedPresheaves A, D)` is unconditionally presentable in the
literal `Ind_κ` sense. -/
theorem isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors_printedPresheaves
    (A : SSet.{u}) {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsIndAccessible.{u} D ∧ AdmitsSmallColimits.{u, u + 1} D) :
    IsIndAccessible.{u}
        (colimitPreservingFunctors.{u, u + 1} (printedPresheaves A) D : SSet.{u + 1}) ∧
      AdmitsSmallColimits.{u, u + 1}
        (colimitPreservingFunctors.{u, u + 1} (printedPresheaves A) D : SSet.{u + 1}) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let : FunctorToTypes.Small.{u} (U.obj A) := fun _ ↦
    small_of_injective (f := ULift.down) ULift.down_injective
  let : ((ihom (U.obj A)).obj D).Quasicategory := functorSimplicialSet_quasicategory _ D
  let : (colimitPreservingFunctors.{u, u + 1} (printedPresheaves A) D : SSet.{u + 1}).Quasicategory :=
    colimitPreservingFunctors_quasicategory _ D
  have hFunPres : IsPresentableQuasicategory.{u, u + 1} ((ihom (U.obj A)).obj D) :=
    isPresentableQuasicategory_iff_isIndAccessible.2
      (isIndAccessible_and_admitsSmallColimits_functorQuasicategory_of_small (U.obj A) hD)
  have hEquiv := categoricalEquivalences_printedYonedaRestriction_colimitPreservingFunctors A hD.2
  exact isPresentableQuasicategory_iff_isIndAccessible.1
    ((isPresentableQuasicategory_iff_of_categoricalEquivalences hEquiv).2 hFunPres)

/-- Transport `IsIndAccessible ∧ AdmitsSmallColimits` from `colimitPreservingFunctors` to `funL`. -/
private theorem isIndAccessible_and_admitsSmallColimits_funL_of_colimitPreservingFunctors
    {C D : SSet.{u + 1}} [D.Quasicategory]
    (h : IsIndAccessible.{u} (colimitPreservingFunctors.{u, u + 1} C D : SSet.{u + 1}) ∧
      AdmitsSmallColimits.{u, u + 1} (colimitPreservingFunctors.{u, u + 1} C D : SSet.{u + 1})) :
    IsIndAccessible.{u} (funL.{u, u + 1} C D : SSet.{u + 1}) ∧
      AdmitsSmallColimits.{u, u + 1} (funL.{u, u + 1} C D : SSet.{u + 1}) := by
  let : (colimitPreservingFunctors.{u, u + 1} C D : SSet.{u + 1}).Quasicategory :=
    colimitPreservingFunctors_quasicategory C D
  let : (funL.{u, u + 1} C D : SSet.{u + 1}).Quasicategory := quasicategory_funL C D
  let e : (colimitPreservingFunctors.{u, u + 1} C D : SSet.{u + 1}) ≅
      (funL.{u, u + 1} C D : SSet.{u + 1}) :=
    eqToIso (congrArg SSet.Subcomplex.toSSet (colimitPreservingFunctors_eq_funL.{u, u + 1} C D))
  exact isPresentableQuasicategory_iff_isIndAccessible.1
    ((isPresentableQuasicategory_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso e.hom)).1
      (isPresentableQuasicategory_iff_isIndAccessible.2 h))

/-- **Unconditional HTT Proposition 5.5.3.8 for `spaces.{u}` as domain.**
For every presentable `D : SSet.{u + 1}` in the literal `Ind_κ` sense, `Fun^L(spaces.{u}, D)` is
unconditionally presentable in the literal `Ind_κ` sense. -/
theorem isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors_spaces
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsIndAccessible.{u} D ∧ AdmitsSmallColimits.{u, u + 1} D) :
    IsIndAccessible.{u}
        (colimitPreservingFunctors.{u, u + 1} spaces.{u} D : SSet.{u + 1}) ∧
      AdmitsSmallColimits.{u, u + 1}
        (colimitPreservingFunctors.{u, u + 1} spaces.{u} D : SSet.{u + 1}) := by
  let : (colimitPreservingFunctors.{u, u + 1} spaces.{u} D : SSet.{u + 1}).Quasicategory :=
    colimitPreservingFunctors_quasicategory _ D
  let : (colimitPreservingFunctors.{u, u + 1} (presheaves (Δ[0] : SSet.{u})) D :
      SSet.{u + 1}).Quasicategory :=
    colimitPreservingFunctors_quasicategory _ D
  let : (presheaves (Δ[0] : SSet.{u})).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hPre := categoricalEquivalences_precomp.{u, u + 1} (D := D)
    (SSet.categoricalEquivalences.of_isIso presheaves.pointIso.{u}.hom)
  have hP0 : IsPresentableQuasicategory.{u, u + 1}
      (colimitPreservingFunctors.{u, u + 1} (presheaves (Δ[0] : SSet.{u})) D : SSet.{u + 1}) :=
    isPresentableQuasicategory_iff_isIndAccessible.2
      (isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors_printedPresheaves
        (Δ[0] : SSet.{u}) hD)
  exact isPresentableQuasicategory_iff_isIndAccessible.1
    ((isPresentableQuasicategory_iff_of_categoricalEquivalences hPre).2 hP0)

/-- **Unconditional HTT Remark 5.5.3.9 internal-hom presentability for presheaf domains.**
For small simplicial sets `A, A' : SSet.{u}` and any presentable `D : SSet.{u + 1}`, all three
∞-categories `Fun^L(P(A), D)`, `Fun^L(P(A'), Fun^L(P(A), D))`, and `Fun^{L,L}(P(A) × P(A'), D)`
are unconditionally presentable in the literal `Ind_κ` sense. -/
theorem isIndAccessible_and_admitsSmallColimits_funLL_printedPresheaves
    (A A' : SSet.{u}) {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsIndAccessible.{u} D ∧ AdmitsSmallColimits.{u, u + 1} D) :
    (IsIndAccessible.{u} (funL.{u, u + 1} (printedPresheaves A) D : SSet.{u + 1}) ∧
        AdmitsSmallColimits.{u, u + 1} (funL.{u, u + 1} (printedPresheaves A) D : SSet.{u + 1})) ∧
      (IsIndAccessible.{u} (funL.{u, u + 1} (printedPresheaves A')
          (funL.{u, u + 1} (printedPresheaves A) D : SSet.{u + 1}) : SSet.{u + 1}) ∧
        AdmitsSmallColimits.{u, u + 1} (funL.{u, u + 1} (printedPresheaves A')
          (funL.{u, u + 1} (printedPresheaves A) D : SSet.{u + 1}) : SSet.{u + 1})) ∧
      (IsIndAccessible.{u}
          (funLL.{u, u + 1} (printedPresheaves A) (printedPresheaves A') D : SSet.{u + 1}) ∧
        AdmitsSmallColimits.{u, u + 1}
          (funLL.{u, u + 1} (printedPresheaves A) (printedPresheaves A') D : SSet.{u + 1})) := by
  have h1 : IsIndAccessible.{u} (funL.{u, u + 1} (printedPresheaves A) D : SSet.{u + 1}) ∧
      AdmitsSmallColimits.{u, u + 1} (funL.{u, u + 1} (printedPresheaves A) D : SSet.{u + 1}) :=
    isIndAccessible_and_admitsSmallColimits_funL_of_colimitPreservingFunctors
      (isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors_printedPresheaves A hD)
  let : (funL.{u, u + 1} (printedPresheaves A) D : SSet.{u + 1}).Quasicategory :=
    quasicategory_funL _ D
  have h2 : IsIndAccessible.{u} (funL.{u, u + 1} (printedPresheaves A')
        (funL.{u, u + 1} (printedPresheaves A) D : SSet.{u + 1}) : SSet.{u + 1}) ∧
      AdmitsSmallColimits.{u, u + 1} (funL.{u, u + 1} (printedPresheaves A')
        (funL.{u, u + 1} (printedPresheaves A) D : SSet.{u + 1}) : SSet.{u + 1}) :=
    isIndAccessible_and_admitsSmallColimits_funL_of_colimitPreservingFunctors
      (isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors_printedPresheaves A' h1)
  let : (funL.{u, u + 1} (printedPresheaves A')
      (funL.{u, u + 1} (printedPresheaves A) D : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    quasicategory_funL _ _
  let : (funLL.{u, u + 1} (printedPresheaves A) (printedPresheaves A') D : SSet.{u + 1}).Quasicategory :=
    quasicategory_funLL _ _ D
  have h3 : IsIndAccessible.{u}
        (funLL.{u, u + 1} (printedPresheaves A) (printedPresheaves A') D : SSet.{u + 1}) ∧
      AdmitsSmallColimits.{u, u + 1}
        (funLL.{u, u + 1} (printedPresheaves A) (printedPresheaves A') D : SSet.{u + 1}) :=
    isPresentableQuasicategory_iff_isIndAccessible.1
      ((isPresentableQuasicategory_iff_of_categoricalEquivalences
        (categoricalEquivalences_funLCurryingIso_hom.{u, u + 1} (C := printedPresheaves A)
          (C' := printedPresheaves A') hD.2)).1
        (isPresentableQuasicategory_iff_isIndAccessible.2 h2))
  exact ⟨h1, h2, h3⟩

/-! ### Section 3: Unconditional compact-generator equivalence `Fun^L(C, D) ≃ Fun^{κ-rex}(ulift(S), D)` -/

set_option backward.isDefEq.respectTransparency false in
/-- **Unconditional compact-generator reduction of `Fun^L(C, D)`** (discharging HTT Propositions
5.3.5.10 and 5.5.1.9): for every `κ`-accessible presentable `C : SSet.{u + 1}` and every
quasicategory `D : SSet.{u + 1}` admitting `u`-small colimits, there exist a small `κ`-closed
quasicategory `S : SSet.{u}` and a categorical equivalence
`Fun^L(C, D) ≃ Fun^{κ-rex}(ulift(S), D)`. -/
theorem exists_kappaClosed_smallModel_and_funLEquivalence
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{u}}
    (hC : IsIndKappaAccessible.{u} C κ ∧ AdmitsSmallColimits.{u, u + 1} C)
    (hD : AdmitsSmallColimits.{u, u + 1} D) :
    ∃ (S : SSet.{u}) (_ : S.Quasicategory) (_ : IsKappaClosed S κ)
      (e : (colimitPreservingFunctors.{u, u + 1} C D : SSet.{u + 1}) ⟶
        (functorsPreservingColimits (fun K ↦ IsKappaSmall K κ)
          ((SSet.uliftFunctor.{u + 1, u}).obj S) D : SSet.{u + 1})),
      SSet.categoricalEquivalences e := by
  obtain ⟨S, hSq, hSClosed, eC, heCEquiv⟩ := exists_kappaClosed_indEquivalence hC
  let : S.Quasicategory := hSq
  have hPreEquiv : categoricalEquivalences
      (precomp.{u, u + 1} (D := D) eC (preservesSmallColimits_of_categoricalEquivalences heCEquiv)) :=
    categoricalEquivalences_precomp heCEquiv
  obtain ⟨r, -, hrEquiv⟩ := exists_smallColimit_restriction_equivalence hSClosed
    ((admitsSmallColimits_iff_indexedBy.{u, u + 1} D).1 hD)
  have hEqFun : colimitPreservingFunctors.{u, u + 1} (indObjects S κ : SSet.{u + 1}) D =
      functorsPreservingColimits smallShapes.{u, u + 1} (indObjects S κ : SSet.{u + 1}) D :=
    colimitPreservingFunctors_eq_funL _ D
  let castMap :
      (colimitPreservingFunctors.{u, u + 1} (indObjects S κ : SSet.{u + 1}) D : SSet.{u + 1}) ⟶
        (functorsPreservingColimits smallShapes.{u, u + 1} (indObjects S κ : SSet.{u + 1}) D :
          SSet.{u + 1}) :=
    (eqToIso (congrArg SSet.Subcomplex.toSSet hEqFun)).hom
  exact ⟨S, hSq, hSClosed,
    precomp.{u, u + 1} (D := D) eC (preservesSmallColimits_of_categoricalEquivalences heCEquiv) ≫
      castMap ≫ r,
    categoricalEquivalences.comp_mem _ _ hPreEquiv
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hrEquiv)⟩

/-! ### Section 4: General HTT 5.5.3.8 & 5.5.3.9 modulo `AccessibleJoyalPullbackStatement` (5.4.6.6) -/

set_option backward.isDefEq.respectTransparency false in
/-- Restriction `colimitDiagramRestriction K D : colimitDiagrams K D ⟶ Fun(K, D)` is a
categorical equivalence whenever `D` admits all colimits of shape `K`. -/
theorem categoricalEquivalences_colimitDiagramRestriction {K D : SSet.{v}} [D.Quasicategory]
    (hcol : ∀ d : K ⟶ D, ∃ c : simplicialRightCone K ⟶ D,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c) :
    SSet.categoricalEquivalences (colimitDiagramRestriction K D) := by
  let E := colimitDiagrams K D
  let : (functorSimplicialSet (simplicialJoin K (Δ[0] : SSet.{v})) D).Quasicategory :=
    functorSimplicialSet_quasicategory _ D
  let : (functorSimplicialSet K D).Quasicategory := functorSimplicialSet_quasicategory K D
  let : (E : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  let : ((ihom K).obj D).Quasicategory := functorSimplicialSet_quasicategory K D
  let : ((ihom (simplicialRightCone K)).obj D).Quasicategory :=
    functorSimplicialSet_quasicategory _ D
  let : ((ihom (E : SSet.{v})).obj D).Quasicategory := functorSimplicialSet_quasicategory _ D
  obtain ⟨s, hs⟩ := exists_colimitDiagramSection_of_colimits hcol
  let q₁ : simplicialRightCone K ⟶ (ihom (E : SSet.{v})).obj D :=
    flipFamily (colimitDiagramRestriction K D ≫ s ≫ E.ι)
  let q₂ : simplicialRightCone K ⟶ (ihom (E : SSet.{v})).obj D :=
    flipFamily E.ι
  have hBaseEq : simplicialRightConeDiagram.app K ≫ q₁ =
      simplicialRightConeDiagram.app K ≫ q₂ := by
    dsimp only [q₁, q₂]
    rw [← flipFamily_pre, ← flipFamily_pre]
    congr 1
    change (colimitDiagramRestriction K D ≫ s) ≫ colimitDiagramRestriction K D =
      colimitDiagramRestriction K D
    rw [Category.assoc, hs, Category.comp_id]
  have hCol1 : IsColimitDiagram q₁ := by
    refine (isColimitDiagram_functorSimplicialSet_iff q₁ (fun e ↦ hcol _)).2 fun e ↦ ?_
    rw [flipFamily_eval]
    exact (mem_colimitDiagrams_vertex _).1
      (s.app (op ⦋0⦌) ((colimitDiagramRestriction K D).app (op ⦋0⦌) e)).property
  have hCol2 : IsColimitDiagram q₂ := by
    refine (isColimitDiagram_functorSimplicialSet_iff q₂ (fun e ↦ hcol _)).2 fun e ↦ ?_
    rw [flipFamily_eval]
    exact (mem_colimitDiagrams_vertex _).1 e.property
  have hqHom : AreHomotopic q₁ q₂ := areHomotopic_of_isColimitDiagram_same_base hCol1 hCol2 hBaseEq
  have hιHom : AreHomotopic ((colimitDiagramRestriction K D ≫ s) ≫ E.ι) (𝟙 (E : SSet.{v}) ≫ E.ι) := by
    rw [Category.id_comp, Category.assoc]
    exact areHomotopic_flipFamily_iff.1 hqHom
  have hRS : AreHomotopic (colimitDiagramRestriction K D ≫ s) (𝟙 (E : SSet.{v})) :=
    AreHomotopic.of_comp_isFullyFaithful (isFullyFaithful_fullSubcategory_ι _) hιHom
  have hSR : AreHomotopic (s ≫ colimitDiagramRestriction K D) (𝟙 ((ihom K).obj D)) :=
    hs ▸ AreHomotopic.refl _
  exact categoricalEquivalences_of_homotopyInverse_local hRS hSR

/-- `AccessibleProductsStatement` holds unconditionally on `SSet.{u + 1}` by
`HigherToposTheory.AccessibleProducts` (HTT Lemma 5.4.7.2). -/
private theorem accessibleProductsStatement_holds :
    AccessibleProductsStatement.{u, u + 1} := by
  intro A X hX
  refine ⟨AccessibleProducts.isAccessibleQuasicategory_pi_of_smallIndex X hX, fun D hD F ↦ ?_⟩
  have hXq (a : A) : (X a).Quasicategory := (hX a).2.choose_spec.1.quasicategory
  exact AccessibleProducts.isAccessibleFunctor_pi_of_smallIndex_iff X hD hXq F

/-- A small index type (living in `Type u`) parametrizing all `κ`-small colimit cones in a small
quasicategory `S : SSet.{u}` up to isomorphism of their shape. -/
private structure SmallColimitCone (S : SSet.{u}) (κ : Cardinal.{u}) where
  shape : SmallSSetData κ
  hCard : HasCardinalLT shape.toSSet.N κ
  cone : simplicialRightCone shape.toSSet ⟶ S
  isColim : IsColimitDiagram cone

private theorem exists_smallSSetData_iso {J : SSet.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hJ : HasCardinalLT J.N κ) :
    ∃ (shape : SmallSSetData κ) (_ : shape.toSSet ≅ J), HasCardinalLT shape.toSSet.N κ := by
  have hEmb (d : SimplexCategoryᵒᵖ) : ∃ ι : J.obj d → κ.out, Function.Injective ι := by
    have hCard := hasCardinalLT_obj_of_nonDegenerate hκ hJ d
    have hLe : Cardinal.mk (J.obj d) ≤ Cardinal.mk κ.out := by
      rw [Cardinal.mk_out]
      exact ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 hCard).le
    obtain ⟨⟨ι, hι⟩⟩ := (Cardinal.le_def (J.obj d) κ.out).1 hLe
    exact ⟨ι, hι⟩
  choose ι hι using hEmb
  let eqv (d : SimplexCategoryᵒᵖ) : J.obj d ≃ Set.range (ι d) := Equiv.ofInjective (ι d) (hι d)
  let shape : SmallSSetData κ :=
    { obj := fun d ↦ Set.range (ι d)
      map := fun {d e} φ x ↦ eqv e (J.map φ ((eqv d).symm x))
      map_id := fun {d} x ↦ by simp [eqv]
      map_comp := fun {d _e f} φ ψ x ↦ by simp [eqv] }
  let eIso : shape.toSSet ≅ J :=
    NatIso.ofComponents (fun d ↦ (eqv d).symm.toIso) (fun {d _e} φ ↦ by
      ext x
      change (eqv _e).symm (eqv _e (J.map φ ((eqv d).symm x))) = J.map φ ((eqv d).symm x)
      exact (eqv _e).symm_apply_apply _)
  have hCard' : HasCardinalLT shape.toSSet.N κ :=
    hasCardinalLT_nonDegenerate_of_epi eIso.inv hJ
  exact ⟨shape, eIso, hCard'⟩

/-- Every `u`-small simplicial set `K` has a `u`-small right cone `K▷`. -/
private theorem small_simplicialRightCone (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} (simplicialRightCone K) := by
  let e : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialRightCone (FunctorToTypes.shrink.{u} K)) ≅
      simplicialRightCone K :=
    (uliftJoinStdIso.{u, u + 1} (FunctorToTypes.shrink.{u} K) ⦋0⦌) ≪≫
      simplicialRightConeFunctor.mapIso (IndAmbient.shrinkLiftIso.{u, u + 1} K)
  intro d
  let : Small.{u} (((SSet.uliftFunctor.{u + 1, u}).obj
      (simplicialRightCone (FunctorToTypes.shrink.{u} K))).obj d) := by
    change Small.{u} (ULift.{u + 1} ((simplicialRightCone (FunctorToTypes.shrink.{u} K)).obj d))
    infer_instance
  exact small_of_injective (e.app d).symm.toEquiv.injective

/-- For a `u`-small `K` and target `D` admitting `u`-small colimits, the full subcategory
`colimitDiagrams K D ⊆ Fun(K▷, D)` is stable under `u`-small colimits, hence admits `u`-small
colimits and its inclusion preserves them. -/
private theorem isStableUnderSmallColimits_colimitDiagrams {K D : SSet.{u + 1}} [D.Quasicategory]
    [FunctorToTypes.Small.{u} K] (hD : AdmitsSmallColimits.{u, u + 1} D) :
    IsStableUnderSmallColimits.{u, u + 1}
      (fun c : (functorSimplicialSet (simplicialJoin K (Δ[0] : SSet.{u + 1})) D).HomotopyCategory ↦
        IsColimitDiagram (functorSimplicialSetVertexEquiv (simplicialJoin K (Δ[0] : SSet.{u + 1}))
          D (SSet.HomotopyCategory.objEquiv c))) := by
  let P : ObjectProperty
      (functorSimplicialSet (simplicialJoin K (Δ[0] : SSet.{u + 1})) D).HomotopyCategory :=
    fun c ↦ IsColimitDiagram
      (functorSimplicialSetVertexEquiv (simplicialJoin K (Δ[0] : SSet.{u + 1})) D
        (SSet.HomotopyCategory.objEquiv c))
  intro L _ p c hp hc
  have hPointwise : ∀ x : (simplicialRightCone K) _⦋0⦌, IsColimitDiagram (c ≫ evalAtVertex x D) :=
    (isColimitDiagram_functorCategory_iff hD c).1 hc
  have hBase : ∀ l : L _⦋0⦌, IsColimitDiagram
      ((functionSpaceVertexEquiv (simplicialRightCone K) D).symm
        ((simplicialRightConeDiagram.app L ≫ c).app (op ⦋0⦌) l)) := by
    intro l
    have hl : (simplicialRightConeDiagram.app L ≫ c).app (op ⦋0⦌) l = (p.app (op ⦋0⦌) l).val :=
      ConcreteCategory.congr_hom (congr_app hp (op ⦋0⦌)) l
    rw [hl]
    exact (mem_colimitDiagrams_vertex _).1 (p.app (op ⦋0⦌) l).property
  have hApex : IsColimitDiagram
      ((functionSpaceVertexEquiv (simplicialRightCone K) D).symm (colimitConeApex c)) := by
    have h := isColimitDiagram_comp_of_pointwise (𝟙 (simplicialRightCone K)) c
      (fun x ↦ hPointwise x) (fun l ↦
        (congrArg (IsColimitDiagram (K := K)) (Category.id_comp _)).mpr (hBase l))
    exact (congrArg (IsColimitDiagram (K := K)) (Category.id_comp _)).mp h
  have hMem : ∀ x : (simplicialRightCone L) _⦋0⦌,
      P (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) x)) := by
    intro x
    rcases simplicialJoin_vertex_mem_range L (Δ[0] : SSet.{u + 1}) x with ⟨l, rfl⟩ | ⟨y, rfl⟩
    · exact hBase l
    · have hy : c.app (op ⦋0⦌) ((simplicialJoinInr L (Δ[0] : SSet.{u + 1})).app (op ⦋0⦌) y) =
          colimitConeApex c :=
        congrArg (fun z ↦ (simplicialJoinInr L (Δ[0] : SSet.{u + 1}) ≫ c).app (op ⦋0⦌) z)
          (stdSimplex.objEquiv.injective
            (SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _)))
      change IsColimitDiagram ((functionSpaceVertexEquiv (simplicialRightCone K) D).symm
        (c.app (op ⦋0⦌) _))
      rw [hy]
      exact hApex
  refine ⟨Subcomplex.lift c (range_le_fullSubcategory_of_vertices P c hMem), ?_,
    Subcomplex.lift_ι c _⟩
  apply (cancel_mono (fullSubcategory _ P).ι).1
  rw [Category.assoc, Subcomplex.lift_ι, hp]

private theorem preservesSmallColimits_colimitDiagrams_ι {K D : SSet.{u + 1}} [D.Quasicategory]
    [FunctorToTypes.Small.{u} K] (hD : AdmitsSmallColimits.{u, u + 1} D) :
    PreservesSmallColimits.{u, u + 1} (colimitDiagrams K D).ι := by
  let : (functorSimplicialSet (simplicialJoin K (Δ[0] : SSet.{u + 1})) D).Quasicategory :=
    functorSimplicialSet_quasicategory _ D
  intro L _ q hq
  exact (IsStableUnderSmallColimits.isColimitDiagram_comp_ι_iff
    (isStableUnderSmallColimits_colimitDiagrams (K := K) hD)
    (admitsSmallColimits_functorCategory _ hD) q).2 hq

private theorem isAccessibleQuasicategory_of_categoricalEquivalences_back {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : SSet.categoricalEquivalences e)
    (hD : IsAccessibleQuasicategory.{u, v} D) : IsAccessibleQuasicategory.{u, v} C := by
  obtain ⟨g, h1, h2⟩ := (SSet.categoricalEquivalences_iff_exists_inverse e).1 he
  have hg : SSet.categoricalEquivalences g :=
    categoricalEquivalences_of_homotopyInverse_local
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h2)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h1)
  exact hD.of_categoricalEquivalences hg

private theorem isAccessibleFunctor_colimitDiagrams_ι {K D : SSet.{u + 1}} [D.Quasicategory]
    [FunctorToTypes.Small.{u} K] (hD : AdmitsSmallColimits.{u, u + 1} D) :
    IsAccessibleFunctor.{u, u + 1} (colimitDiagrams K D).ι := by
  let : (functorSimplicialSet (simplicialJoin K (Δ[0] : SSet.{u + 1})) D).Quasicategory :=
    functorSimplicialSet_quasicategory _ D
  let : (colimitDiagrams K D : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hECol : AdmitsSmallColimits.{u, u + 1} (colimitDiagrams K D : SSet.{u + 1}) :=
    IsStableUnderSmallColimits.admitsSmallColimits
      (@isStableUnderSmallColimits_colimitDiagrams.{u} K D _ ‹_› hD)
      (admitsSmallColimits_functorCategory (simplicialJoin K (Δ[0] : SSet.{u + 1})) hD)
  have hPres : PreservesSmallColimits.{u, u + 1} (colimitDiagrams K D).ι :=
    @preservesSmallColimits_colimitDiagrams_ι.{u} K D _ ‹_› hD
  exact ⟨Cardinal.aleph0,
    ⟨⟨inferInstance, Cardinal.isRegular_aleph0, fun {L} _ _ d ↦ @hECol L ‹_› d⟩,
      inferInstance, fun {L} _ _ c hc ↦ @hPres L ‹_› c hc⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isAccessibleFunctor_pre_of_admitsSmallColimits {A B D : SSet.{u + 1}}
    [D.Quasicategory] (hD : AdmitsSmallColimits.{u, u + 1} D) (q : A ⟶ B) :
    IsAccessibleFunctor.{u, u + 1} ((pre q).app D) := by
  let : ((ihom A).obj D).Quasicategory := functorSimplicialSet_quasicategory A D
  let : ((ihom B).obj D).Quasicategory := functorSimplicialSet_quasicategory B D
  refine ⟨Cardinal.aleph0,
    ⟨⟨inferInstance, Cardinal.isRegular_aleph0, fun {L} _ _ d ↦
      @admitsSmallColimits_functorCategory.{u, u + 1} B D _ hD L ‹_› d⟩,
      inferInstance, fun {L} _ _ c hc ↦ ?_⟩⟩
  refine (isColimitDiagram_functorCategory_iff hD (c ≫ (pre q).app D)).2 fun x ↦ ?_
  have hEv : (pre q).app D ≫ evalAtVertex x D = evalAtVertex (q.app (op ⦋0⦌) x) D :=
    ParametrizedFatOvercategory.pre_eval q x
  have hComp : (c ≫ (pre q).app D) ≫ evalAtVertex x D = c ≫ evalAtVertex (q.app (op ⦋0⦌) x) D := by
    rw [Category.assoc, hEv]
  exact (congrArg (IsColimitDiagram (K := L)) hComp).mpr
    ((isColimitDiagram_functorCategory_iff hD c).1 hc (q.app (op ⦋0⦌) x))

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.5.3.8 for arbitrary presentable `C, D : SSet.{u + 1}` modulo only
`AccessibleJoyalPullbackStatement` (HTT Proposition 5.4.6.6).**
All other prerequisites (Definition 5.4.2.1 `Ind_κ`, Proposition 5.3.5.10, Lemma 5.4.7.2,
Proposition 5.4.7.10 modulo 5.4.6.6, Proposition 5.5.1.9, and Proposition 5.5.3.6 for presentable
targets) are discharged unconditionally. -/
theorem isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors_of_joyalPullback
    (hPull : AccessibleJoyalPullbackStatement.{u, u + 1})
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C)
    (hD : IsIndAccessible.{u} D ∧ AdmitsSmallColimits.{u, u + 1} D) :
    IsIndAccessible.{u} (colimitPreservingFunctors.{u, u + 1} C D : SSet.{u + 1}) ∧
      AdmitsSmallColimits.{u, u + 1} (colimitPreservingFunctors.{u, u + 1} C D : SSet.{u + 1}) := by
  obtain ⟨κ, hCκ⟩ := hC.1
  obtain ⟨S, hSq, hSClosed, eFun, heFun⟩ :=
    exists_kappaClosed_smallModel_and_funLEquivalence ⟨hCκ, hC.2⟩ hD.2
  let : S.Quasicategory := hSq
  have hκ := hSClosed.isRegular
  let U := SSet.uliftFunctor.{u + 1, u}
  let : FunctorToTypes.Small.{u} (U.obj S) := fun _ ↦
    small_of_injective (f := ULift.down) ULift.down_injective
  let : ((ihom (U.obj S)).obj D).Quasicategory := functorSimplicialSet_quasicategory _ D
  let : (colimitPreservingFunctors.{u, u + 1} C D : SSet.{u + 1}).Quasicategory :=
    colimitPreservingFunctors_quasicategory C D
  let : (functorsPreservingColimits (fun K ↦ IsKappaSmall K κ) (U.obj S) D :
      SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hFunSDPres : IsIndAccessible.{u} ((ihom (U.obj S)).obj D) ∧
      AdmitsSmallColimits.{u, u + 1} ((ihom (U.obj S)).obj D) :=
    isIndAccessible_and_admitsSmallColimits_functorQuasicategory_of_small (U.obj S) hD
  have hFunSDAcc : IsAccessibleQuasicategory.{u, u + 1} ((ihom (U.obj S)).obj D) :=
    isIndAccessible_iff.1 hFunSDPres.1
  -- Express `Fun^{κ-rex}(U.obj S, D)` as a `Type u`-indexed intersection of replete accessible
  -- full subcategories `P t`, one for each `SmallColimitCone S κ`.
  let P : SmallColimitCone S κ → ObjectProperty ((ihom (U.obj S)).obj D).HomotopyCategory :=
    fun t x ↦ IsColimitDiagram
      (IndAmbient.liftCone.{u, u + 1} t.cone ≫
        (functionSpaceVertexEquiv (U.obj S) D).symm (SSet.HomotopyCategory.objEquiv x))
  have hPClosed (t : SmallColimitCone S κ) : (P t).IsClosedUnderIsomorphisms := by
    constructor
    intro X Y iso hX
    induction X using SSet.HomotopyCategory.rec with
    | mk x =>
      induction Y using SSet.HomotopyCategory.rec with
      | mk y =>
        have hHom : AreHomotopic
            ((functionSpaceVertexEquiv (U.obj S) D).symm x)
            ((functionSpaceVertexEquiv (U.obj S) D).symm y) := by
          rw [areHomotopic_iff_functionSpaceIsoClass_eq]
          apply Quotient.sound
          change Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv _ D
              ((functionSpaceVertexEquiv _ D).symm x)) ≅
            HomotopyCategory.mk (functionSpaceVertexEquiv _ D
              ((functionSpaceVertexEquiv _ D).symm y)))
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact ⟨iso⟩
        exact (isColimitDiagram_iff_of_areHomotopic
          (hHom.comp_left (IndAmbient.liftCone.{u, u + 1} t.cone))).1 hX
  have hPAcc (t : SmallColimitCone S κ) :
      IsAccessibleFullSubcategory.{u} ((ihom (U.obj S)).obj D) (P t) := by
    let K := U.obj t.shape.toSSet
    let : FunctorToTypes.Small.{u} K := fun _ ↦
      small_of_injective (f := ULift.down) ULift.down_injective
    let : FunctorToTypes.Small.{u} (simplicialRightCone K) := small_simplicialRightCone K
    let q : simplicialRightCone K ⟶ U.obj S := IndAmbient.liftCone.{u, u + 1} t.cone
    let E := colimitDiagrams K D
    let : (functorSimplicialSet (simplicialJoin K (Δ[0] : SSet.{u + 1})) D).Quasicategory :=
      functorSimplicialSet_quasicategory _ D
    let : (functorSimplicialSet K D).Quasicategory := functorSimplicialSet_quasicategory K D
    let : (E : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    let : ((ihom K).obj D).Quasicategory := functorSimplicialSet_quasicategory K D
    let : ((ihom (simplicialRightCone K)).obj D).Quasicategory :=
      functorSimplicialSet_quasicategory _ D
    let : (fullSubcategory ((ihom (U.obj S)).obj D) (P t) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    -- Lift `ι ≫ pre(q)` into `colimitDiagrams K D`.
    have hLiftRange : Subcomplex.range
        ((fullSubcategory ((ihom (U.obj S)).obj D) (P t)).ι ≫ (pre q).app D) ≤ E := by
      apply range_le_fullSubcategory_of_vertices
      intro x
      change IsColimitDiagram ((functionSpaceVertexEquiv (simplicialRightCone K) D).symm
        (((pre q).app D).app (op ⦋0⦌) x.val))
      have hx := (mem_fullSubcategory_obj_zero (P t) x.val).1 x.property
      have hEq : (functionSpaceVertexEquiv (simplicialRightCone K) D).symm
          (((pre q).app D).app (op ⦋0⦌) x.val) =
          q ≫ (functionSpaceVertexEquiv (U.obj S) D).symm x.val := by
        have h := functionSpaceVertexEquiv_pre q ((functionSpaceVertexEquiv (U.obj S) D).symm x.val)
        rw [Equiv.apply_symm_apply] at h
        rw [h, Equiv.symm_apply_apply]
      rw [hEq]
      exact hx
    let a : (fullSubcategory ((ihom (U.obj S)).obj D) (P t) : SSet.{u + 1}) ⟶ E :=
      Subcomplex.lift ((fullSubcategory ((ihom (U.obj S)).obj D) (P t)).ι ≫ (pre q).app D)
        hLiftRange
    have hSquare : IsPullback a (fullSubcategory ((ihom (U.obj S)).obj D) (P t)).ι
        E.ι ((pre q).app D) := by
      refine ⟨⟨Subcomplex.lift_ι _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ ?lift) ?fst ?snd ?uniq⟩⟩
      case lift =>
        refine Subcomplex.lift s.snd ?_
        apply range_le_fullSubcategory_of_vertices
        intro v
        have hcond := ConcreteCategory.congr_hom (congr_app s.condition (op ⦋0⦌)) v
        change E.ι.app (op ⦋0⦌) (s.fst.app (op ⦋0⦌) v) =
          ((pre q).app D).app (op ⦋0⦌) (s.snd.app (op ⦋0⦌) v) at hcond
        have hmem : ((pre q).app D).app (op ⦋0⦌) (s.snd.app (op ⦋0⦌) v) ∈ E.obj (op ⦋0⦌) :=
          hcond ▸ (s.fst.app (op ⦋0⦌) v).property
        have hCol : IsColimitDiagram ((functionSpaceVertexEquiv (simplicialRightCone K) D).symm
            (((pre q).app D).app (op ⦋0⦌) (s.snd.app (op ⦋0⦌) v))) :=
          (mem_colimitDiagrams_vertex _).1 hmem
        have hEq : (functionSpaceVertexEquiv (simplicialRightCone K) D).symm
            (((pre q).app D).app (op ⦋0⦌) (s.snd.app (op ⦋0⦌) v)) =
            q ≫ (functionSpaceVertexEquiv (U.obj S) D).symm (s.snd.app (op ⦋0⦌) v) := by
          have h := functionSpaceVertexEquiv_pre q
            ((functionSpaceVertexEquiv (U.obj S) D).symm (s.snd.app (op ⦋0⦌) v))
          rw [Equiv.apply_symm_apply] at h
          rw [h, Equiv.symm_apply_apply]
        change IsColimitDiagram (q ≫ (functionSpaceVertexEquiv (U.obj S) D).symm (s.snd.app (op ⦋0⦌) v))
        rwa [← hEq]
      case fst =>
        intro s
        apply (cancel_mono E.ι).1
        rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, s.condition]
      case snd =>
        intro s
        exact Subcomplex.lift_ι _ _
      case uniq =>
        intro s m _ hm
        apply (cancel_mono (fullSubcategory ((ihom (U.obj S)).obj D) (P t)).ι).1
        exact hm.trans (Subcomplex.lift_ι _ _).symm
    let Qcol : ObjectProperty ((ihom (simplicialRightCone K)).obj D).HomotopyCategory :=
      fun c ↦ IsColimitDiagram
        (functorSimplicialSetVertexEquiv (simplicialRightCone K) D (SSet.HomotopyCategory.objEquiv c))
    have hEClosed : Qcol.IsClosedUnderIsomorphisms := by
      constructor
      intro X Y iso hX
      induction X using SSet.HomotopyCategory.rec with
      | mk x =>
        induction Y using SSet.HomotopyCategory.rec with
        | mk y =>
          have hHom : AreHomotopic
              ((functionSpaceVertexEquiv (simplicialRightCone K) D).symm x)
              ((functionSpaceVertexEquiv (simplicialRightCone K) D).symm y) := by
            rw [areHomotopic_iff_functionSpaceIsoClass_eq]
            apply Quotient.sound
            change Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv _ D
                ((functionSpaceVertexEquiv _ D).symm x)) ≅
              HomotopyCategory.mk (functionSpaceVertexEquiv _ D
                ((functionSpaceVertexEquiv _ D).symm y)))
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact ⟨iso⟩
          exact (isColimitDiagram_iff_of_areHomotopic hHom).1 hX
    have hCart : IsJoyalHomotopyCartesian a (fullSubcategory ((ihom (U.obj S)).obj D) (P t)).ι
        E.ι ((pre q).app D) :=
      IsJoyalHomotopyCartesian.of_isPullback hSquare
        (categoricalFibrations_fullSubcategory Qcol (fun e h ↦ Qcol.prop_of_iso e h))
    have hFunKDAcc : IsAccessibleQuasicategory.{u, u + 1} ((ihom K).obj D) :=
      isIndAccessible_iff.1
        (isIndAccessible_and_admitsSmallColimits_functorQuasicategory_of_small K hD).1
    have hFunConeAcc : IsAccessibleQuasicategory.{u, u + 1} ((ihom (simplicialRightCone K)).obj D) :=
      isIndAccessible_iff.1
        (isIndAccessible_and_admitsSmallColimits_functorQuasicategory_of_small
          (simplicialRightCone K) hD).1
    have hEAcc : IsAccessibleQuasicategory.{u, u + 1} (E : SSet.{u + 1}) :=
      isAccessibleQuasicategory_of_categoricalEquivalences_back
        (categoricalEquivalences_colimitDiagramRestriction (fun d ↦ hD.2 d)) hFunKDAcc
    have hEιAcc : IsAccessibleFunctor.{u, u + 1} E.ι :=
      isAccessibleFunctor_colimitDiagrams_ι (K := K) hD.2
    have hPreAcc : IsAccessibleFunctor.{u, u + 1} ((pre q).app D) :=
      isAccessibleFunctor_pre_of_admitsSmallColimits hD.2 q
    obtain ⟨hPtAcc, hPtFun⟩ := hPull hCart hEAcc hFunSDAcc hFunConeAcc hEιAcc hPreAcc
    refine ⟨hPtAcc, ?_⟩
    have h := ((hPtFun _ hPtAcc (𝟙 _)).1 hPtAcc.isAccessibleFunctor_id).2
    rwa [Category.id_comp] at h
  have hInter : IsAccessibleFullSubcategory.{u} ((ihom (U.obj S)).obj D) (fun x ↦ ∀ t, P t x) :=
    @IsAccessibleFullSubcategory.iInter.{u, u + 1} _ accessibleProductsStatement_holds hPull
      ((ihom (U.obj S)).obj D) _ hFunSDAcc (SmallColimitCone S κ) P hPClosed hPAcc
  -- Identify `intersectionSubcategory P` with `Fun^{κ-rex}(U.obj S, D)`.
  have hSubEq : intersectionSubcategory P =
      functorsPreservingColimits (fun K ↦ IsKappaSmall K κ) (U.obj S) D := by
    unfold intersectionSubcategory functorsPreservingColimits
    congr 1
    funext x
    let F : U.obj S ⟶ D := (functionSpaceVertexEquiv (U.obj S) D).symm (SSet.HomotopyCategory.objEquiv x)
    apply propext
    change (∀ t : SmallColimitCone S κ, IsColimitDiagram (IndAmbient.liftCone.{u, u + 1} t.cone ≫ F)) ↔
      PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) F
    rw [preservesColimitsIndexedBy_isKappaSmall_lift_iff]
    constructor
    · intro h J hJ q hq
      obtain ⟨shape, eJ, hCard⟩ := exists_smallSSetData_iso hκ hJ
      let q' : simplicialRightCone shape.toSSet ⟶ S := simplicialRightConeFunctor.map eJ.hom ≫ q
      have hq' : IsColimitDiagram q' :=
        (isColimitDiagram_restrict_iff (isCofinal_of_isIso eJ.hom) q).1 hq
      let t : SmallColimitCone S κ := ⟨shape, hCard, q', hq'⟩
      have ht := h t
      have hLiftEq : IndAmbient.liftCone.{u, u + 1} q' =
          simplicialRightConeFunctor.map (U.map eJ.hom) ≫ IndAmbient.liftCone.{u, u + 1} q :=
        (IndAmbient.liftCone_naturality.{u, u + 1} eJ.hom q).symm
      rw [hLiftEq, Category.assoc] at ht
      exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso (U.map eJ.hom))
        (IndAmbient.liftCone.{u, u + 1} q ≫ F)).2 ht
    · intro h t
      exact h t.hCard t.cone t.isColim
  have hKappaRexAcc : IsAccessibleQuasicategory.{u, u + 1}
      (functorsPreservingColimits (fun K ↦ IsKappaSmall K κ) (U.obj S) D : SSet.{u + 1}) :=
    hSubEq ▸ hInter.1
  have hFunLAcc : IsAccessibleQuasicategory.{u, u + 1}
      (colimitPreservingFunctors.{u, u + 1} C D : SSet.{u + 1}) :=
    isAccessibleQuasicategory_of_categoricalEquivalences_back heFun hKappaRexAcc
  exact ⟨isIndAccessible_iff.2 hFunLAcc, admitsSmallColimits_colimitPreservingFunctors C hD.2⟩

/-- **HTT Remark 5.5.3.9 internal-hom closure in `Pr^L` for arbitrary presentable
`C, C', D : SSet.{u + 1}` modulo only `AccessibleJoyalPullbackStatement` (HTT Proposition 5.4.6.6).**
`Fun^L(C, D)`, `Fun^L(C', Fun^L(C, D))`, and `Fun^{L,L}(C × C', D)` are all presentable in the
literal `Ind_κ` sense, with `funLCurryingIso_of_isIndPresentable` exhibiting
`Fun^L(C', Fun^L(C, D)) ≅ Fun^{L,L}(C × C', D)`. -/
theorem isIndAccessible_and_admitsSmallColimits_funLL_of_joyalPullback
    (hPull : AccessibleJoyalPullbackStatement.{u, u + 1})
    {C C' D : SSet.{u + 1}} [C.Quasicategory] [C'.Quasicategory] [D.Quasicategory]
    (hC : IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C)
    (hC' : IsIndAccessible.{u} C' ∧ AdmitsSmallColimits.{u, u + 1} C')
    (hD : IsIndAccessible.{u} D ∧ AdmitsSmallColimits.{u, u + 1} D) :
    (IsIndAccessible.{u} (funL.{u, u + 1} C D : SSet.{u + 1}) ∧
        AdmitsSmallColimits.{u, u + 1} (funL.{u, u + 1} C D : SSet.{u + 1})) ∧
      (IsIndAccessible.{u} (funL.{u, u + 1} C' (funL.{u, u + 1} C D : SSet.{u + 1}) :
          SSet.{u + 1}) ∧
        AdmitsSmallColimits.{u, u + 1} (funL.{u, u + 1} C' (funL.{u, u + 1} C D : SSet.{u + 1}) :
          SSet.{u + 1})) ∧
      (IsIndAccessible.{u} (funLL.{u, u + 1} C C' D : SSet.{u + 1}) ∧
        AdmitsSmallColimits.{u, u + 1} (funLL.{u, u + 1} C C' D : SSet.{u + 1})) := by
  have h1 : IsIndAccessible.{u} (funL.{u, u + 1} C D : SSet.{u + 1}) ∧
      AdmitsSmallColimits.{u, u + 1} (funL.{u, u + 1} C D : SSet.{u + 1}) :=
    isIndAccessible_and_admitsSmallColimits_funL_of_colimitPreservingFunctors
      (isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors_of_joyalPullback
        hPull hC hD)
  let : (funL.{u, u + 1} C D : SSet.{u + 1}).Quasicategory := quasicategory_funL C D
  have h2 : IsIndAccessible.{u} (funL.{u, u + 1} C' (funL.{u, u + 1} C D : SSet.{u + 1}) :
        SSet.{u + 1}) ∧
      AdmitsSmallColimits.{u, u + 1} (funL.{u, u + 1} C' (funL.{u, u + 1} C D : SSet.{u + 1}) :
        SSet.{u + 1}) :=
    isIndAccessible_and_admitsSmallColimits_funL_of_colimitPreservingFunctors
      (isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors_of_joyalPullback
        hPull hC' h1)
  let : (funL.{u, u + 1} C' (funL.{u, u + 1} C D : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    quasicategory_funL C' _
  let : (funLL.{u, u + 1} C C' D : SSet.{u + 1}).Quasicategory := quasicategory_funLL C C' D
  have h3 : IsIndAccessible.{u} (funLL.{u, u + 1} C C' D : SSet.{u + 1}) ∧
      AdmitsSmallColimits.{u, u + 1} (funLL.{u, u + 1} C C' D : SSet.{u + 1}) :=
    isPresentableQuasicategory_iff_isIndAccessible.1
      ((isPresentableQuasicategory_iff_of_categoricalEquivalences
        (categoricalEquivalences_funLCurryingIso_hom.{u, u + 1} (C := C) (C' := C') hD.2)).1
        (isPresentableQuasicategory_iff_isIndAccessible.2 h2))
  exact ⟨h1, h2, h3⟩

end

end HigherToposTheory.LiteralColimitPreservingPresentability

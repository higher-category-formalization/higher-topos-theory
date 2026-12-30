module

public import HigherToposTheory.Chapter4.CoequalizerCoproductColimits
public import HigherToposTheory.Chapter4.FullKappaSmallColimitPreservation
public import HigherToposTheory.Chapter6.EtaleCoequalizerGroupoidReduction
public import HigherToposTheory.Chapter6.EtaleCoproducts
public import HigherToposTheory.Chapter6.EtaleGroupoidResolution
import all HigherToposTheory.Chapter1.AugmentedOrdinalCuts
import all HigherToposTheory.Chapter4.CoequalizerColimitDecomposition
import all HigherToposTheory.Chapter6.CartesianEdgeColimits
import all HigherToposTheory.Chapter6.CoequalizerSimplicialResolution
import all HigherToposTheory.Chapter6.SimplicialCoskeleton
import all HigherToposTheory.Chapter6.UniversalColimitsLocalization
import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.KappaSmallColimitPreservation
import HigherToposTheory.Chapter4.KappaSmallColimits
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter6.InfinityToposCountableLimits
import HigherToposTheory.Chapter6.SmallLimitReduction
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Capstone small-colimits assembly for `RTop^ét` (HTT Theorem 6.3.5.13 & Remark 6.3.5.2(c))

This module connects the full `RTop^ét` colimit chain:

1. **General coequalizer + small-coproduct assembly (HTT Propositions 4.4.2.6, 4.4.2.7, 4.4.3.2):**
   - `preservesPushouts_of_preservesCoequalizers`: any functor between quasicategories preserving
     coequalizers and `κ`-small coproducts (`ℵ₀ ≤ κ`) preserves pushouts;
   - `admitsSmallColimits_of_admitsCoequalizers_and_admitsSmallCoproducts` and
     `preservesSmallColimits_of_preservesCoequalizers_and_preservesSmallCoproducts`: combining
     `AdmitsCoequalizers` / `PreservesCoequalizers` with `AdmitsSmallCoproducts` /
     `PreservesSmallCoproducts` yields `PresheafAmbient.AdmitsSmallColimits` and
     `PresheafAmbient.PreservesSmallColimits` across all `u`-small shapes.
2. **Groupoid-resolution bridge (`EtaleGroupoidResolution` → `EtaleCoequalizerGroupoidReduction`):**
   - `nonempty_etaleGroupoidResolution_of_inputs` discharges the `hRes` hypothesis of
     `etaleCoequalizerLeg_of_etaleGroupoidRealizations` directly from
     `EtaleGroupoidResolution.exists_etaleGroupoidResolution` (modulo `EtaleSheafInputs`);
   - `etaleCoequalizerLeg_of_inputs` and `range_coequalizerCone_le_rTopEt_of_inputs` conclude that
     every coequalizer cone in `RTop` of a parallel pair in `RTop^ét` factors completely through
     `RTop^ét`, modulo `(EtaleSheafInputs, EtaleGroupoidRealizationEtale)`.
3. **Assertion `(*)` (étale colimit detection, HTT pp. 623–624) & coequalizer creation/preservation:**
   - `EtaleColimitEdgeDetection` isolates assertion `(*)` of HTT Theorem 6.3.5.13;
   - `exists_isCoequalizerDiagram_rTopEt`, `admitsCoequalizers_rTopEt`, and
     `preservesCoequalizers_rTopEt_ι` create and preserve coequalizers in `RTop^ét`.
4. **Full HTT Theorem 6.3.5.13 & Remark 6.3.5.2(c) assembly (explicitly conditional on
   `(EtaleSheafInputs, EtaleGroupoidRealizationEtale, EtaleColimitEdgeDetection)`):**
   - `admitsSmallColimits_rTopEt`, `preservesSmallColimits_rTopEt_ι`,
     `colimitLeg_mem_rTopEt_of_smallDiagram`, and `etaleSmallColimits_and_remark_6_3_5_2_c`.

## Attribution

- Proof architecture and decomposition of HTT Theorem 6.3.5.13 & Lemma 6.3.5.15: `@Yonoha`,
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4060#issuecomment-8021263839`
  and
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3692#issuecomment-8026965681`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.CartesianEdgeColimits
open HigherToposTheory.GroupoidResolution
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.EtaleGroupoidResolution
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory.EtaleSmallColimitsAssembly

noncomputable section

/-! ### Section 1: General `AdmitsSmallColimits` / `PreservesSmallColimits` from coequalizers + small coproducts -/

/-- A functor `f : C ⟶ D` preserves coequalizers if it carries every colimit cone on
`coequalizerShape` to a colimit cone. -/
@[expose] def PreservesCoequalizers {C D : SSet.{v}} (f : C ⟶ D) : Prop :=
  ∀ q : simplicialRightCone coequalizerShape.{v} ⟶ C,
    IsColimitDiagram q → IsColimitDiagram (q ≫ f)

/-- **Pushout preservation from coequalizer + `κ`-small coproduct preservation.**
Unconditional for any functor `f : C ⟶ D` between quasicategories where `C` admits coequalizers
and `κ`-small coproducts (`ℵ₀ ≤ κ`). Uses the exact horn-coequalizer decomposition of HTT
Proposition 4.4.3.2 (`CoequalizerCoproductColimits.exists_pushoutConeComparison`) and transfers
HTT Proposition 4.4.3.1 (`colimitComparison_of_rightAnodyne`) along `P ≫ f`. -/
theorem preservesPushouts_of_preservesCoequalizers {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (hCoeq : AdmitsCoequalizers C) (hCoprod : AdmitsKappaSmallCoproducts C κ)
    {f : C ⟶ D} (hfCoeq : PreservesCoequalizers f)
    (hfCoprod : PreservesKappaSmallCoproducts f κ) :
    PreservesPushouts f := by
  intro q hq
  let p : (Λ[2, 0] : SSet.{v}) ⟶ C := simplicialJoinInl (Λ[2, 0] : SSet.{v}) Δ[0] ≫ q
  have hBool : HasCardinalLT (ULift.{v} Bool) κ := hasCardinalLT_of_finite (ULift.{v} Bool) κ hκ
  obtain ⟨cA, hA, hcA⟩ := exists_isColimitDiagram_stdSimplex 0 (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ p)
  obtain ⟨cK, hK, hcK⟩ := exists_isColimitDiagram_sigma_of_admitsKappaSmallCoproducts
    hCoprod hBool (fun _ ↦ exists_isColimitDiagram_stdSimplex 1)
    (Sigma.desc fun b ↦ CoequalizerCoproductColimits.hornEdge b ≫ p)
  obtain ⟨P, hP, hPA, hPK, hComp⟩ :=
    CoequalizerCoproductColimits.exists_pushoutConeComparison p cA cK hA hK hcA hcK
  let j := DiagramDecomposition.nerveInclusion CoequalizerCoproductColimits.hornDecomposition.{v}
  obtain ⟨c, hc⟩ := hCoeq (j ≫ P)
  obtain ⟨d, q', hd, hquot, hq'Base, hq'Col, -, -⟩ := hComp c hc
  -- It suffices to show `q' ≫ f` is a pushout cone in `D`, since `q` and `q'` share base `p`.
  refine isColimitDiagram_comp_of_same_base f hq'Col hq hq'Base.symm ?_
  -- Postcompose the decomposition extension `P` with `f` and check both piece cones in `D`.
  have hcAf : IsColimitDiagram (cA ≫ f) := isColimitDiagram_postcomp_stdSimplex f 0 cA hcA
  have hcKf : IsColimitDiagram (cK ≫ f) :=
    isColimitDiagram_postcomp_sigma_of_preservesKappaSmallCoproducts hfCoprod hBool
      (fun _ r ↦ by
        obtain ⟨rBar, hrBar, hCol⟩ := exists_isColimitDiagram_stdSimplex 1 r
        exact ⟨rBar, hrBar, hCol, isColimitDiagram_postcomp_stdSimplex f 1 rBar hCol⟩)
      cK hcK
  have hPf : DiagramDecomposition.prefixInclusion CoequalizerCoproductColimits.hornDecomposition.{v} ≫
      (P ≫ f) = (CoequalizerCoproductColimits.hornQuotientIso.hom ≫ p) ≫ f := by
    rw [← Category.assoc, hP]
  have hPiecesD : ∀ idx, IsColimitDiagram
      (DiagramDecomposition.coneMap CoequalizerCoproductColimits.hornDecomposition.{v} idx ≫
        (P ≫ f)) := by
    rintro ⟨idx⟩
    cases idx
    · refine Eq.mp (congrArg IsColimitDiagram ?_) hcAf
      exact (congrArg (· ≫ f) hPA.symm).trans (Category.assoc _ _ _)
    · refine Eq.mp (congrArg IsColimitDiagram ?_) hcKf
      exact (congrArg (· ≫ f) hPK.symm).trans (Category.assoc _ _ _)
  obtain ⟨rD, sD, hrD, hsD, -, -, hcolD⟩ :=
    CoequalizerColimitDecomposition.colimitComparison_of_rightAnodyne
      (CoequalizerCoproductColimits.sourceInclusion.{v} ⟨false⟩)
      (CoequalizerCoproductColimits.sourceInclusion.{v} ⟨true⟩)
      ((CoequalizerCoproductColimits.hornQuotientIso.hom ≫ p) ≫ f) (P ≫ f) hPf hPiecesD
      (CoequalizerColimitDecomposition.isRightAnodyne_nerveInclusion _ _
        CoequalizerCoproductColimits.disjoint_sources)
  -- Push the cocone `d` over `P` forward along `f` to `dD` over `P ≫ f`.
  let dD : (simplicialUndercategory (P ≫ f)) _⦋0⦌ :=
    (simplicialUndercategoryPostcomp P f).app (op ⦋0⦌) d
  have hsD_col : IsInfinityColimit (j ≫ P ≫ f) (sD.app (op ⦋0⦌) dD) := by
    rw [isInfinityColimit_iff_isColimitDiagram]
    have hVal : (simplicialUndercategoryVertexEquiv (j ≫ P ≫ f) (sD.app (op ⦋0⦌) dD)).val =
        (simplicialUndercategoryVertexEquiv (j ≫ P) c).val ≫ f := by
      have hsd : (simplicialUndercategoryChange (r := j ≫ P) P j (𝟙 C)
          (by rw [Category.comp_id])).app (op ⦋0⦌) d = c := hd
      rw [← hsd, hsD]
      have h1 : (simplicialUndercategoryVertexEquiv (j ≫ P ≫ f)
          ((simplicialUndercategoryChange (r := j ≫ P ≫ f) (P ≫ f) j (𝟙 D)
            (by rw [Category.comp_id])).app (op ⦋0⦌) dD)).val =
          simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
            (simplicialUndercategoryVertexEquiv (P ≫ f) dD).val := by
        have hEq := simplicialUndercategoryHomEquiv_change
          (r := j ≫ P ≫ f) (P ≫ f) j (𝟙 D) (by rw [Category.comp_id])
          (SSet.yonedaEquiv.symm dD)
        simpa only [simplicialUndercategoryVertexEquiv_apply_val,
          SSet.yonedaEquiv_symm_comp, Category.comp_id] using hEq
      have h2 : (simplicialUndercategoryVertexEquiv (j ≫ P)
          ((simplicialUndercategoryChange (r := j ≫ P) P j (𝟙 C)
            (by rw [Category.comp_id])).app (op ⦋0⦌) d)).val =
          simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
            (simplicialUndercategoryVertexEquiv P d).val := by
        have hEq := simplicialUndercategoryHomEquiv_change
          (r := j ≫ P) P j (𝟙 C) (by rw [Category.comp_id])
          (SSet.yonedaEquiv.symm d)
        simpa only [simplicialUndercategoryVertexEquiv_apply_val,
          SSet.yonedaEquiv_symm_comp, Category.comp_id] using hEq
      rw [h1, h2, Category.assoc]
      congr 1
      exact simplicialUndercategoryVertexEquiv_postcomp P f d
    rw [hVal]
    exact hfCoeq _ ((isInfinityColimit_iff_isColimitDiagram (j ≫ P) c).1 hc)
  have hrD_col : IsColimitDiagram
      (simplicialUndercategoryVertexEquiv _ (rD.app (op ⦋0⦌) dD)).val :=
    (isInfinityColimit_iff_isColimitDiagram _ _).1 ((hcolD dD).2 hsD_col)
  have hValR : (simplicialUndercategoryVertexEquiv _ (rD.app (op ⦋0⦌) dD)).val =
      simplicialJoinBifunctor.map (CoequalizerCoproductColimits.hornQuotientIso.hom ×ₘ
        𝟙 (Δ[0] : SSet.{v})) ≫ (q' ≫ f) := by
    have h1 : (simplicialUndercategoryVertexEquiv _
        ((simplicialUndercategoryChange (r := (CoequalizerCoproductColimits.hornQuotientIso.hom ≫ p) ≫ f)
          (P ≫ f) (DiagramDecomposition.prefixInclusion _) (𝟙 D)
          (by rw [Category.comp_id, hPf])).app (op ⦋0⦌) dD)).val =
        simplicialJoinBifunctor.map (DiagramDecomposition.prefixInclusion _ ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
          (simplicialUndercategoryVertexEquiv (P ≫ f) dD).val := by
      have hEq := simplicialUndercategoryHomEquiv_change
        (r := (CoequalizerCoproductColimits.hornQuotientIso.hom ≫ p) ≫ f)
        (P ≫ f) (DiagramDecomposition.prefixInclusion _) (𝟙 D)
        (by rw [Category.comp_id, hPf]) (SSet.yonedaEquiv.symm dD)
      simpa only [simplicialUndercategoryVertexEquiv_apply_val,
        SSet.yonedaEquiv_symm_comp, Category.comp_id] using hEq
    have h2 : (simplicialUndercategoryVertexEquiv _
        ((simplicialUndercategoryChange (r := CoequalizerCoproductColimits.hornQuotientIso.hom ≫ p)
          P (DiagramDecomposition.prefixInclusion _) (𝟙 C)
          (by rw [Category.comp_id, hP])).app (op ⦋0⦌) d)).val =
        simplicialJoinBifunctor.map (DiagramDecomposition.prefixInclusion _ ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
          (simplicialUndercategoryVertexEquiv P d).val := by
      have hEq := simplicialUndercategoryHomEquiv_change
        (r := CoequalizerCoproductColimits.hornQuotientIso.hom ≫ p)
        P (DiagramDecomposition.prefixInclusion _) (𝟙 C)
        (by rw [Category.comp_id, hP]) (SSet.yonedaEquiv.symm d)
      simpa only [simplicialUndercategoryVertexEquiv_apply_val,
        SSet.yonedaEquiv_symm_comp, Category.comp_id] using hEq
    rw [hrD, h1, simplicialUndercategoryVertexEquiv_postcomp P f d, ← Category.assoc, ← h2, ← hquot]
    exact Category.assoc _ (q' : simplicialJoin Λ[2, 0].toSSet (Δ[0] : SSet.{v}) ⟶ C) f
  rw [hValR] at hrD_col
  exact (isColimitDiagram_iff_of_iso CoequalizerCoproductColimits.hornQuotientIso (q' ≫ f)).2 hrD_col

/-- Every type `A : Type v` satisfying `HasCardinalLT A κ` for a cardinal `κ : Cardinal.{u}` is
`u`-small (`Small.{u} A`). -/
theorem small_of_hasCardinalLT {A : Type v} {κ : Cardinal.{u}} (h : HasCardinalLT A κ) :
    Small.{u} A := by
  have hlt : Cardinal.lift.{u, v} (Cardinal.mk A) < Cardinal.lift.{v, u} κ := h
  obtain ⟨B, hB⟩ := Quotient.exists_rep κ
  rw [← hB] at hlt
  have hle : Cardinal.lift.{u, v} (Cardinal.mk A) ≤ Cardinal.lift.{v, u} (Cardinal.mk B) :=
    le_of_lt hlt
  rw [← Cardinal.mk_uLift, ← Cardinal.mk_uLift, Cardinal.le_def] at hle
  obtain ⟨f⟩ := hle
  have : Small.{u} (ULift.{v, u} B) := small_of_injective ULift.down_injective
  have : Small.{u} (ULift.{u, v} A) := small_of_injective f.injective
  exact small_of_injective (ULift.up_injective (α := A))

/-- Every `u`-small simplicial set `K : SSet.{v}` (`[FunctorToTypes.Small.{u} K]`) admits a
regular cardinal `κ : Cardinal.{u}` such that `HasCardinalLT K.N κ`. -/
theorem exists_regular_hasCardinalLT_nonDegenerate {K : SSet.{v}} [FunctorToTypes.Small.{u} K] :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧ HasCardinalLT K.N κ := by
  have : Small.{u} (Σ n : SimplexCategoryᵒᵖ, K.obj n) := inferInstance
  have : Small.{u} K.N :=
    small_of_injective (f := fun x : K.N ↦ (⟨op ⦋x.dim⦌, x.simplex⟩ : Σ n : SimplexCategoryᵒᵖ, K.obj n))
      (fun x y h ↦ by
        obtain ⟨nx, ⟨sx, hsx⟩, rfl⟩ := x.mk_surjective
        obtain ⟨ny, ⟨sy, hsy⟩, rfl⟩ := y.mk_surjective
        have hdim : nx = ny := by
          have := congrArg Sigma.fst h
          exact congrArg (fun d : SimplexCategoryᵒᵖ ↦ d.unop.len) this
        subst hdim
        have hs : sx = sy := eq_of_heq (Sigma.ext_iff.1 h).2
        subst hs
        rfl)
  obtain ⟨κ, hκ, h⟩ := HasCardinalLT.exists_regular_cardinal.{u} (Shrink.{u} K.N)
  refine ⟨κ, hκ, ?_⟩
  change Cardinal.lift.{u, v} (Cardinal.mk K.N) < Cardinal.lift.{v, u} κ
  have h1 : Cardinal.lift.{u, v} (Cardinal.mk K.N) =
      Cardinal.lift.{v, u} (Cardinal.mk (Shrink.{u} K.N)) := by
    rw [← Cardinal.mk_uLift, ← Cardinal.mk_uLift]
    exact Cardinal.mk_congr ((Equiv.ulift.trans (equivShrink K.N)).trans Equiv.ulift.symm)
  rw [h1]
  exact Cardinal.lift_strictMono (by simpa only [HasCardinalLT, Cardinal.lift_id] using h)

/-- `AdmitsSmallCoproducts.{u} C` implies `AdmitsKappaSmallCoproducts C κ` for every
`κ : Cardinal.{u}`. -/
theorem admitsKappaSmallCoproducts_of_admitsSmallCoproducts {C : SSet.{v}}
    (h : AdmitsSmallCoproducts.{u} C) (κ : Cardinal.{u}) :
    AdmitsKappaSmallCoproducts C κ := fun A hA X ↦ by
  have : Small.{u} A := small_of_hasCardinalLT hA
  obtain ⟨q, hqBase, hqCol⟩ := h A X
  refine ⟨(simplicialUndercategoryVertexEquiv (discreteDiagram X)).symm ⟨q, hqBase⟩, ?_⟩
  rw [IsCoproduct, isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  exact hqCol

/-- `PreservesSmallCoproducts.{u} f` implies `PreservesKappaSmallCoproducts f κ` for every
`κ : Cardinal.{u}`. -/
theorem preservesKappaSmallCoproducts_of_preservesSmallCoproducts {C D : SSet.{v}} {f : C ⟶ D}
    (h : PreservesSmallCoproducts.{u} f) (κ : Cardinal.{u}) :
    PreservesKappaSmallCoproducts f κ := fun A hA g hg ↦ by
  have : Small.{u} A := small_of_hasCardinalLT hA
  exact h A g hg

/-- **HTT Propositions 4.4.2.6 & 4.4.3.2 for `u`-small diagrams:** a quasicategory admitting
coequalizers and `u`-small coproducts admits all `u`-small colimits. -/
theorem admitsSmallColimits_of_admitsCoequalizers_and_admitsSmallCoproducts {C : SSet.{v}}
    [C.Quasicategory] (hCoeq : AdmitsCoequalizers C) (hCoprod : AdmitsSmallCoproducts.{u} C) :
    PresheafAmbient.AdmitsSmallColimits.{u, v} C := by
  intro K _ d
  obtain ⟨κ, hκ, hK⟩ := exists_regular_hasCardinalLT_nonDegenerate.{u, v} (K := K)
  have hClosed : IsKappaClosed C κ :=
    (isKappaClosed_iff_admitsCoequalizers_and_admitsKappaSmallCoproducts hκ).2
      ⟨hCoeq, admitsKappaSmallCoproducts_of_admitsSmallCoproducts hCoprod κ⟩
  obtain ⟨c, hc⟩ := hClosed.exists_colimit hK d
  exact ⟨(simplicialUndercategoryVertexEquiv d c).val,
    (simplicialUndercategoryVertexEquiv d c).property,
    (isInfinityColimit_iff_isColimitDiagram d c).1 hc⟩

/-- **HTT Propositions 4.4.2.7 & 4.4.3.2 for `u`-small diagrams:** a functor out of a
quasicategory admitting coequalizers and `u`-small coproducts preserves all `u`-small colimits
whenever it preserves coequalizers and `u`-small coproducts. -/
theorem preservesSmallColimits_of_preservesCoequalizers_and_preservesSmallCoproducts
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (hCoeq : AdmitsCoequalizers C) (hCoprod : AdmitsSmallCoproducts.{u} C)
    {f : C ⟶ D} (hfCoeq : PreservesCoequalizers f) (hfCoprod : PreservesSmallCoproducts.{u} f) :
    PresheafAmbient.PreservesSmallColimits.{u, v} f := by
  intro K _ q hq
  obtain ⟨κ, hκ, hK⟩ := exists_regular_hasCardinalLT_nonDegenerate.{u, v} (K := K)
  have hClosed : IsKappaClosed C κ :=
    (isKappaClosed_iff_admitsCoequalizers_and_admitsKappaSmallCoproducts hκ).2
      ⟨hCoeq, admitsKappaSmallCoproducts_of_admitsSmallCoproducts hCoprod κ⟩
  have hfPush : PreservesPushouts f :=
    preservesPushouts_of_preservesCoequalizers hκ.aleph0_le hCoeq
      (admitsKappaSmallCoproducts_of_admitsSmallCoproducts hCoprod κ)
      hfCoeq (preservesKappaSmallCoproducts_of_preservesSmallCoproducts hfCoprod κ)
  have hfκ : PreservesKappaSmallColimits f κ :=
    (preservesKappaSmallColimits_iff_preservesPushouts_and_preservesKappaSmallCoproducts
      hClosed f).2 ⟨hfPush, preservesKappaSmallCoproducts_of_preservesSmallCoproducts hfCoprod κ⟩
  exact isColimitDiagram_postcomp_of_preservesKappaSmallColimits hfκ hK hq

/-! ### Section 2: `WalkingParallelPair ≅ PositiveIndex` and the `EtaleGroupoidResolution` → `EtaleCoequalizerGroupoidReduction` bridge -/

private def posObjOne : AugmentedParallelPair.PositiveIndex.{v} :=
  ⟨op (AsSmall.up.obj .degreeOne), by intro h; cases h⟩

private def posObjZero : AugmentedParallelPair.PositiveIndex.{v} :=
  ⟨op (AsSmall.up.obj .degreeZero), by intro h; cases h⟩

private def posHomLeft : posObjOne.{v} ⟶ posObjZero.{v} :=
  ObjectProperty.homMk (AsSmall.up.map
    (⟨WithInitial.incl.map (SimplexCategory.δ (1 : Fin 2)), fun i j _ ↦
      (Fin.eq_zero i).trans (Fin.eq_zero j).symm⟩ :
      AugmentedParallelPair.degreeZero ⟶ AugmentedParallelPair.degreeOne)).op

private def posHomRight : posObjOne.{v} ⟶ posObjZero.{v} :=
  ObjectProperty.homMk (AsSmall.up.map
    (⟨WithInitial.incl.map (SimplexCategory.δ (0 : Fin 2)), fun i j _ ↦
      (Fin.eq_zero i).trans (Fin.eq_zero j).symm⟩ :
      AugmentedParallelPair.degreeZero ⟶ AugmentedParallelPair.degreeOne)).op

private def walkingParallelPairToPositiveIndex :
    AsSmall.{v} WalkingParallelPair ⥤ AugmentedParallelPair.PositiveIndex.{v} where
  obj x := match AsSmall.down.obj x with
    | WalkingParallelPair.zero => posObjOne
    | WalkingParallelPair.one => posObjZero
  map {x y} f := by
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    obtain ⟨f⟩ := f
    change WalkingParallelPairHom x y at f
    cases f with
    | left => exact posHomLeft
    | right => exact posHomRight
    | id => cases x <;> exact 𝟙 _
  map_id x := by obtain ⟨x⟩ := x; cases x <;> rfl
  map_comp {x y z} f g := by
    obtain ⟨x⟩ := x; obtain ⟨y⟩ := y; obtain ⟨z⟩ := z
    obtain ⟨f⟩ := f; obtain ⟨g⟩ := g
    change WalkingParallelPairHom x y at f
    change WalkingParallelPairHom y z at g
    cases f with
    | left =>
      cases g with
      | id =>
        change posHomLeft = posHomLeft ≫ 𝟙 _
        exact (Category.comp_id _).symm
    | right =>
      cases g with
      | id =>
        change posHomRight = posHomRight ≫ 𝟙 _
        exact (Category.comp_id _).symm
    | id =>
      cases g with
      | left =>
        change posHomLeft = 𝟙 _ ≫ posHomLeft
        exact (Category.id_comp _).symm
      | right =>
        change posHomRight = 𝟙 _ ≫ posHomRight
        exact (Category.id_comp _).symm
      | id =>
        cases x
        · change 𝟙 posObjOne = 𝟙 posObjOne ≫ 𝟙 posObjOne
          exact (Category.id_comp _).symm
        · change 𝟙 posObjZero = 𝟙 posObjZero ≫ 𝟙 posObjZero
          exact (Category.id_comp _).symm

private theorem false_of_posHom_zero_to_one
    (f : (AugmentedParallelPair.degreeOne ⟶ AugmentedParallelPair.degreeZero)) : False := by
  have hcard := Fintype.card_le_of_injective _ f.property
  simp [augmentedOrdinalSize, AugmentedParallelPair.ordinal] at hcard
  exact absurd hcard (by decide)

private theorem hom_degreeOne_eq_id
    (f : (AugmentedParallelPair.degreeOne ⟶ AugmentedParallelPair.degreeOne)) :
    WithInitial.down f.val = 𝟙 ⦋1⦌ := by
  have hinj : Function.Injective (WithInitial.down f.val).toOrderHom := by
    intro i j h
    exact f.property h
  let φ := (WithInitial.down f.val).toOrderHom
  have h01 : φ 0 < φ 1 := lt_of_le_of_ne (φ.monotone (by decide)) (fun h ↦
    absurd (hinj h) (by decide))
  have hlen : ⦋1⦌.len = 1 := rfl
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  have h0 : φ 0 = 0 := by
    rcases h : φ 0 with ⟨v0, hv0⟩
    rcases h' : φ 1 with ⟨v1, hv1⟩
    have hlt : v0 < v1 := by simpa [h, h'] using h01
    apply Fin.ext; change v0 = 0; omega
  have h1 : φ 1 = 1 := by
    rcases h : φ 0 with ⟨v0, hv0⟩
    rcases h' : φ 1 with ⟨v1, hv1⟩
    have hlt : v0 < v1 := by simpa [h, h'] using h01
    apply Fin.ext; change v1 = 1; omega
  fin_cases i
  · exact h0
  · exact h1

private def positiveIndexToWalkingParallelPair :
    AugmentedParallelPair.PositiveIndex.{v} ⥤ AsSmall.{v} WalkingParallelPair where
  obj x := by
    obtain ⟨⟨⟨x⟩⟩, hx⟩ := x
    cases x with
    | minusOne => exact (hx rfl).elim
    | degreeZero => exact AsSmall.up.obj WalkingParallelPair.one
    | degreeOne => exact AsSmall.up.obj WalkingParallelPair.zero
  map {x y} f := by
    obtain ⟨⟨⟨x⟩⟩, hx⟩ := x
    obtain ⟨⟨⟨y⟩⟩, hy⟩ := y
    cases x with
    | minusOne => exact (hx rfl).elim
    | degreeZero =>
      cases y with
      | minusOne => exact (hy rfl).elim
      | degreeZero => exact AsSmall.up.map (WalkingParallelPairHom.id WalkingParallelPair.one)
      | degreeOne => exact (false_of_posHom_zero_to_one f.hom.unop.down).elim
    | degreeOne =>
      cases y with
      | minusOne => exact (hy rfl).elim
      | degreeZero =>
        exact if (WithInitial.down f.hom.unop.down.val).toOrderHom 0 = 0
          then AsSmall.up.map WalkingParallelPairHom.left
          else AsSmall.up.map WalkingParallelPairHom.right
      | degreeOne => exact AsSmall.up.map (WalkingParallelPairHom.id WalkingParallelPair.zero)
  map_id x := by
    obtain ⟨⟨⟨x⟩⟩, hx⟩ := x
    cases x with
    | minusOne => exact (hx rfl).elim
    | degreeZero => rfl
    | degreeOne => rfl
  map_comp {x y z} f g := by
    obtain ⟨⟨⟨x⟩⟩, hx⟩ := x
    obtain ⟨⟨⟨y⟩⟩, hy⟩ := y
    obtain ⟨⟨⟨z⟩⟩, hz⟩ := z
    cases x with
    | minusOne => exact (hx rfl).elim
    | degreeZero =>
      cases y with
      | minusOne => exact (hy rfl).elim
      | degreeZero =>
        cases z with
        | minusOne => exact (hz rfl).elim
        | degreeZero => rfl
        | degreeOne => exact (false_of_posHom_zero_to_one g.hom.unop.down).elim
      | degreeOne => exact (false_of_posHom_zero_to_one f.hom.unop.down).elim
    | degreeOne =>
      cases y with
      | minusOne => exact (hy rfl).elim
      | degreeZero =>
        cases z with
        | minusOne => exact (hz rfl).elim
        | degreeZero =>
          have hEq : (WithInitial.down (f ≫ g).hom.unop.down.val).toOrderHom 0 =
              (WithInitial.down f.hom.unop.down.val).toOrderHom 0 := by
            have hg1 : WithInitial.down g.hom.unop.down.val = 𝟙 ⦋0⦌ := by
              apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
              exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
            have hcomp : WithInitial.down (f ≫ g).hom.unop.down.val =
                WithInitial.down g.hom.unop.down.val ≫ WithInitial.down f.hom.unop.down.val := rfl
            rw [hcomp, hg1, Category.id_comp]
          dsimp only
          rw [hEq]
          split_ifs <;> rfl
        | degreeOne => exact (false_of_posHom_zero_to_one g.hom.unop.down).elim
      | degreeOne =>
        cases z with
        | minusOne => exact (hz rfl).elim
        | degreeZero =>
          have hf1 : WithInitial.down f.hom.unop.down.val = 𝟙 ⦋1⦌ :=
            hom_degreeOne_eq_id f.hom.unop.down
          have hEq : (WithInitial.down (f ≫ g).hom.unop.down.val).toOrderHom 0 =
              (WithInitial.down g.hom.unop.down.val).toOrderHom 0 := by
            have hcomp : WithInitial.down (f ≫ g).hom.unop.down.val =
                WithInitial.down g.hom.unop.down.val ≫ WithInitial.down f.hom.unop.down.val := rfl
            rw [hcomp, hf1, Category.comp_id]
          dsimp only
          rw [hEq]
          split_ifs <;> rfl
        | degreeOne => rfl

/-- Strict categorical isomorphism between `AsSmall WalkingParallelPair` and
`AugmentedParallelPair.PositiveIndex`. -/
def walkingParallelPairIsoPositiveIndex :
    Cat.of (AsSmall.{v} WalkingParallelPair) ≅ Cat.of AugmentedParallelPair.PositiveIndex.{v} where
  hom := walkingParallelPairToPositiveIndex.toCatHom
  inv := positiveIndexToWalkingParallelPair.toCatHom
  hom_inv_id := congrArg Functor.toCatHom (Functor.hext
    (by rintro ⟨x⟩; cases x <;> rfl)
    (by
      rintro ⟨x⟩ ⟨y⟩ ⟨f⟩
      change WalkingParallelPairHom x y at f
      cases f with
      | left =>
        apply heq_of_eq
        dsimp only [Functor.comp_map, Functor.id_map, walkingParallelPairToPositiveIndex,
          positiveIndexToWalkingParallelPair, posHomLeft]
        rfl
      | right =>
        apply heq_of_eq
        dsimp only [Functor.comp_map, Functor.id_map, walkingParallelPairToPositiveIndex,
          positiveIndexToWalkingParallelPair, posHomRight]
        rfl
      | id => cases x <;> rfl))
  inv_hom_id := congrArg Functor.toCatHom (Functor.hext
    (by
      rintro ⟨⟨⟨x⟩⟩, hx⟩
      cases x with
      | minusOne => exact (hx rfl).elim
      | degreeZero => rfl
      | degreeOne => rfl)
    (by
      rintro ⟨⟨⟨x⟩⟩, hx⟩ ⟨⟨⟨y⟩⟩, hy⟩ f
      cases x with
      | minusOne => exact (hx rfl).elim
      | degreeZero =>
        cases y with
        | minusOne => exact (hy rfl).elim
        | degreeZero =>
          refine heq_of_eq (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj (ULift.ext (Subtype.ext ?_))))
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        | degreeOne => exact (false_of_posHom_zero_to_one f.hom.unop.down).elim
      | degreeOne =>
        cases y with
        | minusOne => exact (hy rfl).elim
        | degreeZero =>
          refine heq_of_eq (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj (ULift.ext (Subtype.ext ?_))))
          have hcases : (WithInitial.down f.hom.unop.down.val).toOrderHom 0 = 0 ∨
              (WithInitial.down f.hom.unop.down.val).toOrderHom 0 = 1 := by
            rcases h : (WithInitial.down f.hom.unop.down.val).toOrderHom 0 with ⟨v0, hv0⟩
            have hv0' : v0 < 2 := hv0
            have : v0 = 0 ∨ v0 = 1 := by omega
            rcases this with rfl | rfl <;> [left; right] <;> exact Fin.ext rfl
          rcases hcases with h0 | h1
          · change (walkingParallelPairToPositiveIndex.map (if
                (WithInitial.down f.hom.unop.down.val).toOrderHom 0 = 0
                then AsSmall.up.map (WalkingParallelPairHom.left : WalkingParallelPair.zero ⟶ WalkingParallelPair.one)
                else AsSmall.up.map (WalkingParallelPairHom.right : WalkingParallelPair.zero ⟶ WalkingParallelPair.one))).hom.unop.down.val =
              f.hom.unop.down.val
            split_ifs
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
            have hi := Fin.eq_zero i; subst hi
            exact h0.symm
          · change (walkingParallelPairToPositiveIndex.map (if
                (WithInitial.down f.hom.unop.down.val).toOrderHom 0 = 0
                then AsSmall.up.map (WalkingParallelPairHom.left : WalkingParallelPair.zero ⟶ WalkingParallelPair.one)
                else AsSmall.up.map (WalkingParallelPairHom.right : WalkingParallelPair.zero ⟶ WalkingParallelPair.one))).hom.unop.down.val =
              f.hom.unop.down.val
            split_ifs with hc
            · rw [h1] at hc; exact absurd hc (by decide)
            · apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
              have hi := Fin.eq_zero i; subst hi
              exact h1.symm
        | degreeOne =>
          refine heq_of_eq (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj (ULift.ext (Subtype.ext ?_))))
          exact (hom_degreeOne_eq_id f.hom.unop.down).symm))

/-- Simplicial isomorphism between `coequalizerShape` and `nerve AugmentedParallelPair.PositiveIndex`. -/
def coequalizerShapeIsoPositiveNerve :
    coequalizerShape.{v} ≅ nerve AugmentedParallelPair.PositiveIndex.{v} :=
  nerveFunctor.mapIso walkingParallelPairIsoPositiveIndex

/-- **Step `(b″)` groupoid-case hypothesis of HTT Theorem 6.3.5.13** (matching Hub `#5470`):
every geometric realization in `RTop` of a simplicial object of `RTop^ét` which is a groupoid
object in `RTop` has an étale zeroth leg. -/
@[expose] def EtaleGroupoidRealizationEtale : Prop :=
  ∀ (X' : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (V' : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})),
    IsGroupoidObject (X' ≫ rTopEt.{u}.ι) →
    IsGeometricRealization (X' ≫ rTopEt.{u}.ι) V' →
    SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation.{u + 2} ≫ V') ∈
      rTopEt.{u}.obj (op ⦋1⦌)

/-- **Bridge from `EtaleGroupoidResolution` to `EtaleCoequalizerGroupoidReduction`.**
Given `inp : EtaleSheafInputs.{u}`, every geometric realization `V` in `RTop` of
a simplicial object `X` of `RTop^ét` admits an `EtaleGroupoidResolution X V`, directly discharging
the `hRes` hypothesis of `etaleCoequalizerLeg_of_etaleGroupoidRealizations`. -/
theorem nonempty_etaleGroupoidResolution_of_inputs
    (inp : EtaleSheafInputs.{u})
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2}))
    (hV : IsGeometricRealization (X ≫ rTopEt.{u}.ι) V) :
    Nonempty (EtaleGroupoidResolution X V) := by
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop.{u}
  have : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 2}).op :=
    small_of_countablySmall SimplicialCoskeleton.countablySmall_simplexCategoryNerve_op
  obtain ⟨X', _, hGrpRTop, _, _, hβ_fn⟩ := exists_etaleGroupoidResolution inp X
  -- Construct a geometric realization `V'` of `X' ≫ rTopEt.ι` in `RTop` via `admitsSmallColimits_rTop`.
  obtain ⟨q', hq'Base, hq'Col⟩ := admitsSmallColimits_rTop (X' ≫ rTopEt.{u}.ι)
  let q'J : simplicialJoin (simplexCategoryNerve.{u + 2}).op (Δ[0] : SSet.{u + 2}) ⟶
      (rTop.{u} : SSet.{u + 2}) := q'
  let V' : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2}) :=
    (augmentedSimplicialObjectConeEquiv (rTop.{u} : SSet.{u + 2})).symm q'J
  have hV' : IsGeometricRealization (X' ≫ rTopEt.{u}.ι) V' := by
    have hV'Cone : (augmentedSimplicialObjectConeEquiv (rTop.{u} : SSet.{u + 2})) V' = q'J :=
      Equiv.apply_symm_apply _ q'J
    refine ⟨?_, ?_⟩
    · rw [← augmentedSimplicialObjectConeEquiv_inl V', hV'Cone]
      exact hq'Base
    · rw [hV'Cone]
      exact hq'Col
  obtain ⟨β, -, hβ_aug_iso, hβ_deg0_iso⟩ := hβ_fn V V' hV hV'
  refine ⟨{
    target := X'
    realization := V'
    isGroupoid := hGrpRTop
    isRealization := hV'
    comparison := SSet.yonedaEquiv.symm β.edge
    src_eq := by
      rw [β.δ_one_yonedaEquiv_symm]
      rfl
    tgt_eq := by
      rw [β.δ_zero_yonedaEquiv_symm]
      rfl
    isIso_degreeZero := by
      have hEv : SSet.yonedaEquiv (SSet.yonedaEquiv.symm β.edge ≫
          PointwiseIsomorphisms.evaluation augmentedSimplicialObjectIndex.{u + 2}
            (rTop.{u} : SSet.{u + 2}) (augmentedOrdinaryVertex.{u} 0)) =
          (β.map (evalAtVertex (augmentedSimplexVertex 0) (rTop.{u} : SSet.{u + 2}))).edge := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      exact isIso_homMk_of_edge_eq
        (β.map (evalAtVertex (augmentedSimplexVertex 0) (rTop.{u} : SSet.{u + 2}))) _
        hEv.symm hβ_deg0_iso
    isIso_augmentation := by
      have hEv : SSet.yonedaEquiv (SSet.yonedaEquiv.symm β.edge ≫
          PointwiseIsomorphisms.evaluation augmentedSimplicialObjectIndex.{u + 2}
            (rTop.{u} : SSet.{u + 2})
            (nerveVertex (op (AsSmall.up.obj WithInitial.star) :
              (AsSmall.{u + 2} AugmentedSimplexCategory)ᵒᵖ))) =
          (β.map (evalAtVertex augmentedEmptyVertex.{u + 2} (rTop.{u} : SSet.{u + 2}))).edge := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      exact isIso_homMk_of_edge_eq
        (β.map (evalAtVertex augmentedEmptyVertex.{u + 2} (rTop.{u} : SSet.{u + 2}))) _
        hEv.symm hβ_aug_iso
  }⟩

/-- **Step `(b′)` of HTT Theorem 6.3.5.13 from `(EtaleSheafInputs, EtaleGroupoidRealizationEtale)`:**
every coequalizer diagram `U : AugmentedParallelPair.index ⟶ RTop` of an étale parallel pair has
an étale coequalizer leg `X₀ ⟶ X`. -/
theorem etaleCoequalizerLeg_of_inputs
    (inp : EtaleSheafInputs.{u})
    (hGpd : EtaleGroupoidRealizationEtale.{u})
    {U : AugmentedParallelPair.index.{u + 2} ⟶ (rTop.{u} : SSet.{u + 2})}
    (hU : AugmentedParallelPair.IsCoequalizerDiagram U)
    (hEt : Subcomplex.range (nerveMap AugmentedParallelPair.positiveInclusion.{u + 2} ≫ U) ≤
      rTopEt.{u}) :
    SSet.yonedaEquiv (AugmentedParallelPair.augmentationIndex.{u + 2} ≫ U) ∈
      rTopEt.{u}.obj (op ⦋1⦌) :=
  etaleCoequalizerLeg_of_etaleGroupoidRealizations
    (nonempty_etaleGroupoidResolution_of_inputs inp) hGpd hU hEt

private theorem joinStdIso_inv_naturality_local {p q p' q' : ℕ}
    (f : (⦋p⦌ : SimplexCategory) ⟶ ⦋p'⦌) (g : (⦋q⦌ : SimplexCategory) ⟶ ⦋q'⦌) :
    stdSimplex.{v}.map (AugmentedSimplexCategory.tensorHomOf f g) ≫
        (simplicialJoinStdIso.{v} p' q').inv =
      (simplicialJoinStdIso.{v} p q).inv ≫
        simplicialJoinBifunctor.map (Prod.mkHom (stdSimplex.map f) (stdSimplex.map g)) := by
  apply (cancel_mono (simplicialJoinStdIso.{v} p' q').hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    simplicialJoinStdIso_naturality, Iso.inv_hom_id_assoc]

private theorem stdSimplex_δ_two_comp_joinStdIso_10_inv :
    stdSimplex.δ.{v} (2 : Fin 3) ≫ (simplicialJoinStdIso.{v} 1 0).inv =
      simplicialJoinInl (Δ[1] : SSet.{v}) (Δ[0] : SSet.{v}) := by
  apply (cancel_mono (simplicialJoinStdIso.{v} 1 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
  exact congrArg (stdSimplex.{v}.map) (by decide)

private theorem stdSimplex_δ_castSucc_comp_joinStdIso_10_inv (i : Fin 2) :
    stdSimplex.δ.{v} i.castSucc ≫ (simplicialJoinStdIso.{v} 1 0).inv =
      (simplicialJoinStdIso.{v} 0 0).inv ≫
        simplicialJoinBifunctor.map (Prod.mkHom (stdSimplex.δ.{v} i) (𝟙 (Δ[0] : SSet.{v}))) := by
  have h : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
      SimplexCategory.δ i.castSucc := by fin_cases i <;> decide
  have hn := joinStdIso_inv_naturality_local.{v} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  rw [h, CategoryTheory.Functor.map_id] at hn
  exact hn

private theorem stdSimplex_δ_zero_comp_joinStdIso_01_inv :
    stdSimplex.δ.{v} (0 : Fin 3) ≫ (simplicialJoinStdIso.{v} 0 1).inv =
      simplicialJoinInr (Δ[0] : SSet.{v}) (Δ[1] : SSet.{v}) := by
  apply (cancel_mono (simplicialJoinStdIso.{v} 0 1).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
  exact congrArg (stdSimplex.{v}.map) (by decide)

private theorem stdSimplex_δ_succ_comp_joinStdIso_01_inv (i : Fin 2) :
    stdSimplex.δ.{v} i.succ ≫ (simplicialJoinStdIso.{v} 0 1).inv =
      (simplicialJoinStdIso.{v} 0 0).inv ≫
        simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (Δ[0] : SSet.{v})) (stdSimplex.δ.{v} i)) := by
  have h : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) =
      SimplexCategory.δ i.succ := by fin_cases i <;> decide
  have hn := joinStdIso_inv_naturality_local.{v} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
  rw [h, CategoryTheory.Functor.map_id] at hn
  exact hn

/-- Closure of `rTopEt.{u}` under 2-simplices in `rTop.{u}`: if the `δ₂` and `δ₀` faces of a
2-simplex `σ : Δ[2] ⟶ RTop` lie in `RTop^ét`, then so does its `δ₁` face. -/
private theorem edge_mem_rTopEt_of_twoSimplex
    (σ : (Δ[2] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))
    (h2 : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ) ∈ rTopEt.{u}.obj (op ⦋1⦌))
    (h0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ) ∈ rTopEt.{u}.obj (op ⦋1⦌)) :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ) ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  let s : (rTop.{u} : SSet.{u + 2}) _⦋2⦌ := SSet.yonedaEquiv σ
  let e0 : Edge ((rTop.{u} : SSet.{u + 2}).δ 1 ((rTop.{u} : SSet.{u + 2}).δ 2 s))
      ((rTop.{u} : SSet.{u + 2}).δ 0 ((rTop.{u} : SSet.{u + 2}).δ 2 s)) :=
    Edge.mk' ((rTop.{u} : SSet.{u + 2}).δ 2 s)
  let e1 : Edge ((rTop.{u} : SSet.{u + 2}).δ 0 ((rTop.{u} : SSet.{u + 2}).δ 2 s))
      ((rTop.{u} : SSet.{u + 2}).δ 0 ((rTop.{u} : SSet.{u + 2}).δ 0 s)) :=
    Edge.mk ((rTop.{u} : SSet.{u + 2}).δ 0 s)
      (by
        have h := ConcreteCategory.congr_hom ((rTop.{u} : SSet.{u + 2}).δ_comp_δ
          (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)) s
        exact h.symm)
      rfl
  let e2 : Edge ((rTop.{u} : SSet.{u + 2}).δ 1 ((rTop.{u} : SSet.{u + 2}).δ 2 s))
      ((rTop.{u} : SSet.{u + 2}).δ 0 ((rTop.{u} : SSet.{u + 2}).δ 0 s)) :=
    Edge.mk ((rTop.{u} : SSet.{u + 2}).δ 1 s)
      (by
        have h := ConcreteCategory.congr_hom ((rTop.{u} : SSet.{u + 2}).δ_comp_δ
          (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl) s
        exact h.symm)
      (by
        have h := ConcreteCategory.congr_hom ((rTop.{u} : SSet.{u + 2}).δ_comp_δ
          (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl) s
        exact h)
  have hcomp : Edge.CompStruct e0 e1 e2 := Edge.CompStruct.mk s rfl rfl rfl
  have he0 : e0.edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
    change (rTop.{u} : SSet.{u + 2}).δ 2 s ∈ _
    rwa [← stdSimplex.yonedaEquiv_δ_comp]
  have he1 : e1.edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
    change (rTop.{u} : SSet.{u + 2}).δ 0 s ∈ _
    rwa [← stdSimplex.yonedaEquiv_δ_comp]
  have he2 : e2.edge ∈ rTopEt.{u}.obj (op ⦋1⦌) :=
    edge_mem_rTopEt_of_compStruct hcomp he0 he1
  change (rTop.{u} : SSet.{u + 2}).δ 1 s ∈ _ at he2
  rwa [← stdSimplex.yonedaEquiv_δ_comp] at he2

/-- **Full coequalizer cone factorization into `RTop^ét`.**
For every parallel pair `p : coequalizerShape ⟶ RTop^ét` and every colimit cone
`q₀ : simplicialRightCone coequalizerShape ⟶ RTop` of `p ≫ rTopEt.ι` in `RTop`, the entire
colimit cone `q₀` lies in `RTop^ét` (`Subcomplex.range q₀ ≤ rTopEt.{u}`). -/
theorem range_coequalizerCone_le_rTopEt_of_inputs
    (inp : EtaleSheafInputs.{u})
    (hGpd : EtaleGroupoidRealizationEtale.{u})
    {p : coequalizerShape.{u + 2} ⟶ (rTopEt.{u} : SSet.{u + 2})}
    {q₀ : simplicialRightCone coequalizerShape.{u + 2} ⟶ (rTop.{u} : SSet.{u + 2})}
    (hBase : simplicialRightConeDiagram.app coequalizerShape.{u + 2} ≫ q₀ = p ≫ rTopEt.{u}.ι)
    (hCol : IsColimitDiagram q₀) :
    Subcomplex.range q₀ ≤ rTopEt.{u} := by
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop.{u}
  let q₀J : simplicialJoin coequalizerShape.{u + 2} (Δ[0] : SSet.{u + 2}) ⟶
      (rTop.{u} : SSet.{u + 2}) := q₀
  let ePos := coequalizerShapeIsoPositiveNerve.{u + 2}
  let eCone : simplicialJoin (nerve AugmentedParallelPair.PositiveIndex.{u + 2})
      (Δ[0] : SSet.{u + 2}) ≅ AugmentedParallelPair.index.{u + 2} :=
    AugmentedParallelPair.coequalizerConeIndexIso.{u + 2}
  let eFull : simplicialJoin coequalizerShape.{u + 2} (Δ[0] : SSet.{u + 2}) ≅
      AugmentedParallelPair.index.{u + 2} :=
    simplicialJoinBifunctor.mapIso (Iso.prod ePos (Iso.refl (Δ[0] : SSet.{u + 2}))) ≪≫ eCone
  let qPos : simplicialJoin (nerve AugmentedParallelPair.PositiveIndex.{u + 2})
      (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) :=
    simplicialJoinBifunctor.map (ePos.inv ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ q₀J
  let U : AugmentedParallelPair.index.{u + 2} ⟶ (rTop.{u} : SSet.{u + 2}) := eFull.inv ≫ q₀J
  have heConeHom : eCone.hom = AugmentedParallelPair.coequalizerConeIndex.{u + 2} :=
    AugmentedParallelPair.coequalizerConeIndexIso_hom
  have hConeU : AugmentedParallelPair.coequalizerConeIndex.{u + 2} ≫ U = qPos := by
    rw [← heConeHom]
    dsimp only [U, eFull, qPos]
    rw [Iso.trans_inv, ← Category.assoc, eCone.hom_inv_id_assoc]
    rfl
  have hU_coeq : AugmentedParallelPair.IsCoequalizerDiagram U := by
    rw [AugmentedParallelPair.isCoequalizerDiagram_iff_isColimitDiagram, hConeU]
    exact (isColimitDiagram_iff_of_iso ePos.symm q₀J).1 hCol
  have hInlPos : simplicialJoinInl (nerve AugmentedParallelPair.PositiveIndex.{u + 2})
      (Δ[0] : SSet.{u + 2}) ≫ AugmentedParallelPair.coequalizerConeIndex.{u + 2} =
      nerveMap AugmentedParallelPair.positiveInclusion.{u + 2} :=
    nerveCoconeDiagram_inl AugmentedParallelPair.coequalizerCocone
  have hInrPos : simplicialJoinInr (nerve AugmentedParallelPair.PositiveIndex.{u + 2})
      (Δ[0] : SSet.{u + 2}) ≫ AugmentedParallelPair.coequalizerConeIndex.{u + 2} =
      SSet.const (AugmentedParallelPair.augmentationEndpoint 1) := by
    change simplicialJoinInr _ _ ≫ nerveCoconeDiagram AugmentedParallelPair.coequalizerCocone = _
    rw [nerveCoconeDiagram_inr]
    rfl
  have hPosU : nerveMap AugmentedParallelPair.positiveInclusion.{u + 2} ≫ U =
      ePos.inv ≫ p ≫ rTopEt.{u}.ι := by
    refine (congrArg (· ≫ U) hInlPos.symm).trans ?_
    refine (Category.assoc (simplicialJoinInl _ _) AugmentedParallelPair.coequalizerConeIndex.{u + 2} U).trans ?_
    rw [hConeU]
    dsimp only [qPos]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
    exact congrArg (ePos.inv ≫ ·) hBase
  have hEt : Subcomplex.range (nerveMap AugmentedParallelPair.positiveInclusion.{u + 2} ≫ U) ≤
      rTopEt.{u} := by
    rw [hPosU]
    rintro n _ ⟨x, rfl⟩
    exact ((ePos.inv ≫ p).app n x).2
  -- The leg from `WalkingParallelPair.one` (= `posObjZero`) is `augmentationIndex ≫ U ∈ rTopEt`.
  have hLeg1_raw : SSet.yonedaEquiv (AugmentedParallelPair.augmentationIndex.{u + 2} ≫ U) ∈
      rTopEt.{u}.obj (op ⦋1⦌) :=
    etaleCoequalizerLeg_of_inputs inp hGpd hU_coeq hEt
  let v0 : coequalizerShape.{u + 2} _⦋0⦌ :=
    ComposableArrows.mk₀ (C := AsSmall.{u + 2} WalkingParallelPair) (AsSmall.up.obj .zero)
  let v1 : coequalizerShape.{u + 2} _⦋0⦌ :=
    ComposableArrows.mk₀ (C := AsSmall.{u + 2} WalkingParallelPair) (AsSmall.up.obj .one)
  have hLeg1 : (colimitConeLeg q₀J v1).edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
    have hEq : (colimitConeLeg q₀J v1).edge =
        SSet.yonedaEquiv (AugmentedParallelPair.augmentationIndex.{u + 2} ≫ U) := by
      have h1 : joinConeLegMap (K := coequalizerShape.{u + 2}) v1 =
          AugmentedParallelPair.augmentationIndex.{u + 2} ≫ eFull.inv := by
        apply (cancel_mono eFull.hom).1
        rw [Category.assoc (f := AugmentedParallelPair.augmentationIndex.{u + 2}), eFull.inv_hom_id,
          Category.comp_id]
        apply SSet.yonedaEquiv.injective
        have hL : ComposableArrows.left (SSet.yonedaEquiv (joinConeLegMap v1 ≫ eFull.hom)) =
            ComposableArrows.left (SSet.yonedaEquiv AugmentedParallelPair.augmentationIndex.{u + 2}) := by
          have hv := congrArg (fun a : (Δ[0] : SSet.{u + 2}) ⟶ AugmentedParallelPair.index.{u + 2} ↦
              (SSet.yonedaEquiv a).obj 0)
            (show stdSimplex.δ (1 : Fin 2) ≫ joinConeLegMap (K := coequalizerShape.{u + 2}) v1 ≫
                eFull.hom =
              SSet.const (AugmentedParallelPair.augmentationEndpoint 0) by
              rw [← Category.assoc]
              have hd1 : stdSimplex.δ (1 : Fin 2) ≫ joinConeLegMap v1 =
                  SSet.const v1 ≫ simplicialJoinInl _ _ := by
                dsimp only [joinConeLegMap]
                rw [← Category.assoc]
                have h00 : stdSimplex.δ.{u + 2} (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
                    simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[0] := by
                  apply (cancel_mono (simplicialJoinStdIso.{u + 2} 0 0).hom).1
                  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
                  exact congrArg (stdSimplex.{u + 2}.map) (by decide)
                rw [h00, simplicialJoinInl_naturality]
              rw [hd1, Category.assoc]
              dsimp only [eFull]
              rw [Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom,
                ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
                Category.assoc, heConeHom, hInlPos]
              apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
              rfl)
          rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at hv
          exact hv
        have hR : ComposableArrows.right (SSet.yonedaEquiv (joinConeLegMap v1 ≫ eFull.hom)) =
            ComposableArrows.right (SSet.yonedaEquiv AugmentedParallelPair.augmentationIndex.{u + 2}) := by
          have hv := congrArg (fun a : (Δ[0] : SSet.{u + 2}) ⟶ AugmentedParallelPair.index.{u + 2} ↦
              (SSet.yonedaEquiv a).obj 0)
            (show stdSimplex.δ (0 : Fin 2) ≫ joinConeLegMap (K := coequalizerShape.{u + 2}) v1 ≫
                eFull.hom =
              SSet.const (AugmentedParallelPair.augmentationEndpoint 1) by
              rw [← Category.assoc]
              have hd0 : stdSimplex.δ (0 : Fin 2) ≫ joinConeLegMap v1 =
                  simplicialJoinInr _ _ := by
                dsimp only [joinConeLegMap]
                rw [← Category.assoc]
                have h00 : stdSimplex.δ.{u + 2} (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
                    simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0] := by
                  apply (cancel_mono (simplicialJoinStdIso.{u + 2} 0 0).hom).1
                  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
                  exact congrArg (stdSimplex.{u + 2}.map) (by decide)
                rw [h00, simplicialJoinInr_naturality, Category.id_comp]
              rw [hd0]
              dsimp only [eFull]
              rw [Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom,
                ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
                Iso.refl_hom, Category.id_comp, heConeHom, hInrPos])
          rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at hv
          exact hv
        refine ComposableArrows.ext₁ hL hR ?_
        have hInit : IsInitial (AsSmall.down.obj (unop (ComposableArrows.right
            (SSet.yonedaEquiv (joinConeLegMap v1 ≫ eFull.hom))))).ordinal := by
          rw [hR]
          exact WithInitial.starInitial
        apply Quiver.Hom.unop_inj; apply ULift.ext; apply Subtype.ext
        exact hInit.hom_ext _ _
      rw [colimitConeLeg_edge]
      change SSet.yonedaEquiv (joinConeLegMap v1 ≫ q₀J) = _
      rw [h1, Category.assoc]
    rw [hEq]
    exact hLeg1_raw
  -- The leg from `WalkingParallelPair.zero` is homotopic to `(.left) ≫ (leg from .one)` in `q₀`.
  have hLeg0 : (colimitConeLeg q₀J v0).edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
    let xLeft : coequalizerShape.{u + 2} _⦋1⦌ :=
      ComposableArrows.mk₁ (X₀ := AsSmall.up.obj .zero)
        (X₁ := AsSmall.up.obj .one) (AsSmall.up.map WalkingParallelPairHom.left)
    let eLeft : (Δ[1] : SSet.{u + 2}) ⟶ coequalizerShape.{u + 2} :=
      SSet.yonedaEquiv.symm xLeft
    let σ : (Δ[2] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) :=
      (simplicialJoinStdIso 1 0).inv ≫
        simplicialJoinBifunctor.map (eLeft ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ q₀J
    have hd2 : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ) =
        SSet.yonedaEquiv (eLeft ≫ p ≫ rTopEt.{u}.ι) := by
      dsimp only [σ]
      rw [← Category.assoc, ← Category.assoc, stdSimplex_δ_two_comp_joinStdIso_10_inv,
        Category.assoc, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
        Category.assoc]
      exact congrArg SSet.yonedaEquiv (congrArg (eLeft ≫ ·) hBase)
    have hd0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ) = (colimitConeLeg q₀J v1).edge := by
      dsimp only [σ]
      rw [← Category.assoc, ← Category.assoc,
        show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
        stdSimplex_δ_castSucc_comp_joinStdIso_10_inv 0, Category.assoc, Category.assoc,
        ← Category.assoc (simplicialJoinBifunctor.map _), ← simplicialJoinBifunctor.map_comp,
        colimitConeLeg_edge]
      have hsrc : stdSimplex.δ (0 : Fin 2) ≫ eLeft = SSet.const v1 := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const]
        dsimp only [eLeft]
        rw [Equiv.apply_symm_apply]
        exact ComposableArrows.ext₀ rfl
      have hprod : Prod.mkHom (stdSimplex.δ (0 : Fin 2)) (𝟙 (Δ[0] : SSet.{u + 2})) ≫
          (eLeft ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) = SSet.const v1 ×ₘ 𝟙 (Δ[0] : SSet.{u + 2}) := by
        apply Prod.ext
        · exact hsrc
        · exact Category.id_comp _
      rw [hprod]
    have hd1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ) = (colimitConeLeg q₀J v0).edge := by
      dsimp only [σ]
      rw [← Category.assoc, ← Category.assoc,
        show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
        stdSimplex_δ_castSucc_comp_joinStdIso_10_inv 1, Category.assoc, Category.assoc,
        ← Category.assoc (simplicialJoinBifunctor.map _), ← simplicialJoinBifunctor.map_comp,
        colimitConeLeg_edge]
      have htgt : stdSimplex.δ (1 : Fin 2) ≫ eLeft = SSet.const v0 := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const]
        dsimp only [eLeft]
        rw [Equiv.apply_symm_apply]
        exact ComposableArrows.ext₀ rfl
      have hprod : Prod.mkHom (stdSimplex.δ (1 : Fin 2)) (𝟙 (Δ[0] : SSet.{u + 2})) ≫
          (eLeft ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) = SSet.const v0 ×ₘ 𝟙 (Δ[0] : SSet.{u + 2}) := by
        apply Prod.ext
        · exact htgt
        · exact Category.id_comp _
      rw [hprod]
    have hLeftMem : SSet.yonedaEquiv (eLeft ≫ p ≫ rTopEt.{u}.ι) ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact ((eLeft ≫ p).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).2
    rw [← hd1]
    exact edge_mem_rTopEt_of_twoSimplex σ (hd2.symm ▸ hLeftMem) (hd0.symm ▸ hLeg1)
  -- All edges of `q₀` lie in `RTop^ét`, so `Subcomplex.range q₀ ≤ rTopEt.{u}` by `range_le_rTopEt_of_edges`.
  refine range_le_rTopEt_of_edges q₀ fun e ↦ ?_
  let eJ : (Δ[1] : SSet.{u + 2}) ⟶ simplicialJoin coequalizerShape.{u + 2} (Δ[0] : SSet.{u + 2}) :=
    SSet.yonedaEquiv.symm e
  have heEq : (q₀.app (op ⦋1⦌)) e = SSet.yonedaEquiv (eJ ≫ q₀J) := by
    rw [SSet.yonedaEquiv_comp]
    exact congrArg (q₀.app (op ⦋1⦌)) (Equiv.apply_symm_apply SSet.yonedaEquiv e).symm
  rw [heEq]
  rcases join_edge_cases eJ with ⟨a, ha⟩ | ⟨b, hb⟩ | ⟨x, y, hxy⟩
  · rw [← ha, Category.assoc]
    change SSet.yonedaEquiv (a ≫ simplicialRightConeDiagram.app coequalizerShape.{u + 2} ≫ q₀) ∈ _
    rw [hBase, ← Category.assoc, SSet.yonedaEquiv_comp]
    exact ((a ≫ p).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).2
  · rw [← hb, Category.assoc]
    let g := simplicialJoinInr coequalizerShape.{u + 2} (Δ[0] : SSet.{u + 2}) ≫ q₀J
    have hb' : b = stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hEq : SSet.yonedaEquiv (b ≫ g) =
        (rTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (colimitConeApex q₀J) := by
      rw [hb']
      exact congrArg (fun φ ↦ φ (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
        (g.naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)
    rw [hEq]
    exact rTopEt.{u}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (mem_rTopEt_vertex _)
  · rw [← hxy]
    obtain rfl : y = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    have hEq : SSet.yonedaEquiv (mixedEdge x (stdSimplex.obj₀Equiv.symm 0) ≫ q₀J) =
        (colimitConeLeg q₀J x).edge := by
      rw [colimitConeLeg_edge, mixedEdge, Category.assoc]
      congr 4
      exact Prod.ext rfl (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [hEq]
    obtain ⟨⟨z⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
    cases z
    · exact hLeg0
    · exact hLeg1

/-! ### Section 3: Assertion `(*)` (étale colimit detection) and coequalizer creation/preservation -/

/-- **Assertion `(*)` of HTT Theorem 6.3.5.13 (printed pp. 623–624) for a shape `K`:**
for any diagram `p : K ⟶ RTop^ét` and colimit cone `q₀` of `p ≫ rTopEt.ι` in `RTop`, any edge
`e : colim p ⟶ y` in `RTop` lies in `RTop^ét` whenever its composite with every colimit leg
`p(k) ⟶ colim p ⟶ y` lies in `RTop^ét`. -/
@[expose] def EtaleColimitEdgeDetection (K : SSet.{u + 2}) : Prop :=
  ∀ (p : K ⟶ (rTopEt.{u} : SSet.{u + 2}))
    (q₀ : simplicialRightCone K ⟶ (rTop.{u} : SSet.{u + 2})),
    simplicialRightConeDiagram.app K ≫ q₀ = p ≫ rTopEt.{u}.ι →
    IsColimitDiagram q₀ →
    ∀ (y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) (e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})),
      stdSimplex.δ (1 : Fin 2) ≫ e = simplicialRightConePoint.app K ≫ q₀ →
      stdSimplex.δ (0 : Fin 2) ≫ e = SSet.yonedaEquiv.symm y →
      (∀ k : K _⦋0⦌, ∃ σ : (Δ[2] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}),
        stdSimplex.δ (2 : Fin 3) ≫ σ = rightConeDiagramEdge q₀ k ∧
        stdSimplex.δ (0 : Fin 3) ≫ σ = e ∧
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ) ∈ rTopEt.{u}.obj (op ⦋1⦌)) →
      SSet.yonedaEquiv e ∈ rTopEt.{u}.obj (op ⦋1⦌)

/-- **Coequalizer creation and preservation in `RTop^ét`** from
`(EtaleSheafInputs, EtaleGroupoidRealizationEtale, EtaleColimitEdgeDetection coequalizerShape)`. -/
theorem exists_isCoequalizerDiagram_rTopEt
    (inp : EtaleSheafInputs.{u})
    (hGpd : EtaleGroupoidRealizationEtale.{u})
    (hDet : EtaleColimitEdgeDetection.{u} coequalizerShape.{u + 2})
    (p : coequalizerShape.{u + 2} ⟶ (rTopEt.{u} : SSet.{u + 2})) :
    ∃ q : simplicialRightCone coequalizerShape.{u + 2} ⟶ (rTopEt.{u} : SSet.{u + 2}),
      simplicialRightConeDiagram.app coequalizerShape.{u + 2} ≫ q = p ∧
      IsColimitDiagram q ∧
      IsColimitDiagram (q ≫ rTopEt.{u}.ι) := by
  have : FunctorToTypes.Small.{u} coequalizerShape.{u + 2} :=
    small_of_countablySmall (hasCardinalLT_coequalizerShape.{u + 2} Cardinal.isRegular_aleph_one)
  obtain ⟨q₀, hBase, hCol⟩ := admitsSmallColimits_rTop (p ≫ rTopEt.{u}.ι)
  have hRange : Subcomplex.range q₀ ≤ rTopEt.{u} :=
    range_coequalizerCone_le_rTopEt_of_inputs inp hGpd hBase hCol
  let q : simplicialRightCone coequalizerShape.{u + 2} ⟶ (rTopEt.{u} : SSet.{u + 2}) :=
    Subcomplex.lift q₀ hRange
  have hqι : q ≫ rTopEt.{u}.ι = q₀ := Subcomplex.lift_ι q₀ hRange
  have hqBase : simplicialRightConeDiagram.app coequalizerShape.{u + 2} ≫ q = p :=
    (cancel_mono rTopEt.{u}.ι).1 (by rw [Category.assoc, hqι, hBase])
  have hqCol : IsColimitDiagram q := by
    have hS : IsVertexEdgeDetermined rTopEt.{u} :=
      isVertexEdgeDetermined_homotopySubcategory _ fun _ _ h ↦ WideSubcategory.ext h
    refine isColimitDiagram_of_subcomplex_edgeDetection hS q (hqι.symm ▸ hCol)
      fun y e h₁ h₀ hσ ↦ ?_
    exact hDet p (q ≫ rTopEt.{u}.ι) (by rw [hqι, hBase]) (hqι.symm ▸ hCol) y.1 e h₁ h₀ hσ
  exact ⟨q, hqBase, hqCol, hqι.symm ▸ hCol⟩

/-- **`RTop^ét` admits coequalizers.** -/
theorem admitsCoequalizers_rTopEt
    (inp : EtaleSheafInputs.{u})
    (hGpd : EtaleGroupoidRealizationEtale.{u})
    (hDet : EtaleColimitEdgeDetection.{u} coequalizerShape.{u + 2}) :
    AdmitsCoequalizers (rTopEt.{u} : SSet.{u + 2}) := fun p ↦ by
  obtain ⟨q, hqBase, hqCol, -⟩ := exists_isCoequalizerDiagram_rTopEt inp hGpd hDet p
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨q, hqBase⟩, ?_⟩
  rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  exact hqCol

/-- **The inclusion `rTopEt.ι : RTop^ét ⟶ RTop` preserves coequalizers.** -/
theorem preservesCoequalizers_rTopEt_ι
    (inp : EtaleSheafInputs.{u})
    (hGpd : EtaleGroupoidRealizationEtale.{u})
    (hDet : EtaleColimitEdgeDetection.{u} coequalizerShape.{u + 2}) :
    PreservesCoequalizers rTopEt.{u}.ι := fun q hq ↦ by
  have : (rTopEt.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTopEt.{u}
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop.{u}
  obtain ⟨q', hq'Base, hq'Col, hq'ι⟩ :=
    exists_isCoequalizerDiagram_rTopEt inp hGpd hDet (simplicialRightConeDiagram.app _ ≫ q)
  exact isColimitDiagram_comp_of_same_base rTopEt.{u}.ι hq'Col hq hq'Base.symm hq'ι

/-! ### Section 4: Full HTT Theorem 6.3.5.13 & Remark 6.3.5.2(c) assembly -/

/-- **HTT Theorem 6.3.5.13 (1):** `RTop^ét` admits all `u`-small colimits, assembled from
`admitsSmallCoproducts_rTopEt` (`EtaleCoproducts`) and `admitsCoequalizers_rTopEt` via
HTT Propositions 4.4.2.6 & 4.4.3.2. -/
theorem admitsSmallColimits_rTopEt
    (inp : EtaleSheafInputs.{u})
    (hGpd : EtaleGroupoidRealizationEtale.{u})
    (hDet : EtaleColimitEdgeDetection.{u} coequalizerShape.{u + 2}) :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 2} (rTopEt.{u} : SSet.{u + 2}) :=
  have : (rTopEt.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTopEt.{u}
  admitsSmallColimits_of_admitsCoequalizers_and_admitsSmallCoproducts
    (admitsCoequalizers_rTopEt inp hGpd hDet) admitsSmallCoproducts_rTopEt

/-- **HTT Theorem 6.3.5.13 (2):** the inclusion `rTopEt.ι : RTop^ét ⟶ RTop` preserves all
`u`-small colimits, assembled from `preservesSmallCoproducts_rTopEt_ι` (`EtaleCoproducts`) and
`preservesCoequalizers_rTopEt_ι` via `preservesPushouts_of_preservesCoequalizers` and
HTT Proposition 4.4.2.7. -/
theorem preservesSmallColimits_rTopEt_ι
    (inp : EtaleSheafInputs.{u})
    (hGpd : EtaleGroupoidRealizationEtale.{u})
    (hDet : EtaleColimitEdgeDetection.{u} coequalizerShape.{u + 2}) :
    PresheafAmbient.PreservesSmallColimits.{u, u + 2} rTopEt.{u}.ι :=
  have : (rTopEt.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTopEt.{u}
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop.{u}
  preservesSmallColimits_of_preservesCoequalizers_and_preservesSmallCoproducts
    (admitsCoequalizers_rTopEt inp hGpd hDet) admitsSmallCoproducts_rTopEt
    (preservesCoequalizers_rTopEt_ι inp hGpd hDet) preservesSmallCoproducts_rTopEt_ι

/-- **HTT Remark 6.3.5.2 (c) (étale colimit legs):** for every `u`-small diagram
`p : K ⟶ RTop^ét` and every colimit cone `q₀` of `p ≫ rTopEt.ι` in `RTop`, every colimit leg
`p(k) ⟶ colim p` is an étale geometric morphism (lies in `RTop^ét`). -/
theorem colimitLeg_mem_rTopEt_of_smallDiagram
    (inp : EtaleSheafInputs.{u})
    (hGpd : EtaleGroupoidRealizationEtale.{u})
    (hDet : EtaleColimitEdgeDetection.{u} coequalizerShape.{u + 2})
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (p : K ⟶ (rTopEt.{u} : SSet.{u + 2}))
    (q₀ : simplicialRightCone K ⟶ (rTop.{u} : SSet.{u + 2}))
    (hBase : simplicialRightConeDiagram.app K ≫ q₀ = p ≫ rTopEt.{u}.ι)
    (hCol : IsColimitDiagram q₀)
    (k : K _⦋0⦌) :
    (colimitConeLeg (q₀ : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ _) k).edge ∈
      rTopEt.{u}.obj (op ⦋1⦌) := by
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop.{u}
  obtain ⟨q, hqBase, hqCol⟩ := admitsSmallColimits_rTopEt inp hGpd hDet p
  have hqιCol : IsColimitDiagram (q ≫ rTopEt.{u}.ι) :=
    preservesSmallColimits_rTopEt_ι inp hGpd hDet q hqCol
  let q₀J : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) := q₀
  let qJ : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2}) := q
  let qιJ : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) := qJ ≫ rTopEt.{u}.ι
  have hSameBase : simplicialJoinInl K (Δ[0] : SSet.{u + 2}) ≫ q₀J =
      simplicialJoinInl K (Δ[0] : SSet.{u + 2}) ≫ qιJ := by
    change simplicialRightConeDiagram.app K ≫ q₀ = simplicialRightConeDiagram.app K ≫ q ≫ rTopEt.{u}.ι
    rw [← Category.assoc, hqBase, hBase]
  obtain ⟨φ, hφ0, hφ1⟩ :=
    exists_joinInterval_of_isColimitDiagram qιJ q₀J rfl hSameBase hqιCol
  have hApexIso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (simplicialJoinInr K (Δ[1] : SSet.{u + 2}) ≫ φ)))) :=
    apexEquivalence_of_colimitCones φ (hφ0.symm ▸ hqιCol) (hφ1.symm ▸ hCol)
  have hApexMem : SSet.yonedaEquiv (simplicialJoinInr K (Δ[1] : SSet.{u + 2}) ≫ φ) ∈
      rTopEt.{u}.obj (op ⦋1⦌) :=
    edge_mem_rTopEt_of_isIso (Edge.mk' _)
  -- Restrict `φ : K ⋆ Δ[1] ⟶ RTop` to `Δ[0] ⋆ Δ[1] ≅ Δ[2]` at vertex `k : K _⦋0⦌`.
  let σ : (Δ[2] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) :=
    (simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[1] : SSet.{u + 2})) ≫ φ
  have hd2 : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ) =
      (colimitConeLeg qιJ k).edge := by
    dsimp only [σ]
    rw [← Category.assoc, ← Category.assoc,
      show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
      stdSimplex_δ_succ_comp_joinStdIso_01_inv 1, Category.assoc, Category.assoc,
      ← Category.assoc (simplicialJoinBifunctor.map _), ← simplicialJoinBifunctor.map_comp]
    have hprod : Prod.mkHom (𝟙 (Δ[0] : SSet.{u + 2})) (stdSimplex.δ (1 : Fin 2)) ≫
        (SSet.const k ×ₘ 𝟙 (Δ[1] : SSet.{u + 2})) =
        (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) := by
      apply Prod.ext <;> simp
    rw [hprod, simplicialJoinBifunctor.map_comp, Category.assoc]
    have hStep : (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ φ :
        simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})) = qιJ := hφ0
    exact (congrArg (fun g : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) ↦
      SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ g)) hStep).trans
      (colimitConeLeg_edge qιJ k).symm
  have hd1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ) = (colimitConeLeg q₀J k).edge := by
    dsimp only [σ]
    rw [← Category.assoc, ← Category.assoc,
      show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      stdSimplex_δ_succ_comp_joinStdIso_01_inv 0, Category.assoc, Category.assoc,
      ← Category.assoc (simplicialJoinBifunctor.map _), ← simplicialJoinBifunctor.map_comp]
    have hprod : Prod.mkHom (𝟙 (Δ[0] : SSet.{u + 2})) (stdSimplex.δ (0 : Fin 2)) ≫
        (SSet.const k ×ₘ 𝟙 (Δ[1] : SSet.{u + 2})) =
        (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) := by
      apply Prod.ext <;> simp
    rw [hprod, simplicialJoinBifunctor.map_comp, Category.assoc]
    have hStep : (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ φ :
        simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})) = q₀J := hφ1
    exact (congrArg (fun g : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) ↦
      SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ g)) hStep).trans
      (colimitConeLeg_edge q₀J k).symm
  have hd0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ) =
      SSet.yonedaEquiv (simplicialJoinInr K (Δ[1] : SSet.{u + 2}) ≫ φ) := by
    dsimp only [σ]
    rw [← Category.assoc, ← Category.assoc, stdSimplex_δ_zero_comp_joinStdIso_01_inv,
      Category.assoc, ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
      Category.id_comp]
  have hqLegMem : (colimitConeLeg qιJ k).edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
    rw [colimitConeLeg_edge]
    dsimp only [qιJ]
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact ((joinConeLegMap k ≫ qJ).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).2
  rw [← hd1]
  exact edge_mem_rTopEt_of_twoSimplex σ (hd2.symm ▸ hqLegMem) (hd0.symm ▸ hApexMem)

/-- **Bundled capstone assembly for HTT Theorem 6.3.5.13 and Remark 6.3.5.2 (c):**
given `EtaleSheafInputs.{u}` (sheaf inputs for HTT Lemma 6.3.5.15),
`EtaleGroupoidRealizationEtale.{u}` (Step `(b″)` groupoid realization leg étaleness), and
`EtaleColimitEdgeDetection.{u} coequalizerShape.{u + 2}` (assertion `(*)` for coequalizers):
1. `RTop^ét` admits all `u`-small colimits (`PresheafAmbient.AdmitsSmallColimits`);
2. the inclusion `RTop^ét ↪ RTop` preserves all `u`-small colimits
   (`PresheafAmbient.PreservesSmallColimits`);
3. every colimit cone in `RTop` of a `u`-small diagram in `RTop^ét` has étale colimit legs
   (Remark 6.3.5.2 (c)). -/
theorem etaleSmallColimits_and_remark_6_3_5_2_c
    (inp : EtaleSheafInputs.{u})
    (hGpd : EtaleGroupoidRealizationEtale.{u})
    (hDet : EtaleColimitEdgeDetection.{u} coequalizerShape.{u + 2}) :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 2} (rTopEt.{u} : SSet.{u + 2}) ∧
    PresheafAmbient.PreservesSmallColimits.{u, u + 2} rTopEt.{u}.ι ∧
    (∀ {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
      (p : K ⟶ (rTopEt.{u} : SSet.{u + 2}))
      (q₀ : simplicialRightCone K ⟶ (rTop.{u} : SSet.{u + 2})),
      simplicialRightConeDiagram.app K ≫ q₀ = p ≫ rTopEt.{u}.ι →
      IsColimitDiagram q₀ →
      ∀ k : K _⦋0⦌,
        (colimitConeLeg (q₀ : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ _) k).edge ∈
          rTopEt.{u}.obj (op ⦋1⦌)) :=
  ⟨admitsSmallColimits_rTopEt inp hGpd hDet,
   preservesSmallColimits_rTopEt_ι inp hGpd hDet,
   fun p q₀ hBase hCol k ↦ colimitLeg_mem_rTopEt_of_smallDiagram inp hGpd hDet p q₀ hBase hCol k⟩

end

end HigherToposTheory.EtaleSmallColimitsAssembly

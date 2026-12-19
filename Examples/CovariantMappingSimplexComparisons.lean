module

import HigherToposTheory.Chapter3.CovariantMappingSimplexComparisons
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import LeanFormalizations.Quasicategories.CocartesianComposition
import LeanFormalizations.Quasicategories.Isofibrations
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
The walking isomorphism collapses to the point along the first transition of a
covariant mapping simplex over the walking arrow. This transition identifies
two different vertices. The comparison to the base is a quasi-equivalence and
is a categorical equivalence by the covariant mapping simplex theorem. The
target-side composition test is checked on a separate two-simplex with three
distinct vertices.
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev V : SSet.{0} := Δ[0]
private abbrev I : SSet.{0} := Δ[1]
private abbrev J : SSet.{0} := coherentIso

private abbrev collapse : J ⟶ V := stdSimplex.isTerminalObj₀.from J

private abbrev A : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ collapse
private abbrev q : covariantMappingSimplex A ⟶ I := covariantMappingSimplexProjection A

example : ¬ Mono (A.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) := by
  intro h
  let _ : Mono collapse := h
  have eq : (SSet.const coherentIso.x₀ : V ⟶ J) = SSet.const coherentIso.x₁ :=
    (cancel_mono collapse).1 (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact coherentIso_x₀_ne_x₁ (by
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv eq)

private theorem hOver : q ≫ 𝟙 I = covariantMappingSimplexProjection A := Category.comp_id _

private theorem qQuasi : IsCovariantMappingSimplexQuasiEquivalence A (𝟙 I) q := by
  refine ⟨cocartesianFibrations.id_mem _, hOver, ?_, ?_⟩
  · intro e _
    exact isCocartesianEdge_of_leftFibrations (𝟙 I) (leftFibrations.of_isIso _) (e ≫ q)
  · intro i
    let f := covariantMappingSimplexFiberComparison A (𝟙 I) q hOver i
    let v : V ⟶ I := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
    let _ : IsIso (pullback.snd (𝟙 I) v) := (IsPullback.of_hasPullback (𝟙 I) v).isIso_snd_of_isIso
    have hf : f ≫ pullback.snd (𝟙 I) v = stdSimplex.isTerminalObj₀.from (A.obj i) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    apply categoricalEquivalences.of_postcomp f (pullback.snd (𝟙 I) v)
      (categoricalEquivalences.of_isIso _)
    rw [hf]
    fin_cases i
    · change categoricalEquivalences collapse
      let e := terminalIsTerminal.uniqueUpToIso (stdSimplex.isTerminalObj₀.{0})
      have hc : collapse = terminal.from J ≫ e.hom := stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hc]
      exact categoricalEquivalences.comp_mem _ _
        (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
        (categoricalEquivalences.of_isIso _)
    · change categoricalEquivalences (stdSimplex.isTerminalObj₀.from V)
      have hc : stdSimplex.isTerminalObj₀.from V = 𝟙 V := stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hc]
      exact categoricalEquivalences.id_mem _

example : ¬ Mono q ∧ categoricalEquivalences q := by
  constructor
  · intro h
    let a : (covariantMappingSimplex A) _⦋0⦌ :=
      ⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, coherentIso.x₀⟩
    let b : (covariantMappingSimplex A) _⦋0⦌ :=
      ⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, coherentIso.x₁⟩
    have hab : SSet.yonedaEquiv.symm a ≫ q = SSet.yonedaEquiv.symm b ≫ q := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      rfl
    have e : a = b :=
      SSet.yonedaEquiv.symm.injective ((cancel_mono q).1 hab)
    exact coherentIso_x₀_ne_x₁ (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
  · exact categoricalEquivalence_covariantMappingSimplexQuasiEquivalence qQuasi

private abbrev T : SSet.{0} := Δ[2]
private abbrev edge : I ⟶ T := stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin 3) 1 (by decide))
private abbrev y : T _⦋0⦌ := stdSimplex.obj₀Equiv.symm 2
local notation "Geo" => SimplicialGeometricHomotopyCategory

example : IsIso (eHomWhiskerLeft Geo
    (ForgetEnrichment.of Geo (SimplicialMap.homotopyEnrichmentVertex T.op (SSet.opObjEquiv.symm y)))
    (ForgetEnrichment.homOf Geo (SimplicialMap.homotopyEnrichmentEdge (opEdgeMap edge)))) ∧
    IsIso (eHomWhiskerRight Geo
      (ForgetEnrichment.homOf Geo (SimplicialMap.homotopyEnrichmentEdge edge))
      (ForgetEnrichment.of Geo (SimplicialMap.homotopyEnrichmentVertex T y))) := by
  let _ : InnerFibration (𝟙 T) := (innerFibration_iff _).2 (innerFibrations.id_mem _)
  have hc : HigherToposTheory.IsCocartesianEdge (𝟙 T) edge :=
    (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
      (isCocartesianEdge_of_leftFibrations (𝟙 T) (leftFibrations.of_isIso _) edge)
  exact ⟨isIso_opHomotopyEnrichmentPostcompose_of_cocartesianEdge_overSimplex (𝟙 T) edge hc y
    (by decide), isIso_homotopyEnrichmentPrecompose_of_cocartesianEdge_overSimplex (𝟙 T) edge hc y
      (by decide)⟩

end

module

public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter5.KappaRightExactFilteredColimits

import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter3.CatInfinityTriangles
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.SimplicialCardinalPresentability
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedProjectiveRelativeNerve
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.ActualMarkedTrialCone
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientConeComparison
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientMarkedConeLabel
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientOriginalFlagLabel
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientTwoTipLabel
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.CoconeComponentsRetract
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.CoconeRetract
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeCoend
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeTrialModel
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeWeights
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteComponentsReindex
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FlagRealizationNaturality
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.GlobalFilteredConeCoend
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.MarkedConeReplaceTip
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.MarkedFilteredModel
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.MarkedSmallUniverse
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.OriginalMarkedCone
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.ShrunkMarkedConeCylinder
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.ShrunkMarkedConeDiagram
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.TrialLegMarkedAction
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.TrialLegReadback
import all HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
import LeanFormalizations.Quasicategories.RightMappingComparison
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter3.PointedSpacesClassifier

/-!
# Small `κ`-filtered colimits in `Cat_∞^{Rex(κ)}` (HTT Proposition 5.5.7.11)

[HTT Proposition 5.5.7.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=522)
(April 9, 2017, printed pp. 504–505) states that for every regular cardinal `κ`, the
`∞`-category `Cat_∞^{Rex(κ)}` (`catRexKappa.{u, u} κ ⊆ catInfinity.{u}`, HTT Notation 5.5.7.7)
admits small `κ`-filtered colimits and the inclusion `Cat_∞^{Rex(κ)} ⊆ Cat_∞` preserves small
`κ`-filtered colimits.

## What is proved unconditionally

1. **Colimit transfer to edge-determined subcomplexes** (dual to `SubcategoryLimitTransfer`):
   `isInfinityColimit_of_isEdgeDeterminedSubcomplex`,
   `isColimitDiagram_of_isEdgeDeterminedSubcomplex`,
   `isColimitDiagram_comp_ι_of_isColimitDiagram`, and `catRexKappa_isEdgeDetermined`.
2. **Colimit reflection by a left-retractable functor**:
   `isColimitDiagram_of_comp_left_retract` proves that if `R : N ⟶ Q` has a retraction
   `E : Q ⟶ N` up to categorical equivalence (`categoricalEquivalences (R ≫ E)`), then `R`
   reflects all colimit diagrams between quasicategories.
3. **Unconditional closure of `Cat_∞^{Rex(κ)}` under small `κ`-filtered colimits in `Cat_∞`**:
   `catRexKappa_isClosedUnderSmallKappaFilteredColimitDiagrams` proves all three assertions
   (i), (ii), (iii) of Lurie's proof for any small `κ`-filtered colimit diagram
   `c : simplicialRightCone K ⟶ catInfinity.{u}` whose base lands in `catRexKappa.{u, u} κ`:
   - Reindexing along a cofinal map from a small `κ`-filtered poset `P` (HTT Proposition 5.3.1.18),
     we build a strict `P`-diagram `R.Z : P ⥤ MarkedSSet.{u}` of naturally marked quasicategories
     whose stages are categorically equivalent to the original stages and whose transition maps
     preserve `κ`-small colimits (transported via the marked bounded-coend cylinder).
   - Applying `KappaRightExactFilteredColimits` to `Q = colimit R.Z`, the trial cocone in
     `Cat_∞` receives a section from the colimit cocone `c`, making the apex `N` a cocone retract
     of `Q`. By `isColimitDiagram_of_comp_left_retract`, every cocone leg `p(j) ⟶ N` preserves
     `κ`-small colimits (ii); `κ`-small diagram factorization through a stage yields (i) and (iii).
   - Consequently `c` factors through `catRexKappa.{u, u} κ` and lifts to a colimit diagram in
     `catRexKappa.{u, u} κ` (`isColimitDiagram_catRexKappa_of_catInfinity`), and any colimit
     diagram in `catRexKappa.{u, u} κ` whose base admits a colimit in `catInfinity.{u}` is
     preserved by the inclusion (`isColimitDiagram_comp_ι_catRexKappa_of_exists`).

## Existence in `Cat_∞`

This file takes the existence of small `κ`-filtered colimits in `catInfinity.{u}` (a special case
of HTT Corollary 4.2.4.8) as the hypothesis
`CatInfinityHasSmallKappaFilteredColimits.{u} κ`, from which
`exists_isColimitDiagram_catRexKappa`, `preservesSmallKappaFilteredColimits_catRexKappa_ι`, and
`catRexKappa_hasSmallKappaFilteredColimits_and_preserves` deduce both halves of HTT
Proposition 5.5.7.11. The module `CatInfinityRexKappaFilteredColimits` discharges the hypothesis
and states the proposition unconditionally (`catRexKappa_smallKappaFilteredColimits`).
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty
  Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.KappaRightExactFilteredColimits
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

private local instance smallQuasicategory_quasicategory (C : SmallQuasicategory.{u}) :
    C.1.Quasicategory := C.2

/-! ### Section 1: Colimit transfer for edge-determined subcomplexes -/

/-- The map `K ⋆ ∂Δ[n] ⟶ K ⋆ Δ[n]`. -/
private abbrev rightJoinBoundaryInclusion (K : SSet.{u}) (n : ℕ) :
    simplicialJoin K (∂Δ[n] : SSet.{u}) ⟶ simplicialJoin K (Δ[n] : SSet.{u}) :=
  simplicialJoinBifunctor.map (𝟙 K ×ₘ (∂Δ[n]).ι)

private theorem exists_edge_rightJoinBoundary_or_inr {K : SSet.{u}} (n : ℕ)
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin K (Δ[n + 1] : SSet.{u})) :
    (∃ e' : (Δ[1] : SSet.{u}) ⟶ simplicialJoin K (∂Δ[n + 1] : SSet.{u}),
        e' ≫ rightJoinBoundaryInclusion K (n + 1) = e) ∨
      ∃ e' : (Δ[1] : SSet.{u}) ⟶ Δ[n + 1], e' ≫ simplicialJoinInr K _ = e := by
  rcases simplicialJoin_edge_cases (SSet.yonedaEquiv e) with ⟨eL, h⟩ | ⟨eR, h⟩ | ⟨x, y, h⟩
  · refine Or.inl ⟨SSet.yonedaEquiv.symm eL ≫ simplicialJoinInl K _,
      SSet.yonedaEquiv.injective ?_⟩
    rw [Category.assoc, simplicialJoinInl_naturality, Category.id_comp, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply, h]
  · refine Or.inr ⟨SSet.yonedaEquiv.symm eR, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, h]
  · let y' : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
      ⟨y, by rw [SSet.boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; trivial⟩
    refine Or.inl ⟨(LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (SSet.const x ×ₘ SSet.const y'), ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [← h]
    change SSet.yonedaEquiv (((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.const x ×ₘ SSet.const y')) ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 K ×ₘ (∂Δ[n + 1]).ι)) =
      SSet.yonedaEquiv ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.const x ×ₘ SSet.const y))
    rw [Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id, SSet.const_comp]
    rfl

private theorem exists_edge_rightJoinBoundary_of_two_le {K : SSet.{u}} (n : ℕ)
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin K (Δ[n + 2] : SSet.{u})) :
    ∃ e' : (Δ[1] : SSet.{u}) ⟶ simplicialJoin K (∂Δ[n + 2] : SSet.{u}),
      e' ≫ rightJoinBoundaryInclusion K (n + 2) = e := by
  rcases exists_edge_rightJoinBoundary_or_inr (n + 1) e with h | ⟨e', rfl⟩
  · exact h
  · let s : (∂Δ[n + 2] : SSet.{u}) _⦋1⦌ :=
      ⟨SSet.yonedaEquiv e', by rw [SSet.boundary_obj_eq_univ 1 (n + 2) (by omega)]; trivial⟩
    refine ⟨SSet.yonedaEquiv.symm s ≫ simplicialJoinInr K _, ?_⟩
    rw [Category.assoc, simplicialJoinInr_naturality, ← Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

private theorem range_comp_le_sub {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Subcomplex.range (f ≫ g) ≤ Subcomplex.range g := by
  rintro _ _ ⟨x, rfl⟩
  exact ⟨f.app _ x, rfl⟩

private theorem range_comp_ι_le_sub {C X : SSet.{u}} (D : C.Subcomplex) (f : X ⟶ (D : SSet.{u})) :
    Subcomplex.range (f ≫ D.ι) ≤ D := by
  rintro _ _ ⟨x, rfl⟩
  exact (f.app _ x).property

private theorem id_prod_comp {K X Y Z : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) :
    (𝟙 K ×ₘ (a ≫ b)) = (𝟙 K ×ₘ a) ≫ (𝟙 K ×ₘ b) := by
  rw [prod_comp, Category.comp_id]

private theorem boundaryFirstVertex_ι_eq :
    SSet.yonedaEquiv.symm (LeanFormalizations.Quasicategories.boundaryFirstVertex 0) ≫
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι = SSet.stdSimplex.δ (1 : Fin 2) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  ext i
  fin_cases i
  rfl

private theorem boundaryLastVertex_ι_eq :
    SSet.yonedaEquiv.symm (LeanFormalizations.Quasicategories.boundaryLastVertex 0) ≫
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι = SSet.stdSimplex.δ (0 : Fin 2) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  ext i
  fin_cases i
  rfl

set_option maxHeartbeats 800000 in
/-- **Colimit transfer to an edge-determined subcomplex.** Dual to
`isInfinityLimit_of_isEdgeDeterminedSubcomplex`: if `D ⊆ C` is edge-determined, `p : K ⟶ D`,
`c` is a vertex of `D_{p/}` whose image in `C_{p/}` is a colimit in `C`, and every edge of
`C_{p/}` from `c` to a cocone in `D` has its apex edge `Δ[1] ⟶ C` in `D`, then `c` is a colimit
of `p` in `D`. -/
theorem isInfinityColimit_of_isEdgeDeterminedSubcomplex {C K : SSet.{u}} {D : C.Subcomplex}
    (hD : IsEdgeDeterminedSubcomplex D) (p : K ⟶ (D : SSet.{u}))
    (c : (simplicialUndercategory p) _⦋0⦌)
    (hc : IsInfinityColimit (p ≫ D.ι) ((simplicialUndercategoryPostcomp p D.ι).app (op ⦋0⦌) c))
    (hedge : ∀ F : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ C,
      simplicialJoinInl K _ ≫ F = p ≫ D.ι →
      simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.stdSimplex.δ (1 : Fin 2)) ≫ F =
        (simplicialUndercategoryVertexEquiv p c).val ≫ D.ι →
      Subcomplex.range (simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) ≫ F)
        ≤ D →
      Subcomplex.range (simplicialJoinInr K _ ≫ F) ≤ D) :
    IsInfinityColimit p c := by
  rw [IsInfinityColimit, isInitial_iff_boundary] at hc ⊢
  let Φ := simplicialUndercategoryPostcomp p D.ι
  intro n f hf
  obtain ⟨g, hg⟩ := hc n (f ≫ Φ) (by
    change Φ.app (op ⦋0⦌) (f.app (op ⦋0⦌) _) = _
    rw [hf])
  let G := (simplicialUndercategoryHomEquiv (p ≫ D.ι) _ g).val
  have hGf : rightJoinBoundaryInclusion K (n + 1) ≫ G =
      (simplicialUndercategoryHomEquiv p _ f).val ≫ D.ι := by
    rw [← simplicialUndercategoryHomEquiv_postcomp, ← hg,
      simplicialUndercategoryHomEquiv_naturality]
  have hJ (e' : (Δ[1] : SSet.{u}) ⟶ simplicialJoin K (∂Δ[n + 1] : SSet.{u})) :
      Subcomplex.range ((e' ≫ rightJoinBoundaryInclusion K (n + 1)) ≫ G) ≤ D := by
    rw [Category.assoc, hGf, ← Category.assoc]
    exact range_comp_ι_le_sub D _
  have hGD : Subcomplex.range G ≤ D := by
    refine hD G fun e ↦ ?_
    rcases n with _ | n
    · rcases exists_edge_rightJoinBoundary_or_inr 0 e with ⟨e', rfl⟩ | ⟨e', rfl⟩
      · exact hJ e'
      · rw [Category.assoc]
        refine (range_comp_le_sub _ _).trans (hedge G
          (simplicialUndercategoryHomEquiv (p ≫ D.ι) _ g).property ?_ ?_)
        · rw [← boundaryFirstVertex_ι_eq, id_prod_comp, Functor.map_comp,
            Category.assoc, hGf, ← Category.assoc, ← simplicialUndercategoryHomEquiv_naturality,
            simplicialUndercategoryVertexEquiv_apply_val]
          have hPt : SSet.yonedaEquiv.symm (LeanFormalizations.Quasicategories.boundaryFirstVertex 0) ≫ f =
              SSet.yonedaEquiv.symm c := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hf]
          rw [hPt]
        · rw [← boundaryLastVertex_ι_eq, id_prod_comp, Functor.map_comp,
            Category.assoc, hGf, ← Category.assoc]
          exact range_comp_ι_le_sub D _
    · obtain ⟨e', rfl⟩ := exists_edge_rightJoinBoundary_of_two_le n e
      exact hJ e'
  have hGp : simplicialJoinInl K _ ≫ Subcomplex.lift G hGD = p := by
    apply (cancel_mono D.ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    exact (simplicialUndercategoryHomEquiv (p ≫ D.ι) _ g).property
  refine ⟨(simplicialUndercategoryHomEquiv p _).symm ⟨_, hGp⟩, ?_⟩
  apply (simplicialUndercategoryHomEquiv p _).injective
  apply Subtype.ext
  apply (cancel_mono D.ι).1
  rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply, Category.assoc,
    Subcomplex.lift_ι, hGf]

/-- **Colimit transfer to an edge-determined subcomplex**, for colimit diagrams. Dual to
`isLimitDiagram_of_isEdgeDeterminedSubcomplex`. -/
theorem isColimitDiagram_of_isEdgeDeterminedSubcomplex {C K : SSet.{u}} {D : C.Subcomplex}
    (hD : IsEdgeDeterminedSubcomplex D)
    (c : simplicialRightCone K ⟶ (D : SSet.{u}))
    (hc : IsColimitDiagram (c ≫ D.ι))
    (hedge : ∀ F : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ C,
      simplicialJoinInl K _ ≫ F = simplicialJoinInl K _ ≫ c ≫ D.ι →
      simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.stdSimplex.δ (1 : Fin 2)) ≫ F = c ≫ D.ι →
      Subcomplex.range (simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) ≫ F)
        ≤ D →
      Subcomplex.range (simplicialJoinInr K _ ≫ F) ≤ D) :
    IsColimitDiagram c := by
  let p := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ c
  let c₀ := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  have hval : (simplicialUndercategoryVertexEquiv p c₀).val = c := by
    rw [Equiv.apply_symm_apply]
  refine isInfinityColimit_of_isEdgeDeterminedSubcomplex hD p c₀ ?_ ?_
  · rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp, hval]
    exact hc
  · intro F hF h1 h0
    rw [hval] at h1
    exact hedge F (hF.trans (Category.assoc _ _ _)) h1 h0

/-- **Colimits in a subcomplex go to colimits once one does.** Dual to
`isLimitDiagram_comp_ι_of_isLimitDiagram`. -/
theorem isColimitDiagram_comp_ι_of_isColimitDiagram {C K : SSet.{u}} [C.Quasicategory]
    {D : C.Subcomplex} (q c : simplicialRightCone K ⟶ (D : SSet.{u}))
    (hqc : simplicialJoinInl K _ ≫ q = simplicialJoinInl K _ ≫ c) (hq : IsColimitDiagram q)
    (hc : IsColimitDiagram c) (hcC : IsColimitDiagram (c ≫ D.ι)) :
    IsColimitDiagram (q ≫ D.ι) := by
  let p := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ c
  let : (simplicialUndercategory (p ≫ D.ι)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  let q₀ := (simplicialUndercategoryVertexEquiv p).symm ⟨q, hqc⟩
  let c₀ := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  have hq₀ : (simplicialUndercategoryVertexEquiv p q₀).val = q := by
    rw [Equiv.apply_symm_apply]
  have hc₀ : (simplicialUndercategoryVertexEquiv p c₀).val = c := by
    rw [Equiv.apply_symm_apply]
  have hq' : IsInfinityColimit p q₀ := by
    rw [isInfinityColimit_iff_isColimitDiagram, hq₀]
    exact hq
  have hc' : IsInfinityColimit p c₀ := by
    rw [isInfinityColimit_iff_isColimitDiagram, hc₀]
    exact hc
  have key := isInitial_app_iff_of_isInitial (simplicialUndercategoryPostcomp p D.ι) hq' hc'
  have hcC' : IsInfinityColimit (p ≫ D.ι)
      ((simplicialUndercategoryPostcomp p D.ι).app (op ⦋0⦌) c₀) := by
    rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp, hc₀]
    exact hcC
  have hqC := key.2 hcC'
  change IsInfinityColimit (p ≫ D.ι) _ at hqC
  rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp, hq₀]
    at hqC
  exact hqC

/-- `Cat_∞^{Rex(κ)}` is edge-determined, so colimits in it are transferred from `Cat_∞` by
`isColimitDiagram_of_isEdgeDeterminedSubcomplex`. -/
theorem catRexKappa_isEdgeDetermined (κ : Cardinal.{u}) :
    IsEdgeDeterminedSubcomplex (catRexKappa.{u, w} κ) :=
  catInfinitySubcategory_isEdgeDetermined _ _

/-! ### Section 2: Colimit reflection by a left-retractable functor -/

set_option backward.isDefEq.respectTransparency false

private theorem mono_simplicialJoinInl (X Y : SSet.{u}) : Mono (simplicialJoinInl X Y) := by
  let E : SSet.{u} := (⊥ : Subcomplex Y)
  have hE : IsInitial E := Subcomplex.isInitialBot
  let j : E ⟶ Y := (⊥ : Subcomplex Y).ι
  have : Mono j := inferInstance
  have : Mono (simplicialJoinBifunctor.map (𝟙 X ×ₘ j)) := simplicialJoin_map_mono (𝟙 X) j
  have h : simplicialJoinInl X Y =
      (simplicialJoinRightUnitIso hE X).hom ≫ simplicialJoinBifunctor.map (𝟙 X ×ₘ j) := by
    rw [simplicialJoinRightUnitIso_hom, simplicialJoinInl_naturality, Category.id_comp]
  rw [h]
  exact mono_comp _ _

private theorem trivialKanFibrations_iff_catEquiv_of_isLeftFibration
    {X S : SSet.{u}} [S.Quasicategory] {f : X ⟶ S} (hf : IsLeftFibration f) :
    trivialKanFibrations f ↔ SSet.categoricalEquivalences f := by
  have hcf : SSet.categoricalFibrations f :=
    (SSet.categoricalFibrations_iff_quasicategoryIsofibrations f).2
      (quasicategoryIsofibrations_of_isLeftFibration hf)
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← SSet.categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcf, h⟩⟩

/-- **Colimit reflection by a functor with a left inverse up to categorical equivalence.**
If `R : N ⟶ Q` and `E : Q ⟶ N` are functors between quasicategories such that `R ≫ E` is a
categorical equivalence, then `R` reflects all colimit diagrams. -/
theorem isColimitDiagram_of_comp_left_retract {K N Q : SSet.{u}}
    [N.Quasicategory] [Q.Quasicategory]
    {R : N ⟶ Q} {E : Q ⟶ N} (hRE : SSet.categoricalEquivalences (R ≫ E))
    (q : simplicialRightCone K ⟶ N) (hqR : IsColimitDiagram (q ≫ R)) :
    IsColimitDiagram q := by
  let iK : K ⟶ simplicialRightCone K := simplicialJoinInl K (Δ[0] : SSet.{u})
  have : Mono iK := mono_simplicialJoinInl K (Δ[0] : SSet.{u})
  let d : K ⟶ N := iK ≫ q
  let πN := simplicialUndercategoryChange (r := d) q iK (𝟙 N) (by rw [Category.comp_id])
  let πQ := simplicialUndercategoryChange (r := d ≫ R) (q ≫ R) iK (𝟙 Q)
    (by simp [d, Category.assoc])
  let πN' := simplicialUndercategoryChange (r := d ≫ (R ≫ E)) (q ≫ (R ≫ E)) iK (𝟙 N)
    (by simp [d, Category.assoc])
  let r₁ := simplicialUndercategoryChange (r := q ≫ R) q (𝟙 _) R (by simp)
  let e₁ := simplicialUndercategoryChange (r := q ≫ (R ≫ E)) (q ≫ R) (𝟙 _) E (by simp)
  let r₀ := simplicialUndercategoryChange (r := d ≫ R) d (𝟙 _) R (by simp)
  let e₀ := simplicialUndercategoryChange (r := d ≫ (R ≫ E)) (d ≫ R) (𝟙 _) E (by simp)
  have hπN_lf : IsLeftFibration πN := isLeftFibration_simplicialUndercategoryRestrict iK q
  have hπQ_lf : IsLeftFibration πQ := isLeftFibration_simplicialUndercategoryRestrict iK (q ≫ R)
  let : (simplicialUndercategory q).Quasicategory := quasicategory_simplicialUndercategory _
  let : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory _
  let : (simplicialUndercategory (q ≫ R)).Quasicategory := quasicategory_simplicialUndercategory _
  let : (simplicialUndercategory (d ≫ R)).Quasicategory := quasicategory_simplicialUndercategory _
  let : (simplicialUndercategory (q ≫ (R ≫ E))).Quasicategory :=
    quasicategory_simplicialUndercategory _
  let : (simplicialUndercategory (d ≫ (R ≫ E))).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have hsq1 : πN ≫ r₀ = r₁ ≫ πQ := by
    rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
    simp [Category.id_comp, Category.comp_id]
  have hsq2 : πQ ≫ e₀ = e₁ ≫ πN' := by
    rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
    simp [Category.id_comp, Category.comp_id]
  have hπQ_cat : SSet.categoricalEquivalences πQ :=
    (trivialKanFibrations_iff_catEquiv_of_isLeftFibration hπQ_lf).1
      ((isColimitDiagram_iff_trivialKanFibrations_coneRestriction (q ≫ R)).1 hqR)
  have hre₁ : SSet.categoricalEquivalences (r₁ ≫ e₁) := by
    rw [simplicialUndercategoryChange_comp]
    simpa [Category.id_comp] using
      categoricalEquivalences_simplicialUndercategoryChange q (R ≫ E) hRE
  have hre₀ : SSet.categoricalEquivalences (r₀ ≫ e₀) := by
    rw [simplicialUndercategoryChange_comp]
    simpa [Category.id_comp] using
      categoricalEquivalences_simplicialUndercategoryChange d (R ≫ E) hRE
  obtain ⟨k₁, hk₁_lr, hk₁_rl⟩ := (categoricalEquivalences_iff_exists_inverse (r₁ ≫ e₁)).1 hre₁
  obtain ⟨k₀, hk₀_lr, hk₀_rl⟩ := (categoricalEquivalences_iff_exists_inverse (r₀ ≫ e₀)).1 hre₀
  obtain ⟨qInv, hq_lr, hq_rl⟩ := (categoricalEquivalences_iff_exists_inverse πQ).1 hπQ_cat
  have hH_k₁ : AreHomotopic ((r₁ ≫ e₁) ≫ k₁) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hk₁_lr
  have hH_k₁' : AreHomotopic (k₁ ≫ (r₁ ≫ e₁)) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hk₁_rl
  have hH_k₀ : AreHomotopic ((r₀ ≫ e₀) ≫ k₀) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hk₀_lr
  have hH_q : AreHomotopic (πQ ≫ qInv) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hq_lr
  have hH_q' : AreHomotopic (qInv ≫ πQ) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hq_rl
  -- Build explicit homotopy inverse `s := r₀ ≫ qInv ≫ e₁ ≫ k₁` to `πN`.
  let s := r₀ ≫ qInv ≫ e₁ ≫ k₁
  have hsq12 : πN ≫ (r₀ ≫ e₀) = (r₁ ≫ e₁) ≫ πN' :=
    calc πN ≫ (r₀ ≫ e₀) = (πN ≫ r₀) ≫ e₀ := (Category.assoc _ _ _).symm
      _ = (r₁ ≫ πQ) ≫ e₀ := congrArg (· ≫ e₀) hsq1
      _ = r₁ ≫ (πQ ≫ e₀) := Category.assoc _ _ _
      _ = r₁ ≫ (e₁ ≫ πN') := congrArg (r₁ ≫ ·) hsq2
      _ = (r₁ ≫ e₁) ≫ πN' := (Category.assoc _ _ _).symm
  have hcomm : AreHomotopic (πN' ≫ k₀) (k₁ ≫ πN) := by
    have h1 : AreHomotopic (πN' ≫ k₀) ((k₁ ≫ (r₁ ≫ e₁)) ≫ πN' ≫ k₀) := by
      simpa only [Category.id_comp] using (hH_k₁'.symm.comp_right (πN' ≫ k₀))
    have h2 : (k₁ ≫ (r₁ ≫ e₁)) ≫ πN' ≫ k₀ = (k₁ ≫ πN) ≫ ((r₀ ≫ e₀) ≫ k₀) := by
      rw [Category.assoc, ← Category.assoc (r₁ ≫ e₁), ← hsq12]
      simp only [Category.assoc]
    have h3 : AreHomotopic ((k₁ ≫ πN) ≫ ((r₀ ≫ e₀) ≫ k₀)) (k₁ ≫ πN) := by
      simpa only [Category.comp_id] using hH_k₀.comp_left (k₁ ≫ πN)
    exact h1.trans (h2 ▸ h3)
  have hπN_s : AreHomotopic (πN ≫ s) (𝟙 _) := by
    have h1 : πN ≫ s = r₁ ≫ (πQ ≫ qInv) ≫ (e₁ ≫ k₁) := by
      dsimp only [s]
      rw [← Category.assoc, hsq1]; simp only [Category.assoc]
    have h2 : AreHomotopic (r₁ ≫ (πQ ≫ qInv) ≫ (e₁ ≫ k₁)) (r₁ ≫ (e₁ ≫ k₁)) := by
      simpa only [Category.id_comp] using (hH_q.comp_right (e₁ ≫ k₁)).comp_left r₁
    have h3 : r₁ ≫ (e₁ ≫ k₁) = (r₁ ≫ e₁) ≫ k₁ := (Category.assoc _ _ _).symm
    exact (h1 ▸ h2).trans (h3 ▸ hH_k₁)
  have hs_πN : AreHomotopic (s ≫ πN) (𝟙 _) := by
    have hstep : AreHomotopic (e₁ ≫ k₁ ≫ πN) (πQ ≫ e₀ ≫ k₀) := by
      have h0 : e₁ ≫ πN' ≫ k₀ = πQ ≫ e₀ ≫ k₀ := by
        rw [← Category.assoc, ← hsq2, Category.assoc]
      exact h0 ▸ hcomm.symm.comp_left e₁
    have h1 : s ≫ πN = (r₀ ≫ qInv) ≫ (e₁ ≫ k₁ ≫ πN) := by
      dsimp only [s]; simp only [Category.assoc]
    have h2 : AreHomotopic ((r₀ ≫ qInv) ≫ (e₁ ≫ k₁ ≫ πN)) ((r₀ ≫ qInv) ≫ (πQ ≫ e₀ ≫ k₀)) :=
      hstep.comp_left (r₀ ≫ qInv)
    have h3 : (r₀ ≫ qInv) ≫ (πQ ≫ e₀ ≫ k₀) = (r₀ ≫ (qInv ≫ πQ)) ≫ (e₀ ≫ k₀) := by
      simp only [Category.assoc]
    have h4 : AreHomotopic ((r₀ ≫ (qInv ≫ πQ)) ≫ (e₀ ≫ k₀)) ((r₀ ≫ e₀) ≫ k₀) := by
      simpa only [Category.comp_id, Category.assoc] using
        ((hH_q'.comp_left r₀).comp_right (e₀ ≫ k₀))
    exact (h1 ▸ h2).trans ((h3 ▸ h4).trans hH_k₀)
  have hπN_cat : SSet.categoricalEquivalences πN :=
    (categoricalEquivalences_iff_exists_inverse πN).2
      ⟨s, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hπN_s,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hs_πN⟩
  exact (isColimitDiagram_iff_trivialKanFibrations_coneRestriction q).2
    ((trivialKanFibrations_iff_catEquiv_of_isLeftFibration hπN_lf).2 hπN_cat)

/-! ### Section 3: Bridges for `HasKappaSmallColimits` and `PreservesKappaSmallColimits` -/

private theorem hasKappaSmallColimits_iff_admits {C : SSet.{u}} {κ : Cardinal.{v}} :
    HasKappaSmallColimits C κ ↔ AdmitsColimitsIndexedBy (kappaSmallShapes κ) C := by
  constructor
  · intro h K hK d
    obtain ⟨c, hc⟩ := h hK d
    let q := (simplicialUndercategoryVertexEquiv d
      ((simplicialUndercategoryIsoShared d).inv.app (op ⦋0⦌) c)).val
    have hq_base : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ q = d :=
      (simplicialUndercategoryVertexEquiv d _).property
    have hq_colim : IsColimitDiagram q := by
      rw [← isInfinityColimit_iff_isColimitDiagram d]
      exact (isInfinityColimit_iff_isColimitCocone d _).2 (by
        simpa using hc)
    exact ⟨q, hq_base, hq_colim⟩
  · intro h K hK d
    obtain ⟨q, hq_base, hq_colim⟩ := h hK d
    let c₀ := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hq_base⟩
    refine ⟨(simplicialUndercategoryIsoShared d).hom.app (op ⦋0⦌) c₀, ?_⟩
    exact (isInfinityColimit_iff_isColimitCocone d c₀).1
      ((isInfinityColimit_iff_isColimitDiagram d c₀).2 (by
        simpa [c₀] using hq_colim))

private theorem preservesKappaSmallColimits_iff_preserves {C D : SSet.{u}} {f : C ⟶ D}
    {κ : Cardinal.{v}} :
    PreservesKappaSmallColimits f κ ↔ PreservesColimitsIndexedBy (kappaSmallShapes κ) f :=
  preservesKappaSmallColimits_iff_isColimitDiagram f κ

private theorem preservesKappaSmallColimits_id (C : SSet.{u}) (κ : Cardinal.{v}) :
    PreservesKappaSmallColimits (𝟙 C) κ :=
  preservesKappaSmallColimits_iff_preserves.2 (PreservesColimitsIndexedBy.id _ C)

private theorem preservesKappaSmallColimits_comp {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    {κ : Cardinal.{v}}
    (hf : PreservesKappaSmallColimits f κ) (hg : PreservesKappaSmallColimits g κ) :
    PreservesKappaSmallColimits (f ≫ g) κ :=
  preservesKappaSmallColimits_iff_preserves.2
    ((preservesKappaSmallColimits_iff_preserves.1 hf).comp
      (preservesKappaSmallColimits_iff_preserves.1 hg))

private theorem preservesKappaSmallColimits_iff_of_areHomotopic {C D : SSet.{u}} [D.Quasicategory]
    {f g : C ⟶ D} {κ : Cardinal.{v}} (h : AreHomotopic f g) :
    PreservesKappaSmallColimits f κ ↔ PreservesKappaSmallColimits g κ := by
  rw [preservesKappaSmallColimits_iff_isColimitDiagram,
    preservesKappaSmallColimits_iff_isColimitDiagram]
  exact ⟨fun hf K hK q hq ↦ (isColimitDiagram_comp_iff_of_areHomotopic h q).1 (hf hK q hq),
    fun hg K hK q hq ↦ (isColimitDiagram_comp_iff_of_areHomotopic h q).2 (hg hK q hq)⟩

private theorem preservesKappaSmallColimits_iff_of_functionSpaceIsoClass_eq {C D : SSet.{u}}
    [D.Quasicategory] {f g : C ⟶ D} {κ : Cardinal.{v}}
    (h : functionSpaceIsoClass f = functionSpaceIsoClass g) :
    PreservesKappaSmallColimits f κ ↔ PreservesKappaSmallColimits g κ :=
  preservesKappaSmallColimits_iff_of_areHomotopic
    ((areHomotopic_iff_functionSpaceIsoClass_eq f g).2 h)

private theorem preservesKappaSmallColimits_of_categoricalEquivalences {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : SSet.categoricalEquivalences e)
    (κ : Cardinal.{v}) : PreservesKappaSmallColimits e κ :=
  (preservesKappaSmallColimits_iff_isColimitDiagram e κ).2 fun _ _ q hq ↦
    (isColimitDiagram_comp_iff_of_categoricalEquivalences he q).2 hq

private theorem preservesKappaSmallColimits_comp_iff_right {A B C : SSet.{u}}
    [B.Quasicategory] [C.Quasicategory] {f : A ⟶ B} {e : B ⟶ C}
    (he : SSet.categoricalEquivalences e) (κ : Cardinal.{v}) :
    PreservesKappaSmallColimits (f ≫ e) κ ↔ PreservesKappaSmallColimits f κ := by
  rw [preservesKappaSmallColimits_iff_isColimitDiagram,
    preservesKappaSmallColimits_iff_isColimitDiagram]
  exact ⟨fun h K hK q hq ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences he (q ≫ f)).1
      (by rw [Category.assoc]; exact h hK q hq),
    fun h K hK q hq ↦ by
      rw [← Category.assoc]
      exact (isColimitDiagram_comp_iff_of_categoricalEquivalences he (q ≫ f)).2 (h hK q hq)⟩

private theorem preservesKappaSmallColimits_comp_iff_left {A B C : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] [C.Quasicategory] {e : A ⟶ B} {f : B ⟶ C}
    (he : SSet.categoricalEquivalences e) (κ : Cardinal.{v}) :
    PreservesKappaSmallColimits (e ≫ f) κ ↔ PreservesKappaSmallColimits f κ := by
  obtain ⟨r, hr₁, hr₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have h1 : AreHomotopic (r ≫ e) (𝟙 B) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr₂
  have h2 : AreHomotopic (e ≫ r) (𝟙 A) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr₁
  have hr : SSet.categoricalEquivalences r :=
    (categoricalEquivalences_iff_exists_inverse r).2 ⟨e, hr₂, hr₁⟩
  refine ⟨fun h ↦ ?_, fun h ↦ preservesKappaSmallColimits_comp
    (preservesKappaSmallColimits_of_categoricalEquivalences he κ) h⟩
  have hrf : PreservesKappaSmallColimits (r ≫ (e ≫ f)) κ :=
    preservesKappaSmallColimits_comp (preservesKappaSmallColimits_of_categoricalEquivalences hr κ) h
  have hEq : AreHomotopic (r ≫ (e ≫ f)) f := by
    rw [← Category.assoc]
    simpa [Category.id_comp] using h1.comp_right f
  exact (preservesKappaSmallColimits_iff_of_areHomotopic hEq).1 hrf

private theorem hasKappaSmallColimits_of_categoricalEquivalences {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : SSet.categoricalEquivalences e)
    {κ : Cardinal.{v}} (hC : HasKappaSmallColimits C κ) : HasKappaSmallColimits D κ :=
  hasKappaSmallColimits_iff_admits.2
    (AdmitsColimitsIndexedBy.of_categoricalEquivalences he (hasKappaSmallColimits_iff_admits.1 hC))

private def pointIhomIsoLocal (C : SSet.{u}) : (ihom (Δ[0] : SSet.{u})).obj C ≅ C :=
  Yoneda.fullyFaithful.preimageIso
    (NatIso.ofComponents (fun T ↦
      (((ihom.adjunction (Δ[0] : SSet.{u})).homEquiv T.unop C).symm.trans
        (Equiv.ofBijective (fun g ↦
            CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from T.unop) (𝟙 T.unop) ≫ g)
          ⟨fun g₁ g₂ h ↦ by
            have hEq : CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) T.unop ≫
                CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from T.unop) (𝟙 T.unop) =
                𝟙 _ := by
              apply CartesianMonoidalCategory.hom_ext
              · exact stdSimplex.isTerminalObj₀.hom_ext _ _
              · simp
            simpa [← Category.assoc, hEq] using
              congrArg (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) T.unop ≫ ·) h,
           fun h ↦ ⟨CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) T.unop ≫ h,
             by simp [← Category.assoc]⟩⟩)).toIso)
      (fun {T U} α ↦ by
        ext g
        change CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from U.unop) (𝟙 U.unop) ≫
          MonoidalClosed.uncurry (α.unop ≫ g) =
          α.unop ≫ CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from T.unop) (𝟙 T.unop) ≫
            MonoidalClosed.uncurry g
        rw [MonoidalClosed.uncurry_natural_left, ← Category.assoc, ← Category.assoc]
        congr 1))

private theorem coherentIso_endpoint_catEquiv (x : SSet.coherentIso.{u} _⦋0⦌) :
    SSet.categoricalEquivalences (SSet.const x : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u}) := by
  let eT := terminalIsoIsTerminal (stdSimplex.isTerminalObj₀.{u})
  have hTerm : SSet.categoricalEquivalences
      (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u}) := by
    have hEq : terminal.from SSet.coherentIso.{u} ≫ eT.hom =
        stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u} :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hEq]
    exact SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalence_of_rlp_monomorphisms SSet.coherentIso.rlp_terminal_from)
      (SSet.categoricalEquivalences.of_isIso _)
  have hComp : SSet.const x ≫ stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u} =
      𝟙 (Δ[0] : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hId : SSet.categoricalEquivalences (𝟙 (Δ[0] : SSet.{u})) :=
    SSet.categoricalEquivalences.id_mem _
  rw [← hComp] at hId
  exact SSet.categoricalEquivalences.of_postcomp _ _ hTerm hId

/-- Given two homotopic diagrams `d₀, d₁ : K ⟶ C` in a quasicategory `C`, if `d₀` has a colimit
diagram `q₀`, then `d₁` has a colimit diagram `q₁` homotopic to `q₀`. -/
private theorem exists_colimitDiagram_of_areHomotopic_base {K C : SSet.{u}} [C.Quasicategory]
    {d₀ d₁ : K ⟶ C} (h : AreHomotopic d₀ d₁)
    (q₀ : simplicialRightCone K ⟶ C) (hq₀_base : simplicialJoinInl K Δ[0] ≫ q₀ = d₀)
    (hq₀ : IsColimitDiagram q₀) :
    ∃ q₁ : simplicialRightCone K ⟶ C,
      simplicialJoinInl K Δ[0] ≫ q₁ = d₁ ∧ IsColimitDiagram q₁ ∧ AreHomotopic q₀ q₁ := by
  obtain ⟨H, hH₀, hH₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq d₀ d₁).1 h)
  let J : SSet.{u} := SSet.coherentIso.{u}
  let ev (x : J _⦋0⦌) : (ihom J).obj C ⟶ C :=
    (MonoidalClosed.pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ J)).app C ≫ (pointIhomIsoLocal C).hom
  let H' : K ⟶ (ihom J).obj C := MonoidalClosed.curry ((β_ J K).hom ≫ H)
  have hEv (x : J _⦋0⦌) : H' ≫ ev x = CartesianMonoidalCategory.lift (𝟙 K) (SSet.const x) ≫ H := by
    change MonoidalClosed.curry ((β_ J K).hom ≫ H) ≫
      (MonoidalClosed.pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ J)).app C ≫ (pointIhomIsoLocal C).hom = _
    rw [← Category.assoc]
    dsimp only [pointIhomIsoLocal]
    change CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K) ≫
      MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ J K).hom ≫ H) ≫
        (MonoidalClosed.pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ J)).app C) = _
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry, ← Category.assoc,
      ← Category.assoc]
    congr 1
  have hEv0 : H' ≫ ev SSet.coherentIso.x₀ = d₀ := (hEv SSet.coherentIso.x₀).trans hH₀
  have hEv1 : H' ≫ ev SSet.coherentIso.x₁ = d₁ := (hEv SSet.coherentIso.x₁).trans hH₁
  have hTriv : trivialKanFibrations (ev SSet.coherentIso.x₀) := by
    have : Mono (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ J) :=
      (NatTrans.mono_iff_mono_app _).2 fun n ↦ (mono_iff_injective _).2 fun a b _ ↦ by
        apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext i
        exact Subsingleton.elim (α := Fin 1) _ _
    have hpre : (monomorphisms SSet.{u}).rlp
        ((MonoidalClosed.pre (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ J)).app C) :=
      (SSet.categoricalEquivalences_iff_rlp_monomorphisms_pre
        (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ J)).1
        (coherentIso_endpoint_catEquiv SSet.coherentIso.x₀) C
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hpre
      (MorphismProperty.of_isIso _ _)
  have : Mono (simplicialJoinInl K (Δ[0] : SSet.{u})) := mono_simplicialJoinInl K (Δ[0] : SSet.{u})
  have hLift : HasLiftingProperty (simplicialJoinInl K (Δ[0] : SSet.{u}))
      (ev SSet.coherentIso.x₀) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
    exact hTriv _ inferInstance
  let sq : CommSq H' (simplicialJoinInl K (Δ[0] : SSet.{u})) (ev SSet.coherentIso.x₀) q₀ :=
    ⟨hEv0.trans hq₀_base.symm⟩
  let Q_cone : simplicialRightCone K ⟶ (ihom J).obj C := sq.lift
  have hQ_base : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ Q_cone = H' := sq.fac_left
  have hQ_0 : Q_cone ≫ ev SSet.coherentIso.x₀ = q₀ := sq.fac_right
  let q₁ : simplicialRightCone K ⟶ C := Q_cone ≫ ev SSet.coherentIso.x₁
  have hEvCat (x : J _⦋0⦌) : SSet.categoricalEquivalences (ev x) :=
    SSet.categoricalEquivalences.comp_mem _ _
      ((SSet.categoricalEquivalences_iff_pre (SSet.const x)).1
        (coherentIso_endpoint_catEquiv x) C)
      (SSet.categoricalEquivalences.of_isIso _)
  have hQ_colim : IsColimitDiagram Q_cone :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences (hEvCat SSet.coherentIso.x₀) Q_cone).1
      (hQ_0.symm ▸ hq₀)
  have hq₁_colim : IsColimitDiagram q₁ :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences (hEvCat SSet.coherentIso.x₁) Q_cone).2
      hQ_colim
  have hq₁_base : simplicialJoinInl K Δ[0] ≫ q₁ = d₁ := by
    dsimp only [q₁]
    rw [← Category.assoc, hQ_base, hEv1]
  have hHom : AreHomotopic q₀ q₁ := by
    let K_cyl : simplicialRightCone K ⊗ J ⟶ C :=
      (β_ (simplicialRightCone K) J).hom ≫ MonoidalClosed.uncurry Q_cone
    have hK_end (x : J _⦋0⦌) :
        CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone K)) (SSet.const x) ≫ K_cyl =
          Q_cone ≫ ev x := by
      dsimp only [K_cyl, ev]
      rw [← Category.assoc]
      change CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone K)) (SSet.const x) ≫
          (β_ (simplicialRightCone K) J).hom ≫ MonoidalClosed.uncurry Q_cone =
        CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from (simplicialRightCone K))
            (𝟙 (simplicialRightCone K)) ≫
          MonoidalClosed.uncurry (Q_cone ≫
            (MonoidalClosed.pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ J)).app C)
      rw [MonoidalClosed.uncurry_pre_app, ← Category.assoc, ← Category.assoc]
      congr 1
    exact (areHomotopic_iff_functionSpaceIsoClass_eq q₀ q₁).2
      (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder K_cyl
        ((hK_end SSet.coherentIso.x₀).trans hQ_0) (hK_end SSet.coherentIso.x₁))
  exact ⟨q₁, hq₁_base, hq₁_colim, hHom⟩

/-- If two colimit diagrams `q, q' : K^▷ ⟶ C` have the same base `d : K ⟶ C`, then for any
functor `f : C ⟶ D` into a quasicategory, `q ≫ f` is a colimit diagram iff `q' ≫ f` is. -/
private theorem isColimitDiagram_postcomp_iff_of_same_base {K C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {q q' : simplicialRightCone K ⟶ C}
    (hbase : simplicialJoinInl K Δ[0] ≫ q = simplicialJoinInl K Δ[0] ≫ q')
    (hq : IsColimitDiagram q) (hq' : IsColimitDiagram q') (f : C ⟶ D) :
    IsColimitDiagram (q ≫ f) ↔ IsColimitDiagram (q' ≫ f) := by
  let d := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ q'
  let q₀ := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hbase⟩
  let q'₀ := (simplicialUndercategoryVertexEquiv d).symm ⟨q', rfl⟩
  let : (simplicialUndercategory (d ≫ f)).Quasicategory := quasicategory_simplicialUndercategory _
  have hq0 : IsInfinityColimit d q₀ := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]; exact hq
  have hq'0 : IsInfinityColimit d q'₀ := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]; exact hq'
  have key : IsInfinityColimit (d ≫ f) ((simplicialUndercategoryPostcomp d f).app (op ⦋0⦌) q₀) ↔
      IsInfinityColimit (d ≫ f) ((simplicialUndercategoryPostcomp d f).app (op ⦋0⦌) q'₀) :=
    isInitial_app_iff_of_isInitial (simplicialUndercategoryPostcomp d f) hq0 hq'0
  simpa only [q₀, q'₀, isInfinityColimit_iff_isColimitDiagram,
    simplicialUndercategoryVertexEquiv_postcomp, Equiv.apply_symm_apply] using key

/-! ### Section 4: Unconditional `κ`-filtered trial model and Lurie's (i)–(iii) on a poset -/

private theorem isCardinalFiltered_of_poset_upperBounds {P : Type u} [PartialOrder P]
    {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (h : ∀ S : Set P, HasCardinalLT S κ → ∃ b : P, ∀ a ∈ S, a ≤ b) :
    IsCardinalFiltered P κ where
  nonempty_cocone F hF := by
    have hObj : HasCardinalLT (Set.range F.obj) κ := by
      have hJ : HasCardinalLT _ κ := hasCardinalLT_of_hasCardinalLT_arrow hF
      exact hJ.of_surjective (Set.rangeFactorization F.obj) Set.rangeFactorization_surjective
    obtain ⟨b, hb⟩ := h (Set.range F.obj) hObj
    exact ⟨{ pt := b, ι := { app j := homOfLE (hb (F.obj j) ⟨j, rfl⟩) } }⟩

/-- A marked cylinder `sharp(Δ[1]) ⊗ X ⟶ Y` into a naturally marked quasicategory `Y` induces
homotopic maps at its two endpoints. -/
private theorem functionSpaceIsoClass_eq_of_markedCylinder
    {X Y : MarkedSSet.{u}} (hY : EndpointChain.IsNaturallyMarkedQuasicategory Y)
    (H : MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ X ⟶ Y) :
    let _ : Y.obj.Quasicategory := hY.1
    functionSpaceIsoClass (EndpointChain.markedCylinderEnd X 0 ≫ H).hom =
      functionSpaceIsoClass (EndpointChain.markedCylinderEnd X 1 ≫ H).hom := by
  let : Y.obj.Quasicategory := hY.1
  let H' : X.obj ⊗ (Δ[1] : SSet.{u}) ⟶ Y.obj := (β_ X.obj Δ[1]).hom ≫ H.hom
  have hInv (a : X.obj _⦋0⦌) : Nonempty (Edge.mk' (cylinderEdge H' a)).InvStruct := by
    let e : (Δ[1] : SSet.{u}) ⟶ Y.obj :=
      CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const a) ≫ H.hom
    have he_eq : SSet.yonedaEquiv e = cylinderEdge H' a := by
      change SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const a) ≫ H.hom) =
        SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const a) (𝟙 Δ[1]) ≫
          (β_ X.obj Δ[1]).hom ≫ H.hom)
      congr 1
    have hmem : e ∈ Y.marked := by
      have hLift : CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const a) ∈
          (MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ X).marked := by
        refine ⟨trivial, ?_⟩
        change (CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const a) ≫
          CartesianMonoidalCategory.snd _ _) ∈ X.marked
        rw [CartesianMonoidalCategory.lift_snd]
        exact X.const_mem a
      exact H.map_mem hLift
    rw [← he_eq]
    exact (hY.2 e).1 hmem
  have hCyl := functionSpaceIsoClass_eq_of_cylinder H' hInv
  have h0 : SSet.ι₀ ≫ H' = (EndpointChain.markedCylinderEnd X 0 ≫ H).hom := by
    dsimp only [H', SSet.ι₀, EndpointChain.markedCylinderEnd]
    rw [← Category.assoc]
    congr 1
  have h1 : SSet.ι₁ ≫ H' = (EndpointChain.markedCylinderEnd X 1 ≫ H).hom := by
    dsimp only [H', SSet.ι₁, EndpointChain.markedCylinderEnd]
    rw [← Category.assoc]
    congr 1
  rwa [h0, h1] at hCyl

/-- Compatibility of `catInfinity.homVertexEquiv` with `ambientOppositeHomVertexMap`. -/
private theorem homVertexEquiv_eq_ambientOppositeHomVertexMap
    (C D : SmallQuasicategory.{u}) (v : (C ⟶[SSet.{u + 1}] D) _⦋0⦌) :
    catInfinity.homVertexEquiv C D v =
      ambientOppositeHomVertexMap (a := op D) (b := op C) v := by
  apply fullyFaithfulSSetULift.{u, u + 1}.map_injective
  unfold ambientOppositeHomVertexMap
  rw [fullyFaithfulSSetULift.map_preimage]
  have h := catInfinity.homPointEquiv_homInclusion (catInfinity.homVertexEquiv C D v)
  rw [catInfinity.homVertexEquiv, Equiv.trans_apply, Equiv.apply_symm_apply] at h
  have hu := congrArg MonoidalClosed.uncurry h
  unfold MonoidalClosed.curry' at hu
  rw [MonoidalClosed.uncurry_curry] at hu
  have hu' : (ρ_ (ambientMarkedValue (op C)).obj).hom ≫
      (SSet.uliftFunctor.{u + 1, u}).map (catInfinity.homVertexEquiv C D v) =
      MonoidalClosed.uncurry ((SSet.unitHomEquiv _).symm v ≫ catInfinity.homInclusion C D) := hu.symm
  change (SSet.uliftFunctor.{u + 1, u}).map (catInfinity.homVertexEquiv C D v) = _
  calc (SSet.uliftFunctor.{u + 1, u}).map (catInfinity.homVertexEquiv C D v)
      = (ρ_ (ambientMarkedValue (op C)).obj).inv ≫
          (ρ_ (ambientMarkedValue (op C)).obj).hom ≫
            (SSet.uliftFunctor.{u + 1, u}).map (catInfinity.homVertexEquiv C D v) := by
        rw [Iso.inv_hom_id_assoc]
    _ = (ρ_ (ambientMarkedValue (op C)).obj).inv ≫
          MonoidalClosed.uncurry ((SSet.unitHomEquiv _).symm v ≫ catInfinity.homInclusion C D) := by
        rw [hu']
    _ = _ := rfl

private abbrev catInfinityEdgeSource (e : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) :
    SmallQuasicategory.{u} :=
  catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e))

private abbrev catInfinityEdgeTarget (e : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) :
    SmallQuasicategory.{u} :=
  catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e))

private def catInfinityEdgeAsNerveEdge (e : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) :
    CoherentNerveEdge (C := catInfinitySimplicial.{u})
      (catInfinityEdgeSource e) (catInfinityEdgeTarget e) :=
  ⟨e, rfl, rfl⟩

private theorem opObjEquiv_yonedaEquiv_opIso_inv_comp {X : SSet.{w}} {n : ℕ}
    (f : (Δ[n] : SSet.{w}) ⟶ X) :
    opObjEquiv (SSet.yonedaEquiv ((stdSimplex.opIso ⦋n⦌).inv ≫ SSet.opFunctor.map f)) =
      SSet.yonedaEquiv f := by
  change f.app (op ⦋n⦌) (opObjEquiv ((stdSimplex.opIso ⦋n⦌).inv.app (op ⦋n⦌)
    (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)))) = f.app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
  congr 1
  apply stdSimplex.ext
  intro i
  rw [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
  exact Fin.rev_rev i

set_option backward.isDefEq.respectTransparency false in
/-- On an edge `e : Δ[1] ⟶ catInfinity.{u}`, the functor represented by `e` agrees (up to
`eqToHom`) with `catInfinityUnderlyingMap` of its opposite edge in `ambientOppositeCatInfinity`. -/
private theorem catInfinityEdgeFunctor_eq_underlyingMap
    (e : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) :
    let e' : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u} :=
      (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e ≫ catInfinity.oppositeIso.{u}.hom
    let s' := SSet.yonedaEquiv e'
    let E' : ambientOppositeCatInfinity.{u}.Edge
        (ambientOppositeCatInfinity.{u}.δ 1 s') (ambientOppositeCatInfinity.{u}.δ 0 s') :=
      Edge.mk s' rfl rfl
    ∃ (hSrc : catInfinityUnderlying (ambientOppositeCatInfinity.{u}.δ 0 s') =
        (catInfinityEdgeSource e).1)
      (hTgt : catInfinityUnderlying (ambientOppositeCatInfinity.{u}.δ 1 s') =
        (catInfinityEdgeTarget e).1),
      catInfinityUnderlyingMap E' =
        eqToHom hSrc ≫
          catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge e) ≫
          eqToHom hTgt.symm := by
  intro e' s' E'
  have hEnd0 : stdSimplex.δ (1 : Fin 2) ≫ e' =
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2) ≫ e) ≫
        catInfinity.oppositeIso.{u}.hom := by
    have hNat := stdSimplex_opIso_inv_naturality.{u + 1} (SimplexCategory.δ (1 : Fin 2))
    have hRev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
        SimplexCategory.δ (0 : Fin 2) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j; rfl
    rw [hRev] at hNat
    calc stdSimplex.δ (1 : Fin 2) ≫ e'
        = (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ (stdSimplex.opIso ⦋1⦌).inv) ≫
            SSet.opFunctor.map e ≫ catInfinity.oppositeIso.{u}.hom := by
          dsimp only [e']; rw [← Category.assoc]; rfl
      _ = _ := by rw [hNat, Category.assoc, ← Category.assoc (SSet.opFunctor.map _),
          ← Functor.map_comp]; rfl
  have hEnd1 : stdSimplex.δ (0 : Fin 2) ≫ e' =
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2) ≫ e) ≫
        catInfinity.oppositeIso.{u}.hom := by
    have hNat := stdSimplex_opIso_inv_naturality.{u + 1} (SimplexCategory.δ (0 : Fin 2))
    have hRev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
        SimplexCategory.δ (1 : Fin 2) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j; rfl
    rw [hRev] at hNat
    calc stdSimplex.δ (0 : Fin 2) ≫ e'
        = (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ (stdSimplex.opIso ⦋1⦌).inv) ≫
            SSet.opFunctor.map e ≫ catInfinity.oppositeIso.{u}.hom := by
          dsimp only [e']; rw [← Category.assoc]; rfl
      _ = _ := by rw [hNat, Category.assoc, ← Category.assoc (SSet.opFunctor.map _),
          ← Functor.map_comp]; rfl
  have hVtx (x : (Δ[0] : SSet.{u + 1}) ⟶ catInfinity.{u}) :
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
        (SSet.yonedaEquiv ((stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map x ≫
          catInfinity.oppositeIso.{u}.hom)) =
      op (catInfinity.vertexEquiv (SSet.yonedaEquiv x)) := by
    have h1 : SSet.yonedaEquiv ((stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map x ≫
        catInfinity.oppositeIso.{u}.hom) =
        catInfinity.oppositeIso.{u}.hom.app (op ⦋0⦌) (opObjEquiv.symm (SSet.yonedaEquiv x)) := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      congr 1
      apply opObjEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact opObjEquiv_yonedaEquiv_opIso_inv_comp x
    rw [h1, catInfinity.oppositeIso_vertex]
  have hSrc0 : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (ambientOppositeCatInfinity.{u}.δ 0 s') = op (catInfinityEdgeSource e) := by
    have h : ambientOppositeCatInfinity.{u}.δ 0 s' =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e') := by
      simp [s', stdSimplex.yonedaEquiv_δ_comp]
    rw [h, hEnd1, hVtx]
  have hTgt0 : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (ambientOppositeCatInfinity.{u}.δ 1 s') = op (catInfinityEdgeTarget e) := by
    have h : ambientOppositeCatInfinity.{u}.δ 1 s' =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e') := by
      simp [s', stdSimplex.yonedaEquiv_δ_comp]
    rw [h, hEnd0, hVtx]
  let C := catInfinityEdgeSource e
  let D := catInfinityEdgeTarget e
  refine ⟨congrArg (fun o : SmallQuasicategory.{u}ᵒᵖ ↦ o.unop.1) hSrc0,
    congrArg (fun o : SmallQuasicategory.{u}ᵒᵖ ↦ o.unop.1) hTgt0, ?_⟩
  have hY : SSet.yonedaEquiv e' =
      catInfinity.oppositeIso.{u}.hom.app (op ⦋1⦌) (opObjEquiv.symm (SSet.yonedaEquiv e)) := by
    dsimp only [e']
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    congr 1
    apply opObjEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact opObjEquiv_yonedaEquiv_opIso_inv_comp e
  have hEdgeEq : ∀ (C' D' : SmallQuasicategory.{u}) (hC' : C' = C) (hD' : D' = D)
      (he' : CoherentNerveEdge (C := ambientOppositeQuasicategories.{u}) (op D') (op C'))
      (hval : he'.val = e'),
      ambientOppositeHomVertexMap (a := op D') (b := op C')
          (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u}) (op D') (op C') he') =
        eqToHom (congrArg Subtype.val hC') ≫
          catInfinity.edgeEquiv C D (catInfinityEdgeAsNerveEdge e) ≫
          eqToHom (congrArg Subtype.val hD'.symm) := by
    rintro _ _ rfl rfl he' hval
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [← homVertexEquiv_eq_ambientOppositeHomVertexMap C D]
    change catInfinity.homVertexEquiv C D
        (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u}) (op D) (op C) he') =
      catInfinity.homVertexEquiv C D
        (coherentNerveEdgeEquiv (C := catInfinitySimplicial.{u}) C D (catInfinityEdgeAsNerveEdge e))
    congr 1
    rw [coherentNerveEdgeEquiv_apply, coherentNerveEdgeEquiv_apply]
    congr 1
    let G : NativeCoherentOpposite.O (cosimplicialThickening.{u + 1}.obj ⦋1⦌) ⟶
        ambientOppositeQuasicategories.{u} :=
      enrichedOppositeFunctor (SSet.yonedaEquiv e)
    have hE' : SSet.yonedaEquiv he'.val =
        NativeCoherentOpposite.revForward.{u + 1} ⦋1⦌ ≫ G := by
      rw [hval, hY]
      rfl
    have hRev0 : (NativeCoherentOpposite.revForward.{u + 1} ⦋1⦌).obj coherentIntervalSource =
        op coherentIntervalTarget := rfl
    have hRev1 : (NativeCoherentOpposite.revForward.{u + 1} ⦋1⦌).obj coherentIntervalTarget =
        op coherentIntervalSource := rfl
    have hComp := RightMappingComparison.homMap_comp
      (F := NativeCoherentOpposite.revForward.{u + 1} ⦋1⦌)
      (G := G)
      (H := SSet.yonedaEquiv he'.val) hE'.symm hRev0 hRev1
      (by
        change op ((SSet.yonedaEquiv e).obj coherentIntervalTarget) = op D
        exact congrArg op ((coherentNerveEdge_target e).symm.trans
          (catInfinityEdgeAsNerveEdge e).property.2))
      (by
        change op ((SSet.yonedaEquiv e).obj coherentIntervalSource) = op C
        exact congrArg op ((coherentNerveEdge_source e).symm.trans
          (catInfinityEdgeAsNerveEdge e).property.1))
      ((coherentNerveEdge_source he'.val).symm.trans he'.property.1)
      ((coherentNerveEdge_target he'.val).symm.trans he'.property.2)
    rw [← hComp, ← Category.assoc]
    have hPath : coherentIntervalPathIso.{u + 1}.hom ≫
        RightMappingComparison.homMap (NativeCoherentOpposite.revForward.{u + 1} ⦋1⦌) hRev0 hRev1 =
        coherentIntervalPathIso.{u + 1}.hom := by
      let := intervalPathSubsingleton.{u + 1}
      exact SimplicialThickening.hom_ext_of_subsingleton _ _
    rw [hPath]
    rfl
  exact hEdgeEq
    (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (ambientOppositeCatInfinity.{u}.δ 0 s')).unop
    (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (ambientOppositeCatInfinity.{u}.δ 1 s')).unop
    (congrArg Opposite.unop hSrc0) (congrArg Opposite.unop hTgt0)
    ⟨SSet.yonedaEquiv.symm s', by
      constructor
      · change coherentNerveVertexEquiv _ (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
            SSet.yonedaEquiv.symm s')) = _
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]; rfl
      · change coherentNerveVertexEquiv _ (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
            SSet.yonedaEquiv.symm s')) = _
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]; rfl⟩
    (Equiv.symm_apply_apply _ _)

/-- A 2-simplex `σ : Δ[2] ⟶ catInfinity.{u}` identifies the functor of its long edge `d₁` with
the composite of the functors of `d₂` and `d₀` up to `functionSpaceIsoClass` (modulo endpoint
`eqToHom`s), so `PreservesKappaSmallColimits` transfers across 2-simplices. -/
private theorem catInfinity_twoSimplex_preserves_iff
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}) :
    let e01 := stdSimplex.δ (2 : Fin 3) ≫ σ
    let e12 := stdSimplex.δ (0 : Fin 3) ≫ σ
    let e02 := stdSimplex.δ (1 : Fin 3) ≫ σ
    let f01 := catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge e01)
    let f12 := catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge e12)
    let f02 := catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge e02)
    ∃ (h0 : (catInfinityEdgeSource e02).1 = (catInfinityEdgeSource e01).1)
      (h1 : (catInfinityEdgeTarget e01).1 = (catInfinityEdgeSource e12).1)
      (h2 : (catInfinityEdgeTarget e12).1 = (catInfinityEdgeTarget e02).1),
      functionSpaceIsoClass f02 =
        functionSpaceIsoClass (eqToHom h0 ≫ f01 ≫ eqToHom h1 ≫ f12 ≫ eqToHom h2) := by
  intro e01 e12 e02 f01 f12 f02
  let σ' : (Δ[2] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u} :=
    (stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ ≫ catInfinity.oppositeIso.{u}.hom
  let s := SSet.yonedaEquiv σ'
  let d₂' := stdSimplex.δ (2 : Fin 3) ≫ σ'
  let d₀' := stdSimplex.δ (0 : Fin 3) ≫ σ'
  let d₁' := stdSimplex.δ (1 : Fin 3) ≫ σ'
  have hd₂' : d₂' = (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e12 ≫
      catInfinity.oppositeIso.{u}.hom := by
    dsimp only [d₂', σ', e12]
    have hNat := stdSimplex_opIso_inv_naturality.{u + 1} (SimplexCategory.δ (2 : Fin 3))
    have hRev : SimplexCategory.rev.map (SimplexCategory.δ (2 : Fin 3)) =
        SimplexCategory.δ (0 : Fin 3) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl
    rw [hRev] at hNat
    calc stdSimplex.δ (2 : Fin 3) ≫ (stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ ≫
          catInfinity.oppositeIso.{u}.hom
        = (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ (stdSimplex.opIso ⦋2⦌).inv) ≫
            SSet.opFunctor.map σ ≫ catInfinity.oppositeIso.{u}.hom := by
          rw [← Category.assoc]; rfl
      _ = _ := by rw [hNat, Category.assoc, ← Category.assoc (SSet.opFunctor.map _),
          ← Functor.map_comp]; rfl
  have hd₀' : d₀' = (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e01 ≫
      catInfinity.oppositeIso.{u}.hom := by
    dsimp only [d₀', σ', e01]
    have hNat := stdSimplex_opIso_inv_naturality.{u + 1} (SimplexCategory.δ (0 : Fin 3))
    have hRev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 3)) =
        SimplexCategory.δ (2 : Fin 3) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl
    rw [hRev] at hNat
    calc stdSimplex.δ (0 : Fin 3) ≫ (stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ ≫
          catInfinity.oppositeIso.{u}.hom
        = (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ (stdSimplex.opIso ⦋2⦌).inv) ≫
            SSet.opFunctor.map σ ≫ catInfinity.oppositeIso.{u}.hom := by
          rw [← Category.assoc]; rfl
      _ = _ := by rw [hNat, Category.assoc, ← Category.assoc (SSet.opFunctor.map _),
          ← Functor.map_comp]; rfl
  have hd₁' : d₁' = (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e02 ≫
      catInfinity.oppositeIso.{u}.hom := by
    dsimp only [d₁', σ', e02]
    have hNat := stdSimplex_opIso_inv_naturality.{u + 1} (SimplexCategory.δ (1 : Fin 3))
    have hRev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 3)) =
        SimplexCategory.δ (1 : Fin 3) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl
    rw [hRev] at hNat
    calc stdSimplex.δ (1 : Fin 3) ≫ (stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ ≫
          catInfinity.oppositeIso.{u}.hom
        = (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ (stdSimplex.opIso ⦋2⦌).inv) ≫
            SSet.opFunctor.map σ ≫ catInfinity.oppositeIso.{u}.hom := by
          rw [← Category.assoc]; rfl
      _ = _ := by rw [hNat, Category.assoc, ← Category.assoc (SSet.opFunctor.map _),
          ← Functor.map_comp]; rfl
  let x := ambientOppositeCatInfinity.{u}.δ 1 (ambientOppositeCatInfinity.{u}.δ 2 s)
  let y := ambientOppositeCatInfinity.{u}.δ 0 (ambientOppositeCatInfinity.{u}.δ 2 s)
  let z := ambientOppositeCatInfinity.{u}.δ 0 (ambientOppositeCatInfinity.{u}.δ 0 s)
  have hxy : ambientOppositeCatInfinity.{u}.δ 1 (ambientOppositeCatInfinity.{u}.δ 0 s) = y := by
    change (ambientOppositeCatInfinity.{u}.map _ ≫ ambientOppositeCatInfinity.{u}.map _) s =
      (ambientOppositeCatInfinity.{u}.map _ ≫ ambientOppositeCatInfinity.{u}.map _) s
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f ↦ ambientOppositeCatInfinity.{u}.map f s) ?_
    apply Quiver.Hom.unop_inj; apply SimplexCategory.Hom.ext; apply OrderHom.ext
    funext i; fin_cases i; rfl
  have hxz : ambientOppositeCatInfinity.{u}.δ 1 (ambientOppositeCatInfinity.{u}.δ 1 s) = x := by
    change (ambientOppositeCatInfinity.{u}.map _ ≫ ambientOppositeCatInfinity.{u}.map _) s =
      (ambientOppositeCatInfinity.{u}.map _ ≫ ambientOppositeCatInfinity.{u}.map _) s
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f ↦ ambientOppositeCatInfinity.{u}.map f s) ?_
    apply Quiver.Hom.unop_inj; apply SimplexCategory.Hom.ext; apply OrderHom.ext
    funext i; fin_cases i; rfl
  have hyz : ambientOppositeCatInfinity.{u}.δ 0 (ambientOppositeCatInfinity.{u}.δ 1 s) = z := by
    change (ambientOppositeCatInfinity.{u}.map _ ≫ ambientOppositeCatInfinity.{u}.map _) s =
      (ambientOppositeCatInfinity.{u}.map _ ≫ ambientOppositeCatInfinity.{u}.map _) s
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f ↦ ambientOppositeCatInfinity.{u}.map f s) ?_
    apply Quiver.Hom.unop_inj; apply SimplexCategory.Hom.ext; apply OrderHom.ext
    funext i; fin_cases i; rfl
  let e_xy : ambientOppositeCatInfinity.{u}.Edge x y :=
    Edge.mk (ambientOppositeCatInfinity.{u}.δ 2 s) rfl rfl
  let e_yz : ambientOppositeCatInfinity.{u}.Edge y z :=
    Edge.mk (ambientOppositeCatInfinity.{u}.δ 0 s) hxy rfl
  let e_xz : ambientOppositeCatInfinity.{u}.Edge x z :=
    Edge.mk (ambientOppositeCatInfinity.{u}.δ 1 s) hxz hyz
  have hComp := catInfinityUnderlyingMap_class_comp e_xy e_yz e_xz
    (Edge.CompStruct.mk s rfl rfl rfl)
  obtain ⟨h01_s, h01_t, hf01⟩ := catInfinityEdgeFunctor_eq_underlyingMap e01
  obtain ⟨h12_s, h12_t, hf12⟩ := catInfinityEdgeFunctor_eq_underlyingMap e12
  obtain ⟨h02_s, h02_t, hf02⟩ := catInfinityEdgeFunctor_eq_underlyingMap e02
  have hs_d2 : ambientOppositeCatInfinity.{u}.δ 2 s = SSet.yonedaEquiv d₂' := by
    simp [s, d₂', stdSimplex.yonedaEquiv_δ_comp]
  have hs_d0 : ambientOppositeCatInfinity.{u}.δ 0 s = SSet.yonedaEquiv d₀' := by
    simp [s, d₀', stdSimplex.yonedaEquiv_δ_comp]
  have hs_d1 : ambientOppositeCatInfinity.{u}.δ 1 s = SSet.yonedaEquiv d₁' := by
    simp [s, d₁', stdSimplex.yonedaEquiv_δ_comp]
  have hx_eq : catInfinityUnderlying x = (catInfinityEdgeTarget e12).1 := by
    have h := h12_t
    rw [← hd₂', ← hs_d2] at h
    exact h
  have hy_eq : catInfinityUnderlying y = (catInfinityEdgeSource e12).1 := by
    have h := h12_s
    rw [← hd₂', ← hs_d2] at h
    exact h
  have hy_eq' : catInfinityUnderlying y = (catInfinityEdgeTarget e01).1 := by
    have h := h01_t
    rw [← hd₀', ← hs_d0, hxy] at h
    exact h
  have hz_eq : catInfinityUnderlying z = (catInfinityEdgeSource e01).1 := by
    have h := h01_s
    rw [← hd₀', ← hs_d0] at h
    exact h
  have hx_eq' : catInfinityUnderlying x = (catInfinityEdgeTarget e02).1 := by
    have h := h02_t
    rw [← hd₁', ← hs_d1, hxz] at h
    exact h
  have hz_eq' : catInfinityUnderlying z = (catInfinityEdgeSource e02).1 := by
    have h := h02_s
    rw [← hd₁', ← hs_d1, hyz] at h
    exact h
  have h0 : (catInfinityEdgeSource e02).1 = (catInfinityEdgeSource e01).1 := hz_eq'.symm.trans hz_eq
  have h1 : (catInfinityEdgeTarget e01).1 = (catInfinityEdgeSource e12).1 := hy_eq'.symm.trans hy_eq
  have h2 : (catInfinityEdgeTarget e12).1 = (catInfinityEdgeTarget e02).1 := hx_eq.symm.trans hx_eq'
  refine ⟨h0, h1, h2, ?_⟩
  have hMap_xy : catInfinityUnderlyingMap e_xy =
      eqToHom hy_eq ≫ f12 ≫ eqToHom hx_eq.symm := by
    have ht := underlyingMap_transport
      (x := x) (y := y) (x' := ambientOppositeCatInfinity.{u}.δ 1 (SSet.yonedaEquiv d₂'))
      (y' := ambientOppositeCatInfinity.{u}.δ 0 (SSet.yonedaEquiv d₂'))
      (by simp [x, hs_d2]) (by simp [y, hs_d2]) e_xy (Edge.mk (SSet.yonedaEquiv d₂') rfl rfl) hs_d2
    have h' : catInfinityUnderlyingMap (Edge.mk (SSet.yonedaEquiv d₂') rfl rfl) =
        eqToHom (by rw [← hd₂'] at h12_s; exact h12_s) ≫ f12 ≫
          eqToHom (by rw [← hd₂'] at h12_t; exact h12_t.symm) := by
      dsimp only [f12]
      generalize hd2_gen : d₂' = e_g at hd₂' ⊢
      subst hd₂'
      exact hf12
    have heq := congrArg (· ≫ eqToHom (congrArg catInfinityUnderlying
      (show x = ambientOppositeCatInfinity.{u}.δ 1 (SSet.yonedaEquiv d₂') by simp [x, hs_d2])).symm) ht
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at heq
    rw [heq, h']
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hMap_yz : catInfinityUnderlyingMap e_yz =
      eqToHom hz_eq ≫ f01 ≫ eqToHom hy_eq'.symm := by
    have ht := underlyingMap_transport
      (x := y) (y := z) (x' := ambientOppositeCatInfinity.{u}.δ 1 (SSet.yonedaEquiv d₀'))
      (y' := ambientOppositeCatInfinity.{u}.δ 0 (SSet.yonedaEquiv d₀'))
      (by simp [← hxy, hs_d0]) (by simp [z, hs_d0]) e_yz (Edge.mk (SSet.yonedaEquiv d₀') rfl rfl) hs_d0
    have h' : catInfinityUnderlyingMap (Edge.mk (SSet.yonedaEquiv d₀') rfl rfl) =
        eqToHom (by rw [← hd₀'] at h01_s; exact h01_s) ≫ f01 ≫
          eqToHom (by rw [← hd₀'] at h01_t; exact h01_t.symm) := by
      dsimp only [f01]
      generalize hd0_gen : d₀' = e_g at hd₀' ⊢
      subst hd₀'
      exact hf01
    have heq := congrArg (· ≫ eqToHom (congrArg catInfinityUnderlying
      (show y = ambientOppositeCatInfinity.{u}.δ 1 (SSet.yonedaEquiv d₀') by simp [← hxy, hs_d0])).symm) ht
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at heq
    rw [heq, h']
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hMap_xz : catInfinityUnderlyingMap e_xz =
      eqToHom hz_eq' ≫ f02 ≫ eqToHom hx_eq'.symm := by
    have ht := underlyingMap_transport
      (x := x) (y := z) (x' := ambientOppositeCatInfinity.{u}.δ 1 (SSet.yonedaEquiv d₁'))
      (y' := ambientOppositeCatInfinity.{u}.δ 0 (SSet.yonedaEquiv d₁'))
      (by simp [← hxz, hs_d1]) (by simp [← hyz, hs_d1]) e_xz (Edge.mk (SSet.yonedaEquiv d₁') rfl rfl) hs_d1
    have h' : catInfinityUnderlyingMap (Edge.mk (SSet.yonedaEquiv d₁') rfl rfl) =
        eqToHom (by rw [← hd₁'] at h02_s; exact h02_s) ≫ f02 ≫
          eqToHom (by rw [← hd₁'] at h02_t; exact h02_t.symm) := by
      dsimp only [f02]
      generalize hd1_gen : d₁' = e_g at hd₁' ⊢
      subst hd₁'
      exact hf02
    have heq := congrArg (· ≫ eqToHom (congrArg catInfinityUnderlying
      (show x = ambientOppositeCatInfinity.{u}.δ 1 (SSet.yonedaEquiv d₁') by simp [← hxz, hs_d1])).symm) ht
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at heq
    rw [heq, h']
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rw [hMap_xz, hMap_yz, hMap_xy] at hComp
  have hPre := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hComp
  have hPost : AreHomotopic
      (eqToHom hz_eq'.symm ≫ (eqToHom hz_eq' ≫ f02 ≫ eqToHom hx_eq'.symm) ≫ eqToHom hx_eq')
      (eqToHom hz_eq'.symm ≫
        ((eqToHom hz_eq ≫ f01 ≫ eqToHom hy_eq'.symm) ≫
          (eqToHom hy_eq ≫ f12 ≫ eqToHom hx_eq.symm)) ≫ eqToHom hx_eq') :=
    (hPre.comp_right (eqToHom hx_eq')).comp_left (eqToHom hz_eq'.symm)
  have hL : eqToHom hz_eq'.symm ≫ (eqToHom hz_eq' ≫ f02 ≫ eqToHom hx_eq'.symm) ≫ eqToHom hx_eq' =
      f02 := by
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  have hR : eqToHom hz_eq'.symm ≫
        ((eqToHom hz_eq ≫ f01 ≫ eqToHom hy_eq'.symm) ≫
          (eqToHom hy_eq ≫ f12 ≫ eqToHom hx_eq.symm)) ≫ eqToHom hx_eq' =
      eqToHom h0 ≫ f01 ≫ eqToHom h1 ≫ f12 ≫ eqToHom h2 := by
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rw [hL, hR] at hPost
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hPost

set_option maxHeartbeats 800000 in
/-- For a poset `P : Type (u + 1)` and `p ≤ q`, the strict composite
`section_p ≫ orderMap_{p ≤ q} ≫ projection_q` in the bounded marked coend equals the action
of the edge flag `p ≤ q` in `F`. -/
private theorem boundedMarkedSection_orderMap_projection
    {P : Type (u + 1)} [PartialOrder P]
    (F : MarkedSimplicialPresheafDiagram (EndpointChain.oppositeFlags P))
    {p q : P} (hpq : p ≤ q) :
    (EndpointChain.boundedMarkedConeCoendSection p (EndpointChain.boundedRestriction p F) ≫
      EndpointChain.boundedCoendOrderMap hpq F ≫
      EndpointChain.boundedMarkedConeCoendProjection q
        (EndpointChain.boundedRestriction q F)).hom =
      { app := fun n ↦ ↾fun v ↦ SimplicialPresheafDiagram.act F.diagram.presheaf
          (x := op ⟨q⟩) (y := op ⟨p⟩)
          ((Functor.const _).obj (EndpointChain.edge hpq)) v
        naturality := fun n m a ↦ by
          apply ConcreteCategory.hom_ext
          intro v
          exact (SimplicialPresheafDiagram.act_map F.diagram.presheaf (x := op ⟨q⟩) (y := op ⟨p⟩) a
            ((Functor.const _).obj (EndpointChain.edge hpq)) v).symm } := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro v
  change (EndpointChain.boundedConeCoendProjection q
      (EndpointChain.boundedRestriction q F).diagram).app n
    ((EndpointChain.boundedCoendOrderMap hpq F).hom.app n
      (Quot.mk _ ⟨EndpointChain.boundedMaximum p,
        (Functor.const _).obj
          (EndpointChain.edge (a := (↑(⟨p, le_rfl⟩ : Set.Iic p) : WithTop (Set.Iic p))) le_top),
        v⟩)) = _
  rw [EndpointChain.boundedCoendOrderMap_on_generator]
  refine (SimplicialPresheafDiagram.restrict_act (EndpointChain.boundedFlagInclusion q)
    F.diagram (x := EndpointChain.boundedMaximum q) (y := op ⟨⟨p, hpq⟩⟩) _ v).trans ?_
  congr 1
  apply nerve.ext_of_isThin
  funext k
  change (((EndpointChain.edge (a := (↑(⟨p, le_rfl⟩ : Set.Iic p) : WithTop (Set.Iic p))) le_top).map
      (EndpointChain.boundOrderMapTip hpq)).map
      (EndpointChain.collapseBoundedTip q)).map
      (OrderHom.Subtype.val (fun x ↦ x ∈ Set.Iic q)) =
    EndpointChain.edge hpq
  apply EndpointChain.ext
  intro z
  simp only [EndpointChain.mem_map, EndpointChain.mem_edge]
  constructor
  · rintro ⟨w, ⟨v', ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    rcases hu with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (hz | hz)
    · rw [hz]
      exact ⟨⟨p, hpq⟩, ⟨↑(⟨p, hpq⟩ : Set.Iic q),
        ⟨↑(⟨p, le_rfl⟩ : Set.Iic p), Or.inl rfl, rfl⟩, rfl⟩, rfl⟩
    · rw [hz]
      exact ⟨⟨q, le_rfl⟩, ⟨⊤, ⟨⊤, Or.inr rfl, rfl⟩, rfl⟩, rfl⟩

private theorem enrichedFunctor_map_heq {C D : SmallSimplicialCategory.{w}}
    {F G : C ⟶ D} (h : F = G) (x y : C) :
    HEq (F.map x y) (G.map x y) := by
  subst h
  rfl

set_option maxHeartbeats 1600000 in
/-- Reading back the action of an edge `p ≤ q` in `baseMarkedCone (markedPresheafFromTopFlagCone c)`
as the underlying functor of the edge `q → p` in `(nerve P).op` mapped by `c`. -/
private theorem stageEdge_readback_eq_act
    {P : Type (u + 1)} [PartialOrder P]
    (c : simplicialLeftCone (nerve P).op ⟶ ambientOppositeCatInfinity.{u})
    {p q : P} (hpq : p ≤ q) :
    let φ := EndpointChain.labelFromTopFlagCone P c
    let G := EndpointChain.markedPresheafFromTopFlagCone P c
    let F := EndpointChain.baseMarkedCone G
    let e_op : (Δ[1] : SSet.{u + 1}) ⟶ (nerve P).op :=
      (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map
        (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE hpq)))
    let e_amb : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u} :=
      e_op ≫ simplicialLeftConeDiagram.app (nerve P).op ≫ c
    let s_amb := SSet.yonedaEquiv e_amb
    let E_amb : ambientOppositeCatInfinity.{u}.Edge
        (ambientOppositeCatInfinity.{u}.δ 1 s_amb) (ambientOppositeCatInfinity.{u}.δ 0 s_amb) :=
      Edge.mk s_amb rfl rfl
    ∃ (hSrc : catInfinityUnderlying (ambientOppositeCatInfinity.{u}.δ 0 s_amb) =
        EndpointChain.ambientUnderlyingObj (φ.obj (EndpointChain.flagStage p)))
      (hTgt : catInfinityUnderlying (ambientOppositeCatInfinity.{u}.δ 1 s_amb) =
        EndpointChain.ambientUnderlyingObj (φ.obj (EndpointChain.flagStage q))),
      eqToHom (congrArg MarkedSSet.obj (EndpointChain.originalConeStageValue c p)) ≫
        (SSet.uliftFunctor.{u + 1, u}).map
          (eqToHom hSrc.symm ≫ catInfinityUnderlyingMap E_amb ≫ eqToHom hTgt) ≫
        eqToHom (congrArg MarkedSSet.obj (EndpointChain.originalConeStageValue c q)).symm =
        { app := fun n ↦ ↾fun v ↦ SimplicialPresheafDiagram.act F.diagram.presheaf
            (x := op ⟨q⟩) (y := op ⟨p⟩)
            ((Functor.const _).obj (EndpointChain.edge hpq)) v
          naturality := fun n m a ↦ by
            apply ConcreteCategory.hom_ext
            intro v
            exact (SimplicialPresheafDiagram.act_map F.diagram.presheaf
              (x := op ⟨q⟩) (y := op ⟨p⟩) a
              ((Functor.const _).obj (EndpointChain.edge hpq)) v).symm } := by
  intro φ G F e_op e_amb s_amb E_amb
  let fOrder : EndpointChain.BoundInterval.{u + 1} →o WithTop P :=
    ⟨fun i ↦ if i.down = 0 then (p : WithTop P) else (q : WithTop P), by
      intro a b hab
      rcases a with ⟨a⟩; rcases b with ⟨b⟩
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · exact WithTop.coe_le_coe.2 hpq
      · exact absurd hab (by decide)
      · exact le_rfl⟩
  let e_flag : CoherentNerveEdge (φ.obj (EndpointChain.flagStage q))
      (φ.obj (EndpointChain.flagStage p)) :=
    EndpointChain.boundFlagEdge.map (EndpointChain.oppositeFlagMap fOrder ≫ φ)
  have he_val : e_flag.val = e_amb := by
    change (EndpointChain.oppositeBoundIntervalSimplex.{u + 1} ≫
        EndpointChain.oppositeFlagNerve (𝟙 EndpointChain.BoundFlags.{u + 1})) ≫
      simplicialNerveFunctor.map (EndpointChain.oppositeFlagMap fOrder ≫ φ) = e_amb
    rw [Category.assoc, ← EndpointChain.oppositeFlagNerve_postcomp, Category.id_comp,
      ← EndpointChain.oppositeFlagNerve_naturality]
    dsimp only [e_amb]
    rw [← EndpointChain.topFlagLabel_roundtrip P c, ← Category.assoc (simplicialLeftConeDiagram.app _),
      EndpointChain.topFlagLeftConeChart_base, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ EndpointChain.oppositeFlagNerve φ) ?_
    apply SSet.yonedaEquiv.injective
    apply SSet.opObjEquiv.injective
    apply nerve.ext_of_isThin
    funext i
    fin_cases i <;> rfl
  have hVert_tgt : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (ambientOppositeCatInfinity.{u}.δ 0 s_amb) = φ.obj (EndpointChain.flagStage p) := by
    have ht := e_flag.property.2
    rw [he_val] at ht
    dsimp only [s_amb]
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    exact ht
  have hVert_src : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (ambientOppositeCatInfinity.{u}.δ 1 s_amb) = φ.obj (EndpointChain.flagStage q) := by
    have hs := e_flag.property.1
    rw [he_val] at hs
    dsimp only [s_amb]
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    exact hs
  refine ⟨congrArg EndpointChain.ambientUnderlyingObj hVert_tgt,
    congrArg EndpointChain.ambientUnderlyingObj hVert_src, ?_⟩
  have hread := EndpointChain.coherentEdge_readback E_amb
    e_flag hVert_src hVert_tgt (by rw [he_val]; exact Equiv.symm_apply_apply _ _)
  have hEq : eqToHom (congrArg EndpointChain.ambientUnderlyingObj hVert_tgt).symm ≫
      catInfinityUnderlyingMap E_amb ≫
      eqToHom (congrArg EndpointChain.ambientUnderlyingObj hVert_src) =
      ambientOppositeHomVertexMap (coherentNerveEdgeEquiv _ _ e_flag) := by
    rw [hread, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [hEq]
  have hEdgeVert : coherentNerveEdgeEquiv _ _ e_flag =
      (φ.map (EndpointChain.flagStage q) (EndpointChain.flagStage p)).app (op ⦋0⦌)
        ((Functor.const _).obj (EndpointChain.edge (a := (p : WithTop P)) (b := (q : WithTop P))
          (WithTop.coe_le_coe.2 hpq))) := by
    change coherentNerveEdgeEquiv _ _ (EndpointChain.boundFlagEdge.map
      (EndpointChain.oppositeFlagMap fOrder ≫ φ)) = _
    rw [coherentNerveEdgeEquiv_naturality]
    refine congrArg ((φ.map (EndpointChain.flagStage q) (EndpointChain.flagStage p)).app (op ⦋0⦌)) ?_
    apply nerve.ext_of_isThin
    funext k
    let c₀ := (coherentNerveEdgeEquiv _ _ EndpointChain.boundFlagEdge.{u + 1}).obj k
    have hc₀ : c₀ = EndpointChain.edge (a := ULift.up (0 : Fin 2)) (b := ULift.up (1 : Fin 2))
        (by decide) := by
      ext z
      rw [EndpointChain.mem_edge]
      constructor
      · intro _
        rcases z with ⟨z⟩
        fin_cases z
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact c₀.left
        · exact c₀.right
    change c₀.map fOrder = EndpointChain.edge (a := (p : WithTop P)) (b := (q : WithTop P))
      (WithTop.coe_le_coe.2 hpq)
    rw [hc₀]
    ext z
    simp only [EndpointChain.mem_map, EndpointChain.mem_edge]
    constructor
    · rintro ⟨w, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨ULift.up 0, Or.inl rfl, rfl⟩
      · exact ⟨ULift.up 1, Or.inr rfl, rfl⟩
  rw [hEdgeVert]
  have hAct := EndpointChain.ambientMarkedLabel_vertex_apply G φ.obj
    (EndpointChain.ambientRestrictionValueIso φ)
    (x := EndpointChain.flagStage q) (y := EndpointChain.flagStage p)
    ((Functor.const _).obj (EndpointChain.edge (a := (p : WithTop P)) (b := (q : WithTop P))
      (WithTop.coe_le_coe.2 hpq)))
  have hLabel : ambientLabelOfMarkedPresheaf G φ.obj
      (EndpointChain.ambientRestrictionValueIso φ) = φ :=
    EndpointChain.ambientLabelOfMarkedPresheaf_restrict φ
  have hMap : (ambientLabelOfMarkedPresheaf G φ.obj
      (EndpointChain.ambientRestrictionValueIso φ)).map
        (EndpointChain.flagStage q) (EndpointChain.flagStage p) =
      φ.map (EndpointChain.flagStage q) (EndpointChain.flagStage p) :=
    eq_of_heq (enrichedFunctor_map_heq hLabel (EndpointChain.flagStage q) (EndpointChain.flagStage p))
  have he_hom (r : P) :
      eqToHom (congrArg MarkedSSet.obj (EndpointChain.originalConeStageValue c r)) =
        (EndpointChain.ambientRestrictionValueIso φ (EndpointChain.flagStage r)).hom.hom := by
    dsimp only [EndpointChain.ambientRestrictionValueIso]
    generalize MarkedSimplicialPresheafDiagram.restrict_value φ ambientMarkedEvaluation
      (EndpointChain.flagStage r) = h
    cases h
    rfl
  have he_inv (r : P) :
      eqToHom (congrArg MarkedSSet.obj (EndpointChain.originalConeStageValue c r)).symm =
        (EndpointChain.ambientRestrictionValueIso φ (EndpointChain.flagStage r)).inv.hom := by
    dsimp only [EndpointChain.ambientRestrictionValueIso]
    generalize MarkedSimplicialPresheafDiagram.restrict_value φ ambientMarkedEvaluation
      (EndpointChain.flagStage r) = h
    cases h
    rfl
  rw [he_hom p, he_inv q]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro v
  let ep := EndpointChain.ambientRestrictionValueIso φ (EndpointChain.flagStage p)
  let eq := EndpointChain.ambientRestrictionValueIso φ (EndpointChain.flagStage q)
  have hApp := hAct n (ep.hom.hom.app n v)
  dsimp only at hApp
  rw [hMap] at hApp
  have hep_id : ep.inv.hom.app n (ep.hom.hom.app n v) = v := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg MarkedSSet.Hom.hom ep.hom_inv_id) n) v
    exact h
  have heq_id (w : (G.value (EndpointChain.flagStage q)).obj.obj n) :
      eq.inv.hom.app n (eq.hom.hom.app n w) = w := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg MarkedSSet.Hom.hom eq.hom_inv_id) n) w
    exact h
  change eq.inv.hom.app n ((EndpointChain.liftS.map (ambientOppositeHomVertexMap _)).app n
      (ep.hom.hom.app n v)) = _
  refine (congrArg (eq.inv.hom.app n) hApp).trans ?_
  change eq.inv.hom.app n (eq.hom.hom.app n (SimplicialPresheafDiagram.act G.diagram.presheaf _
    (ep.inv.hom.app n (ep.hom.hom.app n v)))) = _
  rw [heq_id, hep_id]
  refine Eq.trans ?_ (SimplicialPresheafDiagram.restrict_act (EndpointChain.coneFlagInclusion P)
    G.diagram (x := op ⟨q⟩) (y := op ⟨p⟩)
    ((Functor.const _).obj (EndpointChain.edge hpq)) v).symm
  congr 1
  apply nerve.ext_of_isThin
  funext k
  change EndpointChain.edge (a := (p : WithTop P)) (b := (q : WithTop P))
      (WithTop.coe_le_coe.2 hpq) =
    (EndpointChain.edge hpq).map
      ⟨fun a : P ↦ (a : WithTop P), fun _ _ h ↦ WithTop.coe_le_coe.2 h⟩
  apply EndpointChain.ext
  intro z
  simp only [EndpointChain.mem_map, EndpointChain.mem_edge]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨p, Or.inl rfl, rfl⟩
    · exact ⟨q, Or.inr rfl, rfl⟩
  · rintro ⟨w, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

set_option maxHeartbeats 2000000 in
/-- Given a `κ`-filtered poset `P : Type u` and a limit diagram `c` on `(nerve (ULift P)).op`
in `ambientOppositeCatInfinity.{u}` whose stages admit `κ`-small colimits and whose transition
edges preserve `κ`-small colimits, the apex `N` admits `κ`-small colimits, every leg `S_p ⟶ N`
preserves `κ`-small colimits, and a functor `f : N ⟶ D` preserves `κ`-small colimits iff every
leg composite does. -/
private theorem poset_catRexKappa_closure
    {κ : Cardinal.{u}} [Fact κ.IsRegular]
    {P : Type u} [PartialOrder P] [IsCardinalFiltered P κ]
    (c : simplicialLeftCone (nerve (ULift.{u + 1, u} P)).op ⟶ ambientOppositeCatInfinity.{u})
    (hc : IsLimitDiagram c)
    (hStageAdmit : ∀ p : P, HasKappaSmallColimits
      (catInfinityUnderlying ((simplicialLeftConeDiagram.app (nerve (ULift.{u + 1, u} P)).op ≫ c).app
        (op ⦋0⦌) (EndpointChain.oppositePosetPoint (ULift.up p)))) κ)
    (hEdgePres : ∀ {p q : P} (hpq : p ≤ q),
      let e_op : (Δ[1] : SSet.{u + 1}) ⟶ (nerve (ULift.{u + 1, u} P)).op :=
        (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map
          (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (show ULift.up p ≤ ULift.up q from hpq))))
      let e_amb := e_op ≫ simplicialLeftConeDiagram.app (nerve (ULift.{u + 1, u} P)).op ≫ c
      let s_amb := SSet.yonedaEquiv e_amb
      PreservesKappaSmallColimits (catInfinityUnderlyingMap
        (Edge.mk (x₀ := ambientOppositeCatInfinity.{u}.δ 1 s_amb)
          (x₁ := ambientOppositeCatInfinity.{u}.δ 0 s_amb) s_amb rfl rfl)) κ) :
    HasKappaSmallColimits (catInfinityUnderlying (catInfinityCoconeApex c)) κ ∧
    (∀ p : P, PreservesKappaSmallColimits
      (catInfinityCoconeLeg c (EndpointChain.oppositePosetPoint (ULift.up p))) κ) ∧
    (∀ (D : SSet.{u}) [D.Quasicategory] (f : catInfinityUnderlying (catInfinityCoconeApex c) ⟶ D),
      PreservesKappaSmallColimits f κ ↔
        ∀ p : P, PreservesKappaSmallColimits
          (catInfinityCoconeLeg c (EndpointChain.oppositePosetPoint (ULift.up p)) ≫ f) κ) := by
  let : CategoryTheory.IsFiltered P := isFiltered_of_isCardinalFiltered P κ
  let eC := EndpointChain.posetULiftEquivalence P
  let : CategoryTheory.IsFiltered (ULift.{u + 1, u} P) :=
    CategoryTheory.IsFiltered.of_equivalence eC
  let : Small.{u} (ULift.{u + 1, u} P) := small_of_injective ULift.down_injective
  let j := eC.functor
  let : j.Final := inferInstance
  let G := EndpointChain.markedPresheafFromTopFlagCone (ULift.{u + 1, u} P) c
  let F := EndpointChain.baseMarkedCone G
  let N := G.value (EndpointChain.coneTip (ULift.{u + 1, u} P))
  let t := EndpointChain.originalMarkedConeMap G
  let : ∀ p : ULift.{u + 1, u} P, FunctorToTypes.Small.{u} (F.value (op ⟨p⟩)).obj :=
    EndpointChain.smallOriginalConeStage c
  let : FunctorToTypes.Small.{u} N.obj := EndpointChain.smallOriginalConeTip c
  let hS : ∀ p : ULift.{u + 1, u} P,
      EndpointChain.IsNaturallyMarkedQuasicategory (F.value (op ⟨p⟩)) :=
    EndpointChain.naturalOriginalConeStage c
  let hN : EndpointChain.IsNaturallyMarkedQuasicategory N :=
    EndpointChain.naturalOriginalConeTip c
  -- Build the strict `P`-diagram `R.Z : P ⥤ MarkedSSet.{u}` and its colimit `Q`.
  let cBound := (EndpointChain.boundedMarkedCoendCocone F).whisker j
  let hcBound : IsColimit cBound :=
    (CategoryTheory.Functor.Final.isColimitWhiskerEquiv j _).symm
      (EndpointChain.isColimit_boundedMarkedCoendCocone F)
  let : ∀ k : P, FunctorToTypes.Small.{u}
      ((j ⋙ EndpointChain.boundedMarkedCoendDiagram F).obj k).obj :=
    fun k ↦ EndpointChain.smallBound F (j.obj k)
  let : ∀ k : P, FunctorToTypes.Small.{u}
      ((EndpointChain.boundedRestriction (j.obj k) F).value
        (EndpointChain.boundedMaximum (j.obj k))).obj :=
    fun k ↦ EndpointChain.smallOriginalConeStage c (j.obj k)
  let : FunctorToTypes.Small.{u} cBound.pt.obj := EndpointChain.smallRaw F
  let : ∀ k : P, FunctorToTypes.Small.{u}
      (EndpointChain.boundedMarkedConeCoend (j.obj k)
        (EndpointChain.boundedRestriction (j.obj k) F)).obj :=
    fun k ↦ EndpointChain.smallBound F (j.obj k)
  let D_sh := MarkedSSet.shrinkMarkedDiagram (j ⋙ EndpointChain.boundedMarkedCoendDiagram F)
  let c_sh := EndpointChain.shrinkMarkedCocone cBound
  have hc_sh : IsColimit c_sh := EndpointChain.isColimit_shrinkMarkedCocone hcBound
  let S (k : P) := MarkedSSet.shrinkMarked (F.value (op ⟨j.obj k⟩))
  let s (k : P) : S k ⟶ D_sh.obj k :=
    MarkedSSet.shrinkMarkedMap
      (EndpointChain.boundedMarkedConeCoendSection (j.obj k)
        (EndpointChain.boundedRestriction (j.obj k) F))
  let r_proj (k : P) : D_sh.obj k ⟶ S k :=
    MarkedSSet.shrinkMarkedMap
      (EndpointChain.boundedMarkedConeCoendProjection (j.obj k)
        (EndpointChain.boundedRestriction (j.obj k) F))
  have hs (k : P) : MarkedSSet.absoluteCartesianEquivalences (s k) := by
    let p := j.obj k
    let H := EndpointChain.boundedRestriction p F
    let : FunctorToTypes.Small.{u} (EndpointChain.boundedMarkedConeCoend p H).obj :=
      EndpointChain.smallBound F p
    let : FunctorToTypes.Small.{u} (H.value (EndpointChain.boundedMaximum p)).obj :=
      EndpointChain.smallOriginalConeStage c p
    exact EndpointChain.absoluteCartesianEquivalence_shrink_of_marked_retraction
      (EndpointChain.boundedMarkedConeCoendSection p H)
      (EndpointChain.boundedMarkedConeCoendProjection p H)
      (EndpointChain.boundedMarkedConeCoendCylinder p H)
      (MarkedSSet.hom_ext (EndpointChain.boundedConeCoendCylinder_zero p H.diagram))
      (MarkedSSet.hom_ext (EndpointChain.boundedConeCoendCylinder_one p H.diagram))
      (MarkedSSet.hom_ext (EndpointChain.boundedConeCoendSection_projection p H.diagram))
  obtain ⟨M, _, hW, _, hFib⟩ := RelativeNerve.exists_markedProjectiveDiagramModel P
  let : ModelCategory (P ⥤ MarkedSSet.{u}) := M
  let N_sh := MarkedSSet.shrinkMarked N
  have hN_sh : EndpointChain.IsNaturallyMarkedQuasicategory N_sh :=
    EndpointChain.isNaturallyMarkedQuasicategory_shrink N hN
  let C_const := (Functor.const P).obj N_sh
  let m_diag : D_sh ⟶ C_const := c_sh.ι ≫ (Functor.const P).map (MarkedSSet.shrinkMarkedMap t)
  let : IsFibrant C_const := (hFib C_const).2 ⟨fun _ ↦ hN_sh.1, fun _ ↦ hN_sh.2⟩
  let R_fac := factorizationData (trivialCofibrations _) (fibrations _) m_diag
  let : Fibration R_fac.p := (fibration_iff _).2 R_fac.hp
  have hR_fib : IsFibrant R_fac.Z := isFibrant_of_fibration R_fac.p
  have hRp (p : P) : EndpointChain.IsNaturallyMarkedQuasicategory (R_fac.Z.obj p) :=
    ⟨((hFib R_fac.Z).1 hR_fib).1 p, ((hFib R_fac.Z).1 hR_fib).2 p⟩
  have hw (p : P) : MarkedSSet.absoluteCartesianEquivalences (R_fac.i.app p) := by
    have h : weakEquivalences _ R_fac.i :=
      (weakEquivalence_iff _).1 ((mem_trivialCofibrations_iff _).1 R_fac.hi).2
    rw [hW] at h
    exact h p
  let Q := colimit R_fac.Z
  let a : MarkedSSet.shrinkMarked (EndpointChain.globalMarkedConeCoend (ULift.{u + 1, u} P) F) ⟶ Q :=
    hc_sh.desc ⟨Q, R_fac.i ≫ (colimit.cocone R_fac.Z).ι⟩
  let b : Q ⟶ N_sh := colimit.desc R_fac.Z ⟨N_sh, R_fac.p⟩
  have hQ : EndpointChain.IsNaturallyMarkedQuasicategory Q :=
    quasicategory_and_marked_iff_of_filtered_isColimit (colimit.isColimit R_fac.Z)
      (fun p ↦ (hRp p).1) (fun p ↦ (hRp p).2)
  have ha_fac (p : P) : c_sh.ι.app p ≫ a = R_fac.i.app p ≫ colimit.ι R_fac.Z p := hc_sh.fac _ p
  have hab : a ≫ b = MarkedSSet.shrinkMarkedMap t := by
    apply hc_sh.hom_ext
    intro p
    change c_sh.ι.app p ≫ (a ≫ b) = c_sh.ι.app p ≫ MarkedSSet.shrinkMarkedMap t
    rw [← Category.assoc, ha_fac, Category.assoc, colimit.ι_desc]
    exact congrArg (fun k : D_sh ⟶ C_const ↦ k.app p) R_fac.fac
  -- Stage equivalences `u_eq p : S p ⟶ R_fac.Z.obj p`
  let u_eq (p : P) : S p ⟶ R_fac.Z.obj p := s p ≫ R_fac.i.app p
  have hu_cat (p : P) : SSet.categoricalEquivalences (u_eq p).hom :=
    EndpointChain.categoricalEquivalence_of_absolute_of_naturallyMarked
      (EndpointChain.isNaturallyMarkedQuasicategory_shrink _ (hS (j.obj p)))
      (hRp p) (u_eq p) (MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ (hs p) (hw p))
  -- Identify `S p` with the original stage `catInfinityUnderlying (stage p)` via isomorphism.
  let φ := EndpointChain.labelFromTopFlagCone (ULift.{u + 1, u} P) c
  let hStageIso (p : P) : (S p).obj ≅
      catInfinityUnderlying ((simplicialLeftConeDiagram.app (nerve (ULift.{u + 1, u} P)).op ≫ c).app
        (op ⦋0⦌) (EndpointChain.oppositePosetPoint (ULift.up p))) := by
    have h1 : (F.value (op ⟨j.obj p⟩)).obj =
        (ambientMarkedValue (φ.obj (EndpointChain.flagStage (j.obj p)))).obj :=
      congrArg MarkedSSet.obj (EndpointChain.originalConeStageValue c (j.obj p))
    have h2 : catInfinityUnderlying ((simplicialLeftConeDiagram.app
        (nerve (ULift.{u + 1, u} P)).op ≫ c).app (op ⦋0⦌)
        (EndpointChain.oppositePosetPoint (ULift.up p))) =
        EndpointChain.ambientUnderlyingObj (φ.obj (EndpointChain.flagStage (j.obj p))) := by
      have hrt := EndpointChain.topFlagLabel_roundtrip (ULift.{u + 1, u} P) c
      rw [← hrt]
      exact congrArg EndpointChain.ambientUnderlyingObj
        (EndpointChain.ambientFlagCone_stage φ (j.obj p))
    let eLift : (SSet.uliftFunctor.{u + 1, u}).obj (S p).obj ≅
        (SSet.uliftFunctor.{u + 1, u}).obj
          (EndpointChain.ambientUnderlyingObj (φ.obj (EndpointChain.flagStage (j.obj p)))) :=
      (MarkedSSet.forget.mapIso (MarkedSSet.shrinkMarkedIso (F.value (op ⟨j.obj p⟩)))) ≪≫
        eqToIso h1
    exact (fullyFaithfulSSetULift.{u, u + 1}.preimageIso eLift) ≪≫ eqToIso h2.symm
  -- Every `R_fac.Z.obj p` admits `κ`-small colimits.
  have hRZ_admit (p : P) :
      AdmitsColimitsIndexedBy (kappaSmallShapes κ) (R_fac.Z.obj p).obj := by
    let : (S p).obj.Quasicategory :=
      (EndpointChain.isNaturallyMarkedQuasicategory_shrink _ (hS (j.obj p))).1
    let : (R_fac.Z.obj p).obj.Quasicategory := (hRp p).1
    have hSp : HasKappaSmallColimits (S p).obj κ :=
      hasKappaSmallColimits_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso (hStageIso p).inv) (hStageAdmit p)
    exact hasKappaSmallColimits_iff_admits.1
      (hasKappaSmallColimits_of_categoricalEquivalences (hu_cat p) hSp)
  -- Every transition map `(R_fac.Z.map f).hom` preserves `κ`-small colimits!
  have hRZ_pres : ∀ ⦃p q : P⦄ (f : p ⟶ q),
      PreservesColimitsIndexedBy (kappaSmallShapes κ) ((R_fac.Z.map f).hom) := by
    intro p q f
    have hpq : p ≤ q := leOfHom f
    have hpq' : ULift.up p ≤ ULift.up q := hpq
    let : (S p).obj.Quasicategory :=
      (EndpointChain.isNaturallyMarkedQuasicategory_shrink _ (hS (j.obj p))).1
    let : (S q).obj.Quasicategory :=
      (EndpointChain.isNaturallyMarkedQuasicategory_shrink _ (hS (j.obj q))).1
    let : (R_fac.Z.obj p).obj.Quasicategory := (hRp p).1
    let : (R_fac.Z.obj q).obj.Quasicategory := (hRp q).1
    -- Show `u_eq p ≫ R_fac.Z.map f` is homotopic to `(s p ≫ D_sh.map f ≫ r_proj q) ≫ u_eq q`.
    have hCylHom : AreHomotopic
        ((r_proj q ≫ s q) ≫ R_fac.i.app q).hom (R_fac.i.app q).hom := by
      let H_big := EndpointChain.boundedMarkedConeCoendCylinder (j.obj q)
        (EndpointChain.boundedRestriction (j.obj q) F)
      let M_q := EndpointChain.boundedMarkedConeCoend (j.obj q)
        (EndpointChain.boundedRestriction (j.obj q) F)
      let H_sh : MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ D_sh.obj q ⟶ D_sh.obj q :=
        MarkedSSet.fullyFaithfulMarkedUniverseLift.{u}.preimage
          ((EndpointChain.liftMarkedCylinderIso M_q).hom ≫ H_big ≫
            (MarkedSSet.shrinkMarkedIso M_q).inv)
      have hH_end (i : Fin 2) :
          MarkedSSet.markedUniverseLift.{u}.map (EndpointChain.markedCylinderEnd M_q.shrinkMarked i ≫ H_sh) ≫
            (MarkedSSet.shrinkMarkedIso M_q).hom =
            (MarkedSSet.shrinkMarkedIso M_q).hom ≫ EndpointChain.markedCylinderEnd M_q i ≫ H_big := by
        rw [Functor.map_comp, MarkedSSet.fullyFaithfulMarkedUniverseLift.map_preimage]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        have hend : MarkedSSet.markedUniverseLift.{u}.map (EndpointChain.markedCylinderEnd M_q.shrinkMarked i) ≫
            (EndpointChain.liftMarkedCylinderIso M_q).hom =
            (MarkedSSet.shrinkMarkedIso M_q).hom ≫ EndpointChain.markedCylinderEnd M_q i :=
          EndpointChain.liftMarkedCylinderIso_end M_q i
        rw [← Category.assoc, hend, Category.assoc]
      have hH0 : EndpointChain.markedCylinderEnd (D_sh.obj q) 0 ≫ H_sh = 𝟙 (D_sh.obj q) := by
        apply MarkedSSet.fullyFaithfulMarkedUniverseLift.{u}.map_injective
        apply (cancel_mono (MarkedSSet.shrinkMarkedIso M_q).hom).1
        have hc0 : EndpointChain.markedCylinderEnd M_q 0 ≫ H_big = 𝟙 M_q :=
          MarkedSSet.hom_ext (EndpointChain.boundedConeCoendCylinder_zero _ _)
        change MarkedSSet.markedUniverseLift.{u}.map
            (EndpointChain.markedCylinderEnd M_q.shrinkMarked 0 ≫ H_sh) ≫
            (MarkedSSet.shrinkMarkedIso M_q).hom =
          MarkedSSet.markedUniverseLift.{u}.map (𝟙 M_q.shrinkMarked) ≫
            (MarkedSSet.shrinkMarkedIso M_q).hom
        rw [hH_end 0, hc0, Category.comp_id, MarkedSSet.markedUniverseLift.{u}.map_id, Category.id_comp]
      have hH1 : EndpointChain.markedCylinderEnd (D_sh.obj q) 1 ≫ H_sh = r_proj q ≫ s q := by
        apply MarkedSSet.fullyFaithfulMarkedUniverseLift.{u}.map_injective
        apply (cancel_mono (MarkedSSet.shrinkMarkedIso M_q).hom).1
        have hc1 : EndpointChain.markedCylinderEnd M_q 1 ≫ H_big =
            EndpointChain.boundedMarkedConeCoendProjection (j.obj q)
              (EndpointChain.boundedRestriction (j.obj q) F) ≫
            EndpointChain.boundedMarkedConeCoendSection (j.obj q)
              (EndpointChain.boundedRestriction (j.obj q) F) :=
          MarkedSSet.hom_ext (EndpointChain.boundedConeCoendCylinder_one _ _)
        change MarkedSSet.markedUniverseLift.{u}.map
            (EndpointChain.markedCylinderEnd M_q.shrinkMarked 1 ≫ H_sh) ≫
            (MarkedSSet.shrinkMarkedIso M_q).hom = _
        rw [hH_end 1, hc1, Functor.map_comp, Category.assoc, EndpointChain.shrinkMarkedIso_naturality,
          ← Category.assoc (MarkedSSet.markedUniverseLift.{u}.map (r_proj q)),
          EndpointChain.shrinkMarkedIso_naturality, Category.assoc]
        rfl
      have hIso := functionSpaceIsoClass_eq_of_markedCylinder (hRp q) (H_sh ≫ R_fac.i.app q)
      rw [← Category.assoc, hH0, Category.id_comp, ← Category.assoc, hH1] at hIso
      exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hIso).symm
    have hSqHom : AreHomotopic
        ((s p ≫ D_sh.map f ≫ r_proj q).hom ≫ (u_eq q).hom)
        ((u_eq p).hom ≫ (R_fac.Z.map f).hom) := by
      have h1 : (s p ≫ D_sh.map f ≫ r_proj q).hom ≫ (u_eq q).hom =
          (s p ≫ D_sh.map f).hom ≫ ((r_proj q ≫ s q) ≫ R_fac.i.app q).hom := by
        simp only [u_eq, MarkedSSet.comp_hom, Category.assoc]
      have h2 : (s p ≫ D_sh.map f).hom ≫ (R_fac.i.app q).hom =
          (u_eq p).hom ≫ (R_fac.Z.map f).hom := by
        have hnat := congrArg MarkedSSet.Hom.hom (R_fac.i.naturality f)
        simp only [u_eq, MarkedSSet.comp_hom, Category.assoc] at hnat ⊢
        rw [hnat]
      rw [h1, ← h2]
      exact hCylHom.comp_left (s p ≫ D_sh.map f).hom
    -- Show `(s p ≫ D_sh.map f ≫ r_proj q).hom` preserves `κ`-small colimits via `hEdgePres hpq`.
    have hEdge_sh : PreservesKappaSmallColimits (s p ≫ D_sh.map f ≫ r_proj q).hom κ := by
      let e_op : (Δ[1] : SSet.{u + 1}) ⟶ (nerve (ULift.{u + 1, u} P)).op :=
        (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map
          (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE hpq')))
      let e_amb := e_op ≫ simplicialLeftConeDiagram.app (nerve (ULift.{u + 1, u} P)).op ≫ c
      let s_amb := SSet.yonedaEquiv e_amb
      let E_amb : ambientOppositeCatInfinity.{u}.Edge
          (ambientOppositeCatInfinity.{u}.δ 1 s_amb) (ambientOppositeCatInfinity.{u}.δ 0 s_amb) :=
        Edge.mk s_amb rfl rfl
      obtain ⟨hSrc, hTgt, hAct⟩ := stageEdge_readback_eq_act c hpq'
      have hs_eq (k : P) : catInfinityUnderlying ((simplicialLeftConeDiagram.app
          (nerve (ULift.{u + 1, u} P)).op ≫ c).app (op ⦋0⦌)
          (EndpointChain.oppositePosetPoint (ULift.up k))) =
          EndpointChain.ambientUnderlyingObj (φ.obj (EndpointChain.flagStage (j.obj k))) := by
        have hrt := EndpointChain.topFlagLabel_roundtrip (ULift.{u + 1, u} P) c
        rw [← hrt]
        exact congrArg EndpointChain.ambientUnderlyingObj
          (EndpointChain.ambientFlagCone_stage φ (j.obj k))
      have hCmp : (s p ≫ D_sh.map f ≫ r_proj q).hom =
          (hStageIso p).hom ≫ eqToHom ((hs_eq p).trans hSrc.symm) ≫
            catInfinityUnderlyingMap E_amb ≫
            eqToHom (hTgt.trans (hs_eq q).symm) ≫ (hStageIso q).inv := by
        apply fullyFaithfulSSetULift.{u, u + 1}.map_injective
        have hnat1 := congrArg MarkedSSet.Hom.hom
          (EndpointChain.shrinkMarkedIso_naturality
            (EndpointChain.boundedMarkedConeCoendSection (j.obj p)
              (EndpointChain.boundedRestriction (j.obj p) F)))
        have hnat2 := congrArg MarkedSSet.Hom.hom
          (EndpointChain.shrinkMarkedIso_naturality
            (EndpointChain.boundedCoendOrderMap (p := j.obj p) (q := j.obj q) hpq' F))
        have hnat3 := congrArg MarkedSSet.Hom.hom
          (EndpointChain.shrinkMarkedIso_naturality
            (EndpointChain.boundedMarkedConeCoendProjection (j.obj q)
              (EndpointChain.boundedRestriction (j.obj q) F)))
        have hLeft : (SSet.uliftFunctor.{u + 1, u}).map (s p ≫ D_sh.map f ≫ r_proj q).hom ≫
            (MarkedSSet.shrinkMarkedIso (F.value (op ⟨j.obj q⟩))).hom.hom =
            (MarkedSSet.shrinkMarkedIso (F.value (op ⟨j.obj p⟩))).hom.hom ≫
              (EndpointChain.boundedMarkedConeCoendSection (j.obj p)
                (EndpointChain.boundedRestriction (j.obj p) F) ≫
              EndpointChain.boundedCoendOrderMap hpq' F ≫
              EndpointChain.boundedMarkedConeCoendProjection (j.obj q)
                (EndpointChain.boundedRestriction (j.obj q) F)).hom := by
          have hD_map : D_sh.map f = MarkedSSet.shrinkMarkedMap
              (EndpointChain.boundedCoendOrderMap (p := j.obj p) (q := j.obj q) hpq' F) := rfl
          change (SSet.uliftFunctor.{u + 1, u}).map (s p).hom ≫
              (MarkedSSet.shrinkMarkedIso (EndpointChain.boundedMarkedConeCoend (j.obj p)
                (EndpointChain.boundedRestriction (j.obj p) F))).hom.hom =
            (MarkedSSet.shrinkMarkedIso (F.value (op ⟨j.obj p⟩))).hom.hom ≫
              (EndpointChain.boundedMarkedConeCoendSection (j.obj p)
                (EndpointChain.boundedRestriction (j.obj p) F)).hom at hnat1
          change (SSet.uliftFunctor.{u + 1, u}).map (D_sh.map f).hom ≫
              (MarkedSSet.shrinkMarkedIso (EndpointChain.boundedMarkedConeCoend (j.obj q)
                (EndpointChain.boundedRestriction (j.obj q) F))).hom.hom =
            (MarkedSSet.shrinkMarkedIso (EndpointChain.boundedMarkedConeCoend (j.obj p)
                (EndpointChain.boundedRestriction (j.obj p) F))).hom.hom ≫
              (EndpointChain.boundedCoendOrderMap hpq' F).hom at hnat2
          change (SSet.uliftFunctor.{u + 1, u}).map (r_proj q).hom ≫
              (MarkedSSet.shrinkMarkedIso (F.value (op ⟨j.obj q⟩))).hom.hom =
            (MarkedSSet.shrinkMarkedIso (EndpointChain.boundedMarkedConeCoend (j.obj q)
                (EndpointChain.boundedRestriction (j.obj q) F))).hom.hom ≫
              (EndpointChain.boundedMarkedConeCoendProjection (j.obj q)
                (EndpointChain.boundedRestriction (j.obj q) F)).hom at hnat3
          simp only [MarkedSSet.comp_hom, Functor.map_comp, Category.assoc]
          rw [hnat3, ← Category.assoc ((SSet.uliftFunctor.{u + 1, u}).map (D_sh.map f).hom), hnat2,
            ← Category.assoc ((SSet.uliftFunctor.{u + 1, u}).map (s p).hom),
            ← Category.assoc ((SSet.uliftFunctor.{u + 1, u}).map (s p).hom), hnat1]
          simp only [Category.assoc]
        have : Mono (MarkedSSet.shrinkMarkedIso (F.value (op ⟨j.obj q⟩))).hom.hom :=
          inferInstanceAs (Mono (MarkedSSet.forget.mapIso
            (MarkedSSet.shrinkMarkedIso (F.value (op ⟨j.obj q⟩)))).hom)
        apply (cancel_mono (MarkedSSet.shrinkMarkedIso (F.value (op ⟨j.obj q⟩))).hom.hom).1
        have hBM := boundedMarkedSection_orderMap_projection F (p := j.obj p) (q := j.obj q) hpq'
        have hEq_bm : (EndpointChain.boundedMarkedConeCoendSection (j.obj p)
              (EndpointChain.boundedRestriction (j.obj p) F) ≫
            EndpointChain.boundedCoendOrderMap hpq' F ≫
            EndpointChain.boundedMarkedConeCoendProjection (j.obj q)
              (EndpointChain.boundedRestriction (j.obj q) F)).hom =
            eqToHom (congrArg MarkedSSet.obj (EndpointChain.originalConeStageValue c (j.obj p))) ≫
              (SSet.uliftFunctor.{u + 1, u}).map
                (eqToHom hSrc.symm ≫ catInfinityUnderlyingMap E_amb ≫ eqToHom hTgt) ≫
              eqToHom (congrArg MarkedSSet.obj (EndpointChain.originalConeStageValue c (j.obj q))).symm :=
          hBM.trans hAct.symm
        rw [hLeft, hEq_bm]
        have hIso_hom (k : P) :
            (SSet.uliftFunctor.{u + 1, u}).map ((hStageIso k).hom ≫ eqToHom (hs_eq k)) =
              (MarkedSSet.shrinkMarkedIso (F.value (op ⟨j.obj k⟩))).hom.hom ≫
                eqToHom (congrArg MarkedSSet.obj (EndpointChain.originalConeStageValue c (j.obj k))) := by
          dsimp only [hStageIso]
          simp only [Iso.trans_hom, Category.assoc,
            Functor.FullyFaithful.preimageIso_hom, fullyFaithfulSSetULift.map_preimage,
            eqToIso.hom, eqToHom_trans, eqToHom_refl, Category.comp_id]
          rfl
        have hIso_inv (k : P) :
            (SSet.uliftFunctor.{u + 1, u}).map (eqToHom (hs_eq k).symm ≫ (hStageIso k).inv) ≫
              (MarkedSSet.shrinkMarkedIso (F.value (op ⟨j.obj k⟩))).hom.hom =
              eqToHom (congrArg MarkedSSet.obj (EndpointChain.originalConeStageValue c (j.obj k))).symm := by
          apply (cancel_epi ((SSet.uliftFunctor.{u + 1, u}).map ((hStageIso k).hom ≫ eqToHom (hs_eq k)))).1
          rw [← Category.assoc, ← Functor.map_comp]
          have hid : ((hStageIso k).hom ≫ eqToHom (hs_eq k)) ≫
              (eqToHom (hs_eq k).symm ≫ (hStageIso k).inv) = 𝟙 _ := by
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
              Category.id_comp, Iso.hom_inv_id]
          rw [hid, SSet.uliftFunctor.{u + 1, u}.map_id, Category.id_comp, hIso_hom k, Category.assoc,
            eqToHom_trans, eqToHom_refl, Category.comp_id]
        have hSplit : (hStageIso p).hom ≫ eqToHom ((hs_eq p).trans hSrc.symm) ≫
            catInfinityUnderlyingMap E_amb ≫ eqToHom (hTgt.trans (hs_eq q).symm) ≫ (hStageIso q).inv =
            ((hStageIso p).hom ≫ eqToHom (hs_eq p)) ≫
            (eqToHom hSrc.symm ≫ catInfinityUnderlyingMap E_amb ≫ eqToHom hTgt) ≫
            (eqToHom (hs_eq q).symm ≫ (hStageIso q).inv) := by
          simp only [Category.assoc, eqToHom_trans_assoc]
        symm
        calc (SSet.uliftFunctor.{u + 1, u}).map ((hStageIso p).hom ≫
                eqToHom ((hs_eq p).trans hSrc.symm) ≫
                catInfinityUnderlyingMap E_amb ≫
                eqToHom (hTgt.trans (hs_eq q).symm) ≫ (hStageIso q).inv) ≫
              (MarkedSSet.shrinkMarkedIso (F.value (op ⟨j.obj q⟩))).hom.hom
            = (SSet.uliftFunctor.{u + 1, u}).map ((hStageIso p).hom ≫ eqToHom (hs_eq p)) ≫
                (SSet.uliftFunctor.{u + 1, u}).map
                  (eqToHom hSrc.symm ≫ catInfinityUnderlyingMap E_amb ≫ eqToHom hTgt) ≫
                ((SSet.uliftFunctor.{u + 1, u}).map (eqToHom (hs_eq q).symm ≫ (hStageIso q).inv) ≫
                  (MarkedSSet.shrinkMarkedIso (F.value (op ⟨j.obj q⟩))).hom.hom) := by
                rw [hSplit]
                simp only [Functor.map_comp, Category.assoc]
          _ = (SSet.uliftFunctor.{u + 1, u}).map ((hStageIso p).hom ≫ eqToHom (hs_eq p)) ≫
                (SSet.uliftFunctor.{u + 1, u}).map
                  (eqToHom hSrc.symm ≫ catInfinityUnderlyingMap E_amb ≫ eqToHom hTgt) ≫
                eqToHom (congrArg MarkedSSet.obj
                  (EndpointChain.originalConeStageValue c (j.obj q))).symm := by
                rw [hIso_inv q]
          _ = ((MarkedSSet.shrinkMarkedIso (F.value (op ⟨j.obj p⟩))).hom.hom ≫
                eqToHom (congrArg MarkedSSet.obj
                  (EndpointChain.originalConeStageValue c (j.obj p)))) ≫
                (SSet.uliftFunctor.{u + 1, u}).map
                  (eqToHom hSrc.symm ≫ catInfinityUnderlyingMap E_amb ≫ eqToHom hTgt) ≫
                eqToHom (congrArg MarkedSSet.obj
                  (EndpointChain.originalConeStageValue c (j.obj q))).symm := by
                rw [hIso_hom p]
          _ = _ := by
                simp only [Category.assoc]
      rw [hCmp]
      refine preservesKappaSmallColimits_comp
        (preservesKappaSmallColimits_of_categoricalEquivalences
          (SSet.categoricalEquivalences.of_isIso _) κ)
        (preservesKappaSmallColimits_comp
          (preservesKappaSmallColimits_of_categoricalEquivalences
            (SSet.categoricalEquivalences.of_isIso _) κ)
          (preservesKappaSmallColimits_comp (hEdgePres hpq)
            (preservesKappaSmallColimits_comp
              (preservesKappaSmallColimits_of_categoricalEquivalences
                (SSet.categoricalEquivalences.of_isIso _) κ)
              (preservesKappaSmallColimits_of_categoricalEquivalences
                (SSet.categoricalEquivalences.of_isIso _) κ))))
    have hLeftPres : PreservesKappaSmallColimits
        ((s p ≫ D_sh.map f ≫ r_proj q).hom ≫ (u_eq q).hom) κ :=
      preservesKappaSmallColimits_comp hEdge_sh
        (preservesKappaSmallColimits_of_categoricalEquivalences (hu_cat q) κ)
    have hRightPres : PreservesKappaSmallColimits ((u_eq p).hom ≫ (R_fac.Z.map f).hom) κ :=
      (preservesKappaSmallColimits_iff_of_areHomotopic hSqHom).1 hLeftPres
    exact preservesKappaSmallColimits_iff_preserves.1
      ((preservesKappaSmallColimits_comp_iff_left (hu_cat p) κ).1 hRightPres)
  -- Apply `KappaRightExactFilteredColimits` to `R_fac.Z ⋙ MarkedSSet.forget`!
  have hcQ_sset : IsColimit (MarkedSSet.forget.mapCocone (colimit.cocone R_fac.Z)) :=
    isColimitOfPreserves MarkedSSet.forget (colimit.isColimit R_fac.Z)
  have hQ_leg_pres (p : P) :
      PreservesKappaSmallColimits (u_eq p ≫ colimit.ι R_fac.Z p).hom κ := by
    let : (S p).obj.Quasicategory :=
      (EndpointChain.isNaturallyMarkedQuasicategory_shrink _ (hS (j.obj p))).1
    let : (R_fac.Z.obj p).obj.Quasicategory := (hRp p).1
    have hcol := preservesKappaSmallColimits_cocone_app (F := R_fac.Z ⋙ MarkedSSet.forget)
      hRZ_pres hcQ_sset p
    exact preservesKappaSmallColimits_comp
      (preservesKappaSmallColimits_of_categoricalEquivalences (hu_cat p) κ)
      (preservesKappaSmallColimits_iff_preserves.2 hcol)
  -- Build the actual trial cone `d` and its comparison `cmp : c ⟶ d` in `ambientOppositeCatInfinity`.
  let R_coend := EndpointChain.globalMarkedConeCoend (ULift.{u + 1, u} P) F
  let aH : R_coend ⟶ MarkedSSet.markedUniverseLift.{u}.obj Q :=
    (MarkedSSet.shrinkMarkedIso R_coend).inv ≫ MarkedSSet.markedUniverseLift.{u}.map a
  let bH : MarkedSSet.markedUniverseLift.{u}.obj Q ⟶ N :=
    MarkedSSet.markedUniverseLift.{u}.map b ≫ (MarkedSSet.shrinkMarkedIso N).hom
  have habH : aH ≫ bH = t := EndpointChain.trialFactorization_lift t a b hab
  obtain ⟨d, hd, ⟨cmp⟩, hd_eq⟩ := EndpointChain.actualMarkedTrialCone c
    (EndpointChain.ambientTrialLabel Q hQ) (MarkedSSet.markedUniverseLift.{u}.obj Q)
    (EndpointChain.ambientTrialMarkingIso Q hQ) aH bH habH
  -- Since `c` is a limit cone in `ambientOppositeCatInfinity`, `cmp` has a section `r_sec : d ⟶ c`!
  let p_base := simplicialLeftConeDiagram.app (nerve (ULift.{u + 1, u} P)).op ≫ c
  let : ambientOppositeCatInfinity.{u}.Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory
      (ForgetEnrichment SSet.{u + 1} ambientOppositeQuasicategories.{u}) _ _
      ambientOppositeQuasicategories_kanComplex
  obtain ⟨r_sec, ⟨hComp⟩⟩ := exists_section_of_limitCone_edge p_base hc cmp
  let E_edge := catInfinityConeComparisonApexEdge p_base c d rfl hd cmp
  let R_edge := catInfinityConeComparisonApexEdge p_base d c hd rfl r_sec
  let E_fun := catInfinityUnderlyingMap E_edge
  let R_fun := catInfinityUnderlyingMap R_edge
  have hRE_iso : functionSpaceIsoClass (R_fun ≫ E_fun) =
      functionSpaceIsoClass (𝟙 (catInfinityUnderlying (catInfinityCoconeApex c))) := by
    let P_proj := simplicialOvercategoryProjection p_base
    let s_tri := hComp.map P_proj
    have hs_tri : Edge.CompStruct E_edge R_edge (Edge.id (catInfinityCoconeApex c)) := by
      refine Edge.CompStruct.mk s_tri.simplex s_tri.d₂ s_tri.d₀ ?_
      rw [s_tri.d₁, Edge.map_edge, Edge.id_edge]
      change P_proj.app (op ⦋1⦌)
          ((simplicialOvercategory p_base).map (SimplexCategory.σ (0 : Fin 1)).op
            (leftConeVertex p_base c rfl)) =
        ambientOppositeCatInfinity.{u}.map (SimplexCategory.σ (0 : Fin 1)).op
          (catInfinityCoconeApex c)
      rw [P_proj.naturality_apply (SimplexCategory.σ (0 : Fin 1)).op]
      exact congrArg (ambientOppositeCatInfinity.{u}.map (SimplexCategory.σ (0 : Fin 1)).op)
        (leftConeVertex_projection p_base c rfl)
    rw [← catInfinityUnderlyingMap_class_comp E_edge R_edge _ hs_tri]
    exact congrArg functionSpaceIsoClass (catInfinityUnderlyingMap_id (catInfinityCoconeApex c))
  have hRE_cat : SSet.categoricalEquivalences (R_fun ≫ E_fun) :=
    (categoricalEquivalences_iff_exists_inverse (R_fun ≫ E_fun)).2
      ⟨𝟙 _, by simpa [Category.comp_id] using hRE_iso, by simpa [Category.id_comp] using hRE_iso⟩
  -- For every `p : P`, identify the trial leg of `d` at `p` with `u_eq p ≫ colimit.ι R_fac.Z p`!
  have hd_apex : catInfinityUnderlying (catInfinityCoconeApex d) = Q.obj := by
    rw [hd_eq]
    exact congrArg EndpointChain.ambientUnderlyingObj (EndpointChain.ambientFlagCone_apex _)
  have hd_leg_pres (p : P) :
      PreservesKappaSmallColimits
        (catInfinityCoconeLeg d (EndpointChain.oppositePosetPoint (ULift.up p))) κ := by
    let z := EndpointChain.oppositePosetPoint (ULift.up p)
    have hLeg_eq : (hStageIso p).hom ≫
        eqToHom (congrArg catInfinityUnderlying (congrArg (fun k ↦ k.app (op ⦋0⦌) z) hd.symm)) ≫
        catInfinityCoconeLeg d z ≫ eqToHom hd_apex =
        (u_eq p ≫ colimit.ι R_fac.Z p).hom := by
      -- Identify via `trialEndpointFlag_evaluation` and `ambientFlagCone_leg_readback`!
      have hleg_comp : MarkedSSet.shrinkMarkedMap
          (EndpointChain.globalBoundLeg F (j.obj p)) ≫ a = u_eq p ≫ colimit.ι R_fac.Z p := by
        have hm : MarkedSSet.shrinkMarkedMap (EndpointChain.globalBoundLeg F (j.obj p)) =
            s p ≫ c_sh.ι.app p := by
          apply MarkedSSet.fullyFaithfulMarkedUniverseLift.{u}.map_injective
          apply (cancel_mono (MarkedSSet.shrinkMarkedIso R_coend).hom).1
          have hleg : EndpointChain.globalBoundLeg F (j.obj p) =
              EndpointChain.boundedMarkedConeCoendSection (j.obj p)
                (EndpointChain.boundedRestriction (j.obj p) F) ≫
              EndpointChain.boundedCoendToGlobal (j.obj p) F := rfl
          rw [EndpointChain.shrinkMarkedIso_naturality, hleg, Functor.map_comp, Category.assoc]
          change _ = MarkedSSet.markedUniverseLift.{u}.map (s p) ≫
            MarkedSSet.markedUniverseLift.{u}.map (MarkedSSet.shrinkMarkedMap
              (EndpointChain.boundedCoendToGlobal (j.obj p) F)) ≫ _
          rw [EndpointChain.shrinkMarkedIso_naturality, ← Category.assoc]
          exact congrArg (· ≫ EndpointChain.boundedCoendToGlobal (j.obj p) F)
            (EndpointChain.shrinkMarkedIso_naturality _).symm
        rw [hm, Category.assoc, ha_fac, ← Category.assoc]
      rw [← hleg_comp]
      let tip := EndpointChain.ambientTrialLabel Q hQ
      let v_tip := EndpointChain.trialFlagLabelObj φ tip
      let e_tip := EndpointChain.trialFlagLabelValue φ tip
        (MarkedSSet.markedUniverseLift.{u}.obj Q) aH (EndpointChain.ambientTrialMarkingIso Q hQ)
      let ψ := ambientLabelOfMarkedPresheaf
        (EndpointChain.replaceMarkedConeTip G (MarkedSSet.markedUniverseLift.{u}.obj Q) aH)
        v_tip e_tip
      have hread_d : catInfinityCoconeLeg (EndpointChain.ambientFlagCone ψ) z ≫
          eqToHom (congrArg EndpointChain.ambientUnderlyingObj
            (EndpointChain.ambientFlagCone_apex ψ)) =
          eqToHom (congrArg EndpointChain.ambientUnderlyingObj
            (EndpointChain.ambientFlagCone_stage ψ (j.obj p))) ≫
          ambientOppositeHomVertexMap
            ((ψ.map (EndpointChain.flagTip (P := ULift.{u + 1, u} P))
              (EndpointChain.flagStage (j.obj p))).app (op ⦋0⦌)
              ((Functor.const _).obj
                (EndpointChain.edge (a := (j.obj p : WithTop (ULift.{u + 1, u} P))) le_top))) :=
        EndpointChain.ambientFlagCone_leg_readback ψ (j.obj p)
      have hov : (SSet.uliftFunctor.{u + 1, u}).map
          (ambientOppositeHomVertexMap
            ((ψ.map (EndpointChain.flagTip (P := ULift.{u + 1, u} P))
              (EndpointChain.flagStage (j.obj p))).app (op ⦋0⦌)
              ((Functor.const _).obj
                (EndpointChain.edge (a := (j.obj p : WithTop (ULift.{u + 1, u} P))) le_top)))) =
          (e_tip (EndpointChain.flagStage (j.obj p))).inv.hom ≫
            (EndpointChain.globalBoundLeg F (j.obj p) ≫ aH).hom := by
        have h₀ := EndpointChain.trialEndpointFlag_evaluation G
          (MarkedSSet.markedUniverseLift.{u}.obj Q) aH v_tip e_tip (j.obj p)
        have h₁ : (e_tip (EndpointChain.flagTip (P := ULift.{u + 1, u} P))).hom.hom = 𝟙 _ := rfl
        exact h₀.trans ((congrArg ((e_tip (EndpointChain.flagStage (j.obj p))).inv.hom ≫
          (EndpointChain.globalBoundLeg F (j.obj p) ≫ aH).hom ≫ ·) h₁).trans
          (congrArg ((e_tip (EndpointChain.flagStage (j.obj p))).inv.hom ≫ ·) (Category.comp_id _)))
      have ht_lift : (SSet.uliftFunctor.{u + 1, u}).map
          (MarkedSSet.shrinkMarkedMap (EndpointChain.globalBoundLeg F (j.obj p)) ≫ a).hom =
          (MarkedSSet.shrinkMarkedIso (F.value (op ⟨j.obj p⟩))).hom.hom ≫
            (EndpointChain.globalBoundLeg F (j.obj p) ≫ aH).hom := by
        have h' := congrArg MarkedSSet.Hom.hom
          (EndpointChain.lift_shrunk_leg_comp a (EndpointChain.globalBoundLeg F (j.obj p)))
        exact h'
      apply fullyFaithfulSSetULift.{u, u + 1}.map_injective
      rw [ht_lift]
      -- Substitute `d = EndpointChain.ambientFlagCone ψ` in the LHS.
      have hLHS : (hStageIso p).hom ≫
          eqToHom (congrArg catInfinityUnderlying (congrArg (fun k ↦ k.app (op ⦋0⦌) z) hd.symm)) ≫
          catInfinityCoconeLeg d z ≫ eqToHom hd_apex =
          ((hStageIso p).hom ≫ eqToHom (by
            have hrt := EndpointChain.topFlagLabel_roundtrip (ULift.{u + 1, u} P) c
            rw [← hrt]
            exact congrArg EndpointChain.ambientUnderlyingObj
              (EndpointChain.ambientFlagCone_stage φ (j.obj p)))) ≫
          ambientOppositeHomVertexMap
            ((ψ.map (EndpointChain.flagTip (P := ULift.{u + 1, u} P))
              (EndpointChain.flagStage (j.obj p))).app (op ⦋0⦌)
              ((Functor.const _).obj
                (EndpointChain.edge (a := (j.obj p : WithTop (ULift.{u + 1, u} P))) le_top))) := by
        subst hd_eq
        rw [hread_d]
        simp only [Category.assoc, eqToHom_trans_assoc]
      rw [hLHS, Functor.map_comp, hov]
      have hIso_hom : (SSet.uliftFunctor.{u + 1, u}).map ((hStageIso p).hom ≫ eqToHom (by
          have hrt := EndpointChain.topFlagLabel_roundtrip (ULift.{u + 1, u} P) c
          rw [← hrt]
          exact congrArg EndpointChain.ambientUnderlyingObj
            (EndpointChain.ambientFlagCone_stage φ (j.obj p)))) =
          (MarkedSSet.shrinkMarkedIso (F.value (op ⟨j.obj p⟩))).hom.hom ≫
            (e_tip (EndpointChain.flagStage (j.obj p))).hom.hom := by
        dsimp only [hStageIso]
        simp only [Iso.trans_hom, Category.assoc,
          Functor.FullyFaithful.preimageIso_hom, fullyFaithfulSSetULift.map_preimage,
          eqToIso.hom, eqToHom_trans, eqToHom_refl, Category.comp_id]
        rfl
      rw [hIso_hom]
      have hv := congrArg MarkedSSet.Hom.hom (e_tip (EndpointChain.flagStage (j.obj p))).hom_inv_id
      change (e_tip (EndpointChain.flagStage (j.obj p))).hom.hom ≫
        (e_tip (EndpointChain.flagStage (j.obj p))).inv.hom = 𝟙 _ at hv
      simp only [Category.assoc, ← Category.assoc ((e_tip _).hom.hom), hv, Category.id_comp]
    have h1 : PreservesKappaSmallColimits
        ((hStageIso p).hom ≫
          eqToHom (congrArg catInfinityUnderlying (congrArg (fun k ↦ k.app (op ⦋0⦌) z) hd.symm)) ≫
          catInfinityCoconeLeg d z ≫ eqToHom hd_apex) κ := by
      rw [hLeg_eq]
      exact hQ_leg_pres p
    let : (S p).obj.Quasicategory :=
      (EndpointChain.isNaturallyMarkedQuasicategory_shrink _ (hS (j.obj p))).1
    let : (catInfinityUnderlying (catInfinityCoconeApex d)).Quasicategory := inferInstance
    let : Q.obj.Quasicategory := hQ.1
    rw [preservesKappaSmallColimits_comp_iff_left
      (SSet.categoricalEquivalences.of_isIso (hStageIso p).hom) κ] at h1
    rw [preservesKappaSmallColimits_comp_iff_left
      (SSet.categoricalEquivalences.of_isIso _) κ] at h1
    exact (preservesKappaSmallColimits_comp_iff_right
      (SSet.categoricalEquivalences.of_isIso _) κ).1 h1
  -- **Assertion (ii) on `P`**: every leg `ℓ_p` of `c` preserves `κ`-small colimits!
  have hLegPres (p : P) : PreservesKappaSmallColimits
      (catInfinityCoconeLeg c (EndpointChain.oppositePosetPoint (ULift.up p))) κ := by
    let z := EndpointChain.oppositePosetPoint (ULift.up p)
    have hTri : functionSpaceIsoClass
        (catInfinityCoconeLeg c z ≫ R_fun) =
        functionSpaceIsoClass (eqToHom (congrArg catInfinityUnderlying
          (congrArg (fun k ↦ k.app (op ⦋0⦌) z) hd.symm)) ≫ catInfinityCoconeLeg d z) := by
      let ec := catInfinityCoconeEdge c z
      let ed := catInfinityCoconeEdge d z
      have hdd : (simplicialLeftConeDiagram.app _ ≫ d).app (op ⦋0⦌) z = p_base.app (op ⦋0⦌) z :=
        congrArg (fun k ↦ k.app (op ⦋0⦌) z) hd
      let Ed := Edge.mk ed.edge ed.src_eq (ed.tgt_eq.trans hdd)
      have hEd := underlyingMap_transport rfl hdd ed Ed rfl
      rw [eqToHom_refl, Category.comp_id] at hEd
      have hCompTri := catInfinityUnderlyingMap_class_comp R_edge ec Ed
        (catInfinityConeComparisonLegTriangle p_base d c hd rfl r_sec z)
      rw [← hCompTri]
      congr 1
      have hEd' := congrArg (eqToHom (congrArg catInfinityUnderlying hdd.symm) ≫ ·) hEd
      simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at hEd'
      exact hEd'.symm
    have hCompPres : PreservesKappaSmallColimits (catInfinityCoconeLeg c z ≫ R_fun) κ := by
      rw [preservesKappaSmallColimits_iff_of_functionSpaceIsoClass_eq hTri]
      exact preservesKappaSmallColimits_comp
        (preservesKappaSmallColimits_of_categoricalEquivalences
          (SSet.categoricalEquivalences.of_isIso _) κ)
        (hd_leg_pres p)
    rw [preservesKappaSmallColimits_iff_isColimitDiagram] at hCompPres ⊢
    intro K hK q hq
    refine isColimitDiagram_of_comp_left_retract hRE_cat (q ≫ catInfinityCoconeLeg c z) ?_
    rw [Category.assoc]
    exact hCompPres hK q hq
  -- **`κ`-small factorization of diagrams into `catInfinityUnderlying (catInfinityCoconeApex c)`!**
  have hFactor : ∀ (A : SSet.{u}), IsKappaSmall A κ →
      CatInfinityCoconeComponents A c := by
    intro A hA
    have htrial : CatInfinityCoconeComponents A d := by
      rw [hd_eq]
      refine EndpointChain.trialActualComponents c Q hQ a A fun f ↦ ?_
      let : Q.obj.Quasicategory := hQ.1
      obtain ⟨p, g, hg⟩ := LeanFormalizations.Quasicategories.exists_factor_of_isKappaSmall
        hcQ_sset hA f
      let : (R_fac.Z.obj p).obj.Quasicategory := (hRp p).1
      let : (S p).obj.Quasicategory :=
        (EndpointChain.isNaturallyMarkedQuasicategory_shrink _ (hS (j.obj p))).1
      obtain ⟨r_inv, _, hr_inv⟩ := (categoricalEquivalences_iff_exists_inverse (u_eq p).hom).1
        (hu_cat p)
      refine ⟨j.obj p, g ≫ r_inv, ?_⟩
      have hleg_comp : MarkedSSet.shrinkMarkedMap
          (EndpointChain.globalBoundLeg F (j.obj p)) ≫ a = u_eq p ≫ colimit.ι R_fac.Z p := by
        have hm : MarkedSSet.shrinkMarkedMap (EndpointChain.globalBoundLeg F (j.obj p)) =
            s p ≫ c_sh.ι.app p := by
          apply MarkedSSet.fullyFaithfulMarkedUniverseLift.{u}.map_injective
          apply (cancel_mono (MarkedSSet.shrinkMarkedIso R_coend).hom).1
          have hleg : EndpointChain.globalBoundLeg F (j.obj p) =
              EndpointChain.boundedMarkedConeCoendSection (j.obj p)
                (EndpointChain.boundedRestriction (j.obj p) F) ≫
              EndpointChain.boundedCoendToGlobal (j.obj p) F := rfl
          rw [EndpointChain.shrinkMarkedIso_naturality, hleg, Functor.map_comp, Category.assoc]
          change _ = MarkedSSet.markedUniverseLift.{u}.map (s p) ≫
            MarkedSSet.markedUniverseLift.{u}.map (MarkedSSet.shrinkMarkedMap
              (EndpointChain.boundedCoendToGlobal (j.obj p) F)) ≫ _
          rw [EndpointChain.shrinkMarkedIso_naturality, ← Category.assoc]
          exact congrArg (· ≫ EndpointChain.boundedCoendToGlobal (j.obj p) F)
            (EndpointChain.shrinkMarkedIso_naturality _).symm
        rw [hm, Category.assoc, ha_fac, ← Category.assoc]
      rw [hleg_comp, MarkedSSet.comp_hom, Category.assoc, ← Category.assoc r_inv,
        ← Category.assoc g, ← post_functionSpaceIsoClass, ← pre_functionSpaceIsoClass,
        hr_inv, pre_functionSpaceIsoClass, show g ≫ 𝟙 (R_fac.Z.obj p).obj = g from Category.comp_id g,
        post_functionSpaceIsoClass]
      exact congrArg functionSpaceIsoClass hg
    exact CatInfinityCoconeComponents.of_comparison p_base rfl hd hc cmp htrial
  -- **Assertion (i)**: the apex admits `κ`-small colimits!
  have hAdmit : HasKappaSmallColimits (catInfinityUnderlying (catInfinityCoconeApex c)) κ := by
    apply hasKappaSmallColimits_iff_admits.2
    intro A hA d₀
    obtain ⟨z, g, hg⟩ := hFactor A hA d₀
    obtain ⟨p, rfl⟩ : ∃ p : P, EndpointChain.oppositePosetPoint (ULift.up p) = z := by
      refine ⟨((SSet.opObjEquiv z).obj 0).down, ?_⟩
      apply SSet.opObjEquiv.injective
      exact ComposableArrows.ext₀ rfl
    obtain ⟨q_p, hq_base, hq_colim⟩ := (hasKappaSmallColimits_iff_admits.1 (hStageAdmit p)) hA g
    have hq_push : IsColimitDiagram (q_p ≫ catInfinityCoconeLeg c _) :=
      (preservesKappaSmallColimits_iff_isColimitDiagram _ _).1 (hLegPres p) hA q_p hq_colim
    obtain ⟨q₁, hq₁_base, hq₁_colim, -⟩ := exists_colimitDiagram_of_areHomotopic_base
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg)
      (q_p ≫ catInfinityCoconeLeg c _)
      (by rw [← Category.assoc]; exact congrArg (· ≫ _) hq_base) hq_push
    exact ⟨q₁, hq₁_base, hq₁_colim⟩
  -- **Assertion (iii)**: a functor out of the apex preserves `κ`-small colimits iff every leg composite does!
  refine ⟨hAdmit, hLegPres, fun D _ f ↦ ⟨fun hf p ↦ preservesKappaSmallColimits_comp (hLegPres p) hf,
    fun hLegs ↦ ?_⟩⟩
  rw [preservesKappaSmallColimits_iff_isColimitDiagram]
  intro A hA q hq
  let d₀ := simplicialJoinInl A (Δ[0] : SSet.{u}) ≫ q
  obtain ⟨z, g, hg⟩ := hFactor A hA d₀
  obtain ⟨p, rfl⟩ : ∃ p : P, EndpointChain.oppositePosetPoint (ULift.up p) = z := by
    refine ⟨((SSet.opObjEquiv z).obj 0).down, ?_⟩
    apply SSet.opObjEquiv.injective
    exact ComposableArrows.ext₀ rfl
  obtain ⟨q_p, hq_base, hq_colim⟩ := (hasKappaSmallColimits_iff_admits.1 (hStageAdmit p)) hA g
  have hq_push : IsColimitDiagram (q_p ≫ catInfinityCoconeLeg c _) :=
    (preservesKappaSmallColimits_iff_isColimitDiagram _ _).1 (hLegPres p) hA q_p hq_colim
  obtain ⟨q₁, hq₁_base, hq₁_colim, hHom⟩ := exists_colimitDiagram_of_areHomotopic_base
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg)
    (q_p ≫ catInfinityCoconeLeg c _)
    (by rw [← Category.assoc]; exact congrArg (· ≫ _) hq_base) hq_push
  have hq₁_f : IsColimitDiagram (q₁ ≫ f) := by
    have hq_push_f : IsColimitDiagram ((q_p ≫ catInfinityCoconeLeg c _) ≫ f) := by
      rw [Category.assoc]
      exact (preservesKappaSmallColimits_iff_isColimitDiagram _ _).1 (hLegs p) hA q_p hq_colim
    exact (isColimitDiagram_iff_of_areHomotopic (hHom.comp_right f)).1 hq_push_f
  exact (isColimitDiagram_postcomp_iff_of_same_base hq₁_base.symm hq hq₁_colim f).2 hq₁_f

/-! ### Section 5: Lifting to arbitrary small `κ`-filtered diagrams in forward `Cat_∞` -/

/-- `Cat_∞` admits small `κ`-filtered colimits (special case of HTT Corollary 4.2.4.8):
every `u`-small `κ`-filtered diagram in `catInfinity.{u}` admits a colimit diagram. -/
@[expose] def CatInfinityHasSmallKappaFilteredColimits (κ : Cardinal.{u}) : Prop :=
  ∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K],
    IsKappaFiltered K κ → ∀ p : K ⟶ catInfinity.{u},
      ∃ c : simplicialRightCone K ⟶ catInfinity.{u},
        simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c

/-- A subcategory `D ⊆ Cat_∞` is closed under small `κ`-filtered colimit diagrams if every
colimit diagram in `Cat_∞` of a `u`-small `κ`-filtered diagram in `D` lies in `D`, and every
cocone comparison from it to a cocone in `D` has its apex edge in `D`. -/
@[expose] def IsClosedUnderSmallKappaFilteredColimitDiagrams
    (κ : Cardinal.{u}) (D : (catInfinity.{u}).Subcomplex) : Prop :=
  ∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K],
    IsKappaFiltered K κ →
    ∀ c : simplicialRightCone K ⟶ catInfinity.{u},
      Subcomplex.range (simplicialRightConeDiagram.app K ≫ c) ≤ D → IsColimitDiagram c →
        Subcomplex.range c ≤ D ∧
          ∀ F : simplicialJoin K (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u},
            simplicialJoinInl K _ ≫ F = simplicialJoinInl K _ ≫ c →
            simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.stdSimplex.δ (1 : Fin 2)) ≫ F = c →
            Subcomplex.range
                (simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) ≫ F) ≤ D →
            Subcomplex.range (simplicialJoinInr K _ ≫ F) ≤ D

/-- Extract the forward cocone leg edge `p(k) ⟶ c(∞)` of `c : K^▷ ⟶ catInfinity.{u}` at a vertex
`k : K _⦋0⦌`. -/
private abbrev forwardCoconeLegEdge {K : SSet.{u + 1}}
    (c : simplicialRightCone K ⟶ catInfinity.{u}) (k : K _⦋0⦌) :
    (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (SSet.yonedaEquiv.symm k ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ c

/-- Every bridge edge of `K ⋆ Δ[0]` is a forward cocone leg edge. -/
private theorem simplicialRightCone_edge_cases {K : SSet.{u + 1}}
    (c : simplicialRightCone K ⟶ catInfinity.{u}) (e : (Δ[1] : SSet.{u + 1}) ⟶ simplicialRightCone K) :
    (∃ eK : (Δ[1] : SSet.{u + 1}) ⟶ K, e ≫ c = eK ≫ simplicialRightConeDiagram.app K ≫ c) ∨
    (e ≫ c = SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c))) ∨
    (∃ k : K _⦋0⦌, e ≫ c = forwardCoconeLegEdge c k) := by
  rcases simplicialJoin_edge_cases (L := K) (Y := (Δ[0] : SSet.{u + 1})) (SSet.yonedaEquiv e) with
    ⟨eL, h⟩ | ⟨eR, h⟩ | ⟨k, y, h⟩
  · left
    refine ⟨SSet.yonedaEquiv.symm eL, ?_⟩
    have he : e = SSet.yonedaEquiv.symm eL ≫ simplicialJoinInl K (Δ[0] : SSet.{u + 1}) :=
      SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact h.symm)
    rw [he, Category.assoc]
    rfl
  · right; left
    have hR : SSet.yonedaEquiv.symm eR = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have he : e = SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫
        simplicialJoinInr K (Δ[0] : SSet.{u + 1}) :=
      SSet.yonedaEquiv.injective (by
        rw [← hR, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact h.symm)
    rw [he, Category.assoc]
    change SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ simplicialRightConePoint.app K ≫ c = _
    rw [SSet.const_comp]
    congr 1
    rw [SSet.yonedaEquiv_comp]
    change (simplicialRightConePoint.app K ≫ c).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (simplicialRightConePoint.app K ≫ c).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    congr 1
    apply stdSimplex.obj₀Equiv.injective; rfl
  · right; right
    refine ⟨k, ?_⟩
    have hy : SSet.const y = 𝟙 (Δ[0] : SSet.{u + 1}) := stdSimplex.isTerminalObj₀.hom_ext _ _
    have hk : SSet.const k = SSet.yonedaEquiv.symm k :=
      SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply])
    have he : e = (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.yonedaEquiv.symm k ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) := by
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv e = SSet.yonedaEquiv
        ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (SSet.yonedaEquiv.symm k ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})))
      rw [← hy, ← hk]
      exact h.symm
    rw [he, Category.assoc]

private theorem catInfinity_underlyingMap_of_eq
    {e₁ e₂ : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}} (h : e₁ = e₂) :
    catInfinityUnderlyingMap (Edge.mk (SSet.yonedaEquiv e₁) rfl rfl) =
      eqToHom (by rw [h]) ≫ catInfinityUnderlyingMap (Edge.mk (SSet.yonedaEquiv e₂) rfl rfl) ≫
        eqToHom (by rw [h]) := by
  subst h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem catInfinity_edgeEquiv_transport
    {e₁ e₂ : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}} (h : e₁ = e₂) :
    catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge e₁) =
      eqToHom (congrArg (fun e ↦ (catInfinityEdgeSource e).1) h) ≫
        catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge e₂) ≫
        eqToHom (congrArg (fun e ↦ (catInfinityEdgeTarget e).1) h.symm) := by
  subst h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem stdSimplexOne_endo_cases (e : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) :
    e = 𝟙 (Δ[1] : SSet.{u + 1}) ∨
      ∃ i : (Δ[1] : SSet.{u + 1}) _⦋0⦌, e = SSet.const i := by
  obtain ⟨θ, hθ⟩ := stdSimplex.objEquiv.symm.surjective (SSet.yonedaEquiv e)
  have hθ_cases : θ = 𝟙 ⦋1⦌ ∨ ∃ j : Fin 2, θ = SimplexCategory.const ⦋1⦌ ⦋1⦌ j := by
    have hle := θ.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
    rcases Fin.eq_zero_or_eq_succ (θ.toOrderHom 0) with h0 | ⟨a, ha⟩
    · rcases Fin.eq_zero_or_eq_succ (θ.toOrderHom 1) with h1 | ⟨b, hb⟩
      · right
        refine ⟨0, ?_⟩
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext x
        fin_cases x <;> assumption
      · left
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext x
        fin_cases x
        · exact h0
        · exact hb.trans (congrArg Fin.succ (Subsingleton.elim b 0))
    · have ha' : θ.toOrderHom 0 = 1 := ha.trans (congrArg Fin.succ (Subsingleton.elim a 0))
      have h1 : θ.toOrderHom 1 = 1 := Fin.le_antisymm (Fin.le_last _) (ha' ▸ hle)
      right
      refine ⟨1, ?_⟩
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext x
      fin_cases x
      · exact ha'
      · exact h1
  rcases hθ_cases with rfl | ⟨j, rfl⟩
  · left
    apply SSet.yonedaEquiv.injective
    rw [← hθ]
    rfl
  · right
    refine ⟨stdSimplex.obj₀Equiv.symm j, SSet.yonedaEquiv.injective ?_⟩
    rw [← hθ]
    apply stdSimplex.objEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext x
    fin_cases x <;> rfl

private theorem stdSimplexOne_eq_id_of_δ (f : (Δ[1] : SSet.{w}) ⟶ Δ[1])
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2))
    (h1 : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (0 : Fin 2)) :
    f = 𝟙 (Δ[1] : SSet.{w}) := by
  obtain ⟨θ, hθ_eq⟩ := stdSimplex.objEquiv.{w}.symm.surjective (SSet.yonedaEquiv f)
  have hf_eq : f = stdSimplex.map θ := by
    apply SSet.yonedaEquiv.injective
    rw [← hθ_eq]
    apply stdSimplex.ext
    intro i
    rfl
  have hθ : θ = 𝟙 ⦋1⦌ := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    fin_cases i
    · have h0' : SimplexCategory.δ (1 : Fin 2) ≫ θ = SimplexCategory.δ (1 : Fin 2) := by
        apply stdSimplex.objEquiv.{w}.symm.injective
        apply SSet.yonedaEquiv.symm.injective
        change stdSimplex.map (SimplexCategory.δ (1 : Fin 2) ≫ θ) =
          stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
        rw [stdSimplex.map_comp, ← hf_eq]
        exact h0
      exact congrArg (fun g : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ g.toOrderHom 0) h0'
    · have h1' : SimplexCategory.δ (0 : Fin 2) ≫ θ = SimplexCategory.δ (0 : Fin 2) := by
        apply stdSimplex.objEquiv.{w}.symm.injective
        apply SSet.yonedaEquiv.symm.injective
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 2) ≫ θ) =
          stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
        rw [stdSimplex.map_comp, ← hf_eq]
        exact h1
      exact congrArg (fun g : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ g.toOrderHom 0) h1'
  rw [hf_eq, hθ]
  exact SSet.stdSimplex.map_id ⦋1⦌

private theorem opp_simplicialJoinStdIso_zero_zero_inv :
    (stdSimplex.opIso.{u + 1} ⦋1⦌).inv ≫
      SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ (stdSimplex.opIso.{u + 1} ⦋0⦌).inv) ≫
        (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u + 1}) ⦋0⦌).inv := by
  apply (cancel_mono (SSet.opFunctor.map
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).hom ≫
    (stdSimplex.opIso.{u + 1} ⦋1⦌).hom)).1
  rw [Category.assoc, Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    SSet.opFunctor.map_id, Category.id_comp, Iso.inv_hom_id]
  symm
  refine stdSimplexOne_eq_id_of_δ _ ?_ ?_
  · simp only [Category.assoc]
    have h0 : stdSimplex.δ (1 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
      rw [Iso.comp_inv_eq, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
    rw [← Category.assoc, h0, ← Category.assoc,
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
      Category.id_comp, ← Category.assoc, oppositeUnderJoinSimplexIso_inv_free,
      Category.assoc, ← Functor.map_comp_assoc,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0,
      show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ =
        SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; fin_cases k; rfl,
      ← Category.assoc, ← stdSimplex_opIso_inv_naturality, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    rfl
  · simp only [Category.assoc]
    have h1 : stdSimplex.δ (0 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
      rw [Iso.comp_inv_eq, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
    rw [← Category.assoc, h1, ← Category.assoc,
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.assoc, ← Category.assoc _ (oppositeUnderJoinSimplexIso _ _).inv]
    have hFix : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1})
          (Δ[0] : SSet.{u + 1}).op ≫
        (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u + 1}) ⦋0⦌).inv =
        SSet.opFunctor.map
          (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0]) := by
      rw [Iso.comp_inv_eq, oppositeUnderJoinSimplexIso_fixed]
    rw [hFix, ← Functor.map_comp_assoc,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0,
      show AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ =
        SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; fin_cases k; rfl,
      ← Category.assoc, ← stdSimplex_opIso_inv_naturality, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    rfl

set_option maxHeartbeats 800000 in
private theorem opp_forwardCoconeLegEdge_eq {P : Type u} [PartialOrder P]
    (cP_fwd : simplicialRightCone (nerve (ULift.{u + 1, u} P)) ⟶ catInfinity.{u}) (p : P) :
    let cO := catInfinityOppositeCocone (cP_fwd ≫ forwardCatInfinityIso.hom)
    let e_fwd := forwardCoconeLegEdge cP_fwd (ComposableArrows.mk₀ (ULift.up p))
    ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e_fwd ≫
      catInfinity.oppositeIso.{u}.hom) =
    SSet.yonedaEquiv.symm
      (catInfinityCoconeEdge cO (EndpointChain.oppositePosetPoint (ULift.up p))).edge := by
  intro cO e_fwd
  have hJoinIso : simplicialJoinStdIso.{u + 1} 0 0 =
      LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0 := rfl
  dsimp only [e_fwd, forwardCoconeLegEdge, cO, catInfinityCoconeEdge]
  change _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv _)
  rw [Equiv.symm_apply_apply, opposite_forwardCatInfinityCocone, oppositeCoconeDiagram]
  simp only [Functor.map_comp, Category.assoc]
  rw [hJoinIso]
  have hNat := oppositeUnderJoinSimplexIso_inv_diagram_naturality
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (ULift.up p)) :
      (Δ[0] : SSet.{u + 1}) ⟶ nerve (ULift.{u + 1, u} P)) ⦋0⦌
  have hOpPt : SSet.opFunctor.map (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (ULift.up p)) :
      (Δ[0] : SSet.{u + 1}) ⟶ nerve (ULift.{u + 1, u} P)) =
      (stdSimplex.opIso ⦋0⦌).hom ≫
        SSet.yonedaEquiv.symm (EndpointChain.oppositePosetPoint (ULift.up p)) := by
    rw [← Iso.inv_comp_eq]
    apply SSet.yonedaEquiv.injective
    apply SSet.opObjEquiv.injective
    exact (opObjEquiv_yonedaEquiv_opIso_inv_comp _).trans (by
      rw [Equiv.apply_symm_apply]; rfl)
  have hPre : (stdSimplex.opIso ⦋1⦌).inv ≫
      SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
      SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (ULift.up p)) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))) =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          SSet.yonedaEquiv.symm (EndpointChain.oppositePosetPoint (ULift.up p))) ≫
        (oppositeUnderJoinSimplexIso (nerve (ULift.{u + 1, u} P)) ⦋0⦌).inv := by
    rw [← Category.assoc, opp_simplicialJoinStdIso_zero_zero_inv.{u}, Category.assoc, Category.assoc,
      ← hNat, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
      ← Functor.map_comp, prod_comp, Category.id_comp, hOpPt, Iso.inv_hom_id_assoc]
  have hPre' := congrArg (· ≫ SSet.opFunctor.map cP_fwd ≫ catInfinity.oppositeIso.{u}.hom) hPre
  simp only [Category.assoc] at hPre' ⊢
  exact hPre'

set_option maxHeartbeats 2000000 in
/-- **Unconditional closure of `Cat_∞^{Rex(κ)}` under small `κ`-filtered colimit diagrams in
`Cat_∞`** (HTT Proposition 5.5.7.11, assertions (i), (ii), (iii)). -/
theorem catRexKappa_isClosedUnderSmallKappaFilteredColimitDiagrams (κ : Cardinal.{u}) :
    IsClosedUnderSmallKappaFilteredColimitDiagrams.{u} κ (catRexKappa.{u, u} κ) := by
  intro K _ hK c hp hc
  have hκ : κ.IsRegular := hK.2.1
  let : Fact κ.IsRegular := ⟨hκ⟩
  -- Step 1: Cofinal map from a `u`-small `κ`-filtered poset `P` (HTT Proposition 5.3.1.18).
  let K₀ := FunctorToTypes.shrink.{u} K
  let eShrink := simplicialShrinkLiftIso K
  have hK₀ : IsKappaFiltered K₀ κ := by
    apply (isKappaFiltered_iff_shared K₀ _).2
    apply (isKappaFiltered_ulift_iff.{u, u + 1, u} K₀ _).1
    exact (isKappaFiltered_iff_shared _ _).1 ((isKappaFiltered_iff_of_iso eShrink _).2 hK)
  obtain ⟨P, hP, fPoset, hUB, hfCof⟩ := exists_cofinal_filteredPoset hK₀
  let : PartialOrder P := hP
  let : IsCardinalFiltered P κ := isCardinalFiltered_of_poset_upperBounds hUB
  let v : (SSet.uliftFunctor.{u + 1, u}).obj (nerve P) ⟶ K :=
    (SSet.uliftFunctor.{u + 1, u}).map fPoset ≫ eShrink.hom
  have hv : IsCofinal v :=
    IsCofinal.comp ((isCofinal_cofinalLift_iff.{u, u + 1} fPoset).2 hfCof)
      (isCofinal_of_isIso eShrink.hom)
  -- Reindex `c` along `v` and pass to `ambientOppositeCatInfinity`.
  let eP := EndpointChain.posetNerveULiftIso P
  let cP_fwd : simplicialRightCone (nerve (ULift.{u + 1, u} P)) ⟶ catInfinity.{u} :=
    simplicialRightConeFunctor.map (eP.inv ≫ v) ≫ c
  have hcP_fwd : IsColimitDiagram cP_fwd := by
    have h1 : IsColimitDiagram (simplicialRightConeFunctor.map v ≫ c) :=
      (isColimitDiagram_restrict_iff hv c).1 hc
    rw [show cP_fwd = simplicialRightConeFunctor.map eP.inv ≫
        simplicialRightConeFunctor.map v ≫ c by
      dsimp only [cP_fwd]; rw [Functor.map_comp, Category.assoc]]
    exact (isColimitDiagram_iff_of_iso eP.symm _).1 h1
  let cO : simplicialLeftCone (nerve (ULift.{u + 1, u} P)).op ⟶ ambientOppositeCatInfinity.{u} :=
    catInfinityOppositeCocone (cP_fwd ≫ forwardCatInfinityIso.hom)
  have hcO : IsLimitDiagram cO := by
    let : ambientOppositeCatInfinity.{u}.Quasicategory :=
      @CategoryTheory.SimplicialNerve.quasicategory
        (ForgetEnrichment SSet.{u + 1} ambientOppositeQuasicategories.{u}) _ _
        ambientOppositeQuasicategories_kanComplex
    let : filteredColimitCatInfinity.{u}.Quasicategory := quasicategory_op
    exact (isLimitDiagram_catInfinityOppositeCocone_iff _).2
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso forwardCatInfinityIso.hom) cP_fwd).2 hcP_fwd)
  -- Verify `hStageAdmit` and `hEdgePres` on `cO` from `hp`.
  have hBaseP : Subcomplex.range (simplicialRightConeDiagram.app _ ≫ cP_fwd) ≤
      catRexKappa.{u, u} κ := by
    have h : simplicialRightConeDiagram.app _ ≫ cP_fwd =
        (eP.inv ≫ v) ≫ simplicialRightConeDiagram.app K ≫ c := by
      dsimp only [cP_fwd]
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
      rfl
    rw [h]
    exact (range_comp_le_sub _ _).trans hp
  have hStageAdmit (p : P) : HasKappaSmallColimits
      (catInfinityUnderlying ((simplicialLeftConeDiagram.app (nerve (ULift.{u + 1, u} P)).op ≫ cO).app
        (op ⦋0⦌) (EndpointChain.oppositePosetPoint (ULift.up p)))) κ := by
    rw [forwardCatInfinityCocone_stage]
    exact ((range_le_catInfinitySubcategory_iff _).1 hBaseP).1 _
  have hEdgePres : ∀ {p q : P} (hpq : p ≤ q),
      let e_op : (Δ[1] : SSet.{u + 1}) ⟶ (nerve (ULift.{u + 1, u} P)).op :=
        (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map
          (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (show ULift.up p ≤ ULift.up q from hpq))))
      let e_amb := e_op ≫ simplicialLeftConeDiagram.app (nerve (ULift.{u + 1, u} P)).op ≫ cO
      let s_amb := SSet.yonedaEquiv e_amb
      PreservesKappaSmallColimits (catInfinityUnderlyingMap
        (Edge.mk (x₀ := ambientOppositeCatInfinity.{u}.δ 1 s_amb)
          (x₁ := ambientOppositeCatInfinity.{u}.δ 0 s_amb) s_amb rfl rfl)) κ := by
    intro p q hpq e_op e_amb s_amb
    let e_fwd : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} :=
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (show ULift.up p ≤ ULift.up q from hpq))) ≫
        simplicialRightConeDiagram.app _ ≫ cP_fwd
    have he_amb_eq : e_amb =
        (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e_fwd ≫ catInfinity.oppositeIso.{u}.hom := by
      dsimp only [e_amb, e_op, cO, e_fwd]
      rw [opposite_forwardCatInfinityCocone, Category.assoc]
      have hres : simplicialLeftConeDiagram.app (nerve (ULift.{u + 1, u} P)).op ≫
          oppositeCoconeDiagram cP_fwd ≫ catInfinity.oppositeIso.{u}.hom =
          SSet.opFunctor.map (simplicialRightConeDiagram.app _ ≫ cP_fwd) ≫
            catInfinity.oppositeIso.{u}.hom :=
        oppositeCoconeDiagram_restrict_assoc cP_fwd catInfinity.oppositeIso.{u}.hom
      rw [hres]
      simp only [Functor.map_comp, Category.assoc]
      rfl
    obtain ⟨hSrc, hTgt, hFun⟩ := catInfinityEdgeFunctor_eq_underlyingMap e_fwd
    have hEdgeSat := ((range_le_catInfinitySubcategory_iff _).1 hBaseP).2
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (show ULift.up p ≤ ULift.up q from hpq))))
    have hFwdPres : PreservesKappaSmallColimits
        (catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge e_fwd)) κ :=
      (catInfinity.edgeSatisfies_iff _).1 (by
        have hEq : (catInfinityEdgeAsNerveEdge e_fwd).val = e_fwd := rfl
        rwa [hEq])
    have hEqEdge : catInfinityUnderlyingMap
        (Edge.mk (x₀ := ambientOppositeCatInfinity.{u}.δ 1 s_amb)
          (x₁ := ambientOppositeCatInfinity.{u}.δ 0 s_amb) s_amb rfl rfl) =
        eqToHom (by dsimp only [s_amb]; rw [he_amb_eq]; exact hSrc) ≫
          catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge e_fwd) ≫
          eqToHom (by dsimp only [s_amb]; rw [he_amb_eq]; exact hTgt.symm) := by
      have hT := catInfinity_underlyingMap_of_eq he_amb_eq
      rw [hT, hFun]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [hEqEdge]
    exact preservesKappaSmallColimits_comp
      (preservesKappaSmallColimits_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso _) κ)
      (preservesKappaSmallColimits_comp hFwdPres
        (preservesKappaSmallColimits_of_categoricalEquivalences
          (SSet.categoricalEquivalences.of_isIso _) κ))
  -- Apply `poset_catRexKappa_closure` to `cO`!
  obtain ⟨hApex_cO, hLeg_cO, hCrit_cO⟩ := poset_catRexKappa_closure cO hcO hStageAdmit hEdgePres
  -- Identify apex of `cO` with apex of `c`!
  have hApex_eq : catInfinityUnderlying (catInfinityCoconeApex cO) =
      (catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c))).1 := by
    rw [forwardCatInfinityCocone_apex]
    congr 2
    dsimp only [cP_fwd]
    rw [← Category.assoc, ← simplicialRightConePoint.naturality]
    rfl
  have hApex_admit : HasKappaSmallColimits
      (catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c))).1 κ :=
    hApex_eq ▸ hApex_cO
  -- Helper: opposite of a forward cocone leg edge in `cP_fwd` equals `catInfinityCoconeEdge cO`.
  have hOpp_leg (p : P) := opp_forwardCoconeLegEdge_eq cP_fwd p
  -- Step 2: Every forward cocone leg edge `forwardCoconeLegEdge c k` satisfies `PreservesKappaSmallColimits`!
  have hLeg_cP (p : P) : catInfinity.EdgeSatisfies
      (fun _ _ F ↦ PreservesKappaSmallColimits F κ)
      (forwardCoconeLegEdge c ((eP.inv ≫ v).app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up p)))) := by
    let e_fwd := forwardCoconeLegEdge cP_fwd (ComposableArrows.mk₀ (ULift.up p))
    have he_eq : forwardCoconeLegEdge c
        ((eP.inv ≫ v).app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up p))) = e_fwd := by
      dsimp only [forwardCoconeLegEdge, e_fwd, cP_fwd]
      change _ = (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (ULift.up p)) ×ₘ
            𝟙 (Δ[0] : SSet.{u + 1})) ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((eP.inv ≫ v) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ c
      rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
        ← Functor.map_comp, prod_comp, Category.id_comp, SSet.yonedaEquiv_symm_comp]
    rw [he_eq]
    obtain ⟨hSrc, hTgt, hFun⟩ := catInfinityEdgeFunctor_eq_underlyingMap e_fwd
    have hOpp_eq := hOpp_leg p
    have hPres_opp : PreservesKappaSmallColimits
        (catInfinityUnderlyingMap
          (Edge.mk (x₀ := ambientOppositeCatInfinity.{u}.δ 1 (SSet.yonedaEquiv
            ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e_fwd ≫
              catInfinity.oppositeIso.{u}.hom)))
            (x₁ := ambientOppositeCatInfinity.{u}.δ 0 (SSet.yonedaEquiv
            ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e_fwd ≫
              catInfinity.oppositeIso.{u}.hom))) _ rfl rfl)) κ := by
      have h1 := hLeg_cO p
      have hT := underlyingMap_transport
        (e := Edge.mk (x₀ := ambientOppositeCatInfinity.{u}.δ 1 (SSet.yonedaEquiv
            ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e_fwd ≫
              catInfinity.oppositeIso.{u}.hom)))
          (x₁ := ambientOppositeCatInfinity.{u}.δ 0 (SSet.yonedaEquiv
            ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e_fwd ≫
              catInfinity.oppositeIso.{u}.hom))) _ rfl rfl)
        (e' := catInfinityCoconeEdge cO (EndpointChain.oppositePosetPoint (ULift.up p)))
        (by rw [hOpp_eq, Equiv.apply_symm_apply]; exact (catInfinityCoconeEdge _ _).src_eq)
        (by rw [hOpp_eq, Equiv.apply_symm_apply]; exact (catInfinityCoconeEdge _ _).tgt_eq)
        (by dsimp only; rw [hOpp_eq, Equiv.apply_symm_apply]; rfl)
      have h' := congrArg (· ≫ eqToHom (congrArg catInfinityUnderlying
        (show ambientOppositeCatInfinity.{u}.δ 1 (SSet.yonedaEquiv
          ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e_fwd ≫
            catInfinity.oppositeIso.{u}.hom)) = catInfinityCoconeApex cO by
          rw [hOpp_eq, Equiv.apply_symm_apply]; exact (catInfinityCoconeEdge _ _).src_eq)).symm) hT
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
      rw [h']
      exact preservesKappaSmallColimits_comp
        (preservesKappaSmallColimits_of_categoricalEquivalences
          (SSet.categoricalEquivalences.of_isIso _) κ)
        (preservesKappaSmallColimits_comp h1
          (preservesKappaSmallColimits_of_categoricalEquivalences
            (SSet.categoricalEquivalences.of_isIso _) κ))
    rw [hFun] at hPres_opp
    have hPres_e : PreservesKappaSmallColimits
        (catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge e_fwd)) κ := by
      rw [preservesKappaSmallColimits_comp_iff_left
        (SSet.categoricalEquivalences.of_isIso _) κ] at hPres_opp
      exact (preservesKappaSmallColimits_comp_iff_right
        (SSet.categoricalEquivalences.of_isIso _) κ).1 hPres_opp
    exact (catInfinity.edgeSatisfies_iff (catInfinityEdgeAsNerveEdge e_fwd)).2 hPres_e
  have hLeg_all (k : K _⦋0⦌) : catInfinity.EdgeSatisfies
      (fun _ _ F ↦ PreservesKappaSmallColimits F κ) (forwardCoconeLegEdge c k) := by
    let : K.Quasicategory := hK.1
    have hWC := (isCofinal_iff_isWeaklyContractible_pullback v).1 hv k
    obtain ⟨w⟩ := hWC.nonempty
    let p_up : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve P)) _⦋0⦌ :=
      (pullback.fst v (simplicialUndercategoryProjection (SSet.const k : Δ[0] ⟶ K))).app (op ⦋0⦌) w
    let p : P := p_up.down.obj 0
    have hp_eq : (eP.inv ≫ v).app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up p)) =
        v.app (op ⦋0⦌) p_up := by
      change v.app (op ⦋0⦌) (eP.inv.app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up p))) =
        v.app (op ⦋0⦌) p_up
      congr 1
      apply ULift.ext
      exact ComposableArrows.ext₀ rfl
    let u_slice : (simplicialUndercategory (SSet.const k : Δ[0] ⟶ K)) _⦋0⦌ :=
      (pullback.snd v (simplicialUndercategoryProjection (SSet.const k : Δ[0] ⟶ K))).app (op ⦋0⦌) w
    let eK : (Δ[1] : SSet.{u + 1}) ⟶ K :=
      (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
        (simplicialUndercategoryVertexEquiv (SSet.const k : Δ[0] ⟶ K) u_slice).val
    have heK_src : stdSimplex.δ (1 : Fin 2) ≫ eK = SSet.yonedaEquiv.symm k := by
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl 0 0]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      dsimp only [eK]
      rw [← Category.assoc, h0, (simplicialUndercategoryVertexEquiv (SSet.const k) u_slice).property]
      exact SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply])
    have heK_tgt : stdSimplex.δ (0 : Fin 2) ≫ eK = SSet.yonedaEquiv.symm (v.app (op ⦋0⦌) p_up) := by
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr 0 0]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      have hpb := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := v)
          (g := simplicialUndercategoryProjection (SSet.const k : Δ[0] ⟶ K))) (op ⦋0⦌)) w
      change v.app (op ⦋0⦌) p_up =
        (simplicialUndercategoryProjection (SSet.const k : Δ[0] ⟶ K)).app (op ⦋0⦌) u_slice at hpb
      dsimp only [eK]
      rw [← Category.assoc, h1, hpb, simplicialUndercategoryVertexEquiv_apply_val]
      rw [← simplicialUndercategoryProjection_homEquiv (SSet.const k) (SSet.yonedaEquiv.symm u_slice),
        SSet.yonedaEquiv_symm_comp]
    let σ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u} :=
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 1 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (eK ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ c
    have hd2 : stdSimplex.δ (2 : Fin 3) ≫ σ = eK ≫ simplicialRightConeDiagram.app K ≫ c := by
      dsimp only [σ]
      have hδ2 : stdSimplex.δ (2 : Fin 3) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 1 0).inv =
          LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[1] : SSet.{u + 1}) Δ[0] :=
        δ2_comp_simplicialJoinStdIso_one_zero_inv.{u + 1}
      rw [← Category.assoc, hδ2, ← Category.assoc,
        LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc]
      rfl
    have hd0 : stdSimplex.δ (0 : Fin 3) ≫ σ = forwardCoconeLegEdge c (v.app (op ⦋0⦌) p_up) := by
      dsimp only [σ, forwardCoconeLegEdge]
      have hδ0 : stdSimplex.δ (0 : Fin 3) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 1 0).inv =
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) :=
        δ0_comp_simplicialJoinStdIso_one_zero_inv.{u + 1}
      rw [← Category.assoc, hδ0, Category.assoc,
        ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
        ← Functor.map_comp, prod_comp, Category.id_comp, heK_tgt]
    have hd1 : stdSimplex.δ (1 : Fin 3) ≫ σ = forwardCoconeLegEdge c k := by
      dsimp only [σ, forwardCoconeLegEdge]
      have hδ1 : stdSimplex.δ (1 : Fin 3) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 1 0).inv =
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) :=
        δ1_comp_simplicialJoinStdIso_one_zero_inv.{u + 1}
      rw [← Category.assoc, hδ1, Category.assoc,
        ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
        ← Functor.map_comp, prod_comp, Category.id_comp, heK_src]
    obtain ⟨h0, h1, h2, hClass⟩ := catInfinity_twoSimplex_preserves_iff σ
    have h01_pres : PreservesKappaSmallColimits
        (catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge (stdSimplex.δ (2 : Fin 3) ≫ σ))) κ := by
      rw [hd2]
      exact (catInfinity.edgeSatisfies_iff (catInfinityEdgeAsNerveEdge _)).1
        (((range_le_catInfinitySubcategory_iff _).1 hp).2 eK)
    have h12_pres : PreservesKappaSmallColimits
        (catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge (stdSimplex.δ (0 : Fin 3) ≫ σ))) κ := by
      rw [hd0]
      exact (catInfinity.edgeSatisfies_iff (catInfinityEdgeAsNerveEdge _)).1 (hp_eq ▸ hLeg_cP p)
    have h02_pres : PreservesKappaSmallColimits
        (catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge (stdSimplex.δ (1 : Fin 3) ≫ σ))) κ := by
      rw [preservesKappaSmallColimits_iff_of_functionSpaceIsoClass_eq hClass]
      exact preservesKappaSmallColimits_comp
        (preservesKappaSmallColimits_of_categoricalEquivalences
          (SSet.categoricalEquivalences.of_isIso _) κ)
        (preservesKappaSmallColimits_comp h01_pres
          (preservesKappaSmallColimits_comp
            (preservesKappaSmallColimits_of_categoricalEquivalences
              (SSet.categoricalEquivalences.of_isIso _) κ)
            (preservesKappaSmallColimits_comp h12_pres
              (preservesKappaSmallColimits_of_categoricalEquivalences
                (SSet.categoricalEquivalences.of_isIso _) κ))))
    rw [hd1] at h02_pres
    exact (catInfinity.edgeSatisfies_iff (catInfinityEdgeAsNerveEdge (forwardCoconeLegEdge c k))).2
      h02_pres
  -- Step 3: Conclude `Subcomplex.range c ≤ catRexKappa.{u, u} κ`!
  have hc_range : Subcomplex.range c ≤ catRexKappa.{u, u} κ := by
    rw [catRexKappa, range_le_catInfinitySubcategory_iff]
    refine ⟨fun x ↦ ?_, fun e ↦ ?_⟩
    · rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u + 1}) x with ⟨k, rfl⟩ | ⟨y, rfl⟩
      · exact ((range_le_catInfinitySubcategory_iff _).1 hp).1 k
      · have hy : y = stdSimplex.obj₀Equiv.symm 0 := by
          obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
          fin_cases i; rfl
        subst hy
        have hpt : c.app (op ⦋0⦌) ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)) =
            SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) := by
          rw [SSet.yonedaEquiv_comp]
          change c.app (op ⦋0⦌) ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌) _) =
            c.app (op ⦋0⦌) ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌) _)
          congr 2; apply stdSimplex.obj₀Equiv.injective; rfl
        rw [hpt]
        exact hApex_admit
    · rcases simplicialRightCone_edge_cases c e with ⟨eK, he⟩ | he | ⟨k, he⟩
      · rw [he]
        exact ((range_le_catInfinitySubcategory_iff _).1 hp).2 eK
      · rw [he]
        have hC := catInfinity.edgeSatisfies_const
          (R := fun _ _ F ↦ PreservesKappaSmallColimits F κ)
          (catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)))
          (preservesKappaSmallColimits_id _ κ)
        simpa only [Equiv.symm_apply_apply] using hC
      · rw [he]
        exact hLeg_all k
  -- Step 4: Conclude the apex-edge condition (iii) for any cocone comparison `F : K ⋆ Δ[1] ⟶ Cat_∞`!
  refine ⟨hc_range, fun F hFinl hF1 hF0 ↦ ?_⟩
  rw [catRexKappa, range_le_catInfinitySubcategory_iff]
  refine ⟨fun x ↦ ?_, fun e ↦ ?_⟩
  · -- Vertices of `Δ[1]` are `0` (apex of `c`) and `1` (apex of `F|_0`, which lies in `catRexKappa`)!
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases j
    · have h0 : (simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ F).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) =
          c.app (op ⦋0⦌) ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hF1 (op ⦋0⦌))
          ((simplicialJoinInr K (Δ[0] : SSet.{u + 1})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        have hnat := ConcreteCategory.congr_hom
          (NatTrans.congr_app (simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ (1 : Fin 2)))
            (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
        simp only [NatTrans.comp_app, types_comp_apply] at hnat
        have hδ : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0 := by
          apply stdSimplex.obj₀Equiv.injective; rfl
        rw [hδ] at hnat
        change F.app (op ⦋0⦌) ((simplicialJoinInr K Δ[1]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
        rw [← hnat]
        exact h1
      change HasKappaSmallColimits (catInfinity.vertexEquiv
        ((simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ F).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))).1 κ
      rw [h0]
      exact ((range_le_catInfinitySubcategory_iff _).1 hc_range).1 _
    · have h1 := ((range_le_catInfinitySubcategory_iff _).1 hF0).1
        ((simplicialJoinInr K (Δ[0] : SSet.{u + 1})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      have h0 : (simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ F).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 1) =
          (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ F).app (op ⦋0⦌)
            ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
        have hnat := ConcreteCategory.congr_hom
          (NatTrans.congr_app (simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ (0 : Fin 2)))
            (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
        simp only [NatTrans.comp_app, types_comp_apply] at hnat
        have hδ : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 1 := by
          apply stdSimplex.obj₀Equiv.injective; rfl
        rw [hδ] at hnat
        change F.app (op ⦋0⦌) ((simplicialJoinInr K Δ[1]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
          F.app (op ⦋0⦌) _
        rw [← hnat]
        rfl
      change HasKappaSmallColimits (catInfinity.vertexEquiv
        ((simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ F).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 1))).1 κ
      rw [h0]
      exact h1
  · -- Any edge `e : Δ[1] ⟶ Δ[1]` is either constant (identity functor) or `𝟙 Δ[1]` (apex edge `f`)!
    let e_apex := simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ F
    have hApexEdge : catInfinity.EdgeSatisfies (fun _ _ G ↦ PreservesKappaSmallColimits G κ)
        e_apex := by
      let f_apex := catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge e_apex)
      have hSrc_apex : catInfinityUnderlying (catInfinityCoconeApex cO) =
          (catInfinityEdgeSource e_apex).1 := by
        rw [hApex_eq]
        congr 2
        have h2 : simplicialRightConePoint.app K ≫ c = stdSimplex.δ (1 : Fin 2) ≫ e_apex := by
          dsimp only [e_apex]
          rw [← hF1, ← Category.assoc]
          change simplicialJoinInr K Δ[0] ≫
              simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ F =
            stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInr K Δ[1] ≫ F
          rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
        rw [h2]
      let f' : catInfinityUnderlying (catInfinityCoconeApex cO) ⟶
          (catInfinityEdgeTarget e_apex).1 :=
        eqToHom hSrc_apex ≫ f_apex
      let : (catInfinityEdgeTarget e_apex).1.Quasicategory := (catInfinityEdgeTarget e_apex).2
      have hf'_pres : PreservesKappaSmallColimits f' κ := by
        refine (hCrit_cO (catInfinityEdgeTarget e_apex).1 f').2 fun p ↦ ?_
        let k_p := (eP.inv ≫ v).app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up p))
        let τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u} :=
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (SSet.yonedaEquiv.symm k_p ×ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫ F
        have hτ2 : stdSimplex.δ (2 : Fin 3) ≫ τ = forwardCoconeLegEdge c k_p := by
          dsimp only [τ, forwardCoconeLegEdge]
          have hδ2 : stdSimplex.δ (2 : Fin 3) ≫
              (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv =
              (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
                LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
                  (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ stdSimplex.δ (1 : Fin 2)) :=
            δ2_comp_simplicialJoinStdIso_zero_one_inv.{u + 1}
          have hSplit :
              (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
                (SSet.yonedaEquiv.symm k_p ×ₘ 𝟙 (Δ[1] : SSet.{u + 1})) =
              (SSet.yonedaEquiv.symm k_p ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
                (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) := by
            rw [prod_comp, prod_comp, Category.id_comp, Category.comp_id,
              Category.comp_id, Category.id_comp]
          rw [← Category.assoc, hδ2, Category.assoc,
            ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
            ← Functor.map_comp, hSplit, Functor.map_comp, Category.assoc]
          exact congrArg ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (SSet.yonedaEquiv.symm k_p ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ ·) hF1
        have hτ0 : stdSimplex.δ (0 : Fin 3) ≫ τ = e_apex := by
          dsimp only [τ, e_apex]
          have hδ0 : stdSimplex.δ (0 : Fin 3) ≫
              (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv =
              LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1] :=
            δ0_comp_simplicialJoinStdIso_zero_one_inv.{u + 1}
          rw [← Category.assoc, hδ0, ← Category.assoc,
            LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
          rfl
        have hτ1 : stdSimplex.δ (1 : Fin 3) ≫ τ =
            forwardCoconeLegEdge (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ F)
              k_p := by
          dsimp only [τ, forwardCoconeLegEdge]
          have hδ1 : stdSimplex.δ (1 : Fin 3) ≫
              (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv =
              (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
                LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
                  (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ stdSimplex.δ (0 : Fin 2)) :=
            δ1_comp_simplicialJoinStdIso_zero_one_inv.{u + 1}
          have hSplit :
              (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
                (SSet.yonedaEquiv.symm k_p ×ₘ 𝟙 (Δ[1] : SSet.{u + 1})) =
              (SSet.yonedaEquiv.symm k_p ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
                (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) := by
            rw [prod_comp, prod_comp, Category.id_comp, Category.comp_id,
              Category.comp_id, Category.id_comp]
          rw [← Category.assoc, hδ1, Category.assoc,
            ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
            ← Functor.map_comp, hSplit, Functor.map_comp, Category.assoc]
          rfl
        obtain ⟨h0, h1, h2, hClass⟩ := catInfinity_twoSimplex_preserves_iff τ
        have hτ1_pres : PreservesKappaSmallColimits
            (catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge (stdSimplex.δ (1 : Fin 3) ≫ τ))) κ := by
          rw [hτ1]
          have hSat := ((range_le_catInfinitySubcategory_iff _).1 hF0).2
            ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
              LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
                (SSet.yonedaEquiv.symm k_p ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})))
          rw [Category.assoc] at hSat
          exact (catInfinity.edgeSatisfies_iff (catInfinityEdgeAsNerveEdge _)).1 hSat
        have hComp_pres : PreservesKappaSmallColimits
            (catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge (stdSimplex.δ (2 : Fin 3) ≫ τ)) ≫
              eqToHom h1 ≫
              catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge (stdSimplex.δ (0 : Fin 3) ≫ τ))) κ := by
          rw [preservesKappaSmallColimits_iff_of_functionSpaceIsoClass_eq hClass] at hτ1_pres
          rw [preservesKappaSmallColimits_comp_iff_left
            (SSet.categoricalEquivalences.of_isIso _) κ] at hτ1_pres
          have hAssoc :
              catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge (stdSimplex.δ (2 : Fin 3) ≫ τ)) ≫
                eqToHom h1 ≫
                catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge (stdSimplex.δ (0 : Fin 3) ≫ τ)) ≫
                eqToHom h2 =
              (catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge (stdSimplex.δ (2 : Fin 3) ≫ τ)) ≫
                eqToHom h1 ≫
                catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge (stdSimplex.δ (0 : Fin 3) ≫ τ))) ≫
                eqToHom h2 := by
            simp only [Category.assoc]
          rw [hAssoc] at hτ1_pres
          exact (preservesKappaSmallColimits_comp_iff_right
            (SSet.categoricalEquivalences.of_isIso _) κ).1 hτ1_pres
        -- Compare `catInfinityCoconeLeg cO p ≫ f'` with `d₂(τ) ≫ eqToHom h1 ≫ d₀(τ)`!
        let e_fwd := forwardCoconeLegEdge cP_fwd (ComposableArrows.mk₀ (ULift.up p))
        have he_eq : forwardCoconeLegEdge c k_p = e_fwd := by
          dsimp only [forwardCoconeLegEdge, e_fwd, cP_fwd, k_p]
          change _ = (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (ULift.up p)) ×ₘ
                𝟙 (Δ[0] : SSet.{u + 1})) ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              ((eP.inv ≫ v) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ c
          rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
            ← Functor.map_comp, prod_comp, Category.id_comp, SSet.yonedaEquiv_symm_comp]
        obtain ⟨hSrc_e, hTgt_e, hFun_e⟩ := catInfinityEdgeFunctor_eq_underlyingMap e_fwd
        have hOpp_eq := hOpp_leg p
        have hLeg_eq_e : ∃ (hA : catInfinityUnderlying ((simplicialLeftConeDiagram.app _ ≫ cO).app
              (op ⦋0⦌) (EndpointChain.oppositePosetPoint (ULift.up p))) =
              (catInfinityEdgeSource (stdSimplex.δ (2 : Fin 3) ≫ τ)).1)
            (hB : (catInfinityEdgeTarget (stdSimplex.δ (2 : Fin 3) ≫ τ)).1 =
              catInfinityUnderlying (catInfinityCoconeApex cO)),
            catInfinityCoconeLeg cO (EndpointChain.oppositePosetPoint (ULift.up p)) =
              eqToHom hA ≫
                catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge (stdSimplex.δ (2 : Fin 3) ≫ τ)) ≫
                eqToHom hB := by
          have hT := underlyingMap_transport
            (e := catInfinityCoconeEdge cO (EndpointChain.oppositePosetPoint (ULift.up p)))
            (e' := Edge.mk (x₀ := ambientOppositeCatInfinity.{u}.δ 1 (SSet.yonedaEquiv
                ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e_fwd ≫
                  catInfinity.oppositeIso.{u}.hom)))
              (x₁ := ambientOppositeCatInfinity.{u}.δ 0 (SSet.yonedaEquiv
                ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e_fwd ≫
                  catInfinity.oppositeIso.{u}.hom))) _ rfl rfl)
            (by rw [hOpp_eq, Equiv.apply_symm_apply]; exact (catInfinityCoconeEdge _ _).src_eq.symm)
            (by rw [hOpp_eq, Equiv.apply_symm_apply]; exact (catInfinityCoconeEdge _ _).tgt_eq.symm)
            (by dsimp only; rw [hOpp_eq, Equiv.apply_symm_apply]; rfl)
          have hSrc_t : (simplicialLeftConeDiagram.app _ ≫ cO).app (op ⦋0⦌)
              (EndpointChain.oppositePosetPoint (ULift.up p)) =
              ambientOppositeCatInfinity.{u}.δ 0 (SSet.yonedaEquiv
                ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e_fwd ≫
                  catInfinity.oppositeIso.{u}.hom)) := by
            rw [hOpp_eq, Equiv.apply_symm_apply]; exact (catInfinityCoconeEdge _ _).tgt_eq.symm
          have hTgt_t : catInfinityCoconeApex cO =
              ambientOppositeCatInfinity.{u}.δ 1 (SSet.yonedaEquiv
                ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e_fwd ≫
                  catInfinity.oppositeIso.{u}.hom)) := by
            rw [hOpp_eq, Equiv.apply_symm_apply]; exact (catInfinityCoconeEdge _ _).src_eq.symm
          have hA_e : catInfinityUnderlying ((simplicialLeftConeDiagram.app _ ≫ cO).app
                (op ⦋0⦌) (EndpointChain.oppositePosetPoint (ULift.up p))) =
              (catInfinityEdgeSource e_fwd).1 :=
            (congrArg catInfinityUnderlying hSrc_t).trans hSrc_e
          have hB_e : (catInfinityEdgeTarget e_fwd).1 =
              catInfinityUnderlying (catInfinityCoconeApex cO) :=
            hTgt_e.symm.trans (congrArg catInfinityUnderlying hTgt_t.symm)
          have hEq1 : catInfinityCoconeLeg cO (EndpointChain.oppositePosetPoint (ULift.up p)) =
              eqToHom hA_e ≫ catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge e_fwd) ≫
                eqToHom hB_e := by
            have h' := congrArg (· ≫ eqToHom (congrArg catInfinityUnderlying hTgt_t).symm) hT
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
            change catInfinityUnderlyingMap
                (catInfinityCoconeEdge cO (EndpointChain.oppositePosetPoint (ULift.up p))) = _
            rw [h', hFun_e]
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
          have hTau2 : stdSimplex.δ (2 : Fin 3) ≫ τ = e_fwd := hτ2.trans he_eq
          refine ⟨hA_e.trans (congrArg (fun e ↦ (catInfinityEdgeSource e).1) hTau2.symm),
            (congrArg (fun e ↦ (catInfinityEdgeTarget e).1) hTau2).trans hB_e, ?_⟩
          rw [hEq1, catInfinity_edgeEquiv_transport hTau2.symm]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        obtain ⟨hA, hB, hLeg_eq⟩ := hLeg_eq_e
        have hF_eq : catInfinityCoconeLeg cO (EndpointChain.oppositePosetPoint (ULift.up p)) ≫ f' =
            eqToHom hA ≫
              (catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge (stdSimplex.δ (2 : Fin 3) ≫ τ)) ≫
                eqToHom h1 ≫
                catInfinity.edgeEquiv _ _ (catInfinityEdgeAsNerveEdge (stdSimplex.δ (0 : Fin 3) ≫ τ))) ≫
              eqToHom (congrArg (fun e ↦ (catInfinityEdgeTarget e).1) hτ0) := by
          dsimp only [f', f_apex]
          rw [hLeg_eq, catInfinity_edgeEquiv_transport hτ0.symm]
          simp only [Category.assoc, eqToHom_trans_assoc]
        rw [hF_eq]
        exact preservesKappaSmallColimits_comp
          (preservesKappaSmallColimits_of_categoricalEquivalences
            (SSet.categoricalEquivalences.of_isIso _) κ)
          (preservesKappaSmallColimits_comp hComp_pres
            (preservesKappaSmallColimits_of_categoricalEquivalences
              (SSet.categoricalEquivalences.of_isIso _) κ))
      have hf_pres : PreservesKappaSmallColimits f_apex κ :=
        (preservesKappaSmallColimits_comp_iff_left
          (SSet.categoricalEquivalences.of_isIso (eqToHom hSrc_apex)) κ).1 hf'_pres
      exact (catInfinity.edgeSatisfies_iff (catInfinityEdgeAsNerveEdge e_apex)).2 hf_pres
    rcases stdSimplexOne_endo_cases e with rfl | ⟨i, rfl⟩
    · rwa [Category.id_comp]
    · rw [SSet.const_comp]
      have hC := catInfinity.edgeSatisfies_const
        (R := fun _ _ G ↦ PreservesKappaSmallColimits G κ)
        (catInfinity.vertexEquiv (e_apex.app (op ⦋0⦌) i))
        (preservesKappaSmallColimits_id _ κ)
      simpa only [Equiv.symm_apply_apply] using hC

/-! ### Section 6: Lifting, preservation, and HTT Proposition 5.5.7.11 -/

/-- **Unconditional colimit lift to `Cat_∞^{Rex(κ)}`.** Any small `κ`-filtered colimit diagram
in `Cat_∞` of a diagram in `Cat_∞^{Rex(κ)}` factors through `Cat_∞^{Rex(κ)}` and is a colimit
diagram in `Cat_∞^{Rex(κ)}`. -/
theorem isColimitDiagram_catRexKappa_of_catInfinity {κ : Cardinal.{u}}
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
    (p : K ⟶ (catRexKappa.{u, u} κ : SSet.{u + 1}))
    (c : simplicialRightCone K ⟶ catInfinity.{u})
    (hcp : simplicialRightConeDiagram.app K ≫ c = p ≫ (catRexKappa.{u, u} κ).ι)
    (hc : IsColimitDiagram c) :
    ∃ c' : simplicialRightCone K ⟶ (catRexKappa.{u, u} κ : SSet.{u + 1}),
      c' ≫ (catRexKappa.{u, u} κ).ι = c ∧
      simplicialRightConeDiagram.app K ≫ c' = p ∧
      IsColimitDiagram c' := by
  let D := catRexKappa.{u, u} κ
  have hp : Subcomplex.range (simplicialRightConeDiagram.app K ≫ c) ≤ D := by
    rw [hcp]
    exact range_comp_ι_le_sub D p
  obtain ⟨hcD, hF⟩ := catRexKappa_isClosedUnderSmallKappaFilteredColimitDiagrams κ hK c hp hc
  let c' := Subcomplex.lift c hcD
  have hlift : c' ≫ D.ι = c := Subcomplex.lift_ι c hcD
  refine ⟨c', hlift, ?_, ?_⟩
  · apply (cancel_mono D.ι).1
    rw [Category.assoc, hlift, hcp]
  · refine isColimitDiagram_of_isEdgeDeterminedSubcomplex (catRexKappa_isEdgeDetermined κ) c'
      (by rw [hlift]; exact hc) fun F hFinl h1 h0 ↦ ?_
    rw [hlift] at hFinl h1
    exact hF F hFinl h1 h0

/-- **Unconditional preservation for diagrams admitting a colimit in `Cat_∞`.** If a small
`κ`-filtered diagram in `Cat_∞^{Rex(κ)}` admits a colimit in `Cat_∞`, then the inclusion
`Cat_∞^{Rex(κ)} ⊆ Cat_∞` carries every colimit diagram of that diagram in `Cat_∞^{Rex(κ)}` to
a colimit diagram in `Cat_∞`. -/
theorem isColimitDiagram_comp_ι_catRexKappa_of_exists {κ : Cardinal.{u}}
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
    (q : simplicialRightCone K ⟶ (catRexKappa.{u, u} κ : SSet.{u + 1}))
    (hq : IsColimitDiagram q)
    (hex : ∃ c : simplicialRightCone K ⟶ catInfinity.{u},
      simplicialRightConeDiagram.app K ≫ c =
        (simplicialRightConeDiagram.app K ≫ q) ≫ (catRexKappa.{u, u} κ).ι ∧
      IsColimitDiagram c) :
    IsColimitDiagram (q ≫ (catRexKappa.{u, u} κ).ι) := by
  obtain ⟨c, hcp, hc⟩ := hex
  obtain ⟨c', hlift, hc'p, hc'⟩ :=
    isColimitDiagram_catRexKappa_of_catInfinity hK (simplicialRightConeDiagram.app K ≫ q) c hcp hc
  exact isColimitDiagram_comp_ι_of_isColimitDiagram q c' hc'p.symm hq hc' (hlift.symm ▸ hc)

/-- **HTT Proposition 5.5.7.11 (existence), from `CatInfinityHasSmallKappaFilteredColimits`.** -/
theorem exists_isColimitDiagram_catRexKappa {κ : Cardinal.{u}}
    (hColim : CatInfinityHasSmallKappaFilteredColimits.{u} κ)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
    (p : K ⟶ (catRexKappa.{u, u} κ : SSet.{u + 1})) :
    ∃ c : simplicialRightCone K ⟶ (catRexKappa.{u, u} κ : SSet.{u + 1}),
      simplicialRightConeDiagram.app K ≫ c = p ∧
      IsColimitDiagram c ∧
      IsColimitDiagram (c ≫ (catRexKappa.{u, u} κ).ι) := by
  obtain ⟨c, hcp, hc⟩ := hColim hK (p ≫ (catRexKappa.{u, u} κ).ι)
  obtain ⟨c', hlift, hc'p, hc'⟩ := isColimitDiagram_catRexKappa_of_catInfinity hK p c hcp hc
  exact ⟨c', hc'p, hc', hlift.symm ▸ hc⟩

/-- **HTT Proposition 5.5.7.11 (preservation), from `CatInfinityHasSmallKappaFilteredColimits`.** -/
theorem preservesSmallKappaFilteredColimits_catRexKappa_ι {κ : Cardinal.{u}}
    (hColim : CatInfinityHasSmallKappaFilteredColimits.{u} κ)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
    (q : simplicialRightCone K ⟶ (catRexKappa.{u, u} κ : SSet.{u + 1}))
    (hq : IsColimitDiagram q) :
    IsColimitDiagram (q ≫ (catRexKappa.{u, u} κ).ι) :=
  isColimitDiagram_comp_ι_catRexKappa_of_exists hK q hq
    (hColim hK ((simplicialRightConeDiagram.app K ≫ q) ≫ (catRexKappa.{u, u} κ).ι))

/-- **HTT Proposition 5.5.7.11, from `CatInfinityHasSmallKappaFilteredColimits`.** Let `κ` be a
regular cardinal. Assuming `Cat_∞` admits small `κ`-filtered colimits (special case of HTT
Corollary 4.2.4.8), the subcategory `Cat_∞^{Rex(κ)} ⊆ Cat_∞` admits small `κ`-filtered colimits
and the inclusion preserves small `κ`-filtered colimits. -/
theorem catRexKappa_hasSmallKappaFilteredColimits_and_preserves {κ : Cardinal.{u}}
    (hColim : CatInfinityHasSmallKappaFilteredColimits.{u} κ) :
    (∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
      ∀ p : K ⟶ (catRexKappa.{u, u} κ : SSet.{u + 1}),
        ∃ c : simplicialRightCone K ⟶ (catRexKappa.{u, u} κ : SSet.{u + 1}),
          simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c) ∧
    (∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
      ∀ q : simplicialRightCone K ⟶ (catRexKappa.{u, u} κ : SSet.{u + 1}),
        IsColimitDiagram q → IsColimitDiagram (q ≫ (catRexKappa.{u, u} κ).ι)) := by
  refine ⟨fun hK p ↦ ?_, fun hK q hq ↦ preservesSmallKappaFilteredColimits_catRexKappa_ι hColim hK q hq⟩
  obtain ⟨c, hcp, hc, -⟩ := exists_isColimitDiagram_catRexKappa hColim hK p
  exact ⟨c, hcp, hc⟩

end

end HigherToposTheory

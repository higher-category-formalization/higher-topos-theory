module

public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
public import HigherToposTheory.Chapter5.AdjointColimitPreservation
public import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionIntervalStrictification
import HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import all HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import all HigherToposTheory.Chapter5.QuasicategoryAdjunction
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianComposition
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Presentable fibrations of simplicial sets

This module formalizes
[HTT Definition 5.5.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=485)
(April 9, 2017, printed p. 467, PDF p. 485):

> A map of simplicial sets `p : X ⟶ S` is a *presentable fibration* if it is both a Cartesian
> fibration and a coCartesian fibration and if each fiber `X_s = X ×_S {s}` is a presentable
> ∞-category.

## Accessibility convention note

The fiberwise presentability predicate `IsPresentableQuasicategory.{u, v}` (mounted in
`HigherToposTheory.Chapter6.SlicePresentability`) uses the compact-generation form
`IsKappaAccessibleQuasicategory` of HTT Proposition 5.4.2.2(3) together with local `u`-smallness
and `u`-small colimits (`PresheafAmbient.AdmitsSmallColimits`). For maps in
`SSet.{u + 1}` this is the printed definition, with accessibility in the literal sense of HTT
Definition 5.4.2.1 (`Ind_κ(C⁰)` for a small `C⁰`): see `isPresentableFibration_iff_isIndAccessible`
in `HigherToposTheory.Chapter6.LiteralPresentability`.

## Main results

1. **Definition & basic constructors**:
   - `IsPresentableFibration`: HTT Definition 5.5.3.2 (`IsCartesianFibration p`,
     `IsCocartesianFibration p`, and `IsPresentableQuasicategory.{u, v}` on every strict vertex
     fiber `strictFiber p s = pullback p (SSet.const s)`).
   - `isPresentableFibration_toPoint_iff`: a quasicategory over `Δ[0]` is a presentable fibration
     iff it is a presentable ∞-category.
   - `isPresentableFibration_fst_of_presentable` and `isPresentableFibration_snd_of_presentable`:
     product projections `S ⊗ C ⟶ S` and `C ⊗ S ⟶ S` for any presentable quasicategory `C` and
     arbitrary simplicial base `S` are presentable fibrations.
2. **Pullback stability and invariance under categorical equivalence over `S`**:
   - `IsPresentableFibration.of_isPullback` and `IsPresentableFibration.pullback`: stability under
     arbitrary pullback / base change `f : S' ⟶ S`.
   - `isPresentableFibration_iff_of_iso_over` and `isPresentableFibration_iff_of_arrowIso`:
     invariance under isomorphism over `S` and arrow isomorphism.
   - `isCocartesianFibration_iff_of_categoricalEquivalences_over` and
     `isCartesianFibration_iff_of_categoricalEquivalences_over`: a categorical equivalence over `S`
     between two Cartesian (resp. coCartesian) fibrations transfers the coCartesian (resp.
     Cartesian) fibration property.
   - `isPresentableFibration_iff_of_categoricalEquivalences_over_of_cartesian`,
     `isPresentableFibration_iff_of_categoricalEquivalences_over_of_cocartesian`, and
     `isPresentableFibration_iff_of_fiberwise_categoricalEquivalences`: invariance of presentable
     fibrations under categorical equivalence (and fiberwise categorical equivalence) over `S`.
3. **Reindexing adjoint criteria (Cartesian and coCartesian duals of HTT Corollary 5.2.2.5)**:
   - `isCartesianFibration_iff_forall_associatedLeft_hasRightAdjoint` and
     `isCartesianFibration_iff_forall_exists_associatedLeft_hasRightAdjoint`: coCartesian dual of
     HTT Corollary 5.2.2.5 (`Chapter5.EdgeFunctorAdjoints`).
   - `isPresentableFibration_iff_of_cartesian_associatedRight_hasLeftAdjoint`,
     `isPresentableFibration_iff_of_cartesian_exists_quasicategoryAdjunction`,
     `isPresentableFibration_iff_of_cocartesian_associatedLeft_hasRightAdjoint`, and
     `isPresentableFibration_iff_of_cocartesian_exists_quasicategoryAdjunction`: equivalence of
     being a presentable fibration with presentable fibers plus existence of adjoints to every
     Cartesian pullback / coCartesian pushforward reindexing functor.
   - `IsPresentableFibration.exists_edge_adjointPair`,
     `IsPresentableFibration.associatedLeft_preservesColimits`, and
     `IsPresentableFibration.associatedRight_preservesLimits`: every edge of a presentable
     fibration induces an adjoint pair `e_! ⊣ e^*` whose left adjoint preserves all colimits and
     whose right adjoint preserves all limits (HTT Proposition 5.2.3.5).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory.PresentableFibrations

noncomputable section

/-! ### Section 1: Definition and basic constructors (HTT Definition 5.5.3.2) -/

/-- The strict fiber `X_s = X ×_S {s}` of a simplicial map `p : X ⟶ S` over a vertex `s`. -/
abbrev strictFiber {X S : SSet.{v}} (p : X ⟶ S) (s : S _⦋0⦌) : SSet.{v} :=
  Limits.pullback p (SSet.const (X := (Δ[0] : SSet.{v})) s)

/-- **HTT Definition 5.5.3.2** (April 9, 2017, printed p. 467, PDF p. 485).
A map of simplicial sets `p : X ⟶ S` is a *presentable fibration* (at smallness universe `u`) if it
is both a Cartesian fibration and a coCartesian fibration and every strict fiber `X_s = X ×_S {s}`
is a presentable ∞-category (`IsPresentableQuasicategory.{u, v}`).

**Accessibility convention note:** `IsPresentableQuasicategory.{u, v}` uses the compact-generation
form `IsKappaAccessibleQuasicategory` of HTT Proposition 5.4.2.2(3) together with local `u`-smallness
and `u`-small colimits (`PresheafAmbient.AdmitsSmallColimits`). For maps in `SSet.{u + 1}` this is
the printed definition, with accessibility in the literal sense of HTT Definition 5.4.2.1: see
`isPresentableFibration_iff_isIndAccessible` in
`HigherToposTheory.Chapter6.LiteralPresentability`. -/
structure IsPresentableFibration {X S : SSet.{v}} (p : X ⟶ S) : Prop where
  /-- `p` is a Cartesian fibration. -/
  isCartesian : IsCartesianFibration p
  /-- `p` is a coCartesian fibration. -/
  isCocartesian : IsCocartesianFibration p
  /-- Every strict fiber `X_s = X ×_S {s}` is a presentable ∞-category. -/
  fiberPresentable : ∀ s : S _⦋0⦌, IsPresentableQuasicategory.{u, v} (strictFiber p s)

private theorem strictFiber_quasicategory {X S : SSet.{v}} {p : X ⟶ S}
    (hp : InnerFibration p) (s : S _⦋0⦌) : (strictFiber p s).Quasicategory := by
  let : InnerFibration (Limits.pullback.snd p (SSet.const (X := (Δ[0] : SSet.{v})) s)) :=
    (innerFibration_iff _).2
      (innerFibrations.of_isPullback (IsPullback.of_hasPullback p _) ((innerFibration_iff p).1 hp))
  exact quasicategory_of_innerFibration (Limits.pullback.snd p (SSet.const s))

private theorem innerFibration_of_cocartesian {X S : SSet.{v}} {p : X ⟶ S}
    (hc : IsCocartesianFibration p) : InnerFibration p :=
  (innerFibration_iff p).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).2
      ((innerFibration_iff _).1 hc.innerFibration))

/-- Every presentable fibration is an inner fibration. -/
theorem IsPresentableFibration.innerFibration {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsPresentableFibration.{u, v} p) : InnerFibration p :=
  hp.isCartesian.innerFibration

/-- Every strict fiber of a presentable fibration is a quasicategory. -/
theorem IsPresentableFibration.fiberQuasicategory {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsPresentableFibration.{u, v} p) (s : S _⦋0⦌) :
    (strictFiber p s).Quasicategory :=
  strictFiber_quasicategory hp.innerFibration s

private theorem point_eq_const {S : SSet.{v}} (s : (Δ[0] : SSet.{v}) ⟶ S) :
    s = SSet.const (SSet.yonedaEquiv s) := by
  rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- Every pullback of a presentable fibration along a vertex map `s : Δ[0] ⟶ S` is presentable. -/
theorem IsPresentableFibration.fiberPresentable_point {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsPresentableFibration.{u, v} p) (s : (Δ[0] : SSet.{v}) ⟶ S) :
    IsPresentableQuasicategory.{u, v} (Limits.pullback p s) := by
  have hs : s = SSet.const (SSet.yonedaEquiv s) := point_eq_const s
  rw [hs]
  exact hp.fiberPresentable (SSet.yonedaEquiv s)

/-- Characterization of `IsPresentableFibration` using arbitrary point maps `s : Δ[0] ⟶ S`. -/
theorem isPresentableFibration_iff_forall_point {X S : SSet.{v}} (p : X ⟶ S) :
    IsPresentableFibration.{u, v} p ↔
      IsCartesianFibration p ∧ IsCocartesianFibration p ∧
        ∀ s : (Δ[0] : SSet.{v}) ⟶ S, IsPresentableQuasicategory.{u, v} (Limits.pullback p s) :=
  ⟨fun hp ↦ ⟨hp.isCartesian, hp.isCocartesian, hp.fiberPresentable_point⟩,
   fun ⟨hCart, hCocart, hFib⟩ ↦ ⟨hCart, hCocart, fun s ↦ hFib (SSet.const s)⟩⟩

private theorem isCocartesianFibration_of_isPullback {X' X S' S : SSet.{v}}
    {r : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {f : S' ⟶ S}
    (pb : IsPullback r p' p f) (hp : IsCocartesianFibration p) :
    IsCocartesianFibration p' :=
  (isCocartesianFibration_iff_shared p').2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback pb
      ((isCocartesianFibration_iff_shared p).1 hp))

private theorem isCocartesianFibration_of_isIso {X Y : SSet.{v}} (p : X ⟶ Y) [IsIso p] :
    IsCocartesianFibration p :=
  (isCocartesianFibration_iff_shared p).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isIso p)

private theorem isCocartesianFibration_comp {X Y Z : SSet.{v}} {p : X ⟶ Y} {q : Y ⟶ Z}
    (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q) :
    IsCocartesianFibration (p ≫ q) :=
  (isCocartesianFibration_iff_shared (p ≫ q)).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_comp p q
      ((isCocartesianFibration_iff_shared p).1 hp)
      ((isCocartesianFibration_iff_shared q).1 hq))

private theorem isCocartesianFibration_toPoint (C : SSet.{v}) [C.Quasicategory] :
    IsCocartesianFibration (stdSimplex.isTerminalObj₀.from C) :=
  (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _
      stdSimplex.isTerminalObj₀)

private def opOpIso (X : SSet.{v}) : X ≅ opFunctor.obj (opFunctor.obj X) :=
  SSet.opEquivalence.unitIso.app X

private theorem opOpIso_naturality {X Y : SSet.{v}} (f : X ⟶ Y) :
    (opOpIso X).hom ≫ opFunctor.map (opFunctor.map f) = f ≫ (opOpIso Y).hom :=
  SSet.opEquivalence.unitIso.hom.naturality f

private theorem isCartesianFibration_iff_op_isCocartesianFibration {X S : SSet.{v}} (p : X ⟶ S) :
    IsCartesianFibration p ↔ IsCocartesianFibration (opFunctor.map p) := by
  change IsCartesianFibration p ↔ IsCartesianFibration (opFunctor.map (opFunctor.map p))
  have hnat := opOpIso_naturality p
  constructor
  · intro hp
    have hcomp : IsCartesianFibration ((opOpIso X).inv ≫ p ≫ (opOpIso S).hom) :=
      isCartesianFibration_comp (isCartesianFibration_of_isIso (opOpIso X).inv)
        (isCartesianFibration_comp hp (isCartesianFibration_of_isIso (opOpIso S).hom))
    have heq : (opOpIso X).inv ≫ p ≫ (opOpIso S).hom = opFunctor.map (opFunctor.map p) := by
      rw [← hnat, Iso.inv_hom_id_assoc]
    rwa [heq] at hcomp
  · intro hop
    have hcomp : IsCartesianFibration ((opOpIso X).hom ≫ opFunctor.map (opFunctor.map p) ≫
        (opOpIso S).inv) :=
      isCartesianFibration_comp (isCartesianFibration_of_isIso (opOpIso X).hom)
        (isCartesianFibration_comp hop (isCartesianFibration_of_isIso (opOpIso S).inv))
    have heq : (opOpIso X).hom ≫ opFunctor.map (opFunctor.map p) ≫ (opOpIso S).inv = p := by
      rw [← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rwa [heq] at hcomp

/-- A quasicategory `C` viewed over the terminal simplex `Δ[0]` is a presentable fibration if and
only if `C` is a presentable ∞-category. -/
theorem isPresentableFibration_toPoint_iff (C : SSet.{v}) [C.Quasicategory] :
    IsPresentableFibration.{u, v} (stdSimplex.isTerminalObj₀.from C) ↔
      IsPresentableQuasicategory.{u, v} C := by
  let p := stdSimplex.isTerminalObj₀.from C
  have hIso (s : (Δ[0] : SSet.{v}) _⦋0⦌) : strictFiber p s ≅ C := by
    have hs : SSet.const (X := (Δ[0] : SSet.{v})) s = 𝟙 (Δ[0] : SSet.{v}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have pb : IsPullback (𝟙 C) p p (SSet.const (X := (Δ[0] : SSet.{v})) s) := by
      rw [hs]
      exact IsPullback.of_id_fst (f := p)
    exact (IsPullback.of_hasPullback p (SSet.const s)).isoIsPullback _ _ pb
  constructor
  · intro hp
    let s₀ : (Δ[0] : SSet.{v}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let : (strictFiber p s₀).Quasicategory := hp.fiberQuasicategory s₀
    exact (hp.fiberPresentable s₀).of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (hIso s₀).hom)
  · intro hC
    refine ⟨MarkedSSet.isCartesianFibration_toPoint C, isCocartesianFibration_toPoint C, fun s ↦ ?_⟩
    let : (strictFiber p s).Quasicategory :=
      strictFiber_quasicategory (MarkedSSet.isCartesianFibration_toPoint C).innerFibration s
    exact hC.of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso (hIso s).inv)

/-! ### Section 2: Pullback stability and invariance under categorical equivalence over `S` -/

private def strictFiberPullbackIso {X' X S' S : SSet.{v}}
    {r : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {f : S' ⟶ S}
    (pb : IsPullback r p' p f) (s' : S' _⦋0⦌) :
    strictFiber p' s' ≅ strictFiber p (f.app (op ⦋0⦌) s') :=
  let pbPaste : IsPullback (Limits.pullback.fst p' (SSet.const s') ≫ r)
      (Limits.pullback.snd p' (SSet.const s')) p (SSet.const s' ≫ f) :=
    (IsPullback.of_hasPullback p' (SSet.const s')).paste_horiz pb
  pbPaste.isoPullback ≪≫
    eqToIso (congrArg (fun g : (Δ[0] : SSet.{v}) ⟶ S ↦ Limits.pullback p g) (SSet.const_comp s' f))

/-- Presentable fibrations are stable under arbitrary pullback squares. -/
theorem IsPresentableFibration.of_isPullback {X' X S' S : SSet.{v}}
    {r : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {f : S' ⟶ S}
    (pb : IsPullback r p' p f) (hp : IsPresentableFibration.{u, v} p) :
    IsPresentableFibration.{u, v} p' where
  isCartesian := isCartesianFibration_of_isPullback pb hp.isCartesian
  isCocartesian := isCocartesianFibration_of_isPullback pb hp.isCocartesian
  fiberPresentable s' := by
    let : (strictFiber p' s').Quasicategory :=
      strictFiber_quasicategory (isCartesianFibration_of_isPullback pb hp.isCartesian).innerFibration s'
    let : (strictFiber p (f.app (op ⦋0⦌) s')).Quasicategory :=
      strictFiber_quasicategory hp.innerFibration (f.app (op ⦋0⦌) s')
    exact (hp.fiberPresentable (f.app (op ⦋0⦌) s')).of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (strictFiberPullbackIso pb s').inv)

/-- Presentable fibrations are stable under base change along any simplicial map `f : S' ⟶ S`. -/
theorem IsPresentableFibration.pullback {X S S' : SSet.{v}} {p : X ⟶ S}
    (hp : IsPresentableFibration.{u, v} p) (f : S' ⟶ S) :
    IsPresentableFibration.{u, v} (Limits.pullback.snd p f) :=
  hp.of_isPullback (IsPullback.of_hasPullback p f)

/-- For any simplicial set `S` and presentable quasicategory `C`, the projection `S ⊗ C ⟶ S` is a
presentable fibration. -/
theorem isPresentableFibration_fst_of_presentable (S C : SSet.{v}) [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, v} C) :
    IsPresentableFibration.{u, v} (fst S C) := by
  have pb : IsPullback (snd S C) (fst S C)
      (stdSimplex.isTerminalObj₀.from C) (stdSimplex.isTerminalObj₀.from S) :=
    (IsPullback.of_is_product' (tensorProductIsBinaryProduct S C) stdSimplex.isTerminalObj₀).flip
  exact ((isPresentableFibration_toPoint_iff C).2 hC).of_isPullback pb

/-- For any presentable quasicategory `C` and simplicial set `S`, the projection `C ⊗ S ⟶ S` is a
presentable fibration. -/
theorem isPresentableFibration_snd_of_presentable (C S : SSet.{v}) [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, v} C) :
    IsPresentableFibration.{u, v} (snd C S) := by
  have pb : IsPullback (fst C S) (snd C S)
      (stdSimplex.isTerminalObj₀.from C) (stdSimplex.isTerminalObj₀.from S) :=
    IsPullback.of_is_product' (tensorProductIsBinaryProduct C S) stdSimplex.isTerminalObj₀
  exact ((isPresentableFibration_toPoint_iff C).2 hC).of_isPullback pb

/-- Presentable fibrations are invariant under isomorphism of arrows. -/
theorem isPresentableFibration_iff_of_arrowIso {X Y S T : SSet.{v}} {p : X ⟶ S} {q : Y ⟶ T}
    (e : Arrow.mk p ≅ Arrow.mk q) :
    IsPresentableFibration.{u, v} p ↔ IsPresentableFibration.{u, v} q := by
  have pbFwd : IsPullback e.hom.left p q e.hom.right :=
    IsPullback.of_horiz_isIso ⟨e.hom.w⟩
  have pbBwd : IsPullback e.inv.left q p e.inv.right :=
    IsPullback.of_horiz_isIso ⟨e.inv.w⟩
  exact ⟨fun hp ↦ hp.of_isPullback pbBwd, fun hq ↦ hq.of_isPullback pbFwd⟩

/-- Presentable fibrations are invariant under isomorphism over a fixed base `S`. -/
theorem isPresentableFibration_iff_of_iso_over {X Y S : SSet.{v}} {p : X ⟶ S} {q : Y ⟶ S}
    (e : X ≅ Y) (w : e.hom ≫ q = p) :
    IsPresentableFibration.{u, v} p ↔ IsPresentableFibration.{u, v} q :=
  isPresentableFibration_iff_of_arrowIso (Arrow.isoMk e (Iso.refl S) (by simpa using w))

/-- CoCartesian fibrancy from an associated left cylinder, requiring only that `M.source` is a
categorical equivalence (not necessarily an isomorphism). -/
private theorem isCocartesianFibration_of_associatedLeft_of_essSurj {C D : SSet.{v}}
    (M : IntervalCorrespondence C D) [C.Quasicategory] [InnerFibration M.projection]
    {f : C ⟶ D} (hf : M.IsAssociatedLeft f) :
    IsCocartesianFibration M.projection := by
  obtain ⟨F, hF⟩ := hf
  let : (correspondenceFiber M.projection 0).Quasicategory :=
    strictFiber_quasicategory inferInstance _
  let : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  refine (isCocartesianFibration_iff_exists_isCocartesianEdge _).2 ⟨inferInstance, ?_⟩
  intro g x hx
  rcases IntervalCorrespondence.intervalEdge_eq_id_or_const g with rfl | ⟨i, rfl⟩
  · let x₀ : (Δ[0] : SSet.{v}) ⟶ correspondenceFiber M.projection 0 :=
      Limits.pullback.lift x (𝟙 _) (by simpa only [Category.id_comp, stdSimplex.δ_one_eq_const,
        Category.comp_id] using hx)
    have hEss := ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
      M.source).1 M.sourceEquivalence).1
    obtain ⟨cObj, ⟨eIso⟩⟩ := hEss.mem_essImage (SSet.HomotopyCategory.mk (SSet.yonedaEquiv x₀))
    let c : C _⦋0⦌ := SSet.HomotopyCategory.objEquiv cObj
    have hcEq : SSet.HomotopyCategory.mk c = cObj :=
      SSet.HomotopyCategory.objEquiv.symm_apply_apply cObj
    let eIso' : SSet.HomotopyCategory.mk (SSet.yonedaEquiv x₀) ≅
        SSet.HomotopyCategory.mk (M.source.app (op ⦋0⦌) c) :=
      eIso.symm ≪≫ (SSet.mapHomotopyCategory M.source).mapIso (eqToIso hcEq.symm)
    obtain ⟨edgeVert, hEdgeVert⟩ :=
      LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom eIso'.hom
    have hEdgeVertIso : IsIso (SSet.HomotopyCategory.homMk edgeVert) := by
      rw [hEdgeVert]; exact eIso'.isIso_hom
    let π₀ : correspondenceFiber M.projection 0 ⟶ M.total := Limits.pullback.fst _ _
    let uEdge : M.total.Edge ((π₀.app (op ⦋0⦌)) (SSet.yonedaEquiv x₀))
        ((π₀.app (op ⦋0⦌)) (M.source.app (op ⦋0⦌) c)) := edgeVert.map π₀
    have huIso : IsIso (SSet.HomotopyCategory.homMk uEdge) := by
      change IsIso ((SSet.mapHomotopyCategory π₀).map (SSet.HomotopyCategory.homMk edgeVert))
      infer_instance
    let u : (Δ[1] : SSet.{v}) ⟶ M.total := SSet.yonedaEquiv.symm uEdge.edge
    have huCocart : IsCocartesianEdge M.projection u :=
      (isCocartesianEdge_iff_shared _ _).2
        (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct M.projection u
          ⟨((isIso_homMk_iff_nonempty_invStruct uEdge).1 huIso).some.ofEq
            (Equiv.apply_symm_apply SSet.yonedaEquiv uEdge.edge).symm⟩)
    have huSrc : stdSimplex.δ (1 : Fin 2) ≫ u = x := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, uEdge.src_eq,
        ← SSet.yonedaEquiv_comp, Limits.pullback.lift_fst]
    have huTgt : stdSimplex.δ (0 : Fin 2) ≫ u =
        (SSet.const c : (Δ[0] : SSet.{v}) ⟶ C) ≫ M.sourceInclusion := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, uEdge.tgt_eq,
        SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      rfl
    have huOver : u ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      have huFac : u = SSet.yonedaEquiv.symm edgeVert.edge ≫ π₀ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      rw [huFac, Category.assoc, Limits.pullback.condition, SSet.comp_const, SSet.comp_const]
    let v : (Δ[1] : SSet.{v}) ⟶ M.total := IntervalCorrespondence.intervalEdge c ≫ F.hom
    have hvSrc : stdSimplex.δ (1 : Fin 2) ≫ v =
        (SSet.const c : (Δ[0] : SSet.{v}) ⟶ C) ≫ M.sourceInclusion := by
      dsimp only [v]
      rw [← Category.assoc, IntervalCorrespondence.source_intervalEdge, Category.assoc, F.atSource]
    have hvOver : v ≫ M.projection = 𝟙 (Δ[1] : SSet.{v}) := by
      dsimp only [v]; rw [Category.assoc, F.edge_over]
    let hornMap : (Λ[2, 1] : SSet.{v}) ⟶ M.total :=
      SSet.horn₂₁.isPushout.desc u v (huTgt.trans hvSrc.symm)
    have hsq : CommSq hornMap (SSet.horn.{v} 2 1).ι M.projection (stdSimplex.σ (0 : Fin 2)) := by
      refine ⟨SSet.horn₂₁.isPushout.hom_ext ?_ ?_⟩
      · rw [← Category.assoc, SSet.horn₂₁.isPushout.inl_desc, huOver,
          ← Category.assoc, SSet.horn.ι_ι,
          ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) (stdSimplex.obj₀Equiv.symm 0),
          ← stdSimplex.δ_one_eq_const]
        change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        exact congrArg stdSimplex.map (by decide)
      · rw [← Category.assoc, SSet.horn₂₁.isPushout.inr_desc, hvOver,
          ← Category.assoc, SSet.horn.ι_ι]
        change 𝟙 (Δ[1] : SSet.{v}) =
          stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2))
        rw [← CategoryTheory.Functor.map_comp]
        have hcomp : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; fin_cases k <;> decide
        rw [hcomp, CategoryTheory.Functor.map_id]
    have hLift := SSet.mem_innerFibrations M.projection _
      (SSet.horn_ι_mem_innerHornInclusions (by decide : (0 : Fin 3) < 1)
        (by decide : (1 : Fin 3) < Fin.last 2))
    obtain ⟨l⟩ := hLift.sq_hasLift hsq |>.exists_lift
    let σ : (Δ[2] : SSet.{v}) ⟶ M.total := l.l
    have hσ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = u := by
      have h := congrArg (SSet.horn.ι (1 : Fin 3) (2 : Fin 3) (by decide) ≫ ·) l.fac_left
      simpa only [← Category.assoc, SSet.horn.ι_ι, hornMap, SSet.horn₂₁.isPushout.inl_desc] using h
    have hσ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = v := by
      have h := congrArg (SSet.horn.ι (1 : Fin 3) (0 : Fin 3) (by decide) ≫ ·) l.fac_left
      simpa only [← Category.assoc, SSet.horn.ι_ι, hornMap, SSet.horn₂₁.isPushout.inr_desc] using h
    refine ⟨stdSimplex.δ (1 : Fin 3) ≫ σ, ?_, ?_, ?_⟩
    · rw [← Category.assoc]
      have hδ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
        change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        exact congrArg stdSimplex.map (by decide)
      rw [hδ, Category.assoc, hσ₂, huSrc]
    · rw [Category.assoc, l.fac_right]
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
          stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 (Δ[1] : SSet.{v})
      rw [← CategoryTheory.Functor.map_comp]
      have hcomp : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; fin_cases k <;> decide
      rw [hcomp, CategoryTheory.Functor.map_id]
    · exact (isCocartesianEdge_iff_shared _ _).2
        ((LeanFormalizations.Quasicategories.isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
          M.projection σ ((isCocartesianEdge_iff_shared _ _).1 (hσ₂.symm ▸ huCocart))).1
            ((isCocartesianEdge_iff_shared _ _).1 (hσ₀.symm ▸ hF c)))
  · let v := SSet.yonedaEquiv x
    have hv : SSet.const v = x := by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    refine ⟨SSet.const v, ?_, ?_, (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const M.projection v)⟩
    · rwa [SSet.comp_const]
    · rw [SSet.const_comp]
      have hx' : x ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm i) :=
        hx.trans (SSet.comp_const _ _)
      have h := congrArg SSet.yonedaEquiv hx'
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
      exact congrArg (fun z : (Δ[1] : SSet.{v}) _⦋0⦌ ↦ (SSet.const z : (Δ[1] : SSet.{v}) ⟶ Δ[1])) h

set_option backward.isDefEq.respectTransparency false in
/-- Given a categorical equivalence `f : X ⟶ Y` over `S` between two Cartesian fibrations `p` and
`q`, `p` is a coCartesian fibration if and only if `q` is a coCartesian fibration. -/
theorem isCocartesianFibration_iff_of_categoricalEquivalences_over
    {X Y S : SSet.{v}} {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    {f : X ⟶ Y} (w : f ≫ q = p) (hf : SSet.categoricalEquivalences f) :
    IsCocartesianFibration p ↔ IsCocartesianFibration q := by
  rw [hp.isCocartesianFibration_iff_forall_isCocartesianFibration_pullback,
    hq.isCocartesianFibration_iff_forall_isCocartesianFibration_pullback]
  refine forall_congr' fun e ↦ ?_
  let s : Limits.pullback p e ⟶ Limits.pullback q e := baseChangeMap w e
  have hsOver : s ≫ Limits.pullback.snd q e = Limits.pullback.snd p e := baseChangeMap_snd w e
  have hsCat : SSet.categoricalEquivalences s :=
    categoricalEquivalences_baseChangeMap_of_categoricalFibrations
      hp.categoricalFibrations_of_arbitrary_base hq.categoricalFibrations_of_arbitrary_base w hf e
  let M₀ := IntervalCorrespondence.ofEdge p e
  let Mq := IntervalCorrespondence.ofEdge q e
  let s₀ : strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ⟶
      strictFiber q (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
    baseChangeMap w (SSet.const (X := (Δ[0] : SSet.{v})) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
  let s₁ : strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ⟶
      strictFiber q (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) :=
    baseChangeMap w (SSet.const (X := (Δ[0] : SSet.{v})) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
  have hs₀Cat : SSet.categoricalEquivalences s₀ :=
    categoricalEquivalences_baseChangeMap_of_categoricalFibrations
      hp.categoricalFibrations_of_arbitrary_base hq.categoricalFibrations_of_arbitrary_base w hf _
  have hs₁Cat : SSet.categoricalEquivalences s₁ :=
    categoricalEquivalences_baseChangeMap_of_categoricalFibrations
      hp.categoricalFibrations_of_arbitrary_base hq.categoricalFibrations_of_arbitrary_base w hf _
  let M : IntervalCorrespondence
      (strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
      (strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
    { total := Limits.pullback q e
      projection := Limits.pullback.snd q e
      source := s₀ ≫ Mq.source
      target := s₁ ≫ Mq.target
      sourceEquivalence := SSet.categoricalEquivalences.comp_mem _ _ hs₀Cat Mq.sourceEquivalence
      targetEquivalence := SSet.categoricalEquivalences.comp_mem _ _ hs₁Cat Mq.targetEquivalence }
  have hsrc : M₀.sourceInclusion ≫ s = M.sourceInclusion := by
    apply Limits.pullback.hom_ext
    · dsimp only [IntervalCorrespondence.sourceInclusion, M₀, Mq, M, IntervalCorrespondence.ofEdge]
      rw [Category.assoc, Category.assoc, baseChangeMap_fst,
        ← Category.assoc (Limits.pullback.fst (Limits.pullback.snd p e) _),
        ← Category.assoc _ _ f, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst p e 0,
        Iso.inv_hom_id_assoc, Category.assoc, Category.assoc,
        ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst q e 0, Iso.inv_hom_id_assoc,
        baseChangeMap_fst]
    · dsimp only [IntervalCorrespondence.sourceInclusion, M₀, Mq, M, IntervalCorrespondence.ofEdge]
      rw [Category.assoc, Category.assoc, hsOver, Limits.pullback.condition,
        Category.assoc, Limits.pullback.condition, SSet.comp_const, SSet.comp_const,
        SSet.comp_const, SSet.comp_const]
  have htgt : M₀.targetInclusion ≫ s = M.targetInclusion := by
    apply Limits.pullback.hom_ext
    · dsimp only [IntervalCorrespondence.targetInclusion, M₀, Mq, M, IntervalCorrespondence.ofEdge]
      rw [Category.assoc, Category.assoc, baseChangeMap_fst,
        ← Category.assoc (Limits.pullback.fst (Limits.pullback.snd p e) _),
        ← Category.assoc _ _ f, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst p e 1,
        Iso.inv_hom_id_assoc, Category.assoc, Category.assoc,
        ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst q e 1, Iso.inv_hom_id_assoc,
        baseChangeMap_fst]
    · dsimp only [IntervalCorrespondence.targetInclusion, M₀, Mq, M, IntervalCorrespondence.ofEdge]
      rw [Category.assoc, Category.assoc, hsOver, Limits.pullback.condition,
        Category.assoc, Limits.pullback.condition, SSet.comp_const, SSet.comp_const,
        SSet.comp_const, SSet.comp_const]
  have hM₀Cart : IsCartesianFibration M₀.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hp
  have hMCart : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q e) hq
  let : InnerFibration M₀.projection := hM₀Cart.innerFibration
  let : InnerFibration M.projection := hMCart.innerFibration
  let : (strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).Quasicategory :=
    strictFiber_quasicategory hp.innerFibration _
  let : (strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).Quasicategory :=
    strictFiber_quasicategory hp.innerFibration _
  constructor
  · intro hc
    obtain ⟨F, hF⟩ := M₀.exists_isAssociatedLeft hc
    have hFM : M.IsAssociatedLeft F :=
      (isAssociatedLeft_iff_of_equivalence M₀ M s F hsOver hsrc htgt hsCat hM₀Cart hMCart).1 hF
    exact isCocartesianFibration_of_associatedLeft_of_essSurj M hFM
  · intro hc
    obtain ⟨F, hF⟩ := M.exists_isAssociatedLeft hc
    have hFM₀ : M₀.IsAssociatedLeft F :=
      (isAssociatedLeft_iff_of_equivalence M₀ M s F hsOver hsrc htgt hsCat hM₀Cart hMCart).2 hF
    exact isCocartesianFibration_of_associatedLeft_of_essSurj M₀ hFM₀

/-- Dual of `isCocartesianFibration_iff_of_categoricalEquivalences_over`: given a categorical
equivalence `f : X ⟶ Y` over `S` between two coCartesian fibrations `p` and `q`, `p` is a
Cartesian fibration if and only if `q` is a Cartesian fibration. -/
theorem isCartesianFibration_iff_of_categoricalEquivalences_over
    {X Y S : SSet.{v}} {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    {f : X ⟶ Y} (w : f ≫ q = p) (hf : SSet.categoricalEquivalences f) :
    IsCartesianFibration p ↔ IsCartesianFibration q := by
  rw [isCartesianFibration_iff_op_isCocartesianFibration p,
    isCartesianFibration_iff_op_isCocartesianFibration q]
  exact isCocartesianFibration_iff_of_categoricalEquivalences_over hp hq
    (by rw [← Functor.map_comp, w]) ((categoricalEquivalences_op_iff f).2 hf)

/-- Invariance of presentable fibrations under any categorical equivalence over `S` between
Cartesian fibrations (without assuming either map is a priori coCartesian or that `f` preserves
Cartesian edges). -/
theorem isPresentableFibration_iff_of_categoricalEquivalences_over_of_cartesian
    {X Y S : SSet.{v}} {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    {f : X ⟶ Y} (w : f ≫ q = p) (hf : SSet.categoricalEquivalences f) :
    IsPresentableFibration.{u, v} p ↔ IsPresentableFibration.{u, v} q := by
  have hCocart := isCocartesianFibration_iff_of_categoricalEquivalences_over hp hq w hf
  have hFib (s : S _⦋0⦌) :
      IsPresentableQuasicategory.{u, v} (strictFiber p s) ↔
        IsPresentableQuasicategory.{u, v} (strictFiber q s) := by
    let : (strictFiber p s).Quasicategory := strictFiber_quasicategory hp.innerFibration s
    let : (strictFiber q s).Quasicategory := strictFiber_quasicategory hq.innerFibration s
    exact isPresentableQuasicategory_iff_of_categoricalEquivalences
      (categoricalEquivalences_baseChangeMap_of_categoricalFibrations
        hp.categoricalFibrations_of_arbitrary_base hq.categoricalFibrations_of_arbitrary_base
        w hf (SSet.const (X := (Δ[0] : SSet.{v})) s))
  exact ⟨fun h ↦ ⟨hq, hCocart.1 h.isCocartesian, fun s ↦ (hFib s).1 (h.fiberPresentable s)⟩,
    fun h ↦ ⟨hp, hCocart.2 h.isCocartesian, fun s ↦ (hFib s).2 (h.fiberPresentable s)⟩⟩

/-- Dual invariance of presentable fibrations under any categorical equivalence over `S` between
coCartesian fibrations. -/
theorem isPresentableFibration_iff_of_categoricalEquivalences_over_of_cocartesian
    {X Y S : SSet.{v}} {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    {f : X ⟶ Y} (w : f ≫ q = p) (hf : SSet.categoricalEquivalences f) :
    IsPresentableFibration.{u, v} p ↔ IsPresentableFibration.{u, v} q := by
  have hCart := isCartesianFibration_iff_of_categoricalEquivalences_over hp hq w hf
  have hFib (s : S _⦋0⦌) :
      IsPresentableQuasicategory.{u, v} (strictFiber p s) ↔
        IsPresentableQuasicategory.{u, v} (strictFiber q s) := by
    have hFibCat : SSet.categoricalEquivalences
        (baseChangeMap w (SSet.const (X := (Δ[0] : SSet.{v})) s)) :=
      categoricalEquivalences_baseChangeMap_of_categoricalFibrations
        hp.categoricalFibrations_of_arbitrary_base hq.categoricalFibrations_of_arbitrary_base
        w hf (SSet.const (X := (Δ[0] : SSet.{v})) s)
    let : (strictFiber p s).Quasicategory :=
      strictFiber_quasicategory (innerFibration_of_cocartesian hp) s
    let : (strictFiber q s).Quasicategory :=
      strictFiber_quasicategory (innerFibration_of_cocartesian hq) s
    exact isPresentableQuasicategory_iff_of_categoricalEquivalences hFibCat
  exact ⟨fun h ↦ ⟨hCart.1 h.isCartesian, hq, fun s ↦ (hFib s).1 (h.fiberPresentable s)⟩,
    fun h ↦ ⟨hCart.2 h.isCartesian, hp, fun s ↦ (hFib s).2 (h.fiberPresentable s)⟩⟩

/-- Invariance of presentable fibrations under any fiberwise categorical equivalence over `S`
between maps that are both Cartesian and coCartesian fibrations. -/
theorem isPresentableFibration_iff_of_fiberwise_categoricalEquivalences
    {X Y S : SSet.{v}} {p : X ⟶ S} {q : Y ⟶ S}
    (hpCart : IsCartesianFibration p) (hpCocart : IsCocartesianFibration p)
    (hqCart : IsCartesianFibration q) (hqCocart : IsCocartesianFibration q)
    {f : X ⟶ Y} (w : f ≫ q = p)
    (hFib : ∀ s : S _⦋0⦌,
      SSet.categoricalEquivalences (baseChangeMap w (SSet.const (X := (Δ[0] : SSet.{v})) s))) :
    IsPresentableFibration.{u, v} p ↔ IsPresentableFibration.{u, v} q := by
  constructor
  · intro hp
    refine ⟨hqCart, hqCocart, fun s ↦ ?_⟩
    let : (strictFiber p s).Quasicategory := strictFiber_quasicategory hpCart.innerFibration s
    let : (strictFiber q s).Quasicategory := strictFiber_quasicategory hqCart.innerFibration s
    exact (hp.fiberPresentable s).of_categoricalEquivalences (hFib s)
  · intro hq
    refine ⟨hpCart, hpCocart, fun s ↦ ?_⟩
    let : (strictFiber p s).Quasicategory := strictFiber_quasicategory hpCart.innerFibration s
    let : (strictFiber q s).Quasicategory := strictFiber_quasicategory hqCart.innerFibration s
    exact (isPresentableQuasicategory_iff_of_categoricalEquivalences (hFib s)).2
      (hq.fiberPresentable s)

/-! ### Section 3: Reindexing adjoint criteria (Cartesian and coCartesian duals of HTT Corollary 5.2.2.5) -/

private theorem isCocartesianFibration_opposite_iff {C D : SSet.{v}}
    (M : IntervalCorrespondence C D) :
    IsCocartesianFibration M.opposite.projection ↔ IsCartesianFibration M.projection := by
  change IsCocartesianFibration (opFunctor.map M.projection ≫ (stdSimplex.opIso ⦋1⦌).hom) ↔
    IsCartesianFibration M.projection
  rw [isCartesianFibration_iff_op_isCocartesianFibration M.projection]
  constructor
  · intro h
    have h' := isCocartesianFibration_comp h
      (isCocartesianFibration_of_isIso (stdSimplex.opIso ⦋1⦌).inv)
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h'
  · intro h
    exact isCocartesianFibration_comp h
      (isCocartesianFibration_of_isIso (stdSimplex.opIso ⦋1⦌).hom)

private theorem exists_rightAdjoint_iff_op_exists_leftAdjoint {C D : SSet.{v}} (f : C ⟶ D) :
    (∃ g : D ⟶ C, IsQuasicategoryLeftAdjoint f g) ↔
      ∃ gOp : D.op ⟶ C.op, IsQuasicategoryLeftAdjoint gOp (opFunctor.map f) := by
  let ff : opFunctor.{v}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  constructor
  · rintro ⟨g, h⟩
    exact ⟨opFunctor.map g, h.op⟩
  · rintro ⟨gOp, h⟩
    let g : D ⟶ C := ff.preimage gOp
    have hg : opFunctor.map g = gOp := ff.map_preimage gOp
    refine ⟨g, ?_⟩
    have h' : IsQuasicategoryLeftAdjoint (opFunctor.map g) (opFunctor.map f) := hg.symm ▸ h
    have hop := h'.op
    rcases hop with ⟨Mop, hMopL, hMopR⟩
    let uC := opOpIso C
    let uD := opOpIso D
    let : (opFunctor.obj (opFunctor.obj C)).Quasicategory := Mop.sourceQuasicategory
    let : (opFunctor.obj (opFunctor.obj D)).Quasicategory := Mop.targetQuasicategory
    let : InnerFibration uC.hom := (isCartesianFibration_of_isIso uC.hom).innerFibration
    let : InnerFibration uD.hom := (isCartesianFibration_of_isIso uD.hom).innerFibration
    let : C.Quasicategory := quasicategory_of_innerFibration uC.hom
    let : D.Quasicategory := quasicategory_of_innerFibration uD.hom
    have hAdjC : IsQuasicategoryLeftAdjoint uC.hom uC.inv :=
      isQuasicategoryLeftAdjoint_section_trivial (trivialKanFibrations.of_isIso uC.inv)
        uC.hom uC.hom_inv_id
    have hAdjD : IsQuasicategoryLeftAdjoint uD.inv uD.hom :=
      isQuasicategoryLeftAdjoint_section_trivial (trivialKanFibrations.of_isIso uD.hom)
        uD.inv uD.inv_hom_id
    have hComp := isQuasicategoryLeftAdjoint_comp _ _ _ _
      (isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdjC ⟨Mop, hMopL, hMopR⟩) hAdjD
    have hfEq : (uC.hom ≫ opFunctor.map (opFunctor.map f)) ≫ uD.inv = f := by
      rw [opOpIso_naturality f, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hgEq : uD.hom ≫ opFunctor.map (opFunctor.map g) ≫ uC.inv = g := by
      rw [← Category.assoc, opOpIso_naturality g, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rwa [hfEq, hgEq] at hComp

/-- Dual of `IntervalCorrespondence.isCocartesianFibration_iff_exists_leftAdjoint`: in a
coCartesian interval correspondence whose specified target is the actual one fiber by an
isomorphism, a given associated left functor admits a right adjoint exactly when the
correspondence is Cartesian. -/
theorem isCartesianFibration_iff_exists_rightAdjoint {C D : SSet.{v}}
    (M : IntervalCorrespondence C D) [C.Quasicategory] [D.Quasicategory]
    [IsIso M.target] (hc : IsCocartesianFibration M.projection) {f : C ⟶ D}
    (hf : M.IsAssociatedLeft f) :
    IsCartesianFibration M.projection ↔ ∃ g : D ⟶ C, IsQuasicategoryLeftAdjoint f g := by
  let : D.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  have hSourceIso : IsIso M.opposite.source := by
    change IsIso (opFunctor.map M.target ≫ (IntervalCorrespondence.oppositeFiberIso M.projection 1).hom)
    infer_instance
  rw [← isCocartesianFibration_opposite_iff M, exists_rightAdjoint_iff_op_exists_leftAdjoint f]
  exact M.opposite.isCocartesianFibration_iff_exists_leftAdjoint
    (M.isCartesianFibration_opposite_iff.2 hc) ((M.isAssociatedRight_opposite_iff f).2 hf)

/-- Dual of `IsCartesianFibration.isCocartesianFibration_iff_forall_isCocartesianFibration_pullback`:
a coCartesian fibration `p : X ⟶ S` is Cartesian if and only if every base change of `p` along an
edge `e : Δ[1] ⟶ S` is a Cartesian fibration. -/
theorem isCartesianFibration_iff_forall_isCartesianFibration_pullback
    {X S : SSet.{v}} {p : X ⟶ S} (hc : IsCocartesianFibration p) :
    IsCartesianFibration p ↔
      ∀ e : (Δ[1] : SSet.{v}) ⟶ S, IsCartesianFibration (Limits.pullback.snd p e) := by
  rw [isCartesianFibration_iff_op_isCocartesianFibration p,
    IsCartesianFibration.isCocartesianFibration_iff_forall_isCocartesianFibration_pullback hc]
  let : opFunctor.{v}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let ff : opFunctor.{v}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  constructor
  · intro h e
    have hpb : IsPullback (opFunctor.map (Limits.pullback.fst p e))
        (opFunctor.map (Limits.pullback.snd p e) ≫ (stdSimplex.opIso ⦋1⦌).hom)
        (opFunctor.map p) ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e) :=
      ((IsPullback.of_hasPullback p e).map opFunctor).of_iso (Iso.refl _) (Iso.refl _)
        (stdSimplex.opIso ⦋1⦌) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
    have hcocart : IsCocartesianFibration
        (opFunctor.map (Limits.pullback.snd p e) ≫ (stdSimplex.opIso ⦋1⦌).hom) := by
      have heq := hpb.isoPullback_hom_snd
      have h1 := isCocartesianFibration_comp
        (isCocartesianFibration_of_isIso hpb.isoPullback.hom)
        (h ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e))
      rwa [heq] at h1
    have h2 := isCocartesianFibration_comp hcocart
      (isCocartesianFibration_of_isIso (stdSimplex.opIso ⦋1⦌).inv)
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h2
    exact (isCartesianFibration_iff_op_isCocartesianFibration _).2 h2
  · intro h eOp
    let e : (Δ[1] : SSet.{v}) ⟶ S := ff.preimage ((stdSimplex.opIso ⦋1⦌).hom ≫ eOp)
    have he : opFunctor.map e = (stdSimplex.opIso ⦋1⦌).hom ≫ eOp := ff.map_preimage _
    have hpb : IsPullback (opFunctor.map (Limits.pullback.fst p e))
        (opFunctor.map (Limits.pullback.snd p e) ≫ (stdSimplex.opIso ⦋1⦌).hom)
        (opFunctor.map p) eOp :=
      ((IsPullback.of_hasPullback p e).map opFunctor).of_iso (Iso.refl _) (Iso.refl _)
        (stdSimplex.opIso ⦋1⦌) (Iso.refl _) (by simp) (by simp) (by simp) (by simp [he])
    have hcartOp : IsCocartesianFibration (opFunctor.map (Limits.pullback.snd p e)) :=
      (isCartesianFibration_iff_op_isCocartesianFibration _).1 (h e)
    have h1 : IsCocartesianFibration
        (opFunctor.map (Limits.pullback.snd p e) ≫ (stdSimplex.opIso ⦋1⦌).hom) :=
      isCocartesianFibration_comp hcartOp
        (isCocartesianFibration_of_isIso (stdSimplex.opIso ⦋1⦌).hom)
    have h2 := isCocartesianFibration_comp
      (isCocartesianFibration_of_isIso hpb.isoPullback.inv) h1
    have heq : hpb.isoPullback.inv ≫
        (opFunctor.map (Limits.pullback.snd p e) ≫ (stdSimplex.opIso ⦋1⦌).hom) =
        Limits.pullback.snd (opFunctor.map p) eOp :=
      (Iso.inv_comp_eq _).2 hpb.isoPullback_hom_snd.symm
    rwa [heq] at h2

private theorem cocartesianEdgeAdjointConditions {X S : SSet.{v}} {p : X ⟶ S}
    (hc : IsCocartesianFibration p) (e : (Δ[1] : SSet.{v}) ⟶ S) :
    (IsCartesianFibration (Limits.pullback.snd p e) ↔
      ∀ f, (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft f →
        ∃ g, IsQuasicategoryLeftAdjoint f g) ∧
    (IsCartesianFibration (Limits.pullback.snd p e) ↔
      ∃ f, (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft f ∧
        ∃ g, IsQuasicategoryLeftAdjoint f g) := by
  let M := IntervalCorrespondence.ofEdge p e
  have hpInner : InnerFibration p := innerFibration_of_cocartesian hc
  let : (strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).Quasicategory :=
    strictFiber_quasicategory hpInner _
  let : (strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).Quasicategory :=
    strictFiber_quasicategory hpInner _
  let : IsIso M.target := inferInstanceAs (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).inv)
  have hM : IsCocartesianFibration M.projection :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hc
  obtain ⟨f, hf⟩ := M.exists_isAssociatedLeft hM
  have h (f') (hf' : M.IsAssociatedLeft f') :=
    isCartesianFibration_iff_exists_rightAdjoint M hM hf'
  refine ⟨⟨fun hCart f' hf' ↦ (h f' hf').1 hCart, fun ha ↦ (h f hf).2 (ha f hf)⟩,
    ⟨fun hCart ↦ ⟨f, hf, (h f hf).1 hCart⟩, ?_⟩⟩
  rintro ⟨f', hf', ha⟩
  exact (h f' hf').2 ha

/-- CoCartesian dual of **HTT Corollary 5.2.2.5**: a coCartesian fibration `p : X ⟶ S` is Cartesian
if and only if every associated left pushforward functor along every edge `e : Δ[1] ⟶ S` admits a
right adjoint. -/
theorem isCartesianFibration_iff_forall_associatedLeft_hasRightAdjoint
    {X S : SSet.{v}} {p : X ⟶ S} (hc : IsCocartesianFibration p) :
    IsCartesianFibration p ↔
      ∀ (e : (Δ[1] : SSet.{v}) ⟶ S) f, (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft f →
        ∃ g, IsQuasicategoryLeftAdjoint f g := by
  rw [isCartesianFibration_iff_forall_isCartesianFibration_pullback hc]
  exact forall_congr' fun e ↦ (cocartesianEdgeAdjointConditions hc e).1

/-- Existential form of the coCartesian dual of HTT Corollary 5.2.2.5: a coCartesian fibration is
Cartesian iff each edge admits an associated left functor with a right adjoint. -/
theorem isCartesianFibration_iff_forall_exists_associatedLeft_hasRightAdjoint
    {X S : SSet.{v}} {p : X ⟶ S} (hc : IsCocartesianFibration p) :
    IsCartesianFibration p ↔
      ∀ e : (Δ[1] : SSet.{v}) ⟶ S,
        ∃ f, (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft f ∧
          ∃ g, IsQuasicategoryLeftAdjoint f g := by
  rw [isCartesianFibration_iff_forall_isCartesianFibration_pullback hc]
  exact forall_congr' fun e ↦ (cocartesianEdgeAdjointConditions hc e).2

/-- A Cartesian fibration `p : X ⟶ S` is a presentable fibration if and only if every strict fiber
is presentable and every associated Cartesian pullback functor `e^*` admits a left adjoint. -/
theorem isPresentableFibration_iff_of_cartesian_associatedRight_hasLeftAdjoint
    {X S : SSet.{v}} {p : X ⟶ S} (hp : IsCartesianFibration p) :
    IsPresentableFibration.{u, v} p ↔
      (∀ s : S _⦋0⦌, IsPresentableQuasicategory.{u, v} (strictFiber p s)) ∧
        ∀ (e : (Δ[1] : SSet.{v}) ⟶ S) g,
          (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g →
            ∃ f, IsQuasicategoryLeftAdjoint f g := by
  rw [← hp.isCocartesianFibration_iff_forall_associatedRight_hasLeftAdjoint]
  exact ⟨fun h ↦ ⟨h.fiberPresentable, h.isCocartesian⟩, fun ⟨hFib, hCocart⟩ ↦ ⟨hp, hCocart, hFib⟩⟩

/-- A Cartesian fibration `p : X ⟶ S` is a presentable fibration if and only if every strict fiber
is presentable and every edge pullback underlies a `QuasicategoryAdjunction`. -/
theorem isPresentableFibration_iff_of_cartesian_exists_quasicategoryAdjunction
    {X S : SSet.{v}} {p : X ⟶ S} (hp : IsCartesianFibration p) :
    IsPresentableFibration.{u, v} p ↔
      (∀ s : S _⦋0⦌, IsPresentableQuasicategory.{u, v} (strictFiber p s)) ∧
        ∀ e : (Δ[1] : SSet.{v}) ⟶ S,
          ∃ M : QuasicategoryAdjunction
            (strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
            (strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))),
            M.toIntervalCorrespondence = IntervalCorrespondence.ofEdge p e := by
  rw [← hp.isCocartesianFibration_iff_forall_exists_quasicategoryAdjunction]
  exact ⟨fun h ↦ ⟨h.fiberPresentable, h.isCocartesian⟩, fun ⟨hFib, hCocart⟩ ↦ ⟨hp, hCocart, hFib⟩⟩

/-- A coCartesian fibration `p : X ⟶ S` is a presentable fibration if and only if every strict fiber
is presentable and every associated coCartesian pushforward functor `e_!` admits a right adjoint. -/
theorem isPresentableFibration_iff_of_cocartesian_associatedLeft_hasRightAdjoint
    {X S : SSet.{v}} {p : X ⟶ S} (hc : IsCocartesianFibration p) :
    IsPresentableFibration.{u, v} p ↔
      (∀ s : S _⦋0⦌, IsPresentableQuasicategory.{u, v} (strictFiber p s)) ∧
        ∀ (e : (Δ[1] : SSet.{v}) ⟶ S) f,
          (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft f →
            ∃ g, IsQuasicategoryLeftAdjoint f g := by
  rw [← isCartesianFibration_iff_forall_associatedLeft_hasRightAdjoint hc]
  exact ⟨fun h ↦ ⟨h.fiberPresentable, h.isCartesian⟩, fun ⟨hFib, hCart⟩ ↦ ⟨hCart, hc, hFib⟩⟩

/-- A coCartesian fibration `p : X ⟶ S` is a presentable fibration if and only if every strict fiber
is presentable and every edge pullback underlies a `QuasicategoryAdjunction`. -/
theorem isPresentableFibration_iff_of_cocartesian_exists_quasicategoryAdjunction
    {X S : SSet.{v}} {p : X ⟶ S} (hc : IsCocartesianFibration p) :
    IsPresentableFibration.{u, v} p ↔
      (∀ s : S _⦋0⦌, IsPresentableQuasicategory.{u, v} (strictFiber p s)) ∧
        ∀ e : (Δ[1] : SSet.{v}) ⟶ S,
          ∃ M : QuasicategoryAdjunction
            (strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
            (strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))),
            M.toIntervalCorrespondence = IntervalCorrespondence.ofEdge p e := by
  have hAdj : IsCartesianFibration p ↔ ∀ e : (Δ[1] : SSet.{v}) ⟶ S,
      ∃ M : QuasicategoryAdjunction
        (strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
        (strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))),
        M.toIntervalCorrespondence = IntervalCorrespondence.ofEdge p e := by
    rw [isCartesianFibration_iff_forall_isCartesianFibration_pullback hc]
    refine forall_congr' fun e ↦ ⟨fun hCart ↦ ?_, ?_⟩
    · have hpInner : InnerFibration p := innerFibration_of_cocartesian hc
      exact ⟨{ toIntervalCorrespondence := IntervalCorrespondence.ofEdge p e
               sourceQuasicategory := strictFiber_quasicategory hpInner _
               targetQuasicategory := strictFiber_quasicategory hpInner _
               cartesian := hCart
               cocartesian := isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hc },
        rfl⟩
    · rintro ⟨M, hM⟩
      have := M.cartesian
      rw [hM] at this
      exact this
  rw [← hAdj]
  exact ⟨fun h ↦ ⟨h.fiberPresentable, h.isCartesian⟩, fun ⟨hFib, hCart⟩ ↦ ⟨hCart, hc, hFib⟩⟩

/-- Every edge `e : Δ[1] ⟶ S` of a presentable fibration induces an adjoint pair `e_! ⊣ e^*`
between the strict fibers over its endpoints, with `e_!` coCartesian-associated and `e^*`
Cartesian-associated. -/
theorem IsPresentableFibration.exists_edge_adjointPair
    {X S : SSet.{v}} {p : X ⟶ S} (hp : IsPresentableFibration.{u, v} p)
    (e : (Δ[1] : SSet.{v}) ⟶ S) :
    ∃ (f : strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ⟶
          strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
      (g : strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ⟶
          strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))),
      (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft f ∧
      (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g ∧
      IsQuasicategoryLeftAdjoint f g := by
  let M := IntervalCorrespondence.ofEdge p e
  let : (strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).Quasicategory :=
    hp.fiberQuasicategory _
  let : (strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).Quasicategory :=
    hp.fiberQuasicategory _
  have hCart : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hp.isCartesian
  have hCocart : IsCocartesianFibration M.projection :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hp.isCocartesian
  obtain ⟨f, hf⟩ := M.exists_isAssociatedLeft hCocart
  obtain ⟨g, hg⟩ := M.exists_isAssociatedRight hCart
  exact ⟨f, g, hf, hg, ⟨{ toIntervalCorrespondence := M
                          sourceQuasicategory := inferInstance
                          targetQuasicategory := inferInstance
                          cartesian := hCart
                          cocartesian := hCocart }, hf, hg⟩⟩

/-- In a presentable fibration, every associated coCartesian pushforward functor along an edge
preserves all colimits (via HTT Proposition 5.2.3.5). -/
theorem IsPresentableFibration.associatedLeft_preservesColimits
    {X S : SSet.{v}} {p : X ⟶ S} (hp : IsPresentableFibration.{u, v} p)
    (e : (Δ[1] : SSet.{v}) ⟶ S)
    {f : strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ⟶
        strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))}
    (hf : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft f)
    {K : SSet.{v}} (c : simplicialRightCone K ⟶
        strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (hc : IsColimitDiagram c) : IsColimitDiagram (c ≫ f) := by
  obtain ⟨g, hAdj⟩ :=
    ((isPresentableFibration_iff_of_cocartesian_associatedLeft_hasRightAdjoint hp.isCocartesian).1
      hp).2 e f hf
  exact hAdj.isColimitDiagram_comp c hc

/-- In a presentable fibration, every associated Cartesian pullback functor along an edge preserves
all limits (via HTT Proposition 5.2.3.5). -/
theorem IsPresentableFibration.associatedRight_preservesLimits
    {X S : SSet.{v}} {p : X ⟶ S} (hp : IsPresentableFibration.{u, v} p)
    (e : (Δ[1] : SSet.{v}) ⟶ S)
    {g : strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ⟶
        strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g)
    {K : SSet.{v}} (c : simplicialLeftCone K ⟶
        strictFiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hc : IsLimitDiagram c) : IsLimitDiagram (c ≫ g) := by
  obtain ⟨f, hAdj⟩ :=
    ((isPresentableFibration_iff_of_cartesian_associatedRight_hasLeftAdjoint hp.isCartesian).1
      hp).2 e g hg
  exact hAdj.isLimitDiagram_comp c hc

end

end HigherToposTheory.PresentableFibrations

module

public import HigherToposTheory.Chapter5.LocalizationUniversalProperty
public import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
public import HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.AccessibleSmallSetLocalization
import HigherToposTheory.Chapter5.PresheafPresentabilityUniversal
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter5.StronglySaturatedPreimages
import HigherToposTheory.Chapter5.StronglySaturatedUniverseLift
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.GiraudAxiomsFromDescent
import HigherToposTheory.Chapter6.GiraudDisjointnessFromDescent
import HigherToposTheory.Chapter6.GiraudTopos
import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.InvertedArrowsSmallGeneration
import HigherToposTheory.Chapter6.LeftExactLocalizations
import HigherToposTheory.Chapter6.PullbackStableSaturationRegularMovingComparison
import HigherToposTheory.Chapter6.SmallColimitDescent
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.SheafStalks
import HigherToposTheory.Chapter7.ToposFilteredColimits
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import all HigherToposTheory.Chapter6.AlgebraicMorphismCategories
import all HigherToposTheory.Chapter6.PresheafToposCotensors

/-!
# Existence of cotensors of ∞-topoi over small ∞-categories

This module proves [HTT Proposition 6.3.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=632)
(April 9, 2017, printed p. 614): for every ∞-topos `X` (`IsInfinityTopos.{u, v} X`) and every
small ∞-category `C : SSet.{u}`, there exist an ∞-topos `M = Mor(C, X)` and a functor
`e : ambientSmall.{u, v} C ⟶ geometricMorphisms M X` with the universal property `(∗)`
(`IsToposCotensor.{u, v} e`).

Following the printed proof:
1. Using the Giraud axioms for `X` (`SmallColimitDescent`, `GiraudAxiomsFromDescent`,
   `GiraudDisjointnessFromDescent`) and HTT Proposition 6.1.5.3
   (`GiraudPresheafPresentation.exists_finiteLimitPresheafLocalization`), `X` is presented as an
   accessible left exact localization `L₀ : X₀ ⟶ X` of `X₀ = PresheafAmbient.presheaves.{u, v} D`
   where `D` is small and admits finite limits.
2. The class of morphisms inverted by `L₀` is generated under strong saturation by a `u`-small
   set `S` (via `isSmallGeneratedStronglySaturated_of_mem_iff_isEquivalenceEdge_comp` on
   `printedPresheaves D` and `LocalEquivalences.isEquivalenceEdge_uliftStdMapEquiv_comp_of_mem_closure`).
3. By the presheaf case (`PresheafToposCotensors.exists_presheafToposCotensor`), `X₀` admits a
   cotensor `M₀ = PresheafAmbient.presheaves.{u, v} D'` with geometric family `e₀` and paired
   algebraic family `eL₀`.
4. Taking `S_C = ⋃ c, eL₀(c)(S)` and its least pullback-stable strongly saturated closure `T`,
   HTT Proposition 6.2.1.2 (`PullbackStableSaturation.isSmallGeneratedStronglySaturated_pullbackStableClosure`)
   shows that `T` is generated as a strongly saturated class by a `u`-small set `T₀`.
5. HTT Proposition 5.5.4.15 (`LocalEquivalences.exists_smallSetLocalization`) and HTT Proposition
   6.2.1.1 (`isLeftExact_iff_isPullbackStable_invertedArrows`) produce the accessible left exact
   localization `L_T : M₀ ⟶ M := T₀⁻¹ M₀`, which is an ∞-topos.
6. The localization universal property on algebraic morphisms (derived from
   `IsLocalizationFunctor.precomposition_isCategoricalEquivalence` and
   `IsInfinityTopos.exists_rightAdjoint`) transports `eL₀` to `eL : Cᵒᵖ ⟶ Fun^*(X, M)` and
   verifies `IsToposCotensor e` via `isToposCotensor_iff_algebraicPrecomposition`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open HigherToposTheory.AdjointFunctorCategories
open HigherToposTheory.PresheafToposCotensors
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff fullyFaithfulSSetULift arrowEndpoint)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

namespace ToposCotensorExistence

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Step 1: Finite-limit presheaf presentation of an arbitrary ∞-topos -/

/-- Every `IsInfinityTopos.{u, v} X` admits an accessible left exact localization from
`PresheafAmbient.presheaves.{u, v} D` where `D : SSet.{u}` is a small quasicategory admitting
finite limits (via the Giraud axioms and HTT Proposition 6.1.5.3). -/
theorem exists_finiteLimitPresheafLocalization_of_isInfinityTopos
    {X : SSet.{max (u + 1) v}} [X.Quasicategory] (hX : IsInfinityTopos.{u, v} X) :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory), AdmitsFiniteColimits D.op ∧
      ∃ (L : PresheafAmbient.presheaves.{u, v} D ⟶ X)
        (R : X ⟶ PresheafAmbient.presheaves.{u, v} D),
        IsQuasicategoryLeftAdjoint L R ∧ SimplicialMap.IsFullyFaithful R ∧ IsLeftExact L ∧
          ∃ τ : Cardinal.{u}, IsKappaContinuousOfSize (L ≫ R) τ := by
  have hPres : IsPresentableQuasicategory.{u, max (u + 1) v} X :=
    InfinityToposIsSemitopos.isPresentableQuasicategory_of_isInfinityTopos hX
  have hInd : IsIndPresentableQuasicategory.{u, v} X :=
    (isPresentableQuasicategory_iff_isIndPresentableQuasicategory X).1 hPres
  have hUniv : HasSmallUniversalColimits.{max (u + 1) v, u} X :=
    hX.hasSmallUniversalColimits_anyUniverse
  have hCart : IsCartesianFibration (arrowEndpoint X 1) := (hUniv Δ[0]).1
  have hDesc : HasColimitDescent.{u, max (u + 1) v} X :=
    fun K _ α hq hK ↦ hX.isColimitDiagram_iff_isCartesianTransformation hq hK
  have hDisj : DisjointCoproductPullback.HasDisjointCoproducts X :=
    hDesc.hasDisjointCoproducts hCart hX.admitsSmallColimits
  have hEff : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U :=
    hDesc.isEffectiveGroupoid hX.admitsSmallColimits
  exact GiraudPresheafPresentation.exists_finiteLimitPresheafLocalization hInd hUniv hDisj hEff

/-! ### Step 2: Filtered colimits commute with pullbacks in ambient presheaves -/

/-- Pullbacks commute with `u`-small filtered colimits in `PresheafAmbient.presheaves.{u, v} D`. -/
theorem hasPullbacksCommutingWithFilteredColimits_presheaves (D : SSet.{u}) :
    PullbackStableSaturation.HasPullbacksCommutingWithFilteredColimits.{max (u + 1) v, u}
      (PresheafAmbient.presheaves.{u, v} D) := by
  let P := PresheafAmbient.presheaves.{u, v} D
  let : P.Quasicategory :=
    (quasicategory_ulift_iff (printedPresheaves D)).2 (functorSimplicialSet_quasicategory _ _)
  intro K hK hFilt q hColim hLim
  let : FunctorToTypes.Small.{u} K := hK
  obtain ⟨L⟩ := PresheafAmbient.hasLeftExactFilteredColimits_presheaves.{u, v} D K hFilt
  have hEq (v : ((ihom (simplicialLeftCone (Λ[2, 2] : SSet.{max (u + 1) v}))).obj P) _⦋0⦌) :
      uncurry' ((SSet.unitHomEquiv _).symm v) = (functionSpaceVertexEquiv _ P).symm v := by
    apply (functionSpaceVertexEquiv _ P).injective
    rw [Equiv.apply_symm_apply]
    change SSet.unitHomEquiv _ (curry' (uncurry' ((SSet.unitHomEquiv _).symm v))) = v
    rw [curry'_uncurry', Equiv.apply_symm_apply]
  have hRes := L.isLimitDiagram_comp_of_pointwise_colimitDiagram
    (K := (Λ[2, 2] : SSet.{max (u + 1) v}))
    (𝟙 (simplicialLeftCone (Λ[2, 2] : SSet.{max (u + 1) v}))) q
    (fun y ↦ hColim y)
    (fun x ↦ by
      have hx : IsLimitDiagram
          (uncurry' ((SSet.unitHomEquiv
            ((ihom (simplicialLeftCone (Λ[2, 2] : SSet.{max (u + 1) v}))).obj P)).symm
              ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x))) := hLim x
      rw [hEq] at hx
      change IsLimitDiagram (𝟙 _ ≫ (functionSpaceVertexEquiv _ P).symm _)
      rwa [Category.id_comp])
  have hRes' : IsLimitDiagram ((functionSpaceVertexEquiv _ P).symm (colimitConeApex q)) := by
    change IsLimitDiagram (𝟙 _ ≫ (functionSpaceVertexEquiv _ P).symm (colimitConeApex q)) at hRes
    rwa [Category.id_comp] at hRes
  change IsLimitDiagram
    (uncurry' ((SSet.unitHomEquiv
      ((ihom (simplicialLeftCone (Λ[2, 2] : SSet.{max (u + 1) v}))).obj P)).symm
        (colimitConeApex q)))
  rw [hEq]
  exact hRes'

/-! ### Step 3: Small generation of inverted arrows for an accessible presheaf localization -/

private theorem isIso_homMk_iff_of_edge_eq {C : SSet.{w}} {a₁ b₁ a₂ b₂ : C _⦋0⦌}
    (e₁ : SSet.Edge a₁ b₁) (e₂ : SSet.Edge a₂ b₂) (h : e₁.edge = e₂.edge) :
    IsIso (HomotopyCategory.homMk e₁) ↔ IsIso (HomotopyCategory.homMk e₂) := by
  have ha : a₁ = a₂ := e₁.src_eq.symm.trans ((congrArg (C.δ 1) h).trans e₂.src_eq)
  have hb : b₁ = b₂ := e₁.tgt_eq.symm.trans ((congrArg (C.δ 0) h).trans e₂.tgt_eq)
  subst ha; subst hb
  have he : e₁ = e₂ := SSet.Edge.ext h
  rw [he]

private theorem mem_invertedArrows_iff_isEquivalenceEdge {A B : SSet.{w}} [B.Quasicategory]
    (L : A ⟶ B) (f : (Δ[1] : SSet.{w}) ⟶ A) :
    f ∈ invertedArrows L ↔ IsEquivalenceEdge (f ≫ L) := by
  unfold invertedArrows IsEquivalenceEdge
  exact (isIso_homMk_iff_nonempty_invStruct (Edge.mk' (SSet.yonedaEquiv (f ≫ L)))).symm

private theorem isEquivalenceEdge_comp_of_isFullyFaithful {A B : SSet.{w}}
    [A.Quasicategory] [B.Quasicategory] {R : A ⟶ B} (hR : SimplicialMap.IsFullyFaithful R)
    (f : (Δ[1] : SSet.{w}) ⟶ A) :
    IsEquivalenceEdge (f ≫ R) ↔ IsEquivalenceEdge f := by
  unfold IsEquivalenceEdge
  have hEdge : (Edge.mk' (SSet.yonedaEquiv (f ≫ R))).edge =
      ((Edge.mk' (SSet.yonedaEquiv f)).map R).edge := by
    change SSet.yonedaEquiv (f ≫ R) = R.app (op ⦋1⦌) (SSet.yonedaEquiv f)
    exact SSet.yonedaEquiv_comp f R
  rw [isIso_homMk_iff_of_edge_eq _ _ hEdge]
  change IsIso ((mapHomotopyCategory R).map
    (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv f)))) ↔ _
  obtain ⟨ff⟩ := hR.ordinary
  have : (mapHomotopyCategory R).ReflectsIsomorphisms := ff.reflectsIsomorphisms
  exact ⟨fun _ ↦ isIso_of_reflects_iso _ (mapHomotopyCategory R), fun _ ↦ inferInstance⟩

private theorem isEquivalenceEdge_uliftStdMapEquiv_iff {A : SSet.{u}} [A.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ A) :
    IsEquivalenceEdge (uliftStdMapEquiv.{u, v} ⦋1⦌ A f) ↔ IsEquivalenceEdge f := by
  let U := SSet.uliftFunctor.{v, u}
  let : (U.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let downEdge {x y : A _⦋0⦌} (e : (U.obj A).Edge (ULift.up x) (ULift.up y)) : A.Edge x y :=
    SSet.Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)
  let upEdge {x y : A _⦋0⦌} (e : A.Edge x y) : (U.obj A).Edge (ULift.up x) (ULift.up y) :=
    SSet.Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)
  unfold IsEquivalenceEdge
  let eA : A.Edge _ _ := Edge.mk' (SSet.yonedaEquiv f)
  let eU : (U.obj A).Edge (ULift.up _) (ULift.up _) :=
    Edge.mk' (SSet.yonedaEquiv (uliftStdMapEquiv.{u, v} ⦋1⦌ A f))
  change IsIso (HomotopyCategory.homMk eU) ↔ IsIso (HomotopyCategory.homMk eA)
  constructor
  · intro h
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct eU).1 h
    have hc1 : SSet.Edge.CompStruct eA (downEdge inv.inv) (SSet.Edge.id _) :=
      SSet.Edge.CompStruct.mk inv.homInvId.simplex.down (congrArg ULift.down inv.homInvId.d₂)
        (congrArg ULift.down inv.homInvId.d₀) (congrArg ULift.down inv.homInvId.d₁)
    have hc2 : SSet.Edge.CompStruct (downEdge inv.inv) eA (SSet.Edge.id _) :=
      SSet.Edge.CompStruct.mk inv.invHomId.simplex.down (congrArg ULift.down inv.invHomId.d₂)
        (congrArg ULift.down inv.invHomId.d₀) (congrArg ULift.down inv.invHomId.d₁)
    refine ⟨⟨HomotopyCategory.homMk (downEdge inv.inv), ?_, ?_⟩⟩
    · rw [HomotopyCategory.homMk_comp_homMk hc1, HomotopyCategory.homMk_id]
    · rw [HomotopyCategory.homMk_comp_homMk hc2, HomotopyCategory.homMk_id]; rfl
  · intro h
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct eA).1 h
    have hc1 : SSet.Edge.CompStruct eU (upEdge inv.inv) (SSet.Edge.id _) :=
      SSet.Edge.CompStruct.mk (ULift.up inv.homInvId.simplex) (congrArg ULift.up inv.homInvId.d₂)
        (congrArg ULift.up inv.homInvId.d₀) (congrArg ULift.up inv.homInvId.d₁)
    have hc2 : SSet.Edge.CompStruct (upEdge inv.inv) eU (SSet.Edge.id _) :=
      SSet.Edge.CompStruct.mk (ULift.up inv.invHomId.simplex) (congrArg ULift.up inv.invHomId.d₂)
        (congrArg ULift.up inv.invHomId.d₀) (congrArg ULift.up inv.invHomId.d₁)
    refine ⟨⟨HomotopyCategory.homMk (upEdge inv.inv), ?_, ?_⟩⟩
    · rw [HomotopyCategory.homMk_comp_homMk hc1, HomotopyCategory.homMk_id]
    · rw [HomotopyCategory.homMk_comp_homMk hc2, HomotopyCategory.homMk_id]; rfl

private theorem uliftStdMapEquiv_comp_map {A B : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ A)
    (F : A ⟶ B) :
    uliftStdMapEquiv.{u, v} ⦋1⦌ A f ≫ (SSet.uliftFunctor.{v, u}).map F =
      uliftStdMapEquiv.{u, v} ⦋1⦌ B (f ≫ F) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  rfl

/-- For an accessible localization `L : PresheafAmbient.presheaves.{u, v} D ⟶ X` (with `X`
admitting `u`-small colimits), there is a `u`-small subset `S ⊆ invertedArrows L` such that
every `u`-small-colimit-preserving functor out of `PresheafAmbient.presheaves.{u, v} D` (into
a quasicategory with `u`-small colimits) that inverts `S` inverts all of `invertedArrows L`. -/
theorem exists_smallGeneratingSet_invertedArrows_of_presheafLocalization
    {D : SSet.{u}} [D.Quasicategory] {X : SSet.{max (u + 1) v}} [X.Quasicategory]
    (hColimX : PresheafAmbient.AdmitsSmallColimits.{u} X)
    {L : PresheafAmbient.presheaves.{u, v} D ⟶ X}
    {R : X ⟶ PresheafAmbient.presheaves.{u, v} D}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hCont : ∃ τ : Cardinal.{u}, IsKappaContinuousOfSize (L ≫ R) τ) :
    ∃ S : Set ((Δ[1] : SSet.{max (u + 1) v}) ⟶ PresheafAmbient.presheaves.{u, v} D),
      Small.{u} S ∧ S ⊆ invertedArrows L ∧
      ∀ {Z : SSet.{max (u + 1) v}} [Z.Quasicategory]
        (_ : PresheafAmbient.AdmitsSmallColimits.{u} Z)
        (G : PresheafAmbient.presheaves.{u, v} D ⟶ Z),
        PresheafAmbient.PreservesSmallColimits.{u} G →
        (∀ s ∈ S, IsEquivalenceEdge (s ≫ G)) →
        ∀ f ∈ invertedArrows L, IsEquivalenceEdge (f ≫ G) := by
  let P₀ := printedPresheaves D
  let P := PresheafAmbient.presheaves.{u, v} D
  let U := SSet.uliftFunctor.{v, u + 1}
  let : P₀.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : P.Quasicategory := (quasicategory_ulift_iff P₀).2 inferInstance
  -- Descend `L ≫ R : U.obj P₀ ⟶ U.obj P₀` to `F : P₀ ⟶ P₀`.
  let F : P₀ ⟶ P₀ := fullyFaithfulSSetULift.{u + 1, v}.preimage (L ≫ R)
  have hF : U.map F = L ≫ R := fullyFaithfulSSetULift.{u + 1, v}.map_preimage (L ≫ R)
  -- `F` is `τ`-continuous in `SSet.{u + 1}`.
  obtain ⟨τ, hContLR⟩ := hCont
  have hContF : IsKappaContinuousOfSize.{u, u + 1} F τ := by
    refine ⟨inferInstance, inferInstance, hContLR.isRegular,
      fun _ d ↦ PresheafPresentabilityUniversal.admitsSmallColimits_printedPresheaves D d,
      fun {K} _ hK c hc ↦ ?_⟩
    have hK' : FunctorToTypes.Small.{u} (U.obj K) := IndAmbient.small_lift K
    have hFilt' : IsKappaFiltered (U.obj K) τ := by
      rw [isKappaFiltered_iff_shared,
        LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff.{u + 1, v},
        ← isKappaFiltered_iff_shared]
      exact hK
    have hc' : IsColimitDiagram (IndAmbient.liftCone.{u + 1, v} c) :=
      (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, v} c).2 hc
    have hPres' : IsColimitDiagram (IndAmbient.liftCone.{u + 1, v} c ≫ L ≫ R) :=
      hContLR.preserves_colimit hFilt' _ hc'
    have hLiftEq : IndAmbient.liftCone.{u + 1, v} (c ≫ F) =
        IndAmbient.liftCone.{u + 1, v} c ≫ L ≫ R := by
      change (LeanFormalizations.Quasicategories.uliftJoinStdIso.{u + 1, v} K ⦋0⦌).inv ≫
          U.map (c ≫ F) =
        ((LeanFormalizations.Quasicategories.uliftJoinStdIso.{u + 1, v} K ⦋0⦌).inv ≫
          U.map c) ≫ L ≫ R
      rw [Functor.map_comp, hF, Category.assoc]
    exact (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, v} (c ≫ F)).1 (hLiftEq ▸ hPres')
  -- `invertedArrows L` is strongly saturated in `P`.
  have hL_colim : PresheafAmbient.PreservesSmallColimits.{u} L :=
    fun _ hc ↦ hAdj.isColimitDiagram_comp _ hc
  have hSatL : LocalEquivalences.IsStronglySaturated.{max (u + 1) v, u} (invertedArrows L) := by
    have hEq : invertedArrows L = (· ≫ L) ⁻¹' {e | IsEquivalenceEdge e} :=
      Set.ext fun f ↦ mem_invertedArrows_iff_isEquivalenceEdge L f
    rw [hEq]
    exact (LocalEquivalences.isLeast_isStronglySaturated_equivalences hColimX).1.preimage L
      (presheaves_admitsSmallColimits D) hColimX hL_colim
  -- Pull `invertedArrows L` back to `W₀ := invertedArrows F` in `P₀`.
  let W₀ : Set ((Δ[1] : SSet.{u + 1}) ⟶ P₀) := {m | IsEquivalenceEdge (m ≫ F)}
  have hW₀_eq : W₀ = {m | uliftStdMapEquiv.{u + 1, v} ⦋1⦌ P₀ m ∈ invertedArrows L} := by
    ext m
    simp only [W₀, Set.mem_ofPred_eq, mem_invertedArrows_iff_isEquivalenceEdge]
    rw [← isEquivalenceEdge_comp_of_isFullyFaithful hR, Category.assoc, ← hF,
      uliftStdMapEquiv_comp_map, isEquivalenceEdge_uliftStdMapEquiv_iff]
  have hSatW₀ : LocalEquivalences.IsStronglySaturated.{u + 1, u} W₀ := by
    rw [hW₀_eq]
    exact hSatL.of_uliftFunctor
  have hPresP₀ : IsPresentableQuasicategory.{u, u + 1} P₀ :=
    PresheafPresentabilityUniversal.isPresentableQuasicategory_printedPresheaves D
  obtain ⟨S₀, hSmallS₀, hSubS₀, hClosS₀⟩ :=
    isSmallGeneratedStronglySaturated_of_mem_iff_isEquivalenceEdge_comp
      hPresP₀ hPresP₀.1 ⟨τ, hContF⟩ (fun _ ↦ Iff.rfl) hSatW₀
  let : Small.{u} S₀ := hSmallS₀
  let S : Set ((Δ[1] : SSet.{max (u + 1) v}) ⟶ P) :=
    (uliftStdMapEquiv.{u + 1, v} ⦋1⦌ P₀) '' S₀
  refine ⟨S, small_image _ S₀, ?_, ?_⟩
  · rintro _ ⟨m, hm, rfl⟩
    have hmW : m ∈ W₀ := hSubS₀ hm
    rw [hW₀_eq] at hmW
    exact hmW
  · intro Z _ hZ G hG hGS f hf
    let m := (uliftStdMapEquiv.{u + 1, v} ⦋1⦌ P₀).symm f
    have hm_eq : uliftStdMapEquiv.{u + 1, v} ⦋1⦌ P₀ m = f := Equiv.apply_symm_apply _ _
    have hmW : m ∈ W₀ := by
      rw [hW₀_eq]
      change (uliftStdMapEquiv.{u + 1, v} ⦋1⦌ P₀) m ∈ invertedArrows L
      rw [hm_eq]
      exact hf
    rw [← hClosS₀] at hmW
    rw [← hm_eq]
    exact LocalEquivalences.isEquivalenceEdge_uliftStdMapEquiv_comp_of_mem_closure
      (presheaves_admitsSmallColimits D) hZ hG (fun s hs ↦ hGS _ ⟨s, hs, rfl⟩) hmW

/-! ### Step 4: Localization universal property on algebraic morphisms -/

/-- The full subcategory of `algebraicMorphisms A Y` spanned by the algebraic morphisms that
invert all edges inverted by `L : A ⟶ B`. -/
abbrev algebraicInverting {A B : SSet.{w}} (L : A ⟶ B) (Y : SSet.{w}) :
    ((ihom A).obj Y).Subcomplex :=
  fullSubcategory ((ihom A).obj Y) fun v ↦
    IsAlgebraicMorphismMap ((functionSpaceVertexEquiv A Y).symm (HomotopyCategory.objEquiv v)) ∧
      InvertsLocalizationEdges L ((functionSpaceVertexEquiv A Y).symm (HomotopyCategory.objEquiv v))

/-- Precomposition with a left exact localization `L : A ⟶ B` maps `algebraicMorphisms B Y`
into `algebraicInverting L Y`. -/
def algebraicLocalizationPrecomposition {A B : SSet.{w}} [A.Quasicategory] [B.Quasicategory]
    {L : A ⟶ B} {R : B ⟶ A} (hAdj : IsQuasicategoryLeftAdjoint L R) (hLex : IsLeftExact L)
    (Y : SSet.{w}) [Y.Quasicategory] :
    (algebraicMorphisms B Y : SSet.{w}) ⟶ (algebraicInverting L Y : SSet.{w}) :=
  Subcomplex.lift ((algebraicMorphisms B Y).ι ≫ (pre L).app Y)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      have hx : IsAlgebraicMorphismMap (algebraicVertexFunctor x) :=
        (mem_fullSubcategory_obj_zero _ _).1 x.property
      have hval : ((algebraicMorphisms B Y).ι ≫ (pre L).app Y).app (op ⦋0⦌) x =
          functionSpaceVertexEquiv A Y (L ≫ algebraicVertexFunctor x) := by
        change ((pre L).app Y).app (op ⦋0⦌) x.val = _
        rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv B Y) x.val,
          ← functionSpaceVertexEquiv_pre]
        rfl
      change IsAlgebraicMorphismMap ((functionSpaceVertexEquiv A Y).symm
          (((algebraicMorphisms B Y).ι ≫ (pre L).app Y).app (op ⦋0⦌) x)) ∧
        InvertsLocalizationEdges L ((functionSpaceVertexEquiv A Y).symm
          (((algebraicMorphisms B Y).ι ≫ (pre L).app Y).app (op ⦋0⦌) x))
      rw [hval, Equiv.symm_apply_apply]
      refine ⟨IsAlgebraicMorphismMap.comp ⟨⟨R, hAdj⟩, hLex⟩ hx, ?_⟩
      intro a b e he
      change IsIso ((mapHomotopyCategory (algebraicVertexFunctor x)).map
        (HomotopyCategory.homMk (e.map L)))
      infer_instance)

@[reassoc (attr := simp)]
theorem algebraicLocalizationPrecomposition_ι {A B : SSet.{w}} [A.Quasicategory] [B.Quasicategory]
    {L : A ⟶ B} {R : B ⟶ A} (hAdj : IsQuasicategoryLeftAdjoint L R) (hLex : IsLeftExact L)
    (Y : SSet.{w}) [Y.Quasicategory] :
    algebraicLocalizationPrecomposition hAdj hLex Y ≫ (algebraicInverting L Y).ι =
      (algebraicMorphisms B Y).ι ≫ (pre L).app Y :=
  Subcomplex.lift_ι _ _

/-- **Algebraic localization universal property.** For any left exact localization `L : A ⟶ B`
between ∞-topoi and any ∞-topos `Y`, precomposition with `L` is a categorical equivalence
`algebraicMorphisms B Y ⟶ algebraicInverting L Y`. -/
theorem categoricalEquivalences_algebraicLocalizationPrecomposition
    {A B Y : SSet.{max (u + 1) v}} [A.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    (hA : IsInfinityTopos.{u, v} A) (hB : IsInfinityTopos.{u, v} B)
    (hY : IsInfinityTopos.{u, v} Y) {L : A ⟶ B} {R : B ⟶ A}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hLex : IsLeftExact L) :
    SSet.categoricalEquivalences (algebraicLocalizationPrecomposition hAdj hLex Y) := by
  let : (algebraicMorphisms B Y : SSet.{max (u + 1) v}).Quasicategory :=
    algebraicMorphisms_quasicategory B Y
  let : ((ihom A).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom B).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet B Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hLoc : IsLocalizationFunctor L := ⟨R, hAdj, hR⟩
  have hRL : AreHomotopic (R ≫ L) (𝟙 B) := areHomotopic_right_comp_left_id hAdj hR
  have hPreFF : SimplicialMap.IsFullyFaithful ((pre L).app Y) :=
    hLoc.precomposition_isFullyFaithful Y
  apply categoricalEquivalences_lift_fullSubcategory _ (algebraicLocalizationPrecomposition hAdj hLex Y)
  · rw [algebraicLocalizationPrecomposition_ι]
    exact isFullyFaithful_comp_of (algebraicMorphisms B Y).ι ((pre L).app Y)
      (isFullyFaithful_fullSubcategory_ι _) hPreFF
  · intro y ⟨hy_alg, hy_inv⟩
    rw [algebraicLocalizationPrecomposition_ι]
    let g : A ⟶ Y := (functionSpaceVertexEquiv A Y).symm y
    have hy_eq : y = functionSpaceVertexEquiv A Y g := (Equiv.apply_symm_apply _ _).symm
    obtain ⟨F, ⟨eF⟩⟩ := (hLoc.mem_essImage_precomposition_iff g).2 hy_inv
    induction F using HomotopyCategory.rec with
    | mk F =>
      let f : B ⟶ Y := (functionSpaceVertexEquiv B Y).symm F
      have hF_eq : F = functionSpaceVertexEquiv B Y f := (Equiv.apply_symm_apply _ _).symm
      have hLf_g : AreHomotopic (L ≫ f) g := by
        rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
          functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
        have hv : ((pre L).app Y).app (op ⦋0⦌) F = functionSpaceVertexEquiv A Y (L ≫ f) := by
          rw [hF_eq, functionSpaceVertexEquiv_pre]
        exact ⟨eqToIso (congrArg HomotopyCategory.mk hv.symm) ≪≫ eF⟩
      -- (a) `f ~ R ≫ (L ≫ f) ~ R ≫ g` is left exact because `R` is a right adjoint and `g` is left exact.
      have hRg_f : AreHomotopic (R ≫ g) f := by
        have h1 : AreHomotopic (R ≫ (L ≫ f)) (R ≫ g) := hLf_g.comp_left R
        have h2 : AreHomotopic ((R ≫ L) ≫ f) (𝟙 B ≫ f) := hRL.comp_right f
        rw [Category.assoc, Category.id_comp] at h2
        exact h1.symm.trans h2
      have hR_lex : IsLeftExact R := by
        refine (isLeftExact_iff_preservesFiniteLimitDiagrams hB.admitsFiniteColimits_op R).2
          fun K _ q hq ↦ hAdj.isLimitDiagram_comp q hq
      have hf_lex : IsLeftExact f := IsLeftExact.of_homotopic (hR_lex.comp hy_alg.2) hRg_f
      -- (b) `f` preserves small colimits, hence has a right adjoint by `IsInfinityTopos.exists_rightAdjoint`.
      obtain ⟨gR, hgAdj⟩ := hy_alg.1
      have hg_colim : PresheafAmbient.PreservesSmallColimits.{u} g :=
        fun _ hc ↦ hgAdj.isColimitDiagram_comp _ hc
      have hf_colim : PresheafAmbient.PreservesSmallColimits.{u} f := by
        intro K _ c hc
        let d : K ⟶ B := simplicialRightConeDiagram.app K ≫ c
        obtain ⟨cA, hcA_base, hcA_colim⟩ := hA.admitsSmallColimits (K := K) (d ≫ R)
        have hcAL_colim : IsColimitDiagram (cA ≫ L) := hAdj.isColimitDiagram_comp cA hcA_colim
        have hcAL_base : simplicialRightConeDiagram.app K ≫ (cA ≫ L) = d ≫ (R ≫ L) := by
          rw [← Category.assoc, hcA_base, Category.assoc]
        have hcALf_colim : IsColimitDiagram (cA ≫ (L ≫ f)) :=
          (isColimitDiagram_comp_iff_of_areHomotopic hLf_g.symm cA).1 (hg_colim cA hcA_colim)
        have hcRL_colim : IsColimitDiagram (c ≫ (R ≫ L)) :=
          (isColimitDiagram_comp_iff_of_areHomotopic hRL.symm c).1
            (by simpa only [Category.comp_id] using hc)
        have hcRL_base : simplicialRightConeDiagram.app K ≫ (c ≫ (R ≫ L)) = d ≫ (R ≫ L) := by
          simp only [d, Category.assoc]
        have hConeHom : AreHomotopic (cA ≫ L) (c ≫ (R ≫ L)) :=
          areHomotopic_of_isColimitDiagram_same_base hcAL_colim hcRL_colim
            (hcAL_base.trans hcRL_base.symm)
        have hConeHom_f : AreHomotopic (cA ≫ (L ≫ f)) (c ≫ f) := by
          have h1 : AreHomotopic ((cA ≫ L) ≫ f) ((c ≫ (R ≫ L)) ≫ f) := hConeHom.comp_right f
          have h2 : AreHomotopic (c ≫ ((R ≫ L) ≫ f)) (c ≫ (𝟙 B ≫ f)) :=
            (hRL.comp_right f).comp_left c
          simp only [Category.assoc, Category.id_comp] at h1 h2 ⊢
          exact h1.trans h2
        exact (isColimitDiagram_iff_of_areHomotopic hConeHom_f).1 hcALf_colim
      have hf_alg : IsAlgebraicMorphismMap f := ⟨hB.exists_rightAdjoint hY hf_colim, hf_lex⟩
      let v : (algebraicMorphisms B Y : SSet.{max (u + 1) v}) _⦋0⦌ :=
        ⟨F, (mem_fullSubcategory_obj_zero _ _).2 (by
          change IsAlgebraicMorphismMap ((functionSpaceVertexEquiv B Y).symm F)
          exact hf_alg)⟩
      refine ⟨HomotopyCategory.mk v, ⟨?_⟩⟩
      rw [hy_eq]
      exact eF

/-! ### Step 5: Restriction of `algebraicPrecomposition` to inverting subcomplexes -/

private theorem invertsLocalizationEdges_iff_subset_invertedArrows {A B Y : SSet.{w}}
    [B.Quasicategory] [Y.Quasicategory] (L : A ⟶ B) (F : A ⟶ Y) :
    InvertsLocalizationEdges L F ↔ invertedArrows L ⊆ invertedArrows F := by
  constructor
  · intro h f hf
    rw [mem_invertedArrows_iff_isEquivalenceEdge] at hf ⊢
    let e := Edge.mk' (SSet.yonedaEquiv f)
    have hEL : (Edge.mk' (SSet.yonedaEquiv (f ≫ L))).edge = (e.map L).edge :=
      SSet.yonedaEquiv_comp f L
    have hEF : (Edge.mk' (SSet.yonedaEquiv (f ≫ F))).edge = (e.map F).edge :=
      SSet.yonedaEquiv_comp f F
    have hIsoL : IsIso (HomotopyCategory.homMk (e.map L)) :=
      (isIso_homMk_iff_of_edge_eq _ _ hEL).1 hf
    exact (isIso_homMk_iff_of_edge_eq _ _ hEF).2 (h e hIsoL)
  · intro h x y e he
    let f : (Δ[1] : SSet.{w}) ⟶ A := SSet.yonedaEquiv.symm e.edge
    have hEL : (Edge.mk' (SSet.yonedaEquiv (f ≫ L))).edge = (e.map L).edge := by
      change SSet.yonedaEquiv (f ≫ L) = L.app (op ⦋1⦌) e.edge
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hEF : (Edge.mk' (SSet.yonedaEquiv (f ≫ F))).edge = (e.map F).edge := by
      change SSet.yonedaEquiv (f ≫ F) = F.app (op ⦋1⦌) e.edge
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hfL : f ∈ invertedArrows L := by
      rw [mem_invertedArrows_iff_isEquivalenceEdge]
      exact (isIso_homMk_iff_of_edge_eq _ _ hEL).2 he
    have hfF := (mem_invertedArrows_iff_isEquivalenceEdge F f).1 (h hfL)
    exact (isIso_homMk_iff_of_edge_eq _ _ hEF).1 hfF

private theorem algebraicPrecomposition_restrict_id {K X₀ M₀ Y : SSet.{w}}
    (eL₀ : K ⟶ (algebraicMorphisms X₀ M₀ : SSet.{w})) :
    algebraicPrecomposition eL₀ Y ≫
        (ihom K).map (algebraicMorphisms X₀ Y).ι ≫ ihomUncurry X₀ K Y =
      (algebraicMorphisms M₀ Y).ι ≫
        (pre (uncurry (eL₀ ≫ (algebraicMorphisms X₀ M₀).ι))).app Y := by
  have h := algebraicPrecomposition_restrict eL₀ Y (𝟙 X₀)
  have h1 : (algebraicMorphisms X₀ Y).ι ≫ (pre (𝟙 X₀)).app Y =
      (algebraicMorphisms X₀ Y).ι := by
    rw [pre_id]
    exact Category.comp_id _
  have h2 : (algebraicMorphisms X₀ M₀).ι ≫ (pre (𝟙 X₀)).app M₀ =
      (algebraicMorphisms X₀ M₀).ι := by
    rw [pre_id]
    exact Category.comp_id _
  rw [h1, h2] at h
  exact h

private theorem algebraicPrecomposition_vertex_eval {K X₀ M₀ Y : SSet.{w}}
    (eL₀ : K ⟶ (algebraicMorphisms X₀ M₀ : SSet.{w}))
    (v : (algebraicMorphisms M₀ Y : SSet.{w}) _⦋0⦌) (c : K _⦋0⦌) :
    algebraicVertexFunctor
      (((functionSpaceVertexEquiv K (algebraicMorphisms X₀ Y : SSet.{w})).symm
        ((algebraicPrecomposition eL₀ Y).app (op ⦋0⦌) v)).app (op ⦋0⦌) c) =
      algebraicVertexFunctor (eL₀.app (op ⦋0⦌) c) ≫ algebraicVertexFunctor v := by
  have hR := algebraicPrecomposition_restrict_id eL₀ (Y := Y)
  have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌)) v
  let φ : K ⟶ (algebraicMorphisms X₀ Y : SSet.{w}) :=
    (functionSpaceVertexEquiv K (algebraicMorphisms X₀ Y : SSet.{w})).symm
      ((algebraicPrecomposition eL₀ Y).app (op ⦋0⦌) v)
  have hφ : (algebraicPrecomposition eL₀ Y).app (op ⦋0⦌) v = functionSpaceVertexEquiv K _ φ :=
    (Equiv.apply_symm_apply _ _).symm
  have hLHS : (algebraicPrecomposition eL₀ Y ≫
      (ihom K).map (algebraicMorphisms X₀ Y).ι ≫ ihomUncurry X₀ K Y).app (op ⦋0⦌) v =
      functionSpaceVertexEquiv (X₀ ⊗ K) Y (uncurry (φ ≫ (algebraicMorphisms X₀ Y).ι)) := by
    change (ihomUncurry X₀ K Y).app (op ⦋0⦌) (((ihom K).map (algebraicMorphisms X₀ Y).ι).app
      (op ⦋0⦌) ((algebraicPrecomposition eL₀ Y).app (op ⦋0⦌) v)) = _
    rw [hφ, functionSpaceVertexEquiv_post]
    exact ihomUncurry_vertex (φ ≫ (algebraicMorphisms X₀ Y).ι)
  have hRHS : ((algebraicMorphisms M₀ Y).ι ≫
      (pre (uncurry (eL₀ ≫ (algebraicMorphisms X₀ M₀).ι))).app Y).app (op ⦋0⦌) v =
      functionSpaceVertexEquiv (X₀ ⊗ K) Y
        (uncurry (eL₀ ≫ (algebraicMorphisms X₀ M₀).ι) ≫ algebraicVertexFunctor v) := by
    change ((pre (uncurry (eL₀ ≫ (algebraicMorphisms X₀ M₀).ι))).app Y).app (op ⦋0⦌) v.val = _
    have hv' : v.val = functionSpaceVertexEquiv M₀ Y (algebraicVertexFunctor v) :=
      (Equiv.apply_symm_apply _ _).symm
    rw [hv', functionSpaceVertexEquiv_pre]
  rw [hLHS, hRHS] at hpt
  have hUnEq := (functionSpaceVertexEquiv (X₀ ⊗ K) Y).injective hpt
  have hCur := curry_app_vertex (uncurry (φ ≫ (algebraicMorphisms X₀ Y).ι)) c
  rw [curry_uncurry] at hCur
  have hCur2 := curry_app_vertex (uncurry (eL₀ ≫ (algebraicMorphisms X₀ M₀).ι)) c
  rw [curry_uncurry] at hCur2
  apply (functionSpaceVertexEquiv X₀ Y).injective
  have hL : functionSpaceVertexEquiv X₀ Y (algebraicVertexFunctor (φ.app (op ⦋0⦌) c)) =
      (φ ≫ (algebraicMorphisms X₀ Y).ι).app (op ⦋0⦌) c := Equiv.apply_symm_apply _ _
  have hSec : lift (𝟙 X₀) (SSet.const c) ≫ uncurry (eL₀ ≫ (algebraicMorphisms X₀ M₀).ι) =
      algebraicVertexFunctor (eL₀.app (op ⦋0⦌) c) := by
    apply (functionSpaceVertexEquiv X₀ M₀).injective
    rw [← hCur2]
    exact (Equiv.apply_symm_apply _ _).symm
  exact hL.trans (hCur.trans (by rw [hUnEq, ← Category.assoc, hSec]))

private def mapIsoHomotopyCategory {A B : SSet.{w}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) {x y : A _⦋0⦌} (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    HomotopyCategory.mk (f.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (f.app (op ⦋0⦌) y) :=
  (mapHomotopyCategory f).mapIso e

private theorem categoricalEquivalences_bot_of_localization
    {K X₀ X M₀ M Y : SSet.{w}}
    [X₀.Quasicategory] [X.Quasicategory] [M₀.Quasicategory] [M.Quasicategory] [Y.Quasicategory]
    (L₀ : X₀ ⟶ X) (L_T : M₀ ⟶ M)
    (eL₀ : K ⟶ (algebraicMorphisms X₀ M₀ : SSet.{w}))
    (hPre₀ : SSet.categoricalEquivalences (algebraicPrecomposition eL₀ Y))
    (hKey : ∀ (g : M₀ ⟶ Y), IsAlgebraicMorphismMap g →
      (InvertsLocalizationEdges L_T g ↔
        ∀ c : K _⦋0⦌, InvertsLocalizationEdges L₀
          (algebraicVertexFunctor (eL₀.app (op ⦋0⦌) c) ≫ g))) :
    ∃ (incM : (algebraicInverting L_T Y : SSet.{w}) ⟶
        (algebraicMorphisms M₀ Y : SSet.{w}))
      (bot : (algebraicInverting L_T Y : SSet.{w}) ⟶
        (levelwiseSub X₀ K Y (fun f ↦ IsAlgebraicMorphismMap f ∧ InvertsLocalizationEdges L₀ f) :
          SSet.{w})),
      incM ≫ (algebraicMorphisms M₀ Y).ι = (algebraicInverting L_T Y).ι ∧
      bot ≫ (levelwiseSub X₀ K Y (fun f ↦ IsAlgebraicMorphismMap f ∧ InvertsLocalizationEdges L₀ f)).ι =
        incM ≫ algebraicPrecomposition eL₀ Y ≫
          (ihom K).map (algebraicMorphisms X₀ Y).ι ≫ ihomUncurry X₀ K Y ∧
      SSet.categoricalEquivalences bot := by
  let : (algebraicMorphisms M₀ Y : SSet.{w}).Quasicategory :=
    algebraicMorphisms_quasicategory M₀ Y
  let : (algebraicMorphisms X₀ Y : SSet.{w}).Quasicategory :=
    algebraicMorphisms_quasicategory X₀ Y
  let : (algebraicInverting L_T Y : SSet.{w}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : ((ihom K).obj (algebraicMorphisms X₀ Y : SSet.{w})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet K (algebraicMorphisms X₀ Y : SSet.{w})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet M₀ Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet X₀ Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom X₀).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj ((ihom X₀).obj Y)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (X₀ ⊗ K)).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let incM : (algebraicInverting L_T Y : SSet.{w}) ⟶
      (algebraicMorphisms M₀ Y : SSet.{w}) :=
    Subcomplex.lift (algebraicInverting L_T Y).ι
      (range_le_fullSubcategory_of_vertices _ _ fun z ↦
        ((mem_fullSubcategory_obj_zero _ _).1 z.property).1)
  have hincM_ι : incM ≫ (algebraicMorphisms M₀ Y).ι = (algebraicInverting L_T Y).ι :=
    Subcomplex.lift_ι _ _
  let lwAlg := levelwiseSub X₀ K Y IsAlgebraicMorphismMap
  let lwInv := levelwiseSub X₀ K Y (fun f ↦ IsAlgebraicMorphismMap f ∧ InvertsLocalizationEdges L₀ f)
  let : (lwAlg : SSet.{w}).Quasicategory := fullSubcategory_quasicategory _
  let : (lwInv : SSet.{w}).Quasicategory := fullSubcategory_quasicategory _
  let uncurryAlg : (ihom K).obj (algebraicMorphisms X₀ Y : SSet.{w}) ⟶
      (ihom (X₀ ⊗ K)).obj Y :=
    (ihom K).map (algebraicMorphisms X₀ Y).ι ≫ ihomUncurry X₀ K Y
  have huncurryAlg_eq : uncurryAlg = curryFullInv X₀ K Y IsAlgebraicMorphismMap ≫ lwAlg.ι :=
    (curryFullInv_ι X₀ K Y IsAlgebraicMorphismMap).symm
  let bot : (algebraicInverting L_T Y : SSet.{w}) ⟶ (lwInv : SSet.{w}) :=
    Subcomplex.lift (incM ≫ algebraicPrecomposition eL₀ Y ≫ uncurryAlg)
      (range_le_fullSubcategory_of_vertices _ _ fun z ↦ by
        intro c
        have hz : IsAlgebraicMorphismMap (algebraicVertexFunctor (incM.app (op ⦋0⦌) z)) ∧
            InvertsLocalizationEdges L_T (algebraicVertexFunctor (incM.app (op ⦋0⦌) z)) :=
          (mem_fullSubcategory_obj_zero _ _).1 z.property
        let φ : K ⟶ (algebraicMorphisms X₀ Y : SSet.{w}) :=
          (functionSpaceVertexEquiv K (algebraicMorphisms X₀ Y : SSet.{w})).symm
            ((algebraicPrecomposition eL₀ Y).app (op ⦋0⦌) (incM.app (op ⦋0⦌) z))
        have hφ : (algebraicPrecomposition eL₀ Y).app (op ⦋0⦌) (incM.app (op ⦋0⦌) z) =
            functionSpaceVertexEquiv K _ φ := (Equiv.apply_symm_apply _ _).symm
        have hval : (incM ≫ algebraicPrecomposition eL₀ Y ≫ uncurryAlg).app (op ⦋0⦌) z =
            functionSpaceVertexEquiv (X₀ ⊗ K) Y (uncurry (φ ≫ (algebraicMorphisms X₀ Y).ι)) := by
          change (ihomUncurry X₀ K Y).app (op ⦋0⦌) (((ihom K).map (algebraicMorphisms X₀ Y).ι).app
            (op ⦋0⦌) ((algebraicPrecomposition eL₀ Y).app (op ⦋0⦌) (incM.app (op ⦋0⦌) z))) = _
          rw [hφ, functionSpaceVertexEquiv_post]
          exact ihomUncurry_vertex (φ ≫ (algebraicMorphisms X₀ Y).ι)
        change IsAlgebraicMorphismMap (lift (𝟙 X₀) (SSet.const c) ≫
            (functionSpaceVertexEquiv (X₀ ⊗ K) Y).symm
              ((incM ≫ algebraicPrecomposition eL₀ Y ≫ uncurryAlg).app (op ⦋0⦌) z)) ∧
          InvertsLocalizationEdges L₀ (lift (𝟙 X₀) (SSet.const c) ≫
            (functionSpaceVertexEquiv (X₀ ⊗ K) Y).symm
              ((incM ≫ algebraicPrecomposition eL₀ Y ≫ uncurryAlg).app (op ⦋0⦌) z))
        rw [hval, Equiv.symm_apply_apply]
        have hSec : lift (𝟙 X₀) (SSet.const c) ≫ uncurry (φ ≫ (algebraicMorphisms X₀ Y).ι) =
            algebraicVertexFunctor (φ.app (op ⦋0⦌) c) := by
          apply (functionSpaceVertexEquiv X₀ Y).injective
          have hCur := curry_app_vertex (uncurry (φ ≫ (algebraicMorphisms X₀ Y).ι)) c
          rw [curry_uncurry] at hCur
          rw [← hCur]
          exact (Equiv.apply_symm_apply _ _).symm
        rw [hSec, algebraicPrecomposition_vertex_eval]
        exact ⟨IsAlgebraicMorphismMap.comp (isAlgebraicMorphismMap_algebraicVertexFunctor _) hz.1,
          (hKey _ hz.1).1 hz.2 c⟩)
  have hbot_ι : bot ≫ lwInv.ι = incM ≫ algebraicPrecomposition eL₀ Y ≫ uncurryAlg :=
    Subcomplex.lift_ι _ _
  refine ⟨incM, bot, hincM_ι, hbot_ι, ?_⟩
  have hincM_ff : SimplicialMap.IsFullyFaithful incM :=
    isFullyFaithful_of_comp_right incM (algebraicMorphisms M₀ Y).ι
      (hincM_ι.symm ▸ isFullyFaithful_fullSubcategory_ι _) (isFullyFaithful_fullSubcategory_ι _)
  have hPre₀_ff : SimplicialMap.IsFullyFaithful (algebraicPrecomposition eL₀ Y) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hPre₀)).1
  have hPost_ff : SimplicialMap.IsFullyFaithful uncurryAlg := by
    rw [huncurryAlg_eq]
    exact isFullyFaithful_comp_of (curryFullIso X₀ K Y IsAlgebraicMorphismMap).inv lwAlg.ι
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1
      (isFullyFaithful_fullSubcategory_ι _)
  apply categoricalEquivalences_lift_fullSubcategory _ bot
  · rw [hbot_ι]
    exact isFullyFaithful_comp_of incM _ hincM_ff
      (isFullyFaithful_comp_of _ _ hPre₀_ff hPost_ff)
  · intro y hy
    rw [hbot_ι]
    let ySub : (lwAlg : SSet.{w}) _⦋0⦌ :=
      ⟨y, (mem_fullSubcategory_obj_zero _ _).2 fun c ↦ (hy c).1⟩
    let w : ((ihom K).obj (algebraicMorphisms X₀ Y : SSet.{w})) _⦋0⦌ :=
      (curryFullHom X₀ K Y IsAlgebraicMorphismMap).app (op ⦋0⦌) ySub
    have hw : uncurryAlg.app (op ⦋0⦌) w = y := by
      rw [huncurryAlg_eq]
      change ((curryFullIso X₀ K Y IsAlgebraicMorphismMap).hom ≫
        (curryFullIso X₀ K Y IsAlgebraicMorphismMap).inv ≫ lwAlg.ι).app (op ⦋0⦌) ySub = y
      rw [Iso.hom_inv_id_assoc]
      rfl
    have hES₀ : (mapHomotopyCategory (algebraicPrecomposition eL₀ Y)).EssSurj :=
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hPre₀)).2
    obtain ⟨v, ⟨ev⟩⟩ := hES₀.mem_essImage (HomotopyCategory.mk w)
    induction v using HomotopyCategory.rec with
    | mk v =>
      let ev_post : HomotopyCategory.mk
          (uncurryAlg.app (op ⦋0⦌) ((algebraicPrecomposition eL₀ Y).app (op ⦋0⦌) v)) ≅
          HomotopyCategory.mk y :=
        mapIsoHomotopyCategory uncurryAlg ev ≪≫ eqToIso (congrArg HomotopyCategory.mk hw)
      have hv_inv : InvertsLocalizationEdges L_T (algebraicVertexFunctor v) := by
        rw [hKey _ (isAlgebraicMorphismMap_algebraicVertexFunctor v)]
        intro c
        let eval_c := (pre (lift (𝟙 X₀) (SSet.const c) : X₀ ⟶ X₀ ⊗ K)).app Y
        have hHom_c : AreHomotopic
            (algebraicVertexFunctor (eL₀.app (op ⦋0⦌) c) ≫ algebraicVertexFunctor v)
            (lift (𝟙 X₀) (SSet.const c) ≫ (functionSpaceVertexEquiv (X₀ ⊗ K) Y).symm y) := by
          let φ : K ⟶ (algebraicMorphisms X₀ Y : SSet.{w}) :=
            (functionSpaceVertexEquiv K (algebraicMorphisms X₀ Y : SSet.{w})).symm
              ((algebraicPrecomposition eL₀ Y).app (op ⦋0⦌) v)
          have hφ : (algebraicPrecomposition eL₀ Y).app (op ⦋0⦌) v =
              functionSpaceVertexEquiv K _ φ := (Equiv.apply_symm_apply _ _).symm
          have hLHS_v : eval_c.app (op ⦋0⦌)
              (uncurryAlg.app (op ⦋0⦌) ((algebraicPrecomposition eL₀ Y).app (op ⦋0⦌) v)) =
              functionSpaceVertexEquiv X₀ Y
                (algebraicVertexFunctor (eL₀.app (op ⦋0⦌) c) ≫ algebraicVertexFunctor v) := by
            change ((pre (lift (𝟙 X₀) (SSet.const c))).app Y).app (op ⦋0⦌)
              ((ihomUncurry X₀ K Y).app (op ⦋0⦌)
                (((ihom K).map (algebraicMorphisms X₀ Y).ι).app (op ⦋0⦌)
                  ((algebraicPrecomposition eL₀ Y).app (op ⦋0⦌) v))) = _
            rw [hφ, functionSpaceVertexEquiv_post]
            have hUnV : (ihomUncurry X₀ K Y).app (op ⦋0⦌)
                (functionSpaceVertexEquiv K ((ihom X₀).obj Y) (φ ≫ (algebraicMorphisms X₀ Y).ι)) =
                functionSpaceVertexEquiv (X₀ ⊗ K) Y (uncurry (φ ≫ (algebraicMorphisms X₀ Y).ι)) :=
              ihomUncurry_vertex (φ ≫ (algebraicMorphisms X₀ Y).ι)
            change ((pre (lift (𝟙 X₀) (SSet.const c))).app Y).app (op ⦋0⦌)
              ((ihomUncurry X₀ K Y).app (op ⦋0⦌)
                (functionSpaceVertexEquiv K ((ihom X₀).obj Y) (φ ≫ (algebraicMorphisms X₀ Y).ι))) = _
            rw [hUnV, functionSpaceVertexEquiv_pre]
            congr 1
            rw [← algebraicPrecomposition_vertex_eval eL₀ v c]
            apply (functionSpaceVertexEquiv X₀ Y).injective
            have hCur := curry_app_vertex (uncurry (φ ≫ (algebraicMorphisms X₀ Y).ι)) c
            rw [curry_uncurry] at hCur
            rw [← hCur]
            exact (Equiv.apply_symm_apply _ _).symm
          have hRHS_v : eval_c.app (op ⦋0⦌) y =
              functionSpaceVertexEquiv X₀ Y
                (lift (𝟙 X₀) (SSet.const c) ≫ (functionSpaceVertexEquiv (X₀ ⊗ K) Y).symm y) := by
            change ((pre (lift (𝟙 X₀) (SSet.const c))).app Y).app (op ⦋0⦌) y = _
            conv_lhs => rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv (X₀ ⊗ K) Y) y]
            exact functionSpaceVertexEquiv_pre _ _
          rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
            functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
          exact ⟨eqToIso (congrArg HomotopyCategory.mk hLHS_v.symm) ≪≫
            mapIsoHomotopyCategory eval_c ev_post ≪≫
            eqToIso (congrArg HomotopyCategory.mk hRHS_v)⟩
        have hInv_y := (hy c).2
        rw [invertsLocalizationEdges_iff_subset_invertedArrows] at hInv_y ⊢
        intro a ha
        have ha' := hInv_y ha
        rw [mem_invertedArrows_iff_isEquivalenceEdge] at ha' ⊢
        exact (isEquivalenceEdge_iff_of_areHomotopic (hHom_c.comp_left a)).2 ha'
      let z : (algebraicInverting L_T Y : SSet.{w}) _⦋0⦌ :=
        ⟨v.val, (mem_fullSubcategory_obj_zero _ _).2
          ⟨isAlgebraicMorphismMap_algebraicVertexFunctor v, hv_inv⟩⟩
      have hincM_z : incM.app (op ⦋0⦌) z = v := Subtype.ext rfl
      refine ⟨HomotopyCategory.mk z, ⟨?_⟩⟩
      have hMap_z : (incM ≫ algebraicPrecomposition eL₀ Y ≫ uncurryAlg).app (op ⦋0⦌) z =
          uncurryAlg.app (op ⦋0⦌) ((algebraicPrecomposition eL₀ Y).app (op ⦋0⦌) v) := by
        change uncurryAlg.app (op ⦋0⦌)
          ((algebraicPrecomposition eL₀ Y).app (op ⦋0⦌) (incM.app (op ⦋0⦌) z)) = _
        rw [hincM_z]
      exact eqToIso (congrArg HomotopyCategory.mk hMap_z) ≪≫ ev_post

private theorem categoricalEquivalences_algebraicPrecomposition_of_localization
    {K X₀ X M₀ M Y : SSet.{max (u + 1) v}}
    [X₀.Quasicategory] [X.Quasicategory] [M₀.Quasicategory] [M.Quasicategory] [Y.Quasicategory]
    (hX₀ : IsInfinityTopos.{u, v} X₀) (hX : IsInfinityTopos.{u, v} X)
    (hM₀ : IsInfinityTopos.{u, v} M₀) (hM : IsInfinityTopos.{u, v} M)
    (hY : IsInfinityTopos.{u, v} Y)
    {L₀ : X₀ ⟶ X} {R₀ : X ⟶ X₀} (hAdj₀ : IsQuasicategoryLeftAdjoint L₀ R₀)
    (hR₀ : SimplicialMap.IsFullyFaithful R₀) (hLex₀ : IsLeftExact L₀)
    {L_T : M₀ ⟶ M} {R_T : M ⟶ M₀} (hAdj_T : IsQuasicategoryLeftAdjoint L_T R_T)
    (hR_T : SimplicialMap.IsFullyFaithful R_T) (hLex_T : IsLeftExact L_T)
    (eL₀ : K ⟶ (algebraicMorphisms X₀ M₀ : SSet.{max (u + 1) v}))
    (eL : K ⟶ (algebraicMorphisms X M : SSet.{max (u + 1) v}))
    (hPre₀ : SSet.categoricalEquivalences (algebraicPrecomposition eL₀ Y))
    (hUn : AreHomotopic
      (uncurry (eL ≫ (algebraicMorphisms X M).ι ≫ (pre L₀).app M))
      (uncurry (eL₀ ≫ (algebraicMorphisms X₀ M₀).ι) ≫ L_T))
    (hKey : ∀ (g : M₀ ⟶ Y), IsAlgebraicMorphismMap g →
      (InvertsLocalizationEdges L_T g ↔
        ∀ c : K _⦋0⦌, InvertsLocalizationEdges L₀
          (algebraicVertexFunctor (eL₀.app (op ⦋0⦌) c) ≫ g))) :
    SSet.categoricalEquivalences (algebraicPrecomposition eL Y) := by
  let : (algebraicMorphisms M Y : SSet.{max (u + 1) v}).Quasicategory :=
    algebraicMorphisms_quasicategory M Y
  let : (algebraicMorphisms X Y : SSet.{max (u + 1) v}).Quasicategory :=
    algebraicMorphisms_quasicategory X Y
  let : (algebraicInverting L_T Y : SSet.{max (u + 1) v}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (algebraicInverting L₀ Y : SSet.{max (u + 1) v}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : ((ihom K).obj (algebraicMorphisms X Y : SSet.{max (u + 1) v})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj (algebraicInverting L₀ Y : SSet.{max (u + 1) v})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (X₀ ⊗ K)).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let lwInv := levelwiseSub X₀ K Y (fun f ↦ IsAlgebraicMorphismMap f ∧ InvertsLocalizationEdges L₀ f)
  let : (lwInv : SSet.{max (u + 1) v}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨incM, bot, hincM_ι, hbot_ι, hbot_eq⟩ :=
    categoricalEquivalences_bot_of_localization L₀ L_T eL₀ hPre₀ hKey
  let top := algebraicPrecomposition eL Y
  let left := algebraicLocalizationPrecomposition hAdj_T hLex_T Y
  let right : (ihom K).obj (algebraicMorphisms X Y : SSet.{max (u + 1) v}) ⟶
      (lwInv : SSet.{max (u + 1) v}) :=
    (ihom K).map (algebraicLocalizationPrecomposition hAdj₀ hLex₀ Y) ≫
      (curryFullIso X₀ K Y (fun f ↦ IsAlgebraicMorphismMap f ∧ InvertsLocalizationEdges L₀ f)).inv
  have hleft_eq : SSet.categoricalEquivalences left :=
    categoricalEquivalences_algebraicLocalizationPrecomposition hM₀ hM hY hAdj_T hR_T hLex_T
  have hright_eq : SSet.categoricalEquivalences right :=
    SSet.categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_ihom_map
        (categoricalEquivalences_algebraicLocalizationPrecomposition hX₀ hX hY hAdj₀ hR₀ hLex₀))
      (SSet.categoricalEquivalences.of_isIso _)
  have hcomm_ι : AreHomotopic ((top ≫ right) ≫ lwInv.ι) ((left ≫ bot) ≫ lwInv.ι) := by
    have hLHS : (top ≫ right) ≫ lwInv.ι =
        (algebraicMorphisms M Y).ι ≫
          (pre (uncurry (eL ≫ (algebraicMorphisms X M).ι ≫ (pre L₀).app M))).app Y := by
      have hRight_ι : right ≫ lwInv.ι =
          (ihom K).map ((algebraicMorphisms X Y).ι ≫ (pre L₀).app Y) ≫ ihomUncurry X₀ K Y := by
        dsimp only [right]
        rw [Category.assoc]
        have hInv : (curryFullIso X₀ K Y
            (fun f ↦ IsAlgebraicMorphismMap f ∧ InvertsLocalizationEdges L₀ f)).inv ≫ lwInv.ι =
            (ihom K).map (algebraicInverting L₀ Y).ι ≫ ihomUncurry X₀ K Y :=
          curryFullInv_ι X₀ K Y _
        rw [hInv, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
          algebraicLocalizationPrecomposition_ι]
      rw [Category.assoc, hRight_ι]
      exact algebraicPrecomposition_restrict eL Y L₀
    have hRHS : (left ≫ bot) ≫ lwInv.ι =
        (algebraicMorphisms M Y).ι ≫
          (pre (uncurry (eL₀ ≫ (algebraicMorphisms X₀ M₀).ι) ≫ L_T)).app Y := by
      dsimp only [left]
      rw [Category.assoc, hbot_ι]
      have hRestr₀ := algebraicPrecomposition_restrict_id eL₀ (Y := Y)
      rw [← Category.assoc (algebraicLocalizationPrecomposition hAdj_T hLex_T Y), hRestr₀,
        ← Category.assoc, Category.assoc (algebraicLocalizationPrecomposition hAdj_T hLex_T Y),
        hincM_ι, algebraicLocalizationPrecomposition_ι, Category.assoc]
      change (algebraicMorphisms M Y).ι ≫ ((pre L_T).app Y ≫
        (pre (uncurry (eL₀ ≫ (algebraicMorphisms X₀ M₀).ι))).app Y) = _
      rw [← NatTrans.comp_app, ← pre_map]
    rw [hLHS, hRHS]
    exact (areHomotopic_pre_app hUn Y).comp_left (algebraicMorphisms M Y).ι
  have hcomm : AreHomotopic (top ≫ right) (left ≫ bot) :=
    areHomotopic_of_comp_fullSubcategory_ι _ hcomm_ι
  have htop_right : SSet.categoricalEquivalences (top ≫ right) :=
    (categoricalEquivalences_iff_of_areHomotopic' hcomm).2
      (SSet.categoricalEquivalences.comp_mem _ _ hleft_eq hbot_eq)
  exact SSet.categoricalEquivalences.of_postcomp top right hright_eq htop_right

/-! ### Step 6: Main theorem (HTT Proposition 6.3.4.9) -/

/-- **HTT Proposition 6.3.4.9.** For every ∞-topos `X` (`IsInfinityTopos.{u, v} X`) and every
small ∞-category `C : SSet.{u}`, there exist an ∞-topos `M = Mor(C, X)` and a functor
`e : ambientSmall.{u, v} C ⟶ geometricMorphisms M X` satisfying the universal property `(∗)`
(`IsToposCotensor.{u, v} e`). -/
theorem exists_toposCotensor (X : SSet.{max (u + 1) v}) [X.Quasicategory]
    (hX : IsInfinityTopos.{u, v} X) (C : SSet.{u}) [C.Quasicategory] :
    ∃ (M : SSet.{max (u + 1) v}) (_ : M.Quasicategory)
      (e : ambientSmall.{u, v} C ⟶ (geometricMorphisms M X : SSet.{max (u + 1) v})),
      IsInfinityTopos.{u, v} M ∧ IsToposCotensor.{u, v} e := by
  -- 1. Present `X` as an accessible left exact localization of `X₀ = P(D)` with `D` finitely complete.
  obtain ⟨D, hD_qc, hD, L₀, R₀, hAdj₀, hR₀, hLex₀, hCont₀⟩ :=
    exists_finiteLimitPresheafLocalization_of_isInfinityTopos hX
  let : D.Quasicategory := hD_qc
  let X₀ := PresheafAmbient.presheaves.{u, v} D
  have hX₀ : IsInfinityTopos.{u, v} X₀ := InfinityToposIsSemitopos.isInfinityTopos_presheaves D
  let : X₀.Quasicategory := hX₀.quasicategory
  -- 2. Find a `u`-small set `S ⊆ invertedArrows L₀` generating `invertedArrows L₀` under strong saturation.
  obtain ⟨S, hSmallS, hSubS, hGenS⟩ :=
    exists_smallGeneratingSet_invertedArrows_of_presheafLocalization hX.admitsSmallColimits
      hAdj₀ hR₀ hCont₀
  let : Small.{u} S := hSmallS
  -- 3. Construct the presheaf cotensor `M₀ = P(D')` with `e₀`, `eL₀`, `p₀`.
  obtain ⟨D', hD'_qc, e₀, eL₀, p₀, hD', hp₀L, hp₀R, hCot₀⟩ :=
    exists_presheafToposCotensor.{u, v} C D hD
  let : D'.Quasicategory := hD'_qc
  let M₀ := PresheafAmbient.presheaves.{u, v} D'
  let K := (ambientSmall.{u, v} C).op
  have hM₀ : IsInfinityTopos.{u, v} M₀ := InfinityToposIsSemitopos.isInfinityTopos_presheaves D'
  let : M₀.Quasicategory := hM₀.quasicategory
  -- 4. Form `S_C = ⋃ c, eL₀(c)(S)` and its pullback-stable strongly saturated closure `T`.
  have hSmallK0 : Small.{u} (K _⦋0⦌) := by
    let eqv : K _⦋0⦌ ≃ C _⦋0⦌ :=
      { toFun := fun k ↦ (SSet.opObjEquiv k).down.down
        invFun := fun c ↦ SSet.opObjEquiv.symm (ULift.up (ULift.up c))
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact small_of_injective eqv.injective
  let S_C : Set ((Δ[1] : SSet.{max (u + 1) v}) ⟶ M₀) :=
    Set.range fun p : K _⦋0⦌ × S ↦ p.2.1 ≫ algebraicVertexFunctor (eL₀.app (op ⦋0⦌) p.1)
  have hSmallSC : Small.{u} S_C := small_range _
  let T : Set ((Δ[1] : SSet.{max (u + 1) v}) ⟶ M₀) :=
    PullbackStableSaturation.pullbackStableClosure.{max (u + 1) v, u} S_C
  -- By HTT Proposition 6.2.1.2, `T` is generated as a strongly saturated class by a `u`-small set `T₀`.
  obtain ⟨T₀, hSmallT₀, -, hT₀Clos⟩ :=
    PullbackStableSaturation.isSmallGeneratedStronglySaturated_pullbackStableClosure
      (PresheafPresentabilityUniversal.isPresentableQuasicategory_ambientPresheaves D')
      (presheaves_hasSmallUniversalColimits D')
      (hasPullbacksCommutingWithFilteredColimits_presheaves D') S_C
  let : Small.{u} T₀ := hSmallT₀
  -- 5. Localize `M₀` at `T₀` using HTT Proposition 5.5.4.15 and Proposition 6.2.1.1.
  let M : SSet.{max (u + 1) v} := (LocalEquivalences.localSubcategory T₀).toSSet
  let R_T : M ⟶ M₀ := (LocalEquivalences.localSubcategory T₀).ι
  let : M.Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨-, -, L_T, hAdj_T, -, κ, hContR_T, hInv_T⟩ :=
    LocalEquivalences.exists_smallSetLocalization (S := T₀)
      (PresheafPresentabilityUniversal.isPresentableQuasicategory_ambientPresheaves D')
  have hR_T_ff : SimplicialMap.IsFullyFaithful R_T := isFullyFaithful_fullSubcategory_ι _
  have hInvEq_T : invertedArrows L_T = T := by
    ext f
    rw [mem_invertedArrows_iff_isEquivalenceEdge, ← (hInv_T f).2, hT₀Clos]
  have hLex_T : IsLeftExact L_T :=
    (isLeftExact_iff_isPullbackStable_invertedArrows L_T
      (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hM₀.admitsFiniteColimits_op)
      ⟨R_T, hAdj_T, hR_T_ff⟩).2
      (hInvEq_T.symm ▸ PullbackStableSaturation.isPullbackStableArrowClass_pullbackStableClosure S_C)
  have hCont_T : IsKappaContinuousOfSize (L_T ≫ R_T) κ :=
    { sourceQuasicategory := inferInstance
      targetQuasicategory := inferInstance
      isRegular := hContR_T.domain.isRegular
      exists_colimit := fun _ d ↦ presheaves_admitsSmallColimits D' d
      preserves_colimit := fun hK c hc ↦ by
        rw [← Category.assoc]
        exact hContR_T.preserves_colimit hK _ (hAdj_T.isColimitDiagram_comp c hc) }
  have hM : IsInfinityTopos.{u, v} M :=
    ⟨D', inferInstance, L_T, R_T, hAdj_T, hR_T_ff, hLex_T, κ, hCont_T⟩
  -- 6. Construct `eL : K ⟶ algebraicMorphisms X M` by lifting `eL₀ ≫ post(L_T)` along `pre L₀`.
  let : (algebraicMorphisms X M : SSet.{max (u + 1) v}).Quasicategory :=
    algebraicMorphisms_quasicategory X M
  let : (algebraicInverting L₀ M : SSet.{max (u + 1) v}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : ((ihom X₀).obj M).Quasicategory := functorSimplicialSet_quasicategory _ _
  let g₀ : K ⟶ (algebraicInverting L₀ M : SSet.{max (u + 1) v}) :=
    Subcomplex.lift (eL₀ ≫ (algebraicMorphisms X₀ M₀).ι ≫ (ihom X₀).map L_T)
      (range_le_fullSubcategory_of_vertices _ _ fun c ↦ by
        have hc_alg : IsAlgebraicMorphismMap (algebraicVertexFunctor (eL₀.app (op ⦋0⦌) c)) :=
          isAlgebraicMorphismMap_algebraicVertexFunctor _
        have hval : (eL₀ ≫ (algebraicMorphisms X₀ M₀).ι ≫ (ihom X₀).map L_T).app (op ⦋0⦌) c =
            functionSpaceVertexEquiv X₀ M (algebraicVertexFunctor (eL₀.app (op ⦋0⦌) c) ≫ L_T) := by
          change ((ihom X₀).map L_T).app (op ⦋0⦌) (eL₀.app (op ⦋0⦌) c).val = _
          rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv X₀ M₀) (eL₀.app (op ⦋0⦌) c).val,
            functionSpaceVertexEquiv_post]
          rfl
        change IsAlgebraicMorphismMap ((functionSpaceVertexEquiv X₀ M).symm
            ((eL₀ ≫ (algebraicMorphisms X₀ M₀).ι ≫ (ihom X₀).map L_T).app (op ⦋0⦌) c)) ∧
          InvertsLocalizationEdges L₀ ((functionSpaceVertexEquiv X₀ M).symm
            ((eL₀ ≫ (algebraicMorphisms X₀ M₀).ι ≫ (ihom X₀).map L_T).app (op ⦋0⦌) c))
        rw [hval, Equiv.symm_apply_apply]
        have hcomp_alg : IsAlgebraicMorphismMap
            (algebraicVertexFunctor (eL₀.app (op ⦋0⦌) c) ≫ L_T) :=
          IsAlgebraicMorphismMap.comp hc_alg ⟨⟨R_T, hAdj_T⟩, hLex_T⟩
        refine ⟨hcomp_alg, (invertsLocalizationEdges_iff_subset_invertedArrows _ _).2 fun f hf ↦ ?_⟩
        rw [mem_invertedArrows_iff_isEquivalenceEdge]
        obtain ⟨G_c, hAdj_c⟩ := hcomp_alg.1
        refine hGenS hM.admitsSmallColimits _ (fun _ hcol ↦ hAdj_c.isColimitDiagram_comp _ hcol)
          (fun s hs ↦ ?_) f hf
        rw [← Category.assoc]
        have hSC_mem : s ≫ algebraicVertexFunctor (eL₀.app (op ⦋0⦌) c) ∈ T :=
          PullbackStableSaturation.subset_pullbackStableClosure S_C ⟨(c, ⟨s, hs⟩), rfl⟩
        rw [← hInvEq_T, mem_invertedArrows_iff_isEquivalenceEdge] at hSC_mem
        exact hSC_mem)
  have hg₀_ι : g₀ ≫ (algebraicInverting L₀ M).ι =
      eL₀ ≫ (algebraicMorphisms X₀ M₀).ι ≫ (ihom X₀).map L_T := Subcomplex.lift_ι _ _
  obtain ⟨ψ, -, hψ_right⟩ := exists_homotopyInverse
    (categoricalEquivalences_algebraicLocalizationPrecomposition hX₀ hX hM hAdj₀ hR₀ hLex₀)
  let eL : K ⟶ (algebraicMorphisms X M : SSet.{max (u + 1) v}) := g₀ ≫ ψ
  have heL_pre : AreHomotopic (eL ≫ (algebraicMorphisms X M).ι ≫ (pre L₀).app M)
      ((eL₀ ≫ (algebraicMorphisms X₀ M₀).ι) ≫ (ihom X₀).map L_T) := by
    have h1 : eL ≫ (algebraicMorphisms X M).ι ≫ (pre L₀).app M =
        (g₀ ≫ (ψ ≫ algebraicLocalizationPrecomposition hAdj₀ hLex₀ M)) ≫
          (algebraicInverting L₀ M).ι := by
      rw [← algebraicLocalizationPrecomposition_ι hAdj₀ hLex₀ M]
      simp only [eL, Category.assoc]
    have h2 : (g₀ ≫ 𝟙 _) ≫ (algebraicInverting L₀ M).ι =
        (eL₀ ≫ (algebraicMorphisms X₀ M₀).ι) ≫ (ihom X₀).map L_T := by
      rw [Category.comp_id, hg₀_ι, Category.assoc]
    rw [h1, ← h2]
    exact (hψ_right.comp_left g₀).comp_right (algebraicInverting L₀ M).ι
  have hUn : AreHomotopic
      (uncurry (eL ≫ (algebraicMorphisms X M).ι ≫ (pre L₀).app M))
      (uncurry (eL₀ ≫ (algebraicMorphisms X₀ M₀).ι) ≫ L_T) := by
    have h := areHomotopic_uncurry heL_pre
    rwa [uncurry_natural_right] at h
  -- 7. Pair `eL` with `e : ambientSmall C ⟶ geometricMorphisms M X` and verify `IsToposCotensor e`.
  obtain ⟨e, p, hpL, hpR⟩ := exists_paired_of_algebraic eL
  refine ⟨M, inferInstance, e, hM, ?_⟩
  rw [isToposCotensor_iff_algebraicPrecomposition e eL p hpL hpR]
  intro Y _ hY
  have hPre₀ : SSet.categoricalEquivalences (algebraicPrecomposition eL₀ Y) :=
    ((isToposCotensor_iff_algebraicPrecomposition e₀ eL₀ p₀ hp₀L hp₀R).1 hCot₀) Y hY
  refine categoricalEquivalences_algebraicPrecomposition_of_localization
    hX₀ hX hM₀ hM hY hAdj₀ hR₀ hLex₀ hAdj_T hR_T_ff hLex_T eL₀ eL hPre₀ hUn ?_
  intro g hg
  rw [invertsLocalizationEdges_iff_subset_invertedArrows, hInvEq_T]
  constructor
  · intro hTg c
    rw [invertsLocalizationEdges_iff_subset_invertedArrows]
    intro f hf
    rw [mem_invertedArrows_iff_isEquivalenceEdge]
    have hcomp_alg : IsAlgebraicMorphismMap
        (algebraicVertexFunctor (eL₀.app (op ⦋0⦌) c) ≫ g) :=
      IsAlgebraicMorphismMap.comp (isAlgebraicMorphismMap_algebraicVertexFunctor _) hg
    obtain ⟨G_c, hAdj_c⟩ := hcomp_alg.1
    refine hGenS hY.admitsSmallColimits _ (fun _ hcol ↦ hAdj_c.isColimitDiagram_comp _ hcol)
      (fun s hs ↦ ?_) f hf
    rw [← Category.assoc]
    exact (mem_invertedArrows_iff_isEquivalenceEdge g _).1
      (hTg (PullbackStableSaturation.subset_pullbackStableClosure S_C ⟨(c, ⟨s, hs⟩), rfl⟩))
  · intro hAll f hf
    obtain ⟨gR, hgAdj⟩ := hg.1
    have hg_sat : LocalEquivalences.IsStronglySaturated.{max (u + 1) v, u} (invertedArrows g) := by
      have hEq : invertedArrows g = (· ≫ g) ⁻¹' {e | IsEquivalenceEdge e} :=
        Set.ext fun a ↦ mem_invertedArrows_iff_isEquivalenceEdge g a
      rw [hEq]
      exact (LocalEquivalences.isLeast_isStronglySaturated_equivalences
        hY.admitsSmallColimits).1.preimage g hM₀.admitsSmallColimits hY.admitsSmallColimits
        (fun _ hcol ↦ hgAdj.isColimitDiagram_comp _ hcol)
    have hg_pb : IsPullbackStableArrowClass (invertedArrows g) :=
      hg.2.isPullbackStable_invertedArrows
        (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hM₀.admitsFiniteColimits_op)
    refine hf (invertedArrows g) hg_sat hg_pb ?_
    rintro _ ⟨⟨c, ⟨s, hs⟩⟩, rfl⟩
    rw [mem_invertedArrows_iff_isEquivalenceEdge, Category.assoc]
    exact (mem_invertedArrows_iff_isEquivalenceEdge _ s).1
      ((invertsLocalizationEdges_iff_subset_invertedArrows _ _).1 (hAll c) (hSubS hs))

/-- **HTT Proposition 6.3.4.9.** The ∞-category of ∞-topoi is cotensored over small ∞-categories. -/
theorem toposCotensorStatement : ToposCotensorStatement.{u, v} :=
  fun X _ hX C _ ↦ exists_toposCotensor.{u, v} X hX C

end

end ToposCotensorExistence

end HigherToposTheory

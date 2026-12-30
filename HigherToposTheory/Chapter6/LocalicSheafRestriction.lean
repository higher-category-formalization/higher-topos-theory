module

public import HigherToposTheory.Chapter6.LocalicLeftRestrictionInputs
public import HigherToposTheory.Chapter6.LocalicTopologicalLocalizations
public import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesTopologicalLocalization

import all HigherToposTheory.Chapter5.AccessibleLocalizationGenerators
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.PresheafColimitAdjunction
import all HigherToposTheory.Chapter5.StronglySaturatedUniverseLift
import all HigherToposTheory.Chapter6.InfinityToposDescentAmbient
import all HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion
import all HigherToposTheory.Chapter6.NTopoi
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.SmallSetLocalityTransfer
import HigherToposTheory.Chapter5.StronglySaturatedPreimages
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.ClassifyingObjects
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.SlicePullbackComparison
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter6.TopologicalLocalizations
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison
import HigherToposTheory.Chapter6.TopologicalLocalizations.TopologicalClassCorrespondence
import HigherToposTheory.Chapter6.TruncationConnectivityDescent

/-!
# HTT Lemma 6.4.5.6 and topological localizations of presheaves on `n`-categories

Let `C` be a small `n`-category which admits finite limits and let `L : 𝒫(C) ⟶ X` be a
topological localization (in any ambient universe `max (u + 1) v`). Then:

1. `X` is an ∞-topos (`isInfinityTopos_of_isTopologicalLocalization_presheaves`, via HTT
   Corollary 6.2.1.6 `isAccessibleOfSize_and_isLeftExact_of_isTopologicalLocalization`).
2. `X` is an `n`-localic ∞-topos (`isLocalic_of_isTopologicalLocalization_presheaves`): for every
   ∞-topos `Y`, restriction to `(n - 1)`-truncated objects
   `Fun_*(Y, X) ⟶ Fun_*(τ≤n-1 Y, τ≤n-1 X)` is a categorical equivalence.

In particular, for any Grothendieck topology `J` on `C`, `Shv(C)` is `n`-localic
(`isLocalic_siteSheaves`, `isLocalic_sheavesOnSite`), which is
[HTT Lemma 6.4.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=673).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalEquivalences
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Small edge/arrow helpers -/

private theorem isIso_homMk_iff_of_edge_eq_local {X : SSet.{w}} {a b a' b' : X _⦋0⦌}
    {e : Edge a b} {e' : Edge a' b'} (h : e.edge = e'.edge) :
    IsIso (HomotopyCategory.homMk e) ↔ IsIso (HomotopyCategory.homMk e') := by
  obtain rfl : a = a' := by rw [← e.src_eq, h, e'.src_eq]
  obtain rfl : b = b' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  rw [Edge.ext h]

private theorem isEquivalenceEdge_iff_edgeOf_local {X : SSet.{w}} [X.Quasicategory]
    (m : (Δ[1] : SSet.{w}) ⟶ X) :
    IsEquivalenceEdge m ↔ IsIso (HomotopyCategory.homMk (edgeOfSimplicialMap m)) :=
  isIso_homMk_iff_of_edge_eq_local rfl

private theorem yonedaEquiv_stdSimplex_δ (i : Fin 2) :
    SSet.yonedaEquiv (stdSimplex.δ.{w} i) = stdSimplex.obj₀Equiv.symm i.rev := by
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  fin_cases i <;> rfl

private theorem edgeOfArrowVertex_eq_arrowVertexEquiv_local {X : SSet.{w}}
    (v : ((ihom (Δ[1] : SSet.{w})).obj X) _⦋0⦌) :
    edgeOfArrowVertex v = arrowVertexEquiv X v := by
  rw [← arrowVertex_edgeOfArrowVertex v]
  exact ((arrowVertexEquiv X).apply_symm_apply _).symm

private theorem edgeSource_eq_δ_one {X : SSet.{w}} (m : (Δ[1] : SSet.{w}) ⟶ X) :
    edgeSource m = X.δ 1 (SSet.yonedaEquiv m) := by
  have h : (stdSimplex.δ (1 : Fin 2) ≫ m) = SSet.const (edgeSource m) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, yonedaEquiv_stdSimplex_δ]
    rfl
  have h2 := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp] at h2
  exact h2.symm

private theorem edgeTarget_eq_δ_zero {X : SSet.{w}} (m : (Δ[1] : SSet.{w}) ⟶ X) :
    edgeTarget m = X.δ 0 (SSet.yonedaEquiv m) := by
  have h : (stdSimplex.δ (0 : Fin 2) ≫ m) = SSet.const (edgeTarget m) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, yonedaEquiv_stdSimplex_δ]
    rfl
  have h2 := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp] at h2
  exact h2.symm

private theorem edgeSource_arrowEndpoint_one {B : SSet.{w}}
    (s : (Δ[1] : SSet.{w}) ⟶ (ihom (Δ[1] : SSet.{w})).obj B) :
    edgeSource (s ≫ arrowEndpoint B 1) =
      edgeTarget (arrowVertexEquiv B (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ s))) := by
  have h1 : edgeSource (s ≫ arrowEndpoint B 1) =
      (arrowEndpoint B 1).app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ s)) := by
    change ((s ≫ arrowEndpoint B 1).app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [NatTrans.comp_app_apply, SSet.yonedaEquiv_comp, yonedaEquiv_stdSimplex_δ]
    rfl
  rw [h1]
  have h2 : ∀ v : ((ihom (Δ[1] : SSet.{w})).obj B) _⦋0⦌,
      (arrowEndpoint B 1).app (op ⦋0⦌) v = edgeTarget (arrowVertexEquiv B v) := fun v ↦ by
    obtain ⟨m, rfl⟩ := (arrowVertexEquiv B).symm.surjective v
    rw [Equiv.apply_symm_apply]
    change (SSet.yonedaEquiv.symm ((arrowVertexEquiv B).symm m) ≫ arrowEndpoint B 1).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = edgeTarget m
    rw [show SSet.yonedaEquiv.symm ((arrowVertexEquiv B).symm m) = curry (fst (Δ[1] : SSet.{w}) Δ[0] ≫ m) by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl]
    rw [curry_arrowEndpoint]
    change (stdSimplex.δ (0 : Fin 2) ≫ m).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = edgeTarget m
    rfl
  exact h2 _

/-! ### Topological localizations of presheaves are ∞-topoi -/

/-- Every topological localization of `𝒫(C)` (in any ambient universe `max (u + 1) v`) is an
∞-topos (via HTT Corollary 6.2.1.6). -/
theorem isInfinityTopos_of_isTopologicalLocalization_presheaves {C : SSet.{u}} [C.Quasicategory]
    {X : SSet.{max (u + 1) v}} [X.Quasicategory]
    {L : PresheafAmbient.presheaves.{u, v} C ⟶ X}
    (hL : IsTopologicalLocalization.{max (u + 1) v, u} L) :
    IsInfinityTopos.{u, v} X := by
  have hPtop := isInfinityTopos_presheaves'.{u, v} C
  let : (PresheafAmbient.presheaves.{u, v} C).Quasicategory := hPtop.quasicategory_ambient
  obtain ⟨κ₀, hAcc⟩ := InfinityToposIsSemitopos.isKappaAccessibleQuasicategory_of_isInfinityTopos hPtop
  have hFin := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
    (PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, v} C)
  obtain ⟨hLex, G, hAdj, hG, κ, -, hLG⟩ :=
    isAccessibleOfSize_and_isLeftExact_of_isTopologicalLocalization L hAcc
      (admitsSmallColimits_presheaves C) hFin hPtop.hasSmallUniversalColimits_anyUniverse hL
  exact ⟨C, inferInstance, L, G, hAdj, hG, hLex, κ, hLG⟩

/-! ### Yoneda-density pullback detection in `PresheafAmbient.presheaves` -/

private theorem liftArrowFamily_eq_liftArrows {B : SSet.{u}}
    (s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj B) :
    liftArrowFamily.{u, v} s =
      (uliftStdIso.{u, v} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v, u}).map s ≫
        IndAmbient.liftArrows.{u, v} B := rfl

private theorem isLimitDiagram_arrowCoherentSquare_liftArrowFamily {B : SSet.{u}} [B.Quasicategory]
    (s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj B)
    (hs : IsLimitDiagram (arrowCoherentSquare s)) :
    let : ((SSet.uliftFunctor.{v, u}).obj B).Quasicategory :=
      (quasicategory_ulift_iff B).2 inferInstance
    IsLimitDiagram (arrowCoherentSquare (liftArrowFamily.{u, v} s)) := by
  let : ((SSet.uliftFunctor.{v, u}).obj B).Quasicategory :=
    (quasicategory_ulift_iff B).2 inferInstance
  rw [← isCartesianEdge_arrowTarget_iff_isLimitDiagram, liftArrowFamily_eq_liftArrows]
  exact (ulift_isCartesianEdge_arrowTarget_iff s).2
    ((isCartesianEdge_arrowTarget_iff_isLimitDiagram s).2 hs)

private theorem arrowVertexEquiv_δ_liftArrowFamily {B : SSet.{u}}
    (s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj B) (i : Fin 2) :
    arrowVertexEquiv ((SSet.uliftFunctor.{v, u}).obj B)
        (SSet.yonedaEquiv (stdSimplex.δ i ≫ liftArrowFamily.{u, v} s)) =
      uliftStdMapEquiv.{u, v} ⦋1⦌ B
        (arrowVertexEquiv B (SSet.yonedaEquiv (stdSimplex.δ i ≫ s))) := by
  rw [← edgeOfArrowVertex_eq_arrowVertexEquiv_local, ← edgeOfArrowVertex_eq_arrowVertexEquiv_local]
  have h1 : SSet.yonedaEquiv (stdSimplex.δ i ≫ liftArrowFamily.{u, v} s) =
      (liftArrowFamily.{u, v} s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i.rev) := by
    rw [SSet.yonedaEquiv_comp, yonedaEquiv_stdSimplex_δ]
  have h2 : SSet.yonedaEquiv (stdSimplex.δ i ≫ s) =
      s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i.rev) := by
    rw [SSet.yonedaEquiv_comp, yonedaEquiv_stdSimplex_δ]
  rw [h1, h2, ← edge_liftedStdExp]
  rfl

private theorem edgeSource_liftArrowFamily_target {B : SSet.{u}}
    (s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj B) :
    edgeSource (liftArrowFamily.{u, v} s ≫ arrowEndpoint ((SSet.uliftFunctor.{v, u}).obj B) 1) =
      ULift.up (edgeSource (s ≫ arrowEndpoint B 1)) := by
  rw [edgeSource_arrowEndpoint_one, edgeSource_arrowEndpoint_one,
    arrowVertexEquiv_δ_liftArrowFamily]
  rfl

/-- **Yoneda-density pullback detection for strongly saturated classes in
`PresheafAmbient.presheaves.{u, v} C`.** -/
theorem mem_of_pullback_representables_ambient {C : SSet.{u}}
    {W : Set ((Δ[1] : SSet.{max (u + 1) v}) ⟶ PresheafAmbient.presheaves.{u, v} C)}
    (hW : IsStronglySaturated.{max (u + 1) v, u} W)
    (f : (Δ[1] : SSet.{max (u + 1) v}) ⟶ PresheafAmbient.presheaves.{u, v} C)
    (hpb : ∀ (c : (PresheafAmbient.ambientLift.{u, v}.obj
        ((SSet.uliftFunctor.{u + 1, u}).obj C)) _⦋0⦌)
      (s : (Δ[1] : SSet.{max (u + 1) v}) ⟶
        (ihom (Δ[1] : SSet.{max (u + 1) v})).obj (PresheafAmbient.presheaves.{u, v} C)),
      IsLimitDiagram (arrowCoherentSquare s) →
      arrowVertexEquiv (PresheafAmbient.presheaves.{u, v} C)
        (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ s)) = f →
      edgeSource (s ≫ arrowEndpoint (PresheafAmbient.presheaves.{u, v} C) 1) =
        (PresheafAmbient.yoneda.{u, v} C).app (op ⦋0⦌) c →
      arrowVertexEquiv (PresheafAmbient.presheaves.{u, v} C)
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ s)) ∈ W) :
    f ∈ W := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let f₀ : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C :=
    (uliftStdMapEquiv.{u + 1, v} ⦋1⦌ (presheaves C)).symm f
  have hf₀ : uliftStdMapEquiv.{u + 1, v} ⦋1⦌ (presheaves C) f₀ = f :=
    Equiv.apply_symm_apply _ f
  rw [← hf₀]
  have hW₀ : IsStronglySaturated.{u + 1, u}
      {g | uliftStdMapEquiv.{u + 1, v} ⦋1⦌ (presheaves C) g ∈ W} :=
    hW.of_uliftFunctor
  refine mem_of_pullback_representables hW₀ f₀ fun c s hs h0 hsrc ↦ ?_
  have hlim : IsLimitDiagram (arrowCoherentSquare (liftArrowFamily.{u + 1, v} s)) :=
    isLimitDiagram_arrowCoherentSquare_liftArrowFamily s hs
  have h0' : arrowVertexEquiv (PresheafAmbient.presheaves.{u, v} C)
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ liftArrowFamily.{u + 1, v} s)) = f := by
    change arrowVertexEquiv ((SSet.uliftFunctor.{v, u + 1}).obj (presheaves C))
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ liftArrowFamily.{u + 1, v} s)) = f
    rw [arrowVertexEquiv_δ_liftArrowFamily, h0, hf₀]
  have hsrc' : edgeSource (liftArrowFamily.{u + 1, v} s ≫
        arrowEndpoint (PresheafAmbient.presheaves.{u, v} C) 1) =
      (PresheafAmbient.yoneda.{u, v} C).app (op ⦋0⦌) (ULift.up (ULift.up c)) := by
    change edgeSource (liftArrowFamily.{u + 1, v} s ≫
      arrowEndpoint ((SSet.uliftFunctor.{v, u + 1}).obj (presheaves C)) 1) = _
    rw [edgeSource_liftArrowFamily_target, hsrc]
    rfl
  have hmem := hpb (ULift.up (ULift.up c)) (liftArrowFamily.{u + 1, v} s) hlim h0' hsrc'
  change arrowVertexEquiv ((SSet.uliftFunctor.{v, u + 1}).obj (presheaves C))
    (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ liftArrowFamily.{u + 1, v} s)) ∈ W at hmem
  rwa [arrowVertexEquiv_δ_liftArrowFamily] at hmem

/-! ### Detecting equivalences and lifting geometric morphisms along a localization -/

private theorem isFullyFaithful_comp_localic {A B D : SSet.{w}} {f : A ⟶ B} {g : B ⟶ D}
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hf hg ⊢
  intro x y
  let : IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl) := hf x y
  let : IsIso (homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) :=
    hg _ _
  change IsIso (homotopyHomMap (f ≫ g) (x := x) (y := y) rfl rfl)
  rw [← homotopyHomMap_comp f g _ rfl (x := x) (y := y) rfl rfl rfl rfl rfl rfl]
  infer_instance

private theorem isFullyFaithful_of_comp_localic {A B D : SSet.{w}} {f : A ⟶ B} {g : B ⟶ D}
    (hfg : SimplicialMap.IsFullyFaithful (f ≫ g)) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful f := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hfg hg ⊢
  intro x y
  change IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl)
  let : IsIso (homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) :=
    hg _ _
  have h : IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl ≫
      homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) := by
    rw [homotopyHomMap_comp f g _ rfl (x := x) (y := y) rfl rfl rfl rfl rfl rfl]
    exact hfg x y
  exact (isIso_comp_right_iff _ _).1 h

/-- Yoneda criterion in a quasicategory: if both the source and target of an arrow `m` are
`{m}`-local, then `m` is an equivalence edge. -/
private theorem isEquivalenceEdge_of_isLocal_endpoints {Y : SSet.{w}} [Y.Quasicategory]
    {m : (Δ[1] : SSet.{w}) ⟶ Y}
    (hsrc : IsLocal {m} (edgeSource m)) (htgt : IsLocal {m} (edgeTarget m)) :
    IsEquivalenceEdge m := by
  let e := edgeOfSimplicialMap m
  have ha : IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
      (eEdge e) (eVertex Y (edgeSource m))) :=
    (representedEdge_iff (edgeSource m) m e rfl).1 (hsrc m rfl)
  have hb : IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
      (eEdge e) (eVertex Y (edgeTarget m))) :=
    (representedEdge_iff (edgeTarget m) m e rfl).1 (htgt m rfl)
  have hIso : IsIso (eEdge e) := isIso_of_preHom (eEdge e)
  exact (isEquivalenceEdge_iff_edgeOf_local m).2 ((isIso_eEdge_iff e).1 hIso)

private theorem ι₀_whiskerRight_eq {A B : SSet.{w}} (g : A ⟶ B) :
    SSet.ι₀ ≫ g ▷ (Δ[1] : SSet.{w}) = g ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.ι₀]
  · simp [SSet.ι₀, SSet.comp_const]

private theorem ι₁_whiskerRight_eq {A B : SSet.{w}} (g : A ⟶ B) :
    SSet.ι₁ ≫ g ▷ (Δ[1] : SSet.{w}) = g ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.ι₁]
  · simp [SSet.ι₁, SSet.comp_const]

private theorem unit_component_eq {P X : SSet.{w}} {L : P ⟶ X} {R : X ⟶ P}
    (η : AdjunctionUnitTransformation L R) (z : P _⦋0⦌) :
    lift (SSet.const z) (𝟙 (Δ[1] : SSet.{w})) ≫ η.h =
      SSet.yonedaEquiv.symm (η.component z).edge :=
  (η.component_yoneda z).symm

private theorem geometricVertex_val {A B : SSet.{w}} (g : A ⟶ B) (hg : IsGeometricPushforward g) :
    (geometricVertex g hg).val = functionSpaceVertexEquiv A B g := by
  apply (functionSpaceVertexEquiv A B).symm.injective
  rw [Equiv.symm_apply_apply, ← functorOfVertex_eq_functionSpaceVertexEquiv_symm,
    functorOfVertex_geometricVertex]

/-- For a left exact localization `L : P ⟶ X` with fully faithful right adjoint `R : X ⟶ P`, if a
geometric pushforward `g : Y ⟶ P` has left adjoint `f : P ⟶ Y` inverting `invertedArrows L`, then
`g ≫ L : Y ⟶ X` is a geometric pushforward with `(g ≫ L) ≫ R` homotopic to `g`. -/
private theorem exists_geometricLift_of_inverts {P X Y : SSet.{w}} [P.Quasicategory]
    [X.Quasicategory] [Y.Quasicategory]
    (hX : AdmitsFiniteColimits X.op)
    {L : P ⟶ X} {R : X ⟶ P} (hAdjL : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R)
    {f : P ⟶ Y} {g : Y ⟶ P} (hAdj : IsQuasicategoryLeftAdjoint f g) (hfLex : IsLeftExact f)
    (hInv : invertedArrows L ⊆ invertedArrows f) :
    IsGeometricPushforward (g ≫ L) ∧ AreHomotopic ((g ≫ L) ≫ R) g := by
  -- Every object `g(y)` is `invertedArrows L`-local, hence in the essential image of `L ≫ R`.
  have hgLocal (y : Y _⦋0⦌) : IsLocal (invertedArrows L) (g.app (op ⦋0⦌) y) := by
    rw [SmallSetLocality.isLocal_rightAdjoint_iff hAdj]
    rintro _ ⟨m, hm, rfl⟩
    have hIso : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (m ≫ f)))) :=
      (isIso_homMk_iff_nonempty_invStruct (Edge.mk' (SSet.yonedaEquiv (m ≫ f)))).2 (hInv hm)
    exact isEquivalenceEdge_representedEdge_of_isEquivalenceEdge y
      ((isEquivalenceEdge_iff_edgeOf_local (m ≫ f)).2
        ((isIso_homMk_iff_of_edge_eq_local
          (e := Edge.mk' (SSet.yonedaEquiv (m ≫ f)))
          (e' := edgeOfSimplicialMap (m ≫ f)) rfl).1 hIso))
  have hLocEndo : IsLocalizationEndofunctor (L ≫ R) :=
    ⟨X, inferInstance, L, R, hAdjL, hR, NaturallyEquivalent.refl (L ≫ R)⟩
  have hInvLR : invertedArrows (L ≫ R) = invertedArrows L := by
    ext m
    change Nonempty _ ↔ Nonempty _
    rw [← isIso_homMk_iff_nonempty_invStruct, ← isIso_homMk_iff_nonempty_invStruct]
    have hEq : (Edge.mk' (SSet.yonedaEquiv (m ≫ L ≫ R))).edge =
        ((Edge.mk' (SSet.yonedaEquiv (m ≫ L))).map R).edge := by
      rw [Edge.map_edge, ← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
    rw [isIso_homMk_iff_of_edge_eq_local hEq, ← mapHomotopyCategory_map_homMk]
    obtain ⟨ff⟩ := hR.ordinary
    let := ff.full; let := ff.faithful
    exact ⟨fun _ ↦ isIso_of_reflects_iso _ (mapHomotopyCategory R),
      fun _ ↦ (mapHomotopyCategory R).map_isIso _⟩
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L R).1 hAdjL
  have hηIso_of_local (z : P _⦋0⦌) (hz : IsLocal (invertedArrows L) z) :
      IsIso (SSet.HomotopyCategory.homMk (η.component z)) := by
    have hηm : SSet.yonedaEquiv.symm (η.component z).edge ∈ invertedArrows L :=
      η.component_mem_invertedArrows hη hR z
    have hloc := hz _ hηm
    have hsrc : IsLocal {SSet.yonedaEquiv.symm (η.component z).edge}
        (edgeSource (SSet.yonedaEquiv.symm (η.component z).edge)) := by
      rintro _ rfl
      have hEq : edgeSource (SSet.yonedaEquiv.symm (η.component z).edge) = z := by
        rw [edgeSource_eq_δ_one, Equiv.apply_symm_apply]
        exact (η.component z).src_eq
      rwa [hEq]
    have htgt : IsLocal {SSet.yonedaEquiv.symm (η.component z).edge}
        (edgeTarget (SSet.yonedaEquiv.symm (η.component z).edge)) := by
      rintro _ rfl
      have hEq : edgeTarget (SSet.yonedaEquiv.symm (η.component z).edge) =
          (L ≫ R).app (op ⦋0⦌) z := by
        rw [edgeTarget_eq_δ_zero, Equiv.apply_symm_apply]
        exact (η.component z).tgt_eq
      rw [hEq]
      exact isLocal_invertedArrows_rightAdjoint hAdjL (L.app (op ⦋0⦌) z) _ hηm
    have heq := isEquivalenceEdge_of_isLocal_endpoints hsrc htgt
    have hIso' : IsIso (SSet.HomotopyCategory.homMk
        (edgeOfSimplicialMap (SSet.yonedaEquiv.symm (η.component z).edge))) :=
      (isEquivalenceEdge_iff_edgeOf_local _).1 heq
    exact (isIso_homMk_iff_of_edge_eq_local (Equiv.apply_symm_apply _ _)).1 hIso'
  -- `g ≃ (g ≫ L) ≫ R` via `g ▷ Δ[1] ≫ η.h`.
  have hgLR : AreHomotopic g ((g ≫ L) ≫ R) := by
    refine areHomotopic_of_pointwise_isIso (g ▷ (Δ[1] : SSet.{w}) ≫ η.h) ?_ ?_ fun y ↦ ?_
    · rw [← Category.assoc, ι₀_whiskerRight_eq, Category.assoc, η.h₀, Category.comp_id]
    · rw [← Category.assoc, ι₁_whiskerRight_eq, Category.assoc, η.h₁, Category.assoc]
    · have hEdge : lift (SSet.const y) (𝟙 (Δ[1] : SSet.{w})) ≫ g ▷ (Δ[1] : SSet.{w}) ≫ η.h =
          SSet.yonedaEquiv.symm (η.component (g.app (op ⦋0⦌) y)).edge := by
        rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
        exact unit_component_eq η (g.app (op ⦋0⦌) y)
      have hIso := hηIso_of_local (g.app (op ⦋0⦌) y) (hgLocal y)
      exact (isIso_homMk_iff_of_edge_eq_local (by rw [hEdge, Equiv.apply_symm_apply]; rfl)).2 hIso
  -- Factor `R` and `g` through the full subcategory `E = essentialImageSubcategory (L ≫ R)`.
  let E := essentialImageSubcategory (L ≫ R)
  let : (E : SSet.{w}).Quasicategory := fullSubcategory_quasicategory _
  have hRE : Subcomplex.range R ≤ E := range_le_fullSubcategory_of_vertices _ R fun x ↦ by
    have hε : AreHomotopic (R ≫ L) (𝟙 X) := hAdjL.areHomotopic_counit hR
    have hεx : Nonempty (HomotopyCategory.mk ((L ≫ R).app (op ⦋0⦌) (R.app (op ⦋0⦌) x)) ≅
        HomotopyCategory.mk (R.app (op ⦋0⦌) x)) := by
      obtain ⟨e⟩ := hε.nonempty_iso_app x
      exact ⟨(mapHomotopyCategory R).mapIso e⟩
    exact ⟨HomotopyCategory.mk (R.app (op ⦋0⦌) x), hεx⟩
  let R_E : X ⟶ (E : SSet.{w}) := Subcomplex.lift R hRE
  have hR_E : R_E ≫ E.ι = R := Subcomplex.lift_ι R hRE
  have hgE : Subcomplex.range g ≤ E := range_le_fullSubcategory_of_vertices _ g fun y ↦ by
    have h := hLocEndo.isLocal_invertedArrows_iff (g.app (op ⦋0⦌) y)
    rw [hInvLR] at h
    exact h.1 (hgLocal y)
  let g_E : Y ⟶ (E : SSet.{w}) := Subcomplex.lift g hgE
  have hg_E : g_E ≫ E.ι = g := Subcomplex.lift_ι g hgE
  -- `R_E ⊣ E.ι ≫ L` (both are homotopy inverses).
  have hεX : AreHomotopic (R_E ≫ E.ι ≫ L) (𝟙 X) := by
    rw [← Category.assoc, hR_E]
    exact hAdjL.areHomotopic_counit hR
  have hηE : AreHomotopic ((E.ι ≫ L) ≫ R_E) (𝟙 (E : SSet.{w})) := by
    have hE_LR : AreHomotopic E.ι (E.ι ≫ L ≫ R) := by
      refine areHomotopic_of_pointwise_isIso (E.ι ▷ (Δ[1] : SSet.{w}) ≫ η.h) ?_ ?_ fun e ↦ ?_
      · rw [← Category.assoc, ι₀_whiskerRight_eq, Category.assoc, η.h₀, Category.comp_id]
      · rw [← Category.assoc, ι₁_whiskerRight_eq, Category.assoc, η.h₁]
      · have heLoc : IsLocal (invertedArrows L) e.val := by
          have h := hLocEndo.isLocal_invertedArrows_iff e.val
          rw [hInvLR] at h
          exact h.2 ((mem_fullSubcategory_obj_zero _ _).1 e.property)
        have hEdge : lift (SSet.const e) (𝟙 (Δ[1] : SSet.{w})) ≫ E.ι ▷ (Δ[1] : SSet.{w}) ≫ η.h =
            SSet.yonedaEquiv.symm (η.component e.val).edge := by
          rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
          exact unit_component_eq η e.val
        have hIso := hηIso_of_local e.val heLoc
        exact (isIso_homMk_iff_of_edge_eq_local (by rw [hEdge, Equiv.apply_symm_apply]; rfl)).2 hIso
    have hPost : AreHomotopic (((E.ι ≫ L) ≫ R_E) ≫ E.ι) ((𝟙 (E : SSet.{w})) ≫ E.ι) := by
      rw [Category.id_comp, Category.assoc, hR_E, Category.assoc]
      exact hE_LR.symm
    obtain ⟨ff⟩ := (isFullyFaithful_ihom_map (K := (E : SSet.{w}))
      (isFullyFaithful_fullSubcategory_ι (essentialImageProperty (L ≫ R)))).ordinary
    obtain ⟨iso⟩ := hPost
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at iso
    refine ⟨?_⟩
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    have h1 : (mapHomotopyCategory ((ihom (E : SSet.{w})).map E.ι)).obj
        (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ ((E.ι ≫ L) ≫ R_E))) =
        HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (((E.ι ≫ L) ≫ R_E) ≫ E.ι)) := by
      rw [mapHomotopyCategory_obj_mk, functionSpaceVertexEquiv_post]
    have h2 : (mapHomotopyCategory ((ihom (E : SSet.{w})).map E.ι)).obj
        (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (𝟙 (E : SSet.{w})))) =
        HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (𝟙 (E : SSet.{w}) ≫ E.ι)) := by
      rw [mapHomotopyCategory_obj_mk, functionSpaceVertexEquiv_post]
    exact ff.preimageIso (eqToIso h1 ≪≫ iso ≪≫ eqToIso h2.symm)
  have hAdjRE : IsQuasicategoryLeftAdjoint R_E (E.ι ≫ L) :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id hεX hηE
  -- Restrict `f ⊣ g` to `E` and `⊤_Y ≅ Y`.
  let topY := fullSubcategory Y (⊤ : ObjectProperty Y.HomotopyCategory)
  let : (topY : SSet.{w}).Quasicategory := fullSubcategory_quasicategory _
  have htopIso : IsIso topY.ι := by
    have htop : topY = ⊤ := le_antisymm le_top (fun _ _ _ _ ↦ trivial)
    have key : ∀ S : Y.Subcomplex, S = ⊤ → IsIso S.ι := by
      rintro S rfl
      exact (inferInstance : IsIso (Subcomplex.topIso Y).hom)
    exact key _ htop
  let f_E : (E : SSet.{w}) ⟶ (topY : SSet.{w}) := E.ι ≫ f ≫ inv topY.ι
  let g_E' : (topY : SSet.{w}) ⟶ (E : SSet.{w}) := topY.ι ≫ g_E
  have hAdjE' : IsQuasicategoryLeftAdjoint f_E g_E' :=
    hAdj.restrict_fullSubcategories
      (by
        change (E.ι ≫ f ≫ inv topY.ι) ≫ topY.ι = E.ι ≫ f
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id])
      (by
        change (topY.ι ≫ g_E) ≫ E.ι = topY.ι ≫ g
        rw [Category.assoc, hg_E])
  have hAdjE : IsQuasicategoryLeftAdjoint (E.ι ≫ f) g_E :=
    IsQuasicategoryLeftAdjoint.of_endpointIso hAdjE' (Iso.refl _) (asIso topY.ι).symm
      (by simp [f_E]) (by simp [g_E'])
  have hAdjComp : IsQuasicategoryLeftAdjoint (R_E ≫ E.ι ≫ f) (g_E ≫ E.ι ≫ L) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdjRE hAdjE
  rw [← Category.assoc, hR_E] at hAdjComp
  rw [← Category.assoc, hg_E] at hAdjComp
  have hRlex : IsLeftExact R :=
    (isLeftExact_iff_preservesFiniteLimitDiagrams hX R).2 fun _ _ q hq ↦ hAdjL.isLimitDiagram_comp q hq
  exact ⟨⟨R ≫ f, hAdjComp, hRlex.comp hfLex⟩, hgLR.symm⟩

/-! ### Postcomposition by a geometric pushforward on `Fun_*` -/

/-- Postcomposition with a geometric pushforward `R : X ⟶ P` on `Fun_*(A, -)`. -/
private def geometricPostcompPushforward {A X P : SSet.{w}} (R : X ⟶ P)
    (hR : IsGeometricPushforward R) :
    (geometricMorphisms A X : SSet.{w}) ⟶ (geometricMorphisms A P : SSet.{w}) :=
  Subcomplex.lift ((geometricMorphisms A X).ι ≫ (ihom A).map R) <|
    range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      have hx := isGeometricPushforward_vertex x
      change IsGeometricPushforward ((functionSpaceVertexEquiv A P).symm
        (((ihom A).map R).app (op ⦋0⦌) x.val))
      rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv A X) x.val,
        functionSpaceVertexEquiv_post, Equiv.symm_apply_apply]
      exact hx.comp hR

private theorem geometricPostcompPushforward_ι {A X P : SSet.{w}} (R : X ⟶ P)
    (hR : IsGeometricPushforward R) :
    geometricPostcompPushforward (A := A) R hR ≫ (geometricMorphisms A P).ι =
      (geometricMorphisms A X).ι ≫ (ihom A).map R :=
  Subcomplex.lift_ι _ _

private theorem isFullyFaithful_geometricPostcompPushforward {A X P : SSet.{w}}
    [X.Quasicategory] [P.Quasicategory] (R : X ⟶ P)
    (hR : IsGeometricPushforward R) (hRff : SimplicialMap.IsFullyFaithful R) :
    SimplicialMap.IsFullyFaithful (geometricPostcompPushforward (A := A) R hR) := by
  let : ((ihom A).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom A).obj P).Quasicategory := functorSimplicialSet_quasicategory _ _
  apply isFullyFaithful_of_comp_localic (g := (geometricMorphisms A P).ι)
  · rw [geometricPostcompPushforward_ι]
    exact isFullyFaithful_comp_localic (isFullyFaithful_fullSubcategory_ι _)
      (isFullyFaithful_ihom_map hRff)
  · exact isFullyFaithful_fullSubcategory_ι _

/-! ### Direction `(⇐)` of the presheaf characterization and HTT Lemma 6.4.5.6 -/

/-- **Direction `(⇐)` of the characterization of `n`-localic ∞-topoi (and general form of
HTT Lemma 6.4.5.6).** Let `C` be a small `n`-category admitting finite limits and let
`L : 𝒫(C) ⟶ X` be a topological localization. Then `X` is an `n`-localic ∞-topos. -/
theorem isLocalic_of_isTopologicalLocalization_presheaves {n : ℕ}
    {C : SSet.{u}} [C.Quasicategory] (hC : IsNCategory n C)
    (hCfin : AdmitsFiniteColimits C.op)
    {X : SSet.{max (u + 1) v}} [X.Quasicategory]
    {L : PresheafAmbient.presheaves.{u, v} C ⟶ X}
    (hL : IsTopologicalLocalization.{max (u + 1) v, u} L) :
    IsLocalic.{u, v} n X := by
  have hX : IsInfinityTopos.{u, v} X := isInfinityTopos_of_isTopologicalLocalization_presheaves hL
  refine ⟨hX, fun Y hY ↦ ?_⟩
  let P := PresheafAmbient.presheaves.{u, v} C
  have hPtop := isInfinityTopos_presheaves'.{u, v} C
  let : P.Quasicategory := hPtop.quasicategory_ambient
  let : Y.Quasicategory := hY.quasicategory_ambient
  have hPfin : AdmitsFiniteColimits P.op := PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, v} C
  have hXfin : AdmitsFiniteColimits X.op := hX.admitsFiniteColimits_op
  have hYfin : AdmitsFiniteColimits Y.op := hY.admitsFiniteColimits_op
  let k : ℤ := (n : ℤ) - 1
  obtain ⟨R, hAdjL, hRff⟩ := hL.1
  have hLlex : IsLeftExact L := isLeftExact_of_isTopologicalLocalization L
    (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hPfin) hL
  have hRgeom : IsGeometricPushforward R := ⟨L, hAdjL, hLlex⟩
  let Rk := truncatedObjectsMap R k (hRgeom.isTruncatedObject_map hXfin k)
  have hRkgeom : IsGeometricPushforward Rk := hRgeom.restrict_truncatedObjects hXfin hPfin k
  let : (truncatedObjects k X : SSet.{max (u + 1) v}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects k P : SSet.{max (u + 1) v}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects k Y : SSet.{max (u + 1) v}).Quasicategory := fullSubcategory_quasicategory _
  have hRkff : SimplicialMap.IsFullyFaithful Rk :=
    isFullyFaithful_restrict_fullSubcategories hRff (truncatedObjectsMap_ι R k _)
  let θ := truncationRestriction hYfin hXfin k
  let θ₀ := truncationRestriction hYfin hPfin k
  let i₁ := geometricPostcompPushforward (A := Y) R hRgeom
  let i₂ := geometricPostcompPushforward (A := (truncatedObjects k Y : SSet)) Rk hRkgeom
  have hi₁ : SimplicialMap.IsFullyFaithful i₁ := isFullyFaithful_geometricPostcompPushforward R hRgeom hRff
  have hi₂ : SimplicialMap.IsFullyFaithful i₂ := isFullyFaithful_geometricPostcompPushforward Rk hRkgeom hRkff
  -- Commutative square `θ ≫ i₂ = i₁ ≫ θ₀`.
  have hsq : θ ≫ i₂ = i₁ ≫ θ₀ := by
    apply (cancel_mono ((geometricMorphisms _ _).ι ≫ (ihom _).map (truncatedObjects k P).ι)).1
    calc
      (θ ≫ i₂) ≫ (geometricMorphisms _ _).ι ≫ (ihom _).map (truncatedObjects k P).ι
          = θ ≫ (i₂ ≫ (geometricMorphisms _ _).ι) ≫ (ihom _).map (truncatedObjects k P).ι := by
        simp only [Category.assoc]
      _ = θ ≫ (geometricMorphisms _ _).ι ≫ (ihom _).map (Rk ≫ (truncatedObjects k P).ι) := by
        rw [geometricPostcompPushforward_ι, Category.assoc, ← Functor.map_comp]
      _ = θ ≫ (geometricMorphisms _ _).ι ≫ (ihom _).map ((truncatedObjects k X).ι ≫ R) := by
        rw [truncatedObjectsMap_ι]
      _ = (θ ≫ (geometricMorphisms _ _).ι ≫ (ihom _).map (truncatedObjects k X).ι) ≫
            (ihom _).map R := by
        rw [Functor.map_comp, Category.assoc, Category.assoc]
      _ = (geometricMorphisms Y X).ι ≫ (pre (truncatedObjects k Y).ι).app X ≫
            (ihom _).map R := by
        rw [truncationRestriction_ι_map, Category.assoc]
      _ = (geometricMorphisms Y X).ι ≫ (ihom Y).map R ≫
            (pre (truncatedObjects k Y).ι).app P := by
        rw [(pre (truncatedObjects k Y).ι).naturality R]
      _ = (i₁ ≫ (geometricMorphisms Y P).ι) ≫ (pre (truncatedObjects k Y).ι).app P := by
        rw [geometricPostcompPushforward_ι, Category.assoc]
      _ = (i₁ ≫ θ₀) ≫ (geometricMorphisms _ _).ι ≫ (ihom _).map (truncatedObjects k P).ι := by
        rw [Category.assoc, ← truncationRestriction_ι_map, Category.assoc]
  have hθ₀ : categoricalEquivalences θ₀ :=
    localicRestrictionEquivalence.{u, v} n C hC hCfin Y hY
  have hθ₀Geom := (SimplicialMap.isGeometricEquivalence_iff θ₀).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences θ₀ hθ₀)
  have hθff : SimplicialMap.IsFullyFaithful θ :=
    isFullyFaithful_of_comp_localic (hsq.symm ▸ isFullyFaithful_comp_localic hi₁ hθ₀Geom.1) hi₂
  refine SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
    ((SimplicialMap.isGeometricEquivalence_iff θ).2 ⟨hθff, ⟨fun b ↦ ?_⟩⟩)
  induction b using HomotopyCategory.rec with
  | mk b =>
    -- Lift `i₂(b)` along the equivalence `θ₀` to a geometric pushforward `g : Y ⟶ P`.
    obtain ⟨a₀, ⟨e₀⟩⟩ := hθ₀Geom.2.mem_essImage ((mapHomotopyCategory i₂).obj (HomotopyCategory.mk b))
    induction a₀ using HomotopyCategory.rec with
    | mk a₀ =>
      let g : Y ⟶ P := (functionSpaceVertexEquiv Y P).symm a₀.val
      have hg : IsGeometricPushforward g := isGeometricPushforward_vertex a₀
      obtain ⟨f, hAdj, hfLex⟩ := id hg
      have ha₀Eq : a₀ = geometricVertex g hg := by
        apply Subtype.ext
        rw [geometricVertex_val]
        exact (Equiv.apply_symm_apply _ _).symm
      -- On `τ≤k Y`, `g` agrees up to isomorphism with `b ≫ R`, so `g(y)` is `invertedArrows L`-local.
      have hgLocal_trunc (y : Y _⦋0⦌) (hy : IsTruncatedObject k y) :
          IsLocal (invertedArrows L) (g.app (op ⦋0⦌) y) := by
        let y' : (truncatedObjects k Y : SSet) _⦋0⦌ := ⟨y, (mem_fullSubcategory_obj_zero _ _).2 hy⟩
        let bFun : (truncatedObjects k Y : SSet) ⟶ (truncatedObjects k X : SSet) :=
          (functionSpaceVertexEquiv _ _).symm b.val
        have he_ihom : HomotopyCategory.mk (functionSpaceVertexEquiv _ _
              (truncatedObjectsMap g k (hg.isTruncatedObject_map hYfin k) ≫
                (truncatedObjects k P).ι)) ≅
            HomotopyCategory.mk (functionSpaceVertexEquiv _ _
              ((bFun ≫ Rk) ≫ (truncatedObjects k P).ι)) := by
          have h1 : ((geometricMorphisms _ _).ι ≫ (ihom _).map (truncatedObjects k P).ι).app
              (op ⦋0⦌) (θ₀.app (op ⦋0⦌) a₀) =
              functionSpaceVertexEquiv _ _ (truncatedObjectsMap g k
                (hg.isTruncatedObject_map hYfin k) ≫ (truncatedObjects k P).ι) := by
            rw [ha₀Eq, NatTrans.comp_app_apply, truncationRestriction_vertex]
            change ((ihom _).map (truncatedObjects k P).ι).app (op ⦋0⦌)
              (geometricVertex (truncatedObjectsMap g k (hg.isTruncatedObject_map hYfin k)) _).val = _
            rw [geometricVertex_val, functionSpaceVertexEquiv_post]
          have h2 : ((geometricMorphisms _ _).ι ≫ (ihom _).map (truncatedObjects k P).ι).app
              (op ⦋0⦌) (i₂.app (op ⦋0⦌) b) =
              functionSpaceVertexEquiv _ _ ((bFun ≫ Rk) ≫ (truncatedObjects k P).ι) := by
            rw [NatTrans.comp_app_apply, ← NatTrans.comp_app_apply i₂,
              geometricPostcompPushforward_ι, NatTrans.comp_app_apply]
            change ((ihom _).map (truncatedObjects k P).ι).app (op ⦋0⦌)
              (((ihom _).map Rk).app (op ⦋0⦌) b.val) = _
            rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv _ _) b.val,
              functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_post]
          have eMap := (mapHomotopyCategory ((geometricMorphisms _ _).ι ≫
            (ihom _).map (truncatedObjects k P).ι)).mapIso e₀
          rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk] at eMap
          exact eqToIso (congrArg HomotopyCategory.mk h1.symm) ≪≫
            eqToIso (mapHomotopyCategory_obj_mk _ _).symm ≪≫ eMap ≪≫
            eqToIso (mapHomotopyCategory_obj_mk _ _) ≪≫
            eqToIso (congrArg HomotopyCategory.mk h2)
        have hHom : AreHomotopic
            (truncatedObjectsMap g k (hg.isTruncatedObject_map hYfin k) ≫ (truncatedObjects k P).ι)
            ((bFun ≫ Rk) ≫ (truncatedObjects k P).ι) := by
          refine ⟨?_⟩
          rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
            functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
          exact he_ihom
        obtain ⟨ey⟩ := hHom.nonempty_iso_app y'
        have hLHS : (truncatedObjectsMap g k (hg.isTruncatedObject_map hYfin k) ≫
            (truncatedObjects k P).ι).app (op ⦋0⦌) y' = g.app (op ⦋0⦌) y := by
          rw [truncatedObjectsMap_ι]
          rfl
        have hRHS : ((bFun ≫ Rk) ≫ (truncatedObjects k P).ι).app (op ⦋0⦌) y' =
            R.app (op ⦋0⦌) ((bFun.app (op ⦋0⦌) y').val) := by
          rw [Category.assoc, truncatedObjectsMap_ι]
          rfl
        rw [hLHS, hRHS] at ey
        exact isLocal_of_iso ey.symm (isLocal_invertedArrows_rightAdjoint hAdjL _)
      -- Show `invertedArrows L ⊆ invertedArrows f`.
      have hInv : invertedArrows L ⊆ invertedArrows f := by
        have hSatF : IsStronglySaturated.{max (u + 1) v, u} (invertedArrows f) := by
          have hPcol : PresheafAmbient.AdmitsSmallColimits.{u} P := admitsSmallColimits_presheaves C
          have hYcol : PresheafAmbient.AdmitsSmallColimits.{u} Y := hY.admitsSmallColimits
          have hFcol : PresheafAmbient.PreservesSmallColimits.{u} f := fun q hq ↦
            hAdj.isColimitDiagram_comp q hq
          have hEq : invertedArrows f = {m | IsEquivalenceEdge (m ≫ f)} := by
            ext m
            change Nonempty (Edge.mk' (SSet.yonedaEquiv (m ≫ f))).InvStruct ↔
              IsEquivalenceEdge (m ≫ f)
            exact (isIso_homMk_iff_nonempty_invStruct _).symm.trans
              (isIso_homMk_iff_of_edge_eq_local rfl)
          rw [hEq]
          exact isStronglySaturated_equivalenceKernel f hPcol hYcol hFcol
        rw [← hL.2.stronglySaturatedClosure_inter_monomorphisms]
        refine (stronglySaturatedClosure_subset_iff hSatF).2 ?_
        rintro m ⟨hmL, hmMono⟩
        refine mem_of_pullback_representables_ambient hSatF m fun c s hs h0 hsrc ↦ ?_
        let m' := arrowVertexEquiv P (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ s))
        have hm'L : m' ∈ invertedArrows L := hL.2.pullbackStable s hs (h0.symm ▸ hmL)
        have hm'Mono : IsMonomorphism (Edge.mk' (SSet.yonedaEquiv m')) :=
          isPullbackStableArrowClass_monomorphismArrows P s hs (h0.symm ▸ hmMono)
        have hTgtEq : edgeTarget m' = (PresheafAmbient.yoneda.{u, v} C).app (op ⦋0⦌) c := by
          rw [← hsrc, edgeSource_arrowEndpoint_one]
        have hTgtTrunc : IsTruncatedObject k (P.δ 0 (SSet.yonedaEquiv m')) := by
          rw [← edgeTarget_eq_δ_zero, hTgtEq]
          exact isTruncatedObject_yoneda_of_isNCategory hC c
        have hSrcTrunc : IsTruncatedObject k (P.δ 1 (SSet.yonedaEquiv m')) :=
          (isTruncatedObject_source_iff_isTruncatedMorphism hTgtTrunc
            (Edge.mk' (SSet.yonedaEquiv m'))).2 (hm'Mono.mono (by omega))
        have hfSrcTrunc : IsTruncatedObject k (edgeSource (m' ≫ f)) := by
          have hEq : edgeSource (m' ≫ f) = f.app (op ⦋0⦌) (P.δ 1 (SSet.yonedaEquiv m')) := by
            rw [← edgeSource_eq_δ_one]
            rfl
          rw [hEq]
          exact hfLex.isTruncatedObject_map
            (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hPfin K p) k hSrcTrunc
        have hfTgtTrunc : IsTruncatedObject k (edgeTarget (m' ≫ f)) := by
          have hEq : edgeTarget (m' ≫ f) = f.app (op ⦋0⦌) (P.δ 0 (SSet.yonedaEquiv m')) := by
            rw [← edgeTarget_eq_δ_zero]
            rfl
          rw [hEq]
          exact hfLex.isTruncatedObject_map
            (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hPfin K p) k hTgtTrunc
        have hLocalAt (y : Y _⦋0⦌) (hy : IsTruncatedObject k y) : IsLocal {m' ≫ f} y := by
          rintro _ rfl
          have h1 : IsLocal {m'} (g.app (op ⦋0⦌) y) := fun _ hu ↦
            hgLocal_trunc y hy _ (hu ▸ hm'L)
          have h2 := (SmallSetLocality.isLocal_rightAdjoint_iff hAdj {m'} y).1 h1
          exact h2 (m' ≫ f) ⟨m', rfl, rfl⟩
        exact (isIso_homMk_iff_nonempty_invStruct _).1
          (isEquivalenceEdge_of_isLocal_endpoints (hLocalAt _ hfSrcTrunc) (hLocalAt _ hfTgtTrunc))
      -- Lift `g` to `g' = g ≫ L : Y ⟶ X` and deduce `θ(g') ≅ b` by full faithfulness of `i₂`.
      obtain ⟨hg', hg'R⟩ := exists_geometricLift_of_inverts hXfin hAdjL hRff hAdj hfLex hInv
      let a : (geometricMorphisms Y X : SSet) _⦋0⦌ := geometricVertex (g ≫ L) hg'
      have hi₁a : Nonempty (HomotopyCategory.mk (i₁.app (op ⦋0⦌) a) ≅ HomotopyCategory.mk a₀) := by
        obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι
          (fun x ↦ IsGeometricPushforward ((functionSpaceVertexEquiv Y P).symm
            (HomotopyCategory.objEquiv x)))).ordinary
        obtain ⟨e⟩ := hg'R
        rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
          functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at e
        have h1 : (geometricMorphisms Y P).ι.app (op ⦋0⦌) (i₁.app (op ⦋0⦌) a) =
            functionSpaceVertexEquiv Y P ((g ≫ L) ≫ R) := by
          rw [← NatTrans.comp_app_apply, geometricPostcompPushforward_ι]
          change ((ihom Y).map R).app (op ⦋0⦌) (geometricVertex (g ≫ L) hg').val = _
          rw [geometricVertex_val, functionSpaceVertexEquiv_post]
        have h2 : (geometricMorphisms Y P).ι.app (op ⦋0⦌) a₀ = functionSpaceVertexEquiv Y P g := by
          rw [ha₀Eq]
          exact geometricVertex_val g hg
        exact ⟨ff.preimageIso (eqToIso (mapHomotopyCategory_obj_mk _ _) ≪≫
          eqToIso (congrArg HomotopyCategory.mk h1) ≪≫ e ≪≫
          eqToIso (congrArg HomotopyCategory.mk h2.symm) ≪≫
          eqToIso (mapHomotopyCategory_obj_mk _ _).symm)⟩
      obtain ⟨hi₁a⟩ := hi₁a
      have hθa_eq : (mapHomotopyCategory i₂).obj ((mapHomotopyCategory θ).obj (HomotopyCategory.mk a)) ≅
          (mapHomotopyCategory i₂).obj (HomotopyCategory.mk b) := by
        have hcomm : (mapHomotopyCategory i₂).obj ((mapHomotopyCategory θ).obj (HomotopyCategory.mk a)) =
            (mapHomotopyCategory θ₀).obj (HomotopyCategory.mk (i₁.app (op ⦋0⦌) a)) := by
          rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk,
            ← NatTrans.comp_app_apply, hsq, NatTrans.comp_app_apply]
        exact eqToIso hcomm ≪≫ (mapHomotopyCategory θ₀).mapIso hi₁a ≪≫ e₀
      obtain ⟨ff₂⟩ := hi₂.ordinary
      exact ⟨HomotopyCategory.mk a, ⟨ff₂.preimageIso hθa_eq⟩⟩

/-- Sheaves on a small `n`-category with finite limits are `n`-localic (HTT Lemma 6.4.5.6, in the
form of `IsLocalic`): for a small `n`-category `C` admitting finite limits and a Grothendieck
topology `J` on `C`, `siteSheaves J` is an `n`-localic ∞-topos. -/
theorem isLocalic_siteSheaves {n : ℕ} {C : SSet.{u}} [C.Quasicategory]
    (hC : IsNCategory n C) (hCfin : AdmitsFiniteColimits C.op)
    (J : InfinityGrothendieckTopology C) :
    IsLocalic.{u, u + 1} n (siteSheaves J : SSet.{u + 1}) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let : (siteSheaves J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L₀, hAdj₀, hSat₀⟩ := isTopologicalReflectiveSubcategory_siteSheaves J
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ presheaves C :=
    uliftFunctorSelfIso.{u + 1} _
  let L : PresheafAmbient.presheaves.{u, u + 1} C ⟶ (siteSheaves J : SSet.{u + 1}) := e.hom ≫ L₀
  have hAdj : IsQuasicategoryLeftAdjoint L ((siteSheaves J).ι ≫ e.inv) :=
    IsQuasicategoryLeftAdjoint.of_endpointIso hAdj₀ e (Iso.refl _)
      (by simp [L]) (by simp)
  have hFF : SimplicialMap.IsFullyFaithful ((siteSheaves J).ι ≫ e.inv) :=
    isFullyFaithful_comp_localic (isFullyFaithful_fullSubcategory_ι _)
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1
  have hInvEq : invertedArrows L = (· ≫ e.hom) ⁻¹' invertedArrows L₀ := by
    ext m
    change Nonempty _ ↔ Nonempty _
    rw [Category.assoc]
  have hTop : IsTopologicalLocalization.{u + 1, u} L := by
    refine ⟨⟨(siteSheaves J).ι ≫ e.inv, hAdj, hFF⟩, ?_⟩
    rw [hInvEq]
    have hPcol : PresheafAmbient.AdmitsSmallColimits.{u} (PresheafAmbient.presheaves.{u, u + 1} C) :=
      admitsSmallColimits_presheaves C
    have hP0col : PresheafAmbient.AdmitsSmallColimits.{u} (presheaves C) :=
      printedPresheaves_admitsSmallColimits C
    have heCol : PresheafAmbient.PreservesSmallColimits.{u} e.hom := fun q hq ↦
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom) q).2 hq
    refine ⟨hSat₀.stronglySaturated.preimage e.hom hPcol hP0col heCol, ?_, ?_⟩
    · obtain ⟨M, hML, hMmono, hMgen⟩ := hSat₀.exists_monomorphism_generators
      refine ⟨(· ≫ e.inv) '' M, ?_, ?_, ?_⟩
      · rintro _ ⟨m, hm, rfl⟩
        change (m ≫ e.inv) ≫ e.hom ∈ invertedArrows L₀
        rw [Category.assoc, e.inv_hom_id, Category.comp_id]
        exact hML hm
      · rintro _ ⟨m, hm, rfl⟩
        have hlex : IsLeftExact e.inv := by
          let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory :=
            (isInfinityTopos_presheaves'.{u, u + 1} C).quasicategory_ambient
          let : (presheaves C).op.Quasicategory := quasicategory_op
          let : (PresheafAmbient.presheaves.{u, u + 1} C).op.Quasicategory := quasicategory_op
          exact (isKappaLeftExact_iff_op _ _).2 (isKappaRightExact_of_isCategoricalEquivalence
            Cardinal.isRegular_aleph0 (.of_isIso _))
        have hfin : ∀ (K : SSet.{u + 1}) [K.Finite] (p : K ⟶ presheaves C),
            ∃ c, IsInfinityLimit p c :=
          admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
            (by
              have := PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, u + 1} C
              exact admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ by
                obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 this K (p ≫ e.inv)
                let c' := (simplicialOvercategoryVertexEquiv p).symm
                  ⟨(simplicialOvercategoryVertexEquiv (p ≫ e.inv) c).val ≫ e.hom, by
                    rw [← Category.assoc, (simplicialOvercategoryVertexEquiv (p ≫ e.inv) c).property,
                      Category.assoc, e.inv_hom_id, Category.comp_id]⟩
                refine ⟨c', (isInfinityLimit_iff_isLimitDiagram p c').2 ?_⟩
                rw [Equiv.apply_symm_apply]
                exact (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
                  (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom) _).2
                    ((isInfinityLimit_iff_isLimitDiagram _ _).1 hc))
        have := hlex.isTruncatedMorphism_map hfin (-1) (Edge.mk' (SSet.yonedaEquiv m)) (hMmono hm)
        exact (isTruncatedMorphism_iff_of_edge_eq (by
          change e.inv.app _ (SSet.yonedaEquiv m) = SSet.yonedaEquiv (m ≫ e.inv)
          rw [SSet.yonedaEquiv_comp])).1 this
      · apply Set.Subset.antisymm
        · refine (stronglySaturatedClosure_subset_iff
            (hSat₀.stronglySaturated.preimage e.hom hPcol hP0col heCol)).2 ?_
          rintro _ ⟨m, hm, rfl⟩
          change (m ≫ e.inv) ≫ e.hom ∈ invertedArrows L₀
          rw [Category.assoc, e.inv_hom_id, Category.comp_id]
          exact hML hm
        · intro m hm
          have hPreSat : IsStronglySaturated.{u + 1, u}
              ((· ≫ e.inv) ⁻¹' stronglySaturatedClosure.{u + 1, u} ((· ≫ e.inv) '' M)) := by
            have heInvCol : PresheafAmbient.PreservesSmallColimits.{u} e.inv := fun q hq ↦
              (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
                (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) q).2 hq
            exact (isStronglySaturated_stronglySaturatedClosure _).preimage e.inv hP0col hPcol heInvCol
          have hSub : invertedArrows L₀ ⊆
              (· ≫ e.inv) ⁻¹' stronglySaturatedClosure.{u + 1, u} ((· ≫ e.inv) '' M) := by
            rw [← hMgen]
            exact (stronglySaturatedClosure_subset_iff hPreSat).2 fun u hu ↦
              subset_stronglySaturatedClosure _ ⟨u, hu, rfl⟩
          have hmem := hSub hm
          change (m ≫ e.hom) ≫ e.inv ∈ stronglySaturatedClosure.{u + 1, u} ((· ≫ e.inv) '' M) at hmem
          rwa [Category.assoc, e.hom_inv_id, Category.comp_id] at hmem
    · intro s hs hm
      have hs' : IsLimitDiagram (arrowCoherentSquare (s ≫ (ihom (Δ[1] : SSet.{u + 1})).map e.hom)) := by
        rw [arrowCoherentSquare_ihom_map]
        exact (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
          (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom) _).2 hs
      have hm' : arrowVertexEquiv (presheaves C)
          (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ s ≫ (ihom _).map e.hom)) ∈ invertedArrows L₀ := by
        have hEq : arrowVertexEquiv (presheaves C)
            (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ s ≫ (ihom _).map e.hom)) =
            arrowVertexEquiv (PresheafAmbient.presheaves.{u, u + 1} C)
              (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ s)) ≫ e.hom := by
          rw [← Category.assoc]
          exact postcomp_arrow_vertex e.hom _
        rw [hEq]
        exact hm
      have hres := hSat₀.pullbackStable (s ≫ (ihom _).map e.hom) hs' hm'
      have hEq1 : arrowVertexEquiv (presheaves C)
          (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ s ≫ (ihom _).map e.hom)) =
          arrowVertexEquiv (PresheafAmbient.presheaves.{u, u + 1} C)
            (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ s)) ≫ e.hom := by
        rw [← Category.assoc]
        exact postcomp_arrow_vertex e.hom _
      rwa [hEq1] at hres
  exact isLocalic_of_isTopologicalLocalization_presheaves hC hCfin hTop

/-- Sheaves on a small `n`-category with finite limits are `n`-localic (HTT Lemma 6.4.5.6) for
`SiteSheaves.sheavesOnSite J` (which equals `siteSheaves J`). -/
theorem isLocalic_sheavesOnSite {n : ℕ} {C : SSet.{u}} [C.Quasicategory]
    (hC : IsNCategory n C) (hCfin : AdmitsFiniteColimits C.op)
    (J : InfinityGrothendieckTopology C) :
    IsLocalic.{u, u + 1} n (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) := by
  rw [← siteSheaves_eq_sheavesOnSite J]
  exact isLocalic_siteSheaves hC hCfin J

end

end HigherToposTheory

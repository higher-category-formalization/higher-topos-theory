/-
The proofs of `pullback_deformation_of_isCocartesianFibration` and
`isSmooth_of_isCocartesianFibration` adapt `pullback_deformation` and
`smoothMaps_of_leftFibrations` from
LeanFormalizations/Quasicategories/LeftFibrationSmooth.lean, and the skeletal
gluing step in `isRightCofinal_pullback_skeleton` follows `kanTest_skeleton` in
LeanFormalizations/Quasicategories/KanSimplexCriterion.lean (as mirrored in
HigherToposTheory/Chapter4/SkeletalCofinality.lean), both at
add9228c0df77a23adcc9653d123929c556bdde1.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter4.Cofinality
public import HigherToposTheory.Chapter4.QuillenTheoremA
public import LeanFormalizations.Quasicategories.CofinalProperBaseChange
public import LeanFormalizations.Quasicategories.CofinalSmoothBaseChange
public import LeanFormalizations.Quasicategories.SmoothMapsOpposite

import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.SimplicialFactorizations
import all HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import all HigherToposTheory.Chapter3.MarkedInducedPrism
import HigherToposTheory.Chapter3.MarkedPushoutProducts
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.SectionSpaceGluing
import LeanFormalizations.Quasicategories.CofinalComposition
import LeanFormalizations.Quasicategories.CofinalRestriction
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.PointUndercategoryYoneda
import all LeanFormalizations.Quasicategories.RightHornTerminalPrism
import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import LeanFormalizations.Quasicategories.SmoothMapsRightHornCriterion
import LeanFormalizations.Quasicategories.SmoothProductProjections
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Smooth maps, coCartesian fibrations, and Cartesian-fibration cofinality

[HTT §4.1.2 (Remark 4.1.2.10, Propositions 4.1.2.13 and 4.1.2.15) and §4.1.3 (Lemma 4.1.3.2),
April 9, 2017, printed pp. 232–234 and 236–237](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=250).

## Contents

- **Proper maps and Remark 4.1.2.10**: `IsProper p` is defined as `IsSmooth (SSet.opFunctor.map p)`,
  equivalent to pullback along `p` preserving left anodyne maps
  (`isProper_iff_preserves_isLeftAnodyne`). Smoothness and properness are closed under isomorphisms,
  composition, base change, and terminal/product projections. Cofinal maps pull back to cofinal maps
  along smooth maps (`IsCofinal.of_isPullback_isSmooth`), and dually left cofinal maps pull back to
  left cofinal maps along proper maps (`IsLeftCofinal.of_isPullback_isProper`), reusing the pinned
  shared base-change theorems `LeanFormalizations.Quasicategories.IsRightCofinal.of_isPullback_smooth`
  and `IsLeftCofinal.of_isPullback_proper`.
- **Proposition 4.1.2.13**: In `(Set_Δ)/S`, if `X' ⊔_X X''` is a pushout along a monomorphism
  `i : X ⟶ X'` and the maps from `X`, `X'`, and `X''` to `S` are smooth, then the induced map
  `X' ⊔_X X'' ⟶ S` is smooth (`isSmooth_of_isPushout`, and dually `isProper_of_isPushout`).
  Rather than passing through the contravariant model structure and Corollary 4.1.2.3, the proof
  uses universality of colimits in `SSet` (`simplicialSlicePullback_isLeftAdjoint`), pushout gluing
  of right cofinal maps (`isRightCofinal_of_isPushout`), pullback stability of monomorphisms, and
  HTT Proposition 4.1.1.3(4) (`isCofinal_iff_isRightAnodyne_of_mono`).
- **Proposition 4.1.2.15**: Every coCartesian fibration of simplicial sets is smooth
  (`isSmooth_of_isCocartesianFibration`), and dually every Cartesian fibration of simplicial sets
  is proper (`isProper_of_isCartesianFibration`). The proof avoids Proposition 3.2.2.7: for any
  Cartesian fibration `q : E ⟶ B`, the marked anodyne map `flat.obj E ◁ terminalEndpointInclusion`
  lifts against `naturalHom q hq` (`rlp_markedAnodyne_naturalHom`), yielding a lift of
  `SSet.ι₁ : E ⟶ E ⊗ Δ[1]`. Passing to simplicial opposites gives a lift of `SSet.ι₀` against any
  coCartesian fibration, which feeds directly into the right-horn pullback deformation criterion
  (`smoothMaps_iff_rightHornPullbacks` and `rightAnodyneExtensions_of_deformation`).
- **Lemma 4.1.3.2**: Every Cartesian fibration `p : U ⟶ S` of simplicial sets whose fibers
  `pullback p (SSet.const s)` are weakly contractible for every vertex `s` of `S` is cofinal
  (`isCofinal_of_isCartesianFibration_of_isWeaklyContractible_fibers`), and dually every coCartesian
  fibration with weakly contractible fibers is left cofinal. Rather than using Proposition 3.2.2.7,
  skeletal gluing (`isCofinal_of_pullback_stdSimplex`) reduces to `S = Δ[n]`, where Quillen's
  Theorem A (`isCofinal_iff_isWeaklyContractible_pullback`, HTT 4.1.3.1) and properness of Cartesian
  fibrations (HTT 4.1.2.15) transport weak contractibility from the fiber `U_{σ(d)}` along the
  left-anodyne inclusion `Δ[0] ⟶ (Δ[n])_{d/}` of the initial vertex.

All simplicial sets live in a single universe `u`, following the convention of
`HigherToposTheory.Chapter4.Cofinality` and `HigherToposTheory.Chapter4.QuillenTheoremA`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite
open LeanFormalizations.Quasicategories
  (IsRightCofinal IsLeftCofinal smoothMaps smoothMaps_of_isIso smoothMaps_comp
   smoothMaps_of_isPullback smoothMaps_terminal_from smoothMaps_prod_fst smoothMaps_prod_snd
   smoothMaps_op_iff_preserves_leftAnodyne smoothMaps_iff_rightHornPullbacks
   smoothMaps_of_leftFibrations rightAnodyneExtensions leftAnodyneExtensions
   rightAnodyneExtensions_of_deformation rightHornPrismClamp rightHornPrismClamp_lower
   range_rightHornPrismClamp terminalFace terminalFaceVertexIso terminalFaceVertexIso_hom_ι
   leftAnodyneExtensions_iff_op_rightAnodyneExtensions leftAnodyneExtensions_le_anodyneExtensions
   rightAnodyneExtensions_le_anodyneExtensions
   simplicialSlicePullback_isLeftAdjoint isInitial_pointUndercategoryIdentity
   pointUndercategoryIdentity pointUndercategoryIdentity_comp_projection joinExtensionsProjection
   stdSimplex_opIso_inv_naturality isRightCofinal_of_rightAnodyne)
open scoped Simplicial

universe u

namespace HigherToposTheory

open SSet

noncomputable section

/-! ### Section 1: Proper maps, closure properties, and Remark 4.1.2.10 -/

/-- A map of simplicial sets is **proper** (dual to HTT Definition 4.1.2.9) when its simplicial
opposite is smooth. -/
@[expose]
def IsProper {X Y : SSet.{u}} (p : X ⟶ Y) : Prop :=
  IsSmooth (SSet.opFunctor.map p)

/-- Properness is equivalent to the shared smoothness test on the simplicial opposite. -/
theorem isProper_iff_smoothMaps_op {X Y : SSet.{u}} (p : X ⟶ Y) :
    IsProper p ↔ smoothMaps (SSet.opFunctor.map p) :=
  isSmooth_iff_smoothMaps (SSet.opFunctor.map p)

/-- A map of simplicial sets is proper exactly when pullback along it preserves left anodyne maps
in the slice. -/
theorem isProper_iff_preserves_isLeftAnodyne {X Y : SSet.{u}} (p : X ⟶ Y) :
    IsProper p ↔ ∀ ⦃A B : Over Y⦄ (i : A ⟶ B),
      IsLeftAnodyne i.left → IsLeftAnodyne ((Over.pullback p).map i).left := by
  rw [isProper_iff_smoothMaps_op, smoothMaps_op_iff_preserves_leftAnodyne]
  constructor <;> intro h A B i hi
  · exact (isLeftAnodyne_iff_leftAnodyneExtensions _).2
      (h i ((isLeftAnodyne_iff_leftAnodyneExtensions _).1 hi))
  · exact (isLeftAnodyne_iff_leftAnodyneExtensions _).1
      (h i ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 hi))

/-- Smoothness of `pᵒᵖ` is properness of `p`. -/
theorem isSmooth_op_iff_isProper {X Y : SSet.{u}} (p : X ⟶ Y) :
    IsSmooth (SSet.opFunctor.map p) ↔ IsProper p :=
  Iff.rfl

private theorem isPullback_of_horiz_isIso {X₁ X₂ Y₁ Y₂ : SSet.{u}}
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ Y₁} {r : X₂ ⟶ Y₂} {b : Y₁ ⟶ Y₂}
    (w : t ≫ r = l ≫ b) (ht : IsIso t) (hb : IsIso b) :
    IsPullback t l r b := by
  have : IsIso t := ht
  have : IsIso b := hb
  exact IsPullback.of_horiz_isIso ⟨w⟩

/-- Properness of `pᵒᵖ` is smoothness of `p`. -/
theorem isProper_op_iff_isSmooth {X Y : SSet.{u}} (p : X ⟶ Y) :
    IsProper (SSet.opFunctor.map p) ↔ IsSmooth p := by
  rw [isProper_iff_smoothMaps_op, isSmooth_iff_smoothMaps]
  let ε := SSet.opEquivalence.{u}.counitIso
  have hsq : IsPullback (ε.hom.app X) (SSet.opFunctor.map (SSet.opFunctor.map p)) p (ε.hom.app Y) :=
    isPullback_of_horiz_isIso
      (by
        change ε.hom.app X ≫ p = SSet.opFunctor.map (SSet.opFunctor.map p) ≫ ε.hom.app Y
        exact (ε.hom.naturality p).symm)
      (NatIso.isIso_app_of_isIso ε.hom X) (NatIso.isIso_app_of_isIso ε.hom Y)
  have hsq' : IsPullback (ε.inv.app X) p (SSet.opFunctor.map (SSet.opFunctor.map p)) (ε.inv.app Y) :=
    isPullback_of_horiz_isIso
      (by
        change ε.inv.app X ≫ SSet.opFunctor.map (SSet.opFunctor.map p) = p ≫ ε.inv.app Y
        exact (ε.inv.naturality p).symm)
      (NatIso.isIso_app_of_isIso ε.inv X) (NatIso.isIso_app_of_isIso ε.inv Y)
  exact ⟨fun h ↦ smoothMaps_of_isPullback hsq' h, fun h ↦ smoothMaps_of_isPullback hsq h⟩

/-- Every isomorphism of simplicial sets is smooth. -/
theorem isSmooth_of_isIso {X Y : SSet.{u}} (p : X ⟶ Y) [IsIso p] : IsSmooth p :=
  (isSmooth_iff_smoothMaps p).2 (smoothMaps_of_isIso p)

/-- Smooth maps are closed under composition. -/
theorem IsSmooth.comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsSmooth f) (hg : IsSmooth g) : IsSmooth (f ≫ g) :=
  (isSmooth_iff_smoothMaps _).2
    (smoothMaps_comp f g ((isSmooth_iff_smoothMaps f).1 hf) ((isSmooth_iff_smoothMaps g).1 hg))

/-- Smooth maps are stable under pullback. -/
theorem IsSmooth.of_isPullback {X Y X' Y' : SSet.{u}} {a : X' ⟶ X} {p' : X' ⟶ Y'}
    {p : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback a p' p g) (hp : IsSmooth p) :
    IsSmooth p' :=
  (isSmooth_iff_smoothMaps _).2 (smoothMaps_of_isPullback sq ((isSmooth_iff_smoothMaps p).1 hp))

/-- Every map to the terminal simplicial set is smooth. -/
theorem isSmooth_terminal_from (X : SSet.{u}) : IsSmooth (terminal.from X) :=
  (isSmooth_iff_smoothMaps _).2 (smoothMaps_terminal_from X)

/-- Both binary Cartesian projections are smooth. -/
theorem isSmooth_fst (X Y : SSet.{u}) : IsSmooth (fst X Y) := by
  have hPb : IsPullback (snd X Y) (fst X Y) (terminal.from Y) (terminal.from X) :=
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (tensorProductIsBinaryProduct X Y) terminalIsTerminal).flip
  exact (isSmooth_terminal_from Y).of_isPullback hPb

theorem isSmooth_snd (X Y : SSet.{u}) : IsSmooth (snd X Y) := by
  have hPb : IsPullback (fst X Y) (snd X Y) (terminal.from X) (terminal.from Y) :=
    IsPullback.of_isLimit_binaryFan_of_isTerminal
      (tensorProductIsBinaryProduct X Y) terminalIsTerminal
  exact (isSmooth_terminal_from X).of_isPullback hPb

/-- Every isomorphism of simplicial sets is proper. -/
theorem isProper_of_isIso {X Y : SSet.{u}} (p : X ⟶ Y) [IsIso p] : IsProper p :=
  isSmooth_of_isIso (SSet.opFunctor.map p)

/-- Proper maps are closed under composition. -/
theorem IsProper.comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsProper f) (hg : IsProper g) : IsProper (f ≫ g) := by
  rw [IsProper, SSet.opFunctor.map_comp]
  exact IsSmooth.comp hf hg

/-- Proper maps are stable under pullback. -/
theorem IsProper.of_isPullback {X Y X' Y' : SSet.{u}} {a : X' ⟶ X} {p' : X' ⟶ Y'}
    {p : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback a p' p g) (hp : IsProper p) :
    IsProper p' := by
  have : PreservesLimit (cospan p g) SSet.opFunctor :=
    inferInstanceAs (PreservesLimit (cospan p g) SSet.opEquivalence.functor)
  exact IsSmooth.of_isPullback (sq.map SSet.opFunctor) hp

/-- Every map to the terminal simplicial set is proper. -/
theorem isProper_terminal_from (X : SSet.{u}) : IsProper (terminal.from X) := by
  let hTerm : IsTerminal (SSet.opFunctor.obj (⊤_ SSet.{u})) :=
    IsTerminal.ofUniqueHom
      (fun T ↦ SSet.opEquivalence.counitIso.inv.app T ≫
        SSet.opEquivalence.functor.map (terminal.from (SSet.opEquivalence.inverse.obj T)))
      fun T f ↦ by
        apply SSet.opEquivalence.inverse.map_injective
        exact (cancel_mono (SSet.opEquivalence.unitIso.inv.app (⊤_ SSet.{u}))).1
          (terminal.hom_ext _ _)
  let e : SSet.opFunctor.obj (⊤_ SSet.{u}) ≅ ⊤_ SSet.{u} :=
    hTerm.uniqueUpToIso terminalIsTerminal
  have h : SSet.opFunctor.map (terminal.from X) = terminal.from (SSet.opFunctor.obj X) ≫ e.inv :=
    hTerm.hom_ext _ _
  rw [IsProper, h]
  exact (isSmooth_terminal_from _).comp (isSmooth_of_isIso e.inv)

/-- Both binary Cartesian projections are proper. -/
theorem isProper_fst (X Y : SSet.{u}) : IsProper (fst X Y) := by
  have hPb : IsPullback (snd X Y) (fst X Y) (terminal.from Y) (terminal.from X) :=
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (tensorProductIsBinaryProduct X Y) terminalIsTerminal).flip
  exact (isProper_terminal_from Y).of_isPullback hPb

theorem isProper_snd (X Y : SSet.{u}) : IsProper (snd X Y) := by
  have hPb : IsPullback (fst X Y) (snd X Y) (terminal.from X) (terminal.from Y) :=
    IsPullback.of_isLimit_binaryFan_of_isTerminal
      (tensorProductIsBinaryProduct X Y) terminalIsTerminal
  exact (isProper_terminal_from X).of_isPullback hPb

/-- Every left fibration of simplicial sets is smooth. -/
theorem isSmooth_of_isLeftFibration {X Y : SSet.{u}} {p : X ⟶ Y} (hp : IsLeftFibration p) :
    IsSmooth p :=
  (isSmooth_iff_smoothMaps p).2
    (smoothMaps_of_leftFibrations ((isLeftFibration_iff_leftFibrations p).1 hp))

/-- Every right fibration of simplicial sets is proper. -/
theorem isProper_of_isRightFibration {X Y : SSet.{u}} {p : X ⟶ Y} (hp : IsRightFibration p) :
    IsProper p :=
  isSmooth_of_isLeftFibration ((isRightFibration_iff_op_isLeftFibration p).1 hp)

/-- **HTT Remark 4.1.2.10.** In a pullback square of simplicial sets, if `p : X ⟶ S` is smooth
and `f : S' ⟶ S` is cofinal, then the pulled-back map `f' : X' ⟶ X` is cofinal. Reuses
`LeanFormalizations.Quasicategories.IsRightCofinal.of_isPullback_smooth`. -/
theorem IsCofinal.of_isPullback_isSmooth {X' X S' S : SSet.{u}}
    {f' : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {f : S' ⟶ S}
    (sq : IsPullback p' f' f p) (hf : IsCofinal f) (hp : IsSmooth p) :
    IsCofinal f' :=
  (isCofinal_iff_isRightCofinal f').2
    (((isCofinal_iff_isRightCofinal f).1 hf).of_isPullback_smooth sq
      ((isSmooth_iff_smoothMaps p).1 hp))

/-- **Dual of HTT Remark 4.1.2.10.** In a pullback square of simplicial sets, if `p : X ⟶ S` is
proper and `f : S' ⟶ S` is left cofinal, then the pulled-back map `f' : X' ⟶ X` is left cofinal.
Reuses `LeanFormalizations.Quasicategories.IsLeftCofinal.of_isPullback_proper`. -/
theorem IsLeftCofinal.of_isPullback_isProper {X' X S' S : SSet.{u}}
    {f' : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {f : S' ⟶ S}
    (sq : IsPullback p' f' f p) (hf : IsLeftCofinal f) (hp : IsProper p) :
    IsLeftCofinal f' :=
  hf.of_isPullback_proper sq ((isProper_iff_smoothMaps_op p).1 hp)

/-! ### Section 2: Proposition 4.1.2.13 (Pushout stability of smooth and proper maps) -/

/-- Lift a pushout square in `SSet` to `Over S`. -/
private theorem isPushout_over {X X' X'' Y S : SSet.{u}}
    {i : X ⟶ X'} {j : X ⟶ X''} {u : X' ⟶ Y} {v : X'' ⟶ Y}
    (hpo : IsPushout i j u v)
    (p : X ⟶ S) (p' : X' ⟶ S) (p'' : X'' ⟶ S) (q : Y ⟶ S)
    (hp' : i ≫ p' = p) (hp'' : j ≫ p'' = p) (hu : u ≫ q = p') (hv : v ≫ q = p'') :
    IsPushout
      (Over.homMk i hp' : Over.mk p ⟶ Over.mk p')
      (Over.homMk j hp'' : Over.mk p ⟶ Over.mk p'')
      (Over.homMk u hu : Over.mk p' ⟶ Over.mk q)
      (Over.homMk v hv : Over.mk p'' ⟶ Over.mk q) := by
  let c : PushoutCocone (Over.homMk i hp' : Over.mk p ⟶ Over.mk p')
      (Over.homMk j hp'' : Over.mk p ⟶ Over.mk p'') :=
    PushoutCocone.mk (Over.homMk u hu : Over.mk p' ⟶ Over.mk q)
      (Over.homMk v hv : Over.mk p'' ⟶ Over.mk q) (Over.OverMorphism.ext hpo.w)
  refine IsPushout.of_isColimit (c := c) (PushoutCocone.IsColimit.mk _
    (fun s ↦
      have hCond : i ≫ s.inl.left = j ≫ s.inr.left := congrArg Over.Hom.left s.condition
      Over.homMk (hpo.desc s.inl.left s.inr.left hCond)
        (hpo.hom_ext
          (by rw [IsPushout.inl_desc_assoc]; exact (Over.w s.inl).trans hu.symm)
          (by rw [IsPushout.inr_desc_assoc]; exact (Over.w s.inr).trans hv.symm)))
    (fun s ↦ Over.OverMorphism.ext (hpo.inl_desc _ _ _))
    (fun s ↦ Over.OverMorphism.ext (hpo.inr_desc _ _ _))
    (fun s m hm₁ hm₂ ↦ Over.OverMorphism.ext (hpo.hom_ext
      ((congrArg Over.Hom.left hm₁).trans (hpo.inl_desc _ _ _).symm)
      ((congrArg Over.Hom.left hm₂).trans (hpo.inr_desc _ _ _).symm))))

/-- Pullback of a pushout square in `SSet` along a fixed map `g : A ⟶ S` yields a pushout square
in `SSet` (universality of colimits in the presheaf topos `SSet`). -/
private theorem isPushout_pullback_of_isPushout {X X' X'' Y S A : SSet.{u}}
    {i : X ⟶ X'} {j : X ⟶ X''} {u : X' ⟶ Y} {v : X'' ⟶ Y}
    (hpo : IsPushout i j u v)
    (p : X ⟶ S) (p' : X' ⟶ S) (p'' : X'' ⟶ S) (q : Y ⟶ S)
    (hp' : i ≫ p' = p) (hp'' : j ≫ p'' = p) (hu : u ≫ q = p') (hv : v ≫ q = p'')
    (g : A ⟶ S) :
    IsPushout
      (((Over.pullback g).map (Over.homMk i hp' : Over.mk p ⟶ Over.mk p')).left)
      (((Over.pullback g).map (Over.homMk j hp'' : Over.mk p ⟶ Over.mk p'')).left)
      (((Over.pullback g).map (Over.homMk u hu : Over.mk p' ⟶ Over.mk q)).left)
      (((Over.pullback g).map (Over.homMk v hv : Over.mk p'' ⟶ Over.mk q)).left) := by
  have : (Over.pullback g).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint g
  exact ((isPushout_over hpo p p' p'' q hp' hp'' hu hv).map (Over.pullback g)).map (Over.forget A)

/-- **HTT Proposition 4.1.2.13.** Suppose `X' ← X → X''` is a pushout diagram over `S` with
`i : X ⟶ X'` a monomorphism, and suppose the structure maps `p : X ⟶ S`, `p' : X' ⟶ S`, and
`p'' : X'' ⟶ S` are smooth. Then the induced map `q : Y ⟶ S` from the pushout is smooth. -/
theorem isSmooth_of_isPushout {X X' X'' Y S : SSet.{u}}
    {i : X ⟶ X'} [Mono i] {j : X ⟶ X''} {u : X' ⟶ Y} {v : X'' ⟶ Y}
    (hpo : IsPushout i j u v)
    {p : X ⟶ S} {p' : X' ⟶ S} {p'' : X'' ⟶ S} {q : Y ⟶ S}
    (hp' : i ≫ p' = p) (hp'' : j ≫ p'' = p) (hu : u ≫ q = p') (hv : v ≫ q = p'')
    (hSmooth : IsSmooth p) (hSmooth' : IsSmooth p') (hSmooth'' : IsSmooth p'') :
    IsSmooth q := by
  rw [isSmooth_iff_smoothMaps] at hSmooth hSmooth' hSmooth'' ⊢
  intro A B k hk
  -- Pull back `k : A ⟶ B` along `q` and also along `p`, `p'`, `p''` via symmetry of pullbacks.
  let pbA := isPushout_pullback_of_isPushout hpo p p' p'' q hp' hp'' hu hv A.hom
  let pbB := isPushout_pullback_of_isPushout hpo p p' p'' q hp' hp'' hu hv B.hom
  -- Helper: the map `pullback z A.hom ⟶ pullback z B.hom` induced by `k` is isomorphic to
  -- `((Over.pullback z).map k).left`.
  let mkComp {Z : SSet.{u}} (z : Z ⟶ S) :
      pullback z A.hom ⟶ pullback z B.hom :=
    pullback.lift (pullback.fst z A.hom) (pullback.snd z A.hom ≫ k.left) (by
      rw [Category.assoc, Over.w k, pullback.condition])
  have mkComp_rightAnodyne : ∀ {Z : SSet.{u}} (z : Z ⟶ S), smoothMaps z →
      rightAnodyneExtensions (mkComp z) := by
    intro Z z hz
    let e : Arrow.mk (((Over.pullback z).map k).left) ≅ Arrow.mk (mkComp z) :=
      Arrow.isoMk (pullbackSymmetry A.hom z) (pullbackSymmetry B.hom z) (by
        apply pullback.hom_ext
        · simp [mkComp]
        · simp [mkComp])
    exact (LeanFormalizations.Quasicategories.rightFibrations.llp.arrow_mk_iso_iff e).1 (hz k hk)
  have hA : IsRightCofinal (mkComp p) :=
    isRightCofinal_of_rightAnodyne (mkComp_rightAnodyne p hSmooth)
  have hB : IsRightCofinal (mkComp p') :=
    isRightCofinal_of_rightAnodyne (mkComp_rightAnodyne p' hSmooth')
  have hT : IsRightCofinal (mkComp p'') :=
    isRightCofinal_of_rightAnodyne (mkComp_rightAnodyne p'' hSmooth'')
  -- Pullback of the monomorphism `i : X ⟶ X'` along `A.hom` and `B.hom` remains a monomorphism.
  have hMonoA : Mono (((Over.pullback A.hom).map (Over.homMk i hp' : Over.mk p ⟶ Over.mk p')).left) :=
    ⟨fun {W} g₁ g₂ hEq ↦ by
      apply pullback.hom_ext
      · have h1 := congrArg (· ≫ pullback.fst p' A.hom) hEq
        simp only [Category.assoc, Over.pullback_map_left, Over.mk_hom, Over.homMk_left,
          pullback.lift_fst] at h1
        exact (cancel_mono i).1 (by simpa [Category.assoc] using h1)
      · have h2 := congrArg (· ≫ pullback.snd p' A.hom) hEq
        simpa only [Category.assoc, Over.pullback_map_left, Over.mk_hom, Over.homMk_left,
          pullback.lift_snd] using h2⟩
  have hMonoB : Mono (((Over.pullback B.hom).map (Over.homMk i hp' : Over.mk p ⟶ Over.mk p')).left) :=
    ⟨fun {W} g₁ g₂ hEq ↦ by
      apply pullback.hom_ext
      · have h1 := congrArg (· ≫ pullback.fst p' B.hom) hEq
        simp only [Category.assoc, Over.pullback_map_left, Over.mk_hom, Over.homMk_left,
          pullback.lift_fst] at h1
        exact (cancel_mono i).1 (by simpa [Category.assoc] using h1)
      · have h2 := congrArg (· ≫ pullback.snd p' B.hom) hEq
        simpa only [Category.assoc, Over.pullback_map_left, Over.mk_hom, Over.homMk_left,
          pullback.lift_snd] using h2⟩
  -- Glue right cofinality across the pushout squares `pbA.flip` and `pbB.flip`.
  have hCof : IsRightCofinal (mkComp q) :=
    isRightCofinal_of_isPushout pbB.flip pbA.flip (αA := mkComp p) (αB := mkComp p')
      (αT := mkComp p'') (mkComp q)
      (by apply pullback.hom_ext <;> simp [mkComp, Over.pullback_map_left])
      (by apply pullback.hom_ext <;> simp [mkComp, Over.pullback_map_left])
      (by apply pullback.hom_ext <;> simp [mkComp, Over.pullback_map_left])
      (by apply pullback.hom_ext <;> simp [mkComp, Over.pullback_map_left])
      hA hB hT
  -- Transfer right cofinality back along `pullbackSymmetry` and use that a cofinal mono is right anodyne.
  let eQ : Arrow.mk (((Over.pullback q).map k).left) ≅ Arrow.mk (mkComp q) :=
    Arrow.isoMk (pullbackSymmetry A.hom q) (pullbackSymmetry B.hom q) (by
      apply pullback.hom_ext <;> simp [mkComp])
  have hCof' : IsCofinal (((Over.pullback q).map k).left) := by
    rw [isCofinal_iff_isRightCofinal]
    have hEq : ((Over.pullback q).map k).left =
        eQ.hom.left ≫ mkComp q ≫ eQ.inv.right := by
      have h := eQ.hom.w
      dsimp only [Arrow.mk_hom] at h
      rw [← Category.assoc, h, Category.assoc,
        show eQ.hom.right ≫ eQ.inv.right = 𝟙 _ from congrArg CommaMorphism.right eQ.hom_inv_id,
        Category.comp_id]
    rw [hEq]
    exact ((isCofinal_iff_isRightCofinal _).1 (isCofinal_of_isIso eQ.hom.left)).comp
      (hCof.comp ((isCofinal_iff_isRightCofinal _).1 (isCofinal_of_isIso eQ.inv.right)))
  have hMonoK : Mono k.left :=
    anodyneExtensions_le_monomorphisms _ (rightAnodyneExtensions_le_anodyneExtensions _ hk)
  have hMonoPb : Mono (((Over.pullback q).map k).left) :=
    ⟨fun {W} g₁ g₂ hEq ↦ by
      apply pullback.hom_ext
      · have h1 := congrArg (· ≫ pullback.fst B.hom q) hEq
        simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst] at h1
        exact (cancel_mono k.left).1 (by simpa [Category.assoc] using h1)
      · have h2 := congrArg (· ≫ pullback.snd B.hom q) hEq
        simpa only [Category.assoc, Over.pullback_map_left, pullback.lift_snd] using h2⟩
  exact (isRightAnodyne_iff_rightAnodyneExtensions _).1
    ((isCofinal_iff_isRightAnodyne_of_mono _).1 hCof')

/-- **Dual of HTT Proposition 4.1.2.13.** Proper maps are closed under pushouts along monomorphisms
in `(Set_Δ)/S`. -/
theorem isProper_of_isPushout {X X' X'' Y S : SSet.{u}}
    {i : X ⟶ X'} [Mono i] {j : X ⟶ X''} {u : X' ⟶ Y} {v : X'' ⟶ Y}
    (hpo : IsPushout i j u v)
    {p : X ⟶ S} {p' : X' ⟶ S} {p'' : X'' ⟶ S} {q : Y ⟶ S}
    (hp' : i ≫ p' = p) (hp'' : j ≫ p'' = p) (hu : u ≫ q = p') (hv : v ≫ q = p'')
    (hProper : IsProper p) (hProper' : IsProper p') (hProper'' : IsProper p'') :
    IsProper q := by
  have : Mono (SSet.opFunctor.map i) := inferInstanceAs (Mono (SSet.opEquivalence.functor.map i))
  have : PreservesColimit (span i j) SSet.opFunctor :=
    inferInstanceAs (PreservesColimit (span i j) SSet.opEquivalence.functor)
  exact isSmooth_of_isPushout (hpo.map SSet.opFunctor)
    (by rw [← SSet.opFunctor.map_comp, hp'])
    (by rw [← SSet.opFunctor.map_comp, hp''])
    (by rw [← SSet.opFunctor.map_comp, hu])
    (by rw [← SSet.opFunctor.map_comp, hv])
    hProper hProper' hProper''

/-! ### Section 3: Proposition 4.1.2.15 (CoCartesian fibrations are smooth; Cartesian fibrations are proper) -/

section CocartesianSmooth

private theorem range_δ_zero_le_terminalEndpoint :
    Subcomplex.range (stdSimplex.δ.{u} (0 : Fin 2)) ≤ terminalEndpoint.{u} := by
  intro n x hx
  rcases hx with ⟨y, rfl⟩
  rw [mem_terminalEndpoint]
  intro j
  have h0 : stdSimplex.δ.{u} (0 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
    stdSimplex.δ_zero_eq_const
  rw [h0]
  rfl

/-- The vertex `1` as a map `Δ[0] ⟶ terminalEndpoint`, inverse to `terminalEndpoint ⟶ Δ[0]`. -/
private def terminalEndpointIso : (Δ[0] : SSet.{u}) ≅ (terminalEndpoint : SSet.{u}) where
  hom := Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) range_δ_zero_le_terminalEndpoint
  inv := stdSimplex.isTerminalObj₀.from (terminalEndpoint : SSet.{u})
  hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply (cancel_mono terminalEndpoint.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    apply SSet.hom_ext
    intro n
    ext x
    have hx := (mem_terminalEndpoint (terminalEndpoint.ι.app n x)).1 x.property
    have h0 : stdSimplex.δ.{u} (0 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
      stdSimplex.δ_zero_eq_const
    rw [h0]
    apply ULift.ext
    apply SimplexCategory.Hom.ext
    ext j
    exact congrArg Fin.val (hx j).symm

private theorem terminalEndpointIso_hom_ι :
    terminalEndpointIso.{u}.hom ≫ terminalEndpoint.ι = stdSimplex.δ (0 : Fin 2) :=
  Subcomplex.lift_ι _ range_δ_zero_le_terminalEndpoint

/-- Every Cartesian fibration `p : E ⟶ B` lifts the terminal cylinder inclusion
`SSet.ι₁ : E ⟶ E ⊗ Δ[1]` against any cylinder `g : E ⊗ Δ[1] ⟶ B` restricting to `p` on `E × {1}`. -/
private theorem exists_lift_terminalCylinder_of_isCartesianFibration {E B : SSet.{u}}
    {p : E ⟶ B} (hp : IsCartesianFibration p) (g : E ⊗ (Δ[1] : SSet.{u}) ⟶ B)
    (hg : SSet.ι₁ ≫ g = p) :
    ∃ F : E ⊗ (Δ[1] : SSet.{u}) ⟶ E, SSet.ι₁ ≫ F = 𝟙 E ∧ F ≫ p = g := by
  let face : MarkedSSet.flat.obj E ⊗ MarkedSSet.sharp.obj (terminalEndpoint : SSet.{u}) ⟶
      MarkedSSet.natural p hp :=
    fst _ _ ≫ (MarkedSSet.flatHomEquiv E (MarkedSSet.natural p hp)).symm (𝟙 E)
  let base : MarkedSSet.flat.obj E ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⟶
      MarkedSSet.sharp.obj B :=
    (MarkedSSet.sharpHomEquiv _ B).symm g
  have hι₁ : lift (𝟙 E) (stdSimplex.isTerminalObj₀.from E ≫ terminalEndpointIso.hom) ≫
      (E ◁ terminalEndpoint.ι) = SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, terminalEndpointIso_hom_ι,
        stdSimplex.δ_zero_eq_const, SSet.comp_const]
      rfl
  have hFace_hom : face.hom = fst E (terminalEndpoint : SSet.{u}) := by
    change fst E (terminalEndpoint : SSet.{u}) ≫ 𝟙 E = fst E (terminalEndpoint : SSet.{u})
    exact Category.comp_id _
  have hSq : CommSq face (MarkedSSet.flat.obj E ◁ MarkedSSet.terminalEndpointInclusion)
      (MarkedSSet.naturalHom p hp) base := by
    refine ⟨MarkedSSet.hom_ext ?_⟩
    change face.hom ≫ p = (E ◁ terminalEndpoint.ι) ≫ g
    rw [hFace_hom]
    have hIso : fst E (terminalEndpoint : SSet.{u}) ≫
        lift (𝟙 E) (stdSimplex.isTerminalObj₀.from E ≫ terminalEndpointIso.hom) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply (cancel_mono terminalEndpoint.ι).1
        rw [Category.assoc, Category.assoc, lift_snd_assoc, Category.assoc,
          terminalEndpointIso_hom_ι, Category.id_comp]
        apply SSet.hom_ext
        intro n
        ext x
        have hx := (mem_terminalEndpoint (terminalEndpoint.ι.app n x.2)).1 x.2.property
        have h0 : stdSimplex.δ.{u} (0 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
          stdSimplex.δ_zero_eq_const
        rw [h0]
        apply ULift.ext
        apply SimplexCategory.Hom.ext
        ext j
        exact congrArg Fin.val (hx j).symm
    calc fst E (terminalEndpoint : SSet.{u}) ≫ p
        = fst E (terminalEndpoint : SSet.{u}) ≫ (SSet.ι₁ ≫ g) := by rw [hg]
      _ = (fst E (terminalEndpoint : SSet.{u}) ≫
            lift (𝟙 E) (stdSimplex.isTerminalObj₀.from E ≫ terminalEndpointIso.hom)) ≫
          (E ◁ terminalEndpoint.ι) ≫ g := by rw [← hι₁, Category.assoc, Category.assoc]
      _ = (E ◁ terminalEndpoint.ι) ≫ g := by rw [hIso, Category.id_comp]
  have hAnod : MarkedSSet.markedAnodyne
      (MarkedSSet.flat.obj E ◁ MarkedSSet.terminalEndpointInclusion) :=
    MarkedSSet.markedAnodyne_whiskerLeft MarkedSSet.markedAnodyne_terminalEndpoint
      (MarkedSSet.flat.obj E)
  obtain ⟨L⟩ := ((MarkedSSet.rlp_markedAnodyne_naturalHom hp _ hAnod).sq_hasLift hSq).exists_lift
  let F : E ⊗ (Δ[1] : SSet.{u}) ⟶ E := L.l.hom
  refine ⟨F, ?_, ?_⟩
  · have hL : (E ◁ terminalEndpoint.ι) ≫ F = fst E (terminalEndpoint : SSet.{u}) :=
      (congrArg MarkedSSet.Hom.hom L.fac_left).trans hFace_hom
    rw [← hι₁, Category.assoc, hL, lift_fst]
  · exact congrArg MarkedSSet.Hom.hom L.fac_right

/-- Natural isomorphism `op(X ⊗ Y) ≅ op X ⊗ op Y` (the identity on simplices). -/
private def opTensorIso (X Y : SSet.{u}) :
    SSet.opFunctor.obj (X ⊗ Y) ≅ SSet.opFunctor.obj X ⊗ SSet.opFunctor.obj Y where
  hom := { app := fun _ ↦ TypeCat.ofHom id, naturality := fun _ _ _ ↦ rfl }
  inv := { app := fun _ ↦ TypeCat.ofHom id, naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

@[reassoc (attr := simp)]
private theorem opTensorIso_hom_fst (X Y : SSet.{u}) :
    (opTensorIso X Y).hom ≫ fst (SSet.opFunctor.obj X) (SSet.opFunctor.obj Y) =
      SSet.opFunctor.map (fst X Y) :=
  rfl

@[reassoc (attr := simp)]
private theorem opTensorIso_hom_snd (X Y : SSet.{u}) :
    (opTensorIso X Y).hom ≫ snd (SSet.opFunctor.obj X) (SSet.opFunctor.obj Y) =
      SSet.opFunctor.map (snd X Y) :=
  rfl

/-- The opposite of `SSet.ι₀ : E ⟶ E ⊗ Δ[1]` matches `SSet.ι₁ : Eᵒᵖ ⟶ Eᵒᵖ ⊗ Δ[1]` under
`op(E ⊗ Δ[1]) ≅ Eᵒᵖ ⊗ Δ[1]`. -/
private def opCylinderIso (E : SSet.{u}) :
    SSet.opFunctor.obj (E ⊗ (Δ[1] : SSet.{u})) ≅ SSet.opFunctor.obj E ⊗ (Δ[1] : SSet.{u}) :=
  opTensorIso E Δ[1] ≪≫
    (Iso.refl (SSet.opFunctor.obj E) ⊗ᵢ SSet.stdSimplex.opIso.{u} ⦋1⦌)

private theorem opFunctor_map_ι₀_comp_opCylinderIso (E : SSet.{u}) :
    SSet.opFunctor.map (SSet.ι₀ (X := E)) ≫ (opCylinderIso E).hom =
      SSet.ι₁ (X := SSet.opFunctor.obj E) := by
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [opCylinderIso, Iso.trans_hom, tensorIso_hom, Iso.refl_hom]
    rw [Category.assoc, Category.assoc, tensorHom_fst, Category.comp_id, opTensorIso_hom_fst,
      ← SSet.opFunctor.map_comp, SSet.ι₀_fst, SSet.opFunctor.map_id, SSet.ι₁_fst]
  · dsimp only [opCylinderIso, Iso.trans_hom, tensorIso_hom, Iso.refl_hom]
    rw [Category.assoc, Category.assoc, tensorHom_snd, opTensorIso_hom_snd_assoc]
    have hδ : SSet.opFunctor.map (stdSimplex.δ.{u} (1 : Fin 2)) ≫
        (SSet.stdSimplex.opIso.{u} ⦋1⦌).hom =
        (SSet.stdSimplex.opIso.{u} ⦋0⦌).hom ≫ stdSimplex.δ.{u} (0 : Fin 2) := by
      rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
      have h := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ (0 : Fin 2))
      rw [SimplexCategory.rev_map_δ] at h
      exact h.symm
    have hSnd₀ : SSet.ι₀ (X := E) ≫ snd E Δ[1] =
        stdSimplex.isTerminalObj₀.from E ≫ stdSimplex.δ (1 : Fin 2) := by
      apply SSet.hom_ext
      intro n
      ext x
      apply ULift.ext
      apply SimplexCategory.Hom.ext
      ext j
      rfl
    have hSnd₁ : SSet.ι₁ (X := SSet.opFunctor.obj E) ≫ snd _ Δ[1] =
        stdSimplex.isTerminalObj₀.from (SSet.opFunctor.obj E) ≫ stdSimplex.δ (0 : Fin 2) := by
      apply SSet.hom_ext
      intro n
      ext x
      apply ULift.ext
      apply SimplexCategory.Hom.ext
      ext j
      rfl
    rw [← SSet.opFunctor.map_comp_assoc, hSnd₀, SSet.opFunctor.map_comp_assoc, hδ, hSnd₁]
    rw [← Category.assoc]
    exact congrArg (· ≫ stdSimplex.δ (0 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Every coCartesian fibration `p : E ⟶ B` lifts the initial cylinder inclusion
`SSet.ι₀ : E ⟶ E ⊗ Δ[1]` against any cylinder `g : E ⊗ Δ[1] ⟶ B` restricting to `p` on `E × {0}`. -/
private theorem exists_lift_initialCylinder_of_isCocartesianFibration {E B : SSet.{u}}
    {p : E ⟶ B} (hp : IsCocartesianFibration p) (g : E ⊗ (Δ[1] : SSet.{u}) ⟶ B)
    (hg : SSet.ι₀ ≫ g = p) :
    ∃ F : E ⊗ (Δ[1] : SSet.{u}) ⟶ E, SSet.ι₀ ≫ F = 𝟙 E ∧ F ≫ p = g := by
  let gOp : SSet.opFunctor.obj E ⊗ (Δ[1] : SSet.{u}) ⟶ SSet.opFunctor.obj B :=
    (opCylinderIso E).inv ≫ SSet.opFunctor.map g
  have hgOp : SSet.ι₁ ≫ gOp = SSet.opFunctor.map p := by
    dsimp only [gOp]
    rw [← opFunctor_map_ι₀_comp_opCylinderIso E, Category.assoc, Iso.hom_inv_id_assoc,
      ← SSet.opFunctor.map_comp, hg]
  obtain ⟨FOp, hFOp₀, hFOp₁⟩ :=
    exists_lift_terminalCylinder_of_isCartesianFibration hp gOp hgOp
  let F : E ⊗ (Δ[1] : SSet.{u}) ⟶ E :=
    SSet.opEquivalence.functor.preimage ((opCylinderIso E).hom ≫ FOp)
  have hF_map : SSet.opFunctor.map F = (opCylinderIso E).hom ≫ FOp :=
    SSet.opEquivalence.functor.map_preimage _
  refine ⟨F, ?_, ?_⟩
  · apply SSet.opEquivalence.functor.map_injective
    change SSet.opFunctor.map (SSet.ι₀ ≫ F) = SSet.opFunctor.map (𝟙 E)
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_id, hF_map, ← Category.assoc,
      opFunctor_map_ι₀_comp_opCylinderIso E, hFOp₀]
  · apply SSet.opEquivalence.functor.map_injective
    change SSet.opFunctor.map (F ≫ p) = SSet.opFunctor.map g
    rw [SSet.opFunctor.map_comp, hF_map, Category.assoc, hFOp₁]
    simp [gOp]

/-- The deformation step of `LeftFibrationSmooth.pullback_deformation`, requiring only a
coCartesian fibration `p : E ⟶ B`. -/
private theorem pullback_deformation_of_isCocartesianFibration {A B E T : SSet.{u}}
    {i : A ⟶ B} [Mono i] {p : E ⟶ B} {j : T ⟶ E} {a : T ⟶ A}
    (sq : IsPullback a j i p) (hp : IsCocartesianFibration p)
    (H : B ⊗ (Δ[1] : SSet.{u}) ⟶ B) (h₀ : SSet.ι₀ ≫ H = 𝟙 B)
    (r : B ⟶ A) (hr : r ≫ i = SSet.ι₁ ≫ H)
    (G : A ⊗ (Δ[1] : SSet.{u}) ⟶ A) (hg : G ≫ i = (i ▷ (Δ[1] : SSet.{u})) ≫ H) :
    rightAnodyneExtensions j := by
  have : Mono j := sq.flip.mono_fst_of_mono
  obtain ⟨F, hF₀, hF₁⟩ :=
    exists_lift_initialCylinder_of_isCocartesianFibration hp ((p ▷ Δ[1]) ≫ H) (by
      rw [SSet.ι₀_comp_assoc, h₀, Category.comp_id])
  have h₁ : (p ≫ r) ≫ i = (SSet.ι₁ ≫ F) ≫ p := by
    rw [Category.assoc, hr, Category.assoc, hF₁, SSet.ι₁_comp_assoc]
  have hrel : ((a ▷ Δ[1]) ≫ G) ≫ i = ((j ▷ Δ[1]) ≫ F) ≫ p := by
    rw [Category.assoc, hg, Category.assoc, hF₁, ← comp_whiskerRight_assoc,
      sq.w, comp_whiskerRight_assoc]
  exact rightAnodyneExtensions_of_deformation j (sq.lift _ _ h₁) F (sq.lift _ _ hrel)
    hF₀ (sq.lift_snd _ _ _).symm (sq.lift_snd _ _ _).symm

/-- **HTT Proposition 4.1.2.15.** Every coCartesian fibration of simplicial sets is smooth. -/
theorem isSmooth_of_isCocartesianFibration {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) : IsSmooth p := by
  rw [isSmooth_iff_smoothMaps, smoothMaps_iff_rightHornPullbacks]
  intro n i hi b
  let B := (Δ[n + 1] : SSet.{u})
  let A := horn.{u} (n + 1) i
  let H := rightHornPrismClamp.{u} n i
  let T := terminalFace.{u}
  let U := A.unionProd T
  let R := Subcomplex.lift (U.ι ≫ H) (range_rightHornPrismClamp n i hi)
  have hR : R ≫ A.ι = U.ι ≫ H := Subcomplex.lift_ι _ _
  let z := stdSimplex.isTerminalObj₀.from B ≫ terminalFaceVertexIso.hom
  let e := lift (𝟙 B) z ≫ Subcomplex.unionProd.ι₁ A T
  have he : e ≫ U.ι = SSet.ι₁ := by
    dsimp only [e, U]
    rw [Category.assoc, Subcomplex.unionProd.ι₁_ι]
    apply CartesianMonoidalCategory.hom_ext
    · simp [B]
    · simp [B, T, z, terminalFaceVertexIso_hom_ι, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  let j : Over.mk (A.ι ≫ b) ⟶ Over.mk b := Over.homMk A.ι rfl
  have sq : IsPullback (pullback.fst (A.ι ≫ b) p) ((Over.pullback p).map j).left A.ι
      (pullback.fst b p) := by
    refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback b p)
    · have eW : ((Over.pullback p).map j).left ≫ pullback.snd b p =
          pullback.snd (A.ι ≫ b) p := Over.w _
      rw [eW]
      exact IsPullback.of_hasPullback _ _
    · exact (pullback.lift_fst (pullback.fst (A.ι ≫ b) p ≫ A.ι)
        (pullback.snd (A.ι ≫ b) p) _).symm
  have hpPb : IsCocartesianFibration (pullback.fst b p) :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback b p).flip hp
  refine pullback_deformation_of_isCocartesianFibration sq hpPb H (rightHornPrismClamp_lower n i)
    (e ≫ R) ?_ (Subcomplex.unionProd.ι₂ A T ≫ R) ?_
  · rw [Category.assoc, hR, ← Category.assoc, he]
  · rw [Category.assoc, hR, ← Category.assoc, Subcomplex.unionProd.ι₂_ι]

/-- **Dual of HTT Proposition 4.1.2.15.** Every Cartesian fibration of simplicial sets is proper. -/
theorem isProper_of_isCartesianFibration {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) : IsProper p := by
  have hpOp : IsCocartesianFibration (SSet.opFunctor.map p) := by
    rw [IsCocartesianFibration]
    let ε := SSet.opEquivalence.{u}.counitIso
    have hsq : IsPullback (ε.hom.app X) (SSet.opFunctor.map (SSet.opFunctor.map p)) p (ε.hom.app S) :=
      isPullback_of_horiz_isIso
        (by
          change ε.hom.app X ≫ p = SSet.opFunctor.map (SSet.opFunctor.map p) ≫ ε.hom.app S
          exact (ε.hom.naturality p).symm)
        (NatIso.isIso_app_of_isIso ε.hom X) (NatIso.isIso_app_of_isIso ε.hom S)
    exact isCartesianFibration_of_isPullback hsq hp
  exact isSmooth_of_isCocartesianFibration hpOp

/-- Cofinal maps pull back to cofinal maps along any coCartesian fibration
(HTT Remark 4.1.2.10 + Proposition 4.1.2.15). -/
theorem IsCofinal.of_isPullback_isCocartesianFibration {X' X S' S : SSet.{u}}
    {f' : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {f : S' ⟶ S}
    (sq : IsPullback p' f' f p) (hf : IsCofinal f) (hp : IsCocartesianFibration p) :
    IsCofinal f' :=
  hf.of_isPullback_isSmooth sq (isSmooth_of_isCocartesianFibration hp)

/-- Left cofinal maps pull back to left cofinal maps along any Cartesian fibration
(dual of HTT Remark 4.1.2.10 + Proposition 4.1.2.15). -/
theorem IsLeftCofinal.of_isPullback_isCartesianFibration {X' X S' S : SSet.{u}}
    {f' : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {f : S' ⟶ S}
    (sq : IsPullback p' f' f p) (hf : IsLeftCofinal f) (hp : IsCartesianFibration p) :
    IsLeftCofinal f' :=
  IsLeftCofinal.of_isPullback_isProper sq hf (isProper_of_isCartesianFibration hp)

end CocartesianSmooth

/-! ### Section 4: Lemma 4.1.3.2 (Cartesian fibrations with weakly contractible fibers are cofinal) -/

section Lemma4132

/-- Pulling back a fixed map `p : U ⟶ S` along maps into `S` preserves monomorphisms. -/
private theorem mono_pullback_map_left {U S : SSet.{u}} (p : U ⟶ S)
    {A B : Over S} (i : A ⟶ B) (hi : Mono i.left) :
    Mono (((Over.pullback p).map i).left) :=
  ⟨fun {W} g₁ g₂ hEq ↦ by
    have : Mono i.left := hi
    apply pullback.hom_ext
    · have h1 := congrArg (· ≫ pullback.fst B.hom p) hEq
      simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst] at h1
      exact (cancel_mono i.left).1 (by simpa [Category.assoc] using h1)
    · have h2 := congrArg (· ≫ pullback.snd B.hom p) hEq
      simpa only [Category.assoc, Over.pullback_map_left, pullback.lift_snd] using h2⟩

/-- Pulling back a fixed map `p : U ⟶ S` along a coproduct of maps into `S` preserves right
cofinality. -/
private theorem isRightCofinal_pullback_coproduct {U S : SSet.{u}} (p : U ⟶ S)
    {I : Type u} {F : I → SSet.{u}} (g : (∐ F) ⟶ S)
    (hF : ∀ i, IsRightCofinal (pullback.fst (Sigma.ι F i ≫ g) p)) :
    IsRightCofinal (pullback.fst g p) := by
  have : (Over.pullback p).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint p
  let Dbase : Discrete I ⥤ Over S :=
    Discrete.functor (fun i ↦ Over.mk (Sigma.ι F i ≫ g))
  let cBase : Cocone Dbase :=
    { pt := Over.mk g
      ι := Discrete.natTrans (fun i ↦ Over.homMk (Sigma.ι F i.as) rfl) }
  have hcBase : IsColimit cBase :=
    { desc := fun s ↦ Over.homMk (Sigma.desc (fun i ↦ (s.ι.app ⟨i⟩).left)) (by
        apply Sigma.hom_ext
        intro i
        rw [Sigma.ι_comp_desc_assoc]
        exact Over.w (s.ι.app ⟨i⟩))
      fac := fun s ⟨i⟩ ↦ Over.OverMorphism.ext (Sigma.ι_comp_desc _ i)
      uniq := fun s m hm ↦ Over.OverMorphism.ext (by
        apply Sigma.hom_ext
        intro i
        change Sigma.ι F i ≫ m.left = Sigma.ι F i ≫ Sigma.desc (fun i ↦ (s.ι.app ⟨i⟩).left)
        rw [Sigma.ι_comp_desc]
        exact congrArg Over.Hom.left (hm ⟨i⟩)) }
  let cPb := (Over.pullback p ⋙ Over.forget U).mapCocone cBase
  have hcPb : IsColimit cPb := isColimitOfPreserves (Over.pullback p ⋙ Over.forget U) hcBase
  let cTgt := (Over.forget S).mapCocone cBase
  have hcTgt : IsColimit cTgt := isColimitOfPreserves (Over.forget S) hcBase
  let α : (Dbase ⋙ Over.pullback p ⋙ Over.forget U) ⟶ (Dbase ⋙ Over.forget S) :=
    Discrete.natTrans (fun i ↦ pullback.fst (Sigma.ι F i.as ≫ g) p)
  exact isRightCofinal_of_isColimit_of_isDiscrete hcTgt hcPb α (pullback.fst g p)
    (fun i ↦ by
      dsimp only [cPb, cTgt, cBase, Dbase, α, Functor.mapCocone_ι_app, Discrete.natTrans_app,
        Over.forget_map, Functor.comp_map, Over.pullback_map_left, Over.homMk_left]
      exact pullback.lift_fst _ _ _)
    (fun i ↦ hF i.as)

/-- Pulling back a fixed map `p : U ⟶ S` along an arbitrary base map `b : T ⟶ S`: if `p` is
cofinal after base change along every simplex `σ : Δ[n] ⟶ S`, then `p` is cofinal over every
object `T ⟶ S` in `Over S` (by skeletal gluing on `T`, mirroring `SkeletalCofinality`). -/
private theorem isRightCofinal_pullback_skeleton {U S : SSet.{u}} (p : U ⟶ S)
    (hSimp : ∀ (n : ℕ) (σ : (Δ[n] : SSet.{u}) ⟶ S), IsRightCofinal (pullback.fst σ p))
    (n : ℕ) (T : Over S) :
    IsRightCofinal (pullback.fst
      ((SSet.skeletonOfMono (Subcomplex.ι (⊥ : T.left.Subcomplex)) n).ι ≫
        T.hom) p) := by
  have : (Over.pullback p).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint p
  induction n generalizing T with
  | zero =>
    have hInit : IsInitial
        ((SSet.skeletonOfMono
          (Subcomplex.ι (⊥ : T.left.Subcomplex)) 0 : T.left.Subcomplex) : SSet.{u}) :=
      Subcomplex.isInitialBot.ofIso (SSet.relativeCellComplex T.left).isoBot.symm
    let sk0 : Over S := Over.mk
      ((SSet.skeletonOfMono
        (Subcomplex.ι (⊥ : T.left.Subcomplex)) 0).ι ≫ T.hom)
    have hOverInit : IsInitial sk0 :=
      IsInitial.ofUniqueHom
        (fun Y ↦ Over.homMk (hInit.to Y.left) (hInit.hom_ext _ _))
        (fun Y f ↦ Over.OverMorphism.ext (hInit.hom_ext _ _))
    have hInitPb : IsInitial (pullback sk0.hom p) :=
      hOverInit.isInitialObj (Over.pullback p ⋙ Over.forget U)
    have : IsIso (pullback.fst sk0.hom p) := isIso_of_isInitial hInitPb hInit _
    exact (isCofinal_iff_isRightCofinal _).1 (isCofinal_of_isIso (pullback.fst sk0.hom p))
  | succ n ih =>
    let k := Subcomplex.ι (⊥ : T.left.Subcomplex)
    let D := (∂Δ[n] : SSet.{u})
    -- Every map `∂Δ[n] ⟶ S` is already its own `n`-skeleton, so `ih` applies to it.
    have hBoundary : ∀ (τ : D ⟶ S), IsRightCofinal (pullback.fst τ p) := fun τ ↦ by
      have ht : SSet.skeletonOfMono (Subcomplex.ι (⊥ : D.Subcomplex)) n = ⊤ := by
        apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ n).2
        intro d hd a _
        rw [SSet.skeletonOfMono_obj_eq_top _ hd]
        exact Set.mem_univ a
      let e : (SSet.skeletonOfMono
          (Subcomplex.ι (⊥ : D.Subcomplex)) n : SSet.{u}) ≅ D :=
        Subcomplex.eqToIso ht ≪≫ Subcomplex.topIso D
      have he : e.hom ≫ τ = (SSet.skeletonOfMono
          (Subcomplex.ι (⊥ : D.Subcomplex)) n).ι ≫ τ := by
        dsimp only [e]
        rw [Iso.trans_hom, Subcomplex.eqToIso_hom, Subcomplex.topIso_hom,
          Subcomplex.homOfLE_ι]
      let isoPb : pullback ((SSet.skeletonOfMono (Subcomplex.ι (⊥ : D.Subcomplex)) n).ι ≫ τ) p ≅
          pullback τ p :=
        asIso (pullback.map ((SSet.skeletonOfMono (Subcomplex.ι (⊥ : D.Subcomplex)) n).ι ≫ τ) p
          τ p e.hom (𝟙 U) (𝟙 S) (by rw [Category.comp_id, he]) (by simp))
      have hFact : pullback.fst τ p =
          isoPb.inv ≫
            pullback.fst ((SSet.skeletonOfMono (Subcomplex.ι (⊥ : D.Subcomplex)) n).ι ≫ τ) p ≫
            e.hom :=
        (Iso.eq_inv_comp isoPb).2 (by dsimp only [isoPb]; simp)
      rw [hFact]
      exact ((isCofinal_iff_isRightCofinal _).1 (isCofinal_of_isIso isoPb.inv)).comp
        ((ih (Over.mk τ)).comp ((isCofinal_iff_isRightCofinal _).1 (isCofinal_of_isIso e.hom)))
    -- Assemble the pushout step for the `(n + 1)`-skeleton of `T.left` over `S`.
    let po := SSet.relativeCellComplexOfMono.isPushout k n
    let Cell := SSet.relativeCellComplexOfMono.Cell k n
    let A := ∐ (fun _ : Cell ↦ D)
    let B := ∐ (fun _ : Cell ↦ (Δ[n] : SSet.{u}))
    let skN := (SSet.skeletonOfMono k n : SSet.{u})
    let skS := (SSet.skeletonOfMono k (n + 1) : SSet.{u})
    let gS : skS ⟶ S := (SSet.skeletonOfMono k (n + 1)).ι ≫ T.hom
    let gN : skN ⟶ S := (SSet.skeletonOfMono k n).ι ≫ T.hom
    let gB : B ⟶ S := SSet.relativeCellComplexOfMono.b k n ≫ gS
    let gA : A ⟶ S := SSet.relativeCellComplexOfMono.l k n ≫ gB
    have hNA : SSet.relativeCellComplexOfMono.t k n ≫ gN = gA := by
      dsimp only [gA, gB, gN, gS]
      rw [← Category.assoc, ← Category.assoc,
        show SSet.relativeCellComplexOfMono.t k n ≫
            (SSet.skeletonOfMono k n).ι =
          (SSet.relativeCellComplexOfMono.t k n ≫ SSet.relativeCellComplexOfMono.r k n) ≫
            (SSet.skeletonOfMono k (n + 1)).ι from by
          rw [Category.assoc]
          congr 1,
        po.w, Category.assoc]
    have hNS : SSet.relativeCellComplexOfMono.r k n ≫ gS = gN := by
      dsimp only [gN, gS]
      rw [← Category.assoc]
      rfl
    let poPb := isPushout_pullback_of_isPushout po gA gN gB gS hNA rfl hNS rfl p
    have hMonoL : Mono (SSet.relativeCellComplexOfMono.l k n) :=
      inferInstanceAs (Mono (Limits.Sigma.map _))
    let lOver : Over.mk gA ⟶ Over.mk gB :=
      Over.homMk (SSet.relativeCellComplexOfMono.l k n) rfl
    have : Mono (((Over.pullback p).map lOver).left) :=
      mono_pullback_map_left p lOver hMonoL
    have hCofA : IsRightCofinal (pullback.fst gA p) :=
      isRightCofinal_pullback_coproduct p gA (fun _ ↦ hBoundary _)
    have hCofB : IsRightCofinal (pullback.fst gB p) :=
      isRightCofinal_pullback_coproduct p gB (fun _ ↦ hSimp n _)
    have hCofN : IsRightCofinal (pullback.fst gN p) := ih T
    have ha : ((Over.pullback p).map
          (Over.homMk (SSet.relativeCellComplexOfMono.t k n) hNA : Over.mk gA ⟶ Over.mk gN)).left ≫
        pullback.fst gN p = pullback.fst gA p ≫ SSet.relativeCellComplexOfMono.t k n :=
      pullback.lift_fst _ _ _
    have hi : ((Over.pullback p).map
          (Over.homMk (SSet.relativeCellComplexOfMono.l k n) rfl : Over.mk gA ⟶ Over.mk gB)).left ≫
        pullback.fst gB p = pullback.fst gA p ≫ SSet.relativeCellComplexOfMono.l k n :=
      pullback.lift_fst _ _ _
    have hj : ((Over.pullback p).map
          (Over.homMk (SSet.relativeCellComplexOfMono.r k n) hNS : Over.mk gN ⟶ Over.mk gS)).left ≫
        pullback.fst gS p = pullback.fst gN p ≫ SSet.relativeCellComplexOfMono.r k n :=
      pullback.lift_fst _ _ _
    have hb : ((Over.pullback p).map
          (Over.homMk (SSet.relativeCellComplexOfMono.b k n) rfl : Over.mk gB ⟶ Over.mk gS)).left ≫
        pullback.fst gS p = pullback.fst gB p ≫ SSet.relativeCellComplexOfMono.b k n :=
      pullback.lift_fst _ _ _
    exact isRightCofinal_of_isPushout po poPb
      (αA := pullback.fst gA p) (αB := pullback.fst gB p) (αT := pullback.fst gN p)
      (pullback.fst gS p) ha hi hj hb hCofA hCofB hCofN

/-- **Skeletal reduction for cofinality.** A map `p : U ⟶ S` of simplicial sets is cofinal if
every base change `pullback.fst σ p : pullback σ p ⟶ Δ[n]` along a simplex `σ : Δ[n] ⟶ S` is
cofinal. -/
theorem isCofinal_of_pullback_stdSimplex {U S : SSet.{u}} (p : U ⟶ S)
    (h : ∀ (n : ℕ) (σ : (Δ[n] : SSet.{u}) ⟶ S), IsCofinal (pullback.fst σ p)) :
    IsCofinal p := by
  have : (Over.pullback p).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint p
  have hSimp : ∀ (n : ℕ) (σ : (Δ[n] : SSet.{u}) ⟶ S), IsRightCofinal (pullback.fst σ p) :=
    fun n σ ↦ (isCofinal_iff_isRightCofinal _).1 (h n σ)
  let R := SSet.relativeCellComplex S
  let D : ℕ ⥤ Over S :=
    { obj := fun n ↦ Over.mk (R.incl.app n)
      map := fun {m n} f ↦ Over.homMk (R.F.map f) (by
        change R.F.map f ≫ R.incl.app n = R.incl.app m
        exact R.incl.naturality f)
      map_id := fun _ ↦ Over.OverMorphism.ext (R.F.map_id _)
      map_comp := fun {X Y Z} f g ↦ Over.OverMorphism.ext (R.F.map_comp f g) }
  let cOver : Cocone D :=
    { pt := Over.mk (𝟙 S)
      ι :=
        { app := fun n ↦ Over.homMk (R.incl.app n) (Category.comp_id _)
          naturality := fun m n f ↦ Over.OverMorphism.ext (by
            change R.F.map f ≫ R.incl.app n = R.incl.app m ≫ 𝟙 S
            exact R.incl.naturality f) } }
  have hcOver : IsColimit cOver :=
    { desc := fun s ↦
        let s' : Cocone R.F :=
          { pt := s.pt.left
            ι :=
              { app := fun n ↦ (s.ι.app n).left
                naturality := fun m n f ↦ by
                  simpa [D] using congrArg Over.Hom.left (s.ι.naturality f) } }
        Over.homMk (R.isColimit.desc s')
          (R.isColimit.hom_ext fun n ↦ by
            change R.incl.app n ≫ R.isColimit.desc s' ≫ s.pt.hom = R.incl.app n ≫ 𝟙 S
            rw [R.isColimit.fac_assoc s' n]
            exact (Over.w (s.ι.app n)).trans (@Category.comp_id SSet _ _ S (R.incl.app n)).symm)
      fac := fun s n ↦ Over.OverMorphism.ext (R.isColimit.fac
        { pt := s.pt.left
          ι :=
            { app := fun k ↦ (s.ι.app k).left
              naturality := fun m k f ↦ by
                simpa [D] using congrArg Over.Hom.left (s.ι.naturality f) } } n)
      uniq := fun s m hm ↦ Over.OverMorphism.ext (R.isColimit.uniq
        { pt := s.pt.left
          ι :=
            { app := fun k ↦ (s.ι.app k).left
              naturality := fun m k f ↦ by
                simpa [D] using congrArg Over.Hom.left (s.ι.naturality f) } }
        m.left fun n ↦ congrArg Over.Hom.left (hm n)) }
  let cPb := (Over.pullback p ⋙ Over.forget U).mapCocone cOver
  have hcPb : IsColimit cPb := isColimitOfPreserves (Over.pullback p ⋙ Over.forget U) hcOver
  let α : (D ⋙ Over.pullback p ⋙ Over.forget U) ⟶ R.F :=
    { app := fun n ↦ pullback.fst (R.incl.app n) p
      naturality := fun m n f ↦ by
        change ((Over.pullback p).map (D.map f)).left ≫ pullback.fst (R.incl.app n) p =
          pullback.fst (R.incl.app m) p ≫ R.F.map f
        dsimp only [Over.pullback_map_left, D, Over.mk_hom, Over.homMk_left]
        exact pullback.lift_fst _ _ _ }
  have hRightId : IsRightCofinal (pullback.fst (𝟙 S) p) :=
    isRightCofinal_of_isColimit_nat R.isColimit hcPb
      (fun n ↦ inferInstanceAs
        (Mono (SSet.relativeCellComplexOfMono.r (Subcomplex.ι (⊥ : S.Subcomplex)) n)))
      (fun n ↦ mono_pullback_map_left p (D.map (homOfLE (Nat.le_add_right n 1)))
        (inferInstanceAs
          (Mono (SSet.relativeCellComplexOfMono.r (Subcomplex.ι (⊥ : S.Subcomplex)) n))))
      α (pullback.fst (𝟙 S) p)
      (fun n ↦ by
        change ((Over.pullback p).map (cOver.ι.app n)).left ≫ pullback.fst (𝟙 S) p =
          pullback.fst (R.incl.app n) p ≫ R.incl.app n
        dsimp only [Over.pullback_map_left, cOver, D, Over.mk_hom, Over.homMk_left]
        exact pullback.lift_fst _ _ _)
      (fun n ↦ by
        let ιn : (SSet.skeletonOfMono (Subcomplex.ι (⊥ : S.Subcomplex)) n : SSet.{u}) ⟶ S :=
          (SSet.skeletonOfMono (Subcomplex.ι (⊥ : S.Subcomplex)) n).ι
        change IsRightCofinal (pullback.fst ιn p)
        have hEq : ιn = ιn ≫ 𝟙 S := (Category.comp_id ιn).symm
        rw [hEq]
        exact isRightCofinal_pullback_skeleton p hSimp n (Over.mk (𝟙 S)))
  -- Identify `pullback.fst (𝟙 S) p : pullback (𝟙 S) p ⟶ S` with `p : U ⟶ S`.
  let e : U ≅ pullback (𝟙 S) p :=
    { hom := pullback.lift p (𝟙 U) (by simp)
      inv := pullback.snd (𝟙 S) p
      hom_inv_id := by simp
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
          exact pullback.condition.symm.trans (Category.comp_id _)
        · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp] }
  have hp_eq : p = e.hom ≫ pullback.fst (𝟙 S) p := by simp [e]
  rw [isCofinal_iff_isRightCofinal, hp_eq]
  exact ((isCofinal_iff_isRightCofinal _).1
    (@isCofinal_of_isIso _ _ e.hom (Iso.isIso_hom e))).comp hRightId

/-- Left anodyne maps are weak homotopy equivalences (`simplicialGeometricWeakEquivalences`). -/
private theorem simplicialGeometricWeakEquivalences_of_leftAnodyne {A B : SSet.{u}}
    {i : A ⟶ B} (hi : leftAnodyneExtensions i) :
    simplicialGeometricWeakEquivalences i :=
  simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (leftAnodyneExtensions_le_anodyneExtensions _ hi)

/-- **HTT Lemma 4.1.3.2** over a quasicategory base `D`: a Cartesian fibration `p : U ⟶ D` with
weakly contractible fibers is cofinal. -/
private theorem isCofinal_of_isCartesianFibration_of_quasicategory {U D : SSet.{u}}
    [D.Quasicategory] {p : U ⟶ D} (hp : IsCartesianFibration p)
    (hFib : ∀ d : D _⦋0⦌, IsWeaklyContractible (pullback p (SSet.const d : Δ[0] ⟶ D))) :
    IsCofinal p := by
  rw [isCofinal_iff_isWeaklyContractible_pullback]
  intro d
  -- Switch from Book `simplicialUndercategory` to shared `joinExtensions` to use
  -- `isInitial_pointUndercategoryIdentity`.
  let projB := simplicialUndercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)
  let projS := joinExtensionsProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)
  let eUnd : simplicialUndercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) ≅
      LeanFormalizations.Quasicategories.joinExtensions (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) :=
    simplicialUndercategoryIsoShared (SSet.const d)
  let ePb : pullback p projB ≅ pullback p projS :=
    asIso (pullback.map p projB p projS (𝟙 U) eUnd.hom (𝟙 D) (by simp)
      (by simp [projB, projS, eUnd, simplicialUndercategoryIsoShared_projection]))
  rw [isWeaklyContractible_iff_of_iso ePb]
  -- Pull back the left-anodyne inclusion `Δ[0] ⟶ D_{d/}` along the proper map `p`.
  let ι : Over.mk (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) ⟶ Over.mk projS :=
    Over.homMk (SSet.const (pointUndercategoryIdentity d))
      (pointUndercategoryIdentity_comp_projection d)
  have hLeftAnod : leftAnodyneExtensions ι.left :=
    (isInitial_pointUndercategoryIdentity d).leftAnodyneExtensions_point
  have hProper : smoothMaps (SSet.opFunctor.map p) :=
    (isProper_iff_smoothMaps_op p).1 (isProper_of_isCartesianFibration hp)
  have hPbLeft : leftAnodyneExtensions (((Over.pullback p).map ι).left) :=
    (smoothMaps_op_iff_preserves_leftAnodyne p).1 hProper ι hLeftAnod
  -- `pullback (const d) p ≅ pullback p (const d)` and `pullback projS p ≅ pullback p projS`.
  let f : pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) ⟶ pullback p projS :=
    (pullbackSymmetry p (SSet.const d)).hom ≫
      ((Over.pullback p).map ι).left ≫
      (pullbackSymmetry projS p).hom
  have hf : leftAnodyneExtensions f :=
    LeanFormalizations.Quasicategories.leftFibrations.llp.comp_mem _ _
      (LeanFormalizations.Quasicategories.leftFibrations.llp.of_isIso _)
      (LeanFormalizations.Quasicategories.leftFibrations.llp.comp_mem _ _
        hPbLeft (LeanFormalizations.Quasicategories.leftFibrations.llp.of_isIso _))
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_leftAnodyne hf)).1 (hFib d)

/-- **HTT Lemma 4.1.3.2.** Let `p : U ⟶ S` be a Cartesian fibration of simplicial sets such that
for every vertex `s` of `S`, the fiber `pullback p (SSet.const s)` is weakly contractible.
Then `p` is cofinal. -/
theorem isCofinal_of_isCartesianFibration_of_isWeaklyContractible_fibers {U S : SSet.{u}}
    {p : U ⟶ S} (hp : IsCartesianFibration p)
    (hFib : ∀ s : S _⦋0⦌, IsWeaklyContractible (pullback p (SSet.const s : Δ[0] ⟶ S))) :
    IsCofinal p := by
  refine isCofinal_of_pullback_stdSimplex p fun n σ ↦ ?_
  have hpσ : IsCartesianFibration (pullback.fst σ p) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback σ p).flip hp
  refine isCofinal_of_isCartesianFibration_of_quasicategory hpσ fun d ↦ ?_
  -- The fiber of `pullback.fst σ p` over `d` is isomorphic to the fiber of `p` over `σ(d)`.
  let sq := (IsPullback.of_hasPullback (pullback.fst σ p)
    (SSet.const d : (Δ[0] : SSet.{u}) ⟶ Δ[n])).paste_horiz
    (IsPullback.of_hasPullback σ p).flip
  have hComp : (SSet.const d : (Δ[0] : SSet.{u}) ⟶ Δ[n]) ≫ σ =
      SSet.const (σ.app (op ⦋0⦌) d) :=
    SSet.const_comp d σ
  let e : pullback (pullback.fst σ p) (SSet.const d : (Δ[0] : SSet.{u}) ⟶ Δ[n]) ≅
      pullback p (SSet.const (σ.app (op ⦋0⦌) d) : (Δ[0] : SSet.{u}) ⟶ S) :=
    sq.isoPullback ≪≫ eqToIso (congrArg (fun v : (Δ[0] : SSet.{u}) ⟶ S ↦ pullback p v) hComp)
  exact (isWeaklyContractible_iff_of_iso e).2 (hFib (σ.app (op ⦋0⦌) d))

/-- A map is left cofinal iff its simplicial opposite is right cofinal. -/
private theorem isLeftCofinal_iff_op_isRightCofinal {U S : SSet.{u}} (p : U ⟶ S) :
    IsLeftCofinal p ↔ IsRightCofinal (SSet.opFunctor.map p) := by
  let F := factorizationData leftAnodyneExtensions LeanFormalizations.Quasicategories.leftFibrations p
  let Fop : MapFactorizationData rightAnodyneExtensions
      LeanFormalizations.Quasicategories.rightFibrations (SSet.opFunctor.map p) :=
    { Z := SSet.opFunctor.obj F.Z
      i := SSet.opFunctor.map F.i
      p := SSet.opFunctor.map F.p
      fac := by rw [← SSet.opFunctor.map_comp, F.fac]
      hi := (leftAnodyneExtensions_iff_op_rightAnodyneExtensions F.i).1 F.hi
      hp := (LeanFormalizations.Quasicategories.leftFibrations_iff_op_rightFibrations F.p).1 F.hp }
  rw [LeanFormalizations.Quasicategories.isLeftCofinal_iff_rlp_leftFactor p F,
    LeanFormalizations.Quasicategories.isRightCofinal_iff_rlp_rightFactor (SSet.opFunctor.map p) Fop]
  exact (LeanFormalizations.Quasicategories.rlp_monomorphisms_op_iff F.p).symm

/-- **Dual of HTT Lemma 4.1.3.2.** Let `p : U ⟶ S` be a coCartesian fibration of simplicial sets
such that for every vertex `s` of `S`, the fiber `pullback p (SSet.const s)` is weakly contractible.
Then `p` is left cofinal. -/
theorem isLeftCofinal_of_isCocartesianFibration_of_isWeaklyContractible_fibers {U S : SSet.{u}}
    {p : U ⟶ S} (hp : IsCocartesianFibration p)
    (hFib : ∀ s : S _⦋0⦌, IsWeaklyContractible (pullback p (SSet.const s : Δ[0] ⟶ S))) :
    IsLeftCofinal p := by
  -- Pass to the simplicial opposite `pᵒᵖ : Uᵒᵖ ⟶ Sᵒᵖ`, which is a Cartesian fibration.
  have hOpCof : IsCofinal (SSet.opFunctor.map p) := by
    refine isCofinal_of_isCartesianFibration_of_isWeaklyContractible_fibers hp fun s ↦ ?_
    let s₀ : S _⦋0⦌ := SSet.opObjEquiv s
    have hs : (SSet.const s : (Δ[0] : SSet.{u}) ⟶ SSet.opFunctor.obj S) =
        (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫
          SSet.opFunctor.map (SSet.const s₀ : (Δ[0] : SSet.{u}) ⟶ S) := by
      apply SSet.hom_ext
      intro n
      ext x
      rfl
    have hFibOp : IsWeaklyContractible (SSet.opFunctor.obj (pullback p (SSet.const s₀))) :=
      (isWeaklyContractible_op_iff _).2 (hFib s₀)
    have : PreservesLimit (cospan p (SSet.const s₀ : (Δ[0] : SSet.{u}) ⟶ S)) SSet.opFunctor :=
      inferInstanceAs (PreservesLimit _ SSet.opEquivalence.functor)
    let e : pullback (SSet.opFunctor.map p) (SSet.const s : (Δ[0] : SSet.{u}) ⟶ SSet.opFunctor.obj S) ≅
        SSet.opFunctor.obj (pullback p (SSet.const s₀ : (Δ[0] : SSet.{u}) ⟶ S)) :=
      (asIso (pullback.map (SSet.opFunctor.map p) (SSet.const s)
          (SSet.opFunctor.map p) (SSet.opFunctor.map (SSet.const s₀))
          (𝟙 _) (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv (𝟙 _) (by simp)
          (by rw [hs, Category.comp_id]))) ≪≫
        (PreservesPullback.iso SSet.opFunctor p (SSet.const s₀)).symm
    exact (isWeaklyContractible_iff_of_iso e).2 hFibOp
  exact (isLeftCofinal_iff_op_isRightCofinal p).2
    ((isCofinal_iff_isRightCofinal _).1 hOpCof)

end Lemma4132

end

end HigherToposTheory

module

public import HigherToposTheory.Chapter6.RelativeHomotopyInfinityToposExactness
public import HigherToposTheory.Chapter6.ArrowShapePushoutPullbacks
import all HigherToposTheory.Chapter6.RelativeHomotopyInfinityToposExactness
import all HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import all HigherToposTheory.Chapter6.ArrowShapePushoutPullbacks
import all HigherToposTheory.Chapter6.PullbackObjects
import all HigherToposTheory.Chapter6.FiberwiseEquivalences
import all HigherToposTheory.Chapter6.SelfProductSquares
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusInvertsHigherSpheres
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import HigherToposTheory.Chapter7.EffectiveEpimorphismZeroTruncation
import HigherToposTheory.Chapter7.SpacesConnectivityInduction

/-!
# A pointed degree-zero operation and orbit exactness in an ∞-topos

Given an ∞-topos `X`, a morphism `f : Edge x y` in `X`, and a realization
`S : RelativeHomotopySeq f` in `pointSlice X x`, this module constructs a pointed operation
and proves the following results toward HTT Remark 6.5.1.5.
- `act : S.pullObj 1 × S.relObj 0 ⟶ S.relObj 0` in `pointSlice X x` and in the ordinary topos
  `discreteObjectsCategory (pointSlice X x)`,
- **Unit law:** `⟨pt_G, id_F⟩ ≫ act = id_F`,
- **`δ₁`-compatibility:** `⟨id_G, pt_F⟩ ≫ act = S.δMap 0`,
- **`i₀`-invariance:** `act ≫ S.iMap 0 = prF ≫ S.iMap 0`,
- **Orbit exactness:** `⟨prF, act⟩ : S.pullObj 1 × S.relObj 0 ⟶ S.relObj 0 ×_{S.domObj 0} S.relObj 0`
  is an effective epimorphism in `pointSlice X x` (`IsEffectiveEpimorphism`) and in the ordinary
  topos `discreteObjectsCategory (pointSlice X x)` (`CategoryTheory.EffectiveEpi`).

Compatibility with multiplication on the degree-one group remains open.

## Method

Using `degZeroActShape = arrowShape (equatorUpper 0 ≫ upperSphere 0)` and its two pushout
decompositions (`isPushout_degZeroAct_prod` and `isPushout_degZeroAct_pair` from
`ArrowShapePushoutPullbacks`), `exists_isPullbackSquare_edgeConeEval_of_isPushout` exhibits
the limit `lim(degZeroActShape)` in `E := pointSlice X x` simultaneously as the product
`G_raw × F_raw` and as the self-pullback `F_raw ×_{D_raw} F_raw`.
Pure ∞-topos connectivity in `E` then shows that:
1. `τ_G × τ_F : G_raw × F_raw ⟶ G × F` is `1`-connective onto a `0`-truncated object, hence a
   `0`-truncation in `E`, so the upper-hemisphere projection `F_raw ×_{D_raw} F_raw ⟶ F_raw`
   descends uniquely to `act : G × F ⟶ F`.
2. The natural comparison `F_raw ×_{D_raw} F_raw ⟶ F ×_D F` factors through a pullback of the
   relative diagonal `Δ_{τ_D} : D_raw ⟶ D_raw ×_D D_raw` (which is `0`-connective by HTT
   Proposition 6.5.1.18, `IsInfinityTopos.isNConnective_iff_of_relativeDiagonal`) followed by two
   pullbacks of `τ_F` (which are `1`-connective), hence is `0`-connective. Cancellation against
   `τ_G × τ_F` yields `IsEffectiveEpimorphism ⟨prF, act⟩`, and HTT Proposition 7.2.1.14
   (`IsInfinityTopos.effectiveEpi_homMk_iff_isEffectiveEpimorphism`) transfers this to
   `CategoryTheory.EffectiveEpi` in `discreteObjectsCategory E`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.RelativeHomotopySequence

universe u

public section

noncomputable section

/-! ### Section 1: Pure ∞-topos pullback and connectivity infrastructure -/

section InfinityToposPullbackConnectivity

variable {E : SSet.{u + 1}} [E.Quasicategory]

/-- Any pullback square in `E` between `0`-truncated objects admitting a compatibility edge
`w : b ⟶ a` (`w ≫ ac = bc`) has `0`-truncated apex and yields an ordinary `CategoryTheory.IsPullback`
in `discreteObjectsCategory E`. -/
theorem isPullbackSquare_to_discreteObjectsCategory
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ E} (hs : IsPullbackSquare s)
    {x a b c : E _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc)
    (ha : IsTruncatedObject 0 a) (hb : IsTruncatedObject 0 b) (hc : IsTruncatedObject 0 c)
    (w : Edge b a) (hw : homMk w ≫ homMk ac = homMk bc) :
    ∃ (hx : IsTruncatedObject 0 x),
      IsPullback (homMk (discreteEdgeOf xa hx ha))
        (homMk (discreteEdgeOf xb hx hb))
        (homMk (discreteEdgeOf ac ha hc))
        (homMk (discreteEdgeOf bc hb hc)) := by
  let B : PointedVertex E b := ⟨a, w⟩
  let C' : PointedVertex E b := ⟨c, bc⟩
  let β : PointedMorphism B C' := ⟨ac, hw⟩
  have hCart : IsCartesianEdge (arrowEndpoint E 1) (curry s) := by
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
    exact hs
  have hBot : curry s ≫ arrowEndpoint E 1 = SSet.yonedaEquiv.symm ac.edge := by
    rw [curry_arrowEndpoint]; exact h.bottom.symm
  have hTop : curry s ≫ arrowEndpoint E 0 = SSet.yonedaEquiv.symm xb.edge := by
    rw [curry_arrowEndpoint]; exact h.top.symm
  have hLeft : arrowVertexEquiv E (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ curry s)) =
      SSet.yonedaEquiv.symm xa.edge := by
    rw [h.left]
    have h1 := arrowVertexEquiv_δ_comp (curry s) 1
    rw [uncurry_curry, stdSimplex.δ_one_eq_const, SSet.comp_const] at h1
    exact h1
  have hRight : arrowVertexEquiv E (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ curry s)) =
      SSet.yonedaEquiv.symm bc.edge := by
    rw [h.right]
    have h0 := arrowVertexEquiv_δ_comp (curry s) 0
    rw [uncurry_curry, stdSimplex.δ_zero_eq_const, SSet.comp_const] at h0
    exact h0
  let K : KernelSquare β := ⟨x, xa, xb, curry s, hCart, hBot, hTop, hLeft, hRight⟩
  exact kernelSquare_isPullback_discreteObjectsCategory K hb ha hc

private theorem exists_edge_homMk {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) : ∃ e : Edge x y, homMk e = φ :=
  exists_edge_of_homotopyCategory_hom φ

/-- Morphisms in `ho(E)` into a `0`-truncated pullback are uniquely determined by their two
projections. -/
theorem hom_ext_of_isPullbackSquare_zeroTruncated (hE : IsInfinityTopos.{u, u + 1} E)
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ E} (hs : IsPullbackSquare s)
    {x a b c : E _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc)
    (ha : IsTruncatedObject 0 a) (hb : IsTruncatedObject 0 b) (hc : IsTruncatedObject 0 c)
    (w : Edge b a) (hw : homMk w ≫ homMk ac = homMk bc)
    {y : E _⦋0⦌} {φ ψ : HomotopyCategory.mk y ⟶ HomotopyCategory.mk x}
    (h1 : φ ≫ homMk xa = ψ ≫ homMk xa) (h2 : φ ≫ homMk xb = ψ ≫ homMk xb) :
    φ = ψ := by
  let : (truncatedObjects 0 E : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨hx, hPb⟩ := isPullbackSquare_to_discreteObjectsCategory hs h ha hb hc w hw
  obtain ⟨y₀, τ, hτ, -⟩ := hE.exists_isLocalizationMorphism_truncated (n := 0) (by decide) y
  have hy₀ : IsTruncatedObject 0 y₀ :=
    ((isLocalizationMorphism_zero_iff_bijective τ).1 hτ).1
  obtain ⟨φ', hφ'⟩ :=
    ((isLocalizationMorphism_zero_iff_bijective τ).1 hτ).2 x hx |>.2 φ
  obtain ⟨ψ', hψ'⟩ :=
    ((isLocalizationMorphism_zero_iff_bijective τ).1 hτ).2 x hx |>.2 ψ
  dsimp only at hφ' hψ'
  have h1' : φ' ≫ homMk xa = ψ' ≫ homMk xa := by
    apply ((isLocalizationMorphism_zero_iff_bijective τ).1 hτ).2 a ha |>.1
    dsimp only
    rw [← Category.assoc, hφ', ← Category.assoc, hψ', h1]
  have h2' : φ' ≫ homMk xb = ψ' ≫ homMk xb := by
    apply ((isLocalizationMorphism_zero_iff_bijective τ).1 hτ).2 b hb |>.1
    dsimp only
    rw [← Category.assoc, hφ', ← Category.assoc, hψ', h2]
  obtain ⟨eφ, rfl⟩ := exists_edge_homMk φ'
  obtain ⟨eψ, rfl⟩ := exists_edge_homMk ψ'
  let I := mapHomotopyCategory (truncatedObjects 0 E).ι
  obtain ⟨ff⟩ : Nonempty I.FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 E)).ordinary
  have hEqDisc : homMk (discreteEdgeOf eφ hy₀ hx) = homMk (discreteEdgeOf eψ hy₀ hx) := by
    refine hPb.hom_ext ?_ ?_
    · apply ff.map_injective
      simp only [Functor.map_comp, I, mapHomotopyCategory_ι_homMk_discreteEdgeOf]
      exact h1'
    · apply ff.map_injective
      simp only [Functor.map_comp, I, mapHomotopyCategory_ι_homMk_discreteEdgeOf]
      exact h2'
  have hEq : homMk eφ = homMk eψ := by
    have hI := congrArg I.map hEqDisc
    change (mapHomotopyCategory (truncatedObjects 0 E).ι).map (homMk (discreteEdgeOf eφ hy₀ hx)) =
      (mapHomotopyCategory (truncatedObjects 0 E).ι).map (homMk (discreteEdgeOf eψ hy₀ hx)) at hI
    rwa [mapHomotopyCategory_ι_homMk_discreteEdgeOf,
      mapHomotopyCategory_ι_homMk_discreteEdgeOf] at hI
  rw [← hφ', ← hψ', hEq]

/-- Any `1`-connective morphism in `E` with `0`-truncated target is a `0`-truncation. -/
theorem isLocalizationMorphism_zero_of_isNConnective_one (hE : IsInfinityTopos.{u, u + 1} E)
    {a b : E _⦋0⦌} (f : Edge a b)
    (hf : IsNConnective (1 : WithBot (WithTop ℕ)) f) (hb : IsTruncatedObject 0 b) :
    IsLocalizationMorphism (truncatedObjectProperty 0 E) (SSet.yonedaEquiv.symm f.edge) := by
  rw [isLocalizationMorphism_iff_forall_isIso_nativePrecomposition]
  refine ⟨hb, fun z hz ↦ ?_⟩
  have h1 : IsNConnective (connectivityDegreeOfInt (0 + 1)) f := hf
  exact hE.connectivityAmbient.isIso_nativePrecomposition f h1 hz

/-- Every `0`-truncation in `E` is `1`-connective in `E`. -/
theorem isNConnective_one_of_isLocalizationMorphism_zero (hE : IsInfinityTopos.{u, u + 1} E)
    {a b : E _⦋0⦌} (τ : Edge a b)
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 E) (SSet.yonedaEquiv.symm τ.edge)) :
    IsNConnective (1 : WithBot (WithTop ℕ)) τ :=
  hE.isNConnective_of_isLocalizationMorphism (n := 0) (by decide) hτ

omit [E.Quasicategory] in
private theorem isNConnective_top_of_isPullbackSquare (hE : IsInfinityTopos.{u, u + 1} E)
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ E} (hs : IsPullbackSquare s)
    {x a b c : E _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) {n : WithBot (WithTop ℕ)} (hac : IsNConnective n ac) :
    IsNConnective n xb :=
  (hE.isNConnective_of_isPullbackSquare ((isPullbackSquare_swap s).2 hs) h.swapSelfProduct n).1 hac

/-- Pasting of pullback squares recording the top composite `homMk xb ≫ homMk bb = homMk xb'`. -/
private theorem exists_paste_with_top {C : SSet.{u}} [C.Quasicategory]
    {s₁ s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs₁ : IsPullbackSquare s₁)
    (hs₂ : IsPullbackSquare s₂) {x a b c b' c' : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {bb : Edge b b'} {cc : Edge c c'} {bc' : Edge b' c'} {ac' : Edge a c'}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₂ : IsSquareWithSides s₂ bc bb cc bc')
    (hac : homMk ac ≫ homMk cc = homMk ac') :
    ∃ (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (xb' : Edge x b'), IsPullbackSquare s ∧
      IsSquareWithSides s xa xb' ac' bc' ∧ homMk xb ≫ homMk bb = homMk xb' := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v₀, v₁, F₁, hF₁, h₁₀, h₁₁, h₁₂, h₁₃⟩ :=
    exists_edge_of_square h₁.left h₁.top h₁.bottom h₁.right
  obtain ⟨w₀, w₁, F₂, hF₂, h₂₀, h₂₁, h₂₂, h₂₃⟩ :=
    exists_edge_of_square h₂.left h₂.top h₂.bottom h₂.right
  obtain rfl : v₁ = w₀ := arrowVertex_ext (h₁₃.symm.trans h₂₀)
  have hedge {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v w) (i : Fin 2) :
      SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C i =
        SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq hac
  obtain ⟨τ, hτ₂, hτ₀, hτ⟩ := exists_triangle_of_innerFibration (arrowEndpoint C 1)
    (f := SSet.yonedaEquiv.symm F₁.edge) (g := SSet.yonedaEquiv.symm F₂.edge)
    (by rw [F₁.δ_zero_yonedaEquiv_symm, F₂.δ_one_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm t.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂, h₁₂, hedge])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, h₂₂, hedge])
  have hE : IsCartesianEdge (arrowEndpoint C 1) (stdSimplex.δ 1 ≫ τ) :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) τ
      (by rw [hτ₀]; exact isCartesianEdge_of_square hs₂ hF₂)).1
        (by rw [hτ₂]; exact isCartesianEdge_of_square hs₁ hF₁)
  let G : Edge v₀ w₁ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ τ))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← stdSimplex_δ_one_δ_two,
      Category.assoc, hτ₂, F₁.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by
      have h : (stdSimplex.δ 0 ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
          stdSimplex.δ 0 ≫ stdSimplex.δ 0 :=
        CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 0) le_rfl
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h,
        Category.assoc, hτ₀, F₂.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply])
  have hG : SSet.yonedaEquiv.symm G.edge = stdSimplex.δ 1 ≫ τ := Equiv.symm_apply_apply _ _
  have hs : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm G.edge)) := by
    rw [← isCartesianEdge_arrowTarget_iff_isPullbackSquare, hG]
    exact hE
  have hb : ac'.edge = (G.map (arrowEndpoint C 1)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← hedge, hG, Category.assoc, hτ, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁]
  have hx : (arrowEndpoint C 0).app (op ⦋0⦌) v₀ = x := by
    rw [← xa.src_eq, h₁₀]
    exact (arrowVertexEdge v₀).src_eq.symm
  have hy : (arrowEndpoint C 0).app (op ⦋0⦌) w₁ = b' := by
    rw [← bc'.src_eq, h₂₃]
    exact (arrowVertexEdge w₁).src_eq.symm
  let xb' : Edge x b' := Edge.mk (G.map (arrowEndpoint C 0)).edge
    ((G.map (arrowEndpoint C 0)).src_eq.trans hx) ((G.map (arrowEndpoint C 0)).tgt_eq.trans hy)
  let τ₀ : C _⦋2⦌ := (arrowEndpoint C 0).app (op ⦋2⦌) (SSet.yonedaEquiv τ)
  have hτ₀_d2 : C.δ (2 : Fin 3) τ₀ = xb.edge := by
    change C.δ 2 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτ₂, hedge, Equiv.apply_symm_apply, h₁₁]
  have hτ₀_d0 : C.δ (0 : Fin 3) τ₀ = bb.edge := by
    change C.δ 0 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτ₀, hedge, Equiv.apply_symm_apply, h₂₁]
  have hτ₀_d1 : C.δ (1 : Fin 3) τ₀ = xb'.edge := by
    change C.δ 1 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← hG, hedge, Equiv.apply_symm_apply]
    rfl
  exact ⟨_, xb', hs, (isSquareWithSides_uncurry_edge G).of_edge_eq h₁₀ rfl hb h₂₃,
    HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk τ₀ hτ₀_d2 hτ₀_d0 hτ₀_d1)⟩

set_option maxHeartbeats 600000 in
/-- Uniqueness of pullbacks up to equivalence, recording compatibility with BOTH projections
(`homMk e ≫ homMk xa' = homMk xa ≫ homMk u` and `homMk e ≫ homMk xb' = homMk xb`). -/
private theorem exists_iso_apex_both {C : SSet.{u}} [C.Quasicategory]
    {s₁ s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs₁ : IsPullbackSquare s₁) (hs₂ : IsPullbackSquare s₂)
    {x a b c x' a' : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {xa' : Edge x' a'} {xb' : Edge x' b} {ac' : Edge a' c}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₂ : IsSquareWithSides s₂ xa' xb' ac' bc)
    (u : Edge a a') (hu : IsIso (homMk u)) (hcomm : homMk u ≫ homMk ac' = homMk ac) :
    ∃ e : Edge x x', IsIso (homMk e) ∧
      homMk e ≫ homMk xa' = homMk xa ≫ homMk u ∧ homMk e ≫ homMk xb' = homMk xb := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v₀, v₁, F₁, hF₁, h₁₀, h₁₁, h₁₂, h₁₃⟩ :=
    exists_edge_of_square h₁.left h₁.top h₁.bottom h₁.right
  obtain ⟨z₀, z₁, F₂, hF₂, h₂₀, h₂₁, h₂₂, h₂₃⟩ :=
    exists_edge_of_square h₂.left h₂.top h₂.bottom h₂.right
  obtain rfl : v₁ = z₁ := arrowVertex_ext' (h₁₃.symm.trans h₂₃)
  have hC₁ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₁.edge) := by
    rw [hF₁, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]; exact hs₁
  have hC₂ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₂.edge) := by
    rw [hF₂, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]; exact hs₂
  have hedge {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v w) (i : Fin 2) :
      SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C i =
        SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq hcomm
  obtain ⟨τ, hτ₀, hτ₁, hτp⟩ := hC₂.exists_triangle (SSet.yonedaEquiv.symm F₁.edge)
    (by rw [F₁.δ_zero_yonedaEquiv_symm, F₂.δ_zero_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm t.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, h₂₂, hedge])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁, h₁₂, hedge])
  let D : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C := stdSimplex.δ (2 : Fin 3) ≫ τ
  have hDc : IsCartesianEdge (arrowEndpoint C 1) D :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) τ
      (by rw [hτ₀]; exact hC₂)).2 (by rw [hτ₁]; exact hC₁)
  have hD_src : ((ihom (Δ[1] : SSet.{u})).obj C).δ (1 : Fin 2) (SSet.yonedaEquiv D) = v₀ := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_one_δ_two,
      Category.assoc, hτ₁, F₁.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
  have hD_tgt : ((ihom (Δ[1] : SSet.{u})).obj C).δ (0 : Fin 2) (SSet.yonedaEquiv D) = z₀ := by
    have h02 : (stdSimplex.δ 0 ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
        stdSimplex.δ 1 ≫ stdSimplex.δ 0 :=
      CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 1) (by decide)
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h02, Category.assoc,
      hτ₀, F₂.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
  have hDp_edge : ((SSet.Edge.mk' (SSet.yonedaEquiv D)).map (arrowEndpoint C 1)).edge = u.edge := by
    rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp]
    dsimp only [D]
    rw [Category.assoc, hτp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₂]
  have hDp_iso : IsIso (homMk ((SSet.Edge.mk' (SSet.yonedaEquiv D)).map (arrowEndpoint C 1))) :=
    isIso_homMk_of_edge_eq u _ hDp_edge.symm hu
  have hD_iso : IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv D))) :=
    (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1) _).2
      ⟨by rwa [Edge.mk'_edge, Equiv.symm_apply_apply], hDp_iso⟩
  let τ₀ : C _⦋2⦌ := (arrowEndpoint C 0).app (op ⦋2⦌) (SSet.yonedaEquiv τ)
  have hτ₀_d0 : C.δ (0 : Fin 3) τ₀ = xb'.edge := by
    change C.δ 0 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτ₀, hedge, Equiv.apply_symm_apply, h₂₁]
  have hτ₀_d1 : C.δ (1 : Fin 3) τ₀ = xb.edge := by
    change C.δ 1 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτ₁, hedge, Equiv.apply_symm_apply, h₁₁]
  have hτ₀_d2 : C.δ (2 : Fin 3) τ₀ =
      ((SSet.Edge.mk' (SSet.yonedaEquiv D)).map (arrowEndpoint C 0)).edge := by
    change C.δ 2 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    change SSet.yonedaEquiv (D ≫ arrowEndpoint C 0) = _
    rw [SSet.yonedaEquiv_comp]; rfl
  let DEdge : Edge v₀ z₀ := Edge.mk (SSet.yonedaEquiv D) hD_src hD_tgt
  have hx : (arrowEndpoint C 0).app (op ⦋0⦌) v₀ = x := by
    rw [← xa.src_eq, h₁₀]; exact (arrowVertexEdge v₀).src_eq.symm
  have hx' : (arrowEndpoint C 0).app (op ⦋0⦌) z₀ = x' := by
    rw [← xa'.src_eq, h₂₀]; exact (arrowVertexEdge z₀).src_eq.symm
  let e : Edge x x' := (DEdge.map (arrowEndpoint C 0)).ofEq hx hx'
  have he_iso : IsIso (homMk e) := by
    have hm : IsIso (homMk ((SSet.Edge.mk' (SSet.yonedaEquiv D)).map (arrowEndpoint C 0))) := by
      change IsIso ((mapHomotopyCategory (arrowEndpoint C 0)).map
        (homMk (SSet.Edge.mk' (SSet.yonedaEquiv D))))
      infer_instance
    exact isIso_homMk_of_edge_eq ((SSet.Edge.mk' (SSet.yonedaEquiv D)).map (arrowEndpoint C 0)) e
      rfl hm
  have hSqD : IsSquareWithSides (uncurry (SSet.yonedaEquiv.symm DEdge.edge)) xa e u xa' :=
    (isSquareWithSides_uncurry_edge DEdge).of_edge_eq h₁₀ rfl hDp_edge.symm h₂₀
  have hcomp : Edge.CompStruct e xb' xb := Edge.CompStruct.mk τ₀ hτ₀_d2 hτ₀_d0 hτ₀_d1
  exact ⟨e, he_iso, hSqD.homMk_comp_eq.symm, HomotopyCategory.homMk_comp_homMk hcomp⟩

/-- In a pullback square whose bottom side is an identity edge, the top side is an equivalence. -/
private theorem isIso_top_of_isPullbackSquare_id_bottom {C : SSet.{u}} [C.Quasicategory]
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s)
    {x a b : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ba : Edge b a}
    (h : IsSquareWithSides s xa xb (Edge.id a) ba) :
    IsIso (homMk xb) := by
  let v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌ :=
    (arrowVertexEquiv C).symm (SSet.yonedaEquiv.symm ba.edge)
  have hv : ba.edge = (arrowVertexEdge v).edge := by
    change ba.edge = SSet.yonedaEquiv (arrowVertexEquiv C v)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hId0 : (Edge.id b).edge = ((Edge.id v).map (arrowEndpoint C 0)).edge := by
    have hv0 : (arrowEndpoint C 0).app (op ⦋0⦌) v = b := by
      rw [← ba.src_eq, hv]; exact (arrowVertexEdge v).src_eq.symm
    change C.σ 0 b = (arrowEndpoint C 0).app (op ⦋1⦌) (((ihom (Δ[1] : SSet.{u})).obj C).σ 0 v)
    rw [← hv0]
    exact (ConcreteCategory.congr_hom
      ((arrowEndpoint C 0).naturality (SimplexCategory.σ (0 : Fin 1)).op) v).symm
  have hId1 : (Edge.id a).edge = ((Edge.id v).map (arrowEndpoint C 1)).edge := by
    have hv1 : (arrowEndpoint C 1).app (op ⦋0⦌) v = a := by
      rw [← ba.tgt_eq, hv]; exact (arrowVertexEdge v).tgt_eq.symm
    change C.σ 0 a = (arrowEndpoint C 1).app (op ⦋1⦌) (((ihom (Δ[1] : SSet.{u})).obj C).σ 0 v)
    rw [← hv1]
    exact (ConcreteCategory.congr_hom
      ((arrowEndpoint C 1).naturality (SimplexCategory.σ (0 : Fin 1)).op) v).symm
  let hIdSq : IsSquareWithSides (uncurry (SSet.yonedaEquiv.symm (Edge.id v).edge))
      ba (Edge.id b) (Edge.id a) ba :=
    (isSquareWithSides_uncurry_edge (Edge.id v)).of_edge_eq hv hId0 hId1 hv
  have hsId : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm (Edge.id v).edge)) :=
    hIdSq.isPullbackSquare_of_isIso
      (by rw [HomotopyCategory.homMk_id]; infer_instance)
      (by rw [HomotopyCategory.homMk_id]; infer_instance)
  obtain ⟨e, heIso, -, heTop⟩ := exists_iso_apex_both hs hsId h hIdSq (Edge.id a)
    (by rw [HomotopyCategory.homMk_id]; infer_instance)
    (by rw [HomotopyCategory.homMk_id, Category.id_comp])
  rw [HomotopyCategory.homMk_id, Category.comp_id] at heTop
  rwa [← heTop]

/-- The product of two `0`-truncations `τ_G : G_raw ⟶ G` and `τ_F : F_raw ⟶ F` over a final
object `t` of an ∞-topos `E` is itself a `0`-truncation in `E`. -/
theorem isLocalizationMorphism_zero_of_product_map (hE : IsInfinityTopos.{u, u + 1} E)
    {t : E _⦋0⦌} (ht : IsFinal E t)
    {G_raw G F_raw F P_raw P : E _⦋0⦌}
    {τ_G : Edge G_raw G} {τ_F : Edge F_raw F}
    (hτG : IsLocalizationMorphism (truncatedObjectProperty 0 E) (SSet.yonedaEquiv.symm τ_G.edge))
    (hτF : IsLocalizationMorphism (truncatedObjectProperty 0 E) (SSet.yonedaEquiv.symm τ_F.edge))
    {toG_raw : Edge G_raw t} {toF_raw : Edge F_raw t}
    {toG : Edge G t} {toF : Edge F t}
    {pG_raw : Edge P_raw G_raw} {pF_raw : Edge P_raw F_raw}
    {pG : Edge P G} {pF : Edge P F}
    {sRaw s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ E}
    (hsRaw : IsPullbackSquare sRaw) (hRaw : IsSquareWithSides sRaw pG_raw pF_raw toG_raw toF_raw)
    (hs : IsPullbackSquare s) (h : IsSquareWithSides s pG pF toG toF)
    (ptG : Edge t G)
    {φ : Edge P_raw P}
    (hφG : homMk φ ≫ homMk pG = homMk pG_raw ≫ homMk τ_G)
    (hφF : homMk φ ≫ homMk pF = homMk pF_raw ≫ homMk τ_F) :
    IsLocalizationMorphism (truncatedObjectProperty 0 E) (SSet.yonedaEquiv.symm φ.edge) := by
  have hG0 : IsTruncatedObject 0 G :=
    ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ τ_G).1 hτG).1
  have hF0 : IsTruncatedObject 0 F :=
    ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ τ_F).1 hτF).1
  have ht0 : IsTruncatedObject 0 t := isTruncatedObject_zero_of_isFinal ht
  have hTerm := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory.some
  obtain ⟨w, hw⟩ := exists_edge_homMk (homMk toF ≫ homMk ptG)
  have hwComm : homMk w ≫ homMk toG = homMk toF := hTerm.hom_ext _ _
  obtain ⟨hP0, -⟩ := isPullbackSquare_to_discreteObjectsCategory hs h hG0 hF0 ht0 w hwComm
  have hG1 : IsNConnective (1 : WithBot (WithTop ℕ)) τ_G :=
    isNConnective_one_of_isLocalizationMorphism_zero hE τ_G hτG
  have hF1 : IsNConnective (1 : WithBot (WithTop ℕ)) τ_F :=
    isNConnective_one_of_isLocalizationMorphism_zero hE τ_F hτF
  -- Step 1: `Q = G_raw × F` via pullback of `pG : P ⟶ G` along `τ_G : G_raw ⟶ G`.
  obtain ⟨Q, qG, b, s₁, hs₁, h₁⟩ :=
    exists_isPullbackSquare_isSquareWithSides hE.connectivityAmbient.isCartesianFibration τ_G pG
  have hb1 : IsNConnective (1 : WithBot (WithTop ℕ)) b :=
    isNConnective_top_of_isPullbackSquare hE hs₁ h₁ hG1
  obtain ⟨sQ, qF, hsQ, hQ, hqF_eq⟩ :=
    exists_paste_with_top hs₁ hs h₁ h (hTerm.hom_ext _ _)
  -- Step 2: `R = G_raw × F_raw` via pullback of `qF : Q ⟶ F` along `τ_F : F_raw ⟶ F`.
  obtain ⟨R, rF, a', s₂, hs₂, h₂⟩ :=
    exists_isPullbackSquare_isSquareWithSides hE.connectivityAmbient.isCartesianFibration τ_F qF
  have ha1 : IsNConnective (1 : WithBot (WithTop ℕ)) a' :=
    isNConnective_top_of_isPullbackSquare hE hs₂ h₂ hF1
  obtain ⟨sR, rG, hsR, hR, hrG_eq⟩ :=
    exists_paste_with_top hs₂ ((isPullbackSquare_swap sQ).2 hsQ) h₂ hQ.swapSelfProduct
      (hTerm.hom_ext _ _)
  -- Step 3: Compare `P_raw` and `R` (both pullbacks of `(toF_raw, toG_raw)`).
  obtain ⟨e, heIso, heF, heG⟩ :=
    exists_iso_apex_both ((isPullbackSquare_swap sRaw).2 hsRaw) hsR hRaw.swapSelfProduct hR
      (Edge.id F_raw) (by rw [HomotopyCategory.homMk_id]; infer_instance)
      (by rw [HomotopyCategory.homMk_id, Category.id_comp])
  rw [HomotopyCategory.homMk_id, Category.comp_id] at heF
  -- Step 4: Identify `homMk e ≫ homMk a' ≫ homMk b = homMk φ` via `0`-truncated pullback `s`.
  have hEq : homMk e ≫ homMk a' ≫ homMk b = homMk φ := by
    refine hom_ext_of_isPullbackSquare_zeroTruncated hE hs h hG0 hF0 ht0 w hwComm ?_ ?_
    · rw [Category.assoc, Category.assoc, ← h₁.homMk_comp_eq, ← Category.assoc (homMk a'), hrG_eq,
        ← Category.assoc, heG, hφG]
    · rw [Category.assoc, Category.assoc, hqF_eq, ← h₂.homMk_comp_eq, ← Category.assoc, heF, hφF]
  -- Step 5: `φ` is `1`-connective onto `0`-truncated `P`, hence a `0`-truncation.
  obtain ⟨ab, hab⟩ := exists_edge_homMk (homMk a' ≫ homMk b)
  have hab1 : IsNConnective (1 : WithBot (WithTop ℕ)) ab :=
    hE.connectivityAmbient.isNConnective_comp hab.symm ha1 hb1
  have he1 : IsNConnective (1 : WithBot (WithTop ℕ)) e := isNConnective_of_isIso e heIso 1
  have hφ1 : IsNConnective (1 : WithBot (WithTop ℕ)) φ :=
    hE.connectivityAmbient.isNConnective_comp (by rw [hab, hEq]) he1 hab1
  exact isLocalizationMorphism_zero_of_isNConnective_one hE φ hφ1 hP0

/-- For `0`-truncations `τ_A : A_raw ⟶ F`, `τ_B : B_raw ⟶ F`, `τ_D : D_raw ⟶ D` compatible
with `i_A : A_raw ⟶ D_raw`, `i_B : B_raw ⟶ D_raw`, and `i : F ⟶ D`, the induced comparison
morphism `A_raw ×_{D_raw} B_raw ⟶ F ×_D F` is an effective epimorphism in `E`. -/
theorem isEffectiveEpimorphism_selfPullback_truncation (hE : IsInfinityTopos.{u, u + 1} E)
    {A_raw B_raw F D_raw D Q_raw Q : E _⦋0⦌}
    {τ_A : Edge A_raw F} {τ_B : Edge B_raw F} {τ_D : Edge D_raw D}
    (hτA : IsLocalizationMorphism (truncatedObjectProperty 0 E) (SSet.yonedaEquiv.symm τ_A.edge))
    (hτB : IsLocalizationMorphism (truncatedObjectProperty 0 E) (SSet.yonedaEquiv.symm τ_B.edge))
    (hτD : IsLocalizationMorphism (truncatedObjectProperty 0 E) (SSet.yonedaEquiv.symm τ_D.edge))
    {i_A : Edge A_raw D_raw} {i_B : Edge B_raw D_raw} {i : Edge F D}
    (hCommA : homMk i_A ≫ homMk τ_D = homMk τ_A ≫ homMk i)
    (hCommB : homMk i_B ≫ homMk τ_D = homMk τ_B ≫ homMk i)
    {q1_raw : Edge Q_raw A_raw} {q2_raw : Edge Q_raw B_raw}
    {q1 : Edge Q F} {q2 : Edge Q F}
    {sRaw s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ E}
    (hsRaw : IsPullbackSquare sRaw) (hRaw : IsSquareWithSides sRaw q1_raw q2_raw i_A i_B)
    (hs : IsPullbackSquare s) (h : IsSquareWithSides s q1 q2 i i)
    {ψ : Edge Q_raw Q}
    (hψ1 : homMk ψ ≫ homMk q1 = homMk q1_raw ≫ homMk τ_A)
    (hψ2 : homMk ψ ≫ homMk q2 = homMk q2_raw ≫ homMk τ_B) :
    IsEffectiveEpimorphism ψ := by
  have hF0 : IsTruncatedObject 0 F :=
    ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ τ_A).1 hτA).1
  have hD0 : IsTruncatedObject 0 D :=
    ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ τ_D).1 hτD).1
  have hA1 : IsNConnective (1 : WithBot (WithTop ℕ)) τ_A :=
    isNConnective_one_of_isLocalizationMorphism_zero hE τ_A hτA
  have hB1 : IsNConnective (1 : WithBot (WithTop ℕ)) τ_B :=
    isNConnective_one_of_isLocalizationMorphism_zero hE τ_B hτB
  have hD1 : IsNConnective (1 : WithBot (WithTop ℕ)) τ_D :=
    isNConnective_one_of_isLocalizationMorphism_zero hE τ_D hτD
  have hA0 : IsNConnective (0 : WithBot (WithTop ℕ)) τ_A :=
    hA1.mono (by decide : (0 : WithBot (WithTop ℕ)) ≤ 1)
  have hB0 : IsNConnective (0 : WithBot (WithTop ℕ)) τ_B :=
    hB1.mono (by decide : (0 : WithBot (WithTop ℕ)) ≤ 1)
  obtain ⟨j_A, hjA⟩ := exists_edge_homMk (homMk i_A ≫ homMk τ_D)
  obtain ⟨j_B, hjB⟩ := exists_edge_homMk (homMk i_B ≫ homMk τ_D)
  -- Step 1: Relative diagonal `δ : D_raw ⟶ W = D_raw ×_D D_raw` of `τ_D` is `0`-connective.
  obtain ⟨W, w₁, w₂, sW, hsW, hW⟩ :=
    exists_isPullbackSquare_isSquareWithSides hE.connectivityAmbient.isCartesianFibration τ_D τ_D
  obtain ⟨δHom, hδ₁, hδ₂⟩ := hsW.exists_hom hW.left hW.top hW.bottom hW.right (𝟙 _) (𝟙 _) rfl
  obtain ⟨δ, rfl⟩ := exists_edge_homMk δHom
  have hδ0 : IsNConnective (0 : WithBot (WithTop ℕ)) δ := by
    have hSucc : Order.succ (0 : WithBot (WithTop ℕ)) = 1 := by
      change Order.succ (((0 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) = _
      rw [WithBot.orderSucc_coe]
      rfl
    exact ((hE.isNConnective_iff_of_relativeDiagonal hsW hW hδ₁ 0).1 (hSucc.symm ▸ hD1)).2
  -- Step 2: Pull back `Q = F ×_D F` along `τ_A` and `τ_B` to get `Q₂ = A_raw ×_D B_raw`.
  obtain ⟨Q₁, a₁, p₁, sq1, hsq1, hs1⟩ :=
    exists_isPullbackSquare_isSquareWithSides hE.connectivityAmbient.isCartesianFibration τ_A q1
  have hp1 : IsEffectiveEpimorphism p₁ :=
    (isNConnective_zero_iff p₁).1 (isNConnective_top_of_isPullbackSquare hE hsq1 hs1 hA0)
  obtain ⟨sqQ1, b₁, hsqQ1, hQ1, hb1_eq⟩ :=
    exists_paste_with_top hsq1 hs hs1 h (hCommA.symm.trans hjA.symm)
  obtain ⟨Q₂, b₂, p₂, sq2, hsq2, hs2⟩ :=
    exists_isPullbackSquare_isSquareWithSides hE.connectivityAmbient.isCartesianFibration τ_B b₁
  have hp2 : IsEffectiveEpimorphism p₂ :=
    (isNConnective_zero_iff p₂).1 (isNConnective_top_of_isPullbackSquare hE hsq2 hs2 hB0)
  obtain ⟨sqQ2, a₂, hsqQ2, hQ2, ha2_eq⟩ :=
    exists_paste_with_top hsq2 ((isPullbackSquare_swap sqQ1).2 hsqQ1) hs2 hQ1.swapSelfProduct
      (hCommB.symm.trans hjB.symm)
  -- Step 3: Build `T = A_raw ×_{D_raw} W ≃ A_raw ×_D D_raw` and `Q₂' = B_raw ×_{D_raw} T ≃ Q₂`.
  obtain ⟨T, tF, tW, sT, hsT, hT⟩ :=
    exists_isPullbackSquare_isSquareWithSides hE.connectivityAmbient.isCartesianFibration i_A w₁
  obtain ⟨sTD, tD, hsTD, hTD, htD_eq⟩ :=
    exists_paste_with_top hsT hsW hT hW hjA.symm
  obtain ⟨Q₂', b₂', qT, sQ2', hsQ2', hQ2'⟩ :=
    exists_isPullbackSquare_isSquareWithSides hE.connectivityAmbient.isCartesianFibration i_B tD
  obtain ⟨sQ2'P, a₂', hsQ2'P, hQ2'P, ha2'_eq⟩ :=
    exists_paste_with_top hsQ2' ((isPullbackSquare_swap sTD).2 hsTD) hQ2' hTD.swapSelfProduct
      hjB.symm
  obtain ⟨e₂, he₂Iso, he₂b, he₂a⟩ :=
    exists_iso_apex_both hsQ2'P hsqQ2 hQ2'P hQ2 (Edge.id B_raw)
      (by rw [HomotopyCategory.homMk_id]; infer_instance)
      (by rw [HomotopyCategory.homMk_id, Category.id_comp])
  rw [HomotopyCategory.homMk_id, Category.comp_id] at he₂b
  -- Step 4: Pull back `δ : D_raw ⟶ W` along `tW : T ⟶ W` to get `E₁ ≃ A_raw`, then along `qT`.
  obtain ⟨E₁, eD, k, sE1, hsE1, hE1⟩ :=
    exists_isPullbackSquare_isSquareWithSides hE.connectivityAmbient.isCartesianFibration δ tW
  have hk0 : IsNConnective (0 : WithBot (WithTop ℕ)) k :=
    isNConnective_top_of_isPullbackSquare hE hsE1 hE1 hδ0
  obtain ⟨sE1P, uE, hsE1P, hE1P, huE_eq⟩ :=
    exists_paste_with_top hsE1 ((isPullbackSquare_swap sT).2 hsT) hE1 hT.swapSelfProduct
      (by rw [HomotopyCategory.homMk_id]; exact hδ₁)
  have huE_iso : IsIso (homMk uE) := isIso_top_of_isPullbackSquare_id_bottom hsE1P hE1P
  have heD_eq : homMk uE ≫ homMk i_A = homMk eD := by
    have hEq := hE1P.homMk_comp_eq
    rw [HomotopyCategory.homMk_id, Category.comp_id] at hEq
    exact hEq.symm
  have hktD : homMk k ≫ homMk tD = homMk eD := by
    rw [← htD_eq, ← Category.assoc, ← hE1.homMk_comp_eq, Category.assoc, hδ₂, Category.comp_id]
  obtain ⟨Q₃, qE, p₃, sQ3, hsQ3, hQ3⟩ :=
    exists_isPullbackSquare_isSquareWithSides hE.connectivityAmbient.isCartesianFibration k qT
  have hp3 : IsEffectiveEpimorphism p₃ :=
    (isNConnective_zero_iff p₃).1 (isNConnective_top_of_isPullbackSquare hE hsQ3 hQ3 hk0)
  obtain ⟨sQ3P, r₂, hsQ3P, hQ3P, hr2_eq⟩ :=
    exists_paste_with_top hsQ3 ((isPullbackSquare_swap sQ2').2 hsQ2') hQ3 hQ2'.swapSelfProduct hktD
  -- Step 5: Compare `Q₃` with `Q_raw` along the equivalence `uE : E₁ ≃ A_raw`.
  obtain ⟨e₃, he₃Iso, he₃_1, he₃_2⟩ :=
    exists_iso_apex_both hsQ3P hsRaw hQ3P hRaw uE huE_iso heD_eq
  -- Step 6: Identify `homMk e₃ ≫ homMk ψ = homMk p₃ ≫ homMk e₂ ≫ homMk p₂ ≫ homMk p₁` in `ho(E)`.
  have hEq : homMk e₃ ≫ homMk ψ = homMk p₃ ≫ homMk e₂ ≫ homMk p₂ ≫ homMk p₁ := by
    refine hom_ext_of_isPullbackSquare_zeroTruncated hE hs h hF0 hF0 hD0 (Edge.id F)
      (by rw [HomotopyCategory.homMk_id, Category.id_comp]) ?_ ?_
    · calc
        (homMk e₃ ≫ homMk ψ) ≫ homMk q1
          = (homMk e₃ ≫ homMk q1_raw) ≫ homMk τ_A := by rw [Category.assoc, hψ1, Category.assoc]
        _ = (homMk qE ≫ homMk uE) ≫ homMk τ_A := by rw [he₃_1]
        _ = ((homMk qE ≫ homMk k) ≫ homMk tF) ≫ homMk τ_A := by
          rw [← huE_eq, ← Category.assoc (homMk qE) (homMk k) (homMk tF)]
        _ = (homMk p₃ ≫ homMk qT ≫ homMk tF) ≫ homMk τ_A := by
          rw [hQ3.homMk_comp_eq, Category.assoc (homMk p₃) (homMk qT) (homMk tF)]
        _ = (homMk p₃ ≫ homMk a₂') ≫ homMk τ_A := by rw [ha2'_eq]
        _ = (homMk p₃ ≫ homMk e₂ ≫ homMk a₂) ≫ homMk τ_A := by rw [← he₂a]
        _ = (homMk p₃ ≫ homMk e₂ ≫ homMk p₂ ≫ homMk a₁) ≫ homMk τ_A := by
          rw [← ha2_eq, Category.assoc]
        _ = homMk p₃ ≫ homMk e₂ ≫ homMk p₂ ≫ homMk a₁ ≫ homMk τ_A := by
          simp only [Category.assoc]
        _ = homMk p₃ ≫ homMk e₂ ≫ homMk p₂ ≫ homMk p₁ ≫ homMk q1 := by rw [hs1.homMk_comp_eq]
        _ = (homMk p₃ ≫ homMk e₂ ≫ homMk p₂ ≫ homMk p₁) ≫ homMk q1 := by
          simp only [Category.assoc]
    · rw [Category.assoc, hψ2, ← Category.assoc, he₃_2, ← hr2_eq,
        Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        hb1_eq, ← hs2.homMk_comp_eq, ← Category.assoc (homMk e₂), he₂b]
  -- Step 7: Cancel the effective epimorphism composite against `e₃`.
  have he2_epi : IsEffectiveEpimorphism e₂ := isEffectiveEpimorphism_of_isIso e₂ he₂Iso
  obtain ⟨m₁, hm₁⟩ := exists_edge_homMk (homMk p₂ ≫ homMk p₁)
  have hm1_epi : IsEffectiveEpimorphism m₁ :=
    hE.connectivityAmbient.isEffectiveEpimorphism_comp hm₁.symm hp2 hp1
  obtain ⟨m₂, hm₂⟩ := exists_edge_homMk (homMk e₂ ≫ homMk m₁)
  have hm2_epi : IsEffectiveEpimorphism m₂ :=
    hE.connectivityAmbient.isEffectiveEpimorphism_comp hm₂.symm he2_epi hm1_epi
  obtain ⟨m₃, hm₃⟩ := exists_edge_homMk (homMk p₃ ≫ homMk m₂)
  have hm3_epi : IsEffectiveEpimorphism m₃ :=
    hE.connectivityAmbient.isEffectiveEpimorphism_comp hm₃.symm hp3 hm2_epi
  have hFac : homMk e₃ ≫ homMk ψ = homMk m₃ := by
    rw [hEq, hm₃, hm₂, hm₁]
  exact hE.connectivityAmbient.isEffectiveEpimorphism_of_comp hFac hm3_epi

end InfinityToposPullbackConnectivity

/-! ### Section 2: The degree-zero operation and orbit exactness in `pointSlice` and `Disc(pointSlice)` -/

section DegreeZeroAction

/-- A pointed operation `G × F ⟶ F` over `i₀ : F ⟶ D` with boundary `δ₁ : G ⟶ F`
in a quasicategory `E` with basepoint `t`. It records the unit law, invariance over `D`,
and orbit exactness (`IsEffectiveEpimorphism` of `⟨prF, act⟩ : G × F ⟶ F ×_D F`).
The group-action multiplication law remains open. -/
structure PointedDegreeZeroAction {E : SSet.{u}} [E.Quasicategory] {t : E _⦋0⦌}
    {G F D : PointedVertex E t} (δ₁ : PointedMorphism G F) (i₀ : PointedMorphism F D) where
  /-- Product object `G × F` in `E`. -/
  prodObj : E _⦋0⦌
  prG : Edge prodObj G.obj
  prF : Edge prodObj F.obj
  toTermG : Edge G.obj t
  toTermF : Edge F.obj t
  prodSquare : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E
  prodIsPullback : IsPullbackSquare prodSquare
  prodSides : IsSquareWithSides prodSquare prG prF toTermG toTermF
  /-- Self-pullback object `F ×_D F` along `i₀ : F ⟶ D`. -/
  pairObj : E _⦋0⦌
  pairFst : Edge pairObj F.obj
  pairSnd : Edge pairObj F.obj
  pairSquare : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E
  pairIsPullback : IsPullbackSquare pairSquare
  pairSides : IsSquareWithSides pairSquare pairFst pairSnd i₀.edge i₀.edge
  /-- The pointed operation `act : G × F ⟶ F`. -/
  act : Edge prodObj F.obj
  /-- Unit law: `⟨pt_G, id_F⟩ ≫ act = id_F` in `ho(E)`. -/
  unit_law : ∀ (u : Edge F.obj prodObj),
    homMk u ≫ homMk prG = homMk toTermF ≫ homMk G.point →
    homMk u ≫ homMk prF = 𝟙 _ →
    homMk u ≫ homMk act = 𝟙 _
  /-- Compatibility with `δ₁`: `⟨id_G, pt_F⟩ ≫ act = δ₁` in `ho(E)`. -/
  delta_law : ∀ (u : Edge G.obj prodObj),
    homMk u ≫ homMk prG = 𝟙 _ →
    homMk u ≫ homMk prF = homMk toTermG ≫ homMk F.point →
    homMk u ≫ homMk act = homMk δ₁.edge
  /-- `i₀`-invariance: `act ≫ i₀ = prF ≫ i₀` in `ho(E)`. -/
  inv_law : homMk act ≫ homMk i₀.edge = homMk prF ≫ homMk i₀.edge
  /-- Orbit map `⟨prF, act⟩ : G × F ⟶ F ×_D F`. -/
  orbitMap : Edge prodObj pairObj
  orbitMap_fst : homMk orbitMap ≫ homMk pairFst = homMk prF
  orbitMap_snd : homMk orbitMap ≫ homMk pairSnd = homMk act
  /-- Orbit exactness: `⟨prF, act⟩` is an effective epimorphism in `E`. -/
  orbit_effectiveEpi : IsEffectiveEpimorphism orbitMap

/-- Ordinary-topos (`discreteObjectsCategory E`) formulation of the degree-zero pointed operation
over `i₀ : F ⟶ D` with boundary `δ₁ : G ⟶ F` and orbit exactness (`CategoryTheory.EffectiveEpi`). -/
structure PointedDegreeZeroActionInDisc {E : SSet.{u}} [E.Quasicategory] {t : E _⦋0⦌}
    {G F D : PointedVertex E t} (δ₁ : PointedMorphism G F) (i₀ : PointedMorphism F D)
    (ht : IsTruncatedObject 0 t) (hG : IsTruncatedObject 0 G.obj)
    (hF : IsTruncatedObject 0 F.obj) (hD : IsTruncatedObject 0 D.obj) where
  prodObj : E _⦋0⦌
  isTruncProd : IsTruncatedObject 0 prodObj
  prG : Edge prodObj G.obj
  prF : Edge prodObj F.obj
  toTermG : Edge G.obj t
  toTermF : Edge F.obj t
  prodIsPullback :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    IsPullback (homMk (discreteEdgeOf prG isTruncProd hG))
      (homMk (discreteEdgeOf prF isTruncProd hF))
      (homMk (discreteEdgeOf toTermG hG ht))
      (homMk (discreteEdgeOf toTermF hF ht))
  pairObj : E _⦋0⦌
  isTruncPair : IsTruncatedObject 0 pairObj
  pairFst : Edge pairObj F.obj
  pairSnd : Edge pairObj F.obj
  pairIsPullback :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    IsPullback (homMk (discreteEdgeOf pairFst isTruncPair hF))
      (homMk (discreteEdgeOf pairSnd isTruncPair hF))
      (homMk (discreteEdgeOf i₀.edge hF hD))
      (homMk (discreteEdgeOf i₀.edge hF hD))
  act : Edge prodObj F.obj
  unit_law :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    ∀ (u : HomotopyCategory.mk (discreteObj hF) ⟶
        HomotopyCategory.mk (discreteObj isTruncProd)),
      u ≫ homMk (discreteEdgeOf prG isTruncProd hG) =
        homMk (discreteEdgeOf toTermF hF ht) ≫ homMk (discreteEdgeOf G.point ht hG) →
      u ≫ homMk (discreteEdgeOf prF isTruncProd hF) = 𝟙 _ →
      u ≫ homMk (discreteEdgeOf act isTruncProd hF) = 𝟙 _
  delta_law :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    ∀ (u : HomotopyCategory.mk (discreteObj hG) ⟶
        HomotopyCategory.mk (discreteObj isTruncProd)),
      u ≫ homMk (discreteEdgeOf prG isTruncProd hG) = 𝟙 _ →
      u ≫ homMk (discreteEdgeOf prF isTruncProd hF) =
        homMk (discreteEdgeOf toTermG hG ht) ≫ homMk (discreteEdgeOf F.point ht hF) →
      u ≫ homMk (discreteEdgeOf act isTruncProd hF) = homMk (discreteEdgeOf δ₁.edge hG hF)
  inv_law :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    homMk (discreteEdgeOf act isTruncProd hF) ≫ homMk (discreteEdgeOf i₀.edge hF hD) =
      homMk (discreteEdgeOf prF isTruncProd hF) ≫ homMk (discreteEdgeOf i₀.edge hF hD)
  orbitMap : Edge prodObj pairObj
  orbitMap_fst :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    homMk (discreteEdgeOf orbitMap isTruncProd isTruncPair) ≫
        homMk (discreteEdgeOf pairFst isTruncPair hF) =
      homMk (discreteEdgeOf prF isTruncProd hF)
  orbitMap_snd :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    homMk (discreteEdgeOf orbitMap isTruncProd isTruncPair) ≫
        homMk (discreteEdgeOf pairSnd isTruncPair hF) =
      homMk (discreteEdgeOf act isTruncProd hF)
  orbit_effectiveEpi :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    EffectiveEpi (homMk (discreteEdgeOf orbitMap isTruncProd isTruncPair))

/-- Convert a `PointedDegreeZeroAction` between `0`-truncated objects in an ∞-topos `E` into a
`PointedDegreeZeroActionInDisc` in the ordinary topos `discreteObjectsCategory E`. -/
def PointedDegreeZeroAction.toDisc {E : SSet.{u + 1}} [E.Quasicategory]
    (hE : IsInfinityTopos.{u, u + 1} E) {t : E _⦋0⦌} (ht : IsFinal E t)
    {G F D : PointedVertex E t} {δ₁ : PointedMorphism G F} {i₀ : PointedMorphism F D}
    (A : PointedDegreeZeroAction δ₁ i₀)
    (hG : IsTruncatedObject 0 G.obj) (hF : IsTruncatedObject 0 F.obj)
    (hD : IsTruncatedObject 0 D.obj) :
    PointedDegreeZeroActionInDisc δ₁ i₀ (isTruncatedObject_zero_of_isFinal ht) hG hF hD := by
  let : (truncatedObjects 0 E : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have ht0 : IsTruncatedObject 0 t := isTruncatedObject_zero_of_isFinal ht
  have hTerm := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory.some
  let w := (exists_edge_homMk (homMk A.toTermF ≫ homMk G.point)).choose
  have hwComm : homMk w ≫ homMk A.toTermG = homMk A.toTermF := hTerm.hom_ext _ _
  have hProd := isPullbackSquare_to_discreteObjectsCategory A.prodIsPullback A.prodSides
    hG hF ht0 w hwComm
  have hPair := isPullbackSquare_to_discreteObjectsCategory A.pairIsPullback A.pairSides
    hF hF hD (Edge.id F.obj) (by rw [HomotopyCategory.homMk_id, Category.id_comp])
  let I := mapHomotopyCategory (truncatedObjects 0 E).ι
  have hFF : Nonempty I.FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 E)).ordinary
  let ff := hFF.some
  refine
    { prodObj := A.prodObj
      isTruncProd := hProd.choose
      prG := A.prG
      prF := A.prF
      toTermG := A.toTermG
      toTermF := A.toTermF
      prodIsPullback := hProd.choose_spec
      pairObj := A.pairObj
      isTruncPair := hPair.choose
      pairFst := A.pairFst
      pairSnd := A.pairSnd
      pairIsPullback := hPair.choose_spec
      act := A.act
      unit_law := fun u huG huF ↦ by
        obtain ⟨eu, rfl⟩ := exists_edge_homMk u
        let euE : Edge F.obj A.prodObj := eu.map (truncatedObjects 0 E).ι
        have huGE : homMk euE ≫ homMk A.prG = homMk A.toTermF ≫ homMk G.point := by
          have h := congrArg I.map huG
          rw [I.map_comp, I.map_comp] at h
          change homMk euE ≫ (mapHomotopyCategory (truncatedObjects 0 E).ι).map
              (homMk (discreteEdgeOf A.prG hProd.choose hG)) =
            (mapHomotopyCategory (truncatedObjects 0 E).ι).map
              (homMk (discreteEdgeOf A.toTermF hF ht0)) ≫
            (mapHomotopyCategory (truncatedObjects 0 E).ι).map
              (homMk (discreteEdgeOf G.point ht0 hG)) at h
          rwa [mapHomotopyCategory_ι_homMk_discreteEdgeOf,
            mapHomotopyCategory_ι_homMk_discreteEdgeOf,
            mapHomotopyCategory_ι_homMk_discreteEdgeOf] at h
        have huFE : homMk euE ≫ homMk A.prF = 𝟙 _ := by
          have h := congrArg I.map huF
          rw [I.map_comp, I.map_id] at h
          change homMk euE ≫ (mapHomotopyCategory (truncatedObjects 0 E).ι).map
              (homMk (discreteEdgeOf A.prF hProd.choose hF)) = 𝟙 _ at h
          rwa [mapHomotopyCategory_ι_homMk_discreteEdgeOf] at h
        apply ff.map_injective
        rw [I.map_comp, I.map_id]
        change homMk euE ≫ (mapHomotopyCategory (truncatedObjects 0 E).ι).map
            (homMk (discreteEdgeOf A.act hProd.choose hF)) = 𝟙 _
        rw [mapHomotopyCategory_ι_homMk_discreteEdgeOf]
        exact A.unit_law euE huGE huFE
      delta_law := fun u huG huF ↦ by
        obtain ⟨eu, rfl⟩ := exists_edge_homMk u
        let euE : Edge G.obj A.prodObj := eu.map (truncatedObjects 0 E).ι
        have huGE : homMk euE ≫ homMk A.prG = 𝟙 _ := by
          have h := congrArg I.map huG
          rw [I.map_comp, I.map_id] at h
          change homMk euE ≫ (mapHomotopyCategory (truncatedObjects 0 E).ι).map
              (homMk (discreteEdgeOf A.prG hProd.choose hG)) = 𝟙 _ at h
          rwa [mapHomotopyCategory_ι_homMk_discreteEdgeOf] at h
        have huFE : homMk euE ≫ homMk A.prF = homMk A.toTermG ≫ homMk F.point := by
          have h := congrArg I.map huF
          rw [I.map_comp, I.map_comp] at h
          change homMk euE ≫ (mapHomotopyCategory (truncatedObjects 0 E).ι).map
              (homMk (discreteEdgeOf A.prF hProd.choose hF)) =
            (mapHomotopyCategory (truncatedObjects 0 E).ι).map
              (homMk (discreteEdgeOf A.toTermG hG ht0)) ≫
            (mapHomotopyCategory (truncatedObjects 0 E).ι).map
              (homMk (discreteEdgeOf F.point ht0 hF)) at h
          rwa [mapHomotopyCategory_ι_homMk_discreteEdgeOf,
            mapHomotopyCategory_ι_homMk_discreteEdgeOf,
            mapHomotopyCategory_ι_homMk_discreteEdgeOf] at h
        apply ff.map_injective
        rw [I.map_comp]
        change homMk euE ≫ (mapHomotopyCategory (truncatedObjects 0 E).ι).map
            (homMk (discreteEdgeOf A.act hProd.choose hF)) =
          (mapHomotopyCategory (truncatedObjects 0 E).ι).map
            (homMk (discreteEdgeOf δ₁.edge hG hF))
        rw [mapHomotopyCategory_ι_homMk_discreteEdgeOf,
          mapHomotopyCategory_ι_homMk_discreteEdgeOf]
        exact A.delta_law euE huGE huFE
      inv_law := by
        apply ff.map_injective
        rw [I.map_comp, I.map_comp]
        change (mapHomotopyCategory (truncatedObjects 0 E).ι).map
            (homMk (discreteEdgeOf A.act hProd.choose hF)) ≫
          (mapHomotopyCategory (truncatedObjects 0 E).ι).map
            (homMk (discreteEdgeOf i₀.edge hF hD)) =
          (mapHomotopyCategory (truncatedObjects 0 E).ι).map
            (homMk (discreteEdgeOf A.prF hProd.choose hF)) ≫
          (mapHomotopyCategory (truncatedObjects 0 E).ι).map
            (homMk (discreteEdgeOf i₀.edge hF hD))
        rw [mapHomotopyCategory_ι_homMk_discreteEdgeOf,
          mapHomotopyCategory_ι_homMk_discreteEdgeOf,
          mapHomotopyCategory_ι_homMk_discreteEdgeOf]
        exact A.inv_law
      orbitMap := A.orbitMap
      orbitMap_fst := by
        apply ff.map_injective
        rw [I.map_comp]
        change (mapHomotopyCategory (truncatedObjects 0 E).ι).map
            (homMk (discreteEdgeOf A.orbitMap hProd.choose hPair.choose)) ≫
          (mapHomotopyCategory (truncatedObjects 0 E).ι).map
            (homMk (discreteEdgeOf A.pairFst hPair.choose hF)) =
          (mapHomotopyCategory (truncatedObjects 0 E).ι).map
            (homMk (discreteEdgeOf A.prF hProd.choose hF))
        rw [mapHomotopyCategory_ι_homMk_discreteEdgeOf,
          mapHomotopyCategory_ι_homMk_discreteEdgeOf,
          mapHomotopyCategory_ι_homMk_discreteEdgeOf]
        exact A.orbitMap_fst
      orbitMap_snd := by
        apply ff.map_injective
        rw [I.map_comp]
        change (mapHomotopyCategory (truncatedObjects 0 E).ι).map
            (homMk (discreteEdgeOf A.orbitMap hProd.choose hPair.choose)) ≫
          (mapHomotopyCategory (truncatedObjects 0 E).ι).map
            (homMk (discreteEdgeOf A.pairSnd hPair.choose hF)) =
          (mapHomotopyCategory (truncatedObjects 0 E).ι).map
            (homMk (discreteEdgeOf A.act hProd.choose hF))
        rw [mapHomotopyCategory_ι_homMk_discreteEdgeOf,
          mapHomotopyCategory_ι_homMk_discreteEdgeOf,
          mapHomotopyCategory_ι_homMk_discreteEdgeOf]
        exact A.orbitMap_snd
      orbit_effectiveEpi := by
        rw [hE.effectiveEpi_homMk_iff_isEffectiveEpimorphism, discreteEdgeOf_map_ι]
        exact A.orbit_effectiveEpi }

/-- Postcomposing a square with a simplicial map preserves its sides. -/
private theorem isSquareWithSides_postcomp {C D : SSet.{u}}
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {x a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) (F : C ⟶ D) :
    IsSquareWithSides (s ≫ F) (xa.map F) (xb.map F) (ac.map F) (bc.map F) := by
  have key {u v : C _⦋0⦌} {f : Edge u v} {g : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
      (hg : SSet.yonedaEquiv.symm f.edge = g ≫ s) :
      SSet.yonedaEquiv.symm (f.map F).edge = g ≫ s ≫ F := by
    rw [← Category.assoc, ← hg, SSet.yonedaEquiv_symm_comp]; rfl
  exact ⟨key h.left, key h.top, key h.bottom, key h.right⟩

/-- Transport a `PointedDegreeZeroAction` forward along a categorical equivalence `Φ : E ⟶ E'`
between ∞-topoi. -/
def PointedDegreeZeroAction.map_of_isCategoricalEquivalence
    {E E' : SSet.{u + 1}} [E.Quasicategory] [E'.Quasicategory]
    (hE : IsInfinityTopos.{u, u + 1} E) (hE' : IsInfinityTopos.{u, u + 1} E')
    {Φ : E ⟶ E'} (hΦ : categoricalEquivalences Φ)
    {t : E _⦋0⦌} {G F D : PointedVertex E t}
    {δ₁ : PointedMorphism G F} {i₀ : PointedMorphism F D}
    (A : PointedDegreeZeroAction δ₁ i₀) :
    PointedDegreeZeroAction (δ₁.map Φ) (i₀.map Φ) := by
  let P := mapHomotopyCategory Φ
  have hEqΦ := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences Φ).2 hΦ
  let : P.IsEquivalence := hEqΦ.isEquivalence_mapHomotopyCategory
  have hPb : ∀ {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ E},
      IsPullbackSquare s → IsPullbackSquare (s ≫ Φ) := fun {s} hs ↦ by
    change IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ s ≫ Φ)
    rw [← Category.assoc]
    exact (isLimitDiagram_comp_iff_of_isCategoricalEquivalence hEqΦ _).2 hs
  have hTruncReflect : ∀ (T' : E' _⦋0⦌), IsTruncatedObject 0 T' →
      ∃ (T : E _⦋0⦌) (eT : HomotopyCategory.mk (Φ.app (op ⦋0⦌) T) ≅ HomotopyCategory.mk T'),
        IsTruncatedObject 0 T := fun T' hT' ↦ by
    obtain ⟨z, ⟨eT⟩⟩ := Functor.EssSurj.mem_essImage (F := P) (HomotopyCategory.mk T')
    induction z using SSet.HomotopyCategory.rec with
    | mk T =>
      change HomotopyCategory.mk (Φ.app (op ⦋0⦌) T) ≅ HomotopyCategory.mk T' at eT
      exact ⟨T, eT, (isTruncatedObject_iff_of_categoricalEquivalence hΦ T).1
        ((isTruncatedObject_iff_of_iso eT 0).2 hT')⟩
  have hEpi : IsEffectiveEpimorphism (A.orbitMap.map Φ) := by
    rw [hE'.connectivityAmbient.isEffectiveEpimorphism_iff_injective]
    intro T' hT' φ ψ hEq
    dsimp only at hEq
    obtain ⟨T, eT, hT⟩ := hTruncReflect T' hT'
    have hEq' : homMk (A.orbitMap.map Φ) ≫ (φ ≫ eT.inv) =
        homMk (A.orbitMap.map Φ) ≫ (ψ ≫ eT.inv) := by
      rw [← Category.assoc, ← Category.assoc, hEq]
    obtain ⟨φ₀, hφ₀⟩ := P.map_surjective
      (X := HomotopyCategory.mk A.pairObj) (Y := HomotopyCategory.mk T) (φ ≫ eT.inv)
    obtain ⟨ψ₀, hψ₀⟩ := P.map_surjective
      (X := HomotopyCategory.mk A.pairObj) (Y := HomotopyCategory.mk T) (ψ ≫ eT.inv)
    have hEq0 : homMk A.orbitMap ≫ φ₀ = homMk A.orbitMap ≫ ψ₀ := by
      apply P.map_injective
      rw [P.map_comp, P.map_comp, hφ₀, hψ₀]
      exact hEq'
    have h0 : φ₀ = ψ₀ :=
      (hE.connectivityAmbient.isEffectiveEpimorphism_iff_injective A.orbitMap).1
        A.orbit_effectiveEpi T hT hEq0
    have h1 : φ ≫ eT.inv = ψ ≫ eT.inv :=
      hφ₀.symm.trans ((congrArg P.map h0).trans hψ₀)
    exact (cancel_mono eT.inv).1 h1
  refine
    { prodObj := Φ.app (op ⦋0⦌) A.prodObj
      prG := A.prG.map Φ
      prF := A.prF.map Φ
      toTermG := A.toTermG.map Φ
      toTermF := A.toTermF.map Φ
      prodSquare := A.prodSquare ≫ Φ
      prodIsPullback := hPb A.prodIsPullback
      prodSides := isSquareWithSides_postcomp A.prodSides Φ
      pairObj := Φ.app (op ⦋0⦌) A.pairObj
      pairFst := A.pairFst.map Φ
      pairSnd := A.pairSnd.map Φ
      pairSquare := A.pairSquare ≫ Φ
      pairIsPullback := hPb A.pairIsPullback
      pairSides := isSquareWithSides_postcomp A.pairSides Φ
      act := A.act.map Φ
      unit_law := fun u huG huF ↦ by
        obtain ⟨u₀Hom, hu₀Hom⟩ := P.map_surjective
          (X := HomotopyCategory.mk F.obj) (Y := HomotopyCategory.mk A.prodObj) (homMk u)
        obtain ⟨u₀, rfl⟩ := exists_edge_homMk u₀Hom
        have huG0 : homMk u₀ ≫ homMk A.prG = homMk A.toTermF ≫ homMk G.point := by
          apply P.map_injective
          rw [P.map_comp, P.map_comp, hu₀Hom]
          exact huG
        have huF0 : homMk u₀ ≫ homMk A.prF = 𝟙 _ := by
          apply P.map_injective
          rw [P.map_comp, P.map_id, hu₀Hom]
          exact huF
        have hAct0 := A.unit_law u₀ huG0 huF0
        have hAct := congrArg P.map hAct0
        rw [P.map_comp, P.map_id, hu₀Hom] at hAct
        exact hAct
      delta_law := fun u huG huF ↦ by
        obtain ⟨u₀Hom, hu₀Hom⟩ := P.map_surjective
          (X := HomotopyCategory.mk G.obj) (Y := HomotopyCategory.mk A.prodObj) (homMk u)
        obtain ⟨u₀, rfl⟩ := exists_edge_homMk u₀Hom
        have huG0 : homMk u₀ ≫ homMk A.prG = 𝟙 _ := by
          apply P.map_injective
          rw [P.map_comp, P.map_id, hu₀Hom]
          exact huG
        have huF0 : homMk u₀ ≫ homMk A.prF = homMk A.toTermG ≫ homMk F.point := by
          apply P.map_injective
          rw [P.map_comp, P.map_comp, hu₀Hom]
          exact huF
        have hAct0 := A.delta_law u₀ huG0 huF0
        have hAct := congrArg P.map hAct0
        rw [P.map_comp, hu₀Hom] at hAct
        exact hAct
      inv_law := by
        have h := congrArg P.map A.inv_law
        rwa [P.map_comp, P.map_comp] at h
      orbitMap := A.orbitMap.map Φ
      orbitMap_fst := by
        have h := congrArg P.map A.orbitMap_fst
        rwa [P.map_comp] at h
      orbitMap_snd := by
        have h := congrArg P.map A.orbitMap_snd
        rwa [P.map_comp] at h
      orbit_effectiveEpi := hEpi }

/-- Basepoint compatibility for `domToHemiLow`. -/
private theorem domToHemiLow_base :
    domToHemiLow.{u}.app (op ⦋0⦌) (domBase 0) = hemiLowBase :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (arrowShapeZero_map (i' := 𝟙 (Equator.{u} 0)) (i := equatorLower.{u} 0)
      (𝟙 (Equator.{u} 0)) (equatorLower.{u} 0) (by simp)) (op ⦋0⦌)) (boundaryLastVertex.{u} 0)

/-- Basepoint compatibility for `hemiLowToAct`. -/
private theorem hemiLowToAct_base :
    hemiLowToAct.{u}.app (op ⦋0⦌) hemiLowBase = degZeroActBase :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (arrowShapeZero_map (i' := equatorLower.{u} 0)
      (i := equatorUpper.{u} 0 ≫ upperSphere.{u} 0)
      (𝟙 (Equator.{u} 0)) (lowerSphere.{u} 0)
      (by rw [Category.id_comp]; exact (isPushout_hemispheres 0).w.symm)) (op ⦋0⦌))
    (boundaryLastVertex.{u} 0)

/-- Basepoint compatibility for `hemiTgtToAct`. -/
private theorem hemiTgtToAct_base :
    hemiTgtToAct.{u}.app (op ⦋0⦌) (hemiTgtBase 0) = degZeroActBase :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (arrowShapeZero_map (i' := equatorUpper.{u} 0)
      (i := equatorUpper.{u} 0 ≫ upperSphere.{u} 0)
      (𝟙 (Equator.{u} 0)) (upperSphere.{u} 0) (by simp)) (op ⦋0⦌))
    (boundaryLastVertex.{u} 0)

/-- Basepoint compatibility for `lowPointToHemiLow`. -/
private theorem lowPointToHemiLow_base :
    lowPointToHemiLow.{u}.app (op ⦋0⦌) lowPointBase = hemiLowBase := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (arrowShapeZero_map (i' := lowerPoint.{u} 0) (i := equatorLower.{u} 0)
      (SSet.const (boundaryLastVertex.{u} 0)) (𝟙 (Lower.{u} 0)) (by rw [Category.comp_id])) (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm 0)
  exact h.trans (congrArg ((arrowShapeZero (equatorLower.{u} 0)).app (op ⦋0⦌))
    (const_app_zero _ _))

/-- Basepoint compatibility for `lowPointToPull`. -/
private theorem lowPointToPull_base :
    lowPointToPull.{u}.app (op ⦋0⦌) lowPointBase = pullBase 1 :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (arrowShapeZero_map (i' := lowerPoint.{u} 0)
      (i := SSet.const (boundaryLastVertex.{u} 1))
      (𝟙 (Δ[0] : SSet.{u})) (lowerSphere.{u} 0)
      (by
        rw [Category.id_comp, lowerPoint, Category.assoc]
        exact (RelativeHomotopyBoundary.equatorLastVertex_lowerSphere 0).symm)) (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm 0)

/-- Basepoint compatibility for `pullToAct`. -/
private theorem pullToAct_base :
    pullToAct.{u}.app (op ⦋0⦌) (pullBase 1) = degZeroActBase := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (arrowShapeZero_map (i' := SSet.const (boundaryLastVertex.{u} 1))
      (i := equatorUpper.{u} 0 ≫ upperSphere.{u} 0)
      (SSet.const (boundaryLastVertex.{u} 0)) (𝟙 (Sphere.{u} 0))
      (by
        rw [Category.comp_id, ← (isPushout_hemispheres 0).w, ← Category.assoc]
        exact RelativeHomotopyBoundary.equatorLastVertex_lowerSphere 0)) (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm 0)
  exact h.trans (congrArg ((arrowShapeZero _).app (op ⦋0⦌)) (const_app_zero _ _))

/-- Basepoint compatibility for `hemiLowToFibArrow`. -/
private theorem hemiLowToFibArrow_base :
    hemiLowToFibArrow.{u}.app (op ⦋0⦌) hemiLowBase = fibArrowBase 0 :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (arrowShapeZero_map (i' := equatorLower.{u} 0)
      (i := stdSimplex.isTerminalObj₀.from (Equator.{u} 0))
      (𝟙 (Equator.{u} 0)) (stdSimplex.isTerminalObj₀.from (Lower.{u} 0))
      (by rw [Category.id_comp]; exact stdSimplex.isTerminalObj₀.hom_ext _ _)) (op ⦋0⦌))
    (boundaryLastVertex.{u} 0)

/-- Basepoint compatibility for `lowPointToId`. -/
private theorem lowPointToId_base :
    lowPointToId.{u}.app (op ⦋0⦌) lowPointBase = idArrowBase :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (arrowShapeZero_map (i' := lowerPoint.{u} 0)
      (i := 𝟙 (Δ[0] : SSet.{u}))
      (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Lower.{u} 0))
      (by rw [Category.id_comp]; exact stdSimplex.isTerminalObj₀.hom_ext _ _)) (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm 0)

/-- Basepoint compatibility for `actToFibArrow`. -/
private theorem actToFibArrow_base :
    actToFibArrow.{u}.app (op ⦋0⦌) degZeroActBase = fibArrowBase 0 :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (arrowShapeZero_map (i' := equatorUpper.{u} 0 ≫ upperSphere.{u} 0)
      (i := stdSimplex.isTerminalObj₀.from (Equator.{u} 0))
      (𝟙 (Equator.{u} 0)) (stdSimplex.isTerminalObj₀.from (Sphere.{u} 0))
      (by rw [Category.id_comp]; exact stdSimplex.isTerminalObj₀.hom_ext _ _)) (op ⦋0⦌))
    (boundaryLastVertex.{u} 0)

/-- Basepoint compatibility for `actToHemiSrc`. -/
private theorem actToHemiSrc_base :
    actToHemiSrc.{u}.app (op ⦋0⦌) degZeroActBase = hemiSrcBase 0 :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (arrowShapeZero_map (i' := equatorUpper.{u} 0 ≫ upperSphere.{u} 0)
      (i := lowerSphere.{u} 0) (equatorLower.{u} 0) (𝟙 (Sphere.{u} 0))
      (by rw [Category.comp_id]; exact (isPushout_hemispheres 0).w)) (op ⦋0⦌))
    (boundaryLastVertex.{u} 0)

/-- Auxiliary helper: `domToHemiLow ≫ hemiLowToFibArrow = domToHemiTgt 0 ≫ hemiTgtToFibArrow 0`. -/
private theorem domToHemiLow_comp_hemiLowToFibArrow :
    domToHemiLow.{u} ≫ hemiLowToFibArrow = domToHemiTgt.{u} 0 ≫ hemiTgtToFibArrow.{u} 0 := by
  dsimp only [domToHemiLow, hemiLowToFibArrow, domToHemiTgt, hemiTgtToFibArrow]
  rw [arrowShapeMap_comp, arrowShapeMap_comp]
  congr 1

/-- Precomposing a `0`-truncation with an equivalence in `ho(E)` yields a `0`-truncation. -/
private theorem isLocalizationMorphism_zero_of_iso_comp {E : SSet.{u + 1}} [E.Quasicategory]
    {a b c : E _⦋0⦌} {e : Edge a b} {τ : Edge b c} {σ : Edge a c}
    (he : IsIso (homMk e))
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 E) (SSet.yonedaEquiv.symm τ.edge))
    (h : homMk e ≫ homMk τ = homMk σ) :
    IsLocalizationMorphism (truncatedObjectProperty 0 E) (SSet.yonedaEquiv.symm σ.edge) := by
  rw [isLocalizationMorphism_zero_iff_bijective] at hτ ⊢
  refine ⟨hτ.1, fun z hz ↦ ?_⟩
  have heBij : Function.Bijective
      (fun φ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk z ↦ homMk e ≫ φ) :=
    ⟨fun _ _ h' ↦ (cancel_epi (homMk e)).1 h', fun g ↦ ⟨inv (homMk e) ≫ g, by simp⟩⟩
  have hBij : Function.Bijective (fun φ : HomotopyCategory.mk c ⟶ HomotopyCategory.mk z ↦
      homMk e ≫ (homMk τ ≫ φ)) :=
    heBij.comp (hτ.2 z hz)
  have hEq : (fun φ : HomotopyCategory.mk c ⟶ HomotopyCategory.mk z ↦ homMk σ ≫ φ) =
      (fun φ ↦ homMk e ≫ (homMk τ ≫ φ)) := by
    funext φ; rw [← h, Category.assoc]
  rwa [hEq]

/-- Postcomposing a `0`-truncation with an equivalence between `0`-truncated objects yields a
`0`-truncation. -/
private theorem isLocalizationMorphism_zero_of_comp_iso {E : SSet.{u + 1}} [E.Quasicategory]
    {a b c : E _⦋0⦌} {τ : Edge a b} {e : Edge b c} {σ : Edge a c}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 E) (SSet.yonedaEquiv.symm τ.edge))
    (he : IsIso (homMk e))
    (h : homMk τ ≫ homMk e = homMk σ) :
    IsLocalizationMorphism (truncatedObjectProperty 0 E) (SSet.yonedaEquiv.symm σ.edge) := by
  rw [isLocalizationMorphism_zero_iff_bijective] at hτ ⊢
  refine ⟨(isTruncatedObject_iff_of_iso (asIso (homMk e)) 0).1 hτ.1, fun z hz ↦ ?_⟩
  have heBij : Function.Bijective
      (fun φ : HomotopyCategory.mk c ⟶ HomotopyCategory.mk z ↦ homMk e ≫ φ) :=
    ⟨fun _ _ h' ↦ (cancel_epi (homMk e)).1 h', fun g ↦ ⟨inv (homMk e) ≫ g, by simp⟩⟩
  have hBij : Function.Bijective (fun φ : HomotopyCategory.mk c ⟶ HomotopyCategory.mk z ↦
      homMk τ ≫ (homMk e ≫ φ)) :=
    (hτ.2 z hz).comp heBij
  have hEq : (fun φ : HomotopyCategory.mk c ⟶ HomotopyCategory.mk z ↦ homMk σ ≫ φ) =
      (fun φ ↦ homMk τ ≫ (homMk e ≫ φ)) := by
    funext φ; rw [← h, Category.assoc]
  rwa [hEq]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The degree-zero operation and orbit exactness in an ∞-topos, toward HTT Remark 6.5.1.5.
For every morphism `f : Edge x y` in an ∞-topos `X` and every realization
`S : RelativeHomotopySeq f` in `pointSlice X x`, there is a pointed operation
`f^* π₁(y) × π₀(f) ⟶ π₀(f)` over `i₀ : π₀(f) ⟶ π₀(x)` with boundary
`δ₁ : f^* π₁(y) ⟶ π₀(f)` and
effective-epimorphism orbit map `⟨prF, act⟩ : f^* π₁(y) × π₀(f) ⟶ π₀(f) ×_{π₀(x)} π₀(f)`. -/
theorem exists_pointedDegreeZeroAction_of_edge_infinityTopos {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {x y : X _⦋0⦌} {f : Edge x y} (S : RelativeHomotopySeq f) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    Nonempty (PointedDegreeZeroAction (S.δMap 0) (S.iMap 0)) := by
  have hE : IsInfinityTopos.{u, u + 1}
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    isInfinityTopos_simplicialOvercategory hX x
  let B := S.cones
  let t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌ :=
    overcategoryVertex (Edge.id x)
  have ht : IsFinal _ t := isFinal_overcategoryVertex_id x
  let hTerm := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory.some
  have ht0 : IsTruncatedObject 0 t := isTruncatedObject_zero_of_isFinal ht
  let G := S.pullObj 1
  let F := S.relObj 0
  let D := S.domObj 0
  have hG0 : IsTruncatedObject 0 G.obj := S.isTruncatedObject_pull 1
  have hF0 : IsTruncatedObject 0 F.obj := S.isTruncatedObject_rel 0
  have hD0 : IsTruncatedObject 0 D.obj := S.isTruncatedObject_dom 0
  -- Step 1: Build limit cones in `X` for the 5 auxiliary finite arrow shapes.
  have mkCone : ∀ {K : SSet.{u + 1}} [K.Finite] (π : K ⟶ (Δ[1] : SSet.{u + 1})),
      Nonempty (EdgeLimitCone f π) := fun {K} _ π ↦ by
    obtain ⟨q, hq, hl⟩ := hX.connectivityAmbient.exists_isLimitDiagram K (edgeDiagram f π)
    exact ⟨⟨q, hq, hl⟩⟩
  let cLow : EdgeLimitCone f (arrowShapeProj (equatorLower.{u + 1} 0)) :=
    let _ := finite_hemiLowShape.{u + 1}; (mkCone _).some
  let cLowPt : EdgeLimitCone f (arrowShapeProj (lowerPoint.{u + 1} 0)) :=
    let _ := finite_lowPointShape.{u + 1}; (mkCone _).some
  let cAct : EdgeLimitCone f (arrowShapeProj (equatorUpper.{u + 1} 0 ≫ upperSphere.{u + 1} 0)) :=
    let _ := finite_degZeroActShape.{u + 1}; (mkCone _).some
  let cId : EdgeLimitCone f (arrowShapeProj (𝟙 (Δ[0] : SSet.{u + 1}))) :=
    let _ := finite_idArrowShape.{u + 1}; (mkCone _).some
  let cLowerId : EdgeLimitCone f (arrowShapeProj (𝟙 (Lower.{u + 1} 0))) :=
    let _ := finite_lower.{u + 1} 0; (mkCone _).some
  -- Step 2: Canonical isos `F_raw ≅ cLow` and `F_raw ≅ cHemiTgt`, and finality of `cLowPt`.
  have hProjLow : hemiLowToFibArrow ≫
      arrowShapeProj (stdSimplex.isTerminalObj₀.from (Equator.{u + 1} 0)) =
      arrowShapeProj (equatorLower.{u + 1} 0) :=
    arrowShapeMap_proj _ _ _
  let : IsIso ((B.fibArrow 0).res cLow hemiLowToFibArrow hProjLow
      (fibArrowBase 0) (fibArrowBase_proj 0) hemiLowBase hemiLowBase_proj
      hemiLowToFibArrow_base) :=
    ArrowConeBundle.isIso_res_of_categoricalEquivalences _ _ _ _
      (categoricalEquivalences_restrict_hemiLowToFibArrow f) _ _ _ _ _
  let isoFibToLow : HomotopyCategory.mk (B.fibArrowVertex 0) ≅
      HomotopyCategory.mk (cLow.eval hemiLowBase hemiLowBase_proj) :=
    asIso ((B.fibArrow 0).res cLow hemiLowToFibArrow hProjLow
      (fibArrowBase 0) (fibArrowBase_proj 0) hemiLowBase hemiLowBase_proj
      hemiLowToFibArrow_base)
  let isoHemiLow : HomotopyCategory.mk (B.fibJoinVertex 0) ≅
      HomotopyCategory.mk (cLow.eval hemiLowBase hemiLowBase_proj) :=
    B.fibJoinToArrowIso 0 ≪≫ isoFibToLow
  let isoHemiTgt : HomotopyCategory.mk (B.fibJoinVertex 0) ≅
      HomotopyCategory.mk (B.hemiTgtVertex 0) :=
    B.fibJoinToArrowIso 0 ≪≫ B.fibArrowToHemiTgtIso 0
  have hFinId : IsFinal (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (cId.eval idArrowBase idArrowBase_proj) :=
    isFinal_edgeConeEval_of_leftAnodyneVertex f (𝟙 (Δ[0] : SSet.{u + 1}))
      (fun _ _ _ _ ↦ inferInstance) (stdSimplex.obj₀Equiv.symm 0) cId.cone cId.base_eq cId.isLimit
  have hProjId : lowPointToId ≫ arrowShapeProj (𝟙 (Δ[0] : SSet.{u + 1})) =
      arrowShapeProj (lowerPoint.{u + 1} 0) :=
    arrowShapeMap_proj _ _ _
  let : IsIso (cId.res cLowPt lowPointToId hProjId
      idArrowBase idArrowBase_proj lowPointBase lowPointBase_proj lowPointToId_base) :=
    ArrowConeBundle.isIso_res_of_categoricalEquivalences _ _ _ _
      (categoricalEquivalences_restrict_lowPointToId f) _ _ _ _ _
  let isoIdToLowPt : HomotopyCategory.mk (cId.eval idArrowBase idArrowBase_proj) ≅
      HomotopyCategory.mk (cLowPt.eval lowPointBase lowPointBase_proj) :=
    asIso (cId.res cLowPt lowPointToId hProjId
      idArrowBase idArrowBase_proj lowPointBase lowPointBase_proj lowPointToId_base)
  have hFinLowPt : IsFinal (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (cLowPt.eval lowPointBase lowPointBase_proj) := by
    rw [← isTruncatedObject_neg_two_iff_isFinal, ← isTruncatedObject_iff_of_iso isoIdToLowPt,
      isTruncatedObject_neg_two_iff_isFinal]
    exact hFinId
  -- Step 3: Build the two raw pullback squares on `cAct.eval degZeroActBase` using pushouts!
  obtain ⟨sqPairRaw, eLeft', eTop', eBot', eRight', hPbPairRaw, hSidesPairRaw,
      heLeft', heTop', heBot', heRight'⟩ :=
    exists_isPullbackSquare_edgeConeEval_of_isPushout hX.connectivityAmbient.isCartesianFibration f
      isPushout_degZeroAct_pair
      (by unfold domToHemiLow; exact arrowShapeMap_proj _ _ _)
      (by unfold domToHemiTgt; exact arrowShapeMap_proj _ _ _)
      (by unfold hemiLowToAct; exact arrowShapeMap_proj _ _ _)
      (by unfold hemiTgtToAct; exact arrowShapeMap_proj _ _ _)
      (domBase 0) (domBase_proj 0)
      (B.dom 0) cLow (B.hemiTgt 0) cAct
  obtain ⟨sqProdRaw, pLeft', pTop', pBot', pRight', hPbProdRaw, hSidesProdRaw,
      hpLeft', hpTop', hpBot', hpRight'⟩ :=
    exists_isPullbackSquare_edgeConeEval_of_isPushout hX.connectivityAmbient.isCartesianFibration f
      isPushout_degZeroAct_prod
      (by unfold lowPointToHemiLow; exact arrowShapeMap_proj _ _ _)
      (by unfold lowPointToPull; exact arrowShapeMap_proj _ _ _)
      (by unfold hemiLowToAct; exact arrowShapeMap_proj _ _ _)
      (by unfold pullToAct; exact arrowShapeMap_proj _ _ _)
      lowPointBase lowPointBase_proj
      cLowPt cLow (B.pull 1) cAct
  -- Transport all corner vertices of both squares to the canonical basepoint names via `Edge.ofEq`.
  have hEqAct1 : ∀ h, edgeConeEval f cAct.cone cAct.base_eq
      (hemiLowToAct.app (op ⦋0⦌) (domToHemiLow.app (op ⦋0⦌) (domBase 0))) h =
      cAct.eval degZeroActBase degZeroActBase_proj := fun _ ↦ by
    dsimp only [EdgeLimitCone.eval]; congr 1
    rw [domToHemiLow_base, hemiLowToAct_base]
  have hEqAct2 : ∀ h, edgeConeEval f cAct.cone cAct.base_eq
      (hemiLowToAct.app (op ⦋0⦌) (lowPointToHemiLow.app (op ⦋0⦌) lowPointBase)) h =
      cAct.eval degZeroActBase degZeroActBase_proj := fun _ ↦ by
    dsimp only [EdgeLimitCone.eval]; congr 1
    rw [lowPointToHemiLow_base, hemiLowToAct_base]
  have hEqLow1 : ∀ h, edgeConeEval f cLow.cone cLow.base_eq
      (domToHemiLow.app (op ⦋0⦌) (domBase 0)) h =
      cLow.eval hemiLowBase hemiLowBase_proj := fun _ ↦ by
    dsimp only [EdgeLimitCone.eval]; congr 1; exact domToHemiLow_base
  have hEqLow2 : ∀ h, edgeConeEval f cLow.cone cLow.base_eq
      (lowPointToHemiLow.app (op ⦋0⦌) lowPointBase) h =
      cLow.eval hemiLowBase hemiLowBase_proj := fun _ ↦ by
    dsimp only [EdgeLimitCone.eval]; congr 1; exact lowPointToHemiLow_base
  have hEqTgt : ∀ h, edgeConeEval f (B.hemiTgt 0).cone (B.hemiTgt 0).base_eq
      ((domToHemiTgt 0).app (op ⦋0⦌) (domBase 0)) h = B.hemiTgtVertex 0 := fun _ ↦ by
    dsimp only [ArrowConeBundle.hemiTgtVertex, EdgeLimitCone.eval]; congr 1
    exact domToHemiTgt_base 0
  have hEqPull : ∀ h, edgeConeEval f (B.pull 1).cone (B.pull 1).base_eq
      (lowPointToPull.app (op ⦋0⦌) lowPointBase) h = B.pullVertex 1 := fun _ ↦ by
    dsimp only [ArrowConeBundle.pullVertex, EdgeLimitCone.eval]; congr 1
    exact lowPointToPull_base
  let eLeft := eLeft'.ofEq (hEqAct1 _) (hEqTgt _)
  let eTop := eTop'.ofEq (hEqAct1 _) (hEqLow1 _)
  let eBot := eBot'.ofEq (hEqTgt _) rfl
  let eRight := eRight'.ofEq (hEqLow1 _) rfl
  have hSidesPair : IsSquareWithSides sqPairRaw eLeft eTop eBot eRight :=
    hSidesPairRaw.of_edge_eq rfl rfl rfl rfl
  let pLeft := pLeft'.ofEq (hEqAct2 _) (hEqPull _)
  let pTop := pTop'.ofEq (hEqAct2 _) (hEqLow2 _)
  let pBot := pBot'.ofEq (hEqPull _) rfl
  let pRight := pRight'.ofEq (hEqLow2 _) rfl
  have hSidesProd : IsSquareWithSides sqProdRaw pLeft pTop pBot pRight :=
    hSidesProdRaw.of_edge_eq rfl rfl rfl rfl
  -- Helper: `homMk (e.ofEq ha hb)` equals `edgeConeResMap` after substituting vertex equalities.
  have hOfEqRes : ∀ {K' K : SSet.{u + 1}} {π' : K' ⟶ (Δ[1] : SSet.{u + 1})}
      {π : K ⟶ (Δ[1] : SSet.{u + 1})}
      (Q : EdgeLimitCone f π) (Q' : EdgeLimitCone f π') (φ : K' ⟶ K) (hφ : φ ≫ π = π')
      {v₀ v₀' : K _⦋0⦌} (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0)
      (hv₀' : π.app (op ⦋0⦌) v₀' = stdSimplex.obj₀Equiv.symm 0) (hv0 : v₀ = v₀')
      {v₁ v₁' : K' _⦋0⦌} (hv₁ : π'.app (op ⦋0⦌) v₁ = stdSimplex.obj₀Equiv.symm 0)
      (hv₁' : π'.app (op ⦋0⦌) v₁' = stdSimplex.obj₀Equiv.symm 0) (hv1 : v₁ = v₁')
      (hφv : φ.app (op ⦋0⦌) v₁ = v₀) (hφv' : φ.app (op ⦋0⦌) v₁' = v₀')
      (e : Edge (edgeConeEval f Q.cone Q.base_eq v₀ hv₀)
        (edgeConeEval f Q'.cone Q'.base_eq v₁ hv₁))
      (he : homMk e = edgeConeResMap f Q.cone Q.base_eq Q'.cone Q'.base_eq Q'.isLimit
        φ hφ v₀ hv₀ v₁ hv₁ hφv)
      (ha : edgeConeEval f Q.cone Q.base_eq v₀ hv₀ = Q.eval v₀' hv₀')
      (hb : edgeConeEval f Q'.cone Q'.base_eq v₁ hv₁ = Q'.eval v₁' hv₁'),
      homMk (e.ofEq ha hb) = Q.res Q' φ hφ v₀' hv₀' v₁' hv₁' hφv' := by
    intro K' K π' π Q Q' φ hφ v₀ v₀' hv₀ hv₀' hv0 v₁ v₁' hv₁ hv₁' hv1 hφv hφv' e he ha hb
    subst hv0 hv1; exact he
  have heLeft : homMk eLeft = cAct.res (B.hemiTgt 0) hemiTgtToAct
      (by unfold hemiTgtToAct; exact arrowShapeMap_proj _ _ _)
      degZeroActBase degZeroActBase_proj (hemiTgtBase 0) (hemiTgtBase_proj 0) hemiTgtToAct_base :=
    hOfEqRes cAct (B.hemiTgt 0) hemiTgtToAct _ _ _ (by rw [domToHemiLow_base, hemiLowToAct_base])
      _ _ (domToHemiTgt_base 0) _ hemiTgtToAct_base eLeft' heLeft' (hEqAct1 _) (hEqTgt _)
  have heTop : homMk eTop = cAct.res cLow hemiLowToAct
      (by unfold hemiLowToAct; exact arrowShapeMap_proj _ _ _)
      degZeroActBase degZeroActBase_proj hemiLowBase hemiLowBase_proj hemiLowToAct_base :=
    hOfEqRes cAct cLow hemiLowToAct _ _ _ (by rw [domToHemiLow_base, hemiLowToAct_base])
      _ _ domToHemiLow_base _ hemiLowToAct_base eTop' heTop' (hEqAct1 _) (hEqLow1 _)
  have heBot : homMk eBot = (B.hemiTgt 0).res (B.dom 0) (domToHemiTgt 0)
      (by unfold domToHemiTgt; exact arrowShapeMap_proj _ _ _)
      (hemiTgtBase 0) (hemiTgtBase_proj 0) (domBase 0) (domBase_proj 0) (domToHemiTgt_base 0) :=
    hOfEqRes (B.hemiTgt 0) (B.dom 0) (domToHemiTgt 0) _ _ _ (domToHemiTgt_base 0)
      _ _ rfl _ (domToHemiTgt_base 0) eBot' heBot' (hEqTgt _) rfl
  have heRight : homMk eRight = cLow.res (B.dom 0) domToHemiLow
      (by unfold domToHemiLow; exact arrowShapeMap_proj _ _ _)
      hemiLowBase hemiLowBase_proj (domBase 0) (domBase_proj 0) domToHemiLow_base :=
    hOfEqRes cLow (B.dom 0) domToHemiLow _ _ _ domToHemiLow_base
      _ _ rfl _ domToHemiLow_base eRight' heRight' (hEqLow1 _) rfl
  have hpLeft : homMk pLeft = cAct.res (B.pull 1) pullToAct
      (by unfold pullToAct; exact arrowShapeMap_proj _ _ _)
      degZeroActBase degZeroActBase_proj (pullBase 1) (pullBase_proj 1) pullToAct_base :=
    hOfEqRes cAct (B.pull 1) pullToAct _ _ _ (by rw [lowPointToHemiLow_base, hemiLowToAct_base])
      _ _ lowPointToPull_base _ pullToAct_base pLeft' hpLeft' (hEqAct2 _) (hEqPull _)
  have hpTop : homMk pTop = cAct.res cLow hemiLowToAct
      (by unfold hemiLowToAct; exact arrowShapeMap_proj _ _ _)
      degZeroActBase degZeroActBase_proj hemiLowBase hemiLowBase_proj hemiLowToAct_base :=
    hOfEqRes cAct cLow hemiLowToAct _ _ _ (by rw [lowPointToHemiLow_base, hemiLowToAct_base])
      _ _ lowPointToHemiLow_base _ hemiLowToAct_base pTop' hpTop' (hEqAct2 _) (hEqLow2 _)
  have hpTopEq : homMk pTop = homMk eTop := hpTop.trans heTop.symm
  -- Step 4: Set up `0`-truncations `τ_Low : cLow ⟶ F` and `τ_Tgt : hemiTgt ⟶ F`.
  let τ_G := (S.pullTrunc 1).truncEdge
  let τ_F := (S.relTrunc 0).truncEdge
  let τ_D := (S.domTrunc 0).truncEdge
  obtain ⟨eInvLow, heInvLow⟩ := exists_edge_homMk isoHemiLow.inv
  obtain ⟨τ_Low, hτLowEq⟩ := exists_edge_homMk (isoHemiLow.inv ≫ homMk τ_F)
  have hτLow : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm τ_Low.edge) :=
    isLocalizationMorphism_zero_of_iso_comp
      (e := eInvLow) (by rw [heInvLow]; infer_instance) (S.relTrunc 0).isLoc
      (by rw [heInvLow, hτLowEq])
  obtain ⟨eInvTgt, heInvTgt⟩ := exists_edge_homMk isoHemiTgt.inv
  obtain ⟨τ_Tgt, hτTgtEq⟩ := exists_edge_homMk (isoHemiTgt.inv ≫ homMk τ_F)
  have hτTgt : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm τ_Tgt.edge) :=
    isLocalizationMorphism_zero_of_iso_comp
      (e := eInvTgt) (by rw [heInvTgt]; infer_instance) (S.relTrunc 0).isLoc
      (by rw [heInvTgt, hτTgtEq])
  -- Verify `eBot ≫ τ_D = τ_Tgt ≫ i₀` and `eRight ≫ τ_D = τ_Low ≫ i₀`.
  have hBotComm : homMk eBot ≫ homMk τ_D = homMk τ_Tgt ≫ homMk (S.iMap 0).edge := by
    have hRawI : isoHemiTgt.hom ≫ homMk eBot = B.rawI 0 := by
      rw [heBot]; exact Category.assoc _ _ _
    have h0 : homMk eBot = isoHemiTgt.inv ≫ B.rawI 0 := by
      rw [← hRawI, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    calc
      homMk eBot ≫ homMk τ_D
        = isoHemiTgt.inv ≫ B.rawI 0 ≫ homMk τ_D := by rw [h0, Category.assoc]
      _ = isoHemiTgt.inv ≫ homMk τ_F ≫ homMk (S.iMap 0).edge := by
        rw [← truncPointedMorphism_comm (S.relTrunc 0) (S.domTrunc 0) (B.rawI 0)]; rfl
      _ = homMk τ_Tgt ≫ homMk (S.iMap 0).edge := by rw [← Category.assoc, ← hτTgtEq]
  have hRightComm : homMk eRight ≫ homMk τ_D = homMk τ_Low ≫ homMk (S.iMap 0).edge := by
    have hRawI : isoHemiLow.hom ≫ homMk eRight = B.rawI 0 := by
      dsimp only [isoHemiLow, Iso.trans_hom, isoFibToLow, asIso_hom, ArrowConeBundle.rawI,
        ArrowConeBundle.fibArrowToHemiTgtIso]
      rw [heRight, Category.assoc]
      congr 1
      dsimp only [EdgeLimitCone.res]
      rw [edgeConeResMap_comp, edgeConeResMap_comp]
      exact edgeConeResMap_congr f _ _ _ _ _ domToHemiLow_comp_hemiLowToFibArrow
        _ _ _ _ _ _ _ _
    have h0 : homMk eRight = isoHemiLow.inv ≫ B.rawI 0 := by
      rw [← hRawI, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    calc
      homMk eRight ≫ homMk τ_D
        = isoHemiLow.inv ≫ B.rawI 0 ≫ homMk τ_D := by rw [h0, Category.assoc]
      _ = isoHemiLow.inv ≫ homMk τ_F ≫ homMk (S.iMap 0).edge := by
        rw [← truncPointedMorphism_comm (S.relTrunc 0) (S.domTrunc 0) (B.rawI 0)]; rfl
      _ = homMk τ_Low ≫ homMk (S.iMap 0).edge := by rw [← Category.assoc, ← hτLowEq]
  -- Step 5: Construct the `0`-truncated product `P = G × F` over `t` and show `φ_prod : cAct ⟶ P`
  -- is a `0`-truncation in `E`.
  obtain ⟨toTermG, htoTermG⟩ := exists_edge_homMk (hTerm.from (HomotopyCategory.mk G.obj))
  obtain ⟨toTermF, htoTermF⟩ := exists_edge_homMk (hTerm.from (HomotopyCategory.mk F.obj))
  obtain ⟨prodObj, prG, prF, prodSquare, prodIsPullback, prodSides⟩ :=
    exists_isPullbackSquare_isSquareWithSides hE.connectivityAmbient.isCartesianFibration toTermG toTermF
  obtain ⟨φProdHom, hφProdG, hφProdF⟩ := prodIsPullback.exists_hom
    prodSides.left prodSides.top prodSides.bottom prodSides.right
    (homMk pLeft ≫ homMk τ_G) (homMk pTop ≫ homMk τ_Low) (hTerm.hom_ext _ _)
  obtain ⟨φ_prod, hφProdEq⟩ := exists_edge_homMk φProdHom
  rw [← hφProdEq] at hφProdG hφProdF
  have hφProdLoc : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm φ_prod.edge) := by
    let hTermLow := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFinLowPt).isTerminal_homotopyCategory.some
    obtain ⟨toG', -⟩ := exists_edge_homMk (hTermLow.from (HomotopyCategory.mk G.obj))
    obtain ⟨toF', -⟩ := exists_edge_homMk (hTermLow.from (HomotopyCategory.mk F.obj))
    obtain ⟨ptG', -⟩ := exists_edge_homMk
      (hTerm.from (HomotopyCategory.mk (cLowPt.eval lowPointBase lowPointBase_proj)) ≫ homMk G.point)
    obtain ⟨P', prG', prF', sP', hsP', hP'⟩ :=
      exists_isPullbackSquare_isSquareWithSides hE.connectivityAmbient.isCartesianFibration toG' toF'
    obtain ⟨φ'Hom, hφ'G, hφ'F⟩ := hsP'.exists_hom hP'.left hP'.top hP'.bottom hP'.right
      (homMk pLeft ≫ homMk τ_G) (homMk pTop ≫ homMk τ_Low) (hTermLow.hom_ext _ _)
    obtain ⟨φ', hφ'Eq⟩ := exists_edge_homMk φ'Hom
    rw [← hφ'Eq] at hφ'G hφ'F
    have hφ'Loc : IsLocalizationMorphism (truncatedObjectProperty 0 _)
        (SSet.yonedaEquiv.symm φ'.edge) :=
      isLocalizationMorphism_zero_of_product_map hE hFinLowPt (S.pullTrunc 1).isLoc hτLow
        hPbProdRaw hSidesProd hsP' hP' ptG' hφ'G hφ'F
    -- Build iso `P' ≅ prodObj` preserving both projections `(prG, prF)` using `0`-truncation!
    obtain ⟨αHom, hαG, hαF⟩ := prodIsPullback.exists_hom
      prodSides.left prodSides.top prodSides.bottom prodSides.right
      (homMk prG') (homMk prF') (hTerm.hom_ext _ _)
    obtain ⟨βHom, hβG, hβF⟩ := hsP'.exists_hom hP'.left hP'.top hP'.bottom hP'.right
      (homMk prG) (homMk prF) (hTermLow.hom_ext _ _)
    obtain ⟨wProd, -⟩ := exists_edge_homMk (homMk toTermF ≫ homMk G.point)
    obtain ⟨wP', -⟩ := exists_edge_homMk (homMk toF' ≫ homMk ptG')
    have hαβ : αHom ≫ βHom = 𝟙 _ :=
      hom_ext_of_isPullbackSquare_zeroTruncated hE hsP' hP' hG0 hF0
        (isTruncatedObject_zero_of_isFinal hFinLowPt) wP' (hTermLow.hom_ext _ _)
        (by rw [Category.assoc, hβG, hαG, Category.id_comp])
        (by rw [Category.assoc, hβF, hαF, Category.id_comp])
    have hβα : βHom ≫ αHom = 𝟙 _ :=
      hom_ext_of_isPullbackSquare_zeroTruncated hE prodIsPullback prodSides hG0 hF0 ht0
        wProd (hTerm.hom_ext _ _)
        (by rw [Category.assoc, hαG, hβG, Category.id_comp])
        (by rw [Category.assoc, hαF, hβF, Category.id_comp])
    obtain ⟨α, hαEq⟩ := exists_edge_homMk αHom
    have hαIso : IsIso (homMk α) := ⟨βHom, by rw [hαEq]; exact hαβ, by rw [hαEq]; exact hβα⟩
    have hComp : homMk φ' ≫ homMk α = homMk φ_prod :=
      hom_ext_of_isPullbackSquare_zeroTruncated hE prodIsPullback prodSides hG0 hF0 ht0
        wProd (hTerm.hom_ext _ _)
        (by rw [Category.assoc, hαEq, hαG, hφ'G, hφProdG])
        (by rw [Category.assoc, hαEq, hαF, hφ'F, hφProdF])
    exact isLocalizationMorphism_zero_of_comp_iso hφ'Loc hαIso hComp
  -- Step 6: Define `act : prodObj ⟶ F.obj` via the universal property of the `0`-truncation `φ_prod`.
  obtain ⟨actHom, hactEq⟩ :=
    ((isLocalizationMorphism_zero_iff_bijective φ_prod).1 hφProdLoc).2 F.obj hF0 |>.2
      (homMk eLeft ≫ homMk τ_Tgt)
  dsimp only at hactEq
  obtain ⟨act, hactEdge⟩ := exists_edge_homMk actHom
  rw [← hactEdge] at hactEq
  -- Step 7: Prove `i₀`-invariance `act ≫ i₀ = prF ≫ i₀`.
  have hInv : homMk act ≫ homMk (S.iMap 0).edge = homMk prF ≫ homMk (S.iMap 0).edge := by
    apply ((isLocalizationMorphism_zero_iff_bijective φ_prod).1 hφProdLoc).2 D.obj hD0 |>.1
    dsimp only
    rw [← Category.assoc, hactEq, Category.assoc, ← hBotComm, ← Category.assoc,
      hSidesPair.homMk_comp_eq, Category.assoc, hRightComm, ← Category.assoc, ← hpTopEq,
      ← hφProdF, Category.assoc]
  -- Step 8: Construct self-pullback `F ×_D F` and orbit map `⟨prF, act⟩`, and prove it is an
  -- effective epimorphism!
  obtain ⟨pairObj, pairFst, pairSnd, pairSquare, pairIsPullback, pairSides⟩ :=
    exists_isPullbackSquare_isSquareWithSides hE.connectivityAmbient.isCartesianFibration
      (S.iMap 0).edge (S.iMap 0).edge
  obtain ⟨orbitHom, horbitFst, horbitSnd⟩ := pairIsPullback.exists_hom
    pairSides.left pairSides.top pairSides.bottom pairSides.right
    (homMk prF) (homMk act) hInv.symm
  obtain ⟨orbitMap, horbitEq⟩ := exists_edge_homMk orbitHom
  rw [← horbitEq] at horbitFst horbitSnd
  have horbitEpi : IsEffectiveEpimorphism orbitMap := by
    obtain ⟨ψ, hψEq⟩ := exists_edge_homMk (homMk φ_prod ≫ homMk orbitMap)
    have hψ1 : homMk ψ ≫ homMk pairFst = homMk eTop ≫ homMk τ_Low := by
      rw [hψEq, Category.assoc, horbitFst, hφProdF, hpTopEq]
    have hψ2 : homMk ψ ≫ homMk pairSnd = homMk eLeft ≫ homMk τ_Tgt := by
      rw [hψEq, Category.assoc, horbitSnd, hactEq]
    have hψEpi : IsEffectiveEpimorphism ψ :=
      isEffectiveEpimorphism_selfPullback_truncation hE hτLow hτTgt (S.domTrunc 0).isLoc
        hRightComm hBotComm ((isPullbackSquare_swap sqPairRaw).2 hPbPairRaw)
        hSidesPair.swapSelfProduct pairIsPullback pairSides hψ1 hψ2
    exact hE.connectivityAmbient.isEffectiveEpimorphism_of_comp hψEq.symm hψEpi
  -- Step 9: Prove the unit law (`⟨pt_G, id_F⟩ ≫ act = id_F`).
  obtain ⟨wProd, -⟩ := exists_edge_homMk (homMk toTermF ≫ homMk G.point)
  have hUnit : ∀ (u : Edge F.obj prodObj),
      homMk u ≫ homMk prG = homMk toTermF ≫ homMk G.point →
      homMk u ≫ homMk prF = 𝟙 _ →
      homMk u ≫ homMk act = 𝟙 _ := fun u huG huF ↦ by
    apply ((isLocalizationMorphism_zero_iff_bijective τ_F).1 (S.relTrunc 0).isLoc).2 F.obj hF0 |>.1
    dsimp only
    rw [Category.comp_id]
    let α : HomotopyCategory.mk (B.fibJoinVertex 0) ⟶
        HomotopyCategory.mk (cAct.eval degZeroActBase degZeroActBase_proj) :=
      (B.fibJoinToArrowIso 0).hom ≫
        (B.fibArrow 0).res cAct actToFibArrow
          (by unfold actToFibArrow; exact arrowShapeMap_proj _ _ _)
          (fibArrowBase 0) (fibArrowBase_proj 0) degZeroActBase degZeroActBase_proj
          actToFibArrow_base
    have hαG : α ≫ homMk pLeft = hTerm.from _ ≫ (B.pull 1).basePointHom (pullBase 1) (pullBase_proj 1) := by
      let φ₁ : pullShape.{u + 1} 1 ⟶ idArrowShape.{u + 1} :=
        arrowShapeMap (i' := SSet.const (boundaryLastVertex 1)) (i := 𝟙 (Δ[0] : SSet.{u + 1}))
          (𝟙 (Δ[0] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from (Sphere 0))
          (stdSimplex.isTerminalObj₀.hom_ext _ _)
      let φ₂ : idArrowShape.{u + 1} ⟶ fibArrowShape.{u + 1} 0 :=
        arrowShapeMap (i' := 𝟙 (Δ[0] : SSet.{u + 1}))
          (i := stdSimplex.isTerminalObj₀.from (Equator 0))
          (SSet.const (boundaryLastVertex 0)) (𝟙 (Δ[0] : SSet.{u + 1}))
          (stdSimplex.isTerminalObj₀.hom_ext _ _)
      have hφ₁v : φ₁.app (op ⦋0⦌) (pullBase 1) = idArrowBase :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (arrowShapeZero_map (i' := SSet.const (boundaryLastVertex.{u + 1} 1))
            (i := 𝟙 (Δ[0] : SSet.{u + 1})) (𝟙 (Δ[0] : SSet.{u + 1}))
            (stdSimplex.isTerminalObj₀.from (Sphere.{u + 1} 0))
            (stdSimplex.isTerminalObj₀.hom_ext _ _)) (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
      have hφ₂v : φ₂.app (op ⦋0⦌) idArrowBase = fibArrowBase 0 := by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (arrowShapeZero_map (i' := 𝟙 (Δ[0] : SSet.{u + 1}))
            (i := stdSimplex.isTerminalObj₀.from (Equator.{u + 1} 0))
            (SSet.const (boundaryLastVertex.{u + 1} 0)) (𝟙 (Δ[0] : SSet.{u + 1}))
            (stdSimplex.isTerminalObj₀.hom_ext _ _)) (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
        exact h.trans (congrArg ((arrowShapeZero _).app (op ⦋0⦌)) (const_app_zero _ _))
      have hFac : α ≫ homMk pLeft =
          ((B.fibJoinToArrowIso 0).hom ≫
            (B.fibArrow 0).res cId φ₂ (arrowShapeMap_proj _ _ _)
              (fibArrowBase 0) (fibArrowBase_proj 0) idArrowBase idArrowBase_proj hφ₂v) ≫
          cId.res (B.pull 1) φ₁ (arrowShapeMap_proj _ _ _)
            idArrowBase idArrowBase_proj (pullBase 1) (pullBase_proj 1) hφ₁v := by
        dsimp only [α]; rw [hpLeft, Category.assoc, Category.assoc]
        congr 1; dsimp only [EdgeLimitCone.res]
        rw [edgeConeResMap_comp, edgeConeResMap_comp]
        exact edgeConeResMap_congr f _ _ _ _ _ pullToAct_comp_actToFibArrow _ _ _ _ _ _ _ _
      rw [hFac]
      exact comp_eq_terminal_basePoint hFinId _ _ _ (cId.basePointHom idArrowBase idArrowBase_proj)
        (edgeConeBasePoint_comp_resMap f _ _ _ _ _ _ _ _ _ _ _ _ _)
    have hαLow : α ≫ homMk pTop = isoHemiLow.hom := by
      dsimp only [α, isoHemiLow, Iso.trans_hom, isoFibToLow, asIso_hom]
      rw [hpTop, Category.assoc]; congr 1
      dsimp only [EdgeLimitCone.res]
      rw [edgeConeResMap_comp]
      exact edgeConeResMap_congr f _ _ _ _ _ hemiLowToAct_comp_actToFibArrow _ _ _ _ _ _ _ _
    have hαTgt : α ≫ homMk eLeft = isoHemiTgt.hom := by
      dsimp only [α, isoHemiTgt, Iso.trans_hom, ArrowConeBundle.fibArrowToHemiTgtIso, asIso_hom]
      rw [heLeft, Category.assoc]; congr 1
      dsimp only [EdgeLimitCone.res]
      rw [edgeConeResMap_comp]
      exact edgeConeResMap_congr f _ _ _ _ _ hemiTgtToAct_comp_actToFibArrow _ _ _ _ _ _ _ _
    have hαProd : α ≫ homMk φ_prod = homMk τ_F ≫ homMk u := by
      refine hom_ext_of_isPullbackSquare_zeroTruncated hE prodIsPullback prodSides hG0 hF0 ht0
        wProd (hTerm.hom_ext _ _) ?_ ?_
      · rw [Category.assoc, hφProdG, ← Category.assoc, hαG, Category.assoc,
          ← EdgeLimitCone.homMk_basePointEdge, (S.pullTrunc 1).comm,
          Category.assoc, huG, ← Category.assoc, hTerm.hom_ext (homMk τ_F ≫ homMk toTermF) (hTerm.from _)]
      · rw [Category.assoc, hφProdF, ← Category.assoc, hαLow, hτLowEq, Iso.hom_inv_id_assoc,
          Category.assoc, huF, Category.comp_id]
    rw [← Category.assoc, ← hαProd, Category.assoc, hactEq, ← Category.assoc, hαTgt,
      hτTgtEq, Iso.hom_inv_id_assoc]
  -- Step 10: Prove `δ₁`-compatibility (`⟨id_G, pt_F⟩ ≫ act = δ₁`).
  have hDelta : ∀ (u : Edge G.obj prodObj),
      homMk u ≫ homMk prG = 𝟙 _ →
      homMk u ≫ homMk prF = homMk toTermG ≫ homMk F.point →
      homMk u ≫ homMk act = homMk (S.δMap 0).edge := fun u huG huF ↦ by
    apply ((isLocalizationMorphism_zero_iff_bijective τ_G).1 (S.pullTrunc 1).isLoc).2 F.obj hF0 |>.1
    dsimp only
    let β : HomotopyCategory.mk (B.pullVertex 1) ⟶
        HomotopyCategory.mk (cAct.eval degZeroActBase degZeroActBase_proj) :=
      (B.hemiSrcToPullIso 0).inv ≫
        (B.hemiSrc 0).res cAct actToHemiSrc
          (by unfold actToHemiSrc; exact arrowShapeMap_proj _ _ _)
          (hemiSrcBase 0) (hemiSrcBase_proj 0) degZeroActBase degZeroActBase_proj
          actToHemiSrc_base
    have hβG : β ≫ homMk pLeft = 𝟙 _ := by
      dsimp only [β]; rw [hpLeft, Category.assoc]
      have hRes : (B.hemiSrc 0).res cAct actToHemiSrc
            (by unfold actToHemiSrc; exact arrowShapeMap_proj _ _ _)
            (hemiSrcBase 0) (hemiSrcBase_proj 0) degZeroActBase degZeroActBase_proj
            actToHemiSrc_base ≫
          cAct.res (B.pull 1) pullToAct
            (by unfold pullToAct; exact arrowShapeMap_proj _ _ _)
            degZeroActBase degZeroActBase_proj (pullBase 1) (pullBase_proj 1) pullToAct_base =
          (B.hemiSrcToPullIso 0).hom := by
        dsimp only [EdgeLimitCone.res, ArrowConeBundle.hemiSrcToPullIso, asIso_hom]
        rw [edgeConeResMap_comp]
        exact edgeConeResMap_congr f _ _ _ _ _ pullToAct_comp_actToHemiSrc _ _ _ _ _ _ _ _
      rw [hRes, Iso.inv_hom_id]
    have hβLow : β ≫ homMk pTop = hTerm.from _ ≫ cLow.basePointHom hemiLowBase hemiLowBase_proj := by
      let l₀ : (Lower.{u + 1} 0) _⦋0⦌ := (equatorLower 0).app (op ⦋0⦌) (boundaryLastVertex 0)
      let v₀ := (arrowShapeZero (𝟙 (Lower.{u + 1} 0))).app (op ⦋0⦌) l₀
      have hv₀ : (arrowShapeProj (𝟙 (Lower.{u + 1} 0))).app (op ⦋0⦌) v₀ =
          stdSimplex.obj₀Equiv.symm 0 := arrowShapeProj_zero_app _ _
      let φ₁ : hemiLowShape.{u + 1} ⟶ arrowShape (𝟙 (Lower.{u + 1} 0)) :=
        arrowShapeMap (i' := equatorLower 0) (i := 𝟙 (Lower 0))
          (equatorLower 0) (𝟙 (Lower 0)) (by simp)
      let φ₂ : arrowShape (𝟙 (Lower.{u + 1} 0)) ⟶ hemiSrcShape.{u + 1} 0 :=
        arrowShapeMap (i' := 𝟙 (Lower 0)) (i := lowerSphere 0)
          (𝟙 (Lower 0)) (lowerSphere 0) (by simp)
      have hφ₁v : φ₁.app (op ⦋0⦌) hemiLowBase = v₀ :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (arrowShapeZero_map (i' := equatorLower.{u + 1} 0)
            (i := 𝟙 (Lower.{u + 1} 0)) (equatorLower 0) (𝟙 (Lower 0)) (by simp)) (op ⦋0⦌))
          (boundaryLastVertex 0)
      have hφ₂v : φ₂.app (op ⦋0⦌) v₀ = hemiSrcBase 0 :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (arrowShapeZero_map (i' := 𝟙 (Lower.{u + 1} 0))
            (i := lowerSphere.{u + 1} 0) (𝟙 (Lower 0)) (lowerSphere 0) (by simp)) (op ⦋0⦌)) l₀
      have hFac : β ≫ homMk pTop =
          ((B.hemiSrcToPullIso 0).inv ≫
            (B.hemiSrc 0).res cLowerId φ₂ (arrowShapeMap_proj _ _ _)
              (hemiSrcBase 0) (hemiSrcBase_proj 0) v₀ hv₀ hφ₂v) ≫
          cLowerId.res cLow φ₁ (arrowShapeMap_proj _ _ _)
            v₀ hv₀ hemiLowBase hemiLowBase_proj hφ₁v := by
        dsimp only [β]; rw [hpTop, Category.assoc, Category.assoc]
        congr 1; dsimp only [EdgeLimitCone.res]
        rw [edgeConeResMap_comp, edgeConeResMap_comp]
        exact edgeConeResMap_congr f _ _ _ _ _ hemiLowToAct_comp_actToHemiSrc _ _ _ _ _ _ _ _
      rw [hFac]
      have hFinLower : IsFinal (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
          (cLowerId.eval v₀ hv₀) :=
        isFinal_edgeConeEval_of_leftAnodyneVertex f
          (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Equator 0))
          (leftAnodyneExtensions_simplicialJoinInl_point (Equator 0))
          l₀ cLowerId.cone cLowerId.base_eq cLowerId.isLimit
      exact comp_eq_terminal_basePoint hFinLower _ _ _ (cLowerId.basePointHom v₀ hv₀)
        (edgeConeBasePoint_comp_resMap f _ _ _ _ _ _ _ _ _ _ _ _ _)
    have hLowBP : cLow.basePointHom hemiLowBase hemiLowBase_proj ≫ homMk τ_Low = homMk F.point := by
      have hBP : (B.fibJoin 0).basePointHom (fibJoinBase 0) (fibJoinBase_proj 0) ≫ isoHemiLow.hom =
          cLow.basePointHom hemiLowBase hemiLowBase_proj := by
        dsimp only [isoHemiLow, Iso.trans_hom, ArrowConeBundle.fibJoinToArrowIso, isoFibToLow,
          asIso_hom, EdgeLimitCone.res, EdgeLimitCone.basePointHom]
        rw [← Category.assoc, edgeConeBasePoint_comp_resMap, edgeConeBasePoint_comp_resMap]
      rw [hτLowEq, ← hBP, Category.assoc, Iso.hom_inv_id_assoc,
        ← EdgeLimitCone.homMk_basePointEdge]
      exact (S.relTrunc 0).comm
    have hβProd : β ≫ homMk φ_prod = homMk τ_G ≫ homMk u := by
      refine hom_ext_of_isPullbackSquare_zeroTruncated hE prodIsPullback prodSides hG0 hF0 ht0
        wProd (hTerm.hom_ext _ _) ?_ ?_
      · rw [Category.assoc, hφProdG, ← Category.assoc, hβG, Category.id_comp,
          Category.assoc, huG, Category.comp_id]
      · rw [Category.assoc, hφProdF, ← Category.assoc, hβLow, Category.assoc, hLowBP,
          Category.assoc, huF, ← Category.assoc,
          hTerm.hom_ext (homMk τ_G ≫ homMk toTermG) (hTerm.from _)]
    have hβAct : β ≫ homMk eLeft ≫ homMk τ_Tgt = B.rawδ 0 ≫ homMk τ_F := by
      have hMid : (B.hemiSrc 0).res cAct actToHemiSrc
            (by unfold actToHemiSrc; exact arrowShapeMap_proj _ _ _)
            (hemiSrcBase 0) (hemiSrcBase_proj 0) degZeroActBase degZeroActBase_proj
            actToHemiSrc_base ≫
          cAct.res (B.hemiTgt 0) hemiTgtToAct
            (by unfold hemiTgtToAct; exact arrowShapeMap_proj _ _ _)
            degZeroActBase degZeroActBase_proj (hemiTgtBase 0) (hemiTgtBase_proj 0)
            hemiTgtToAct_base =
          (B.hemiSrc 0).res (B.hemiTgt 0) (hemiTgtToHemiSrc 0)
            (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
            (hemiSrcBase 0) (hemiSrcBase_proj 0) (hemiTgtBase 0) (hemiTgtBase_proj 0)
            (hemiTgtToHemiSrc_base 0) := by
        dsimp only [EdgeLimitCone.res]
        rw [edgeConeResMap_comp]
        exact edgeConeResMap_congr f _ _ _ _ _ hemiTgtToAct_comp_actToHemiSrc _ _ _ _ _ _ _ _
      rw [hτTgtEq, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ homMk τ_F) ?_
      dsimp only [β, isoHemiTgt, Iso.trans_inv, ArrowConeBundle.rawδ]
      rw [heLeft, Category.assoc, Category.assoc, reassoc_of% hMid]
    rw [← Category.assoc, ← hβProd, Category.assoc, hactEq, hβAct]
    exact (truncPointedMorphism_comm (S.pullTrunc 1) (S.relTrunc 0) (B.rawδ 0) _).symm
  exact Nonempty.intro
    { prodObj := prodObj
      prG := prG
      prF := prF
      toTermG := toTermG
      toTermF := toTermF
      prodSquare := prodSquare
      prodIsPullback := prodIsPullback
      prodSides := prodSides
      pairObj := pairObj
      pairFst := pairFst
      pairSnd := pairSnd
      pairSquare := pairSquare
      pairIsPullback := pairIsPullback
      pairSides := pairSides
      act := act
      unit_law := hUnit
      delta_law := hDelta
      inv_law := hInv
      orbitMap := orbitMap
      orbitMap_fst := horbitFst
      orbitMap_snd := horbitSnd
      orbit_effectiveEpi := horbitEpi }

/-- The degree-zero pointed operation and orbit exactness in `Disc(X_{/x})`. -/
theorem exists_pointedDegreeZeroAction_discreteObjectsCategory_of_edge_infinityTopos
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y : X _⦋0⦌} {f : Edge x y} (S : RelativeHomotopySeq f) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    Nonempty (PointedDegreeZeroActionInDisc (S.δMap 0) (S.iMap 0)
      (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))
      (S.isTruncatedObject_pull 1) (S.isTruncatedObject_rel 0) (S.isTruncatedObject_dom 0)) := by
  obtain ⟨A⟩ := exists_pointedDegreeZeroAction_of_edge_infinityTopos hX S
  exact ⟨A.toDisc (isInfinityTopos_simplicialOvercategory hX x) (isFinal_overcategoryVertex_id x)
    (S.isTruncatedObject_pull 1) (S.isTruncatedObject_rel 0) (S.isTruncatedObject_dom 0)⟩

end DegreeZeroAction

end

end

end HigherToposTheory.RelativeHomotopySequence

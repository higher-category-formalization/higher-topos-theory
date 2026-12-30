module

public import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
public import HigherToposTheory.Chapter5.StronglySaturatedClosure
public import HigherToposTheory.Chapter6.AccessibleBousfieldLocalizations
public import HigherToposTheory.Chapter6.InfinityToposSmallSetLocalization
public import HigherToposTheory.Chapter6.LeftExactLocalizations
public import HigherToposTheory.Chapter6.PullbackObjects
public import HigherToposTheory.Chapter6.RTopPullbacks.CoherentNerve
public import HigherToposTheory.Chapter6.SmallLimitReduction
public import HigherToposTheory.Chapter7.MonomorphismPullbackSquares
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms
public import HigherToposTheory.Chapter7.RTopMonomorphisms

import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter5.StronglySaturatedPreimages
import HigherToposTheory.Chapter6.DisjointCoproductPullback
import HigherToposTheory.Chapter6.FilteredToposCartesianSections.ToposExactness
import HigherToposTheory.Chapter6.InfinitySubobjects
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.LiteralPresentability
import HigherToposTheory.Chapter6.MonomorphismFactorization
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.PullbackStableSaturationRegularMovingComparison
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.StronglySaturatedPreimageSmallGeneration
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.AdjunctionRestriction
import HigherToposTheory.Chapter7.ClosedSubtoposFiberProduct
import HigherToposTheory.Chapter7.ReflectiveTopos
import HigherToposTheory.Chapter7.SheafStalks
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter6.InfinityToposSmallSetLocalization
import all HigherToposTheory.Chapter6.LTopLimits
import all HigherToposTheory.Chapter6.LTopSubcategory
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Localization reductions for pullbacks in `RTop`

Observations (a) and (b) of
[HTT Proposition 6.3.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=631)
(April 9, 2017, printed p. 613):

- **Observation (a)** (`exists_isPullbackSquare_of_monomorphism_target`,
  `exists_isPullbackSquare_rTop_of_target_localization`): if `Z` is a left exact localization of
  `Z₀` (so `Z ↪ Z₀` is a monomorphism in `RTop`), then any pullback square over `Z₀` whose cospan
  factors through `Z` lifts to a pullback square over `Z`.
- **Observation (b)** (`exists_isPullbackSquare_rTop_of_source_localization_one`,
  `exists_isPullbackSquare_rTop_of_source_localizations`): given a pullback square `(W, X, Y, Z)`
  in `RTop` and left exact localizations `X' ↪ X` and `Y' ↪ Y`, the pullback of
  `(X' ⟶ X ⟶ Z ⟵ Y ⟵ Y')` exists unconditionally in `RTop` (using HTT Proposition 6.2.1.2,
  `PullbackStableSaturation.isSmallGeneratedStronglySaturated_pullbackStableClosure`, and
  HTT Example 7.3.4.7, `IsInfinityTopos.hasLeftExactFilteredColimits`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.LocalEquivalences (IsStronglySaturated)
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories (arrowEndpoint leftCylinderEndpoint
  exists_edge_of_homotopyCategory_hom)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.RTopPullbacks

noncomputable section

/-! ### Section 1: General quasicategory pullback reductions -/

section GeneralPullbacks

variable {C : SSet.{v}}

/-- Transposing a square exchanges its left/top and bottom/right sides. -/
theorem IsSquareWithSides.swap {s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C}
    {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (hs : IsSquareWithSides s xa xb ac bc) :
    IsSquareWithSides ((β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ s) xb xa bc ac where
  left := hs.top.trans (by
    rw [← Category.assoc]
    exact congrArg (· ≫ s) (by apply CartesianMonoidalCategory.hom_ext <;> simp))
  top := hs.left.trans (by
    rw [← Category.assoc]
    exact congrArg (· ≫ s) (by apply CartesianMonoidalCategory.hom_ext <;> simp))
  bottom := hs.right.trans (by
    rw [← Category.assoc]
    exact congrArg (· ≫ s) (by apply CartesianMonoidalCategory.hom_ext <;> simp))
  right := hs.bottom.trans (by
    rw [← Category.assoc]
    exact congrArg (· ≫ s) (by apply CartesianMonoidalCategory.hom_ext <;> simp))

/-- Existence of a pullback square is symmetric in the two legs of the cospan. -/
theorem exists_isPullbackSquare_swap {a b c : C _⦋0⦌} {ac : Edge a c} {bc : Edge b c}
    (h : ∃ (x : C _⦋0⦌) (xa : Edge x a) (xb : Edge x b) (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C),
      IsPullbackSquare s ∧ IsSquareWithSides s xa xb ac bc) :
    ∃ (x : C _⦋0⦌) (xb : Edge x b) (xa : Edge x a) (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C),
      IsPullbackSquare s ∧ IsSquareWithSides s xb xa bc ac := by
  obtain ⟨x, xa, xb, s, hs, hsq⟩ := h
  exact ⟨x, xb, xa, (β_ Δ[1] Δ[1]).hom ≫ s, (isPullbackSquare_swap s).2 hs, hsq.swap⟩

private theorem exists_edge_homMk' [C.Quasicategory] {x y : C _⦋0⦌}
    (f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) : ∃ e : Edge x y, homMk e = f := by
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom f
  exact ⟨e, he⟩

/-- Replacing the left leg of a cospan by precomposing with an equivalence preserves the existence
of a pullback square. -/
theorem exists_isPullbackSquare_of_isIso_left [C.Quasicategory] {a' a b c : C _⦋0⦌}
    {e : Edge a' a} (he : IsIso (homMk e)) {ac : Edge a c} {ac' : Edge a' c} {bc : Edge b c}
    (hac : homMk e ≫ homMk ac = homMk ac')
    (h : ∃ (x : C _⦋0⦌) (xa : Edge x a) (xb : Edge x b) (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C),
      IsPullbackSquare s ∧ IsSquareWithSides s xa xb ac bc) :
    ∃ (x : C _⦋0⦌) (xa' : Edge x a') (xb : Edge x b) (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C),
      IsPullbackSquare s ∧ IsSquareWithSides s xa' xb ac' bc := by
  obtain ⟨x, xa, xb, s, hs, hsq⟩ := h
  obtain ⟨xa', hxa'⟩ := exists_edge_homMk' (homMk xa ≫ inv (homMk e))
  obtain ⟨t, ht⟩ := SliceClassification.exists_square_of_comp_eq xa' (Edge.id x) e xa (by
    rw [hxa', Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      HomotopyCategory.homMk_id, Category.id_comp])
  have htPB : IsPullbackSquare t :=
    ht.isPullbackSquare_of_isIso (by rw [HomotopyCategory.homMk_id]; infer_instance) he
  obtain ⟨r, xb', hr, hr'⟩ := htPB.exists_paste hs ht hsq hac
  exact ⟨x, xa', xb', r, hr, hr'⟩

/-- Replacing the left leg of a cospan by a homotopic edge preserves the existence of a pullback
square. -/
theorem exists_isPullbackSquare_of_homMk_eq_left [C.Quasicategory] {a b c : C _⦋0⦌}
    {ac ac' : Edge a c} {bc : Edge b c} (hac : homMk ac = homMk ac')
    (h : ∃ (x : C _⦋0⦌) (xa : Edge x a) (xb : Edge x b) (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C),
      IsPullbackSquare s ∧ IsSquareWithSides s xa xb ac bc) :
    ∃ (x : C _⦋0⦌) (xa : Edge x a) (xb : Edge x b) (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C),
      IsPullbackSquare s ∧ IsSquareWithSides s xa xb ac' bc :=
  exists_isPullbackSquare_of_isIso_left (e := Edge.id a)
    (by rw [HomotopyCategory.homMk_id]; infer_instance)
    (by rw [HomotopyCategory.homMk_id, Category.id_comp, hac]) h

/-- Replacing both legs of a cospan by homotopic edges preserves the existence of a pullback
square. -/
theorem exists_isPullbackSquare_of_homMk_eq [C.Quasicategory] {a b c : C _⦋0⦌}
    {ac ac' : Edge a c} {bc bc' : Edge b c} (hac : homMk ac = homMk ac') (hbc : homMk bc = homMk bc')
    (h : ∃ (x : C _⦋0⦌) (xa : Edge x a) (xb : Edge x b) (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C),
      IsPullbackSquare s ∧ IsSquareWithSides s xa xb ac bc) :
    ∃ (x : C _⦋0⦌) (xa : Edge x a) (xb : Edge x b) (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C),
      IsPullbackSquare s ∧ IsSquareWithSides s xa xb ac' bc' :=
  exists_isPullbackSquare_swap (exists_isPullbackSquare_of_homMk_eq_left hbc
    (exists_isPullbackSquare_swap (exists_isPullbackSquare_of_homMk_eq_left hac h)))

private theorem leftCylinderEndpoint_one_eq :
    leftCylinderEndpoint 1 (Δ[1] : SSet.{v}) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]

private theorem ι₁_eq_lift :
    (SSet.ι₁ : (Δ[1] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1]) =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]

private theorem isSquareWithSides_of_cospan_sides {t : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C}
    {a b c : C _⦋0⦌} {ac : Edge a c} {bc : Edge b c}
    (hac : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ t =
      SSet.yonedaEquiv.symm ac.edge)
    (hbc : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ t =
      SSet.yonedaEquiv.symm bc.edge) :
    ∃ (z : C _⦋0⦌) (za : Edge z a) (zb : Edge z b), IsSquareWithSides t za zb ac bc := by
  let l : (Δ[1] : SSet.{v}) ⟶ C := lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ t
  let m : (Δ[1] : SSet.{v}) ⟶ C := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ t
  have hl : stdSimplex.δ (0 : Fin 2) ≫ l = stdSimplex.δ (1 : Fin 2) ≫
      SSet.yonedaEquiv.symm ac.edge := by
    rw [← hac]
    simp only [l, ← Category.assoc]
    congr 1
    ext <;> simp [stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const]
  have hm : stdSimplex.δ (0 : Fin 2) ≫ m = stdSimplex.δ (1 : Fin 2) ≫
      SSet.yonedaEquiv.symm bc.edge := by
    rw [← hbc]
    simp only [m, ← Category.assoc]
    congr 1
    ext <;> simp [stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const]
  have hlm : stdSimplex.δ (1 : Fin 2) ≫ m = stdSimplex.δ (1 : Fin 2) ≫ l := by
    simp only [l, m, ← Category.assoc]
    congr 1
    ext <;> simp [stdSimplex.δ_one_eq_const]
  refine ⟨C.δ 1 (SSet.yonedaEquiv l), Edge.mk (SSet.yonedaEquiv l) rfl ?_,
    Edge.mk (SSet.yonedaEquiv m) ?_ ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hl, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, ac.src_eq]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hlm, stdSimplex.yonedaEquiv_δ_comp]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hm, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, bc.src_eq]
  · exact ⟨SSet.yonedaEquiv.symm_apply_apply _, SSet.yonedaEquiv.symm_apply_apply _,
      hac.symm, hbc.symm⟩

/-- **Observation (a) in an arbitrary quasicategory.** Let `i : z ⟶ z₀` be a monomorphism in `C`.
If the postcomposed cospan `(ac₀, bc₀)` with `ac₀ ≃ ac ≫ i` and `bc₀ ≃ bc ≫ i` admits a pullback
square in `C`, then `(ac, bc)` admits a pullback square in `C`. -/
theorem exists_isPullbackSquare_of_monomorphism_target [C.Quasicategory] {a b z z₀ : C _⦋0⦌}
    {i : Edge z z₀} (hi : IsMonomorphism i)
    {ac : Edge a z} {bc : Edge b z} {ac₀ : Edge a z₀} {bc₀ : Edge b z₀}
    (hac : homMk ac ≫ homMk i = homMk ac₀) (hbc : homMk bc ≫ homMk i = homMk bc₀)
    (h : ∃ (x : C _⦋0⦌) (xa : Edge x a) (xb : Edge x b) (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C),
      IsPullbackSquare s ∧ IsSquareWithSides s xa xb ac₀ bc₀) :
    ∃ (x : C _⦋0⦌) (xa : Edge x a) (xb : Edge x b) (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C),
      IsPullbackSquare s ∧ IsSquareWithSides s xa xb ac bc := by
  obtain ⟨x, xa, xb, O, hO, hOsq⟩ := h
  obtain ⟨R₀, hR₀sq⟩ := SliceClassification.exists_square_of_comp_eq ac (Edge.id a) i ac₀ (by
    rw [HomotopyCategory.homMk_id, Category.id_comp, hac])
  have hR₀PB : IsPullbackSquare R₀ := by
    refine (hR₀sq.isPullbackSquare_iff_of_isMonomorphism
      (isMonomorphism_of_isIso (Edge.id a) (by rw [HomotopyCategory.homMk_id]; infer_instance))
      hi).2 fun {w} za zb _ ↦ ?_
    exact ⟨zb, by rw [HomotopyCategory.homMk_id, Category.comp_id]⟩
  let R := (β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ R₀
  have hRPB : IsPullbackSquare R := (isPullbackSquare_swap R₀).2 hR₀PB
  have hRsq : IsSquareWithSides R (Edge.id a) ac ac₀ i := hR₀sq.swap
  obtain ⟨cs⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hbc
  let T : (Δ[2] : SSet.{v}) ⟶ C := SSet.yonedaEquiv.symm cs.simplex
  have hT₂ : stdSimplex.δ (2 : Fin 3) ≫ T = SSet.yonedaEquiv.symm bc.edge := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, cs.d₂]
  have hT₀ : stdSimplex.δ (0 : Fin 3) ≫ T = SSet.ι₁ ≫ R := by
    rw [ι₁_eq_lift, ← hRsq.right]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, cs.d₀]
  have hT₁ : stdSimplex.δ (1 : Fin 3) ≫ T = SSet.ι₁ ≫ O := by
    rw [ι₁_eq_lift, ← hOsq.right]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, cs.d₁]
  have hCol : leftCylinderEndpoint 1 (Δ[1] : SSet.{v}) ≫ O =
      leftCylinderEndpoint 1 (Δ[1] : SSet.{v}) ≫ R := by
    rw [leftCylinderEndpoint_one_eq, ← hOsq.bottom, ← hRsq.bottom]
  obtain ⟨P, hRight, hOuter, hBot, hLeftIff⟩ :=
    exists_pullbackPrism_of_triangle O R T hRPB hCol hT₀ hT₁
  let L := leftSquareInclusion ≫ P
  have hLPB : IsPullbackSquare L := hLeftIff.2 hO
  have hLbot : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ L =
      SSet.yonedaEquiv.symm ac.edge := by
    have hface : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ leftSquareInclusion =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ rightSquareInclusion := by
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t
        apply stdSimplex.ext; intro j; rfl
      · simp [leftSquareInclusion, rightSquareInclusion]
    rw [show L = leftSquareInclusion ≫ P from rfl, ← Category.assoc, hface, Category.assoc,
      hRight, ← hRsq.top]
  have hLright : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ L =
      SSet.yonedaEquiv.symm bc.edge := by
    have hface : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ leftSquareInclusion =
        stdSimplex.δ (2 : Fin 3) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [leftSquareInclusion, SSet.ι₁]
      · simp [leftSquareInclusion, SSet.ι₁]
    rw [show L = leftSquareInclusion ≫ P from rfl, ← Category.assoc, hface, Category.assoc,
      hBot, hT₂]
  obtain ⟨w, wa, wb, hLsq⟩ := isSquareWithSides_of_cospan_sides hLbot hLright
  exact ⟨w, wa, wb, L, hLPB, hLsq⟩

/-- A quasicategory `C` admits pullbacks if every pair of edges `ac : a ⟶ c`, `bc : b ⟶ c`
extends to a pullback square. -/
theorem admitsPullbacks_of_forall_exists_isPullbackSquare [C.Quasicategory]
    (h : ∀ {a b c : C _⦋0⦌} (ac : Edge a c) (bc : Edge b c),
      ∃ (x : C _⦋0⦌) (xa : Edge x a) (xb : Edge x b) (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C),
        IsPullbackSquare s ∧ IsSquareWithSides s xa xb ac bc) :
    AdmitsPullbacks C := by
  intro p
  let bc : Edge (C.δ 1 (SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ p)))
      (C.δ 0 (SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ p))) := Edge.mk' (SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ p))
  have htgt : C.δ 0 (SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ p)) =
      C.δ 0 (SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ p)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      ← Category.assoc, ← Category.assoc, horn₂₂.isPushout.w]
  let ac : Edge (C.δ 1 (SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ p)))
      (C.δ 0 (SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ p))) :=
    Edge.mk (SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ p)) rfl htgt
  obtain ⟨x, xa, xb, s, hs, hsq⟩ := h ac bc
  let q : simplicialLeftCone (Λ[2, 2] : SSet.{v}) ⟶ C :=
    cospanConeProductIso.hom ≫ s
  refine ⟨q, ?_, ?_⟩
  · have hq : simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{v}) ≫ q = productSquareCospan ≫ s := by
      change simplicialJoinInr (Δ[0] : SSet.{v}) Λ[2, 2] ≫ cospanConeProductIso.hom ≫ s = _
      rw [← productSquareCospan_eq, Category.assoc]
      rfl
    rw [hq]
    apply horn₂₂.isPushout.hom_ext
    · rw [← Category.assoc, productSquareCospan_first, ι₁_eq_lift, ← hsq.right]
      exact Equiv.symm_apply_apply _ _
    · rw [← Category.assoc, productSquareCospan_second, ← hsq.bottom]
      exact Equiv.symm_apply_apply _ _
  · exact (DisjointCoproductPullback.isPullbackSquare_iff_isLimitDiagram_cospan s).1 hs

end GeneralPullbacks

/-! ### Section 2: Accessible left exact localizations and monomorphisms in `RTop` -/

private theorem functionSpaceVertexEquiv_symm_eq_uncurry' {T C : SSet.{v}}
    (x : ((ihom T).obj C) _⦋0⦌) :
    (functionSpaceVertexEquiv T C).symm x = uncurry' ((SSet.unitHomEquiv _).symm x) := by
  have h : (isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).hom ≫
      SSet.yonedaEquiv.symm x = (SSet.unitHomEquiv _).symm x := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change (((isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).hom ≫
      SSet.yonedaEquiv.symm x).app (op ⦋0⦌)) PUnit.unit = x
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    change ((ihom T).obj C).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]
  change uncurry' ((isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).hom ≫
    SSet.yonedaEquiv.symm x) = _
  rw [h]

private theorem hasPullbacksCommutingWithFilteredColimits_of_isInfinityTopos {W : SSet.{u + 1}}
    (hW : IsInfinityTopos.{u, u + 1} W) :
    PullbackStableSaturation.HasPullbacksCommutingWithFilteredColimits.{u + 1, u} W := by
  let : W.Quasicategory := hW.quasicategory_ambient
  intro K hK hFilt q hq hLim
  let : FunctorToTypes.Small.{u} K := hK
  obtain ⟨L⟩ := FilteredToposCartesianSections.IsInfinityTopos.hasLeftExactFilteredColimits hW K hFilt
  have hRes := L.isLimitDiagram_comp_of_pointwise_colimitDiagram
    (K := (Λ[2, 2] : SSet.{u + 1})) (𝟙 (simplicialLeftCone (Λ[2, 2] : SSet.{u + 1}))) q
    (fun y ↦ hq y) (fun x ↦ by
      have hx : 𝟙 (simplicialLeftCone (Λ[2, 2] : SSet.{u + 1})) ≫
          (functionSpaceVertexEquiv (simplicialLeftCone (Λ[2, 2] : SSet.{u + 1})) W).symm
            ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x) =
          uncurry' ((SSet.unitHomEquiv _).symm
            ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x)) :=
        (Category.id_comp _).trans (functionSpaceVertexEquiv_symm_eq_uncurry' _)
      exact hx.symm ▸ hLim x)
  have hEnd : 𝟙 (simplicialLeftCone (Λ[2, 2] : SSet.{u + 1})) ≫
      (functionSpaceVertexEquiv (simplicialLeftCone (Λ[2, 2] : SSet.{u + 1})) W).symm
        (colimitConeApex q) =
      uncurry' ((SSet.unitHomEquiv _).symm
        (q.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
    have hApex : colimitConeApex q = q.app (op ⦋0⦌) (simplicialRightConeVertex K) :=
      SSet.yonedaEquiv_comp (simplicialJoinInr K Δ[0]) (q : simplicialJoin K Δ[0] ⟶ _)
    rw [Category.id_comp, functionSpaceVertexEquiv_symm_eq_uncurry', hApex]
  exact hEnd ▸ hRes

private theorem isSmallGeneratedStronglySaturated_pullbackStableClosure_of_isInfinityTopos
    {W : SSet.{u + 1}} (hW : IsInfinityTopos.{u, u + 1} W)
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ W)) [Small.{u} S] :
    IsSmallGeneratedStronglySaturated.{u + 1, u}
      (PullbackStableSaturation.pullbackStableClosure.{u + 1, u} S) := by
  let : W.Quasicategory := hW.quasicategory_ambient
  exact PullbackStableSaturation.isSmallGeneratedStronglySaturated_pullbackStableClosure.{u, u + 1}
    (IsInfinityTopos.isPresentableQuasicategory hW)
    (IsInfinityTopos.hasSmallUniversalColimits_anyUniverse hW)
    (hasPullbacksCommutingWithFilteredColimits_of_isInfinityTopos hW) S

private instance isClosedUnderIsomorphisms_localObjectsFor {W : SSet.{u + 1}} [W.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ W)) :
    (localObjectsFor S).IsClosedUnderIsomorphisms where
  of_iso {x y} e hx := by
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    exact isLocal_of_iso e hx

/-- If `W` is an ∞-topos and `S` is a `u`-small set of arrows whose strongly saturated closure is
pullback-stable, then `fullSubcategory W (localObjectsFor S)` is an ∞-topos and its inclusion is
a fully faithful geometric morphism whose reflector inverts `stronglySaturatedClosure S`. -/
theorem exists_geometricMorphism_localObjects {W : SSet.{u + 1}}
    (hW : IsInfinityTopos.{u, u + 1} W) (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ W)) [Small.{u} S]
    (hPB : IsPullbackStableArrowClass (stronglySaturatedClosure.{u + 1, u} S)) :
    ∃ (_hW' : IsInfinityTopos.{u, u + 1} (fullSubcategory W (localObjectsFor S) : SSet.{u + 1}))
      (φ : GeometricMorphism.{u, u + 1} (fullSubcategory W (localObjectsFor S) : SSet.{u + 1}) W),
      φ.pushforward = (fullSubcategory W (localObjectsFor S)).ι ∧
      invertedArrows φ.inverseImage = stronglySaturatedClosure.{u + 1, u} S := by
  let : W.Quasicategory := hW.quasicategory_ambient
  let W' := (fullSubcategory W (localObjectsFor S) : SSet.{u + 1})
  let : W'.Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L', hL'adj, hL'inv, κ', hκ'⟩ := hW.exists_smallSetLocalization S
  have hL'lex : IsLeftExact L' := by
    refine (isLeftExact_iff_isPullbackStable_invertedArrows L'
      (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
        hW.admitsFiniteColimits_op K p)
      (isLocalizationFunctor_of_leftAdjoint_fullSubcategory _ hL'adj)).2 ?_
    rwa [hL'inv]
  obtain ⟨C, _, L, R, adj, hR, hL, κ, hκ⟩ := id hW
  let μ : Cardinal.{u} := Order.succ (max κ κ')
  have hμreg : μ.IsRegular := Cardinal.isRegular_succ (le_max_of_le_left hκ.isRegular.aleph0_le)
  have hκμ : κ ≤ μ := (le_max_left κ κ').trans (Order.le_succ _)
  have hκ'μ : κ' ≤ μ := (le_max_right κ κ').trans (Order.le_succ _)
  have hW'topos : IsInfinityTopos.{u, u + 1} W' := by
    refine isInfinityTopos_of_presheafEquivalence (categoricalEquivalences.id_mem _)
      (isQuasicategoryLeftAdjoint_comp _ _ _ _ adj hL'adj)
      (SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_fullSubcategory_ι _) hR)
      (hL.comp hL'lex) hμreg fun {K} _ hK c hc ↦ ?_
    have hKκ : IsKappaFiltered K κ :=
      ⟨hK.1, hκ.isRegular, fun _ hlt f ↦ hK.2.2 (lt_of_lt_of_le hlt (Cardinal.lift_le.2 hκμ)) f⟩
    have hKκ' : IsKappaFiltered K κ' :=
      ⟨hK.1, hκ'.isRegular, fun _ hlt f ↦ hK.2.2 (lt_of_lt_of_le hlt (Cardinal.lift_le.2 hκ'μ)) f⟩
    have hcW : IsColimitDiagram (c ≫ (fullSubcategory W (localObjectsFor S)).ι) :=
      hL'adj.isColimitDiagram_comp_right (isFullyFaithful_fullSubcategory_ι _)
        (hκ'.exists_colimit hKκ') (hκ'.preserves_colimit hKκ') c hc
    exact (congrArg IsColimitDiagram (Category.assoc _ _ _)).mp
      (adj.isColimitDiagram_comp_right hR (hκ.exists_colimit hKκ) (hκ.preserves_colimit hKκ)
        _ hcW)
  exact ⟨hW'topos, ⟨hW'topos, hW, (fullSubcategory W (localObjectsFor S)).ι, L', hL'adj, hL'lex⟩,
    rfl, hL'inv⟩

private theorem isIso_homMk_mk'_iff {C : SSet.{v}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : Edge x y) : IsIso (homMk (Edge.mk' e.edge)) ↔ IsIso (homMk e) := by
  obtain ⟨e, rfl, rfl⟩ := e
  exact Iff.rfl

private theorem isEquivalenceEdge_comp_iff_of_isCategoricalEquivalence {A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] {e : A ⟶ B} (he : SimplicialMap.IsCategoricalEquivalence e)
    (f : (Δ[1] : SSet.{v}) ⟶ A) :
    IsEquivalenceEdge (f ≫ e) ↔ IsEquivalenceEdge f := by
  have : (mapHomotopyCategory e).IsEquivalence := he.isEquivalence_mapHomotopyCategory
  change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (f ≫ e)))) ↔
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv f)))
  rw [SSet.yonedaEquiv_comp]
  change IsIso (homMk (Edge.mk' ((Edge.mk' (SSet.yonedaEquiv f)).map e).edge)) ↔ _
  rw [isIso_homMk_mk'_iff]
  exact ⟨fun h ↦ by
      have : IsIso ((mapHomotopyCategory e).map (homMk (Edge.mk' (SSet.yonedaEquiv f)))) := h
      exact isIso_of_reflects_iso _ (mapHomotopyCategory e),
    fun h ↦ by
      have : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv f))) := h
      exact Functor.map_isIso (mapHomotopyCategory e) (homMk (Edge.mk' (SSet.yonedaEquiv f)))⟩

private theorem isEquivalenceEdge_comp_of_isEquivalenceEdge {A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] {f : (Δ[1] : SSet.{v}) ⟶ A} (hf : IsEquivalenceEdge f)
    (F : A ⟶ B) : IsEquivalenceEdge (f ≫ F) := by
  have : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv f))) := hf
  change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (f ≫ F))))
  rw [SSet.yonedaEquiv_comp]
  change IsIso (homMk (Edge.mk' ((Edge.mk' (SSet.yonedaEquiv f)).map F).edge))
  rw [isIso_homMk_mk'_iff]
  exact Functor.map_isIso (mapHomotopyCategory F) (homMk (Edge.mk' (SSet.yonedaEquiv f)))

/-- Every fully faithful geometric morphism `i : X' ⟶ X` factors through the full subcategory of
`S`-local objects of `X` for a `u`-small set `S` of arrows inverted by `i.inverseImage`, via a
categorical equivalence `e : X' ⟶ fullSubcategory X (localObjectsFor S)`. -/
theorem exists_small_localObjects_factorization {X' X : SSet.{u + 1}}
    (i : GeometricMorphism.{u, u + 1} X' X) (hi : SimplicialMap.IsFullyFaithful i.pushforward) :
    ∃ (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)), Small.{u} S ∧
      (S ⊆ invertedArrows i.inverseImage) ∧
      ∃ (e : X' ⟶ (fullSubcategory X (localObjectsFor S) : SSet.{u + 1})),
        SimplicialMap.IsCategoricalEquivalence e ∧
        e ≫ (fullSubcategory X (localObjectsFor S)).ι = i.pushforward ∧
        IsInfinityTopos.{u, u + 1} (fullSubcategory X (localObjectsFor S) : SSet.{u + 1}) ∧
        ∃ (ιφ : GeometricMorphism.{u, u + 1}
            (fullSubcategory X (localObjectsFor S) : SSet.{u + 1}) X),
          ιφ.pushforward = (fullSubcategory X (localObjectsFor S)).ι ∧
          AreHomotopic (i.inverseImage ≫ e) ιφ.inverseImage := by
  let : X'.Quasicategory := i.sourceTopos.quasicategory_ambient
  let : X.Quasicategory := i.targetTopos.quasicategory_ambient
  let P : ObjectProperty X.HomotopyCategory := essentialImageProperty i.pushforward
  have : P.IsClosedUnderIsomorphisms := inferInstance
  let Xloc := (fullSubcategory X P : SSet.{u + 1})
  let : Xloc.Quasicategory := fullSubcategory_quasicategory _
  have hRange : Subcomplex.range i.pushforward ≤ fullSubcategory X P :=
    range_le_fullSubcategory_of_vertices P i.pushforward fun x ↦ ⟨HomotopyCategory.mk x, ⟨Iso.refl _⟩⟩
  let e : X' ⟶ Xloc := Subcomplex.lift i.pushforward hRange
  have heι : e ≫ (fullSubcategory X P).ι = i.pushforward := Subcomplex.lift_ι _ _
  have heCat : SimplicialMap.IsCategoricalEquivalence e := by
    rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences,
      LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse]
    refine ⟨⟨fun y ↦ ?_⟩, fun x y ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
      obtain ⟨x, ⟨iso⟩⟩ := (mem_fullSubcategory_obj_zero P y.1).1 y.2
      obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
      obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
      refine ⟨HomotopyCategory.mk x, ⟨ff.preimageIso ?_⟩⟩
      exact eqToIso (congrArg (fun f : X' ⟶ X ↦ HomotopyCategory.mk (f.app (op ⦋0⦌) x)) heι) ≪≫ iso
    · have hff := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
        i.pushforward).1 hi x y
      rw [← heι, LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at hff
      let _ := isIso_rightMappingSpaceMap_fullSubcategory_ι P (e.app (op ⦋0⦌) x) (e.app (op ⦋0⦌) y)
      let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
      let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
        (e.app (op ⦋0⦌) x) (e.app (op ⦋0⦌) y)
      let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
        (((e ≫ (fullSubcategory X P).ι).app (op ⦋0⦌)) x)
        (((e ≫ (fullSubcategory X P).ι).app (op ⦋0⦌)) y)
      rw [← categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan] at hff ⊢
      exact (categoricalEquivalences.cancel_right_of_respectsIso
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap e x y)
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (fullSubcategory X P).ι
          (e.app (op ⦋0⦌) x) (e.app (op ⦋0⦌) y))).1 hff
  have heAdj : IsQuasicategoryLeftAdjoint (i.inverseImage ≫ e) (fullSubcategory X P).ι := by
    obtain ⟨q, hqe, heq⟩ := (SSet.categoricalEquivalences_iff_exists_inverse e).1
      heCat.categoricalEquivalences
    have hqe' : AreHomotopic (q ≫ e) (𝟙 Xloc) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 heq
    have heq' : AreHomotopic (e ≫ q) (𝟙 X') :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hqe
    have hqAdj : IsQuasicategoryLeftAdjoint e q :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id heq' hqe'
    have hcomp := isQuasicategoryLeftAdjoint_comp _ _ _ _ i.adjunction hqAdj
    have hR : AreHomotopic (q ≫ i.pushforward) (fullSubcategory X P).ι := by
      rw [← heι, ← Category.assoc]
      exact (hqe'.comp_right _).trans (by rw [Category.id_comp]; exact AreHomotopic.refl _)
    exact hcomp.of_areHomotopic_right hR
  have hLocTopos : IsInfinityTopos.{u, u + 1} Xloc :=
    isInfinityTopos_of_categoricalEquivalence heCat.categoricalEquivalences i.sourceTopos
  have hXacc : IsIndAccessible.{u} X :=
    (IsInfinityTopos.isIndAccessible_and_universal_and_effective i.targetTopos).1.1
  have hLocAcc : IsIndAccessible.{u} Xloc :=
    (IsInfinityTopos.isIndAccessible_and_universal_and_effective hLocTopos).1.1
  obtain ⟨J, Sfam, hSinv, hSloc⟩ :=
    exists_small_family_isLocal_iff_of_isAccessibleLocalization hXacc P heAdj (.inl hLocAcc)
  let S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X) := Set.range Sfam
  have hSsmall : Small.{u} S := inferInstance
  have hPeq : P = localObjectsFor S := by
    ext x
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    change P (HomotopyCategory.mk x) ↔ localObjectsFor S (HomotopyCategory.mk x)
    rw [hSloc x]
    change LocalizationLeftAdjoints.IsLocal Sfam x ↔ LocalEquivalences.IsLocal (Set.range Sfam) x
    have hEdgeIff : ∀ j,
        IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge (edgeOfSimplicialMap (Sfam j)))
          (SimplicialMap.homotopyEnrichmentVertex X x)) ↔
        IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge (Edge.mk' (SSet.yonedaEquiv (Sfam j))))
          (SimplicialMap.homotopyEnrichmentVertex X x)) := by
      intro j
      have aux : ∀ {a₁ b₁ a₂ b₂ : X _⦋0⦌} {e₁ : Edge a₁ b₁} {e₂ : Edge a₂ b₂}, e₁.edge = e₂.edge →
          (IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e₁)
            (SimplicialMap.homotopyEnrichmentVertex X x)) ↔
           IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e₂)
            (SimplicialMap.homotopyEnrichmentVertex X x))) := by
        rintro _ _ _ _ ⟨e₁, rfl, rfl⟩ ⟨e₂, rfl, rfl⟩ h
        subst h
        exact Iff.rfl
      exact aux rfl
    constructor
    · rintro h _ ⟨j, rfl⟩
      exact (sees_iff_preHom x (Sfam j)).2 ((hEdgeIff j).2 (h j))
    · intro h j
      exact (hEdgeIff j).1 ((sees_iff_preHom x (Sfam j)).1 (h (Sfam j) ⟨j, rfl⟩))
  have hSsub : S ⊆ invertedArrows i.inverseImage := by
    rintro _ ⟨j, rfl⟩
    have hj : IsEquivalenceEdge (Sfam j ≫ i.inverseImage ≫ e) :=
      (mem_invertedArrows_iff_isEquivalenceEdge (i.inverseImage ≫ e) (Sfam j)).1 (hSinv j)
    have hj' : IsEquivalenceEdge ((Sfam j ≫ i.inverseImage) ≫ e) := by
      rwa [Category.assoc]
    exact (mem_invertedArrows_iff_isEquivalenceEdge i.inverseImage (Sfam j)).2
      ((isEquivalenceEdge_comp_iff_of_isCategoricalEquivalence heCat _).1 hj')
  have hLex : IsLeftExact (i.inverseImage ≫ e) :=
    i.leftExact.comp (isLeftExact_of_isCategoricalEquivalence heCat)
  refine ⟨S, hSsmall, hSsub, ?_⟩
  rw [← hPeq]
  exact ⟨e, heCat, heι, hLocTopos,
    ⟨hLocTopos, i.targetTopos, (fullSubcategory X P).ι, i.inverseImage ≫ e, heAdj, hLex⟩,
    rfl, AreHomotopic.refl _⟩

/-- A geometric morphism as an edge of `rTop.{u}` between its `toposVertex` endpoints. -/
def rTopSide {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y) :
    Edge (toposVertex p.sourceTopos) (toposVertex p.targetTopos) :=
  Edge.mk (SSet.yonedaEquiv (geometricMorphismEdge p))
    (by
      apply Subtype.ext
      apply catInfinity.vertexEquiv.{u + 1}.injective
      obtain ⟨h, -, -⟩ := edgeFunctor_geometricMorphismEdge p
      change catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv
        (geometricMorphismEdge p)).1) = _
      have hy : (SSet.yonedaEquiv (geometricMorphismEdge p)).1 =
          SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.{u}.ι) := by
        rw [SSet.yonedaEquiv_comp]; rfl
      rw [hy, h]
      exact (Equiv.apply_symm_apply _ _).symm)
    (by
      apply Subtype.ext
      apply catInfinity.vertexEquiv.{u + 1}.injective
      obtain ⟨-, h, -⟩ := edgeFunctor_geometricMorphismEdge p
      change catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv
        (geometricMorphismEdge p)).1) = _
      have hy : (SSet.yonedaEquiv (geometricMorphismEdge p)).1 =
          SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.{u}.ι) := by
        rw [SSet.yonedaEquiv_comp]; rfl
      rw [hy, h]
      exact (Equiv.apply_symm_apply _ _).symm)

theorem rTopSide_edge {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y) :
    SSet.yonedaEquiv.symm (rTopSide p).edge = geometricMorphismEdge p :=
  Equiv.symm_apply_apply _ _

private theorem categoricalEquivalences_eqToHom_sset {A B : SSet.{v}} (h : A = B) :
    categoricalEquivalences (eqToHom h) :=
  categoricalEquivalences.of_isIso _

theorem homMk_rTopSide_comp {X Y Z : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) (q : GeometricMorphism.{u, u + 1} Y Z)
    (r : GeometricMorphism.{u, u + 1} X Z)
    (h : AreHomotopic (p.pushforward ≫ q.pushforward) r.pushforward) :
    homMk (rTopSide p) ≫ homMk (rTopSide q) = homMk (rTopSide r) := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let idZ := identityGeometricMorphism q.targetTopos
  obtain ⟨σ, hTop, hBot, hLeft, hRight⟩ := exists_toposSquare_of_areHomotopic p r q idZ (by
    rw [identityGeometricMorphism_pushforward, Category.comp_id]
    exact h)
  have hsq : IsSquareWithSides σ (rTopSide p) (rTopSide r) (rTopSide q) (rTopSide idZ) :=
    ⟨(rTopSide_edge _).trans hTop.symm, (rTopSide_edge _).trans hLeft.symm,
     (rTopSide_edge _).trans hRight.symm, (rTopSide_edge _).trans hBot.symm⟩
  have h1 := hsq.homMk_comp_eq
  have hcompId : rTopSide idZ = Edge.id (toposVertex q.targetTopos) := by
    apply Edge.ext
    apply Subtype.ext
    apply SSet.yonedaEquiv.symm.injective
    have hL : SSet.yonedaEquiv.symm (rTopSide idZ).edge.1 =
        geometricMorphismEdge idZ ≫ rTop.{u}.ι := by
      rw [← rTopSide_edge idZ, SSet.yonedaEquiv_symm_comp]; rfl
    have hR : SSet.yonedaEquiv.symm (Edge.id (toposVertex q.targetTopos)).edge.1 =
        SSet.const (toposVertex q.targetTopos).1 := by
      have h1 : SSet.yonedaEquiv.symm (Edge.id (toposVertex q.targetTopos)).edge.1 =
          SSet.yonedaEquiv.symm (Edge.id (toposVertex q.targetTopos)).edge ≫ rTop.{u}.ι := by
        rw [SSet.yonedaEquiv_symm_comp]; rfl
      rw [h1, edge_id_eq_yonedaEquiv_const, Equiv.symm_apply_apply]; rfl
    rw [hL, hR, geometricMorphismEdge_ι, identityGeometricMorphism_pushforward]
    exact catInfinity_edgeEquiv_symm_id (toSmallQuasicategory q.targetTopos)
  rw [hcompId, HomotopyCategory.homMk_id, Category.comp_id] at h1
  exact h1

/-- Every categorical equivalence geometric morphism is an equivalence in `rTop.{u}`. -/
theorem isIso_homMk_rTopSide_of_categoricalEquivalences {X Y : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : categoricalEquivalences p.pushforward) : IsIso (homMk (rTopSide p)) := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  rw [← isIso_homMk_mk'_iff, isIso_homMk_rTop_iff]
  have hy : (SSet.yonedaEquiv (geometricMorphismEdge p)).1 =
      SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.{u}.ι) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  change categoricalEquivalences (edgeFunctor (SSet.yonedaEquiv (geometricMorphismEdge p)).1)
  rw [hy]
  obtain ⟨_, _, heq⟩ := edgeFunctor_geometricMorphismEdge p
  rw [heq]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_eqToHom_sset _)
    (categoricalEquivalences.comp_mem _ _ hp (categoricalEquivalences_eqToHom_sset _))

/-- **Every fully faithful geometric morphism is a monomorphism in `rTop.{u}`.** -/
theorem isMonomorphism_rTopSide_of_isFullyFaithful {Z Z₀ : SSet.{u + 1}}
    (i : GeometricMorphism.{u, u + 1} Z Z₀) (hi : SimplicialMap.IsFullyFaithful i.pushforward) :
    IsMonomorphism (rTopSide i) := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let : Z.Quasicategory := i.sourceTopos.quasicategory_ambient
  let : Z₀.Quasicategory := i.targetTopos.quasicategory_ambient
  obtain ⟨S, -, -, e, heCat, heι, hLocTopos, ιφ, hιφ, -⟩ :=
    exists_small_localObjects_factorization i hi
  obtain ⟨eφ, heφ, -, -⟩ :=
    exists_geometricMorphism_of_equivalence i.sourceTopos hLocTopos heCat.categoricalEquivalences
  have hMonoι : IsMonomorphism (rTopSide ιφ) := by
    have hM : Mono ιφ.pushforward := hιφ ▸ inferInstance
    have hIso : quasicategoryIsofibrations ιφ.pushforward :=
      hιφ ▸ quasicategoryIsofibrations_fullSubcategory_ι (localObjectsFor S)
    exact isMonomorphism_of_geometricMorphismEdge ιφ hIso (rTopSide ιφ) (rTopSide_edge ιφ)
  have hIsoE : IsIso (homMk (rTopSide eφ)) :=
    isIso_homMk_rTopSide_of_categoricalEquivalences eφ (heφ.symm ▸ heCat.categoricalEquivalences)
  have hComp : homMk (rTopSide eφ) ≫ homMk (rTopSide ιφ) = homMk (rTopSide i) :=
    homMk_rTopSide_comp eφ ιφ i (by rw [heφ, hιφ, heι]; exact AreHomotopic.refl _)
  exact (isMonomorphism_comp_iff hMonoι hComp).2 (isMonomorphism_of_isIso (rTopSide eφ) hIsoE)

/-! ### Section 3: Observation (a) for `RTop` -/

/-- **Observation (a) of HTT Proposition 6.3.4.6.** Let `g : X ⟶ Z` and `f : Y ⟶ Z` be geometric
morphisms, and let `i : Z ⟶ Z₀` be a fully faithful geometric morphism (a left exact localization).
If the postcomposed cospan `(g ≫ i, f ≫ i)` admits a pullback in `rTop.{u}`, then `(g, f)` admits
a pullback in `rTop.{u}`. -/
theorem exists_isPullbackSquare_rTop_of_target_localization {X Y Z Z₀ : SSet.{u + 1}}
    (g : GeometricMorphism.{u, u + 1} X Z) (f : GeometricMorphism.{u, u + 1} Y Z)
    (i : GeometricMorphism.{u, u + 1} Z Z₀) (hi : SimplicialMap.IsFullyFaithful i.pushforward)
    (h : ∃ (w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) (wx : Edge w (toposVertex g.sourceTopos))
        (wy : Edge w (toposVertex f.sourceTopos))
        (s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (rTop.{u} : SSet.{u + 2})),
      IsPullbackSquare s ∧ IsSquareWithSides s wx wy (rTopSide (g.comp i)) (rTopSide (f.comp i))) :
    ∃ (w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) (wx : Edge w (toposVertex g.sourceTopos))
        (wy : Edge w (toposVertex f.sourceTopos))
        (s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (rTop.{u} : SSet.{u + 2})),
      IsPullbackSquare s ∧ IsSquareWithSides s wx wy (rTopSide g) (rTopSide f) := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  exact exists_isPullbackSquare_of_monomorphism_target
    (isMonomorphism_rTopSide_of_isFullyFaithful i hi)
    (homMk_rTopSide_comp g i (g.comp i) (AreHomotopic.refl _))
    (homMk_rTopSide_comp f i (f.comp i) (AreHomotopic.refl _)) h

/-! ### Section 4: Observation (b) for `RTop` -/

/-- For an adjunction `F ⊣ G`, `G(y)` is `S`-local for all `y` iff `F` inverts every arrow in `S`. -/
private theorem forall_isLocal_rightAdjoint_iff {A B : SSet.{u + 1}} [A.Quasicategory]
    [B.Quasicategory] {F : A ⟶ B} {G : B ⟶ A} (adj : IsQuasicategoryLeftAdjoint F G)
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ A)) :
    (∀ y : B _⦋0⦌, LocalEquivalences.IsLocal S (G.app (op ⦋0⦌) y)) ↔ S ⊆ invertedArrows F := by
  constructor
  · intro h f hf
    exact (mem_invertedArrows_iff_forall_sees adj f).2 fun y ↦ h y f hf
  · intro h y f hf
    exact (mem_invertedArrows_iff_forall_sees adj f).1 (h hf) y

/-- The class of arrows inverted by a left exact small-colimit-preserving functor between ∞-topoi
is strongly saturated and pullback-stable. -/
private theorem isStronglySaturated_and_isPullbackStable_invertedArrows
    {W V : SSet.{u + 1}} (hW : IsInfinityTopos.{u, u + 1} W) (hV : IsInfinityTopos.{u, u + 1} V)
    {F : W ⟶ V} (hCol : PresheafAmbient.PreservesSmallColimits.{u} F) (hLex : IsLeftExact F) :
    IsStronglySaturated.{u + 1, u} (invertedArrows F) ∧
      IsPullbackStableArrowClass (invertedArrows F) := by
  let : W.Quasicategory := hW.quasicategory_ambient
  let : V.Quasicategory := hV.quasicategory_ambient
  refine ⟨?_, ?_⟩
  · let E : Set ((Δ[1] : SSet.{u + 1}) ⟶ V) := {g | IsEquivalenceEdge g}
    have hEq : invertedArrows F = {f | f ≫ F ∈ E} := by
      ext f
      exact mem_invertedArrows_iff_isEquivalenceEdge F f
    rw [hEq]
    have hVsat : IsStronglySaturated.{u + 1, u} E := by
      have h : E = {g | LocalEquivalences.IsLocalEquivalence
          (∅ : Set ((Δ[1] : SSet.{u + 1}) ⟶ V)) g} := by
        ext g
        constructor
        · intro hg z _
          exact (isEquivalenceEdge_iff_forall_sees g).1 hg z
        · intro hg
          exact (isEquivalenceEdge_iff_forall_sees g).2 fun z ↦ hg z fun _ hmem ↦ hmem.elim
      rw [h]
      exact LocalEquivalences.isStronglySaturated_isLocalEquivalence
        (fun _ _ p ↦ hV.admitsSmallColimits p) ∅
    exact hVsat.preimage F hW.admitsSmallColimits hV.admitsSmallColimits hCol
  · exact hLex.isPullbackStable_invertedArrows fun K _ p ↦
      admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hW.admitsFiniteColimits_op K p

private theorem exists_geometricMorphism_of_rTop_edge {A B : SSet.{u + 1}}
    {hA : IsInfinityTopos.{u, u + 1} A} {hB : IsInfinityTopos.{u, u + 1} B}
    (e : Edge (toposVertex hA) (toposVertex hB)) :
    ∃ φ : GeometricMorphism.{u, u + 1} A B, e = rTopSide φ := by
  have h1 : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 e.edge.1) =
      toSmallQuasicategory hA :=
    (congrArg (fun u ↦ catInfinity.vertexEquiv.{u + 1} u.1) e.src_eq).trans
      (Equiv.apply_symm_apply _ _)
  have h0 : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 e.edge.1) =
      toSmallQuasicategory hB :=
    (congrArg (fun u ↦ catInfinity.vertexEquiv.{u + 1} u.1) e.tgt_eq).trans
      (Equiv.apply_symm_apply _ _)
  have aux : ∀ (s : (rTop.{u} : SSet.{u + 2}) _⦋1⦌) (X₀ Y₀ : SmallQuasicategory.{u + 1}),
      catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 s.1) = X₀ →
      catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 s.1) = Y₀ →
      ∃ φ : GeometricMorphism.{u, u + 1} X₀.1 Y₀.1,
        ((catInfinity.edgeEquiv.{u + 1} X₀ Y₀).symm φ.pushforward).val =
          SSet.yonedaEquiv.symm s.1 := by
    intro s X₀ Y₀ hX₀ hY₀
    subst hX₀ hY₀
    obtain ⟨p, hp⟩ := isGeometricMorphismEdge_of_mem_rTop s
    refine ⟨p, ?_⟩
    rw [hp]
    exact congrArg Subtype.val ((catInfinity.edgeEquiv.{u + 1} _ _).symm_apply_apply
      (coherentEdgeOfSimplex s.1))
  obtain ⟨φ, hφ⟩ := aux e.edge (toSmallQuasicategory hA) (toSmallQuasicategory hB) h1 h0
  refine ⟨φ, Edge.ext (Subtype.ext ?_)⟩
  have hy : (SSet.yonedaEquiv (geometricMorphismEdge φ)).1 =
      SSet.yonedaEquiv (geometricMorphismEdge φ ≫ rTop.{u}.ι) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  change e.edge.1 = (SSet.yonedaEquiv (geometricMorphismEdge φ)).1
  rw [hy, geometricMorphismEdge_ι]
  exact (SSet.yonedaEquiv.symm_apply_eq).1 hφ.symm

private theorem exists_eq_toposVertex_rTop (z : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    ∃ (Z : SSet.{u + 1}) (hZ : IsInfinityTopos.{u, u + 1} Z), z = toposVertex hZ :=
  ⟨_, isInfinityTopos_of_mem_rTop z, Subtype.ext
    ((catInfinity.vertexEquiv.{u + 1}).symm_apply_apply z.1).symm⟩

/-- **One-sided Observation (b) of HTT Proposition 6.3.4.6.**
Given a pullback square `(W, X, Y, Z)` in `rTop.{u}` and a fully faithful geometric morphism
`i_X : X' ⟶ X`, the cospan `(i_X ≫ g, f)` admits a pullback square in `rTop.{u}`. -/
theorem exists_isPullbackSquare_rTop_of_source_localization_one
    {X' X Y Z : SSet.{u + 1}}
    (iX : GeometricMorphism.{u, u + 1} X' X) (hiX : SimplicialMap.IsFullyFaithful iX.pushforward)
    (g : GeometricMorphism.{u, u + 1} X Z) (f : GeometricMorphism.{u, u + 1} Y Z)
    (h : ∃ (w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) (wx : Edge w (toposVertex g.sourceTopos))
        (wy : Edge w (toposVertex f.sourceTopos))
        (s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (rTop.{u} : SSet.{u + 2})),
      IsPullbackSquare s ∧ IsSquareWithSides s wx wy (rTopSide g) (rTopSide f)) :
    ∃ (w' : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) (wx' : Edge w' (toposVertex iX.sourceTopos))
        (wy' : Edge w' (toposVertex f.sourceTopos))
        (s' : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (rTop.{u} : SSet.{u + 2})),
      IsPullbackSquare s' ∧ IsSquareWithSides s' wx' wy' (rTopSide (iX.comp g)) (rTopSide f) := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  obtain ⟨w, wx, wy, s, hs, hsq⟩ := h
  obtain ⟨W, hW, rfl⟩ := exists_eq_toposVertex_rTop w
  let : W.Quasicategory := hW.quasicategory_ambient
  let : X.Quasicategory := g.sourceTopos.quasicategory_ambient
  let : X'.Quasicategory := iX.sourceTopos.quasicategory_ambient
  obtain ⟨f', rfl⟩ := exists_geometricMorphism_of_rTop_edge wx
  -- Step 1: Factor `iX : X' ⟶ X` through `Xloc := fullSubcategory X (localObjectsFor S)`.
  obtain ⟨S, hSsmall, hSsub, e, heCat, heι, hLocTopos, ιX, hιX, hιXinv⟩ :=
    exists_small_localObjects_factorization iX hiX
  let Xloc := (fullSubcategory X (localObjectsFor S) : SSet.{u + 1})
  let : Xloc.Quasicategory := fullSubcategory_quasicategory _
  -- Step 2: Push `S` along `f'.inverseImage` and apply HTT 6.2.1.2.
  let SW : Set ((Δ[1] : SSet.{u + 1}) ⟶ W) := (· ≫ f'.inverseImage) '' S
  have hSWsmall : Small.{u} SW := inferInstance
  obtain ⟨U₀, hU₀small, hU₀sub, hU₀gen⟩ :=
    isSmallGeneratedStronglySaturated_pullbackStableClosure_of_isInfinityTopos hW SW
  have hU₀PB : IsPullbackStableArrowClass (stronglySaturatedClosure.{u + 1, u} U₀) := by
    rw [hU₀gen]
    exact PullbackStableSaturation.isPullbackStableArrowClass_pullbackStableClosure SW
  -- Step 3: Form the ∞-topos `Wloc := fullSubcategory W (localObjectsFor U₀)`.
  obtain ⟨hWlocTopos, ιW, hιW, hιWinv⟩ := exists_geometricMorphism_localObjects hW U₀ hU₀PB
  let WlocSub := fullSubcategory W (localObjectsFor U₀)
  let : (WlocSub : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  -- Step 4: `WlocSub.ι ≫ f'.pushforward` factors strictly through `Xloc.ι`.
  have hSW_in_inv : SW ⊆ invertedArrows ιW.inverseImage := by
    rw [hιWinv, hU₀gen]
    exact PullbackStableSaturation.subset_pullbackStableClosure SW
  have hRangeWloc : Subcomplex.range (WlocSub.ι ≫ f'.pushforward) ≤
      fullSubcategory X (localObjectsFor S) := by
    refine range_le_fullSubcategory_of_vertices _ _ fun z ↦ ?_
    change LocalEquivalences.IsLocal S (f'.pushforward.app (op ⦋0⦌) z.1)
    intro a ha
    have haW : a ≫ f'.inverseImage ∈ invertedArrows ιW.inverseImage :=
      hSW_in_inv ⟨a, ha, rfl⟩
    have hsees : Sees z.1 (a ≫ f'.inverseImage) := by
      have h1 := (mem_invertedArrows_iff_forall_sees ιW.adjunction (a ≫ f'.inverseImage)).1 haW z
      rwa [hιW] at h1
    exact (sees_map_iff f'.adjunction z.1 a).1 hsees
  let f'loc : (WlocSub : SSet.{u + 1}) ⟶ Xloc := Subcomplex.lift (WlocSub.ι ≫ f'.pushforward) hRangeWloc
  have hf'loc_ι : f'loc ≫ (fullSubcategory X (localObjectsFor S)).ι = WlocSub.ι ≫ f'.pushforward :=
    Subcomplex.lift_ι _ _
  have hAdj_f'loc : IsQuasicategoryLeftAdjoint
      ((fullSubcategory X (localObjectsFor S)).ι ≫ f'.inverseImage ≫ ιW.inverseImage) f'loc := by
    have hAdj1 : IsQuasicategoryLeftAdjoint (f'.inverseImage ≫ ιW.inverseImage)
        (f'loc ≫ (fullSubcategory X (localObjectsFor S)).ι) := by
      rw [hf'loc_ι, ← hιW]
      exact (ιW.comp f').adjunction
    exact hAdj1.restrict
  have hLex_f'loc : IsLeftExact
      ((fullSubcategory X (localObjectsFor S)).ι ≫ f'.inverseImage ≫ ιW.inverseImage) := by
    have hιXlex : IsLeftExact (fullSubcategory X (localObjectsFor S)).ι := by
      rw [← hιX]
      exact ιX.adjunction.isLeftExact_right hLocTopos.admitsFiniteColimits_op
    exact hιXlex.comp (f'.leftExact.comp ιW.leftExact)
  let hf'loc_gm : GeometricMorphism.{u, u + 1} (WlocSub : SSet.{u + 1}) Xloc :=
    { sourceTopos := hWlocTopos
      targetTopos := hLocTopos
      pushforward := f'loc
      inverseImage := (fullSubcategory X (localObjectsFor S)).ι ≫ f'.inverseImage ≫ ιW.inverseImage
      adjunction := hAdj_f'loc
      leftExact := hLex_f'loc }
  -- Step 5: Show `(Wloc, Xloc, W, X)` is a pullback square in `rTop`.
  obtain ⟨sqLoc, hsqLoc1, hsqLoc2, hsqLoc3, hsqLoc4⟩ :=
    exists_toposSquare_of_areHomotopic hf'loc_gm ιW ιX f' (by
      change AreHomotopic (f'loc ≫ ιX.pushforward) (ιW.pushforward ≫ f'.pushforward)
      rw [hιX, hιW, hf'loc_ι]
      exact AreHomotopic.refl _)
  have hsqLocSides : IsSquareWithSides sqLoc (rTopSide hf'loc_gm) (rTopSide ιW)
      (rTopSide ιX) (rTopSide f') :=
    ⟨(rTopSide_edge _).trans hsqLoc1.symm, (rTopSide_edge _).trans hsqLoc3.symm,
     (rTopSide_edge _).trans hsqLoc4.symm, (rTopSide_edge _).trans hsqLoc2.symm⟩
  have hMonoW : IsMonomorphism (rTopSide ιW) :=
    isMonomorphism_rTopSide_of_isFullyFaithful ιW (hιW ▸ isFullyFaithful_fullSubcategory_ι _)
  have hMonoX : IsMonomorphism (rTopSide ιX) :=
    isMonomorphism_rTopSide_of_isFullyFaithful ιX (hιX ▸ isFullyFaithful_fullSubcategory_ι _)
  have hsqLocPB : IsPullbackSquare sqLoc := by
    refine (hsqLocSides.isPullbackSquare_iff_of_isMonomorphism hMonoW hMonoX).2 ?_
    intro v za zb hcomp
    obtain ⟨V, hV, rfl⟩ := exists_eq_toposVertex_rTop v
    let : V.Quasicategory := hV.quasicategory_ambient
    obtain ⟨φa, rfl⟩ := exists_geometricMorphism_of_rTop_edge za
    obtain ⟨φb, rfl⟩ := exists_geometricMorphism_of_rTop_edge zb
    have hcomp' : homMk (rTopSide (φa.comp ιX)) = homMk (rTopSide (φb.comp f')) := by
      rw [← homMk_rTopSide_comp φa ιX (φa.comp ιX) (AreHomotopic.refl _),
          ← homMk_rTopSide_comp φb f' (φb.comp f') (AreHomotopic.refl _)]
      exact hcomp
    have hHomot : AreHomotopic (φa.pushforward ≫ ιX.pushforward) (φb.pushforward ≫ f'.pushforward) := by
      have hCat := congrArg (mapHomotopyCategory rTop.{u}.ι).map hcomp'
      let eqv := catInfinity.edgeEquiv (toSmallQuasicategory hV) (toSmallQuasicategory g.sourceTopos)
      have hRaw := areHomotopic_of_catInfinity_homMk_eq
        (e₁ := eqv.symm (φa.comp ιX).pushforward)
        (e₂ := eqv.symm (φb.comp f').pushforward) ?_
      · have h1 := eqv.apply_symm_apply (φa.comp ιX).pushforward
        have h2 := eqv.apply_symm_apply (φb.comp f').pushforward
        change AreHomotopic (eqv (eqv.symm (φa.comp ιX).pushforward))
          (eqv (eqv.symm (φb.comp f').pushforward)) at hRaw
        rw [h1, h2] at hRaw
        exact hRaw
      · have hEdge : ∀ (ψ : GeometricMorphism.{u, u + 1} V X),
            ((rTopSide ψ).map rTop.{u}.ι).edge =
              SSet.yonedaEquiv (((catInfinity.edgeEquiv (toSmallQuasicategory hV)
                (toSmallQuasicategory g.sourceTopos)).symm ψ.pushforward).val) := by
          intro ψ
          apply SSet.yonedaEquiv.symm.injective
          rw [Equiv.symm_apply_apply]
          have h1 : SSet.yonedaEquiv.symm ((rTopSide ψ).map rTop.{u}.ι).edge =
              SSet.yonedaEquiv.symm (rTopSide ψ).edge ≫ rTop.{u}.ι := by
            rw [SSet.yonedaEquiv_symm_comp]; rfl
          rw [h1, rTopSide_edge, geometricMorphismEdge_ι]
        have hL : (mapHomotopyCategory rTop.{u}.ι).map (homMk (rTopSide (φa.comp ιX))) =
            homMk ((rTopSide (φa.comp ιX)).map rTop.{u}.ι) := rfl
        have hR : (mapHomotopyCategory rTop.{u}.ι).map (homMk (rTopSide (φb.comp f'))) =
            homMk ((rTopSide (φb.comp f')).map rTop.{u}.ι) := rfl
        rw [hL, hR] at hCat
        exact (congrArg homMk (Edge.ext (hEdge (φa.comp ιX)))).symm.trans
          (hCat.trans (congrArg homMk (Edge.ext (hEdge (φb.comp f')))))
    have hSW_inv : SW ⊆ invertedArrows φb.inverseImage := by
      rintro _ ⟨a, ha, rfl⟩
      have hAdjL : AreHomotopic (f'.inverseImage ≫ φb.inverseImage)
          (ιX.inverseImage ≫ φa.inverseImage) :=
        (φb.comp f').adjunction.areHomotopic_of_commonRightAdjoint
          ((φa.comp ιX).adjunction.of_areHomotopic_right hHomot)
      have ha_iX : IsEquivalenceEdge (a ≫ iX.inverseImage) :=
        (mem_invertedArrows_iff_isEquivalenceEdge iX.inverseImage a).1 (hSsub ha)
      have ha_ιX : IsEquivalenceEdge (a ≫ ιX.inverseImage) := by
        have h1 : IsEquivalenceEdge (a ≫ iX.inverseImage ≫ e) := by
          rw [← Category.assoc]
          exact (isEquivalenceEdge_comp_iff_of_isCategoricalEquivalence heCat _).2 ha_iX
        exact (isEquivalenceEdge_iff_of_areHomotopic (hιXinv.comp_left a)).1 h1
      have ha_comp : IsEquivalenceEdge (a ≫ ιX.inverseImage ≫ φa.inverseImage) := by
        rw [← Category.assoc]
        exact isEquivalenceEdge_comp_of_isEquivalenceEdge ha_ιX φa.inverseImage
      have ha_fb : IsEquivalenceEdge ((a ≫ f'.inverseImage) ≫ φb.inverseImage) := by
        rw [Category.assoc]
        exact (isEquivalenceEdge_iff_of_areHomotopic (hAdjL.comp_left a)).2 ha_comp
      exact (mem_invertedArrows_iff_isEquivalenceEdge φb.inverseImage (a ≫ f'.inverseImage)).2 ha_fb
    have hColV : PresheafAmbient.PreservesSmallColimits.{u} φb.inverseImage :=
      fun q hq ↦ φb.adjunction.isColimitDiagram_comp q hq
    obtain ⟨hSatV, hPBV⟩ :=
      isStronglySaturated_and_isPullbackStable_invertedArrows hW hV hColV φb.leftExact
    have hU₀_inv : U₀ ⊆ invertedArrows φb.inverseImage :=
      hU₀sub.trans fun _ hf ↦ hf _ hSatV hPBV hSW_inv
    have hRangeV : Subcomplex.range φb.pushforward ≤ WlocSub :=
      range_le_fullSubcategory_of_vertices _ _ fun y ↦
        (forall_isLocal_rightAdjoint_iff φb.adjunction U₀).2 hU₀_inv y
    let k : V ⟶ (WlocSub : SSet.{u + 1}) := Subcomplex.lift φb.pushforward hRangeV
    have hk_ι : k ≫ WlocSub.ι = φb.pushforward := Subcomplex.lift_ι _ _
    have hkAdj : IsQuasicategoryLeftAdjoint (WlocSub.ι ≫ φb.inverseImage) k :=
      (hk_ι.symm ▸ φb.adjunction).restrict
    have hkLex : IsLeftExact (WlocSub.ι ≫ φb.inverseImage) := by
      have hιWlex : IsLeftExact WlocSub.ι := by
        rw [← hιW]
        exact ιW.adjunction.isLeftExact_right hWlocTopos.admitsFiniteColimits_op
      exact hιWlex.comp φb.leftExact
    let kφ : GeometricMorphism.{u, u + 1} V (WlocSub : SSet.{u + 1}) :=
      { sourceTopos := hV
        targetTopos := hWlocTopos
        pushforward := k
        inverseImage := WlocSub.ι ≫ φb.inverseImage
        adjunction := hkAdj
        leftExact := hkLex }
    refine ⟨rTopSide kφ, ?_⟩
    exact homMk_rTopSide_comp kφ ιW φb (by
      change AreHomotopic (k ≫ ιW.pushforward) _
      rw [hιW, hk_ι]
      exact AreHomotopic.refl _)
  -- Step 6: Paste `(Wloc, Xloc, W, X)` with `(W, X, Y, Z)`!
  obtain ⟨r, wyLoc, hrPB, hrSides⟩ :=
    hsqLocPB.exists_paste hs hsqLocSides hsq
      (homMk_rTopSide_comp ιX g (ιX.comp g) (AreHomotopic.refl _))
  -- Step 7: Transport along the equivalence `e : X' ≃ Xloc`!
  obtain ⟨eφ, heφ, -, -⟩ :=
    exists_geometricMorphism_of_equivalence iX.sourceTopos hLocTopos heCat.categoricalEquivalences
  have hIsoE : IsIso (homMk (rTopSide eφ)) :=
    isIso_homMk_rTopSide_of_categoricalEquivalences eφ (heφ.symm ▸ heCat.categoricalEquivalences)
  have hCompE : homMk (rTopSide eφ) ≫ homMk (rTopSide (ιX.comp g)) =
      homMk (rTopSide (iX.comp g)) :=
    homMk_rTopSide_comp eφ (ιX.comp g) (iX.comp g) (by
      change AreHomotopic (eφ.pushforward ≫ ιX.pushforward ≫ g.pushforward)
        (iX.pushforward ≫ g.pushforward)
      rw [heφ, hιX, ← Category.assoc, heι]
      exact AreHomotopic.refl _)
  exact exists_isPullbackSquare_of_isIso_left hIsoE hCompE ⟨_, _, _, r, hrPB, hrSides⟩

/-- **Two-sided Observation (b) of HTT Proposition 6.3.4.6.**
Given a pullback square for `(g : X ⟶ Z, f : Y ⟶ Z)` in `rTop.{u}` and fully faithful geometric
morphisms `iX : X' ⟶ X` and `iY : Y' ⟶ Y`, the cospan `(iX ≫ g, iY ≫ f)` admits a pullback
square in `rTop.{u}`. -/
theorem exists_isPullbackSquare_rTop_of_source_localizations
    {X' X Y' Y Z : SSet.{u + 1}}
    (iX : GeometricMorphism.{u, u + 1} X' X) (hiX : SimplicialMap.IsFullyFaithful iX.pushforward)
    (iY : GeometricMorphism.{u, u + 1} Y' Y) (hiY : SimplicialMap.IsFullyFaithful iY.pushforward)
    (g : GeometricMorphism.{u, u + 1} X Z) (f : GeometricMorphism.{u, u + 1} Y Z)
    (h : ∃ (w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) (wx : Edge w (toposVertex g.sourceTopos))
        (wy : Edge w (toposVertex f.sourceTopos))
        (s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (rTop.{u} : SSet.{u + 2})),
      IsPullbackSquare s ∧ IsSquareWithSides s wx wy (rTopSide g) (rTopSide f)) :
    ∃ (w' : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) (wx' : Edge w' (toposVertex iX.sourceTopos))
        (wy' : Edge w' (toposVertex iY.sourceTopos))
        (s' : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (rTop.{u} : SSet.{u + 2})),
      IsPullbackSquare s' ∧
        IsSquareWithSides s' wx' wy' (rTopSide (iX.comp g)) (rTopSide (iY.comp f)) := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  have h1 := exists_isPullbackSquare_rTop_of_source_localization_one iX hiX g f h
  exact exists_isPullbackSquare_swap
    (exists_isPullbackSquare_rTop_of_source_localization_one iY hiY f (iX.comp g)
      (exists_isPullbackSquare_swap h1))

end

end HigherToposTheory.RTopPullbacks

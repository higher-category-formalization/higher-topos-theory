module

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.LocalicAlgebraicComparison
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.PresheafReflections

/-!
# Examples for localic algebraic comparison and the `k = 1` failure (HTT Remark 6.3.6.9)

Concrete positive and negative witnesses for `HigherToposTheory.Chapter6.LocalicAlgebraicComparison`:

1. **Concrete nontrivial `ℤ/2ℤ`-set witness (`boolSwapObj`)**: `Bool` with the swap involution
   `z2Gen • b = !b` separates `B(ℤ/2ℤ)` from `Set`: it does not belong to `bZ2ToSet.imageObjects`
   (nor to the closure of `bZ2ToSet.inverseImage` under all small limits and colimits), witnessing
   `¬ bZ2ToSet.IsAlgebraic` alongside `regularRep`, even though `B(ℤ/2ℤ)` and `Set` have
   equivalent categories of `(-1)`-truncated objects and isomorphic 2-element underlying locales.
2. **Positive ordinary witness (`idSetMorphism : Set → Set`)**: the identity geometric morphism on
   `Type 0` is algebraic (`OrdinaryGeometricMorphism.isAlgebraic_of_essSurj`), contrasting with
   `bZ2ToSet : B(ℤ/2ℤ) → Set`.
3. **Positive `k > 2` ∞-topos witness on `spaces` (`𝒮`)**: the non-trivial ∞-topos of spaces
   `spaces.{0}` unconditionally satisfies `SatisfiesCorollary6367` (`satisfiesCorollary6367_spaces`,
   via `satisfiesCorollary6367_of_generatesUnderSmallColimits`), and its identity geometric
   morphism satisfies every hypothesis of `isAlgebraic_of_truncatedPushforward_one_equiv`
   unconditionally.
4. **Positive `k > 2` witness on the terminal ∞-topos (`Δ[0] ≃ 𝒫(∅)`)**: discharges
   `satisfiesCorollary6367_of_forall_isTruncatedObject_one` and
   `isAlgebraic_of_truncatedPushforward_one_equiv`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherToposTheory.LocalicAlgebraicComparison
open scoped Simplicial

namespace HigherToposTheory.Examples.LocalicAlgebraicComparison

noncomputable section

/-! ### 1. Explicit `ℤ/2ℤ`-involution witness separating `B(ℤ/2ℤ)` from `Set` -/

/-- Action of `ℤ/2ℤ` on `Bool` by negation (`1` acts trivially, `z2Gen` swaps `false ↔ true`). -/
@[implicit_reducible] def boolSwapAction : MulAction Z2.{0} Bool where
  smul g b := if Multiplicative.toAdd g.down = 0 then b else !b
  one_smul b := by
    change (if (0 : ZMod 2) = 0 then b else !b) = b
    simp
  mul_smul g h b := by
    rcases z2_eq_one_or_gen g with rfl | rfl <;> rcases z2_eq_one_or_gen h with rfl | rfl
    · change (if (0 : ZMod 2) = 0 then b else !b) =
        (if (0 : ZMod 2) = 0 then (if (0 : ZMod 2) = 0 then b else !b) else !(if (0 : ZMod 2) = 0 then b else !b))
      simp
    · change (if (1 : ZMod 2) = 0 then b else !b) =
        (if (0 : ZMod 2) = 0 then (if (1 : ZMod 2) = 0 then b else !b) else !(if (1 : ZMod 2) = 0 then b else !b))
      simp
    · change (if (1 : ZMod 2) = 0 then b else !b) =
        (if (1 : ZMod 2) = 0 then (if (0 : ZMod 2) = 0 then b else !b) else !(if (0 : ZMod 2) = 0 then b else !b))
      simp
    · rw [z2Gen_mul_self]
      change (if (0 : ZMod 2) = 0 then b else !b) =
        (if (1 : ZMod 2) = 0 then (if (1 : ZMod 2) = 0 then b else !b) else !(if (1 : ZMod 2) = 0 then b else !b))
      simp

/-- The 2-element set `Bool` equipped with the nontrivial swap `ℤ/2ℤ`-action as an object of `BZ2`. -/
def boolSwapObj : BZ2.{0} :=
  @ofMulAction.{0} Bool boolSwapAction

/-- `boolSwapObj` does not have trivial `ℤ/2ℤ`-action, hence lies outside `bZ2ToSet.imageObjects`. -/
theorem not_mem_imageObjects_boolSwapObj :
    ¬ bZ2ToSet.{0}.imageObjects boolSwapObj := by
  rw [bZ2ToSet_imageObjects_eq_trivialActionProperty]
  intro h
  have hfalse := h z2Gen.{0} false
  change (if (1 : ZMod 2) = 0 then false else true) = false at hfalse
  exact (by decide : ¬ ((if (1 : ZMod 2) = 0 then false else true) = false)) hfalse

/-- `boolSwapObj` has no fixed points, whereas the trivial 2-element `ℤ/2ℤ`-set has two. -/
theorem isEmpty_fixedPoints_boolSwapObj :
    IsEmpty (bZ2ToSet.{0}.pushforward.obj boolSwapObj) := by
  refine ⟨fun p ↦ ?_⟩
  have hp := p.2 z2Gen.{0}
  cases h : p.1 with
  | false =>
    rw [h] at hp
    change (if (1 : ZMod 2) = 0 then false else true) = false at hp
    exact (by decide : ¬ ((if (1 : ZMod 2) = 0 then false else true) = false)) hp
  | true =>
    rw [h] at hp
    change (if (1 : ZMod 2) = 0 then true else false) = true at hp
    exact (by decide : ¬ ((if (1 : ZMod 2) = 0 then true else false) = true)) hp

/-- Summary witness for `k = 1` in universe `0`: identical underlying locales, yet non-algebraic
and non-equivalent, with explicit nontrivial witness `boolSwapObj` and trivial ∞-sieve locale. -/
example :
    IsLocale (Subobject (⊤_ BZ2.{0})) ∧
    IsLocale (Subobject (⊤_ (Type 0))) ∧
    Nonempty (Subobject (⊤_ BZ2.{0}) ≃o Subobject (⊤_ (Type 0))) ∧
    Nonempty (InfinitySieve (nerve (SingleObj Z2.{0})) ≃o Prop) ∧
    ¬ bZ2ToSet.{0}.imageObjects boolSwapObj ∧
    ¬ bZ2ToSet.{0}.imageObjects regularRep.{0} ∧
    ¬ bZ2ToSet.{0}.IsAlgebraic ∧
    ¬ bZ2ToSet.{0}.inverseImage.EssSurj ∧
    ¬ bZ2ToSet.{0}.pushforward.IsEquivalence :=
  ⟨isLocale_subobjectTerminal_bZ2,
   isLocale_subobjectTerminal_type,
   ⟨subobjectTerminalOrderIso_bZ2_type⟩,
   ⟨infinitySieveBZ2OrderIsoProp⟩,
   not_mem_imageObjects_boolSwapObj,
   not_mem_imageObjects_regularRep,
   not_isAlgebraic_bZ2ToSet,
   not_essSurj_bZ2ToSet_inverseImage,
   not_isEquivalence_bZ2ToSet_pushforward⟩

/-! ### 2. Positive ordinary witness: the identity geometric morphism `Set → Set` is algebraic -/

/-- The identity geometric morphism on `Set = Type 0`. -/
def idSetMorphism : OrdinaryGeometricMorphism.{0} (Type 0) (Type 0) where
  sourceTopos := isOrdinaryTopos_type
  targetTopos := isOrdinaryTopos_type
  pushforward := 𝟭 (Type 0)
  inverseImage := 𝟭 (Type 0)
  adjunction := Adjunction.id
  preservesFiniteLimits := inferInstance

/-- Positive witness: `idSetMorphism` is algebraic. -/
theorem isAlgebraic_idSetMorphism : idSetMorphism.IsAlgebraic :=
  OrdinaryGeometricMorphism.isAlgebraic_of_essSurj
    (show (𝟭 (Type 0)).EssSurj from inferInstance)

/-! ### 3. Positive `k > 2` ∞-topos witness: the terminal ∞-topos `Δ[0] ≃ 𝒫(∅)` -/

/-- The empty simplicial set as the nerve of `PEmpty`. -/
abbrev emptySite : SSet.{0} := nerve PEmpty.{1}

/-- Every simplex of `emptySite` is empty. -/
private theorem isEmpty_emptySite (n : SimplexCategoryᵒᵖ) : IsEmpty (emptySite.obj n) :=
  ⟨fun x ↦ (x.obj 0).elim⟩

/-- The terminal simplicial set `Δ[0] : SSet.{1}` is isomorphic to presheaves on the empty site. -/
def terminalPresheavesIso :
    (Δ[0] : SSet.{1}) ≅ (ihom ((SSet.uliftFunctor.{1, 0}).obj emptySite.op)).obj spaces.{0} :=
  have hTerm : IsTerminal ((ihom ((SSet.uliftFunctor.{1, 0}).obj emptySite.op)).obj spaces.{0}) :=
    IsTerminal.ofUniqueHom
      (fun A ↦ curry (by
        have hAInit : IsInitial (((SSet.uliftFunctor.{1, 0}).obj emptySite.op) ⊗ A) :=
          (nonempty_isInitial_iff_isEmpty.2
            ⟨fun v : (((SSet.uliftFunctor.{1, 0}).obj emptySite.op) ⊗ A) _⦋0⦌ ↦
              (isEmpty_emptySite (op ⦋0⦌)).false (SSet.opObjEquiv v.1.down)⟩).some
        exact hAInit.to spaces.{0}))
      (fun A f ↦ by
        apply uncurry_injective
        have hAInit : IsInitial (((SSet.uliftFunctor.{1, 0}).obj emptySite.op) ⊗ A) :=
          (nonempty_isInitial_iff_isEmpty.2
            ⟨fun v : (((SSet.uliftFunctor.{1, 0}).obj emptySite.op) ⊗ A) _⦋0⦌ ↦
              (isEmpty_emptySite (op ⦋0⦌)).false (SSet.opObjEquiv v.1.down)⟩).some
        exact hAInit.hom_ext _ _)
  stdSimplex.isTerminalObj₀.uniqueUpToIso hTerm

/-- The terminal ∞-category `Δ[0]` is an ∞-topos (presheaves on the empty site). -/
theorem isInfinityTopos_terminal : IsInfinityTopos.{0, 1} (Δ[0] : SSet.{1}) :=
  isInfinityTopos_of_iso_presheaves (C := emptySite) terminalPresheavesIso.symm

/-- Every object of `Δ[0]` is `1`-truncated (in fact `(-2)`-truncated). -/
theorem isTruncatedObject_one_terminal (x : (Δ[0] : SSet.{1}) _⦋0⦌) :
    IsTruncatedObject 1 x := by
  have : (Δ[0] : SSet.{1}).Quasicategory := quasicategory_stdSimplex 0
  have hFin : IsTruncatedObject (-2) x :=
    (isTruncatedObject_neg_two_iff_isFinal x).2 fun _ _ _ ↦
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact hFin.mono (by omega)

/-- The terminal ∞-topos `Δ[0]` unconditionally satisfies the Corollary 6.3.6.7 contract. -/
theorem satisfiesCorollary6367_terminal : SatisfiesCorollary6367.{0} (Δ[0] : SSet.{1}) :=
  satisfiesCorollary6367_of_forall_isTruncatedObject_one isTruncatedObject_one_terminal

/-- The identity geometric morphism on the terminal ∞-topos `Δ[0]`. -/
def idTerminalGeometricMorphism : GeometricMorphism.{0, 1} (Δ[0] : SSet.{1}) (Δ[0] : SSet.{1}) where
  sourceTopos := isInfinityTopos_terminal
  targetTopos := isInfinityTopos_terminal
  pushforward := 𝟙 (Δ[0] : SSet.{1})
  inverseImage := 𝟙 (Δ[0] : SSet.{1})
  adjunction := isQuasicategoryLeftAdjoint_of_areHomotopic_id
    (by rw [Category.comp_id]; exact AreHomotopic.refl _)
    (by rw [Category.comp_id]; exact AreHomotopic.refl _)
  leftExact := by
    have : (Δ[0] : SSet.{1}).Quasicategory := quasicategory_stdSimplex 0
    have : (Δ[0] : SSet.{1}).op.Quasicategory := quasicategory_op
    exact (isKappaLeftExact_iff_op _ _).2 (isKappaRightExact_of_isCategoricalEquivalence
      Cardinal.isRegular_aleph0 (.of_isIso _))

/-- Positive witness on the terminal ∞-topos for `isAlgebraic_of_truncatedPushforward_one_equiv`:
all hypotheses hold unconditionally on `idTerminalGeometricMorphism`, concluding `IsAlgebraic`. -/
example : idTerminalGeometricMorphism.IsAlgebraic := by
  have hPushEq : categoricalEquivalences (truncatedPushforward idTerminalGeometricMorphism 1) := by
    have hId : truncatedPushforward idTerminalGeometricMorphism 1 =
        𝟙 (truncatedObjects 1 (Δ[0] : SSet.{1}) : SSet.{1}) := by
      apply (cancel_mono (truncatedObjects 1 (Δ[0] : SSet.{1})).ι).1
      rw [Category.id_comp]
      exact (truncatedObjectsMap_ι _ _ _).trans (Category.comp_id _)
    rw [hId]
    exact categoricalEquivalences.id_mem _
  exact isAlgebraic_of_truncatedPushforward_one_equiv
    satisfiesCorollary6367_terminal idTerminalGeometricMorphism hPushEq

/-! ### 4. Non-trivial positive `k > 2` ∞-topos witness: the ∞-topos of spaces `𝒮` -/

/-- The identity geometric morphism on the non-trivial ∞-topos of spaces `spaces.{0}`. -/
def idSpacesGeometricMorphism : GeometricMorphism.{0, 1} spaces.{0} spaces.{0} where
  sourceTopos := isInfinityTopos_spaces
  targetTopos := isInfinityTopos_spaces
  pushforward := 𝟙 spaces.{0}
  inverseImage := 𝟙 spaces.{0}
  adjunction := isQuasicategoryLeftAdjoint_of_areHomotopic_id
    (by rw [Category.comp_id]; exact AreHomotopic.refl _)
    (by rw [Category.comp_id]; exact AreHomotopic.refl _)
  leftExact := by
    have : spaces.{0}.op.Quasicategory := quasicategory_op
    exact (isKappaLeftExact_iff_op _ _).2 (isKappaRightExact_of_isCategoricalEquivalence
      Cardinal.isRegular_aleph0 (.of_isIso _))

/-- Non-trivial `k > 2` positive witness on `spaces.{0}`: `satisfiesCorollary6367_spaces` (proved
via `satisfiesCorollary6367_of_generatesUnderSmallColimits`) and
`isAlgebraic_of_truncatedPushforward_one_equiv` conclude `idSpacesGeometricMorphism.IsAlgebraic`
without extra image-presentability hypotheses. -/
example : idSpacesGeometricMorphism.IsAlgebraic := by
  have hPushEq : categoricalEquivalences (truncatedPushforward idSpacesGeometricMorphism 1) := by
    have hId : truncatedPushforward idSpacesGeometricMorphism 1 =
        𝟙 (truncatedObjects 1 spaces.{0} : SSet.{1}) := by
      apply (cancel_mono (truncatedObjects 1 spaces.{0}).ι).1
      rw [Category.id_comp]
      exact (truncatedObjectsMap_ι _ _ _).trans (Category.comp_id _)
    rw [hId]
    exact categoricalEquivalences.id_mem _
  exact isAlgebraic_of_truncatedPushforward_one_equiv
    satisfiesCorollary6367_spaces idSpacesGeometricMorphism hPushEq

end

end HigherToposTheory.Examples.LocalicAlgebraicComparison

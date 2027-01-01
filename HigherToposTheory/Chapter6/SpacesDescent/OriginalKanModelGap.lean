module

import HigherToposTheory.Chapter6.KanSliceBaseChange
import all HigherToposTheory.Chapter6.BifibrantSliceNerveUniverse
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import HigherToposTheory.Chapter2.OrdinaryAnodyneProducts
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import LeanFormalizations.InfinityCosmos.LeibnizCotensor

open CategoryTheory Limits SSet HomotopicalAlgebra MonoidalCategory MonoidalClosed MorphismProperty
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

local instance originalKanModelGapKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

/-- The actual Leibniz Hom comparison for a Kan fibration and a simplicial
monomorphism is a Kan fibration. It is trivial when either model input is trivial. -/
theorem originalKanHomGap {A B X Y : SSet.{u}} (i : A ⟶ B) (p : X ⟶ Y)
    [Cofibration i] [Fibration p]
    (sq : MonoidalClosed.internalHom.PullbackObjObj i p) :
    Fibration sq.π ∧ ((WeakEquivalence i ∨ WeakEquivalence p) → (monomorphisms SSet.{u}).rlp sq.π) := by
  let : Mono i := (SSet.modelCategoryQuillen.cofibration_iff _).1 inferInstance
  refine ⟨?_, ?_⟩
  · exact SSet.fibration_pullbackObjObjπ sq
  · rintro (hi | hp)
    · have hai : anodyneExtensions i :=
        (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences i).2
          ⟨inferInstance, (weakEquivalence_iff _).1 hi⟩
      intro M N j hj
      let : Mono j := hj
      let H := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
      apply (internalHomAdjunction₂.hasLiftingProperty_iff H sq).1
      exact anodyneExtensions_pushoutObjObjι' H hai p ((fibration_iff p).1 inferInstance)
    · have hrlp : (monomorphisms SSet.{u}).rlp p :=
        (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration p).2
          ((weakEquivalence_iff _).1 hp)
      exact SSet.rlp_monomorphisms_leibnizCotensor hrlp sq


section ObjectUniverse

open LeanFormalizations.Quasicategories BifibrantSliceNerve

set_option backward.isDefEq.respectTransparency false
set_option hygiene false
set_option quotPrecheck false

local notation "V" => SSet.{u}
local notation "W" => SSet.{u+1}
local notation "L" => SSet.uliftFunctor.{u+1,u}

local instance (priority := 2000) originalKanModelGapSelfEnrichment : EnrichedOrdinaryCategory V V :=
  MonoidalClosed.enrichedOrdinaryCategorySelf V

attribute [local instance] liftedModelCategory

local notation "D" => liftedModelEnrichment.{u, u+1, u} V
local notation "U" => ForgetEnrichment W D

/-- The actual common-universe Kan model used for the bifibrant slice nerve. -/
def kanModelHomAxiom : SimplicialModelHomAxiom D where
  homTerminal a := by
    let R := (down V).functor
    exact IsTerminal.isTerminalObj L _
      (IsTerminal.isTerminalObj (ihom (R.obj a)) _
        (IsTerminal.isTerminalObj R _ terminalIsTerminal))
  initialHom b := by
    let R := (down V).functor
    let Q := R.obj (⊥_ U)
    have hQ : IsInitial Q := IsInitial.isInitialObj R _ initialIsInitial
    have h : IsTerminal ((ihom Q).obj (R.obj b)) :=
      IsTerminal.ofUniqueHom
        (fun K => curry ((IsInitial.ofStrict (CartesianMonoidalCategory.fst Q K) hQ).to _))
        (fun K m => by
          apply uncurry_injective
          exact (IsInitial.ofStrict (CartesianMonoidalCategory.fst Q K) hQ).hom_ext _ _)
    exact IsTerminal.isTerminalObj L _ h
  homGap {a b x y} i p hi hp := by
    let R := (down V).functor
    let I := R.map i
    let P := R.map p
    let : Cofibration I := (cofibration_iff _).2 ((cofibration_iff i).1 hi)
    let : Fibration P := (fibration_iff _).2 ((fibration_iff p).1 hp)
    let Q := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom I P
    let g := Q.π
    have hLeft (c : U) {x y : U} (j : x ⟶ y) :
        eHomWhiskerLeft W c j = (L).map ((ihom (R.obj c)).map (R.map j)) :=
      (whiskerLeft_down V _ _).trans
        (congrArg (L).map (enrichedOrdinaryCategorySelf_eHomWhiskerLeft V _ _))
    have hRight {a b : U} (j : a ⟶ b) (c : U) :
        eHomWhiskerRight W j c = (L).map ((pre (R.map j)).app (R.obj c)) :=
      (whiskerRight_down V _ _).trans
        (congrArg (L).map (enrichedOrdinaryCategorySelf_eHomWhiskerRight V _ _))
    have h₀ := (L).map_isPullback
      (IsPullback.of_hasPullback ((ihom (R.obj a)).map P) ((pre I).app (R.obj y)))
    have h₁ := (hRight i y).symm ▸ ((hLeft a p).symm ▸ h₀)
    let E := h₁.isoPullback
    have h : (L).map g ≫ E.hom = simplicialModelHomGap i p := by
      apply pullback.hom_ext
      · rw [simplicialModelHomGap, pullback.lift_fst, Category.assoc]
        rw [show E.hom ≫ pullback.fst _ _ = _ from h₁.isoPullback_hom_fst,
          ← Functor.map_comp, hRight]
        exact congrArg (L).map Q.π_fst
      · rw [simplicialModelHomGap, pullback.lift_snd, Category.assoc]
        rw [show E.hom ≫ pullback.snd _ _ = _ from h₁.isoPullback_hom_snd,
          ← Functor.map_comp, hLeft]
        exact congrArg (L).map Q.π_snd
    rw [← h]
    have hQ := originalKanHomGap I P Q
    constructor
    · let : Fibration g := hQ.1
      let : Fibration ((L).map g) := liftFibration g
      infer_instance
    · intro H
      have H' : WeakEquivalence I ∨ WeakEquivalence P :=
        H.imp (fun hi => (weakEquivalence_iff _).2 ((weakEquivalence_iff i).1 hi))
          (fun hp => (weakEquivalence_iff _).2 ((weakEquivalence_iff p).1 hp))
      exact ((monomorphisms W).rlp).comp_mem _ _
        (liftTrivialFibration g (hQ.2 H')) (MorphismProperty.of_isIso _ _)

/-- The checked 6.1.3.13 comparison for the Kan–Quillen model in the original
object universe, with its actual enriched bifibrant slice. -/
theorem kanBifibrantSliceComparison_equivalence (z : V) (hz : IsCofibrant z ∧ IsFibrant z) :
    SimplicialMap.IsCategoricalEquivalence (comparisonInObjectUniverse V z hz) :=
  BifibrantSliceNerve.categoricalEquivalence kanModelHomAxiom (liftedApex V z hz)

end ObjectUniverse

end
end HigherToposTheory
